import Mathlib.Algebra.Module.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic
import Crypto.Pairings
import Crypto.ZK.QAP

-- ============================================================================
-- Groth16: constant-size pairing-based zk-SNARK
-- ============================================================================
--
-- Groth16 (2016) turns a Quadratic Arithmetic Program (QAP) into a
-- non-interactive zero-knowledge argument whose proof is always three group
-- elements (A in G1, B in G2, C in G1), checked by one pairing equation:
--
--   e(A, B) = e(alpha*G1, beta*G2) * e(PI, gamma*G2) * e(C, delta*G2).
--
-- The construction sits on top of two layers already built in this repo:
--   * Crypto/ZK/QAP.lean      compiles an R1CS circuit into U*V - W = h*t.
--   * Crypto/Pairings.lean    provides a bilinear pairing e : G1 x G2 -> GT
--                             and prime-order ZMod q scalar laws.
--
-- A circuit-specific trusted setup samples five secret field elements
-- ("toxic waste") alpha, beta, gamma, delta, x, publishes structured group
-- elements (the SRS), and must destroy the secrets. If they leak, the
-- zero-knowledge simulator in §4 doubles as a universal forger.
--
--   §1  Trusted setup and the structured reference string (SRS)
--   §2  Prover and verifier
--   §3  Completeness
--   §4  Perfect zero-knowledge (trapdoor simulator and blinding bijection)
--   §5  Algebraic soundness (coefficient extraction in the AGM / GGM)
--   §6  Sizes, security assumptions, and scope
-- ============================================================================

namespace Groth16

open Polynomial
open BilinearPairing

-- ============================================================================
-- Section 1: Trusted setup and the structured reference string (SRS)
-- ============================================================================
--
-- Wires are split into `pub` public inputs (by convention index 0 is the
-- constant 1) and `priv` private witness wires, combined into a single
-- `Fin (pub + priv)` assignment via `Fin.addCases`.
--
-- Why five secrets in the toxic waste:
--   x             secret QAP evaluation point
--   alpha, beta   bind A, B, and C to the same witness vector
--   gamma         isolates public-input terms from private witness wires
--   delta         isolates witness and quotient terms, and enables ZK blinding

/-- Secret randomness sampled during the circuit-specific trusted setup.
Destroying these scalars after setup is required for soundness. -/
structure ToxicWaste (F : Type*) [Zero F] where
  alpha : F
  beta : F
  gamma : F
  delta : F
  x : F
  gamma_ne_zero : gamma ≠ 0
  delta_ne_zero : delta ≠ 0

/-- The structured reference string (SRS), holding both the verification-key
elements (`alphaG1`, `betaG2`, `gammaG2`, `deltaG2`, `ic`) and the
proving-key elements (`betaG1`, `deltaG1`, `uG1`, `vG1`, `vG2`, `lG1`, `hG1`). -/
structure SRS (G₁ G₂ : Type*) (n pub priv : ℕ) where
  alphaG1 : G₁
  betaG1 : G₁
  betaG2 : G₂
  gammaG2 : G₂
  deltaG1 : G₁
  deltaG2 : G₂
  uG1 : Fin (pub + priv) → G₁
  vG1 : Fin (pub + priv) → G₁
  vG2 : Fin (pub + priv) → G₂
  ic : Fin pub → G₁
  lG1 : Fin priv → G₁
  hG1 : Fin n → G₁

/-- Combine `pub` public inputs and `priv` private witness values into one
wire assignment of length `pub + priv`. -/
def fullAssign {F : Type*} {pub priv : ℕ}
    (pubIn : Fin pub → F) (privW : Fin priv → F) : Fin (pub + priv) → F :=
  Fin.addCases pubIn privW

section Protocol

variable {q : ℕ} [Fact q.Prime]
variable {G₁ G₂ GT : Type*} [AddCommGroup G₁] [Module (ZMod q) G₁]
  [AddCommGroup G₂] [Module (ZMod q) G₂] [CommGroup GT]

/-- Computable SRS constructor from pre-evaluated QAP wire values and target
value `t(x)`. Keeping this separate from `Polynomial.eval` lets concrete
examples execute directly with `decide`. -/
def setupFromEvals (n : ℕ) {pub priv : ℕ}
    (uEval vEval wEval : Fin (pub + priv) → ZMod q) (tEval : ZMod q)
    (tw : ToxicWaste (ZMod q)) (g₁ : G₁) (g₂ : G₂) : SRS G₁ G₂ n pub priv where
  alphaG1 := tw.alpha • g₁
  betaG1 := tw.beta • g₁
  betaG2 := tw.beta • g₂
  gammaG2 := tw.gamma • g₂
  deltaG1 := tw.delta • g₁
  deltaG2 := tw.delta • g₂
  uG1 i := uEval i • g₁
  vG1 i := vEval i • g₁
  vG2 i := vEval i • g₂
  ic i :=
    let idx := Fin.castAdd priv i
    ((tw.beta * uEval idx + tw.alpha * vEval idx + wEval idx) / tw.gamma) • g₁
  lG1 j :=
    let idx := Fin.natAdd pub j
    ((tw.beta * uEval idx + tw.alpha * vEval idx + wEval idx) / tw.delta) • g₁
  hG1 k := ((tw.x ^ k.val * tEval) / tw.delta) • g₁

/-- Trusted setup for a QAP: evaluate every wire polynomial and the target
polynomial at the secret point `tw.x`, then encode them in `G₁` and `G₂`. -/
noncomputable def setup {n pub priv : ℕ}
    (qap : QAP.Program (ZMod q) n (pub + priv))
    (tw : ToxicWaste (ZMod q)) (g₁ : G₁) (g₂ : G₂) : SRS G₁ G₂ n pub priv :=
  setupFromEvals n
    (fun i => (qap.u i).eval tw.x)
    (fun i => (qap.v i).eval tw.x)
    (fun i => (qap.w i).eval tw.x)
    (qap.targetPoly.eval tw.x)
    tw g₁ g₂

-- ============================================================================
-- Section 2: Prover and verifier
-- ============================================================================
--
-- A proof is three group elements (A, B, C). Given public inputs `pubIn`,
-- private witness `privW`, quotient coefficients `hCoeffs`, and fresh
-- blinding scalars `r, s`:
--
--   A  = alpha*G1 + sum_i a_i * u_i(x)*G1 + r * delta*G1
--   B  = beta*G2  + sum_i a_i * v_i(x)*G2 + s * delta*G2
--   B1 = beta*G1  + sum_i a_i * v_i(x)*G1 + s * delta*G1
--   C  = sum_j w_j * L_j + sum_k h_k * H_k + s*A + r*B1 - (r*s) * delta*G1
--
-- The verifier computes the public-input linear combination
--
--   PI = sum_i pubIn_i * IC_i
--
-- and accepts iff
--
--   e(A, B) = e(alpha*G1, beta*G2) * e(PI, gamma*G2) * e(C, delta*G2).

/-- A Groth16 proof: two elements of `G₁` and one element of `G₂`. -/
structure Proof (G₁ G₂ : Type*) where
  A : G₁
  B : G₂
  C : G₁

/-- Honest prover taking explicit quotient coefficients `hCoeffs : Fin n -> ZMod q`
and zero-knowledge blinding scalars `r, s`. -/
def prove {n pub priv : ℕ} (srs : SRS G₁ G₂ n pub priv)
    (pubIn : Fin pub → ZMod q) (privW : Fin priv → ZMod q)
    (hCoeffs : Fin n → ZMod q) (r s : ZMod q) : Proof G₁ G₂ :=
  let a := fullAssign pubIn privW
  let A := srs.alphaG1 + (∑ i : Fin (pub + priv), a i • srs.uG1 i) + r • srs.deltaG1
  let B := srs.betaG2 + (∑ i : Fin (pub + priv), a i • srs.vG2 i) + s • srs.deltaG2
  let B1 := srs.betaG1 + (∑ i : Fin (pub + priv), a i • srs.vG1 i) + s • srs.deltaG1
  let C := (∑ j : Fin priv, privW j • srs.lG1 j)
    + (∑ k : Fin n, hCoeffs k • srs.hG1 k)
    + s • A + r • B1 - (r * s) • srs.deltaG1
  ⟨A, B, C⟩

/-- Verifier's public-input accumulator `PI = sum_i pubIn_i * IC_i`. -/
def publicInputAcc {n pub priv : ℕ} (srs : SRS G₁ G₂ n pub priv)
    (pubIn : Fin pub → ZMod q) : G₁ :=
  ∑ i : Fin pub, pubIn i • srs.ic i

/-- The single Groth16 pairing verification equation. -/
def verify {n pub priv : ℕ} (pair : BilinearPairing G₁ G₂ GT)
    (srs : SRS G₁ G₂ n pub priv) (pubIn : Fin pub → ZMod q)
    (proof : Proof G₁ G₂) : Prop :=
  pair.e proof.A proof.B =
    pair.e srs.alphaG1 srs.betaG2
      * pair.e (publicInputAcc srs pubIn) srs.gammaG2
      * pair.e proof.C srs.deltaG2

-- ============================================================================
-- Section 3: Completeness
-- ============================================================================
--
-- We first prove completeness at the scalar-evaluation level
-- (`groth16_complete_from_evals`), so both the abstract QAP theorem and
-- computable examples share the exact same algebraic proof.

private lemma sum_smul_const {ι : Type*} [Fintype ι] {G : Type*}
    [AddCommGroup G] [Module (ZMod q) G] (f : ι → ZMod q) (g : G) :
    (∑ i : ι, f i • g) = (∑ i : ι, f i) • g := by
  rw [Finset.sum_smul]

/-- Exponent-level completeness: whenever the evaluated wire values satisfy
`U*V - W = H*T` at `tw.x`, an honest proof passes the pairing check for any
blinding scalars `r, s`. -/
theorem groth16_complete_from_evals {n pub priv : ℕ}
    (pair : BilinearPairing G₁ G₂ GT) (hGT : ∀ x : GT, x ^ q = 1)
    (uEval vEval wEval : Fin (pub + priv) → ZMod q) (tEval : ZMod q)
    (tw : ToxicWaste (ZMod q)) (g₁ : G₁) (g₂ : G₂)
    (pubIn : Fin pub → ZMod q) (privW : Fin priv → ZMod q)
    (hCoeffs : Fin n → ZMod q) (r s : ZMod q)
    (hQAP :
      (∑ i, fullAssign pubIn privW i * uEval i) *
        (∑ i, fullAssign pubIn privW i * vEval i) -
        (∑ i, fullAssign pubIn privW i * wEval i) =
      (∑ k : Fin n, hCoeffs k * tw.x ^ k.val) * tEval) :
    verify pair (setupFromEvals n uEval vEval wEval tEval tw g₁ g₂) pubIn
      (prove (setupFromEvals n uEval vEval wEval tEval tw g₁ g₂) pubIn privW hCoeffs r s) := by
  let a := fullAssign pubIn privW
  let U : ZMod q := ∑ i, a i * uEval i
  let V : ZMod q := ∑ i, a i * vEval i
  let W : ZMod q := ∑ i, a i * wEval i
  let H : ZMod q := ∑ k : Fin n, hCoeffs k * tw.x ^ k.val
  let piNum : ZMod q := ∑ i : Fin pub,
    pubIn i * (tw.beta * uEval (Fin.castAdd priv i)
      + tw.alpha * vEval (Fin.castAdd priv i) + wEval (Fin.castAdd priv i))
  let lNum : ZMod q := ∑ j : Fin priv,
    privW j * (tw.beta * uEval (Fin.natAdd pub j)
      + tw.alpha * vEval (Fin.natAdd pub j) + wEval (Fin.natAdd pub j))
  -- Split the combined linear term across public and private wires.
  have hsplit : piNum + lNum = tw.beta * U + tw.alpha * V + W := by
    have hall :
        piNum + lNum =
          ∑ i : Fin (pub + priv), a i * (tw.beta * uEval i + tw.alpha * vEval i + wEval i) := by
      rw [Fin.sum_univ_add]
      simp [piNum, lNum, a, fullAssign]
    rw [hall]
    simp only [U, V, W, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  -- Express A, B, B1, PI, and C as scalar multiples of g₁ and g₂.
  have hA : (prove (setupFromEvals n uEval vEval wEval tEval tw g₁ g₂) pubIn privW hCoeffs r s).A =
      (tw.alpha + U + r * tw.delta) • g₁ := by
    simp only [prove, setupFromEvals, smul_smul, sum_smul_const, U, a]
    module
  have hB : (prove (setupFromEvals n uEval vEval wEval tEval tw g₁ g₂) pubIn privW hCoeffs r s).B =
      (tw.beta + V + s * tw.delta) • g₂ := by
    simp only [prove, setupFromEvals, smul_smul, sum_smul_const, V, a]
    module
  have hPI : publicInputAcc (setupFromEvals n uEval vEval wEval tEval tw g₁ g₂) pubIn =
      (piNum / tw.gamma) • g₁ := by
    simp only [publicInputAcc, setupFromEvals, smul_smul, sum_smul_const, piNum]
    congr 1
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hC : (prove (setupFromEvals n uEval vEval wEval tEval tw g₁ g₂) pubIn privW hCoeffs r s).C =
      ((lNum + H * tEval) / tw.delta
        + s * (tw.alpha + U + r * tw.delta)
        + r * (tw.beta + V + s * tw.delta)
        - r * s * tw.delta) • g₁ := by
    have hL :
        (∑ j : Fin priv, privW j •
          (setupFromEvals n uEval vEval wEval tEval tw g₁ g₂).lG1 j) =
          (lNum / tw.delta) • g₁ := by
      simp only [setupFromEvals, smul_smul, sum_smul_const, lNum]
      congr 1
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro j _
      ring
    have hH :
        (∑ k : Fin n, hCoeffs k •
          (setupFromEvals n uEval vEval wEval tEval tw g₁ g₂).hG1 k) =
          ((H * tEval) / tw.delta) • g₁ := by
      simp only [setupFromEvals, smul_smul, sum_smul_const, H]
      congr 1
      rw [Finset.sum_mul, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro k _
      ring
    have hA_inner :
        tw.alpha • g₁ + (∑ i : Fin (pub + priv), a i • (uEval i • g₁)) + r • (tw.delta • g₁) =
          (tw.alpha + U + r * tw.delta) • g₁ := by
      simp only [smul_smul, sum_smul_const, U]
      module
    have hB1_inner :
        tw.beta • g₁ + (∑ i : Fin (pub + priv), a i • (vEval i • g₁)) + s • (tw.delta • g₁) =
          (tw.beta + V + s * tw.delta) • g₁ := by
      simp only [smul_smul, sum_smul_const, V]
      module
    change (∑ j : Fin priv, privW j • (setupFromEvals n uEval vEval wEval tEval tw g₁ g₂).lG1 j)
      + (∑ k : Fin n, hCoeffs k • (setupFromEvals n uEval vEval wEval tEval tw g₁ g₂).hG1 k)
      + s • (tw.alpha • g₁ + (∑ i : Fin (pub + priv), a i • (uEval i • g₁)) + r • (tw.delta • g₁))
      + r • (tw.beta • g₁ + (∑ i : Fin (pub + priv), a i • (vEval i • g₁)) + s • (tw.delta • g₁))
      - (r * s) • (tw.delta • g₁) = _
    rw [hL, hH, hA_inner, hB1_inner]
    simp only [smul_smul, ← add_smul, ← sub_smul]
    congr 1
    ring
  -- Reduce the pairing equation to one scalar identity in ZMod q.
  unfold verify
  rw [hA, hB, hPI, hC]
  simp only [setupFromEvals,
    pair.map_zmod_smul_smul hGT, ← pow_add_zmod hGT]
  congr 1
  congr 1
  have hgamma : tw.gamma ≠ 0 := tw.gamma_ne_zero
  have hdelta : tw.delta ≠ 0 := tw.delta_ne_zero
  have hqap' : H * tEval = U * V - W := hQAP.symm
  field_simp [hgamma, hdelta]
  linear_combination -hsplit - hqap'

/-- Main Groth16 completeness theorem: any satisfying QAP witness `(pubIn, privW)`
and quotient `h` (for a bounded-degree QAP) produces a proof accepted by the
verifier for every choice of blinding scalars `r, s`. -/
theorem groth16_complete {n pub priv : ℕ}
    (pair : BilinearPairing G₁ G₂ GT) (hGT : ∀ x : GT, x ^ q = 1)
    (qap : QAP.Program (ZMod q) n (pub + priv)) (hbd : qap.BoundedDegree)
    (tw : ToxicWaste (ZMod q)) (g₁ : G₁) (g₂ : G₂)
    (pubIn : Fin pub → ZMod q) (privW : Fin priv → ZMod q)
    (h : (ZMod q)[X]) (hsat : qap.Satisfies (fullAssign pubIn privW) h)
    (r s : ZMod q) :
    verify pair (setup qap tw g₁ g₂) pubIn
      (prove (setup qap tw g₁ g₂) pubIn privW (fun k => h.coeff k.val) r s) := by
  apply groth16_complete_from_evals pair hGT
  have hdeg : h.degree < n := QAP.quotient_degree_lt hbd hsat
  have hev := qap.eval_satisfies hsat tw.x
  rw [qap.eval_evalU, qap.eval_evalV, qap.eval_evalW, QAP.eval_eq_fin_sum hdeg tw.x] at hev
  exact hev

-- ============================================================================
-- Section 4: Perfect zero-knowledge (trapdoor simulator)
-- ============================================================================
--
-- Using the toxic waste (and no private witness), a simulator samples
-- arbitrary scalars aS, bS and solves the verification equation for C:
--
--   A = aS * G1
--   B = bS * G2
--   C = ((aS * bS - alpha*beta - piNum) / delta) * G1.
--
-- Three facts establish perfect zero-knowledge (matching Schnorr.lean §4):
--   1. `simulator_verify`: every simulated proof passes verification.
--   2. `blinding_bijective`: for a real proof, (r, s) maps bijectively onto
--      the pair of exponents (aS, bS) of (A, B).
--   3. `real_eq_simulated` and `verify_unique_C`: given (A, B), C is uniquely
--      pinned down by the verification equation, so real and simulated proofs
--      have identical distributions.
--
-- Soundness warning: `simulator_verify` needs no witness at all, so anyone
-- who learns the toxic waste can forge valid proofs for false statements.

/-- Computable trapdoor simulator from pre-evaluated QAP wire values. -/
def simulateFromEvals {pub priv : ℕ}
    (uEval vEval wEval : Fin (pub + priv) → ZMod q)
    (tw : ToxicWaste (ZMod q)) (g₁ : G₁) (g₂ : G₂)
    (pubIn : Fin pub → ZMod q) (aS bS : ZMod q) : Proof G₁ G₂ :=
  let piNum : ZMod q := ∑ i : Fin pub,
    pubIn i * (tw.beta * uEval (Fin.castAdd priv i)
      + tw.alpha * vEval (Fin.castAdd priv i) + wEval (Fin.castAdd priv i))
  let cS := (aS * bS - tw.alpha * tw.beta - piNum) / tw.delta
  ⟨aS • g₁, bS • g₂, cS • g₁⟩

/-- Trapdoor simulator for a QAP: takes only the public inputs and toxic waste,
never the private witness. -/
noncomputable def simulate {n pub priv : ℕ}
    (qap : QAP.Program (ZMod q) n (pub + priv))
    (tw : ToxicWaste (ZMod q)) (g₁ : G₁) (g₂ : G₂)
    (pubIn : Fin pub → ZMod q) (aS bS : ZMod q) : Proof G₁ G₂ :=
  simulateFromEvals
    (fun i => (qap.u i).eval tw.x)
    (fun i => (qap.v i).eval tw.x)
    (fun i => (qap.w i).eval tw.x)
    tw g₁ g₂ pubIn aS bS

/-- Every simulated proof passes verification, regardless of whether a valid
witness exists. -/
theorem simulator_verify_from_evals {n pub priv : ℕ}
    (pair : BilinearPairing G₁ G₂ GT) (hGT : ∀ x : GT, x ^ q = 1)
    (uEval vEval wEval : Fin (pub + priv) → ZMod q) (tEval : ZMod q)
    (tw : ToxicWaste (ZMod q)) (g₁ : G₁) (g₂ : G₂)
    (pubIn : Fin pub → ZMod q) (aS bS : ZMod q) :
    verify pair (setupFromEvals n uEval vEval wEval tEval tw g₁ g₂) pubIn
      (simulateFromEvals uEval vEval wEval tw g₁ g₂ pubIn aS bS) := by
  let piNum : ZMod q := ∑ i : Fin pub,
    pubIn i * (tw.beta * uEval (Fin.castAdd priv i)
      + tw.alpha * vEval (Fin.castAdd priv i) + wEval (Fin.castAdd priv i))
  have hPI : publicInputAcc (setupFromEvals n uEval vEval wEval tEval tw g₁ g₂) pubIn =
      (piNum / tw.gamma) • g₁ := by
    simp only [publicInputAcc, setupFromEvals, smul_smul, sum_smul_const, piNum]
    congr 1
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    ring
  unfold verify
  rw [hPI]
  simp only [simulateFromEvals, setupFromEvals,
    pair.map_zmod_smul_smul hGT, ← pow_add_zmod hGT]
  congr 1
  congr 1
  have hgamma : tw.gamma ≠ 0 := tw.gamma_ne_zero
  have hdelta : tw.delta ≠ 0 := tw.delta_ne_zero
  change aS * bS = tw.alpha * tw.beta + piNum / tw.gamma * tw.gamma +
    (aS * bS - tw.alpha * tw.beta - piNum) / tw.delta * tw.delta
  field_simp [hgamma, hdelta]
  ring

/-- QAP-level statement of simulator validity. -/
theorem simulator_verify {n pub priv : ℕ}
    (pair : BilinearPairing G₁ G₂ GT) (hGT : ∀ x : GT, x ^ q = 1)
    (qap : QAP.Program (ZMod q) n (pub + priv))
    (tw : ToxicWaste (ZMod q)) (g₁ : G₁) (g₂ : G₂)
    (pubIn : Fin pub → ZMod q) (aS bS : ZMod q) :
    verify pair (setup qap tw g₁ g₂) pubIn
      (simulate qap tw g₁ g₂ pubIn aS bS) :=
  simulator_verify_from_evals pair hGT _ _ _ _ tw g₁ g₂ pubIn aS bS

/-- The blinding map `(r, s) |-> (alpha + U + r*delta, beta + V + s*delta)` is
a bijection on `ZMod q x ZMod q`. When `(r, s)` is uniform, `(A, B)` is
uniform and independent of the witness. -/
theorem blinding_bijective (tw : ToxicWaste (ZMod q)) (U V : ZMod q) :
    Function.Bijective (fun p : ZMod q × ZMod q =>
      (tw.alpha + U + p.1 * tw.delta, tw.beta + V + p.2 * tw.delta)) := by
  have hdelta : tw.delta ≠ 0 := tw.delta_ne_zero
  refine ⟨?_, ?_⟩
  · rintro ⟨r₁, s₁⟩ ⟨r₂, s₂⟩ h
    simp only [Prod.mk.injEq] at h
    have hr : r₁ * tw.delta = r₂ * tw.delta := add_left_cancel h.1
    have hs : s₁ * tw.delta = s₂ * tw.delta := add_left_cancel h.2
    exact Prod.ext (mul_right_cancel₀ hdelta hr) (mul_right_cancel₀ hdelta hs)
  · rintro ⟨aS, bS⟩
    refine ⟨((aS - tw.alpha - U) / tw.delta, (bS - tw.beta - V) / tw.delta), ?_⟩
    simp only [Prod.mk.injEq]
    constructor <;> (field_simp [hdelta]; ring)

/-- Given fixed `(A, B)` and public inputs, the verification equation pins down
the `C` exponent uniquely whenever `e(g₁, g₂) ≠ 1`. -/
theorem verify_unique_C {n pub priv : ℕ}
    (pair : BilinearPairing G₁ G₂ GT) (hGT : ∀ x : GT, x ^ q = 1)
    (uEval vEval wEval : Fin (pub + priv) → ZMod q) (tEval : ZMod q)
    (tw : ToxicWaste (ZMod q)) (g₁ : G₁) (g₂ : G₂)
    (hgen : pair.e g₁ g₂ ≠ 1)
    (pubIn : Fin pub → ZMod q) (A : G₁) (B : G₂) (c₁ c₂ : ZMod q)
    (h₁ : verify pair (setupFromEvals n uEval vEval wEval tEval tw g₁ g₂) pubIn ⟨A, B, c₁ • g₁⟩)
    (h₂ : verify pair (setupFromEvals n uEval vEval wEval tEval tw g₁ g₂) pubIn ⟨A, B, c₂ • g₁⟩) :
    c₁ = c₂ := by
  unfold verify at h₁ h₂
  have heq :
      pair.e (c₁ • g₁) (setupFromEvals n uEval vEval wEval tEval tw g₁ g₂).deltaG2 =
      pair.e (c₂ • g₁) (setupFromEvals n uEval vEval wEval tEval tw g₁ g₂).deltaG2 := by
    exact mul_left_cancel (h₁.symm.trans h₂)
  simp only [setupFromEvals, pair.map_zmod_smul_smul hGT] at heq
  have hmul : c₁ * tw.delta = c₂ * tw.delta := pow_zmod_injective hGT hgen heq
  exact mul_right_cancel₀ tw.delta_ne_zero hmul

/-- An honest proof with blinding `(r, s)` equals the simulator's output at
`aS = alpha + U(x) + r*delta` and `bS = beta + V(x) + s*delta`. Combined with
`blinding_bijective`, real and simulated proofs have the same distribution. -/
theorem real_eq_simulated {n pub priv : ℕ}
    (qap : QAP.Program (ZMod q) n (pub + priv)) (hbd : qap.BoundedDegree)
    (tw : ToxicWaste (ZMod q)) (g₁ : G₁) (g₂ : G₂)
    (pubIn : Fin pub → ZMod q) (privW : Fin priv → ZMod q)
    (h : (ZMod q)[X]) (hsat : qap.Satisfies (fullAssign pubIn privW) h)
    (r s : ZMod q) :
    prove (setup qap tw g₁ g₂) pubIn privW (fun k => h.coeff k.val) r s =
      simulate qap tw g₁ g₂ pubIn
        (tw.alpha + (qap.evalU (fullAssign pubIn privW)).eval tw.x + r * tw.delta)
        (tw.beta + (qap.evalV (fullAssign pubIn privW)).eval tw.x + s * tw.delta) := by
  let a := fullAssign pubIn privW
  let uEval : Fin (pub + priv) → ZMod q := fun i => (qap.u i).eval tw.x
  let vEval : Fin (pub + priv) → ZMod q := fun i => (qap.v i).eval tw.x
  let wEval : Fin (pub + priv) → ZMod q := fun i => (qap.w i).eval tw.x
  let tEval : ZMod q := qap.targetPoly.eval tw.x
  let U : ZMod q := ∑ i, a i * uEval i
  let V : ZMod q := ∑ i, a i * vEval i
  let W : ZMod q := ∑ i, a i * wEval i
  let H : ZMod q := ∑ k : Fin n, h.coeff k.val * tw.x ^ k.val
  let piNum : ZMod q := ∑ i : Fin pub,
    pubIn i * (tw.beta * uEval (Fin.castAdd priv i)
      + tw.alpha * vEval (Fin.castAdd priv i) + wEval (Fin.castAdd priv i))
  let lNum : ZMod q := ∑ j : Fin priv,
    privW j * (tw.beta * uEval (Fin.natAdd pub j)
      + tw.alpha * vEval (Fin.natAdd pub j) + wEval (Fin.natAdd pub j))
  have hU : (qap.evalU a).eval tw.x = U := qap.eval_evalU a tw.x
  have hV : (qap.evalV a).eval tw.x = V := qap.eval_evalV a tw.x
  have hW : (qap.evalW a).eval tw.x = W := qap.eval_evalW a tw.x
  have hH : h.eval tw.x = H := QAP.eval_eq_fin_sum (QAP.quotient_degree_lt hbd hsat) tw.x
  have hQAP : U * V - W = H * tEval := by
    have hev := qap.eval_satisfies hsat tw.x
    rwa [hU, hV, hW, hH] at hev
  have hsplit : piNum + lNum = tw.beta * U + tw.alpha * V + W := by
    have hall :
        piNum + lNum =
          ∑ i : Fin (pub + priv), a i * (tw.beta * uEval i + tw.alpha * vEval i + wEval i) := by
      rw [Fin.sum_univ_add]
      simp [piNum, lNum, a, fullAssign]
    rw [hall]
    simp only [U, V, W, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hdelta : tw.delta ≠ 0 := tw.delta_ne_zero
  simp only [prove, simulate, simulateFromEvals, setup, setupFromEvals, Proof.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · simp only [smul_smul, sum_smul_const, hU, U, a, uEval]
    module
  · simp only [smul_smul, sum_smul_const, hV, V, a, vEval]
    module
  · simp only [smul_smul, sum_smul_const, ← add_smul, ← sub_smul]
    congr 1
    have hL :
        (∑ j : Fin priv, privW j *
          ((tw.beta * uEval (Fin.natAdd pub j)
            + tw.alpha * vEval (Fin.natAdd pub j)
            + wEval (Fin.natAdd pub j)) / tw.delta)) = lNum / tw.delta := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro j _
      ring
    have hHs :
        (∑ k : Fin n, h.coeff k.val * (tw.x ^ k.val * tEval / tw.delta)) =
          H * tEval / tw.delta := by
      rw [Finset.sum_mul, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro k _
      ring
    change (∑ j : Fin priv, privW j *
        ((tw.beta * uEval (Fin.natAdd pub j)
          + tw.alpha * vEval (Fin.natAdd pub j)
          + wEval (Fin.natAdd pub j)) / tw.delta))
      + (∑ k : Fin n, h.coeff k.val * (tw.x ^ k.val * tEval / tw.delta))
      + s * (tw.alpha + U + r * tw.delta)
      + r * (tw.beta + V + s * tw.delta) - r * s * tw.delta =
      ((tw.alpha + (qap.evalU a).eval tw.x + r * tw.delta) *
        (tw.beta + (qap.evalV a).eval tw.x + s * tw.delta) -
        tw.alpha * tw.beta - piNum) / tw.delta
    rw [hL, hHs, hU, hV]
    field_simp [hdelta]
    linear_combination hsplit + hQAP.symm

end Protocol

-- ============================================================================
-- Section 5: Algebraic soundness (coefficient extraction in the AGM / GGM)
-- ============================================================================
--
-- Under the Generic / Algebraic Group Model, a prover that only sees the SRS
-- must form A, B, and C as known linear combinations of the SRS elements:
--
--   A in span_G1 { alpha, beta, delta, x^k, IC_i, L_j, H_k }
--   B in span_G2 { beta, gamma, delta, x^k }
--   C in span_G1 { alpha, beta, delta, x^k, IC_i, L_j, H_k }.
--
-- Treating (alpha, beta, gamma, delta) as formal indeterminates over F[X],
-- multiply the verification equation
--
--   A * B = alpha*beta + PI*gamma + C*delta
--
-- through by gamma * delta to clear denominators. The resulting polynomial
-- identity forces:
--   1. coeff(alpha*beta*gamma*delta):  aAlpha * bBeta = 1
--   2. coeff(alpha*gamma^2*delta):     bGamma = 0
--   3. coeff(beta^2*gamma*delta):      aBeta = 0
--   4. beta^2 and beta terms without gamma*delta:
--        all IC_i, L_j, and H_k contributions in A vanish identically
--   5. coeff(beta*gamma*delta):        bBeta * aX = U(pubIn, cL)
--   6. coeff(alpha*gamma*delta):       aAlpha * bX = V(pubIn, cL)
--   7. coeff(gamma*delta):             aX * bX = W(pubIn, cL) + cH * t
--
-- Multiplying (5) and (6) uses aAlpha * bBeta = 1 to cancel the rescaling
-- factor, giving U * V - W = cH * t: the coefficients `cL` and `cH` extracted
-- directly from C form a valid QAP witness and quotient.

section Soundness

variable {F : Type*} [Field F]

/-- Linear-combination weights chosen by an algebraic prover over all SRS
elements. `aX`, `bX`, `cX` allow arbitrary polynomials in `X` (subsuming
every linear combination of `x^k`, `u_i(x)`, and `v_i(x)`), and `aH`, `cH`
allow arbitrary quotient polynomials multiplying `t(X) / delta`. -/
structure AlgebraicProof (F : Type*) [Field F] (pub priv : ℕ) where
  aAlpha : F
  aBeta : F
  aDelta : F
  aX : F[X]
  aIC : Fin pub → F
  aL : Fin priv → F
  aH : F[X]
  bBeta : F
  bGamma : F
  bDelta : F
  bX : F[X]
  cAlpha : F
  cBeta : F
  cDelta : F
  cX : F[X]
  cIC : Fin pub → F
  cL : Fin priv → F
  cH : F[X]

/-- Exponent vector `(a, b, g, d)` for the monomial `alpha^a * beta^b * gamma^g * delta^d`. -/
private noncomputable def exp4 (a b g d : ℕ) : Fin 4 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm ![a, b, g, d]

private theorem exp4_add (a₁ b₁ g₁ d₁ a₂ b₂ g₂ d₂ : ℕ) :
    exp4 a₁ b₁ g₁ d₁ + exp4 a₂ b₂ g₂ d₂ =
      exp4 (a₁ + a₂) (b₁ + b₂) (g₁ + g₂) (d₁ + d₂) := by
  ext i
  fin_cases i <;> simp [exp4]

private theorem exp4_eq_iff (a₁ b₁ g₁ d₁ a₂ b₂ g₂ d₂ : ℕ) :
    exp4 a₁ b₁ g₁ d₁ = exp4 a₂ b₂ g₂ d₂ ↔
      a₁ = a₂ ∧ b₁ = b₂ ∧ g₁ = g₂ ∧ d₁ = d₂ := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [exp4] using congrArg (fun f => f 0) h
    · simpa [exp4] using congrArg (fun f => f 1) h
    · simpa [exp4] using congrArg (fun f => f 2) h
    · simpa [exp4] using congrArg (fun f => f 3) h
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    rfl

/-- Formal monomial `p * alpha^a * beta^b * gamma^g * delta^d` in
`MvPolynomial (Fin 4) F[X]`. -/
private noncomputable def mon (a b g d : ℕ) (p : F[X]) : MvPolynomial (Fin 4) F[X] :=
  MvPolynomial.monomial (exp4 a b g d) p

private theorem mon_mul (a₁ b₁ g₁ d₁ a₂ b₂ g₂ d₂ : ℕ) (p q : F[X]) :
    mon a₁ b₁ g₁ d₁ p * mon a₂ b₂ g₂ d₂ q =
      mon (a₁ + a₂) (b₁ + b₂) (g₁ + g₂) (d₁ + d₂) (p * q) := by
  simp only [mon, MvPolynomial.monomial_mul, exp4_add]

private theorem coeff_mon (a b g d a' b' g' d' : ℕ) (p : F[X]) :
    MvPolynomial.coeff (exp4 a b g d) (mon a' b' g' d' p) =
      if a' = a ∧ b' = b ∧ g' = g ∧ d' = d then p else 0 := by
  simp only [mon, MvPolynomial.coeff_monomial, exp4_eq_iff]

/-- Public-wire combination `sum_i f_i * u_i(X)`. -/
noncomputable def pubU {n pub priv : ℕ} (qap : QAP.Program F n (pub + priv))
    (f : Fin pub → F) : F[X] :=
  ∑ i : Fin pub, C (f i) * qap.u (Fin.castAdd priv i)

/-- Public-wire combination `sum_i f_i * v_i(X)`. -/
noncomputable def pubV {n pub priv : ℕ} (qap : QAP.Program F n (pub + priv))
    (f : Fin pub → F) : F[X] :=
  ∑ i : Fin pub, C (f i) * qap.v (Fin.castAdd priv i)

/-- Public-wire combination `sum_i f_i * w_i(X)`. -/
noncomputable def pubW {n pub priv : ℕ} (qap : QAP.Program F n (pub + priv))
    (f : Fin pub → F) : F[X] :=
  ∑ i : Fin pub, C (f i) * qap.w (Fin.castAdd priv i)

/-- Private-wire combination `sum_j g_j * u_{pub+j}(X)`. -/
noncomputable def privU {n pub priv : ℕ} (qap : QAP.Program F n (pub + priv))
    (g : Fin priv → F) : F[X] :=
  ∑ j : Fin priv, C (g j) * qap.u (Fin.natAdd pub j)

/-- Private-wire combination `sum_j g_j * v_{pub+j}(X)`. -/
noncomputable def privV {n pub priv : ℕ} (qap : QAP.Program F n (pub + priv))
    (g : Fin priv → F) : F[X] :=
  ∑ j : Fin priv, C (g j) * qap.v (Fin.natAdd pub j)

/-- Private-wire combination `sum_j g_j * w_{pub+j}(X)`. -/
noncomputable def privWPoly {n pub priv : ℕ} (qap : QAP.Program F n (pub + priv))
    (g : Fin priv → F) : F[X] :=
  ∑ j : Fin priv, C (g j) * qap.w (Fin.natAdd pub j)

private theorem pubU_add_privU {n pub priv : ℕ} (qap : QAP.Program F n (pub + priv))
    (pubIn : Fin pub → F) (privW : Fin priv → F) :
    pubU qap pubIn + privU qap privW = qap.evalU (fullAssign pubIn privW) := by
  simp only [QAP.Program.evalU, Fin.sum_univ_add, pubU, privU, fullAssign,
    Fin.addCases_left, Fin.addCases_right]

private theorem pubV_add_privV {n pub priv : ℕ} (qap : QAP.Program F n (pub + priv))
    (pubIn : Fin pub → F) (privW : Fin priv → F) :
    pubV qap pubIn + privV qap privW = qap.evalV (fullAssign pubIn privW) := by
  simp only [QAP.Program.evalV, Fin.sum_univ_add, pubV, privV, fullAssign,
    Fin.addCases_left, Fin.addCases_right]

private theorem pubW_add_privW {n pub priv : ℕ} (qap : QAP.Program F n (pub + priv))
    (pubIn : Fin pub → F) (privW : Fin priv → F) :
    pubW qap pubIn + privWPoly qap privW = qap.evalW (fullAssign pubIn privW) := by
  simp only [QAP.Program.evalW, Fin.sum_univ_add, pubW, privWPoly, fullAssign,
    Fin.addCases_left, Fin.addCases_right]

/-- Formal numerator `gamma * delta * A` of an algebraic proof's `G₁` element
as a polynomial in `(alpha, beta, gamma, delta)` with coefficients in `F[X]`. -/
noncomputable def formalANum [DecidableEq F] {n pub priv : ℕ}
    (qap : QAP.Program F n (pub + priv))
    (P : AlgebraicProof F pub priv) : MvPolynomial (Fin 4) F[X] :=
  mon 1 0 1 1 (C P.aAlpha)
  + mon 0 1 1 1 (C P.aBeta)
  + mon 0 0 1 2 (C P.aDelta)
  + mon 0 0 1 1 P.aX
  + mon 0 1 0 1 (pubU qap P.aIC)
  + mon 1 0 0 1 (pubV qap P.aIC)
  + mon 0 0 0 1 (pubW qap P.aIC)
  + mon 0 1 1 0 (privU qap P.aL)
  + mon 1 0 1 0 (privV qap P.aL)
  + mon 0 0 1 0 (privWPoly qap P.aL + P.aH * qap.targetPoly)

/-- Formal `G₂` element `B` as a polynomial in `(alpha, beta, gamma, delta)`
over `F[X]`. -/
noncomputable def formalB (P : AlgebraicProof F pub priv) : MvPolynomial (Fin 4) F[X] :=
  mon 0 1 0 0 (C P.bBeta)
  + mon 0 0 1 0 (C P.bGamma)
  + mon 0 0 0 1 (C P.bDelta)
  + mon 0 0 0 0 P.bX

/-- Formal numerator `gamma * delta * (alpha*beta + PI*gamma + C*delta)` of the
verification right-hand side. -/
noncomputable def formalRHS [DecidableEq F] {n pub priv : ℕ}
    (qap : QAP.Program F n (pub + priv))
    (pubIn : Fin pub → F) (P : AlgebraicProof F pub priv) : MvPolynomial (Fin 4) F[X] :=
  -- gamma * delta * (alpha * beta + PI * gamma)
  mon 1 1 1 1 1
  + mon 0 1 1 1 (pubU qap pubIn)
  + mon 1 0 1 1 (pubV qap pubIn)
  + mon 0 0 1 1 (pubW qap pubIn)
  -- delta * (gamma * delta * C)
  + mon 1 0 1 2 (C P.cAlpha)
  + mon 0 1 1 2 (C P.cBeta)
  + mon 0 0 1 3 (C P.cDelta)
  + mon 0 0 1 2 P.cX
  + mon 0 1 0 2 (pubU qap P.cIC)
  + mon 1 0 0 2 (pubV qap P.cIC)
  + mon 0 0 0 2 (pubW qap P.cIC)
  + mon 0 1 1 1 (privU qap P.cL)
  + mon 1 0 1 1 (privV qap P.cL)
  + mon 0 0 1 1 (privWPoly qap P.cL + P.cH * qap.targetPoly)

/-- Groth16 algebraic soundness (extraction in the AGM / GGM): if an algebraic
prover's linear combinations satisfy the verification equation identically in
the toxic-waste variables `(alpha, beta, gamma, delta, X)`, then the private
witness `P.cL` and quotient `P.cH` extracted from `C` satisfy the QAP. -/
theorem groth16_algebraic_soundness [DecidableEq F] {n pub priv : ℕ}
    (qap : QAP.Program F n (pub + priv))
    (pubIn : Fin pub → F) (P : AlgebraicProof F pub priv)
    (hver : formalANum qap P * formalB P = formalRHS qap pubIn P) :
    qap.Satisfies (fullAssign pubIn P.cL) P.cH := by
  -- Helper: match the coefficient of `alpha^a * beta^b * gamma^g * delta^d`.
  have hcoeff : ∀ a b g d : ℕ,
      MvPolynomial.coeff (exp4 a b g d) (formalANum qap P * formalB P) =
        MvPolynomial.coeff (exp4 a b g d) (formalRHS qap pubIn P) :=
    fun a b g d => congrArg (MvPolynomial.coeff (exp4 a b g d)) hver
  -- 1. Coefficient of alpha * beta * gamma * delta gives aAlpha * bBeta = 1.
  have h1111 : C P.aAlpha * C P.bBeta = (1 : F[X]) := by
    have h := hcoeff 1 1 1 1
    simp only [formalANum, formalB, formalRHS, add_mul, mul_add, mon_mul,
      MvPolynomial.coeff_add, coeff_mon] at h
    simpa using h
  have hAB_one : P.aAlpha * P.bBeta = 1 := by
    have := congrArg (Polynomial.eval 0) h1111
    simpa using this
  have hA_ne : P.aAlpha ≠ 0 := left_ne_zero_of_mul_eq_one hAB_one
  have hB_ne : P.bBeta ≠ 0 := right_ne_zero_of_mul_eq_one hAB_one
  have hCB_ne : (C P.bBeta : F[X]) ≠ 0 := by simp [hB_ne]
  have hCA_ne : (C P.aAlpha : F[X]) ≠ 0 := by simp [hA_ne]
  -- 2. Coefficient of alpha * gamma^2 * delta forces bGamma = 0.
  have hbGamma : P.bGamma = 0 := by
    have h := hcoeff 1 0 2 1
    simp only [formalANum, formalB, formalRHS, add_mul, mul_add, mon_mul,
      MvPolynomial.coeff_add, coeff_mon] at h
    have h0 : C P.aAlpha * C P.bGamma = (0 : F[X]) := by simpa using h
    have h1 : (C P.bGamma : F[X]) = 0 := (mul_eq_zero.mp h0).resolve_left hCA_ne
    simpa using h1
  -- 3. Coefficient of beta^2 * gamma * delta forces aBeta = 0.
  have haBeta : P.aBeta = 0 := by
    have h := hcoeff 0 2 1 1
    simp only [formalANum, formalB, formalRHS, add_mul, mul_add, mon_mul,
      MvPolynomial.coeff_add, coeff_mon] at h
    have h0 : C P.aBeta * C P.bBeta = (0 : F[X]) := by simpa using h
    have h1 : (C P.aBeta : F[X]) = 0 := (mul_eq_zero.mp h0).resolve_right hCB_ne
    simpa using h1
  -- 4. Eliminate every IC_i, L_j, and H_k contribution from A.
  have haIC_u : pubU qap P.aIC = 0 := by
    have h := hcoeff 0 2 0 1
    simp only [formalANum, formalB, formalRHS, add_mul, mul_add, mon_mul,
      MvPolynomial.coeff_add, coeff_mon] at h
    have h0 : pubU qap P.aIC * C P.bBeta = 0 := by simpa using h
    exact (mul_eq_zero.mp h0).resolve_right hCB_ne
  have haIC_v : pubV qap P.aIC = 0 := by
    have h := hcoeff 1 1 0 1
    simp only [formalANum, formalB, formalRHS, add_mul, mul_add, mon_mul,
      MvPolynomial.coeff_add, coeff_mon] at h
    have h0 : pubV qap P.aIC * C P.bBeta = 0 := by simpa using h
    exact (mul_eq_zero.mp h0).resolve_right hCB_ne
  have haIC_w : pubW qap P.aIC = 0 := by
    have h := hcoeff 0 1 0 1
    simp only [formalANum, formalB, formalRHS, add_mul, mul_add, mon_mul,
      MvPolynomial.coeff_add, coeff_mon, haIC_u] at h
    have h0 : pubW qap P.aIC * C P.bBeta = 0 := by simpa using h
    exact (mul_eq_zero.mp h0).resolve_right hCB_ne
  have haL_u : privU qap P.aL = 0 := by
    have h := hcoeff 0 2 1 0
    simp only [formalANum, formalB, formalRHS, add_mul, mul_add, mon_mul,
      MvPolynomial.coeff_add, coeff_mon] at h
    have h0 : privU qap P.aL * C P.bBeta = 0 := by simpa using h
    exact (mul_eq_zero.mp h0).resolve_right hCB_ne
  have haL_v : privV qap P.aL = 0 := by
    have h := hcoeff 1 1 1 0
    simp only [formalANum, formalB, formalRHS, add_mul, mul_add, mon_mul,
      MvPolynomial.coeff_add, coeff_mon] at h
    have h0 : privV qap P.aL * C P.bBeta = 0 := by simpa using h
    exact (mul_eq_zero.mp h0).resolve_right hCB_ne
  have haL_w : privWPoly qap P.aL + P.aH * qap.targetPoly = 0 := by
    have h := hcoeff 0 1 1 0
    simp only [formalANum, formalB, formalRHS, add_mul, mul_add, mon_mul,
      MvPolynomial.coeff_add, coeff_mon, haL_u, hbGamma] at h
    have h0 : (privWPoly qap P.aL + P.aH * qap.targetPoly) * C P.bBeta = 0 := by
      rw [add_mul]
      simpa using h
    exact (mul_eq_zero.mp h0).resolve_right hCB_ne
  -- 5. Coefficient of beta * gamma * delta pins aX to U(pubIn, cL).
  have hU_eq : P.aX * C P.bBeta = qap.evalU (fullAssign pubIn P.cL) := by
    have h := hcoeff 0 1 1 1
    simp only [formalANum, formalB, formalRHS, add_mul, mul_add, mon_mul,
      MvPolynomial.coeff_add, coeff_mon,
      haBeta, hbGamma, haIC_u, haIC_v, haIC_w, haL_u, haL_v, haL_w] at h
    rw [← pubU_add_privU]
    simpa using h
  -- 6. Coefficient of alpha * gamma * delta pins bX to V(pubIn, cL).
  have hV_eq : C P.aAlpha * P.bX = qap.evalV (fullAssign pubIn P.cL) := by
    have h := hcoeff 1 0 1 1
    simp only [formalANum, formalB, formalRHS, add_mul, mul_add, mon_mul,
      MvPolynomial.coeff_add, coeff_mon,
      haBeta, hbGamma, haIC_u, haIC_v, haIC_w, haL_u, haL_v, haL_w] at h
    rw [← pubV_add_privV]
    simpa using h
  -- 7. Coefficient of gamma * delta gives aX * bX = W(pubIn, cL) + cH * t.
  have hW_eq : P.aX * P.bX =
      qap.evalW (fullAssign pubIn P.cL) + P.cH * qap.targetPoly := by
    have h := hcoeff 0 0 1 1
    simp only [formalANum, formalB, formalRHS, add_mul, mul_add, mon_mul,
      MvPolynomial.coeff_add, coeff_mon,
      haBeta, hbGamma, haIC_u, haIC_v, haIC_w, haL_u, haL_v, haL_w] at h
    rw [← pubW_add_privW, add_assoc]
    simpa using h
  -- Multiply (5) and (6); aAlpha * bBeta = 1 cancels the rescaling factor.
  have hUV : qap.evalU (fullAssign pubIn P.cL) * qap.evalV (fullAssign pubIn P.cL) =
      P.aX * P.bX := by
    rw [← hU_eq, ← hV_eq]
    calc
      P.aX * C P.bBeta * (C P.aAlpha * P.bX)
          = (C P.aAlpha * C P.bBeta) * (P.aX * P.bX) := by ring
      _ = 1 * (P.aX * P.bX) := by rw [h1111]
      _ = P.aX * P.bX := one_mul _
  -- Assemble U * V - W = cH * t.
  rw [QAP.Program.Satisfies, QAP.Program.remainderPoly, hUV, hW_eq]
  ring

end Soundness

-- ============================================================================
-- Section 6: Sizes, security assumptions, and scope
-- ============================================================================

/-- Number of G1 elements in a Groth16 proof (A and C), independent of circuit size. -/
def proofG1Elements : ℕ := 2

/-- Number of G2 elements in a Groth16 proof (B), independent of circuit size. -/
def proofG2Elements : ℕ := 1

/-- Total group elements in a Groth16 proof: always 3. -/
def proofGroupElements : ℕ := proofG1Elements + proofG2Elements

/-- Number of runtime pairings computed by the verifier when `e(alpha*G1, beta*G2)`
is precomputed in the verification key. -/
def verifierPairings : ℕ := 3

example : proofGroupElements = 3 := by decide
example : verifierPairings = 3 := by decide

-- Proof size and verification cost:
--   * Proof size is constant: 2 elements of G1 + 1 element of G2 (around
--     128 to 192 bytes on BN254 or BLS12-381), regardless of circuit size.
--   * Verification takes 3 pairings (plus one precomputed pairing
--     e(alpha*G1, beta*G2)) and one multi-scalar multiplication of length
--     `pub` in G1.
--   * Proving cost scales linearly in the number of wires and quasi-linearly
--     (FFT) in the number of constraints n to compute the quotient h(X).
--
-- Security assumptions and subtleties not formalized here:
--   * Pairing-friendly curves: G1, G2, GT are instantiated on a curve such as
--     BN254 or BLS12-381 where discrete logs are hard and the pairing is
--     asymmetric (type 3).
--   * Soundness model: §5 proves the algebraic core under the assumption that
--     the prover outputs linear combinations of the SRS elements (GGM / AGM).
--     Reducing a black-box PPT adversary to that algebraic form is the
--     cryptographic assumption of Groth16.
--   * Trusted setup: the setup is circuit-specific; in practice toxic waste is
--     generated by a multi-party computation (Powers of Tau + phase 2) so
--     soundness holds if at least one participant destroys their share.
--   * Malleability: for any c != 0, (c*A, c^-1*B, C) also passes verification
--     for the same statement, so plain Groth16 is malleable (not
--     simulation-extractable without additional structure).

end Groth16
