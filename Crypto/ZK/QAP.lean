import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic
import Algebra.Ring.RootsInterpolation

-- ============================================================================
-- R1CS and Quadratic Arithmetic Programs (QAP)
-- ============================================================================
--
-- Pairing-based SNARKs such as Groth16 do not prove arithmetic circuits
-- directly. First, a circuit is flattened into a rank-1 constraint system
-- (R1CS), and then the R1CS is interpolated into a single polynomial
-- divisibility check called a Quadratic Arithmetic Program (QAP):
--
--   arithmetic circuit
--     |  one row per multiplication gate (additions are linear combinations)
--     v
--   R1CS:  <u_k, a> * <v_k, a> = <w_k, a>   for k = 0, ..., n - 1
--     |  Lagrange interpolation at distinct domain points r_0, ..., r_{n-1}
--     v
--   QAP:   U(X) * V(X) - W(X) = h(X) * t(X)
--          where t(X) = prod_k (X - r_k)
--
-- Why this helps: instead of checking n separate gate equations, a verifier
-- can check one polynomial identity at a single secret point (Groth16) or
-- random point (PLONK).
--
-- Prerequisites: Algebra/Ring/RootsInterpolation.lean (Lagrange interpolation
-- and the general vanishing-polynomial divisibility criterion).
--
--   §1  Rank-1 constraint systems (R1CS)
--   §2  Quadratic arithmetic programs (QAP)
--   §3  Compiling R1CS to QAP and the equivalence theorem
--   §4  Quotient degree bound and evaluation expansion
-- ============================================================================

namespace QAP

open Polynomial

-- ============================================================================
-- Section 1: Rank-1 constraint systems (R1CS)
-- ============================================================================
--
-- An R1CS over a field F with n constraints and m wires consists of three
-- n-by-m matrices (stored as rows uRow, vRow, wRow). A wire assignment
-- a : Fin m -> F satisfies the system when every constraint k satisfies
--
--   <uRow k, a> * <vRow k, a> = <wRow k, a>.
--
-- By convention wire 0 is fixed to the constant 1 so affine terms (like
-- x + 5) fit inside the inner products; additions cost zero constraints.

/-- Inner product of two length-`m` vectors over `F`. -/
def inner {F : Type*} [Semiring F] {m : ℕ} (r a : Fin m → F) : F :=
  ∑ i : Fin m, r i * a i

/-- A rank-1 constraint system with `n` constraints and `m` wires. -/
structure R1CS (F : Type*) (n m : ℕ) where
  uRow : Fin n → Fin m → F
  vRow : Fin n → Fin m → F
  wRow : Fin n → Fin m → F

/-- An assignment `a` satisfies `r1cs` when every rank-1 constraint holds. -/
def R1CS.Satisfies {F : Type*} [Semiring F] {n m : ℕ}
    (r1cs : R1CS F n m) (a : Fin m → F) : Prop :=
  ∀ k : Fin n, inner (r1cs.uRow k) a * inner (r1cs.vRow k) a = inner (r1cs.wRow k) a

-- ============================================================================
-- Section 2: Quadratic arithmetic programs (QAP)
-- ============================================================================
--
-- Fix n distinct evaluation points r_0, ..., r_{n-1} in F. Each wire i gets
-- three polynomials u_i(X), v_i(X), w_i(X). Given a wire assignment a, form
-- the linear combinations
--
--   U(X) = sum_i a_i * u_i(X),
--   V(X) = sum_i a_i * v_i(X),
--   W(X) = sum_i a_i * w_i(X).
--
-- The assignment satisfies the QAP with quotient h(X) when the target
-- (vanishing) polynomial t(X) = prod_k (X - r_k) divides U*V - W:
--
--   U(X) * V(X) - W(X) = h(X) * t(X).

/-- A Quadratic Arithmetic Program with `n` domain points and `m` wires. -/
structure Program (F : Type*) [Field F] (n m : ℕ) where
  domain : Fin n → F
  domain_inj : Function.Injective domain
  u : Fin m → F[X]
  v : Fin m → F[X]
  w : Fin m → F[X]

namespace Program

variable {F : Type*} [Field F] {n m : ℕ}

/-- The finite set of QAP domain points `{r_0, ..., r_{n-1}}`. -/
def domainSet [DecidableEq F] (qap : Program F n m) : Finset F :=
  Finset.univ.image qap.domain

/-- The cardinality of `domainSet` is `n`, since `domain` is injective. -/
theorem card_domainSet [DecidableEq F] (qap : Program F n m) : qap.domainSet.card = n := by
  rw [domainSet, Finset.card_image_of_injective _ qap.domain_inj, Finset.card_univ, Fintype.card_fin]

/-- The target (vanishing) polynomial `t(X) = prod_k (X - r_k)`. -/
noncomputable def targetPoly [DecidableEq F] (qap : Program F n m) : F[X] :=
  vanishing qap.domainSet

theorem targetPoly_ne_zero [DecidableEq F] (qap : Program F n m) : qap.targetPoly ≠ 0 :=
  vanishing_ne_zero qap.domainSet

theorem natDegree_targetPoly [DecidableEq F] (qap : Program F n m) :
    qap.targetPoly.natDegree = n := by
  rw [targetPoly, natDegree_vanishing, card_domainSet]

/-- The left witness polynomial `U(X) = sum_i a_i * u_i(X)`. -/
noncomputable def evalU (qap : Program F n m) (a : Fin m → F) : F[X] :=
  ∑ i : Fin m, C (a i) * qap.u i

/-- The right witness polynomial `V(X) = sum_i a_i * v_i(X)`. -/
noncomputable def evalV (qap : Program F n m) (a : Fin m → F) : F[X] :=
  ∑ i : Fin m, C (a i) * qap.v i

/-- The output witness polynomial `W(X) = sum_i a_i * w_i(X)`. -/
noncomputable def evalW (qap : Program F n m) (a : Fin m → F) : F[X] :=
  ∑ i : Fin m, C (a i) * qap.w i

/-- The constraint discrepancy `U(X) * V(X) - W(X)`. -/
noncomputable def remainderPoly (qap : Program F n m) (a : Fin m → F) : F[X] :=
  qap.evalU a * qap.evalV a - qap.evalW a

/-- Wire assignment `a` and quotient `h` satisfy the QAP when
`U(X) * V(X) - W(X) = h(X) * t(X)`. -/
def Satisfies [DecidableEq F] (qap : Program F n m) (a : Fin m → F) (h : F[X]) : Prop :=
  qap.remainderPoly a = h * qap.targetPoly

/-- Evaluation of `evalU` at any field point `x`. -/
theorem eval_evalU (qap : Program F n m) (a : Fin m → F) (x : F) :
    (qap.evalU a).eval x = ∑ i : Fin m, a i * (qap.u i).eval x := by
  simp [evalU, eval_finset_sum, eval_mul, eval_C]

/-- Evaluation of `evalV` at any field point `x`. -/
theorem eval_evalV (qap : Program F n m) (a : Fin m → F) (x : F) :
    (qap.evalV a).eval x = ∑ i : Fin m, a i * (qap.v i).eval x := by
  simp [evalV, eval_finset_sum, eval_mul, eval_C]

/-- Evaluation of `evalW` at any field point `x`. -/
theorem eval_evalW (qap : Program F n m) (a : Fin m → F) (x : F) :
    (qap.evalW a).eval x = ∑ i : Fin m, a i * (qap.w i).eval x := by
  simp [evalW, eval_finset_sum, eval_mul, eval_C]

/-- Pointwise evaluation of a QAP satisfaction identity at `x`:
`U(x) * V(x) - W(x) = h(x) * t(x)`. -/
theorem eval_satisfies [DecidableEq F] {qap : Program F n m} {a : Fin m → F} {h : F[X]}
    (hsat : qap.Satisfies a h) (x : F) :
    (qap.evalU a).eval x * (qap.evalV a).eval x - (qap.evalW a).eval x =
      h.eval x * qap.targetPoly.eval x := by
  have hev := congrArg (Polynomial.eval x) hsat
  simpa [remainderPoly, eval_sub, eval_mul] using hev

/-- A QAP has bounded wire degrees when every `u_i, v_i, w_i` has degree `< n`. -/
def BoundedDegree (qap : Program F n m) : Prop :=
  (∀ i, (qap.u i).degree < n) ∧
  (∀ i, (qap.v i).degree < n) ∧
  (∀ i, (qap.w i).degree < n)

end Program

-- ============================================================================
-- Section 3: Compiling R1CS to QAP and the equivalence theorem
-- ============================================================================
--
-- For each wire i, interpolate the i-th column of each R1CS matrix over the
-- chosen domain points r_0, ..., r_{n-1}. Then at every domain point r_k:
--
--   U(r_k) = <uRow k, a>,   V(r_k) = <vRow k, a>,   W(r_k) = <wRow k, a>.
--
-- Hence R1CS satisfaction says U*V - W vanishes on every r_k, which by
-- `vanishing_dvd_iff` holds if and only if t(X) divides U*V - W.

section Compilation

variable {F : Type*} [Field F] {n m : ℕ}

/-- Compile an `R1CS` over an injective evaluation domain into a `Program`
using Lagrange interpolation. -/
noncomputable def ofR1CS (r1cs : R1CS F n m) (domain : Fin n → F)
    (hinj : Function.Injective domain) : Program F n m where
  domain := domain
  domain_inj := hinj
  u i := Lagrange.interpolate Finset.univ domain (fun k => r1cs.uRow k i)
  v i := Lagrange.interpolate Finset.univ domain (fun k => r1cs.vRow k i)
  w i := Lagrange.interpolate Finset.univ domain (fun k => r1cs.wRow k i)

theorem ofR1CS_eval_u (r1cs : R1CS F n m) (domain : Fin n → F)
    (hinj : Function.Injective domain) (i : Fin m) (k : Fin n) :
    ((ofR1CS r1cs domain hinj).u i).eval (domain k) = r1cs.uRow k i :=
  Lagrange.eval_interpolate_at_node _ (hinj.injOn) (Finset.mem_univ k)

theorem ofR1CS_eval_v (r1cs : R1CS F n m) (domain : Fin n → F)
    (hinj : Function.Injective domain) (i : Fin m) (k : Fin n) :
    ((ofR1CS r1cs domain hinj).v i).eval (domain k) = r1cs.vRow k i :=
  Lagrange.eval_interpolate_at_node _ (hinj.injOn) (Finset.mem_univ k)

theorem ofR1CS_eval_w (r1cs : R1CS F n m) (domain : Fin n → F)
    (hinj : Function.Injective domain) (i : Fin m) (k : Fin n) :
    ((ofR1CS r1cs domain hinj).w i).eval (domain k) = r1cs.wRow k i :=
  Lagrange.eval_interpolate_at_node _ (hinj.injOn) (Finset.mem_univ k)

theorem ofR1CS_eval_evalU (r1cs : R1CS F n m) (domain : Fin n → F)
    (hinj : Function.Injective domain) (a : Fin m → F) (k : Fin n) :
    ((ofR1CS r1cs domain hinj).evalU a).eval (domain k) = inner (r1cs.uRow k) a := by
  rw [Program.eval_evalU]
  simp only [ofR1CS_eval_u, inner, mul_comm]

theorem ofR1CS_eval_evalV (r1cs : R1CS F n m) (domain : Fin n → F)
    (hinj : Function.Injective domain) (a : Fin m → F) (k : Fin n) :
    ((ofR1CS r1cs domain hinj).evalV a).eval (domain k) = inner (r1cs.vRow k) a := by
  rw [Program.eval_evalV]
  simp only [ofR1CS_eval_v, inner, mul_comm]

theorem ofR1CS_eval_evalW (r1cs : R1CS F n m) (domain : Fin n → F)
    (hinj : Function.Injective domain) (a : Fin m → F) (k : Fin n) :
    ((ofR1CS r1cs domain hinj).evalW a).eval (domain k) = inner (r1cs.wRow k) a := by
  rw [Program.eval_evalW]
  simp only [ofR1CS_eval_w, inner, mul_comm]

/-- Interpolated QAP wire polynomials automatically have degree `< n`. -/
theorem ofR1CS_boundedDegree (r1cs : R1CS F n m) (domain : Fin n → F)
    (hinj : Function.Injective domain) :
    (ofR1CS r1cs domain hinj).BoundedDegree := by
  refine ⟨?_, ?_, ?_⟩ <;> intro i
  · have h := Lagrange.degree_interpolate_lt (s := Finset.univ)
      (fun k => r1cs.uRow k i) hinj.injOn
    simpa [Finset.card_univ, Fintype.card_fin] using h
  · have h := Lagrange.degree_interpolate_lt (s := Finset.univ)
      (fun k => r1cs.vRow k i) hinj.injOn
    simpa [Finset.card_univ, Fintype.card_fin] using h
  · have h := Lagrange.degree_interpolate_lt (s := Finset.univ)
      (fun k => r1cs.wRow k i) hinj.injOn
    simpa [Finset.card_univ, Fintype.card_fin] using h

/-- Main R1CS-to-QAP equivalence theorem: an assignment `a` satisfies the R1CS
if and only if there exists a quotient polynomial `h` satisfying the compiled
QAP. -/
theorem r1cs_satisfies_iff_qap [DecidableEq F] (r1cs : R1CS F n m) (domain : Fin n → F)
    (hinj : Function.Injective domain) (a : Fin m → F) :
    r1cs.Satisfies a ↔ ∃ h : F[X], (ofR1CS r1cs domain hinj).Satisfies a h := by
  have hdiv : (ofR1CS r1cs domain hinj).targetPoly ∣ (ofR1CS r1cs domain hinj).remainderPoly a ↔
      ∃ h : F[X], (ofR1CS r1cs domain hinj).Satisfies a h := by
    constructor
    · rintro ⟨h, hh⟩
      exact ⟨h, by rw [Program.Satisfies, hh, mul_comm]⟩
    · rintro ⟨h, hh⟩
      exact ⟨h, by rw [hh, mul_comm]⟩
  rw [← hdiv, Program.targetPoly, vanishing_dvd_iff]
  constructor
  · intro hsat s hs
    rw [Program.domainSet, Finset.mem_image] at hs
    rcases hs with ⟨k, -, rfl⟩
    change ((ofR1CS r1cs domain hinj).remainderPoly a).eval (domain k) = 0
    simp only [Program.remainderPoly, eval_sub, eval_mul,
      ofR1CS_eval_evalU, ofR1CS_eval_evalV, ofR1CS_eval_evalW]
    exact sub_eq_zero.mpr (hsat k)
  · intro hvan k
    have hk : domain k ∈ (ofR1CS r1cs domain hinj).domainSet :=
      Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩
    have h0 := hvan (domain k) hk
    simp only [Program.remainderPoly, eval_sub, eval_mul,
      ofR1CS_eval_evalU, ofR1CS_eval_evalV, ofR1CS_eval_evalW] at h0
    exact sub_eq_zero.mp h0

end Compilation

-- ============================================================================
-- Section 4: Quotient degree bound and evaluation expansion
-- ============================================================================
--
-- When every wire polynomial has degree < n, the discrepancy U*V - W has
-- degree <= 2n - 2 (when n >= 1), while t(X) has degree n. Dividing by t(X)
-- therefore yields a quotient h(X) of degree < n (in fact <= n - 2 for
-- n >= 2, and h = 0 for n <= 1).
--
-- Groth16 uses this bound in the SRS: publishing n quotient elements
-- H_k = (x^k * t(x) / delta) * G1 for k = 0, ..., n - 1 suffices to evaluate
-- h(x) * t(x) / delta in the exponent for every valid quotient h.

section DegreeBound

variable {F : Type*} [Field F] {n m : ℕ}

private theorem degree_finset_sum_lt {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → F[X]) (d : ℕ) (hdeg : ∀ i ∈ s, (f i).degree < d) :
    (∑ i ∈ s, f i).degree < d := by
  induction s using Finset.induction_on with
  | empty =>
      simp
  | insert i s hi ih =>
      rw [Finset.sum_insert hi]
      exact lt_of_le_of_lt (Polynomial.degree_add_le _ _)
        (max_lt (hdeg i (Finset.mem_insert_self i s))
          (ih (fun j hj => hdeg j (Finset.mem_insert_of_mem hj))))

private theorem degree_C_mul_lt {c : F} {p : F[X]} {d : ℕ} (hp : p.degree < d) :
    (C c * p).degree < d := by
  by_cases hc : c = 0
  · simp [hc]
  · rw [Polynomial.degree_C_mul hc]
    exact hp

private theorem degree_sum_smul_lt {p : Fin m → F[X]} (a : Fin m → F)
    (hdeg : ∀ i, (p i).degree < n) :
    (∑ i : Fin m, C (a i) * p i).degree < n :=
  degree_finset_sum_lt Finset.univ _ n (fun i _ => degree_C_mul_lt (hdeg i))

private theorem eq_zero_of_degree_lt_zero {p : F[X]} (hp : p.degree < (0 : ℕ)) : p = 0 := by
  by_contra hne
  rw [Polynomial.degree_eq_natDegree hne] at hp
  exact Nat.not_lt_zero _ (WithBot.coe_lt_coe.mp hp)

private theorem natDegree_lt_of_degree_lt {p : F[X]} {d : ℕ} (hd : 0 < d) (hp : p.degree < d) :
    p.natDegree < d := by
  by_cases hp0 : p = 0
  · simpa [hp0] using hd
  · rw [Polynomial.degree_eq_natDegree hp0] at hp
    exact WithBot.coe_lt_coe.mp hp

/-- If every wire polynomial has degree `< n`, then any quotient `h` solving
`U * V - W = h * t` has degree `< n`. -/
theorem quotient_degree_lt [DecidableEq F] {qap : Program F n m} (hbd : qap.BoundedDegree)
    {a : Fin m → F} {h : F[X]} (hsat : qap.Satisfies a h) :
    h.degree < n := by
  by_cases hh : h = 0
  · subst hh
    simp
  · have hU : (qap.evalU a).degree < n := degree_sum_smul_lt a hbd.1
    have hV : (qap.evalV a).degree < n := degree_sum_smul_lt a hbd.2.1
    have hW : (qap.evalW a).degree < n := degree_sum_smul_lt a hbd.2.2
    have hn : 0 < n := by
      by_contra hle
      have h0 : n = 0 := Nat.eq_zero_of_not_pos hle
      have hU0 : qap.evalU a = 0 := eq_zero_of_degree_lt_zero (by rwa [← h0])
      have hV0 : qap.evalV a = 0 := eq_zero_of_degree_lt_zero (by rwa [← h0])
      have hW0 : qap.evalW a = 0 := eq_zero_of_degree_lt_zero (by rwa [← h0])
      have hrem : qap.remainderPoly a = 0 := by
        simp [Program.remainderPoly, hU0, hV0, hW0]
      rw [Program.Satisfies, hrem] at hsat
      exact hh ((mul_eq_zero.mp hsat.symm).resolve_right qap.targetPoly_ne_zero)
    have hU_nat : (qap.evalU a).natDegree < n := natDegree_lt_of_degree_lt hn hU
    have hV_nat : (qap.evalV a).natDegree < n := natDegree_lt_of_degree_lt hn hV
    have hW_nat : (qap.evalW a).natDegree < n := natDegree_lt_of_degree_lt hn hW
    have hrem_le : (qap.remainderPoly a).natDegree < n + n := by
      unfold Program.remainderPoly
      have hmul : (qap.evalU a * qap.evalV a).natDegree < n + n := by
        calc
          (qap.evalU a * qap.evalV a).natDegree
              ≤ (qap.evalU a).natDegree + (qap.evalV a).natDegree :=
                Polynomial.natDegree_mul_le
          _ < n + n := Nat.add_lt_add hU_nat hV_nat
      have hW_lt : (qap.evalW a).natDegree < n + n := lt_of_lt_of_le hW_nat (Nat.le_add_right n n)
      exact lt_of_le_of_lt (Polynomial.natDegree_sub_le _ _) (max_lt hmul hW_lt)
    have hht : (h * qap.targetPoly).natDegree = h.natDegree + n := by
      rw [Polynomial.natDegree_mul hh qap.targetPoly_ne_zero, qap.natDegree_targetPoly]
    have hh_nat : h.natDegree < n := by
      rw [hsat, hht] at hrem_le
      omega
    rw [Polynomial.degree_eq_natDegree hh]
    exact WithBot.coe_lt_coe.mpr hh_nat

/-- Any polynomial `h` with `h.degree < n` evaluates at `x` as the `Fin n`
sum `sum_{k : Fin n} h.coeff k * x ^ k`. -/
theorem eval_eq_fin_sum {h : F[X]} (hdeg : h.degree < n) (x : F) :
    h.eval x = ∑ k : Fin n, h.coeff k.val * x ^ k.val := by
  by_cases hh : h = 0
  · subst hh
    simp
  · have hnat : h.natDegree < n := by
      rw [Polynomial.degree_eq_natDegree hh] at hdeg
      exact WithBot.coe_lt_coe.mp hdeg
    rw [Polynomial.eval_eq_sum_range' hnat, ← Fin.sum_univ_eq_sum_range]

end DegreeBound

end QAP
