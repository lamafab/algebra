import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic
import Crypto.Pairings
import Crypto.ZK.R1CS
import Crypto.ZK.QAP
import Crypto.ZK.Groth16

-- ============================================================================
-- Groth16 end-to-end example: x^3 + x + 5 = y over ZMod 101
-- ============================================================================
--
-- This file runs the full Groth16 pipeline concretely using the toy pairing
-- `mulPairing 101` from Crypto/Pairings.lean:
--
--   statement:  "I know a secret x such that x^3 + x + 5 = y"
--   public:     1 (constant wire), y = 35
--   witness:    x = 3, v1 = x*x = 9, v2 = v1*x = 27
--
-- Flattened into 3 R1CS constraints on 5 wires a = (1, y, x, v1, v2):
--   gate 0 (domain point 1):  x * x = v1
--   gate 1 (domain point 2):  v1 * x = v2
--   gate 2 (domain point 3):  (v2 + x + 5) * 1 = y
--
-- Interpolating over {1, 2, 3} gives degree-2 QAP polynomials, the cubic
-- vanishing polynomial t(X) = (X - 1)(X - 2)(X - 3), and the non-constant
-- quotient h(X) = -10*X - 6.
--
--   §1  The R1CS circuit and its satisfying assignment
--   §2  Explicit QAP polynomials and the divisibility identity U*V - W = h*t
--   §3  Trusted setup, honest proving with blinding, and verification
--   §4  Rejecting tampered statements and proofs
--   §5  Why toxic waste must be destroyed: forging a proof for a false claim
--
-- Reminder: `mulPairing 101` exercises the exact pairing algebra with `decide`
-- and `native_decide`, but has no discrete-log hardness.

namespace Examples.Groth16

open Polynomial
open QAP
open _root_.Groth16

abbrev F := ZMod 101

instance : Fact (Nat.Prime 101) := ⟨by norm_num⟩

-- ============================================================================
-- Section 1: The R1CS circuit and its satisfying assignment
-- ============================================================================

/-- 3-constraint, 5-wire R1CS for `x^3 + x + 5 = y`.
Wire order: `[1, y, x, v1, v2]`. -/
def cubicR1CS : R1CS F 3 5 where
  uRow := ![
    ![0, 0, 1, 0, 0],  -- x
    ![0, 0, 0, 1, 0],  -- v1
    ![5, 0, 1, 0, 1]   -- 5 + x + v2
  ]
  vRow := ![
    ![0, 0, 1, 0, 0],  -- x
    ![0, 0, 1, 0, 0],  -- x
    ![1, 0, 0, 0, 0]   -- 1
  ]
  wRow := ![
    ![0, 0, 0, 1, 0],  -- v1
    ![0, 0, 0, 0, 1],  -- v2
    ![0, 1, 0, 0, 0]   -- y
  ]

/-- Public inputs `[1, 35]` (constant 1 and claimed output `y = 35`). -/
def pubIn : Fin 2 → F := ![1, 35]

/-- Private witness `[3, 9, 27]` (`x = 3`, `v1 = 9`, `v2 = 27`). -/
def privW : Fin 3 → F := ![3, 9, 27]

/-- Combined 5-wire assignment `[1, 35, 3, 9, 27]`. -/
def witness : Fin 5 → F := fullAssign pubIn privW

/-- The witness satisfies all three R1CS constraints. -/
theorem cubicR1CS_satisfied : cubicR1CS.Satisfies witness := by
  intro k
  fin_cases k <;> decide

/-- The hand-written matrices above match the mechanical compiler output in
`Crypto/ZK/R1CS.lean` on every row, and `witness` matches `compileWitness`. -/
example :
    (∀ k : Fin 3, cubicR1CS.uRow k = (R1CS.compileExpr R1CS.cubicExpr).uRow k) ∧
    (∀ k : Fin 3, cubicR1CS.vRow k = (R1CS.compileExpr R1CS.cubicExpr).vRow k) ∧
    (∀ k : Fin 3, cubicR1CS.wRow k = (R1CS.compileExpr R1CS.cubicExpr).wRow k) ∧
    witness = R1CS.compileWitness R1CS.cubicExpr ![3] := by
  decide

/-- Claiming `y = 36` with the same private wires fails the third constraint. -/
example : ¬ cubicR1CS.Satisfies (fullAssign ![1, 36] privW) := by
  intro h
  have h2 := h 2
  revert h2
  decide

-- ============================================================================
-- Section 2: Explicit QAP polynomials and U*V - W = h*t
-- ============================================================================
--
-- Over domain {1, 2, 3} in ZMod 101 (where 2^-1 = 51), the three Lagrange
-- basis polynomials are:
--
--   L0(X) = 51 * (X - 2) * (X - 3)
--   L1(X) = -(X - 1) * (X - 3)
--   L2(X) = 51 * (X - 1) * (X - 2)

/-- Evaluation domain `r = [1, 2, 3]`. -/
def domain : Fin 3 → F := ![1, 2, 3]

theorem domain_injective : Function.Injective domain := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [domain] <;> contradiction

/-- Lagrange basis polynomials for `{1, 2, 3}` over `ZMod 101`. -/
noncomputable def L0 : F[X] := C 51 * (X - C 2) * (X - C 3)
noncomputable def L1 : F[X] := -(X - C 1) * (X - C 3)
noncomputable def L2 : F[X] := C 51 * (X - C 1) * (X - C 2)

/-- Explicit QAP for `cubicR1CS`, built directly from the Lagrange basis. -/
noncomputable def cubicQAP : QAP.Program F 3 (2 + 3) where
  domain := domain
  domain_inj := domain_injective
  u := ![C 5 * L2, 0, L0 + L2, L1, L2]
  v := ![L2, 0, L0 + L1, 0, 0]
  w := ![0, L2, 0, L0, L1]

/-- The explicit QAP matches the `ofR1CS` compilation on every wire (by
evaluating at the three domain points, since all polynomials have degree < 3). -/
theorem cubicQAP_targetPoly :
    cubicQAP.targetPoly = (X - C 1) * (X - C 2) * (X - C 3) := by
  have hset : cubicQAP.domainSet = ({1, 2, 3} : Finset F) := by
    ext x
    simp [QAP.Program.domainSet, cubicQAP, domain, Fin.exists_fin_succ, eq_comm]
  rw [QAP.Program.targetPoly, hset, vanishing]
  have h12 : (1 : F) ∉ ({2, 3} : Finset F) := by decide
  have h23 : (2 : F) ∉ ({3} : Finset F) := by decide
  rw [Finset.prod_insert h12, Finset.prod_insert h23, Finset.prod_singleton]
  ring

/-- The quotient polynomial `h(X) = -10*X - 6` (coefficients `[-6, -10, 0]`). -/
noncomputable def hPoly : F[X] := C (-10) * X + C (-6)

/-- Exact polynomial identity `U(X) * V(X) - W(X) = h(X) * t(X)`. -/
theorem cubicQAP_satisfied : cubicQAP.Satisfies witness hPoly := by
  have h101 : (101 : F[X]) = 0 := by
    rw [← map_ofNat C 101]
    have h0 : (101 : F) = 0 := by decide
    rw [h0, map_zero]
  have hL0 : L0 = 51 * X ^ 2 + 48 * X + 3 := by
    unfold L0
    simp only [map_ofNat]
    linear_combination (-3 * X + 3) * h101
  have hL1 : L1 = -X ^ 2 + 4 * X - 3 := by
    unfold L1
    simp only [map_ofNat, map_one]
    ring
  have hL2 : L2 = 51 * X ^ 2 + 49 * X + 1 := by
    unfold L2
    simp only [map_ofNat, map_one]
    linear_combination (-2 * X + 1) * h101
  have hU : cubicQAP.evalU witness = 10 * X ^ 2 - 24 * X + 17 := by
    rw [QAP.Program.evalU, Fin.sum_univ_add, Fin.sum_univ_two, Fin.sum_univ_three]
    simp only [witness, fullAssign, Fin.addCases_left, Fin.addCases_right, pubIn, privW,
      cubicQAP, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    change C 1 * (C 5 * L2) + C 35 * 0 + (C 3 * (L0 + L2) + C 9 * L1 + C 27 * L2) = _
    rw [hL0, hL1, hL2]
    simp only [map_ofNat, map_one]
    linear_combination (19 * X ^ 2 + 19 * X) * h101
  have hV : cubicQAP.evalV witness = -X ^ 2 + 3 * X + 1 := by
    rw [QAP.Program.evalV, Fin.sum_univ_add, Fin.sum_univ_two, Fin.sum_univ_three]
    simp only [witness, fullAssign, Fin.addCases_left, Fin.addCases_right, pubIn, privW,
      cubicQAP, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    change C 1 * L2 + C 35 * 0 + (C 3 * (L0 + L1) + C 9 * 0 + C 27 * 0) = _
    rw [hL0, hL1, hL2]
    simp only [map_ofNat, map_one]
    linear_combination (2 * X ^ 2 + 2 * X) * h101
  have hW : cubicQAP.evalW witness = -5 * X ^ 2 + 33 * X - 19 := by
    rw [QAP.Program.evalW, Fin.sum_univ_add, Fin.sum_univ_two, Fin.sum_univ_three]
    simp only [witness, fullAssign, Fin.addCases_left, Fin.addCases_right, pubIn, privW,
      cubicQAP, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    change C 1 * 0 + C 35 * L2 + (C 3 * 0 + C 9 * L0 + C 27 * L1) = _
    rw [hL0, hL1, hL2]
    simp only [map_ofNat, map_one]
    linear_combination (22 * X ^ 2 + 22 * X) * h101
  rw [QAP.Program.Satisfies, QAP.Program.remainderPoly, hU, hV, hW,
    cubicQAP_targetPoly, hPoly]
  simp only [map_neg, map_ofNat, map_one]
  ring

-- ============================================================================
-- Section 3: Trusted setup, honest proving with blinding, and verification
-- ============================================================================

/-- Concrete toxic waste in `ZMod 101`:
`alpha = 7`, `beta = 11`, `gamma = 13`, `delta = 17`, `x = 5`. -/
def demoTW : ToxicWaste F where
  alpha := 7
  beta := 11
  gamma := 13
  delta := 17
  x := 5
  gamma_ne_zero := by decide
  delta_ne_zero := by decide

/-- Computable evaluations of the Lagrange basis at `x = 5`. -/
def l0At5 : F := 51 * (5 - 2) * (5 - 3)
def l1At5 : F := -(5 - 1) * (5 - 3)
def l2At5 : F := 51 * (5 - 1) * (5 - 2)

/-- Pre-evaluated wire values `u_i(5)`, `v_i(5)`, `w_i(5)` and `t(5)`. -/
def uEval5 : Fin (2 + 3) → F := ![5 * l2At5, 0, l0At5 + l2At5, l1At5, l2At5]
def vEval5 : Fin (2 + 3) → F := ![l2At5, 0, l0At5 + l1At5, 0, 0]
def wEval5 : Fin (2 + 3) → F := ![0, l2At5, 0, l0At5, l1At5]
def tEval5 : F := (5 - 1) * (5 - 2) * (5 - 3)

/-- The computable evaluations match `Polynomial.eval 5` on `cubicQAP`. -/
theorem evals_match_qap :
    (∀ i, (cubicQAP.u i).eval demoTW.x = uEval5 i) ∧
    (∀ i, (cubicQAP.v i).eval demoTW.x = vEval5 i) ∧
    (∀ i, (cubicQAP.w i).eval demoTW.x = wEval5 i) ∧
    cubicQAP.targetPoly.eval demoTW.x = tEval5 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;>
      simp [cubicQAP, uEval5, demoTW, L0, L1, L2, l0At5, l1At5, l2At5]
  · intro i; fin_cases i <;>
      simp [cubicQAP, vEval5, demoTW, L0, L1, L2, l0At5, l1At5, l2At5]
  · intro i; fin_cases i <;>
      simp [cubicQAP, wEval5, demoTW, L0, L1, L2, l0At5, l1At5, l2At5]
  · rw [cubicQAP_targetPoly]
    simp [demoTW, tEval5]

/-- The toy pairing `mulPairing 101` with generators `g1 = 1`, `g2 = 1`. -/
def pair101 := mulPairing 101

/-- Concrete SRS built from the evaluated QAP and toxic waste. -/
def demoSRS : SRS F F 3 2 3 :=
  setupFromEvals 3 uEval5 vEval5 wEval5 tEval5 demoTW (1 : F) (1 : F)

/-- Coefficients of `h(X) = -6 - 10*X + 0*X^2`. -/
def hCoeffs : Fin 3 → F := ![-6, -10, 0]

/-- Honest proof with nonzero blinding scalars `r = 19`, `s = 23`. -/
def honestProof : Proof F F :=
  prove demoSRS pubIn privW hCoeffs 19 23

/-- The honest proof passes the single pairing verification equation. -/
example : verify pair101 demoSRS pubIn honestProof := by
  unfold verify pair101 demoSRS honestProof
  decide

/-- Different blinding scalars `(r, s) = (41, 59)` give a distinct proof that
also verifies (zero-knowledge randomization). -/
def honestProof2 : Proof F F :=
  prove demoSRS pubIn privW hCoeffs 41 59

example : honestProof.A ≠ honestProof2.A ∧ honestProof.B ≠ honestProof2.B := by
  decide

example : verify pair101 demoSRS pubIn honestProof2 := by
  unfold verify pair101 demoSRS honestProof2
  decide

-- ============================================================================
-- Section 4: Rejecting tampered statements and proofs
-- ============================================================================

/-- Reusing the honest proof for a different public output `y = 36` fails. -/
example : ¬ verify pair101 demoSRS ![(1 : F), 36] honestProof := by
  unfold verify pair101 demoSRS honestProof
  decide

/-- Perturbing `C` by `+ 1` breaks verification. -/
example : ¬ verify pair101 demoSRS pubIn ⟨honestProof.A, honestProof.B, honestProof.C + 1⟩ := by
  unfold verify pair101 demoSRS honestProof
  decide

-- ============================================================================
-- Section 5: Why toxic waste must be destroyed (forging a false claim)
-- ============================================================================
--
-- Over `ZMod 101`, there is no `x` solving `x^3 + x + 5 = 6` (checked by
-- exhaustive `decide` below). Nevertheless, anyone who retains `demoTW` can
-- invoke the trapdoor simulator and produce a proof that passes the verifier.

/-- No `x in ZMod 101` satisfies `x^3 + x + 5 = 6`. -/
theorem false_statement_unsatisfiable : ∀ x : F, x ^ 3 + x + 5 ≠ 6 := by
  decide

/-- A forged proof for the unsatisfiable public input `y = 6`, produced using
only `demoTW` and arbitrary `(aS, bS) = (29, 31)`. -/
def forgedProof : Proof F F :=
  simulateFromEvals uEval5 vEval5 wEval5 demoTW (1 : F) (1 : F) ![(1 : F), 6] 29 31

/-- The forged proof passes verification even though no witness exists. -/
example : verify pair101 demoSRS ![(1 : F), 6] forgedProof := by
  unfold verify pair101 demoSRS forgedProof
  decide

end Examples.Groth16
