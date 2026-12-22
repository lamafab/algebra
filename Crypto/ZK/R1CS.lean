import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

-- ============================================================================
-- Rank-1 Constraint Systems (R1CS) and Arithmetic Circuit Compilation
-- ============================================================================
--
-- Before a computation can be turned into a QAP (Crypto/ZK/QAP.lean) or fed
-- into an MLE / sumcheck argument, an arithmetic expression must be flattened
-- into a uniform table of rank-1 constraints:
--
--   arithmetic expression  (constants, variables, +, scalar *, *)
--     |  keep linear expressions as wire-coefficient vectors;
--     |  allocate one fresh wire and one row per non-constant multiplication
--     v
--   R1CS:  <uRow k, a> * <vRow k, a> = <wRow k, a>   for k = 0, ..., n - 1
--
-- Every wire in the circuit gets a fixed slot in one vector `a : Fin m -> F`,
-- with wire 0 reserved for the constant 1. A linear combination of wires is
-- simply its coordinate vector `r : Fin m -> F`, and the inner product
-- `<r, a> = sum_i r_i * a_i` evaluates that expression at `a`. For example,
-- with wire order `[1, y, x, v1, v2]`:
--
--   x           <->  [0, 0, 1, 0, 0]
--   5 + x + v2  <->  [5, 0, 1, 0, 1]
--
-- Because additions and scalar multiples happen directly on these vectors,
-- they cost zero constraints; only multiplications between wires emit rows.
--
--   §1  Linear combinations over a wire basis
--   §2  Rank-1 constraint systems and basic gadgets
--   §3  Compiling arithmetic expressions to R1CS, with soundness and completeness
--   §4  Worked compilation of x^3 + x + 5 = y over ZMod 101
-- ============================================================================

-- ============================================================================
-- Section 1: Linear combinations over a wire basis
-- ============================================================================

/-- A rank-1 constraint system with `n` constraints and `m` wires over `F`.
Each row `k` encodes one equation `<uRow k, a> * <vRow k, a> = <wRow k, a>`. -/
structure R1CS (F : Type*) (n m : ℕ) where
  uRow : Fin n → Fin m → F
  vRow : Fin n → Fin m → F
  wRow : Fin n → Fin m → F

namespace R1CS

/-- A linear combination of `m` wires, stored as its vector of coefficients. -/
abbrev LC (F : Type*) (m : ℕ) := Fin m → F

/-- Evaluate a linear combination `r` at wire assignment `a` via the inner
product `<r, a> = sum_i r_i * a_i`. -/
def inner {F : Type*} [Semiring F] {m : ℕ} (r a : Fin m → F) : F :=
  ∑ i : Fin m, r i * a i

/-- Basis linear combination selecting wire `i` with coefficient `1`. -/
def wireLC {F : Type*} [Zero F] [One F] {m : ℕ} (i : Fin m) : LC F m :=
  fun j => if j = i then 1 else 0

/-- Constant linear combination `c * wire 0` (evaluated at `a 0 = 1`). -/
def constLC {F : Type*} [Zero F] {m : ℕ} (c : F) : LC F (m + 1) :=
  fun j => if j = 0 then c else 0

section LinearLaws

variable {F : Type*} {m : ℕ}

theorem inner_zero_left [Semiring F] (a : Fin m → F) :
    inner (0 : LC F m) a = 0 := by
  simp [inner]

theorem inner_add_left [Semiring F] (r₁ r₂ : LC F m) (a : Fin m → F) :
    inner (r₁ + r₂) a = inner r₁ a + inner r₂ a := by
  simp [inner, add_mul, Finset.sum_add_distrib]

theorem inner_sub_left [Ring F] (r₁ r₂ : LC F m) (a : Fin m → F) :
    inner (r₁ - r₂) a = inner r₁ a - inner r₂ a := by
  simp [inner, sub_mul, Finset.sum_sub_distrib]

theorem inner_smul_left [Semiring F] (c : F) (r : LC F m) (a : Fin m → F) :
    inner (c • r) a = c * inner r a := by
  simp [inner, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

/-- Evaluating a basis vector selects the corresponding wire value. -/
theorem inner_wireLC [Semiring F] (i : Fin m) (a : Fin m → F) :
    inner (wireLC i) a = a i := by
  simp [inner, wireLC]

/-- Evaluating `constLC c` yields `c` whenever wire `0` is fixed to `1`. -/
theorem inner_constLC [Semiring F] (c : F) (a : Fin (m + 1) → F) (h0 : a 0 = 1) :
    inner (constLC c) a = c := by
  simp [inner, constLC, h0]

end LinearLaws

-- ============================================================================
-- Section 2: Rank-1 constraint systems and basic gadgets
-- ============================================================================

/-- An assignment `a` satisfies `r1cs` when every rank-1 constraint holds. -/
def Satisfies {F : Type*} [Semiring F] {n m : ℕ}
    (r1cs : R1CS F n m) (a : Fin m → F) : Prop :=
  ∀ k : Fin n, inner (r1cs.uRow k) a * inner (r1cs.vRow k) a = inner (r1cs.wRow k) a

/-- A single rank-1 constraint `<u, a> * <v, a> = <w, a>`. -/
structure Constraint (F : Type*) (m : ℕ) where
  u : LC F m
  v : LC F m
  w : LC F m

/-- Satisfaction of a single constraint. -/
def Constraint.Satisfies {F : Type*} [Semiring F] {m : ℕ}
    (c : Constraint F m) (a : Fin m → F) : Prop :=
  inner c.u a * inner c.v a = inner c.w a

/-- Package a list of constraints into an `R1CS` indexed by `Fin cs.length`. -/
def ofList {F : Type*} {m : ℕ} (cs : List (Constraint F m)) : R1CS F cs.length m where
  uRow k := (cs.get k).u
  vRow k := (cs.get k).v
  wRow k := (cs.get k).w

/-- Satisfaction of `ofList cs` is equivalent to every constraint in `cs`
holding. -/
theorem ofList_satisfies_iff {F : Type*} [Semiring F] {m : ℕ}
    (cs : List (Constraint F m)) (a : Fin m → F) :
    (ofList cs).Satisfies a ↔ ∀ c ∈ cs, c.Satisfies a := by
  constructor
  · intro h c hc
    rcases List.mem_iff_get.mp hc with ⟨k, rfl⟩
    exact h k
  · intro h k
    exact h (cs.get k) (List.get_mem cs k)

/-- Linear equality gadget: enforce `<lhs, a> = <rhs, a>` using the dummy
factor `* 1` (wire 0). -/
def eqConstraint {F : Type*} [Zero F] [One F] {m : ℕ}
    (lhs rhs : LC F (m + 1)) : Constraint F (m + 1) :=
  ⟨lhs, constLC 1, rhs⟩

theorem eqConstraint_satisfies_iff {F : Type*} [Semiring F] {m : ℕ}
    (lhs rhs : LC F (m + 1)) (a : Fin (m + 1) → F) (h0 : a 0 = 1) :
    (eqConstraint lhs rhs).Satisfies a ↔ inner lhs a = inner rhs a := by
  simp [Constraint.Satisfies, eqConstraint, inner_constLC 1 a h0]

/-- Boolean gadget: enforce `a_i in {0, 1}` via `a_i * (1 - a_i) = 0`. -/
def boolConstraint {F : Type*} [Ring F] {m : ℕ} (i : Fin (m + 1)) :
    Constraint F (m + 1) :=
  ⟨wireLC i, constLC 1 - wireLC i, 0⟩

theorem boolConstraint_satisfies_iff {F : Type*} [Field F] {m : ℕ}
    (i : Fin (m + 1)) (a : Fin (m + 1) → F) (h0 : a 0 = 1) :
    (boolConstraint i).Satisfies a ↔ a i = 0 ∨ a i = 1 := by
  simp only [Constraint.Satisfies, boolConstraint, inner_wireLC, inner_sub_left,
    inner_constLC 1 a h0, inner_zero_left, mul_eq_zero, sub_eq_zero]
  constructor
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr h.symm
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr h.symm

-- ============================================================================
-- Section 3: Compiling arithmetic expressions to R1CS
-- ============================================================================
--
-- An `Expr F nVars` is an arithmetic expression over `nVars` input variables.
-- To compile `e` into an R1CS checking `e(env) = y`, we fix one wire layout
-- of total width `m = 2 + nVars + e.numMuls`:
--
--   wire 0                     constant 1
--   wire 1                     claimed output y
--   wires 2 .. 1 + nVars       input variables env 0 .. env (nVars - 1)
--   wires 2 + nVars .. m - 1   one fresh intermediate wire per `mul` node
--
-- Walking the AST keeps `const`, `var`, `add`, and `smul` as pure `LC F m`
-- vectors (zero new wires, zero new constraints). Each `mul` allocates the
-- next intermediate wire `outIdx`, emits one row `lc1 * lc2 = wireLC outIdx`,
-- and returns `wireLC outIdx`. Finally, one `eqConstraint` binds the top
-- linear combination to wire 1 (y).

/-- Arithmetic expressions over `nVars` variables with coefficients in `F`. -/
inductive Expr (F : Type*) (nVars : ℕ) where
  | const (c : F)
  | var (i : Fin nVars)
  | add (e₁ e₂ : Expr F nVars)
  | smul (c : F) (e : Expr F nVars)
  | mul (e₁ e₂ : Expr F nVars)

namespace Expr

/-- Direct evaluation of an expression on variable assignment `env`. -/
def eval {F : Type*} [Semiring F] {nVars : ℕ} (env : Fin nVars → F) :
    Expr F nVars → F
  | .const c => c
  | .var i => env i
  | .add e₁ e₂ => e₁.eval env + e₂.eval env
  | .smul c e => c * e.eval env
  | .mul e₁ e₂ => e₁.eval env * e₂.eval env

/-- Number of multiplication nodes in `e` (equals the number of intermediate
wires and multiplication constraints emitted by the compiler). -/
def numMuls {F : Type*} {nVars : ℕ} : Expr F nVars → ℕ
  | .const _ => 0
  | .var _ => 0
  | .add e₁ e₂ => e₁.numMuls + e₂.numMuls
  | .smul _ e => e.numMuls
  | .mul e₁ e₂ => e₁.numMuls + e₂.numMuls + 1

end Expr

section Compiler

variable {F : Type*} [Semiring F] {nVars : ℕ}

/-- Wire layout width for compiling `e`: constant `1`, output `y`, `nVars`
inputs, and `e.numMuls` intermediate multiplication wires. -/
def wireCount (e : Expr F nVars) : ℕ := 2 + nVars + e.numMuls

/-- Basis vector at raw index `idx` (0 if out of bounds, which never happens
under the compiler's bounds invariant). -/
def idxLC (m idx : ℕ) : LC F m :=
  fun j => if j.val = idx then 1 else 0

/-- Constant linear combination `c * wire 0` at ambient width `m`. -/
def constAt (m : ℕ) (c : F) : LC F m :=
  fun j => if j.val = 0 then c else 0

/-- Recursive compiler state output: the linear combination representing the
expression's value, together with the multiplication constraints emitted. -/
structure CompileOut (F : Type*) (m : ℕ) where
  lc : LC F m
  constraints : List (Constraint F m)

/-- Compile `e` using ambient wire width `m`, allocating intermediate wires
starting at index `next`. -/
def compileAt (m : ℕ) : ℕ → Expr F nVars → CompileOut F m
  | _, .const c => ⟨constAt m c, []⟩
  | _, .var i => ⟨idxLC m (2 + i.val), []⟩
  | next, .add e₁ e₂ =>
      let r₁ := compileAt m next e₁
      let r₂ := compileAt m (next + e₁.numMuls) e₂
      ⟨r₁.lc + r₂.lc, r₁.constraints ++ r₂.constraints⟩
  | next, .smul c e =>
      let r := compileAt m next e
      ⟨c • r.lc, r.constraints⟩
  | next, .mul e₁ e₂ =>
      let r₁ := compileAt m next e₁
      let r₂ := compileAt m (next + e₁.numMuls) e₂
      let outLC := idxLC m (next + e₁.numMuls + e₂.numMuls)
      ⟨outLC, r₁.constraints ++ r₂.constraints ++ [⟨r₁.lc, r₂.lc, outLC⟩]⟩

/-- Every multiplication node emits exactly one constraint. -/
theorem compileAt_length (m next : ℕ) (e : Expr F nVars) :
    (compileAt m next e).constraints.length = e.numMuls := by
  induction e generalizing next with
  | const _ => rfl
  | var _ => rfl
  | add e₁ e₂ ih₁ ih₂ =>
      simp [compileAt, Expr.numMuls, ih₁, ih₂]
  | smul _ e ih =>
      simp [compileAt, Expr.numMuls, ih]
  | mul e₁ e₂ ih₁ ih₂ =>
      simp [compileAt, Expr.numMuls, ih₁, ih₂, Nat.add_assoc]

/-- Update a single wire index `idx` in wire assignment `a` to value `v`. -/
def setWire {m : ℕ} (a : Fin m → F) (idx : ℕ) (v : F) : Fin m → F :=
  fun j => if j.val = idx then v else a j

/-- Fill intermediate multiplication wires for `e`, writing only to indices
in `[next, next + e.numMuls)`. -/
def fillWitness (m : ℕ) : ℕ → (e : Expr F nVars) → (Fin nVars → F) → (Fin m → F) → (Fin m → F)
  | _, .const _, _, a => a
  | _, .var _, _, a => a
  | next, .add e₁ e₂, env, a =>
      let a₁ := fillWitness m next e₁ env a
      fillWitness m (next + e₁.numMuls) e₂ env a₁
  | next, .smul _ e, env, a =>
      fillWitness m next e env a
  | next, .mul e₁ e₂, env, a =>
      let a₁ := fillWitness m next e₁ env a
      let a₂ := fillWitness m (next + e₁.numMuls) e₂ env a₁
      setWire a₂ (next + e₁.numMuls + e₂.numMuls) (e₁.eval env * e₂.eval env)

/-- Initial wire assignment before filling intermediates:
wire `0` is `1`, wire `1` is `y`, wires `2 + i` are `env i`, rest `0`. -/
def baseWitness (m : ℕ) (env : Fin nVars → F) (y : F) : Fin m → F :=
  fun j =>
    if j.val = 0 then 1
    else if j.val = 1 then y
    else if h : j.val - 2 < nVars then env ⟨j.val - 2, h⟩
    else 0

/-- Full list of compiled constraints for `e(env) = y`: all multiplication rows
plus the final equality check `outLC * 1 = y`. -/
def compileConstraints (e : Expr F nVars) : List (Constraint F (wireCount e)) :=
  let m := wireCount e
  let r := compileAt m (2 + nVars) e
  r.constraints ++ [⟨r.lc, constAt m 1, idxLC m 1⟩]

theorem compileConstraints_length (e : Expr F nVars) :
    (compileConstraints e).length = e.numMuls + 1 := by
  simp [compileConstraints, compileAt_length]

/-- Compile `e` into an `R1CS` with `e.numMuls + 1` constraints and
`2 + nVars + e.numMuls` wires. -/
def compileExpr (e : Expr F nVars) : R1CS F (e.numMuls + 1) (wireCount e) where
  uRow k := ((compileConstraints e).get (k.cast (compileConstraints_length e).symm)).u
  vRow k := ((compileConstraints e).get (k.cast (compileConstraints_length e).symm)).v
  wRow k := ((compileConstraints e).get (k.cast (compileConstraints_length e).symm)).w

theorem compileExpr_satisfies_iff (e : Expr F nVars) (a : Fin (wireCount e) → F) :
    (compileExpr e).Satisfies a ↔ ∀ c ∈ compileConstraints e, c.Satisfies a := by
  constructor
  · intro h c hc
    rcases List.mem_iff_get.mp hc with ⟨k, rfl⟩
    have hk := h (k.cast (compileConstraints_length e))
    simpa [compileExpr] using hk
  · intro h k
    exact h _ (List.get_mem _ _)

/-- Compute the complete satisfying wire assignment for `e` on input `env`. -/
def compileWitness (e : Expr F nVars) (env : Fin nVars → F) : Fin (wireCount e) → F :=
  fillWitness (wireCount e) (2 + nVars) e env (baseWitness (wireCount e) env (e.eval env))

-- ----------------------------------------------------------------------------
-- Helper lemmas for soundness and completeness of the compiler
-- ----------------------------------------------------------------------------

private theorem inner_idxLC {m idx : ℕ} (h : idx < m) (a : Fin m → F) :
    inner (idxLC m idx) a = a ⟨idx, h⟩ := by
  unfold inner idxLC
  rw [Finset.sum_eq_single ⟨idx, h⟩]
  · simp
  · intro j _ hne
    have hval : j.val ≠ idx := fun hv => hne (Fin.ext hv)
    simp [hval]
  · intro habs
    exact absurd (Finset.mem_univ _) habs

private theorem inner_constAt {m : ℕ} (hm : 0 < m) (c : F) (a : Fin m → F)
    (h0 : a ⟨0, hm⟩ = 1) :
    inner (constAt m c) a = c := by
  unfold inner constAt
  rw [Finset.sum_eq_single ⟨0, hm⟩]
  · simp [h0]
  · intro j _ hne
    have hval : j.val ≠ 0 := fun hv => hne (Fin.ext hv)
    simp [hval]
  · intro habs
    exact absurd (Finset.mem_univ _) habs

/-- A linear combination only reads indices `< bound`. -/
private def LCSupportedBelow {m : ℕ} (bound : ℕ) (r : LC F m) : Prop :=
  ∀ j : Fin m, bound ≤ j.val → r j = 0

/-- A constraint only reads indices `< bound`. -/
private def ConstraintSupportedBelow {m : ℕ} (bound : ℕ) (c : Constraint F m) : Prop :=
  LCSupportedBelow bound c.u ∧ LCSupportedBelow bound c.v ∧ LCSupportedBelow bound c.w

private theorem lcSupportedBelow_mono {m b₁ b₂ : ℕ} {r : LC F m}
    (hb : b₁ ≤ b₂) (h : LCSupportedBelow b₁ r) : LCSupportedBelow b₂ r :=
  fun j hj => h j (le_trans hb hj)

private theorem constraintSupportedBelow_mono {m b₁ b₂ : ℕ} {c : Constraint F m}
    (hb : b₁ ≤ b₂) (h : ConstraintSupportedBelow b₁ c) :
    ConstraintSupportedBelow b₂ c :=
  ⟨lcSupportedBelow_mono hb h.1, lcSupportedBelow_mono hb h.2.1, lcSupportedBelow_mono hb h.2.2⟩

private theorem inner_eq_of_agree_lt {m bound : ℕ} {r : LC F m}
    (hsup : LCSupportedBelow bound r) {a₁ a₂ : Fin m → F}
    (hagree : ∀ j : Fin m, j.val < bound → a₁ j = a₂ j) :
    inner r a₁ = inner r a₂ := by
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j.val < bound
  · rw [hagree j hj]
  · have hge : bound ≤ j.val := Nat.le_of_not_lt hj
    rw [hsup j hge, zero_mul, zero_mul]

/-- Every wire referenced by `compileAt m next e` lies below `next + e.numMuls`
(assuming `2 + nVars ≤ next`). -/
private theorem compileAt_supported (m next : ℕ) (e : Expr F nVars)
    (hnext : 2 + nVars ≤ next) :
    LCSupportedBelow (next + e.numMuls) (compileAt m next e).lc ∧
    ∀ c ∈ (compileAt m next e).constraints,
      ConstraintSupportedBelow (next + e.numMuls) c := by
  induction e generalizing next with
  | const c =>
      refine ⟨fun j hj => ?_, by simp [compileAt]⟩
      have hne : j.val ≠ 0 := by omega
      simp [compileAt, constAt, hne]
  | var i =>
      refine ⟨fun j hj => ?_, by simp [compileAt]⟩
      have hne : j.val ≠ 2 + i.val := by
        have := i.isLt
        omega
      simp [compileAt, idxLC, hne]
  | add e₁ e₂ ih₁ ih₂ =>
      have h₁ := ih₁ next hnext
      have h₂ := ih₂ (next + e₁.numMuls) (by omega)
      have hbd₁ : next + e₁.numMuls ≤ next + (e₁.numMuls + e₂.numMuls) := by omega
      have hbd₂ : next + e₁.numMuls + e₂.numMuls = next + (e₁.numMuls + e₂.numMuls) := by omega
      refine ⟨?_, ?_⟩
      · intro j hj
        have hr₁ := lcSupportedBelow_mono hbd₁ h₁.1 j hj
        have hr₂ := h₂.1 j (by simp only [Expr.numMuls] at hj; omega)
        simp [compileAt, hr₁, hr₂]
      · intro c hc
        simp only [compileAt, List.mem_append] at hc
        rcases hc with hc₁ | hc₂
        · exact constraintSupportedBelow_mono hbd₁ (h₁.2 c hc₁)
        · exact hbd₂ ▸ h₂.2 c hc₂
  | smul c e ih =>
      have h := ih next hnext
      refine ⟨fun j hj => ?_, h.2⟩
      simp [compileAt, h.1 j hj]
  | mul e₁ e₂ ih₁ ih₂ =>
      have h₁ := ih₁ next hnext
      have h₂ := ih₂ (next + e₁.numMuls) (by omega)
      have hbd₁ : next + e₁.numMuls ≤ next + (e₁.numMuls + e₂.numMuls + 1) := by omega
      have hbd₂ : next + e₁.numMuls + e₂.numMuls ≤ next + (e₁.numMuls + e₂.numMuls + 1) := by omega
      have hout : LCSupportedBelow (next + (e₁.numMuls + e₂.numMuls + 1))
          (idxLC (F := F) m (next + e₁.numMuls + e₂.numMuls)) := by
        intro j hj
        have hne : j.val ≠ next + e₁.numMuls + e₂.numMuls := by omega
        simp [idxLC, hne]
      refine ⟨hout, ?_⟩
      intro c hc
      simp only [compileAt, List.mem_append, List.mem_singleton] at hc
      rcases hc with (hc₁ | hc₂) | rfl
      · exact constraintSupportedBelow_mono hbd₁ (h₁.2 c hc₁)
      · exact constraintSupportedBelow_mono hbd₂ (h₂.2 c hc₂)
      · exact ⟨lcSupportedBelow_mono hbd₁ h₁.1,
               lcSupportedBelow_mono hbd₂ h₂.1,
               hout⟩

/-- `fillWitness` leaves every wire outside `[next, next + e.numMuls)` untouched. -/
private theorem fillWitness_eq_of_outside (m next : ℕ) (e : Expr F nVars)
    (env : Fin nVars → F) (a : Fin m → F) (j : Fin m)
    (hout : j.val < next ∨ next + e.numMuls ≤ j.val) :
    fillWitness m next e env a j = a j := by
  induction e generalizing next a with
  | const _ => rfl
  | var _ => rfl
  | add e₁ e₂ ih₁ ih₂ =>
      simp only [fillWitness]
      have h₂ : j.val < next + e₁.numMuls ∨ next + e₁.numMuls + e₂.numMuls ≤ j.val := by
        simp only [Expr.numMuls] at hout; omega
      have h₁ : j.val < next ∨ next + e₁.numMuls ≤ j.val := by
        simp only [Expr.numMuls] at hout; omega
      rw [ih₂ (next + e₁.numMuls) _ h₂, ih₁ next a h₁]
  | smul _ e ih =>
      exact ih next a hout
  | mul e₁ e₂ ih₁ ih₂ =>
      simp only [fillWitness, setWire]
      have hne : j.val ≠ next + e₁.numMuls + e₂.numMuls := by
        simp only [Expr.numMuls] at hout; omega
      have h₂ : j.val < next + e₁.numMuls ∨ next + e₁.numMuls + e₂.numMuls ≤ j.val := by
        simp only [Expr.numMuls] at hout; omega
      have h₁ : j.val < next ∨ next + e₁.numMuls ≤ j.val := by
        simp only [Expr.numMuls] at hout; omega
      simp only [hne, ↓reduceIte]
      rw [ih₂ (next + e₁.numMuls) _ h₂, ih₁ next a h₁]

/-- Soundness of `compileAt`: any wire vector `a` matching `1` at wire `0`,
`env` at wires `2 + i`, and satisfying all emitted constraints evaluates
`lc` to `e.eval env`. -/
theorem compileAt_sound (m next : ℕ) (e : Expr F nVars)
    (hnext : 2 + nVars ≤ next) (hm : next + e.numMuls ≤ m)
    (env : Fin nVars → F) (a : Fin m → F)
    (h0 : a ⟨0, by omega⟩ = 1)
    (henv : ∀ i : Fin nVars, a ⟨2 + i.val, by have := i.isLt; omega⟩ = env i)
    (hsat : ∀ c ∈ (compileAt m next e).constraints, c.Satisfies a) :
    inner (compileAt m next e).lc a = e.eval env := by
  induction e generalizing next with
  | const c =>
      simpa [compileAt, Expr.eval] using inner_constAt (by omega) c a h0
  | var i =>
      have hi : 2 + i.val < m := by have := i.isLt; omega
      simpa [compileAt, Expr.eval, henv i] using inner_idxLC hi a
  | add e₁ e₂ ih₁ ih₂ =>
      have hsat₁ : ∀ c ∈ (compileAt m next e₁).constraints, c.Satisfies a :=
        fun c hc => hsat c (by simp [compileAt, hc])
      have hsat₂ : ∀ c ∈ (compileAt m (next + e₁.numMuls) e₂).constraints, c.Satisfies a :=
        fun c hc => hsat c (by simp [compileAt, hc])
      simp only [compileAt, Expr.eval, inner_add_left]
      rw [ih₁ next hnext (by simp [Expr.numMuls] at hm; omega) h0 henv hsat₁,
          ih₂ (next + e₁.numMuls) (by omega) (by simp [Expr.numMuls] at hm; omega) h0 henv hsat₂]
  | smul c e ih =>
      simp only [compileAt, Expr.eval, inner_smul_left]
      rw [ih next hnext hm h0 henv hsat]
  | mul e₁ e₂ ih₁ ih₂ =>
      have hsat₁ : ∀ c ∈ (compileAt m next e₁).constraints, c.Satisfies a :=
        fun c hc => hsat c (by simp [compileAt, hc])
      have hsat₂ : ∀ c ∈ (compileAt m (next + e₁.numMuls) e₂).constraints, c.Satisfies a :=
        fun c hc => hsat c (by simp [compileAt, hc])
      have hmul : (⟨(compileAt m next e₁).lc,
          (compileAt m (next + e₁.numMuls) e₂).lc,
          idxLC m (next + e₁.numMuls + e₂.numMuls)⟩ : Constraint F m).Satisfies a :=
        hsat _ (by simp [compileAt])
      have h₁ := ih₁ next hnext (by simp [Expr.numMuls] at hm; omega) h0 henv hsat₁
      have h₂ := ih₂ (next + e₁.numMuls) (by omega) (by simp [Expr.numMuls] at hm; omega)
        h0 henv hsat₂
      simp only [compileAt, Expr.eval]
      rw [← h₁, ← h₂]
      exact hmul.symm

/-- Completeness of `compileAt`: `fillWitness` makes `lc` evaluate to
`e.eval env` and satisfies every emitted constraint. -/
theorem compileAt_complete (m next : ℕ) (e : Expr F nVars)
    (hnext : 2 + nVars ≤ next) (hm : next + e.numMuls ≤ m)
    (env : Fin nVars → F) (a : Fin m → F)
    (h0 : a ⟨0, by omega⟩ = 1)
    (henv : ∀ i : Fin nVars, a ⟨2 + i.val, by have := i.isLt; omega⟩ = env i) :
    inner (compileAt m next e).lc (fillWitness m next e env a) = e.eval env ∧
    ∀ c ∈ (compileAt m next e).constraints,
      c.Satisfies (fillWitness m next e env a) := by
  induction e generalizing next a with
  | const c =>
      refine ⟨?_, by simp [compileAt]⟩
      simpa [compileAt, fillWitness, Expr.eval] using inner_constAt (by omega) c a h0
  | var i =>
      have hi : 2 + i.val < m := by have := i.isLt; omega
      refine ⟨?_, by simp [compileAt]⟩
      simpa [compileAt, fillWitness, Expr.eval, henv i] using inner_idxLC hi a
  | add e₁ e₂ ih₁ ih₂ =>
      let a₁ := fillWitness m next e₁ env a
      have ha₁_0 : a₁ ⟨0, by omega⟩ = 1 := by
        dsimp only [a₁]
        rw [fillWitness_eq_of_outside m next e₁ env a ⟨0, by omega⟩ (Or.inl (by simp; omega))]
        exact h0
      have ha₁_env : ∀ i : Fin nVars, a₁ ⟨2 + i.val, by have := i.isLt; omega⟩ = env i := by
        intro i
        dsimp only [a₁]
        rw [fillWitness_eq_of_outside m next e₁ env a ⟨2 + i.val, by have := i.isLt; omega⟩
          (Or.inl (by simp; have := i.isLt; omega))]
        exact henv i
      have h₁ := ih₁ next hnext (by simp [Expr.numMuls] at hm; omega) a h0 henv
      have h₂ := ih₂ (next + e₁.numMuls) (by omega) (by simp [Expr.numMuls] at hm; omega)
        a₁ ha₁_0 ha₁_env
      have hsup₁ := compileAt_supported m next e₁ hnext
      let a₂ := fillWitness m (next + e₁.numMuls) e₂ env a₁
      have hagree₁ : ∀ j : Fin m, j.val < next + e₁.numMuls → a₂ j = a₁ j :=
        fun j hj => fillWitness_eq_of_outside m (next + e₁.numMuls) e₂ env a₁ j (Or.inl hj)
      refine ⟨?_, ?_⟩
      · simp only [compileAt, fillWitness, Expr.eval, inner_add_left]
        rw [inner_eq_of_agree_lt hsup₁.1 hagree₁, h₁.1, h₂.1]
      · intro c hc
        simp only [compileAt, List.mem_append] at hc
        rcases hc with hc₁ | hc₂
        · have hc_sup := hsup₁.2 c hc₁
          change inner c.u a₂ * inner c.v a₂ = inner c.w a₂
          rw [inner_eq_of_agree_lt hc_sup.1 hagree₁,
              inner_eq_of_agree_lt hc_sup.2.1 hagree₁,
              inner_eq_of_agree_lt hc_sup.2.2 hagree₁]
          exact h₁.2 c hc₁
        · exact h₂.2 c hc₂
  | smul c e ih =>
      have h := ih next hnext hm a h0 henv
      refine ⟨?_, h.2⟩
      simp only [compileAt, fillWitness, Expr.eval, inner_smul_left, h.1]
  | mul e₁ e₂ ih₁ ih₂ =>
      let a₁ := fillWitness m next e₁ env a
      have ha₁_0 : a₁ ⟨0, by omega⟩ = 1 := by
        dsimp only [a₁]
        rw [fillWitness_eq_of_outside m next e₁ env a ⟨0, by omega⟩ (Or.inl (by simp; omega))]
        exact h0
      have ha₁_env : ∀ i : Fin nVars, a₁ ⟨2 + i.val, by have := i.isLt; omega⟩ = env i := by
        intro i
        dsimp only [a₁]
        rw [fillWitness_eq_of_outside m next e₁ env a ⟨2 + i.val, by have := i.isLt; omega⟩
          (Or.inl (by simp; have := i.isLt; omega))]
        exact henv i
      have h₁ := ih₁ next hnext (by simp [Expr.numMuls] at hm; omega) a h0 henv
      have h₂ := ih₂ (next + e₁.numMuls) (by omega) (by simp [Expr.numMuls] at hm; omega)
        a₁ ha₁_0 ha₁_env
      have hsup₁ := compileAt_supported m next e₁ hnext
      have hsup₂ := compileAt_supported m (next + e₁.numMuls) e₂ (by omega)
      let a₂ := fillWitness m (next + e₁.numMuls) e₂ env a₁
      let outIdx := next + e₁.numMuls + e₂.numMuls
      let a₃ := setWire a₂ outIdx (e₁.eval env * e₂.eval env)
      have hout_lt : outIdx < m := by simp [Expr.numMuls] at hm; omega
      have hagree₂ : ∀ j : Fin m, j.val < outIdx → a₃ j = a₂ j := by
        intro j hj
        have hne : j.val ≠ outIdx := by omega
        simp [a₃, setWire, hne]
      have hagree₁ : ∀ j : Fin m, j.val < next + e₁.numMuls → a₃ j = a₁ j := by
        intro j hj
        rw [hagree₂ j (by omega)]
        exact fillWitness_eq_of_outside m (next + e₁.numMuls) e₂ env a₁ j (Or.inl hj)
      have heval_out : inner (idxLC m outIdx) a₃ = e₁.eval env * e₂.eval env := by
        rw [inner_idxLC hout_lt]
        simp [a₃, setWire]
      refine ⟨?_, ?_⟩
      · simpa [compileAt, fillWitness, Expr.eval, a₃, a₂, a₁, outIdx] using heval_out
      · intro c hc
        simp only [compileAt, List.mem_append, List.mem_singleton] at hc
        rcases hc with (hc₁ | hc₂) | rfl
        · have hc_sup := hsup₁.2 c hc₁
          change inner c.u a₃ * inner c.v a₃ = inner c.w a₃
          rw [inner_eq_of_agree_lt hc_sup.1 hagree₁,
              inner_eq_of_agree_lt hc_sup.2.1 hagree₁,
              inner_eq_of_agree_lt hc_sup.2.2 hagree₁]
          exact h₁.2 c hc₁
        · have hc_sup := hsup₂.2 c hc₂
          change inner c.u a₃ * inner c.v a₃ = inner c.w a₃
          rw [inner_eq_of_agree_lt hc_sup.1 hagree₂,
              inner_eq_of_agree_lt hc_sup.2.1 hagree₂,
              inner_eq_of_agree_lt hc_sup.2.2 hagree₂]
          exact h₂.2 c hc₂
        · change inner (compileAt m next e₁).lc a₃ *
            inner (compileAt m (next + e₁.numMuls) e₂).lc a₃ =
            inner (idxLC m outIdx) a₃
          rw [inner_eq_of_agree_lt hsup₁.1 hagree₁,
              inner_eq_of_agree_lt hsup₂.1 hagree₂,
              h₁.1, h₂.1, heval_out]

/-- Compilation soundness: any wire vector `a` satisfying `compileExpr e` with
`a 0 = 1` and `a (2 + i) = env i` must have output wire `a 1 = e.eval env`. -/
theorem compileExpr_sound (e : Expr F nVars) (env : Fin nVars → F)
    (a : Fin (wireCount e) → F)
    (h0 : a ⟨0, by simp [wireCount]⟩ = 1)
    (henv : ∀ i : Fin nVars, a ⟨2 + i.val, by simp [wireCount]; omega⟩ = env i)
    (hsat : (compileExpr e).Satisfies a) :
    a ⟨1, by simp [wireCount]; omega⟩ = e.eval env := by
  rw [compileExpr_satisfies_iff] at hsat
  have hmul : ∀ c ∈ (compileAt (wireCount e) (2 + nVars) e).constraints, c.Satisfies a :=
    fun c hc => hsat c (by simp [compileConstraints, hc])
  have heq : (⟨(compileAt (wireCount e) (2 + nVars) e).lc,
      constAt (wireCount e) 1, idxLC (wireCount e) 1⟩ : Constraint F (wireCount e)).Satisfies a :=
    hsat _ (by simp [compileConstraints])
  have hval := compileAt_sound (wireCount e) (2 + nVars) e (le_refl _) (by simp [wireCount])
    env a h0 henv hmul
  simp only [Constraint.Satisfies] at heq
  rw [hval, inner_constAt (by simp [wireCount]) 1 a h0, mul_one,
      inner_idxLC (by simp [wireCount]; omega) a] at heq
  exact heq.symm

/-- Compilation completeness: for any input `env`, `compileWitness e env` has
wire `0 = 1`, wire `1 = e.eval env`, input wires `env`, and satisfies
`compileExpr e`. -/
theorem compileExpr_complete (e : Expr F nVars) (env : Fin nVars → F) :
    compileWitness e env ⟨0, by simp [wireCount]⟩ = 1 ∧
    compileWitness e env ⟨1, by simp [wireCount]; omega⟩ = e.eval env ∧
    (∀ i : Fin nVars, compileWitness e env ⟨2 + i.val, by simp [wireCount]; omega⟩ = env i) ∧
    (compileExpr e).Satisfies (compileWitness e env) := by
  let m := wireCount e
  let base := baseWitness m env (e.eval env)
  have hb0 : base ⟨0, by simp [m, wireCount]⟩ = 1 := by simp [base, baseWitness]
  have hb1 : base ⟨1, by simp [m, wireCount]; omega⟩ = e.eval env := by simp [base, baseWitness]
  have hbenv : ∀ i : Fin nVars, base ⟨2 + i.val, by simp [m, wireCount]; omega⟩ = env i := by
    intro i
    have hne1 : 2 + i.val ≠ 1 := by omega
    simp [base, baseWitness, hne1]
  have hcomp := compileAt_complete m (2 + nVars) e (le_refl _) (by simp [m, wireCount])
    env base hb0 hbenv
  have hw0 : compileWitness e env ⟨0, by simp [wireCount]⟩ = 1 := by
    dsimp only [compileWitness]
    rw [fillWitness_eq_of_outside m (2 + nVars) e env base ⟨0, by simp [m, wireCount]⟩
      (Or.inl (by simp))]
    exact hb0
  have hw1 : compileWitness e env ⟨1, by simp [wireCount]; omega⟩ = e.eval env := by
    dsimp only [compileWitness]
    rw [fillWitness_eq_of_outside m (2 + nVars) e env base ⟨1, by simp [m, wireCount]; omega⟩
      (Or.inl (by simp; omega))]
    exact hb1
  have hwenv : ∀ i : Fin nVars,
      compileWitness e env ⟨2 + i.val, by simp [wireCount]; omega⟩ = env i := by
    intro i
    dsimp only [compileWitness]
    rw [fillWitness_eq_of_outside m (2 + nVars) e env base
      ⟨2 + i.val, by simp [m, wireCount]; omega⟩
      (Or.inl (by simp))]
    exact hbenv i
  refine ⟨hw0, hw1, hwenv, ?_⟩
  rw [compileExpr_satisfies_iff]
  intro c hc
  simp only [compileConstraints, List.mem_append, List.mem_singleton] at hc
  rcases hc with hc_mul | rfl
  · exact hcomp.2 c hc_mul
  · change inner (compileAt m (2 + nVars) e).lc (fillWitness m (2 + nVars) e env base) *
      inner (constAt m 1) (compileWitness e env) =
      inner (idxLC m 1) (compileWitness e env)
    rw [hcomp.1, inner_constAt (by simp [wireCount]) 1 _ hw0, mul_one,
        inner_idxLC (by simp [m, wireCount]; omega) _, hw1]

end Compiler

-- ============================================================================
-- Section 4: Worked compilation of x^3 + x + 5 = y over ZMod 101
-- ============================================================================

section Demo

private abbrev F₁₀₁ := ZMod 101

/-- The expression `x^3 + x + 5` as an `Expr` over one variable `x = var 0`. -/
def cubicExpr : Expr F₁₀₁ 1 :=
  .add (.add (.mul (.mul (.var 0) (.var 0)) (.var 0)) (.var 0)) (.const 5)

-- Two multiplications give 5 wires (`[1, y, x, v1, v2]`) and 3 constraints.
example : cubicExpr.numMuls = 2 := rfl
example : wireCount cubicExpr = 5 := rfl
example : (compileConstraints cubicExpr).length = 3 := rfl

-- The compiled rows match the hand-written matrices of Examples/Groth16.lean:
--   row 0:  x * x = v1
--   row 1:  v1 * x = v2
--   row 2:  (5 + x + v2) * 1 = y
example : (compileExpr cubicExpr).uRow 0 = ![0, 0, 1, 0, 0] := by decide
example : (compileExpr cubicExpr).vRow 0 = ![0, 0, 1, 0, 0] := by decide
example : (compileExpr cubicExpr).wRow 0 = ![0, 0, 0, 1, 0] := by decide

example : (compileExpr cubicExpr).uRow 1 = ![0, 0, 0, 1, 0] := by decide
example : (compileExpr cubicExpr).vRow 1 = ![0, 0, 1, 0, 0] := by decide
example : (compileExpr cubicExpr).wRow 1 = ![0, 0, 0, 0, 1] := by decide

example : (compileExpr cubicExpr).uRow 2 = ![5, 0, 1, 0, 1] := by decide
example : (compileExpr cubicExpr).vRow 2 = ![1, 0, 0, 0, 0] := by decide
example : (compileExpr cubicExpr).wRow 2 = ![0, 1, 0, 0, 0] := by decide

-- On input `x = 3`, the compiled witness is `[1, 35, 3, 9, 27]` and satisfies
-- the compiled R1CS.
example : compileWitness cubicExpr ![3] = ![1, 35, 3, 9, 27] := by decide

example : (compileExpr cubicExpr).Satisfies (compileWitness cubicExpr ![3]) :=
  (compileExpr_complete cubicExpr ![3]).2.2.2

end Demo

end R1CS
