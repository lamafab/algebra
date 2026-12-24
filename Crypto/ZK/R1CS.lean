import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

-- ============================================================================
-- Rank-1 Constraint Systems (R1CS) and Arithmetic Circuit Compilation
-- ============================================================================
--
-- Before a computation can be turned into a QAP (Crypto/ZK/QAP.lean) or fed
-- into an MLE / sumcheck argument, an arithmetic expression is flattened into
-- a uniform table of rank-1 constraints:
--
--   (left linear combo) * (right linear combo) = (output linear combo)
--
-- Each row holds AT MOST ONE multiplication between wires. Higher-degree
-- expressions must therefore be restructured with helper wires, while
-- additions and constants fold into the linear combinations at zero cost
-- (and a pure linear equality fits via a dummy `* 1` factor, `eqConstraint`
-- in §2). For `x^3 + x + 5 = y`:
--
--   gate 0:   x * x = v1
--   gate 1:   v1 * x = v2
--   gate 2:   (5 + x + v2) * 1 = y
--
-- Packing all wires into one vector `a : Fin m -> F` (with wire 0 fixed to 1,
-- here `a = [1, y, x, v1, v2]`) turns every linear expression into its
-- coordinate vector, evaluated by the dot product `<r, a> = sum_i r_i * a_i`:
--
--   x           <->  [0, 0, 1, 0, 0]
--   5 + x + v2  <->  [5, 0, 1, 0, 1]
--
-- Stacking the `n` rows into three `n`-by-`m` matrices `U, V, W` turns all
-- gate evaluations into matrix-vector products, checked elementwise:
--
--   <uRow k, a> * <vRow k, a> = <wRow k, a>    (i.e. (U*a) o (V*a) = W*a).
--
-- See §4 for the full compiled matrices of `x^3 + x + 5 = y` over ZMod 101.
--
--   §1  Linear combinations over a wire basis
--   §2  Rank-1 constraint systems and basic gadgets
--   §3  Compiling arithmetic expressions to R1CS
--   §4  Worked compilation of x^3 + x + 5 = y over ZMod 101
--
-- Soundness and completeness proofs for the compiler (`compileExpr_sound`,
-- `compileExpr_complete`) and their wire-support helper lemmas live in
-- Crypto/ZK/R1CSHelpers.lean.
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

end Compiler

-- ============================================================================
-- Section 4: Worked compilation of x^3 + x + 5 = y over ZMod 101
-- ============================================================================
--
-- Flattening `x^3 + x + 5 = y` (at `x = 3`, `y = 35`) into at most one
-- multiplication per row introduces two intermediate wires `v1 = x * x` and
-- `v2 = v1 * x`:
--
--   wire index:   0     1    2    3     4
--   variable:     1     y    x   v1    v2
--   values (a): [ 1,   35,   3,   9,   27 ]
--                └───┬───┘  └──────┬──────┘
--                  public       private
--
-- The compiled matrices encode the left, right, and output linear combinations
-- of all three gates:
--
--                 wires: [ 1,  y,  x, v1, v2 ]       dot with a = [1, 35, 3, 9, 27]
--                        ─────────────────────
--   U (left):   gate 0:  [ 0,  0,  1,  0,  0 ]  ──►  x           =  3
--               gate 1:  [ 0,  0,  0,  1,  0 ]  ──►  v1          =  9
--               gate 2:  [ 5,  0,  1,  0,  1 ]  ──►  5 + x + v2  = 35
--
--   V (right):  gate 0:  [ 0,  0,  1,  0,  0 ]  ──►  x           =  3
--               gate 1:  [ 0,  0,  1,  0,  0 ]  ──►  x           =  3
--               gate 2:  [ 1,  0,  0,  0,  0 ]  ──►  1           =  1
--
--   W (output): gate 0:  [ 0,  0,  0,  1,  0 ]  ──►  v1          =  9
--               gate 1:  [ 0,  0,  0,  0,  1 ]  ──►  v2          = 27
--               gate 2:  [ 0,  1,  0,  0,  0 ]  ──►  y           = 35
--
-- Row-by-row check `<uRow k, a> * <vRow k, a> = <wRow k, a>`:
--
--   gate 0:   3 * 3 =  9
--   gate 1:   9 * 3 = 27
--   gate 2:  35 * 1 = 35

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

example : (compileExpr cubicExpr).Satisfies (compileWitness cubicExpr ![3]) := by
  intro k
  fin_cases k <;> decide

end Demo

end R1CS
