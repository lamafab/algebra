import Crypto.ZK.R1CS

-- ============================================================================
-- Helper lemmas and correctness proofs for the R1CS expression compiler
-- ============================================================================
--
-- Companion to Crypto/ZK/R1CS.lean. The definitions of `R1CS`, `Expr`,
-- `compileExpr`, and `compileWitness` live there; this file collects the
-- wire-support framing lemmas and proves compiler soundness and completeness:
--
--   * `compileExpr_sound`: any wire assignment satisfying `compileExpr e`
--     with `a 0 = 1` and `a (2 + i) = env i` must have `a 1 = e.eval env`.
--   * `compileExpr_complete`: `compileWitness e env` populates wire 0 with 1,
--     wire 1 with `e.eval env`, wires `2 + i` with `env i`, and satisfies
--     `compileExpr e`.
-- ============================================================================

namespace R1CS

section CompilerProofs

variable {F : Type*} [Semiring F] {nVars : ℕ}

-- ----------------------------------------------------------------------------
-- Wire indexing and support framing lemmas
-- ----------------------------------------------------------------------------

theorem inner_idxLC {m idx : ℕ} (h : idx < m) (a : Fin m → F) :
    inner (idxLC m idx) a = a ⟨idx, h⟩ := by
  unfold inner idxLC
  rw [Finset.sum_eq_single ⟨idx, h⟩]
  · simp
  · intro j _ hne
    have hval : j.val ≠ idx := fun hv => hne (Fin.ext hv)
    simp [hval]
  · intro habs
    exact absurd (Finset.mem_univ _) habs

theorem inner_constAt {m : ℕ} (hm : 0 < m) (c : F) (a : Fin m → F)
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
def LCSupportedBelow {m : ℕ} (bound : ℕ) (r : LC F m) : Prop :=
  ∀ j : Fin m, bound ≤ j.val → r j = 0

/-- A constraint only reads indices `< bound`. -/
def ConstraintSupportedBelow {m : ℕ} (bound : ℕ) (c : Constraint F m) : Prop :=
  LCSupportedBelow bound c.u ∧ LCSupportedBelow bound c.v ∧ LCSupportedBelow bound c.w

theorem lcSupportedBelow_mono {m b₁ b₂ : ℕ} {r : LC F m}
    (hb : b₁ ≤ b₂) (h : LCSupportedBelow b₁ r) : LCSupportedBelow b₂ r :=
  fun j hj => h j (le_trans hb hj)

theorem constraintSupportedBelow_mono {m b₁ b₂ : ℕ} {c : Constraint F m}
    (hb : b₁ ≤ b₂) (h : ConstraintSupportedBelow b₁ c) :
    ConstraintSupportedBelow b₂ c :=
  ⟨lcSupportedBelow_mono hb h.1, lcSupportedBelow_mono hb h.2.1, lcSupportedBelow_mono hb h.2.2⟩

theorem inner_eq_of_agree_lt {m bound : ℕ} {r : LC F m}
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
theorem compileAt_supported (m next : ℕ) (e : Expr F nVars)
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
theorem fillWitness_eq_of_outside (m next : ℕ) (e : Expr F nVars)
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

-- ----------------------------------------------------------------------------
-- Soundness and completeness of `compileAt` and `compileExpr`
-- ----------------------------------------------------------------------------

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

end CompilerProofs

end R1CS
