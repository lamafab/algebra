import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Module.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic

-- ============================================================================
-- Bilinear Pairings
-- ============================================================================
--
-- A bilinear pairing is a map
--
--   e : G₁ × G₂ → G_T
--
-- from two additive groups to a multiplicative group that is linear in each
-- argument separately:
--
--   e(P + P', Q)  = e(P, Q) · e(P', Q)
--   e(P, Q + Q')  = e(P, Q) · e(P, Q')
--
-- and non-degenerate: if e(P, Q) = 1 for every Q then P = 0, and
-- symmetrically. In cryptography all three groups share one prime order r.
--
-- The workhorse consequence is the exponent law of §2:
--
--   e(a • P, b • Q) = e(P, Q)^(a·b).
--
-- A hidden scalar in each input turns into one multiplication in the
-- exponent. That single multiplication, checkable by anyone, is what
-- pairings buy over plain groups: §4 (decisional Diffie-Hellman becomes
-- easy), §5 (three-party key agreement in one round), §6 (short
-- signatures, and their aggregation).
--
-- Where the groups come from in practice, not formalized here: G₁ and G₂
-- are prime-order subgroups of elliptic curve points (EllipticCurves.lean),
-- and G_T is a subgroup of 𝔽_{pᵏ}ˣ for the embedding degree k. The actual
-- maps (Weil, Tate, ate pairings, computed by Miller's algorithm) are
-- substantial algebraic geometry; everything below needs only the abstract
-- interface of §1.
--
-- When G₁ = G₂ the pairing is called symmetric (type 1). Deployed schemes
-- use asymmetric pairings (type 3, no efficient map between G₁ and G₂) on
-- pairing-friendly curves such as BN254 or BLS12-381; the interface here
-- keeps G₁ and G₂ separate so both cases fit.
--
--   §1  The pairing interface
--   §2  Derived exponent laws
--   §3  A toy pairing: multiplication in 𝔽ₚ
--   §4  What a pairing buys: the decisional Diffie-Hellman check
--   §5  Application: Joux tripartite key agreement
--   §6  Application: BLS signatures and aggregation
--   §7  Prime-order scalar laws over ZMod q
-- ============================================================================

-- ============================================================================
-- Section 1: The pairing interface
-- ============================================================================

section Interface

/-- A bilinear pairing between additive groups G₁, G₂ and a multiplicative
group GT.

Bilinearity is stated as additivity in each argument; the scalar versions
(`e (n • P) Q = e P Q ^ n`) are derived in §2. Non-degeneracy says the only
element that pairs trivially with everything is zero; §4 relies on it to
make the DDH check reject false tuples rather than pass vacuously. -/
structure BilinearPairing
    (G₁ G₂ : Type*) [AddCommGroup G₁] [AddCommGroup G₂]
    (GT : Type*) [CommGroup GT] where
  e : G₁ → G₂ → GT
  map_add_left : ∀ P P' : G₁, ∀ Q : G₂, e (P + P') Q = e P Q * e P' Q
  map_add_right : ∀ P : G₁, ∀ Q Q' : G₂, e P (Q + Q') = e P Q * e P Q'
  nondegenerate_left : ∀ P : G₁, (∀ Q : G₂, e P Q = 1) → P = 0
  nondegenerate_right : ∀ Q : G₂, (∀ P : G₁, e P Q = 1) → Q = 0

end Interface

-- ============================================================================
-- Section 2: Derived exponent laws
-- ============================================================================
--
-- Additivity in each argument upgrades to scalar laws by induction. The
-- final one, `map_nsmul_nsmul`, is the identity every pairing-based
-- protocol actually uses.

section Laws

namespace BilinearPairing

variable {G₁ G₂ GT : Type*} [AddCommGroup G₁] [AddCommGroup G₂] [CommGroup GT]
  (pair : BilinearPairing G₁ G₂ GT)

-- Zero pairs trivially: from e(0, Q) = e(0 + 0, Q) = e(0, Q)² cancel one
-- factor.
theorem map_zero_left (Q : G₂) : pair.e 0 Q = 1 := by
  have h : pair.e 0 Q * pair.e 0 Q = pair.e 0 Q * 1 := by
    rw [← pair.map_add_left 0 0 Q]; simp
  exact mul_left_cancel h

theorem map_zero_right (P : G₁) : pair.e P 0 = 1 := by
  have h : pair.e P 0 * pair.e P 0 = pair.e P 0 * 1 := by
    rw [← pair.map_add_right P 0 0]; simp
  exact mul_left_cancel h

-- Negation inverts: e(-P, Q) · e(P, Q) = e(-P + P, Q) = 1.
theorem map_neg_left (P : G₁) (Q : G₂) : pair.e (-P) Q = (pair.e P Q)⁻¹ := by
  have h : pair.e (-P) Q * pair.e P Q = 1 := by
    rw [← pair.map_add_left, neg_add_cancel, pair.map_zero_left]
  exact eq_inv_of_mul_eq_one_left h

theorem map_neg_right (P : G₁) (Q : G₂) : pair.e P (-Q) = (pair.e P Q)⁻¹ := by
  have h : pair.e P (-Q) * pair.e P Q = 1 := by
    rw [← pair.map_add_right, neg_add_cancel, pair.map_zero_right]
  exact eq_inv_of_mul_eq_one_left h

-- ℕ-scalars come out of the left argument as exponents.
theorem map_nsmul_left (n : ℕ) (P : G₁) (Q : G₂) :
    pair.e (n • P) Q = (pair.e P Q) ^ n := by
  induction n with
  | zero => rw [zero_nsmul, pair.map_zero_left, pow_zero]
  | succ k ih => rw [succ_nsmul, pair.map_add_left, ih, pow_succ]

theorem map_nsmul_right (n : ℕ) (P : G₁) (Q : G₂) :
    pair.e P (n • Q) = (pair.e P Q) ^ n := by
  induction n with
  | zero => rw [zero_nsmul, pair.map_zero_right, pow_zero]
  | succ k ih => rw [succ_nsmul, pair.map_add_right, ih, pow_succ]

-- The master law: e(a • P, b • Q) = e(P, Q)^(a·b).
theorem map_nsmul_nsmul (a b : ℕ) (P : G₁) (Q : G₂) :
    pair.e (a • P) (b • Q) = (pair.e P Q) ^ (a * b) := by
  rw [pair.map_nsmul_left, pair.map_nsmul_right, ← pow_mul, Nat.mul_comm]

end BilinearPairing

end Laws

-- ============================================================================
-- Section 3: A toy pairing: multiplication in 𝔽ₚ
-- ============================================================================
--
-- The simplest bilinear map in sight is multiplication itself:
--
--   e(x, y) = x · y   on  (𝔽ₚ, +) × (𝔽ₚ, +),
--
-- with the target (𝔽ₚ, +) written multiplicatively via the `Multiplicative`
-- type tag so that bilinearity reads as distributivity:
--
--   (x + x') · y  =  x·y + x'·y.
--
-- This instance is for demonstrations only. The discrete logarithm in
-- (𝔽ₚ, +) is division, so every hardness assumption fails here. Real
-- pairings use elliptic curve subgroups where the discrete log is hard;
-- the algebra is identical, which is why the toy instance can exercise the
-- interface honestly.

section Toy

variable (p : ℕ)

/-- The multiplication pairing on 𝔽ₚ: `e x y = x * y`, target written
multiplicatively. Non-degeneracy is evaluation against 1, which reveals the
scalar. Algebraically the instance works for any modulus; the cryptographically
meaningful case is prime order. -/
def mulPairing : BilinearPairing (ZMod p) (ZMod p) (Multiplicative (ZMod p)) where
  e x y := Multiplicative.ofAdd (x * y)
  map_add_left x x' y := by
    show Multiplicative.ofAdd ((x + x') * y) = _
    rw [add_mul, ofAdd_add]
  map_add_right x y y' := by
    show Multiplicative.ofAdd (x * (y + y')) = _
    rw [mul_add, ofAdd_add]
  nondegenerate_left x h := by
    have h1 : Multiplicative.ofAdd (x * 1) = (1 : Multiplicative (ZMod p)) := h 1
    have h2 := congrArg Multiplicative.toAdd h1
    simpa using h2
  nondegenerate_right y h := by
    have h1 : Multiplicative.ofAdd (1 * y) = (1 : Multiplicative (ZMod p)) := h 1
    have h2 := congrArg Multiplicative.toAdd h1
    simpa using h2

-- Over 𝔽₇ the map really does multiply: e(2, 3) is the multiplicative copy
-- of 6.
example : (mulPairing 7).e 2 3 = Multiplicative.ofAdd (6 : ZMod 7) := by decide

-- The exponent law, checked numerically: e(2·3, 4) = e(3, 4)². Both sides
-- are the multiplicative copy of 24 ≡ 3 (mod 7).
example : (mulPairing 7).e (2 • (3 : ZMod 7)) 4
    = ((mulPairing 7).e 3 4) ^ 2 := by decide

end Toy

-- ============================================================================
-- Section 4: What a pairing buys: the decisional Diffie-Hellman check
-- ============================================================================
--
-- In a plain group, given (P, a•P, b•P, c•P) there is no feasible way to
-- tell whether c•P = (a·b)•P; that intractability is the decisional
-- Diffie-Hellman assumption behind DiffieHellman.lean and EllipticCurves.lean.
--
-- A symmetric pairing dissolves it. Compare:
--
--   e(a•P, b•P) = e(P, P)^(a·b)     with     e(P, c•P) = e(P, P)^c.
--
-- The tuple is a real DH tuple iff the two values agree. So in
-- pairing groups DDH is easy while the computational problem (produce
-- (a·b)•P from scratch) stays hard: the pairing multiplies exponents once,
-- but nothing lets you multiply twice.

section DDH

variable {G GT : Type*} [AddCommGroup G] [CommGroup GT]
  (pair : BilinearPairing G G GT)

-- The check accepts honest tuples: e(a•P, b•P) = e(P, (a·b)•P).
theorem ddh_check_complete (P : G) (a b : ℕ) :
    pair.e (a • P) (b • P) = pair.e P ((a * b) • P) := by
  rw [pair.map_nsmul_nsmul, pair.map_nsmul_right]

-- Rejection of false tuples needs e(P, P) to have the same order as P,
-- which for prime-order groups follows from non-degeneracy; §7 proves the
-- full bidirectional check `mul_check_iff` over ZMod q, and we demonstrate
-- rejection numerically below.

-- Over the toy pairing with P = 1: (2, 3, 6) passes, (2, 3, 5) fails.
example : (mulPairing 7).e (2 • (1 : ZMod 7)) (3 • 1)
    = (mulPairing 7).e 1 (6 • 1) := by decide

example : (mulPairing 7).e (2 • (1 : ZMod 7)) (3 • 1)
    ≠ (mulPairing 7).e 1 (5 • 1) := by decide

end DDH

-- ============================================================================
-- Section 5: Application: Joux tripartite key agreement
-- ============================================================================
--
-- Diffie-Hellman agrees a key between two parties in one round. Before
-- pairings, three parties needed two rounds. Joux (2000) does it in one
-- with a symmetric pairing:
--
--   Alice, Bob, Carol pick secrets a, b, c and broadcast a•P, b•P, c•P.
--   Alice computes  e(b•P, c•P)^a,
--   Bob computes    e(a•P, c•P)^b,
--   Carol computes  e(a•P, b•P)^c.
--
-- All three land on e(P, P)^(a·b·c), since each party contributes its own
-- secret as the outer exponent after the pairing has multiplied the other
-- two. An eavesdropper sees only the three public points; extracting the
-- key is a pairing variant of the computational DH problem.

section Joux

variable {G GT : Type*} [AddCommGroup G] [CommGroup GT]
  (pair : BilinearPairing G G GT)

theorem joux_alice (P : G) (a b c : ℕ) :
    (pair.e (b • P) (c • P)) ^ a = (pair.e P P) ^ (a * b * c) := by
  rw [pair.map_nsmul_nsmul, ← pow_mul, Nat.mul_comm (b * c) a, ← Nat.mul_assoc]

theorem joux_bob (P : G) (a b c : ℕ) :
    (pair.e (a • P) (c • P)) ^ b = (pair.e P P) ^ (a * b * c) := by
  rw [pair.map_nsmul_nsmul, ← pow_mul, Nat.mul_comm (a * c) b, ← Nat.mul_assoc,
    Nat.mul_comm b a]

theorem joux_carol (P : G) (a b c : ℕ) :
    (pair.e (a • P) (b • P)) ^ c = (pair.e P P) ^ (a * b * c) := by
  rw [pair.map_nsmul_nsmul, ← pow_mul]

-- All three computations agree on one shared key.
theorem joux_shared_key (P : G) (a b c : ℕ) :
    (pair.e (b • P) (c • P)) ^ a = (pair.e P P) ^ (a * b * c)
    ∧ (pair.e (a • P) (c • P)) ^ b = (pair.e P P) ^ (a * b * c)
    ∧ (pair.e (a • P) (b • P)) ^ c = (pair.e P P) ^ (a * b * c) :=
  ⟨joux_alice pair P a b c, joux_bob pair P a b c, joux_carol pair P a b c⟩

-- Numerically over the toy pairing: with a=2, b=3, c=5, P=1, Alice's
-- computation e(3•1, 5•1)² is the shared key e(1, 1)³⁰.
example : ((mulPairing 7).e (3 • (1 : ZMod 7)) (5 • 1)) ^ 2
    = ((mulPairing 7).e 1 1) ^ (2 * 3 * 5) := by decide

end Joux

-- ============================================================================
-- Section 6: Application: BLS signatures
-- ============================================================================
--
-- BLS (Boneh-Lynn-Shacham, 2001) is the shortest signature scheme known:
-- one group element, verified by one pairing equation. It uses the
-- asymmetric interface, with signatures in G₁ and public keys in G₂:
--
--   keygen:  secret x, public key pk = x • G₂ for a fixed generator G₂.
--   sign:    hash the message to H(m) ∈ G₁, output σ = x • H(m).
--   verify:  accept iff e(σ, G₂) = e(H(m), pk).
--
-- Correctness is one application of bilinearity: both sides equal
-- e(H(m), G₂)^x. What is not covered here: hashing into the group (a
-- construction of its own), and unforgeability, which rests on the
-- computational DH problem in G₁ inside the random oracle model.
--
-- Aggregation is the deployment story: signatures are group elements, so
-- they add. A summed signature verifies against the summed public key when
-- all signers sign one message, or against a product of pairings when the
-- messages differ. One group element then authenticates the whole set,
-- which is why BLS is used for validator signatures in consensus
-- protocols.
--
-- Caveat, not formalized: same-message aggregation is only safe with a
-- defense against rogue public keys. A signer can register a crafted key
-- pk' = x'•G₂ − Σ pkᵢ that absorbs the other keys, making the aggregate
-- key effectively their own, and then sign alone on everyone's behalf.
-- Deployments require a proof of possession of each secret key, or make
-- each signer's contribution use a key-dependent coefficient.

section BLS

variable {G₁ G₂ GT : Type*} [AddCommGroup G₁] [AddCommGroup G₂] [CommGroup GT]
  (pair : BilinearPairing G₁ G₂ GT)

/-- BLS verification correctness: an honestly formed signature verifies. -/
theorem bls_verify (G₂gen : G₂) (x : ℕ) (hm : G₁) :
    pair.e (x • hm) G₂gen = pair.e hm (x • G₂gen) := by
  rw [pair.map_nsmul_left, pair.map_nsmul_right]

-- Numerically over the toy pairing: secret x = 4, message hash 2,
-- generator 1. The signature is 4•2 and the two sides agree.
example : (mulPairing 7).e (4 • (2 : ZMod 7)) 1
    = (mulPairing 7).e 2 (4 • 1) := by decide

-- ----------------------------------------------------------------------------
-- Signature aggregation
-- ----------------------------------------------------------------------------

/-- Aggregation on one message: the sum of the signatures verifies against
the sum of the public keys. Each signer holds secret `x i`, publishes
`x i • G₂gen`, and contributes `x i • hm`. -/
theorem bls_verify_aggregate {ι : Type*} [DecidableEq ι] (s : Finset ι) (x : ι → ℕ)
    (G₂gen : G₂) (hm : G₁) :
    pair.e (∑ i ∈ s, x i • hm) G₂gen = pair.e hm (∑ i ∈ s, x i • G₂gen) := by
  induction s using Finset.induction_on with
  | empty => simp [pair.map_zero_left, pair.map_zero_right]
  | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, pair.map_add_left,
        pair.map_add_right, bls_verify pair, ih]

/-- Aggregation across messages: the sum of the signatures verifies against
the product of the per-signer pairings. Signer i hashes their own message
to `H i`. -/
theorem bls_verify_aggregate_distinct {ι : Type*} [DecidableEq ι] (s : Finset ι) (x : ι → ℕ)
    (G₂gen : G₂) (H : ι → G₁) :
    pair.e (∑ i ∈ s, x i • H i) G₂gen
      = ∏ i ∈ s, pair.e (H i) (x i • G₂gen) := by
  induction s using Finset.induction_on with
  | empty => simp [pair.map_zero_left]
  | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.prod_insert hi, pair.map_add_left, ih,
        bls_verify pair]

-- Numerically over the toy pairing: two signers with secrets 2 and 3 share
-- the message hash 1; the summed signature verifies against the summed key.
example : (mulPairing 7).e ((2 • (1 : ZMod 7)) + (3 • 1)) 1
    = (mulPairing 7).e 1 ((2 • 1) + (3 • 1)) := by decide

-- Distinct messages: signer 2 hashes to 2, signer 3 hashes to 5; the summed
-- signature verifies against the product of the two pairings.
example : (mulPairing 7).e ((2 • (2 : ZMod 7)) + (3 • 5)) 1
    = (mulPairing 7).e 2 (2 • 1) * (mulPairing 7).e 5 (3 • 1) := by decide

end BLS

-- ============================================================================
-- Section 7: Prime-order scalar laws over ZMod q
-- ============================================================================
--
-- Pairing-based SNARKs (such as Groth16) do scalar arithmetic in a prime
-- field ZMod q, using subtraction, inverses, and linear combinations. When
-- G1 and G2 are ZMod q modules and GT has exponent q (every x satisfies
-- x^q = 1), the Nat-scalar laws of §2 upgrade directly to ZMod q scalars:
--
--   e(a * P, b * Q) = e(P, Q)^((a * b).val).
--
-- No new pairing structure is needed; `mulPairing q` satisfies these
-- hypotheses immediately.

section PrimeOrder

namespace BilinearPairing

variable {G₁ G₂ GT : Type*} [AddCommGroup G₁] [AddCommGroup G₂] [CommGroup GT]
  (pair : BilinearPairing G₁ G₂ GT)

/-- Bilinearity over finite sums in the left argument. -/
theorem map_sum_left {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → G₁) (Q : G₂) :
    pair.e (∑ i ∈ s, f i) Q = ∏ i ∈ s, pair.e (f i) Q := by
  induction s using Finset.induction_on with
  | empty => simp [pair.map_zero_left]
  | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.prod_insert hi, pair.map_add_left, ih]

/-- Bilinearity over finite sums in the right argument. -/
theorem map_sum_right {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (P : G₁) (g : ι → G₂) :
    pair.e P (∑ i ∈ s, g i) = ∏ i ∈ s, pair.e P (g i) := by
  induction s using Finset.induction_on with
  | empty => simp [pair.map_zero_right]
  | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.prod_insert hi, pair.map_add_right, ih]

/-- In a `ZMod q` module, scalar multiplication by `a : ZMod q` agrees with
natural-number scaling by `a.val`. -/
theorem zmod_smul_eq_val_nsmul {G : Type*} [AddCommGroup G] {q : ℕ} [NeZero q]
    [Module (ZMod q) G] (a : ZMod q) (P : G) :
    a • P = a.val • P := by
  rw [← Nat.cast_smul_eq_nsmul (ZMod q), ZMod.natCast_zmod_val]

/-- Congruent natural exponents give equal powers in a group of exponent `q`. -/
theorem pow_eq_pow_of_modEq {q : ℕ} (hGT : ∀ x : GT, x ^ q = 1) (x : GT)
    {n m : ℕ} (h : n ≡ m [MOD q]) : x ^ n = x ^ m :=
  pow_eq_pow_iff_modEq.mpr (h.of_dvd (orderOf_dvd_of_pow_eq_one (hGT x)))

/-- Target-group exponent addition over `ZMod q`. -/
theorem pow_add_zmod {q : ℕ} [NeZero q] (hGT : ∀ x : GT, x ^ q = 1) (x : GT) (a b : ZMod q) :
    x ^ (a + b).val = x ^ a.val * x ^ b.val := by
  rw [← pow_add]
  exact pow_eq_pow_of_modEq hGT x (by rw [ZMod.val_add]; exact Nat.mod_modEq _ _)

/-- Target-group exponent multiplication over `ZMod q`. -/
theorem pow_mul_zmod {q : ℕ} (hGT : ∀ x : GT, x ^ q = 1) (x : GT) (a b : ZMod q) :
    x ^ (a * b).val = (x ^ a.val) ^ b.val := by
  rw [← pow_mul]
  exact pow_eq_pow_of_modEq hGT x (by rw [ZMod.val_mul]; exact Nat.mod_modEq _ _)

/-- Target-group product over a finite sum of `ZMod q` exponents. -/
theorem prod_pow_zmod {ι : Type*} [DecidableEq ι] {q : ℕ} [NeZero q]
    (hGT : ∀ x : GT, x ^ q = 1) (x : GT) (s : Finset ι) (f : ι → ZMod q) :
    ∏ i ∈ s, x ^ (f i).val = x ^ (∑ i ∈ s, f i).val := by
  induction s using Finset.induction_on with
  | empty => simp [ZMod.val_zero]
  | insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, pow_add_zmod hGT]

/-- In a prime-order target group, powers of any nonidentity element are
injective on `ZMod q`. -/
theorem pow_zmod_injective {q : ℕ} [Fact q.Prime] (hGT : ∀ x : GT, x ^ q = 1)
    {x : GT} (hx : x ≠ 1) {a b : ZMod q} (h : x ^ a.val = x ^ b.val) :
    a = b := by
  have hdvd : orderOf x ∣ q := orderOf_dvd_of_pow_eq_one (hGT x)
  have hord_ne : orderOf x ≠ 1 := by
    intro h1
    exact hx (orderOf_eq_one_iff.mp h1)
  have hord : orderOf x = q := (Nat.dvd_prime Fact.out).mp hdvd |>.resolve_left hord_ne
  have hmod : a.val ≡ b.val [MOD orderOf x] := pow_eq_pow_iff_modEq.mp h
  rw [hord] at hmod
  have hcast : ((a.val : ℕ) : ZMod q) = ((b.val : ℕ) : ZMod q) :=
    (ZMod.natCast_eq_natCast_iff a.val b.val q).mpr hmod
  simpa [ZMod.natCast_zmod_val] using hcast

/-- Left scalar law over `ZMod q`. -/
theorem map_zmod_smul_left {q : ℕ} [NeZero q] [Module (ZMod q) G₁]
    (a : ZMod q) (P : G₁) (Q : G₂) :
    pair.e (a • P) Q = (pair.e P Q) ^ a.val := by
  rw [zmod_smul_eq_val_nsmul, pair.map_nsmul_left]

/-- Right scalar law over `ZMod q`. -/
theorem map_zmod_smul_right {q : ℕ} [NeZero q] [Module (ZMod q) G₂]
    (P : G₁) (b : ZMod q) (Q : G₂) :
    pair.e P (b • Q) = (pair.e P Q) ^ b.val := by
  rw [zmod_smul_eq_val_nsmul, pair.map_nsmul_right]

/-- Master field-scalar exponent law: `e(a • P, b • Q) = e(P, Q)^((a * b).val)`. -/
theorem map_zmod_smul_smul {q : ℕ} [NeZero q]
    [Module (ZMod q) G₁] [Module (ZMod q) G₂]
    (hGT : ∀ x : GT, x ^ q = 1) (a b : ZMod q) (P : G₁) (Q : G₂) :
    pair.e (a • P) (b • Q) = (pair.e P Q) ^ (a * b).val := by
  rw [pair.map_zmod_smul_left, pair.map_zmod_smul_right, pow_mul_zmod hGT,
    ← pow_mul, ← pow_mul, Nat.mul_comm]

/-- Public multiplication check on hidden scalars: when `e(P, Q) ≠ 1` in a
prime-order target group, `e(a • P, b • Q) = e(c • P, Q)` holds if and only if
`a * b = c` in `ZMod q`.

Given only the public group elements `a • P`, `b • Q`, `c • P` and generators
`P`, `Q`, anyone can test `a * b = c` without learning the secret scalars `a`,
`b`, or `c`. -/
theorem mul_check_iff {q : ℕ} [Fact q.Prime]
    [Module (ZMod q) G₁] [Module (ZMod q) G₂]
    (hGT : ∀ x : GT, x ^ q = 1) {P : G₁} {Q : G₂} (hgen : pair.e P Q ≠ 1)
    (a b c : ZMod q) :
    pair.e (a • P) (b • Q) = pair.e (c • P) Q ↔ a * b = c := by
  rw [pair.map_zmod_smul_smul hGT, pair.map_zmod_smul_left]
  constructor
  · exact pow_zmod_injective hGT hgen
  · intro h
    rw [h]

end BilinearPairing

/-- The target group of `mulPairing q` has exponent `q`. -/
theorem mulPairing_target_pow_eq_one (q : ℕ) (x : Multiplicative (ZMod q)) :
    x ^ q = 1 := by
  change Multiplicative.ofAdd (q • Multiplicative.toAdd x) = Multiplicative.ofAdd 0
  rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]

/-- The toy pairing evaluates `(a * 1, b * 1)` to `e(1, 1)^((a * b).val)` over
`ZMod 7`, including negative scalars. -/
example : (mulPairing 7).e ((-2 : ZMod 7) • (1 : ZMod 7)) ((3 : ZMod 7) • (1 : ZMod 7))
    = ((mulPairing 7).e 1 1) ^ (((-2 : ZMod 7) * 3).val) :=
  (mulPairing 7).map_zmod_smul_smul (mulPairing_target_pow_eq_one 7) (-2) 3 1 1

end PrimeOrder

-- ============================================================================
-- TODOs
-- ============================================================================
-- * The real maps: Weil and Tate pairings on curve points, via divisors and
--   Miller's algorithm. This needs much more algebraic geometry than the
--   repository currently has.
-- * Embedding degree and pairing-friendly curves (BN254, BLS12-381): why a
--   generic curve does not admit a usable pairing.
-- * Product-of-pairings verification equations are used in Crypto/ZK/Groth16.lean.
