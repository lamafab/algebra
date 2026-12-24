# Algebra & Cryptography

A collection of [Lean 4](https://lean-lang.org/) files written as a personal study of modern algebra and its applications to cryptography. Built on top of [Mathlib](https://github.com/leanprover-community/mathlib4).

> **Status:** heavily work in progress. Expect gaps, rough edges, and frequent rewrites; files will be added, restructured, and refined over time as the study progresses.

## Related repositories

Some of the Binius, binary FRI, and Reed-Solomon logic currently in this repository may move to these companion repositories over time:

- [lamafab/binius-research](https://github.com/lamafab/binius-research): study of the Binius proof system for binary circuits (MLE, sumcheck, binary FRI, and visual notes)
- [lamafab/rs-proximity-lean](https://github.com/lamafab/rs-proximity-lean): Lean 4 / Mathlib study of Reed-Solomon codes, list decoding, proximity gaps, and correlated agreement

## Layout

- [Algebra](Algebra/): core algebraic structures
  - [Code](Algebra/Code/)
    - [Hamming](Algebra/Code/Hamming.lean): the [7,4,3] Hamming code; generator and parity-check matrices, codewords, syndrome decoding, single-error correction, and a worked example
    - [Hypergraph](Algebra/Code/Hypergraph.lean): hypergraph incidence matrix as a parity-check matrix, k-uniformity, minimum distance, unique syndrome decoding theorem, and the Hamming [7,4,3] code as a 4-uniform hypergraph
    - [ReedSolomonReedMuller](Algebra/Code/ReedSolomonReedMuller.lean): Reed-Solomon codes (univariate polynomial evaluation over GF(2ᵏ), injectivity and minimum-distance bounds, computed GF(8) demonstration) and Reed-Muller codes (multivariate polynomial evaluation on the boolean hypercube, with RM(1,2) example)
  - [Group](Algebra/Group/)
    - [Cyclic](Algebra/Group/Cyclic.lean): cyclic groups and their connection to ℤ/nℤ
  - [Ring](Algebra/Ring/)
    - [Polynomials](Algebra/Ring/Polynomials.lean): polynomial rings, working over 𝔽₃[X]
    - [RootsInterpolation](Algebra/Ring/RootsInterpolation.lean): the roots bound (Schwartz–Zippel), interpolation, and vanishing polynomials with the general divisibility criterion
    - [Multiplicity](Algebra/Ring/Multiplicity.lean): multiplicity of a root, the degree budget counted with multiplicity, the derivative test for repeated roots, and the characteristic-2 collapse (X − 1)²ʳ = X²ʳ − 1
    - [Ideals](Algebra/Ring/Ideals.lean): ideals, kernels, quotients, and the prime/maximal hierarchy
    - [Euclidean](Algebra/Ring/Euclidean.lean): division with remainder, Bézout's identity, and why ℤ/(p) and F[X]/(m) are fields exactly when the modulus has no factors; the roots bound and its failure over ℤ/6ℤ
    - [Multilinear](Algebra/Ring/Multilinear.lean): multivariate polynomials, the multivariate Schwartz–Zippel bound, and the multilinear extension (MLE) of boolean functions over 𝔽₂
  - [Field](Algebra/Field/)
    - [Galois](Algebra/Field/Galois.lean): finite fields GF(pⁿ) and their structure
    - [Characteristic](Algebra/Field/Characteristic.lean): the characteristic of a field; why it is prime, char-2 facts (x = −x, translation involutions), the freshman's dream, and the squaring dichotomy (2-to-1 odd vs 1-to-1 char 2)
    - [QuadraticResidues](Algebra/Field/QuadraticResidues.lean): squares in 𝔽ₚ, Euler's criterion, and the Legendre symbol
    - [RootsOfUnity](Algebra/Field/RootsOfUnity.lean): roots of unity in finite fields, primitive roots, and the connection to cyclic subgroups
    - [BinaryFields](Algebra/Field/BinaryFields.lean): GF(2) and GF(2ⁿ), boolean gates as polynomials, Freshman's dream, Frobenius, and trace map
    - [G8](Algebra/Field/G8.lean): GF(8) hand-rolled as bit triples with schoolbook multiplication, so worked examples can evaluate with decide
    - [VectorSpaces](Algebra/Field/VectorSpaces.lean): GF(p)ⁿ versus GF(pⁿ): the product ring versus the field; same additive group and dimension, different multiplication; when a collection of vectors fails to be a basis
- [Crypto](Crypto/): cryptographic schemes built on the above
  - [DiffieHellman](Crypto/DiffieHellman.lean): key exchange in a cyclic group
  - [Rsa](Crypto/Rsa.lean): RSA correctness from Bézout and Euler's theorem
  - [EllipticCurves](Crypto/EllipticCurves.lean): Weierstrass curves over finite fields
  - [Pairings](Crypto/Pairings.lean): bilinear pairings as an abstract interface; derived exponent and prime-order `ZMod q` scalar laws, a toy multiplication pairing over 𝔽ₚ, the decisional Diffie-Hellman check, Joux tripartite key agreement, and BLS signatures with aggregation
  - [Paillier](Crypto/Paillier.lean): additively homomorphic encryption, decryption correctness proven as algebra
  - [McEliece](Crypto/McEliece.lean): code-based encryption; scrambling by S·G·P, decryption correctness from a decoder hypothesis, and a fully executable [7,4,3] Hamming code instance
  - [Merkle](Crypto/Merkle.lean): binary hash trees and authentication paths; honest paths verify, plus a concrete tree over GF(8) showing a nonlinear hash is binding where a+b is not
  - [ZK](Crypto/ZK/)
    - [Schnorr](Crypto/ZK/Schnorr.lean): sigma protocol for knowledge of a discrete log; completeness, special soundness, and honest-verifier zero-knowledge
    - [Bulletproofs](Crypto/ZK/Bulletproofs.lean): Pedersen commitments, the polynomial identity behind range proofs, and logarithmic-size inner-product folding, with a computed four-coordinate proof
    - [Sumcheck](Crypto/ZK/Sumcheck.lean): the sumcheck protocol on the boolean hypercube; the soundness per round is read off the multivariate Schwartz–Zippel bound
    - [BinaryFRI](Crypto/ZK/BinaryFRI.lean): proximity testing over binary fields; additive folding via q(x) = x² + β·x, the fold chain, and the Reed-Solomon distance properties behind the proximity question
    - [EvalOpening](Crypto/ZK/EvalOpening.lean): the evaluation opening p(r) = v at a point outside the committed domain, via the quotient (p − v)/(X − r); a false claim is far from every codeword of the smaller code
    - [Binius](Crypto/ZK/Binius.lean): the full binary-field argument for a boolean circuit, end to end on an AND gate; MLE → sumcheck → binary FRI → Merkle, with the soundness budget
    - [R1CS](Crypto/ZK/R1CS.lean): rank-1 constraint systems and arithmetic-circuit compilation; wire-basis linear combinations, equality and boolean gadgets, a mechanical `Expr → R1CS` compiler, and `x^3 + x + 5 = y` compiled over `ZMod 101`
    - [R1CSHelpers](Crypto/ZK/R1CSHelpers.lean): wire-support framing lemmas and soundness/completeness proofs for the `Expr → R1CS` compiler in `R1CS.lean`
    - [QAP](Crypto/ZK/QAP.lean): Quadratic Arithmetic Programs (QAP); row-to-column Lagrange compilation from `R1CS`, the R1CS-to-QAP divisibility equivalence, and quotient degree bounds
    - [Groth16](Crypto/ZK/Groth16.lean): constant-size pairing-based zk-SNARK; trusted setup (SRS), three-element proofs, completeness, perfect zero-knowledge via trapdoor simulation and blinding bijection, and algebraic soundness extraction in the AGM/GGM
- [Examples](Examples/): end-to-end runs that wire the pieces above together
  - [Sumcheck](Examples/Sumcheck.lean): a sumcheck run over ℤ/7ℤ with a quadratic round polynomial, where two values cannot serve as the message and the challenges land outside the interpolation nodes
  - [BinaryFRI](Examples/BinaryFRI.lean): a binary FRI micro-run over GF(8) (Algebra/Field/G8.lean); a real RS [8, 4, 5] codeword of a message polynomial and two fold rounds down to a constant, with the verifier's fiber checks at each round
  - [G8Bits](Examples/G8Bits.lean): GF(8) in raw bit triples; the basis as 100, 010, 001, addition as XOR, and multiplication as shift-and-fold with the modulus as the fold pattern
  - [Groth16](Examples/Groth16.lean): end-to-end Groth16 run for `x^3 + x + 5 = y` over `ZMod 101` with `mulPairing 101`; R1CS, explicit QAP, honest proof with blinding, tampering rejection, and a toxic-waste forgery for an unsatisfiable claim

## Build

```sh
lake build
```

The Mathlib revision is pinned in [lakefile.toml](lakefile.toml).

![Structures](assets/structures.png)
