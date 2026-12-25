# Algebra & Cryptography

A collection of [Lean 4](https://lean-lang.org/) files written as a personal study of modern algebra and its applications to cryptography. Built on top of [Mathlib](https://github.com/leanprover-community/mathlib4).

> **Status:** heavily work in progress. Expect gaps, rough edges, and frequent rewrites; files will be added, restructured, and refined over time as the study progresses.

## Related repositories

Some of the Binius, binary FRI, and Reed-Solomon logic currently in this repository may move to these companion repositories over time:

- [lamafab/binius-research](https://github.com/lamafab/binius-research): study of the Binius proof system for binary circuits (MLE, sumcheck, binary FRI, and visual notes)
- [lamafab/rs-proximity-lean](https://github.com/lamafab/rs-proximity-lean): study of Reed-Solomon codes, list decoding, proximity gaps, and correlated agreement

## Overview

- [Algebra](Algebra/): core algebraic structures
  - [Code](Algebra/Code/)
    - [Hamming](Algebra/Code/Hamming.lean): [7,4,3] Hamming code and syndrome decoding
    - [Hypergraph](Algebra/Code/Hypergraph.lean): parity-check codes from hypergraph incidence matrices
    - [ReedSolomonReedMuller](Algebra/Code/ReedSolomonReedMuller.lean): Reed-Solomon and Reed-Muller evaluation codes
  - [Group](Algebra/Group/)
    - [Cyclic](Algebra/Group/Cyclic.lean): cyclic groups and ℤ/nℤ
  - [Ring](Algebra/Ring/)
    - [Polynomials](Algebra/Ring/Polynomials.lean): polynomial rings over 𝔽₃[X]
    - [RootsInterpolation](Algebra/Ring/RootsInterpolation.lean): roots bound, interpolation, and vanishing polynomials
    - [Multiplicity](Algebra/Ring/Multiplicity.lean): root multiplicity, derivatives, and characteristic 2
    - [Ideals](Algebra/Ring/Ideals.lean): ideals, quotients, and prime/maximal hierarchy
    - [Euclidean](Algebra/Ring/Euclidean.lean): Euclidean division, Bézout, and quotient fields
    - [Multilinear](Algebra/Ring/Multilinear.lean): multivariate Schwartz–Zippel and multilinear extensions
  - [Field](Algebra/Field/)
    - [Galois](Algebra/Field/Galois.lean): finite fields GF(pⁿ)
    - [Characteristic](Algebra/Field/Characteristic.lean): field characteristic and Frobenius squaring
    - [QuadraticResidues](Algebra/Field/QuadraticResidues.lean): squares in 𝔽ₚ, Euler's criterion, and Legendre symbol
    - [RootsOfUnity](Algebra/Field/RootsOfUnity.lean): roots of unity and primitive roots
    - [BinaryFields](Algebra/Field/BinaryFields.lean): GF(2ⁿ), Frobenius, and the trace map
    - [G8](Algebra/Field/G8.lean): executable GF(8) arithmetic on bit triples
    - [VectorSpaces](Algebra/Field/VectorSpaces.lean): GF(p)ⁿ as a product ring vs. GF(pⁿ)
- [Crypto](Crypto/): cryptographic schemes
  - [DiffieHellman](Crypto/DiffieHellman.lean): Diffie-Hellman key exchange
  - [Rsa](Crypto/Rsa.lean): RSA encryption and correctness
  - [EllipticCurves](Crypto/EllipticCurves.lean): Weierstrass curves over finite fields
  - [Pairings](Crypto/Pairings.lean): bilinear pairings, Joux, and BLS signatures
  - [Paillier](Crypto/Paillier.lean): additively homomorphic encryption
  - [McEliece](Crypto/McEliece.lean): code-based encryption with Hamming [7,4,3]
  - [Merkle](Crypto/Merkle.lean): Merkle trees and authentication paths
  - [ZK](Crypto/ZK/)
    - [Schnorr](Crypto/ZK/Schnorr.lean): Schnorr sigma protocol
    - [Bulletproofs](Crypto/ZK/Bulletproofs.lean): Pedersen commitments, range proofs, and inner-product folding
    - [Sumcheck](Crypto/ZK/Sumcheck.lean): sumcheck protocol on the boolean hypercube
    - [BinaryFRI](Crypto/ZK/BinaryFRI.lean): binary-field FRI and additive folding
    - [EvalOpening](Crypto/ZK/EvalOpening.lean): out-of-domain polynomial evaluation openings
    - [Binius](Crypto/ZK/Binius.lean): end-to-end binary-field proof for an AND gate
    - [R1CS](Crypto/ZK/R1CS.lean): rank-1 constraint systems and circuit compilation
    - [R1CSHelpers](Crypto/ZK/R1CSHelpers.lean): soundness and completeness proofs for the R1CS compiler
    - [QAP](Crypto/ZK/QAP.lean): quadratic arithmetic programs from R1CS
    - [Groth16](Crypto/ZK/Groth16.lean): Groth16 zk-SNARK completeness, ZK, and soundness
- [Examples](Examples/): worked end-to-end runs
  - [Sumcheck](Examples/Sumcheck.lean): quadratic sumcheck over ℤ/7ℤ
  - [BinaryFRI](Examples/BinaryFRI.lean): binary FRI folding over GF(8)
  - [G8Bits](Examples/G8Bits.lean): GF(8) bitwise XOR and shift-and-fold arithmetic
  - [Groth16](Examples/Groth16.lean): Groth16 run and forgery demo over `ZMod 101`

## Build

```sh
lake build
```

The Mathlib revision is pinned in [lakefile.toml](lakefile.toml).

![Structures](assets/structures.png)
