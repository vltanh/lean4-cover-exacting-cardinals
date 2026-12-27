# J. Bagaria, M. Magidor, on `ω₁`-strongly compact cardinals

**Sources.**

- J. Bagaria and M. Magidor, *On ω₁-strongly compact cardinals*, J. Symbolic Logic 79 (2014), 266–278, the paper's reference.
- J. Bagaria and M. Magidor, *Group radicals and strongly compact cardinals*, Trans. Amer. Math. Soc. 366 (2014), 1857–1877, whose Theorem 4.7 is the characterization by embeddings, as
  J. Bagaria and S. da Silva cite it in [*ω₁-strongly compact cardinals and normality*](https://diposit.ub.edu/server/api/core/bitstreams/d5caf92a-962e-496a-a31e-5630dafa67ec/content).

Neither article was available to this project. The statements are checked against the paper, which gives them in full after Definition 2.6 and in the proof of Proposition 3.1.

**What the paper uses.**

- A fine `ω₁`-complete ultrafilter on `P_κ(δ)` gives an elementary embedding `j : V → M` in a transitive class and a set `s ∈ M` with `j[δ] ⊆ s` and `|s|^M < j(κ)` (Proposition 3.1).
- Conversely, such an embedding gives such an ultrafilter. Together they characterize the `ω₁`-strongly compact cardinals.

**Status: proved.** [`SetModel.IsFineUltrafilter.exists_isEmbedding`](Embeddings.lean#L43) and [`SetModel.IsEmbedding.exists_isFineUltrafilter`](Embeddings.lean#L67). The characterization is
[`CoverExacting.isOmega1StronglyCompact_iff`](../../Section2.lean#L298), in the paper's library.

## The Lean statements and the paper

| | The paper | The Lean statement |
| --- | --- | --- |
| The set below `P_κ` | a cardinal `λ ≥ κ` | any set `X` for the first theorem, two ordinals `κ` and `l` for the second |
| The embedding | `j : V → M` | [`SetModel.IsEmbedding`](../../../palomar/CoverExacting/Challenge.lean#L541): `j` and `M` are definable with parameters, `M` is transitive, and `j` preserves every formula |
| Nontriviality of `j` | part of the characterization | proved in [`CoverExacting.isOmega1StronglyCompact_iff`](../../Section2.lean#L298) and, in the situation of Proposition 3.1, in [`CoverExacting.proposition3_1_deltaStar`](../../Section3.lean#L113) |

## The proof

These are the standard arguments for strongly compact cardinals.

1. *From the ultrafilter to the embedding.* The ultrapower of the universe by `U` is well-founded, because `U` is `ω₁`-complete, and `j` is the canonical embedding in its transitive collapse. Łoś's theorem is
   in the package, in [`SetModel.Embeddings.CompleteUltrapower`](https://github.com/vltanh/lean4-set-model/blob/4bc5e18c9cf44e5aa6e29ccebf4f2b4224d47f30/SetModel/Embeddings/CompleteUltrapower.lean). The set `s` is the class of the identity function: fineness gives `j[X] ⊆ s`, and Łoś's theorem gives `|s|^M < j(κ)`.
2. *From the embedding to the ultrafilter.* `U` is the set of the `A ⊆ P_κ(l)` with `s ∩ j(l) ∈ j(A)`.
