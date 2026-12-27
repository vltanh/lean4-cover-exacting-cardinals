# K. Kunen, *Elementary embeddings and infinitary combinatorics*

**Sources.**

- K. Kunen, *Elementary embeddings and infinitary combinatorics*, J. Symbolic Logic 36 (1971), 407–413.
- P. Erdős and A. Hajnal, *On a problem of B. Jónsson*, Bull. Acad. Polon. Sci. 14 (1966), 19–23.
- F. Galvin and K. Prikry, *Infinitary Jonsson algebras and partition relations*, Algebra Universalis 6 (1976), 367–376.

The original articles were not consulted.

**What the paper uses.** The proof of Proposition 2.5 uses "the Kunen Inconsistency" without a reference: there is no nontrivial elementary embedding of `V_{α+2}` in itself.

**Status: proved**, in the package [lean4-set-model](https://github.com/vltanh/lean4-set-model). [`SetModel.kunen_inconsistency`](https://github.com/vltanh/lean4-set-model/blob/4bc5e18c9cf44e5aa6e29ccebf4f2b4224d47f30/SetModel/Embeddings/KunenInconsistency.lean#L136), from [`SetModel.exists_jonsson`](https://github.com/vltanh/lean4-set-model/blob/4bc5e18c9cf44e5aa6e29ccebf4f2b4224d47f30/SetModel/Embeddings/Jonsson.lean#L213).

## The Lean statements and the sources

| | The source | The Lean statement |
| --- | --- | --- |
| The inconsistency | there is no nontrivial elementary embedding of the universe in itself; the form for `V_{α+2}` is Theorem 1.1 of [Goldberg's note](../Goldberg2026/README.md) | for every ordinal `α`, an elementary embedding of `V_{α+2}` in itself is the identity |
| `ω`-Jónsson functions | a function on the countably infinite subsets of `X` that takes all values on every subset of `X` of the size of `X` | a partial function on the sequences `ω → X` that takes all values on the range of every injection of `X` in itself; `X` has at least two elements |

## The proof

1. *The function* ([`SetModel.Embeddings.Jonsson`](https://github.com/vltanh/lean4-set-model/blob/4bc5e18c9cf44e5aa6e29ccebf4f2b4224d47f30/SetModel/Embeddings/Jonsson.lean)). The proof is the one that is usually attributed to Galvin and Prikry, for sequences in place of countable sets. Choose a representative of every class of sequences that agree from some point on. The value of a sequence is the
   value of its representative at the last place where the two differ. There is a set `A ⊆ X` of the size of `X` whose elements are all values on each of its subsets of the size of `X`, by a descending sequence of
   sets for a contradiction ([`SetModel.exists_large_values`](https://github.com/vltanh/lean4-set-model/blob/4bc5e18c9cf44e5aa6e29ccebf4f2b4224d47f30/SetModel/Embeddings/Jonsson.lean#L120)). An injection of `X` in `A` carries the function to `X`.
2. *The inconsistency* ([`SetModel.Embeddings.KunenInconsistency`](https://github.com/vltanh/lean4-set-model/blob/4bc5e18c9cf44e5aa6e29ccebf4f2b4224d47f30/SetModel/Embeddings/KunenInconsistency.lean)). The argument is the usual one, attributed to Kunen, inside `V_{α+2}`. Let `κ` be the critical point of `j` and let `β` be the largest limit ordinal below `α + 2`, which `j` fixes. The usual choice for `β` is the
   supremum of the critical sequence. If `F` is the function for `β`, then `j(F)` takes the value `κ` on a sequence of elements of `j[β]`. This sequence is `j(t)` for a sequence `t` of elements of `β`, so `κ = j(F(t))` is in the range of `j`: a contradiction.
