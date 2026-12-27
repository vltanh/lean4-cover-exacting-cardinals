# G. Goldberg, *Consistency beyond the Kunen inconsistency*

**Source.** G. Goldberg, *Consistency beyond the Kunen inconsistency*, notes of joint work with D. Blue, 1 July 2026, Definitions 2.6, 3.1 and 3.2 and
Proposition 3.4.

**What the paper uses.** Lemma 2.4 cites Proposition 3.4 for the equivalence of (1) and (2): a cardinal `λ` is `γ`-cover exacting if and only if every set belongs to a set of size at most `γ`
relative to which `λ` is exacting.

**Status: proved.** [`CoverExacting.IsCoverExacting.exists_isExactingRel`](Relative.lean#L39) and [`CoverExacting.isCoverExacting_of_isExactingRel`](Relative.lean#L107).

## The Lean statements and the source

| | The source | The paper | Lean |
| --- | --- | --- | --- |
| The submodel in the definitions of a `γ`-cover exacting cardinal and of exactness relative to `Y` | `(X, X ∩ Y) ⪯ (V_ζ, Y)` | `X ≺ V_ζ` | the source's: [`CoverExacting.IsCoverExacting`](../../../palomar/CoverExacting/Challenge.lean#L619), [`CoverExacting.IsExactingRel`](../../../palomar/CoverExacting/Challenge.lean#L627) |
| Exactness relative to `Y` | at every `ζ ≥ rank(Y)` | at every `ζ ≥ max(λ + 1, rank(Y))` | the paper's; an embedding at `ζ` needs `λ ∈ V_ζ` |
| Proposition 3.4 | five equivalent statements | the first two | the first two |

The report discusses the difference between the definitions ([E1](../../../docs/CoverExacting/REPORT.md)).

## The proof

1. *From (1) to (2).* The argument is Goldberg's. Suppose that `j : (X, X ∩ Y) → (V_Θ, Y)` is a witness with `Y ∈ V_Θ`, and let `ζ` be the least ordinal at which there is no witness for `Y`. It is definable from
   `λ` and `Y`, so `j` fixes it, and the restriction of `j` to `V_ζ` is a witness for `Y` at `ζ`. Goldberg finds one `Y` for a proper class of ordinals `Θ` by Fodor's lemma. In Lean one `Θ` is enough,
   because `V_Θ` reflects all formulas and contains its subsets of size `γ` ([`SetModel.transfer`](https://github.com/vltanh/lean4-set-model/blob/4bc5e18c9cf44e5aa6e29ccebf4f2b4224d47f30/SetModel/Embeddings/Transfer.lean#L40)).
2. *From (2) to (1).* The source calls this direction straightforward. Let `λ` be exacting relative to a set `Y` of size at most `γ` with `y ∈ Y`. The set at `ζ` is `Y ∩ V_ζ`, by the same argument with the least `ζ`.
