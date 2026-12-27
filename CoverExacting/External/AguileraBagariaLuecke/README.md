# J. P. Aguilera, J. Bagaria, P. Lücke, *Large cardinals, structural reflection, and the HOD Conjecture*

**Source.** J. P. Aguilera, J. Bagaria and P. Lücke, *Large cardinals, structural reflection, and the HOD Conjecture*,
[arXiv:2411.11568](https://arxiv.org/abs/2411.11568), Lemma 2.3 and the remark after Definition 2.4.

**What the paper uses.**

- The proof of Proposition 2.5(1) starts from "the analysis of [ABL, Section 2]": an exacting cardinal is a singular cardinal of
  countable cofinality.
- The footnote to Definition 2.1 says that the critical point of the embedding can be taken arbitrarily high below `λ`. No proof
  uses this.

**Status: proved.** [`CoverExacting.IsExacting.isSing`](Exacting.lean#L130) and [`CoverExacting.IsExacting.exists_witness_above`](Exacting.lean#L145).

## The Lean statements and the source

| | The source | The Lean statement |
| --- | --- | --- |
| Cofinality | after Definition 2.4: an exacting cardinal is a cardinal in `C^(1)` with countable cofinality | `l` is a singular cardinal, and it has a countable cofinal subset |
| Critical points | Lemma 2.3(iii): for every `ζ > λ` with `x ∈ V_ζ` and every `α < λ` there is an embedding that fixes `x` and all ordinals below `α` | the same without the parameter `x`, which the footnote does not mention |

## The proof

Let `j : X → V_Θ` be a witness at a rank `V_Θ` that reflects all formulas ([`SetModel.transfer`](https://github.com/vltanh/lean4-set-model/blob/4bc5e18c9cf44e5aa6e29ccebf4f2b4224d47f30/SetModel/Embeddings/Transfer.lean#L40)).

1. *Cofinality.* The critical sequence `κ, j(κ), j(j(κ)), …` is cofinal in `λ`. Otherwise its supremum `μ < λ` is fixed by `j`, and the restriction
   of `j` to `V_{μ+2}` contradicts the [Kunen inconsistency](../Kunen1971/README.md). The source derives the countable cofinality from the embedding `j ↾ V_λ : V_λ → V_λ` in a
   sentence.
2. *Critical points.* The argument is the source's, with the two minimal choices in the other order. The least `μ < λ` for which the statement fails at some `ζ`, and then the least such `ζ`, are definable from `λ`, so `j` fixes both. By the
   Kunen inconsistency, `j` fixes all ordinals below `μ`. Its restriction to `V_ζ` is a witness that the choice of `μ` and `ζ` excludes.
