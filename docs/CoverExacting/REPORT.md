# Audit of the paper and the formalization

Paper: Philipp Lücke and Alejandro Poveda, *On cover exacting cardinals*, [arXiv:2611.20299v1](https://arxiv.org/abs/2611.20299v1), 15 November 2026, a preprint. The audit was made against the arXiv LaTeX source of
that version. Section and result numbers are the paper's; line numbers are those of the TeX source.

Status of the formalization:

- **Proved:** Theorem 1.1, the main theorem and the answer to Goldberg's question, Lemma 2.4, Proposition 2.5, the characterization of `ω₁`-strongly compact cardinals by embeddings, Proposition 3.1,
  Theorem 3.2 and Corollary 3.3, with the claims inside their proofs and those of the introduction. No result of the literature is a hypothesis: the cited results are proved in [`CoverExacting/External/`](../../CoverExacting/External) and in the package [lean4-set-model](https://github.com/vltanh/lean4-set-model) (Section 2).
- **Statements.** Definitions 2.2 and 2.3 are formalized as in Goldberg's note, which the paper cites for them. As printed they are weaker than the proofs need (E1). No other statement is changed.
- **Checks.** The build has no `sorry` outside the Challenge, and there is no project `axiom`. [`scripts/Audit.lean`](../../scripts/Audit.lean) checks that every declaration of the library and of the package depends only on [`propext`](https://leanprover-community.github.io/mathlib4_docs/Init/Core.html#propext),
  [`Classical.choice`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Classical.choice) and [`Quot.sound`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Quot.sound). Comparator accepts the Solution for every theorem of the Challenge, with the Lean kernel and with NanoDa.
- **Proofs.** Every proof that the paper gives is followed (Section 7).
- **Review.** AI agents that did not write the proofs reviewed the statements, the proofs and this report. No person has reviewed them.

## 1. Summary

| Kind | Findings |
| --- | --- |
| Misprinted definitions | `X ≺ V_ζ` for `(X, X ∩ Y) ≺ (V_ζ, Y)` in Definitions 2.2 and 2.3 (E1) |
| Gaps, filled | the short cofinal set of Proposition 2.5(1) (E3); sizes in `M` and in `HOD^M` in Proposition 3.1 (E5); the `ω`-club of Proposition 3.1 (E6) |
| Slips that do not affect a result | the first step of Lemma 2.4 and two targets of embeddings (E2); the size of `τ` for finite sets (E7); the subset of `ε` (E8); typos (E9) |
| Missing references | the Kunen inconsistency, Solovay's fact (E4) |
| Redundant hypotheses | `λ ≤ δ` and `κ ≤ δ` in Proposition 3.1; `γ ≥ λ` in Theorem 3.2; `κ ≤ γ`, and that `κ` is a cardinal, in Corollary 3.3 |
| Use of cited results | correct; one source is quoted with a stronger hypothesis than it has (E9) |

All results of the paper hold, with the definitions of Goldberg's note.

## 2. Results from prior work and how the paper uses them

### Proved in `External/` and in the package

| Result | Where the paper uses it | Source | In Lean | Argument |
| --- | --- | --- | --- | --- |
| `λ` is `γ`-cover exacting if and only if every set belongs to a set of size at most `γ` relative to which `λ` is exacting | Lemma 2.4 | [Goldberg, Proposition 3.4](../../CoverExacting/External/Goldberg2026/README.md) | [`CoverExacting.IsCoverExacting.exists_isExactingRel`](../../CoverExacting/External/Goldberg2026/Relative.lean#L39), [`CoverExacting.isCoverExacting_of_isExactingRel`](../../CoverExacting/External/Goldberg2026/Relative.lean#L107) | Goldberg's, with one rank `V_Θ` that reflects all formulas in place of a proper class of ranks and Fodor's lemma. He leaves the second direction to the reader |
| An exacting cardinal is singular of cofinality `ω` | Proposition 2.5(1) | [Aguilera, Bagaria and Lücke, Section 2](../../CoverExacting/External/AguileraBagariaLuecke/README.md) | [`CoverExacting.IsExacting.isSing`](../../CoverExacting/External/AguileraBagariaLuecke/Exacting.lean#L130) | The critical sequence is cofinal, by the Kunen inconsistency |
| The critical point of the embedding can be chosen arbitrarily high below `λ` | footnote to Definition 2.1 | [Aguilera, Bagaria and Lücke, Lemma 2.3](../../CoverExacting/External/AguileraBagariaLuecke/README.md) | [`CoverExacting.IsExacting.exists_witness_above`](../../CoverExacting/External/AguileraBagariaLuecke/Exacting.lean#L145) | The source's |
| The Kunen inconsistency for `V_{α+2}` | Proposition 2.5 | [Kunen](../../CoverExacting/External/Kunen1971/README.md), no reference in the paper | [`SetModel.kunen_inconsistency`](https://github.com/vltanh/lean4-set-model/blob/4bc5e18c9cf44e5aa6e29ccebf4f2b4224d47f30/SetModel/Embeddings/KunenInconsistency.lean#L136) | The usual one, attributed to Kunen, inside `V_{α+2}`, with the proof of the theorem of Erdős and Hajnal on `ω`-Jónsson functions that is attributed to Galvin and Prikry. The articles were not available |
| A fine `ω₁`-complete ultrafilter on `P_κ(λ)` gives an embedding `j : V → M` and a cover `s ∈ M` of `j[λ]` with `\|s\|^M < j(κ)`, and conversely | Section 2, Proposition 3.1 | [Bagaria and Magidor](../../CoverExacting/External/BagariaMagidor/README.md) | [`SetModel.IsFineUltrafilter.exists_isEmbedding`](../../CoverExacting/External/BagariaMagidor/Embeddings.lean#L43), [`SetModel.IsEmbedding.exists_isFineUltrafilter`](../../CoverExacting/External/BagariaMagidor/Embeddings.lean#L67) | The standard ones: the ultrapower of the universe and Łoś's theorem; the ultrafilter derived from `s` |
| If `κ` is regular, uncountable and a successor cardinal in `HOD_{Y}`, then `HOD_{Y}` has a partition of `κ ∩ cof(ω)` into `κ` many stationary sets | Theorem 3.2 | [Solovay](../../CoverExacting/External/Solovay1971/README.md), no reference in the paper | [`SetModel.solovay_splitting`](https://github.com/vltanh/lean4-set-model/blob/4bc5e18c9cf44e5aa6e29ccebf4f2b4224d47f30/SetModel/Embeddings/Splitting.lean#L188) | An Ulam matrix in `HOD_{Y}`, the argument for successor cardinals |

### Quoted without a proof

| Result | Where the paper uses it | Source | In Lean | Argument |
| --- | --- | --- | --- | --- |
| Theorem 1.1: there is no `γ`-cover exacting cardinal above an extendible cardinal | the introduction, for context | Blue and Goldberg, Theorem 3.6 of Goldberg's note | [`CoverExacting.theorem1_1`](../../CoverExacting/Section1.lean#L136) | The formalization's own, from the main theorem: an extendible cardinal is `ω₁`-strongly compact ([`SetModel.IsExtendible.isOmega1StronglyCompact`](../../CoverExacting/Section1.lean#L24)). Blue and Goldberg's proof goes through the model of hereditarily club definable sets |

### Other facts that the paper uses

| Fact | Where | In the formalization |
| --- | --- | --- |
| Exacting cardinals are regular in `HOD` and singular in `V`, and refute `V = HOD` | line 239 | [`CoverExacting.IsExacting.isRegIn_HOD`](../../CoverExacting/Section2.lean#L286), [`CoverExacting.IsExacting.exists_not_HOD`](../../CoverExacting/Section2.lean#L290), from Proposition 2.5(2) with `Y = ∅` |
| A strongly compact cardinal is `ω₁`-strongly compact | line 393 | [`SetModel.IsStronglyCompact.isOmega1StronglyCompact`](../../CoverExacting/Section2.lean#L315) |
| `HOD_{Y}` is a model of ZFC with a definable well-order | throughout | [`SetModel.OrdinalDefinability.HOD`](https://github.com/vltanh/lean4-set-model/blob/4bc5e18c9cf44e5aa6e29ccebf4f2b4224d47f30/SetModel/OrdinalDefinability/HOD.lean) |
| An ordinal of uncountable cofinality has at most as many disjoint stationary subsets as its cofinality | line 412 | [`SetModel.UncountableCof.leC_of_stationary`](https://github.com/vltanh/lean4-set-model/blob/4bc5e18c9cf44e5aa6e29ccebf4f2b4224d47f30/SetModel/Embeddings/StationarySets.lean#L166) |
| An `ω`-club meets every stationary set of ordinals of cofinality `ω` | line 419 | [`SetModel.IsOmegaClub.exists_mem`](https://github.com/vltanh/lean4-set-model/blob/4bc5e18c9cf44e5aa6e29ccebf4f2b4224d47f30/SetModel/Embeddings/StationarySets.lean#L206) |
| Fodor's lemma | in the proof of Solovay's fact | [`SetModel.IsStationary.fodor`](https://github.com/vltanh/lean4-set-model/blob/4bc5e18c9cf44e5aa6e29ccebf4f2b4224d47f30/SetModel/Embeddings/StationarySets.lean#L72) |

### Does the paper use each cited result correctly?

| Cited result | Where | Verdict |
| --- | --- | --- |
| Goldberg, Proposition 3.4 | Lemma 2.4 | Correct, with the definitions of the note (E1) |
| Aguilera, Bagaria and Lücke, Section 2 | Proposition 2.5(1), the footnote to Definition 2.1 | Correct |
| Bagaria and Magidor | Definition 2.6, Proposition 3.1 | Correct as the standard characterization; the articles were not available. The proof of Proposition 3.1 omits the word "fine" for the ultrafilter (E9) |
| The Kunen inconsistency, Solovay's fact | Proposition 2.5, Theorem 3.2 | Correct, without a reference (E4) |

The other citations give context: the consistency results for exacting and cover exacting cardinals, the HOD Conjecture, forcing and exacting cardinals, and the possible values of the first `ω₁`-strongly compact cardinal.

## 3. Errors and gaps in the paper

### E1. Lines 319 and 326, Definitions 2.2 and 2.3

The definitions ask for "an elementary submodel `X ≺ V_ζ`" and an elementary embedding `j : (X, X ∩ Y) → (V_ζ, Y)`. Goldberg's note, the source of both, has `(X, X ∩ Y) ⪯ (V_ζ, Y)` (Definition 2.6, used in Definitions 3.1 and 3.2).

The proofs need the condition of the note. At line 349 the paper says that "the elementarity of `j` ensures that `Y` is also an element of `X` and `j(Y) = Y` holds", and line 377 uses the same. If `(X, X ∩ Y)` is an elementary submodel of `(V_ρ, Y)`, then `Y` is definable there from its predicate, so `Y ∈ X`, and
`j(Y) = Y`. If only `X ≺ V_ρ`, then elementarity of `j` gives a set `Y* ∈ X` with `j(Y*) = Y` and `Y* ∩ X = Y ∩ X`, and nothing in the argument shows that `Y* = Y`.

The formalization uses the condition of the note: [`CoverExacting.IsCoverExacting`](../../palomar/CoverExacting/Challenge.lean#L619), [`CoverExacting.IsExactingRel`](../../palomar/CoverExacting/Challenge.lean#L627). It implies the printed one. So the Lean theorems that no cardinal is `γ`-cover exacting are formally weaker than the printed sentences read literally.

Whether the two definitions are equivalent is not settled here. On paper only: for `Y ⊆ V_λ` the two notions of exactness relative to `Y` agree, because then `Y* ⊆ V_λ ⊆ X`. Proposition 2.5(1) also holds for the printed definition. For Proposition 2.5(2), and so for the main theorem, this is not known.

### E2. Lines 345 to 358, the proof of Lemma 2.4

- Line 345: "assume that (1) holds" is followed by the use of (2). This is harmless, since the two are equivalent.
- Line 349: the target of `j` should be `(V_ρ, Y)`, not `(V_ζ, Y)`.
- Line 358: the target of `j` should be `(V_{rank(y)}, y)`, not `(V_ζ, y)`. The sentence "by our choice of `y`, we then know that `rank(y) > λ`" uses that an embedding at `ζ > rank(y)` with `j(y) = y` is elementary for the predicate `y`. This is true, because `y ∈ X`.

In Lean: [`CoverExacting.lemma2_4`](../../CoverExacting/Section2.lean#L142), [`CoverExacting.IsExactingRel.exists_witness_mem`](../../CoverExacting/Section2.lean#L41), [`CoverExacting.isExactingRel_of_witnesses`](../../CoverExacting/Section2.lean#L110).

### E3. Line 373, the set `c` in Proposition 2.5(1)

"Using Lemma 2.4(3), we can then find an unbounded subset `c` of `λ` of cardinality less than `λ`, …, and an elementary embedding `j` … with `j(c) = c`." Lemma 2.4(3) gives a set `y` with `j(y) = y` that contains a given set, not an embedding that fixes the given set.

*Repair.* Let `a` be a countable cofinal subset of `λ`, and take `y` with `a ∈ y` and `|y| ≤ γ < λ`. Let `c` be the union of the countable subsets of `λ` that belong to `y`. It is definable from `λ` and `y`, so `j(c) = c`. It contains `a`, and its size is at most `max(γ, ω) < λ`. The embedding is then at a height above `rank(y) > λ`, not at `λ + 1` (Section 6). The rest of the proof is the paper's. In Lean:
[`CoverExacting.proposition2_5_1`](../../CoverExacting/Section2.lean#L211).

### E4. Lines 373 and 455, missing references

The Kunen inconsistency and the "classical fact due to Solovay" are used without a reference. For the second, the version in `HOD_{Y}` is not the usual statement. For a cardinal that is a successor in `HOD_{Y}`, an Ulam matrix in `HOD_{Y}` proves it (Section 2).

### E5. Line 412, the size of `T` in `HOD^M`

The claim is that `|T| < j(κ)` in `HOD^M_{j(Y)}`. The proof ends with "there are less than `j(κ)`-many such subsets in `M`", which bounds the size of `T` in `M`. The missing step is that `T` is a set of ordinals in `HOD^M_{j(Y)}`, so its order type is computed there. The order type is less than `j(κ)`, because `j(κ)` is a cardinal of `M`. In Lean:
[`SetModel.HD.sizeLtIn`](https://github.com/vltanh/lean4-set-model/blob/4bc5e18c9cf44e5aa6e29ccebf4f2b4224d47f30/SetModel/Embeddings/InnerModels.lean#L196), [`CoverExacting.proposition3_1_claim1`](../../CoverExacting/Section3.lean#L144).

### E6. Line 419, the `ω`-club `D`

"Since `cof(δ_*) = δ > ω`, it follows that `D = {α < δ : j(α) ∈ C}` is an `ω`-club." The cofinality alone does not suffice. The proof also needs `j(α) = sup j[α]` for the `α < δ` of cofinality `ω`, which holds because `j(a) = j[a]` for countable `a`: `M` is transitive, so `j` fixes the natural numbers. In Lean: [`CoverExacting.proposition3_1_omegaClub`](../../CoverExacting/Section3.lean#L200),
[`CoverExacting.exists_mem_map_of_cofOmega`](../../CoverExacting/Section3.lean#L54).

### E7. Line 443, the size of `τ`

"Clearly, we have `σ ⊆ τ` and `|τ| ≤ |Y| · |σ|`." This gives `|τ| ≤ max(|σ|, |Y|)` if one of the two sets is infinite. If `σ` is finite, `τ = σ` satisfies the claim, since a finite set of ordinals belongs to `HOD`. The paper applies the claim only to infinite sets. In Lean: [`CoverExacting.theorem3_2_claim1`](../../CoverExacting/Section3.lean#L283).

### E8. Lines 451 and 467, the singular successor cardinal and the set `σ`

- Line 451: the first claim gives a set `τ` of ordinals, not a subset of `ε`. The set `τ ∩ ε` works. Its size is less than `θ` in `V`, and as in E5 also in `HOD_{Y}`. In Lean: [`CoverExacting.theorem3_2_claim2`](../../CoverExacting/Section3.lean#L333).
- Line 467: the existence of a cofinal subset of `λ` of order type `ω` is Proposition 2.5(1), which is not cited there.

### E9. Typos and wording

- Lines 335 and 337: "contained in" and "containing" mean membership: `x ∈ Y`, not `x ⊆ Y`. For sets of size greater than `γ` the statements are false with inclusion.
- Line 260: the source obtains a cover exacting cardinal from an `I2` embedding (Theorem 3.5 of the note), not only from an `I₀` embedding.
- Line 282: the source calls it Problem 5.2.
- Line 351: "ensure" for "ensures". Line 366: "with respect to which `λ` is exacting relative to `Y`" says the same thing twice. Line 393: "it consistent" for "it is consistent".
- Line 388: "if for all" means "if and only if for all". The inner model `M` is transitive.
- Line 402, footnote: `|τ|^N` should be `|τ|^M`.
- Line 405: the ultrafilter is fine, which gives `j[δ] ⊆ s`.

## 4. Missing hypotheses

None.

## 5. Redundant hypotheses

| Result | Hypothesis that is not needed | Lean |
| --- | --- | --- |
| Proposition 3.1 | `λ ≤ δ` | [`CoverExacting.proposition3_1`](../../CoverExacting/Section3.lean#L254) omits it |
| Proposition 3.1 | `κ ≤ δ`. The proof uses it for `δ_* < j(δ)` and for the nontriviality of `j`, neither of which the rest needs | [`CoverExacting.proposition3_1`](../../CoverExacting/Section3.lean#L254) omits it; [`CoverExacting.proposition3_1_deltaStar`](../../CoverExacting/Section3.lean#L113) has it |
| Theorem 3.2, first part | `γ ≥ λ`, by Proposition 2.5(1) | [`CoverExacting.theorem3_2`](../../CoverExacting/Section3.lean#L400) keeps it |
| Corollary 3.3 | `κ ≤ γ`, by Proposition 2.5(1), and that `κ` is a cardinal | [`CoverExacting.corollary3_3`](../../CoverExacting/Section3.lean#L510) omits them |

The Challenge keeps the hypotheses of the paper.

## 6. How the formalization reads the paper

**The setting.**

- *Models.* Every theorem is about an arbitrary model `V` of first-order ZFC ([`SetModel.IsZFC`](../../palomar/CoverExacting/Challenge.lean#L120)), well-founded or not, and all notions are defined inside `V`. A sentence that holds in all models of ZFC is a theorem of ZFC, by the completeness theorem.
- *Elementary submodels and embeddings between sets* are elements of `V`, and elementarity is expressed by the satisfaction relation of `V`, for structures with one predicate: [`SetModel.IsElemSubP`](../../palomar/CoverExacting/Challenge.lean#L563), [`SetModel.IsElemEmbP`](../../palomar/CoverExacting/Challenge.lean#L567).
- *Embeddings of the universe* ([`SetModel.IsEmbedding`](../../palomar/CoverExacting/Challenge.lean#L541)): `j : V → M` and the transitive class `M` are definable with parameters, and `j` preserves every formula.
- *Inner models.* `HOD_{Y}` is [`SetModel.HD`](../../palomar/CoverExacting/Challenge.lean#L506): the sets that are hereditarily definable from `Y` and ordinals. The notions "regular in `N`", "successor cardinal in `N`" and "of size less than `κ` in `N`" restrict the functions in the definitions to `N`. For a transitive class that is a model of ZF and contains the ordinals they are truth in `N`:
  [`SetModel.isRegIn_iff`](https://github.com/vltanh/lean4-set-model/blob/4bc5e18c9cf44e5aa6e29ccebf4f2b4224d47f30/SetModel/Embeddings/InnerModels.lean#L82), [`SetModel.isCardIn_iff`](https://github.com/vltanh/lean4-set-model/blob/4bc5e18c9cf44e5aa6e29ccebf4f2b4224d47f30/SetModel/Embeddings/InnerModels.lean#L99), [`SetModel.isSuccCardIn_iff`](https://github.com/vltanh/lean4-set-model/blob/4bc5e18c9cf44e5aa6e29ccebf4f2b4224d47f30/SetModel/Embeddings/InnerModels.lean#L141), [`SetModel.sizeLtIn_iff`](https://github.com/vltanh/lean4-set-model/blob/4bc5e18c9cf44e5aa6e29ccebf4f2b4224d47f30/SetModel/Embeddings/InnerModels.lean#L110).
- *`V_ρ` sufficiently elementary in `V`.* The paper fixes a rank that reflects the formulas that a proof uses. The formalization proves the statement in the models of ZFC in which some `V_Θ` reflects all formulas, and transfers it to every model: [`SetModel.transfer`](https://github.com/vltanh/lean4-set-model/blob/4bc5e18c9cf44e5aa6e29ccebf4f2b4224d47f30/SetModel/Embeddings/Transfer.lean#L40). Every countable model of ZFC has an elementary extension of this kind, and every model has a countable elementary submodel that contains given parameters.

**The notions.**

- "`Y` has cardinality at most `γ`" is an injection of `Y` in `γ`. A set of size less than `κ` injects in some `α < κ`.
- `P_κ(X)` is the set of the subsets of `X` of size less than `κ`, and an ultrafilter on it is `ω₁`-complete if it is closed under countable intersections ([`SetModel.IsFineUltrafilter`](../../palomar/CoverExacting/Challenge.lean#L573)).
- A cardinal `κ` is `ω₁`-strongly compact if there is such an ultrafilter on `P_κ(λ)` for every *cardinal* `λ ≥ κ`. For a definition that asks this of every ordinal, the theorems that no cardinal is `γ`-cover exacting are at least as strong.
- `θ⁺` is [`SetModel.cardSucc`](../../palomar/CoverExacting/Challenge.lean#L438), `γ^{+ω}` is [`SetModel.cardSuccOmega`](../../palomar/CoverExacting/Challenge.lean#L441), and `γ^{+ω+1}` is the successor of the second.
- An extendible cardinal is [`SetModel.IsExtendible`](https://github.com/vltanh/lean4-set-model/blob/4bc5e18c9cf44e5aa6e29ccebf4f2b4224d47f30/SetModel/SetTheory/LargeCardinals.lean#L90): regular and uncountable, with embeddings `V_{l+1} → V_{l'+1}` that have critical point `κ` and `l < j(κ)`.
- A closed unbounded subset of `δ` contains the *nonzero* `α < δ` in which it is unbounded.

**The heights of the embeddings.** Proposition 2.5(1) is proved with an embedding at the height `Θ`, not at `λ + 1`. The argument concerns `j ↾ V_λ` and `c`, and is the same at both heights.

**Hypotheses without an instance.** The project does not contain a model of ZFC with an exacting or a strongly compact cardinal. Lean's logic has the strength of ZFC with inaccessible cardinals, so it does not prove that there is such a model, unless it is inconsistent.

## 7. Departures from the paper's proofs

None: every proof that the paper gives is followed. The paper quotes Theorem 1.1 without a proof, and the formalization derives it from the main theorem (Section 2). Where the paper has a gap, the formal proof fills it along the paper's lines (E3, E5, E6, E7, E8).

## 8. What each result depends on

From the output of [`scripts/Audit.lean`](../../scripts/Audit.lean). The cited results are those of Section 2.

| Result | Lean | Cited results used |
| --- | --- | --- |
| Lemma 2.4 | [`CoverExacting.lemma2_4`](../../CoverExacting/Section2.lean#L142) | Goldberg |
| Proposition 2.5(1) | [`CoverExacting.proposition2_5_1`](../../CoverExacting/Section2.lean#L211) | Goldberg; Aguilera, Bagaria and Lücke; Kunen |
| Proposition 2.5(2) | [`CoverExacting.proposition2_5_2`](../../CoverExacting/Section2.lean#L249) | Kunen |
| Exacting cardinals in `HOD` | [`CoverExacting.IsExacting.isRegIn_HOD`](../../CoverExacting/Section2.lean#L286), [`CoverExacting.IsExacting.exists_not_HOD`](../../CoverExacting/Section2.lean#L290) | Aguilera, Bagaria and Lücke; Kunen |
| The characterization by embeddings | [`CoverExacting.isOmega1StronglyCompact_iff`](../../CoverExacting/Section2.lean#L298) | Bagaria and Magidor |
| Proposition 3.1, the statements on `δ_*` | [`CoverExacting.proposition3_1_cofinality`](../../CoverExacting/Section3.lean#L96), [`CoverExacting.proposition3_1_deltaStar`](../../CoverExacting/Section3.lean#L113) | none |
| Proposition 3.1, the set `D` | [`CoverExacting.proposition3_1_omegaClub`](../../CoverExacting/Section3.lean#L200) | none |
| Proposition 3.1, the two claims | [`CoverExacting.proposition3_1_claim1`](../../CoverExacting/Section3.lean#L144), [`CoverExacting.proposition3_1_claim2`](../../CoverExacting/Section3.lean#L235) | none |
| Proposition 3.1 | [`CoverExacting.proposition3_1`](../../CoverExacting/Section3.lean#L254) | Bagaria and Magidor |
| Theorem 3.2, the two claims | [`CoverExacting.theorem3_2_claim1`](../../CoverExacting/Section3.lean#L283), [`CoverExacting.theorem3_2_claim2`](../../CoverExacting/Section3.lean#L333) | none |
| Theorem 3.2, first part | [`CoverExacting.theorem3_2`](../../CoverExacting/Section3.lean#L400) | Goldberg; Aguilera, Bagaria and Lücke; Kunen; Bagaria and Magidor; Solovay |
| Theorem 3.2, the ultrafilter `𝒲` | [`SetModel.IsFineUltrafilter.lift`](../../CoverExacting/Section3.lean#L459) | none |
| Theorem 3.2, second part | [`CoverExacting.theorem3_2_second`](../../CoverExacting/Section3.lean#L496) | those of the first part |
| Corollary 3.3 | [`CoverExacting.corollary3_3`](../../CoverExacting/Section3.lean#L510) | those of Theorem 3.2 |
| The main theorem | [`CoverExacting.main_theorem`](../../CoverExacting/Section1.lean#L141) | those of Theorem 3.2 |
| The answer to Goldberg's question | [`CoverExacting.answer_to_question`](../../CoverExacting/Section1.lean#L146) | those of Theorem 3.2 |
| Theorem 1.1 | [`CoverExacting.theorem1_1`](../../CoverExacting/Section1.lean#L136) | those of Theorem 3.2 |

[`scripts/route_check.py`](../../scripts/route_check.py) checks that every proof uses the results that the paper's proof cites ([`paper_routes.tsv`](paper_routes.tsv)).

## 9. Not formalized

- **Results of other papers that the introduction and Section 2 quote for context**: the consistency of exacting cardinals and of cover exacting cardinals relative to `I2`, their relation to the Weak HOD Conjecture, the effects of forcing, and the theorems of Magidor and of Bagaria and Magidor on the first strongly compact and the first
  `ω₁`-strongly compact cardinal.
- **Views on the foundations of set theory**, such as the discussion of large cardinals that are jointly inconsistent.

The paper's open question is in Section 11.

## 10. The paper in the literature

Searched on 26 December 2026: arXiv, the web, Semantic Scholar, OpenAlex, Crossref, the home pages of the authors, of Goldberg and of Blue, GitHub, and the Palomar registry. Works were kept when their statements concern exacting cardinals, covering properties of `HOD` above strongly compact cardinals, or
the cited results. The original articles of Kunen, Solovay, and Bagaria and Magidor were not accessible, nor was Google Scholar.

### Before the paper

- **Exacting cardinals.** Aguilera, Bagaria and Lücke, [*Large cardinals, structural reflection, and the HOD Conjecture*](https://arxiv.org/abs/2411.11568) (preprint, 2024), introduce exacting cardinals. They show that an exacting cardinal `λ` is regular in `HOD_{V_λ}` (Theorem 2.10), and that Woodin's Weak HOD Conjecture is false if
  an extendible cardinal below an exacting cardinal is consistent (Theorem B). Aguilera, Bagaria, Goldberg and Lücke, [*Large cardinals beyond HOD*](https://arxiv.org/abs/2509.10254) (preprint, 2025), place the consistency strength of exacting cardinals between the axioms `I3` and `I2` on elementary embeddings of ranks, and show that ultraexacting cardinals, a stronger notion of the first paper, are equiconsistent with the axiom `I0`. They note that the HOD Conjecture is false if an exacting cardinal above a strongly compact cardinal
  is consistent. Aguilera, Bagaria and Lücke, [*Large infinities and definable sets*](https://doi.org/10.1073/pnas.2528175123) (PNAS, 2026), argue that the relation of exacting cardinals to the other large cardinals is a foundational question. Lücke and Poveda, [*The effects of forcing on exacting and ultraexacting cardinals*](https://arxiv.org/abs/2609.32338) (preprint, September 2026), study
  their behavior under forcing.
- **Cover exacting cardinals.** Goldberg's note [*Consistency beyond the Kunen inconsistency*](https://math.berkeley.edu/~goldberg/Slides/CoverExact.pdf) (1 July 2026, unpublished) defines them. It sketches the consistency of a `λ`-cover exacting cardinal `λ` relative to `I2` (Theorem 3.5), proves, from results that it sketches, that no cardinal above an extendible cardinal is `γ`-cover exacting for any `γ` (Theorem 3.6), both with Blue, and asks about
  strongly compact cardinals (Problem 5.2). The paper answers this question, and weakens the hypothesis to an `ω₁`-strongly compact cardinal.
- **An earlier form of the notion.** Blue and Goldberg, [*The status of the HOD conjecture*](https://doug.blue/papers/StatusHODconjecture.pdf) (a manuscript with the date August 2025 on its title page, in a file of June 2026), call `λ` `γ`-stationarily exacting if for every `α` it is exacting relative to stationarily many `Y ∈ P_γ(V_α)`. They prove the consistency relative to `I2` and the inconsistency
  above an extendible cardinal (Propositions 6.4 and 6.5). The paper does not mention this manuscript.
- **Covering for `HOD`.** The paper calls the proof of Proposition 3.1 "rather standard" and credits its ideas to Woodin, Goldberg and Solovay. For `HOD` and a strongly compact cardinal the argument is in the proof of Proposition 2.3 of Goldberg's [*Strongly compact cardinals and ordinal definability*](https://arxiv.org/abs/2107.00513)
  (Journal of Mathematical Logic, 2024; on arXiv since 2021). Lemma 2.7 there is a global form for `ω₁`-strongly compact cardinals and a class of inner models that he calls `ω`-club amenable. The closest local statement is Claim 1 in the proof of Theorem 2.2 of his tutorial notes [*On the HOD conjecture and its failure*](https://math.berkeley.edu/~goldberg/Slides/VIMT.pdf) (2024):
  if `κ` is strongly compact, `δ ≥ λ` is regular and `δ ∩ cof(ω)` has an ordinal definable partition in `λ` many stationary sets, then `HOD` has the `κ`-cover property at `λ`. He credits the lemma behind it to Solovay, in a version observed by Usuba, whose [*A note on `δ`-strongly compact cardinals*](https://arxiv.org/abs/2001.02124) (Topology and its Applications, 2021) has it for
  `δ`-complete ultrafilters, without `HOD` (Lemma 2.6). Proposition 3.1 has `HOD_{Y}`, an `ω₁`-complete ultrafilter, and covers of countable sets. Goldberg, Osinski and Poveda, [*On the optimality of the HOD dichotomy*](https://arxiv.org/abs/2411.03558) (preprint, 2024), which the paper cites for such arguments, has a local covering statement in its Section 4.2.
- **What the paper adds** to these arguments is the use of a set `Y` of size at most `γ` that contains a well-order: `HOD_{Y}` computes the successors of singular cardinals above `γ` correctly, so Solovay's theorem can be applied in it, while `λ` stays regular in it.

### Concurrent work

No independent work on the same question was found. Works of the same months that mention exacting cardinals treat other questions: Osinski, [*Compactness beyond choice and HOD*](https://arxiv.org/abs/2609.25291), and Hamkins and Yao, [*The contingent HOD dichotomy*](https://arxiv.org/abs/2611.19573) (both preprints, 2026).

### Since the paper

- No later version and no erratum was found.
- **A claimed sharpening.** The repository [exacting-cardinals-ai-research](https://github.com/kingkeanu-shirani/exacting-cardinals-ai-research) (28 and 29 November 2026) claims that there is no fine `ω₁`-complete ultrafilter on `P_λ(γ⁺)` if `λ` is `γ`-cover exacting, nor on `P_λ(μ)` for any `μ` with `μ^ω > γ`. This would replace `γ^{+ω+1}` by `γ⁺` in Corollary 3.3, and exclude a fine
  `ω₁`-complete ultrafilter on `P_κ(λ)` for `κ < λ` if `λ` is `λ`-cover exacting. The method is to show that every closed unbounded subset of a regular cardinal above `γ` contains one that belongs to `HOD_{Y}`, for a set `Y` of size at most `γ` that contains a suitable well-order, so that Solovay's theorem can be applied in `HOD_{Y}` without computing successor cardinals. It says that supercompactness of `κ < λ` up to every `μ < λ` stays consistent with a `λ`-cover exacting `λ`. The text is the work of AI agents and says that no human expert has checked it.
  It also observes that the printed Definitions 2.2 and 2.3 omit the condition of E1.

### Formalizations

No formalization of the paper, or of exacting or `ω₁`-strongly compact cardinals, was found. Formalizations of related results, all in Lean 4 and none used here:

- [znssong/SetTheory](https://github.com/znssong/SetTheory): elementary embeddings and the Kunen inconsistency, for the universe;
- [large_cardinal_openquestions](https://github.com/TearGosling/large_cardinal_openquestions): the Kunen inconsistency for ZFC with a symbol for the embedding, `ω`-Jónsson functions on types, and, in models of ZFC, the splitting of stationary subsets of successor cardinals by an Ulam matrix;
- [formal-papers](https://github.com/google-deepmind/formal-papers): in its library, a splitting theorem for stationary sets of ordinals of cofinality `ω`, strongly compact cardinals by fine ultrafilters, and ultrapowers of transitive models. Its README warns of mistakes;
- [atlas-lean](https://github.com/facebookresearch/atlas-lean/pull/16041): the splitting of stationary subsets of successor cardinals, by an Ulam matrix;
- [definable-saturated](https://github.com/elliotglazer/definable-saturated): ordinal definability as a predicate.

The package [lean4-set-model](https://github.com/vltanh/lean4-set-model), which this project uses, has `HOD_{Y}` as a model of ZFC, the Kunen inconsistency for `V_{α+2}`, `ω`-Jónsson functions on sequences, and the splitting of stationary sets in `HOD_{Y}`.

## 11. What's next

### Open directions

- **Cover exacting and ultraexacting cardinals.** The paper asks how the two notions compare. Known results separate them, up to consistency. If ZFC with `I2` is consistent, a cover exacting cardinal need not be ultraexacting: `I2` gives a cover exacting cardinal (Goldberg's Theorem 3.5), and an ultraexacting cardinal has the strength of `I0` (*Large cardinals beyond HOD*, Theorem A).
  From large cardinals that contradict the axiom of choice, Aguilera, Bagaria and Lücke obtain a model of ZFC with an ultraexacting cardinal that is a limit of extendible cardinals (Theorem 6.5). By Theorem 1.1 it is not `γ`-cover exacting for any `γ`. To do: find an ultraexacting cardinal that is not cover exacting from a hypothesis that is compatible with choice, such as `I0`.
- **How much strong compactness is possible.** Corollary 3.3 excludes a `γ`-cover exacting cardinal above `κ` if there is a fine `ω₁`-complete ultrafilter on `P_κ(γ^{+ω+1})`, and the sharpening claimed in Section 10 lowers this to `P_κ(μ)` with `μ^ω > γ`. Can `λ` be `γ`-cover exacting if some `κ < λ` has a fine `ω₁`-complete
  ultrafilter on `P_κ(μ)`, with `λ ≤ μ` and `μ^ω ≤ γ`? Since `λ^ω = 2^λ > λ`, the case `γ = λ` is excluded. The first case is `μ = λ` and `γ = λ⁺`, if `2^λ = λ⁺`.
- **Weakly cover exacting cardinals.** Goldberg's Problem 5.4 asks for the consistency of a weakly `γ`-cover exacting cardinal above an extendible cardinal. There every set of ordinals of size at least `γ` is covered by a set of the same size relative to which `λ` is exacting.
  Theorem 3.2 does not apply: its proof needs a set of size at most `γ` that has a well-order of a rank above `θ⁺` as an element, and the definition gives only sets that include a given set of ordinals. Goldberg expects a positive answer from large cardinals that contradict choice.
- **The two definitions.** Is a cardinal that satisfies Definition 2.2 as printed, with `X ≺ V_ζ`, also `γ`-cover exacting in the sense of Goldberg's note (E1)?

### Simpler proofs

The first concerns a result of the paper, the others the results that it cites. The formalization uses all of them.

- **Proposition 3.1 without two of its steps.** The conclusion needs neither `δ_* < j(δ)` nor that `j` is nontrivial, so the hypothesis `κ ≤ δ` can go (Section 5). Checked in Lean: [`CoverExacting.proposition3_1`](../../CoverExacting/Section3.lean#L254).
- **Solovay's fact.** The paper states this fact without proof, for the successor cardinals of `HOD_{Y}`. For these the full theorem of Solovay is not needed: an Ulam matrix in `HOD_{Y}` and Fodor's lemma in `V` are enough, and they give at once that the pieces are stationary in `V`. Checked in Lean:
  [`SetModel.solovay_splitting`](https://github.com/vltanh/lean4-set-model/blob/4bc5e18c9cf44e5aa6e29ccebf4f2b4224d47f30/SetModel/Embeddings/Splitting.lean#L188).
- **The Kunen inconsistency for `V_{α+2}`.** The supremum of the critical sequence can be replaced by the largest limit ordinal `β` below `α + 2`. The embedding fixes `β` because it is definable, so the proof does not iterate `j`. Checked in Lean: [`SetModel.kunen_inconsistency`](https://github.com/vltanh/lean4-set-model/blob/4bc5e18c9cf44e5aa6e29ccebf4f2b4224d47f30/SetModel/Embeddings/KunenInconsistency.lean#L136).
- **Goldberg's Proposition 3.4, from (1) to (2).** One rank `V_Θ` that reflects the formulas of the proof and contains its subsets of size at most `γ` replaces a proper class of ranks and Fodor's lemma. Checked in Lean: [`CoverExacting.IsCoverExacting.exists_isExactingRel`](../../CoverExacting/External/Goldberg2026/Relative.lean#L39).

### The formalization

- **The context of the paper.** The consistency of a cover exacting cardinal relative to `I2` (Goldberg's Theorem 3.5) needs the limit of the iterates of an `I2`-embedding, Prikry forcing over it, and an absoluteness argument. The package has Prikry forcing and ultrapowers of the universe by `ω₁`-complete ultrafilters. The iteration is missing.
- **The claimed sharpening of Corollary 3.3** (Section 10). It needs that every closed unbounded subset of a regular cardinal above `γ` contains one in `HOD_{Y}`. The splitting of the ordinals of cofinality `ω` inside `HOD_{Y}` can come from the package ([`SetModel.exists_splitting`](https://github.com/vltanh/lean4-set-model/blob/4bc5e18c9cf44e5aa6e29ccebf4f2b4224d47f30/SetModel/SetTheory/Club.lean#L197)), and Proposition 3.1 applies unchanged. The form with `μ^ω > γ` needs one more step, a push-forward of the ultrafilter.
- **For the package.** The characterization of fine `ω₁`-complete ultrafilters by embeddings ([`SetModel.IsFineUltrafilter.exists_isEmbedding`](../../CoverExacting/External/BagariaMagidor/Embeddings.lean#L43), [`SetModel.IsEmbedding.exists_isFineUltrafilter`](../../CoverExacting/External/BagariaMagidor/Embeddings.lean#L67)), and the theorem that an extendible cardinal is
  `ω₁`-strongly compact ([`SetModel.IsExtendible.isOmega1StronglyCompact`](../../CoverExacting/Section1.lean#L24)), do not depend on the paper, and could move to [lean4-set-model](https://github.com/vltanh/lean4-set-model).
- **For other projects.** [`CoverExacting/External/`](../../CoverExacting/External) has the characterization of fine `ω₁`-complete ultrafilters by embeddings, and the cofinality of exacting cardinals.
