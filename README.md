# Cover exacting cardinals, in Lean

[![Lean Action CI](https://github.com/vltanh/lean4-cover-exacting-cardinals/actions/workflows/lean_action_ci.yml/badge.svg)](https://github.com/vltanh/lean4-cover-exacting-cardinals/actions/workflows/lean_action_ci.yml)

A Lean 4 formalization of P. Lücke and A. Poveda, *On cover exacting cardinals*, [arXiv:2611.20299v1](https://arxiv.org/abs/2611.20299v1) (15 November 2026), a preprint.

Exacting cardinals are large cardinals just below Kunen's inconsistency: `λ` is exacting if every rank `V_ζ` with `ζ > λ` has an elementary submodel `X ⊇ V_λ ∪ {λ}` with an elementary embedding `j : X → V_ζ` that fixes `λ` and moves an ordinal below `λ`.
Blue and Goldberg strengthened them to `γ`-cover exacting cardinals, where `j` also respects a set of size at most `γ` that contains a given point, and proved that there is none above an extendible cardinal. Goldberg asked whether there can be one above a strongly
compact cardinal. The paper proves that there is none, even above an `ω₁`-strongly compact cardinal.

**What is proved.** Every result that the paper proves, Theorem 1.1, which it quotes, and every result that its proofs cite, among them the Kunen inconsistency and Solovay's splitting of stationary sets in `HOD_{Y}`. No result of the literature is a hypothesis. The consistency results and the other
theorems that the paper quotes for context are not formalized (Section 9 of the [report](docs/CoverExacting/REPORT.md)). The theorems are about an arbitrary model of first-order ZFC, so they are theorems of ZFC; the characterization by embeddings of the universe is a scheme.

**One correction.** The paper's definitions of `γ`-cover exacting cardinals and of exactness relative to a set omit a condition that its source has and that its proofs use. The formalization has the definitions of the source ([below](#what-the-audit-found)).

## Status

| Part of the paper | Formalization |
| --- | --- |
| Section 1: Theorem 1.1, the main theorem, the answer to Goldberg's question, exacting cardinals and `HOD` | proved, with the definitions of the source |
| Section 2: Lemma 2.4, Proposition 2.5, the characterization of `ω₁`-strongly compact cardinals by embeddings | proved, with the definitions of the source |
| Section 3: Proposition 3.1, Theorem 3.2, Corollary 3.3 | proved, with the definitions of the source |
| The question after Corollary 3.3, on cover exacting and ultraexacting cardinals | open in the paper |

## Main results

The theorems marked ★ are in the Challenge, [`palomar/CoverExacting/Challenge.lean`](palomar/CoverExacting/Challenge.lean), which states them with every definition written out.

| Paper | Lean | Statement |
| --- | --- | --- |
| Main theorem ★ | [`CoverExactingChallenge.main_theorem`](palomar/CoverExacting/Challenge.lean#L643) | If `κ` is `ω₁`-strongly compact, no cardinal `λ > κ` is `γ`-cover exacting for a cardinal `γ` |
| Goldberg's question ★ | [`CoverExactingChallenge.answer_to_question`](palomar/CoverExacting/Challenge.lean#L649) | There is no `γ`-cover exacting cardinal above a strongly compact cardinal |
| Theorem 1.1 (Blue and Goldberg) | [`CoverExacting.theorem1_1`](CoverExacting/Section1.lean#L136) | There is none above an extendible cardinal. The paper quotes this theorem; here it is derived from the main theorem |
| Lemma 2.4 ★ | [`CoverExactingChallenge.lemma2_4`](palomar/CoverExacting/Challenge.lean#L659) | `λ` is `γ`-cover exacting if and only if every set belongs to a set `Y` of size at most `γ` relative to which `λ` is exacting, if and only if every set belongs to a set of size at most `γ` that is fixed by such embeddings at every height above `λ` and its rank |
| Proposition 2.5 ★ | [`CoverExactingChallenge.proposition2_5_1`](palomar/CoverExacting/Challenge.lean#L668), [`CoverExactingChallenge.proposition2_5_2`](palomar/CoverExacting/Challenge.lean#L674) | A `γ`-cover exacting cardinal `λ` satisfies `γ ≥ λ` and is singular of cofinality `ω`. If `λ` is exacting relative to `Y`, then `λ` is regular in `HOD_{Y}` |
| Section 2 ★ | [`CoverExactingChallenge.isOmega1StronglyCompact_iff`](palomar/CoverExacting/Challenge.lean#L680) | The characterization of `ω₁`-strongly compact cardinals by elementary embeddings of the universe |
| Proposition 3.1 ★ | [`CoverExactingChallenge.proposition3_1`](palomar/CoverExacting/Challenge.lean#L689) | Let `δ` be regular and uncountable. A sequence in `HOD_{Y}` of `λ` many disjoint stationary subsets of `δ ∩ cof(ω)`, and a fine `ω₁`-complete ultrafilter on `P_κ(δ)`, give the `(ω₁, κ)`-cover property of `HOD_{Y}` at `λ` |
| Solovay's fact ★ | [`CoverExactingChallenge.solovay_splitting`](palomar/CoverExacting/Challenge.lean#L700) | If `κ` is regular, uncountable and a successor cardinal in `HOD_{Y}`, then `HOD_{Y}` has a partition of `κ ∩ cof(ω)` into `κ` many stationary sets |
| Theorem 3.2 ★ | [`CoverExactingChallenge.theorem3_2`](palomar/CoverExacting/Challenge.lean#L710) | If `γ ≥ λ`, `λ` is `γ`-cover exacting and `θ > γ` is singular, there is no fine `ω₁`-complete ultrafilter on `P_λ(θ⁺)` |
| Corollary 3.3 ★ | [`CoverExactingChallenge.corollary3_3`](palomar/CoverExacting/Challenge.lean#L716) | If `κ ≤ γ` are cardinals and there is a fine `ω₁`-complete ultrafilter on `P_κ(γ^{+ω+1})`, no cardinal above `κ` is `γ`-cover exacting |

## The cited results

The proofs of the Kunen inconsistency and of Solovay's splitting are in the package [lean4-set-model](https://github.com/vltanh/lean4-set-model), the others in [`CoverExacting/External/`](CoverExacting/External).

| Result | Source | Lean |
| --- | --- | --- |
| Cover exacting cardinals and exactness relative to a set | [Goldberg](CoverExacting/External/Goldberg2026/README.md) | [`CoverExacting.IsCoverExacting.exists_isExactingRel`](CoverExacting/External/Goldberg2026/Relative.lean#L39), [`CoverExacting.isCoverExacting_of_isExactingRel`](CoverExacting/External/Goldberg2026/Relative.lean#L107) |
| Exacting cardinals have cofinality `ω` | [Aguilera, Bagaria and Lücke](CoverExacting/External/AguileraBagariaLuecke/README.md) | [`CoverExacting.IsExacting.isSing`](CoverExacting/External/AguileraBagariaLuecke/Exacting.lean#L130) |
| The Kunen inconsistency, for `V_{α+2}` | [Kunen](CoverExacting/External/Kunen1971/README.md) | [`SetModel.kunen_inconsistency`](https://github.com/vltanh/lean4-set-model/blob/4bc5e18c9cf44e5aa6e29ccebf4f2b4224d47f30/SetModel/Embeddings/KunenInconsistency.lean#L136) |
| Fine ultrafilters and embeddings of the universe | [Bagaria and Magidor](CoverExacting/External/BagariaMagidor/README.md) | [`SetModel.IsFineUltrafilter.exists_isEmbedding`](CoverExacting/External/BagariaMagidor/Embeddings.lean#L43), [`SetModel.IsEmbedding.exists_isFineUltrafilter`](CoverExacting/External/BagariaMagidor/Embeddings.lean#L67) |
| Splitting stationary sets in `HOD_{Y}` | [Solovay](CoverExacting/External/Solovay1971/README.md) | [`SetModel.solovay_splitting`](https://github.com/vltanh/lean4-set-model/blob/4bc5e18c9cf44e5aa6e29ccebf4f2b4224d47f30/SetModel/Embeddings/Splitting.lean#L188) |

## What the audit found

| Finding | Report |
| --- | --- |
| Definitions 2.2 and 2.3 ask for `X ≺ V_ζ`. The source asks for `(X, X ∩ Y) ≺ (V_ζ, Y)`, and the proofs use it. The Lean theorems use the definitions of the source, so those that say that no cardinal is `γ`-cover exacting are formally weaker than the printed sentences read literally | E1 |
| Proposition 2.5(1): Lemma 2.4 does not give the short cofinal set directly. It is definable from the set that the lemma gives | E3 |
| Proposition 3.1: the size of a set is bounded in `M`, and the bound in `HOD^M` needs a further step | E5 |
| Proposition 3.1: that a set is an `ω`-club also needs the continuity of `j` at ordinals of cofinality `ω` | E6 |

The results of the paper hold, with the definitions of the source. The full list is in the [report](docs/CoverExacting/REPORT.md), Section 3. Every proof that the paper gives is followed (Section 7 of the report).

## Trust

- `lake build` succeeds. The only `sorry`s are the proofs of the Challenge, by design, and there is no project `axiom`.
- [`scripts/Audit.lean`](scripts/Audit.lean) checks that every declaration of the library and of the package `SetModel` uses only Lean's standard axioms, and lists the cited results that each theorem uses.
- [`scripts/route_check.py`](scripts/route_check.py) checks that each proof uses the results that the paper's proof cites.
- Comparator accepts the Solution, with Lean's kernel and with NanoDa.
- AI agents wrote the proofs, and other AI agents compared the statements, the proofs and the report with the paper. No person has reviewed any of them.

## Building

The project uses the Lean release in [`lean-toolchain`](lean-toolchain), Mathlib, and the package [lean4-set-model](https://github.com/vltanh/lean4-set-model): set theory in models of ZF and ZFC. The general set theory comes from it: definability, ordinal definability, large cardinals, satisfaction with a predicate, closed unbounded and stationary sets, cardinals of inner models, elementary embeddings, ultrapowers of the universe by `ω₁`-complete ultrafilters, and reflection. The names that begin with `SetModel.` are in that package, or extend its
namespaces.

```sh
lake exe cache get
lake build
lake build SetModel
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/CoverExacting/comparator.json
```

`lake build` compiles the modules of the package that the project imports. The audit reads all of them, so it needs `lake build SetModel`.

The files for the [Palomar](https://palomar-registry.org) registry are in [`palomar/CoverExacting/`](palomar/CoverExacting). The definitions of the Challenge are copied from the library and the package by [`scripts/make_challenge.py`](scripts/make_challenge.py).

| Directory | Contents |
| --- | --- |
| [`CoverExacting/`](CoverExacting) | the paper, by section, with its definitions in [`Defs.lean`](CoverExacting/Defs.lean) |
| [`CoverExacting/External/`](CoverExacting/External) | the cited results, by source: their proofs, or notes on the proofs in the package |
| [`palomar/CoverExacting/`](palomar/CoverExacting) | the Challenge, the Solution and their configuration |
| [`docs/CoverExacting/`](docs/CoverExacting) | the report, the credits and the routes of the proofs |
| [`scripts/`](scripts) | the audit, the route check and the tools for the documents |

## Related work and credits

- The [report](docs/CoverExacting/REPORT.md), Section 10, places the paper in the literature on exacting cardinals, and lists other formalizations.
- The formalization was made by Claude Code at the request of The-Anh Vu-Le, with the procedure of [formalize-math-paper](https://github.com/vltanh/formalize-math-paper). [CREDITS](docs/CoverExacting/CREDITS.md) has the details.
- License: [Apache-2.0](LICENSE).
