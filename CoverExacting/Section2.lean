module

public import CoverExacting.External.AguileraBagariaLuecke.Exacting
public import CoverExacting.External.BagariaMagidor.Embeddings
public import CoverExacting.External.Goldberg2026.Relative

/-!
# Section 2: Preliminaries
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace CoverExacting

universe u

variable {V : Type u} [L.Structure V] [IsZFC V]

/-- A `γ`-cover exacting cardinal is exacting (`claim:strengthening`). -/
theorem IsCoverExacting.isExacting {γ l : V} (h : IsCoverExacting γ l) : IsExacting l := sorry

/-- **Lemma 2.4** (`lemma:CharCoverExacting`). For all cardinals `γ` and `l` the following are
equivalent: (1) `l` is `γ`-cover exacting; (2) every set is an element of a set `Y` of size at most
`γ` such that `l` is exacting relative to `Y`; (3) for every set `x` there is a set `y` of size at
most `γ` with `x ∈ y` such that for all `ζ > max(l, rank y)` there are an elementary submodel `X` of
`V_ζ` with `V_l ∪ {l, x, y} ⊆ X` and an elementary embedding `j : X → V_ζ` with `j ↾ l ≠ id`,
`j(l) = l` and `j(y) = y`. -/
theorem lemma2_4 {γ l : V} (hγ : IsCard γ) (hl : IsCard l) : List.TFAE [
    IsCoverExacting γ l,
    ∀ x, ∃ Y, x ∈ Y ∧ Y ≼ᶜ γ ∧ IsExactingRel Y l,
    ∀ x, ∃ y, x ∈ y ∧ y ≼ᶜ γ ∧ ∀ ζ, IsOrd ζ → l ∈ ζ → rk y ∈ ζ →
      ∃ X j, IsWitness l ζ X j ∧ x ∈ X ∧ y ∈ X ∧ app j y = y] := sorry

/-- **Proposition 2.5(1)** (`lemma:regularity-1`). If the cardinal `l` is `γ`-cover exacting for a
cardinal `γ`, then `γ ≥ l`, and `l` is singular of countable cofinality. -/
theorem proposition2_5_1 {γ l : V} (hγ : IsCard γ) (h : IsCoverExacting γ l) :
    l ⊆ γ ∧ IsSing l ∧ ∃ a, a ⊆ l ∧ a ≼ᶜ omega ∧ ∀ α, α ∈ l → ∃ β, β ∈ a ∧ α ∈ β := sorry

/-- **Proposition 2.5(2)** (`lemma:regularity-2`). If the cardinal `l` is exacting relative to the set
`Y`, then `l` is regular in `HOD_{Y}`. -/
theorem proposition2_5_2 {Y l : V} (h : IsExactingRel Y l) : IsRegIn (HD Y) l := sorry

/-- An exacting cardinal is regular in `HOD` and singular in the universe
(`claim:regularInHOD`). -/
theorem IsExacting.isRegIn_HOD {l : V} (h : IsExacting l) : IsRegIn (HD ∅) l ∧ IsSing l := sorry

/-- If there is an exacting cardinal, then `V ≠ HOD` (`claim:VneHOD`). -/
theorem IsExacting.exists_not_HOD {l : V} (h : IsExacting l) : ∃ x : V, ¬ HD ∅ x := sorry

/-- The cardinal `κ` is `ω₁`-strongly compact if and only if for every cardinal `l ≥ κ` there are a
nontrivial elementary embedding `j : V → M` and `s ∈ M` such that `j[l] ⊆ s` and `|s|^M < j(κ)`
(`claim:embeddings`). -/
theorem isOmega1StronglyCompact_iff {κ : V} (hκ : IsCard κ) : IsOmega1StronglyCompact κ ↔
    ∀ l, IsCard l → κ ⊆ l → ∃ (j : V → V) (M : V → Prop), IsEmbedding j M ∧ (∃ x, j x ≠ x) ∧
      ∃ s, M s ∧ (∀ α, α ∈ l → j α ∈ s) ∧ SizeLtIn M s (j κ) := sorry

/-- A strongly compact cardinal is `ω₁`-strongly compact (`claim:stronglyCompact`). -/
theorem IsStronglyCompact.isOmega1StronglyCompact {κ : V} (h : IsStronglyCompact κ) :
    IsOmega1StronglyCompact κ := sorry

end CoverExacting
