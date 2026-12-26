module

public import CoverExacting.Section1

/-!
# On cover exacting cardinals: proofs

The theorems of the Challenge, proved from the library.
-/

-- Some of the paper's hypotheses are not used by the proofs; the Challenge states them.
set_option linter.unusedVariables false

@[expose] public section

open FirstOrder FirstOrder.Language

universe u

namespace CoverExactingChallenge

open SetModel CoverExacting

variable {V : Type u} [L.Structure V] [IsZFC V]

/-- **The main theorem**. If `κ` is an `ω₁`-strongly compact cardinal, then
no cardinal `l > κ` is `γ`-cover exacting for some cardinal `γ`. -/
theorem main_theorem {κ l γ : V} (hκ : IsOmega1StronglyCompact κ) (hl : κ ∈ l) (hγ : IsCard γ) :
    ¬ IsCoverExacting γ l :=
  CoverExacting.main_theorem hκ hl hγ

/-- **The answer to Goldberg's question**. There is no `γ`-cover exacting
cardinal above a strongly compact cardinal. -/
theorem answer_to_question {κ l γ : V} (hκ : IsStronglyCompact κ) (hl : κ ∈ l) (hγ : IsCard γ) :
    ¬ IsCoverExacting γ l :=
  CoverExacting.answer_to_question hκ hl hγ

/-- **Lemma 2.4**. For all cardinals `γ` and `l` the following are
equivalent: (1) `l` is `γ`-cover exacting; (2) every set is an element of a set `Y` of size at most
`γ` such that `l` is exacting relative to `Y`; (3) for every set `x` there is a set `y` of size at
most `γ` with `x ∈ y` such that for all `ζ > max(l, rank y)` there are an elementary submodel `X` of
`V_ζ` with `V_l ∪ {l, x, y} ⊆ X` and an elementary embedding `j : X → V_ζ` with `j ↾ l ≠ id`,
`j(l) = l` and `j(y) = y`. -/
theorem lemma2_4 {γ l : V} (hγ : IsCard γ) (hl : IsCard l) : List.TFAE [
    IsCoverExacting γ l,
    ∀ x, ∃ Y, x ∈ Y ∧ Y ≼ᶜ γ ∧ IsExactingRel Y l,
    ∀ x, ∃ y, x ∈ y ∧ y ≼ᶜ γ ∧ ∀ ζ, IsOrd ζ → l ∈ ζ → rk y ∈ ζ →
      ∃ X j, IsWitness l ζ X j ∧ x ∈ X ∧ y ∈ X ∧ app j y = y] :=
  CoverExacting.lemma2_4 hγ hl

/-- **Proposition 2.5(1)**. If the cardinal `l` is `γ`-cover exacting for a
cardinal `γ`, then `γ ≥ l`, and `l` is singular of countable cofinality. -/
theorem proposition2_5_1 {γ l : V} (hγ : IsCard γ) (h : IsCoverExacting γ l) :
    l ⊆ γ ∧ IsSing l ∧ ∃ a, a ⊆ l ∧ a ≼ᶜ omega ∧ ∀ α, α ∈ l → ∃ β, β ∈ a ∧ α ∈ β :=
  CoverExacting.proposition2_5_1 hγ h

/-- **Proposition 2.5(2)**. If the cardinal `l` is exacting relative to the set
`Y`, then `l` is regular in `HOD_{Y}`. -/
theorem proposition2_5_2 {Y l : V} (h : IsExactingRel Y l) : IsRegIn (HD Y) l :=
  CoverExacting.proposition2_5_2 h

/-- The cardinal `κ` is `ω₁`-strongly compact if and only if for every cardinal `l ≥ κ` there are a
nontrivial elementary embedding `j : V → M` and `s ∈ M` such that `j[l] ⊆ s` and
`|s|^M < j(κ)`. -/
theorem isOmega1StronglyCompact_iff {κ : V} (hκ : IsCard κ) : IsOmega1StronglyCompact κ ↔
    ∀ l, IsCard l → κ ⊆ l → ∃ (j : V → V) (M : V → Prop), IsEmbedding j M ∧ (∃ x, j x ≠ x) ∧
      ∃ s, M s ∧ (∀ α, α ∈ l → j α ∈ s) ∧ SizeLtIn M s (j κ) :=
  CoverExacting.isOmega1StronglyCompact_iff hκ

/-- **Proposition 3.1**. Let `δ` be an uncountable regular cardinal, let `l ≤ δ` be
an ordinal, and let `⟨S_ξ : ξ < l⟩ ∈ HOD_{Y}` be a sequence of disjoint stationary subsets of
`δ ∩ cof(ω)`. If `κ ≤ δ` is a cardinal and there is a fine `ω₁`-complete ultrafilter on `P_κ(δ)`,
then `(HOD_{Y}, V)` has the `(ω₁, κ)`-cover property at `l`. -/
theorem proposition3_1 {Y δ l κ S : V} (hδ : IsReg δ) (hω : omega ∈ δ) (hl : IsOrd l) (hlδ : l ⊆ δ)
    (hS : HD Y S) (hSf : IsFn S l)
    (hSs : ∀ ξ, ξ ∈ l → app S ξ ⊆ cofOmega δ ∧ IsStationary (app S ξ) δ)
    (hSd : ∀ ξ, ξ ∈ l → ∀ η, η ∈ l → ∀ α, α ∈ app S ξ → α ∈ app S η → ξ = η)
    (hκ : IsCard κ) (hκδ : κ ⊆ δ) (hU : ∃ U, IsFineUltrafilter U κ δ) :
    HasCoverProperty (HD Y) κ l :=
  CoverExacting.proposition3_1 hδ hω hl hS hSs hSd hκ hU

/-- **Solovay's fact**: if the uncountable regular cardinal `κ` is a successor
cardinal in `HOD_{Y}`, then there is a partition of `κ ∩ cof(ω)` into `κ` many stationary subsets
that is an element of `HOD_{Y}`. -/
theorem solovay_splitting {Y κ : V} (hκ : IsReg κ) (hω : omega ∈ κ)
    (hs : IsSuccCardIn (HD Y) κ) :
    ∃ S, HD Y S ∧ IsFn S κ ∧ (∀ ξ, ξ ∈ κ → app S ξ ⊆ cofOmega κ ∧ IsStationary (app S ξ) κ) ∧
      (∀ ξ, ξ ∈ κ → ∀ η, η ∈ κ → ∀ α, α ∈ app S ξ → α ∈ app S η → ξ = η) ∧
      ∀ α, α ∈ cofOmega κ → ∃ ξ, ξ ∈ κ ∧ α ∈ app S ξ :=
  CoverExacting.solovay_splitting hκ hω hs

/-- **Theorem 3.2**, first part. Let `l` be a cardinal that is `γ`-cover exacting for a
cardinal `γ ≥ l`. Then for no singular cardinal `θ > γ` there is a fine `ω₁`-complete ultrafilter on
`P_l(θ⁺)`. -/
theorem theorem3_2 {γ l θ : V} (hγ : IsCard γ) (hlγ : l ⊆ γ) (h : IsCoverExacting γ l)
    (hθ : IsSing θ) (hγθ : γ ∈ θ) : ¬ ∃ U, IsFineUltrafilter U l (cardSucc θ) :=
  CoverExacting.theorem3_2 hγ hlγ h hθ hγθ

/-- **Corollary 3.3**. If `κ ≤ γ` are cardinals and there is a fine `ω₁`-complete
ultrafilter on `P_κ(γ^{+ω+1})`, then no cardinal greater than `κ` is `γ`-cover exacting. -/
theorem corollary3_3 {κ γ : V} (hκ : IsCard κ) (hγ : IsCard γ) (hκγ : κ ⊆ γ)
    (hU : ∃ U, IsFineUltrafilter U κ (cardSucc (cardSuccOmega γ))) :
    ∀ l, κ ∈ l → ¬ IsCoverExacting γ l :=
  CoverExacting.corollary3_3 hγ hU

end CoverExactingChallenge
