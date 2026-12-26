module

public import CoverExacting.Section2
public import CoverExacting.External.Solovay1971.Splitting

/-!
# Section 3: The main result
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace CoverExacting

universe u

variable {V : Type u} [L.Structure V] [IsZFC V]

/-! ### Covering -/

section Covering

variable {j : V → V} {M : V → Prop}

/-- The set `T` of the proof of Proposition 3.1: the indices `ξ < j(l)` such that `T_ξ ∩ δ_*` is
stationary in `δ_*` in the sense of `M`, where `⟨T_ξ⟩ = j(⟨S_ξ⟩)`. -/
noncomputable def coverT (j : V → V) (M : V → Prop) (S l δ' : V) : V :=
  sep (j l) fun ξ => IsStationaryIn M (app (j S) ξ ∩ δ') δ'

/-- **The first claim in the proof of Proposition 3.1** (`claim:T`): `T` belongs to `HOD_{j(Y)}` of
`M`, and its size there is less than `j(κ)`. -/
theorem proposition3_1_claim1 [IsZF (classSub M)] (hj : IsEmbedding j M) {Y δ l κ S s : V}
    (hδ : IsReg δ) (hω : omega ∈ δ) (hl : IsOrd l) (hlδ : l ⊆ δ) (hS : HD Y S) (hSf : IsFn S l)
    (hSs : ∀ ξ, ξ ∈ l → app S ξ ⊆ cofOmega δ ∧ IsStationary (app S ξ) δ)
    (hSd : ∀ ξ, ξ ∈ l → ∀ η, η ∈ l → ∀ α, α ∈ app S ξ → α ∈ app S η → ξ = η)
    (hκ : IsCard κ) (hκδ : κ ⊆ δ) (hs : M s) (hsδ : ∀ α, α ∈ δ → j α ∈ s)
    (hsκ : SizeLtIn M s (j κ)) :
    HODIn M (j Y) (coverT j M S l (bigU δ j)) ∧
      SizeLtIn (HODIn M (j Y)) (coverT j M S l (bigU δ j)) (j κ) := sorry

/-- **The second claim in the proof of Proposition 3.1** (`claim:jT`): `j[l] ⊆ T`. -/
theorem proposition3_1_claim2 (hj : IsEmbedding j M) {δ l S : V} (hδ : IsReg δ) (hω : omega ∈ δ)
    (hl : IsOrd l) (hlδ : l ⊆ δ) (hSf : IsFn S l)
    (hSs : ∀ ξ, ξ ∈ l → app S ξ ⊆ cofOmega δ ∧ IsStationary (app S ξ) δ) :
    ∀ ξ, ξ ∈ l → j ξ ∈ coverT j M S l (bigU δ j) := sorry

end Covering

/-- **Proposition 3.1** (`fact:covering`). Let `δ` be an uncountable regular cardinal, let `l ≤ δ` be
an ordinal, and let `⟨S_ξ : ξ < l⟩ ∈ HOD_{Y}` be a sequence of disjoint stationary subsets of
`δ ∩ cof(ω)`. If `κ ≤ δ` is a cardinal and there is a fine `ω₁`-complete ultrafilter on `P_κ(δ)`,
then `(HOD_{Y}, V)` has the `(ω₁, κ)`-cover property at `l`. -/
theorem proposition3_1 {Y δ l κ S : V} (hδ : IsReg δ) (hω : omega ∈ δ) (hl : IsOrd l) (hlδ : l ⊆ δ)
    (hS : HD Y S) (hSf : IsFn S l)
    (hSs : ∀ ξ, ξ ∈ l → app S ξ ⊆ cofOmega δ ∧ IsStationary (app S ξ) δ)
    (hSd : ∀ ξ, ξ ∈ l → ∀ η, η ∈ l → ∀ α, α ∈ app S ξ → α ∈ app S η → ξ = η)
    (hκ : IsCard κ) (hκδ : κ ⊆ δ) (hU : ∃ U, IsFineUltrafilter U κ δ) :
    HasCoverProperty (HD Y) κ l := sorry

/-! ### The main theorem -/

/-- **The first claim in the proof of Theorem 3.2** (`claim:cover`): if `Y` contains a well-order of
`V_α`, then every set of ordinals `σ ∈ V_α` is covered by some `τ ∈ HOD_{Y}` of size at most
`max(|σ|, |Y|)`. -/
theorem theorem3_2_claim1 {Y R α σ : V} (hα : IsOrd α) (hR : IsWellOn R (Vs α)) (hRY : R ∈ Y)
    (hσ : σ ∈ Vs α) (hσo : ∀ β, β ∈ σ → IsOrd β) :
    ∃ τ, HD Y τ ∧ σ ⊆ τ ∧ (τ ≼ᶜ σ ∨ τ ≼ᶜ Y) := sorry

/-- **The second claim in the proof of Theorem 3.2** (`fact:computing`): if `θ` is a singular cardinal
greater than `|Y|`, and `Y` contains a well-order of `V_{θ⁺ + 1}`, then `θ⁺` is computed correctly
in `HOD_{Y}`. -/
theorem theorem3_2_claim2 {Y R γ θ : V} (hθ : IsSing θ) (hγ : γ ∈ θ) (hY : Y ≼ᶜ γ)
    (hR : IsWellOn R (Vs (succ (cardSucc θ)))) (hRY : R ∈ Y) :
    cardSuccIn (HD Y) θ = cardSucc θ := sorry

/-- **Theorem 3.2** (`thm:main`), first part. Let `l` be a cardinal that is `γ`-cover exacting for a
cardinal `γ ≥ l`. Then for no singular cardinal `θ > γ` there is a fine `ω₁`-complete ultrafilter on
`P_l(θ⁺)`. -/
theorem theorem3_2 {γ l θ : V} (hγ : IsCard γ) (hlγ : l ⊆ γ) (h : IsCoverExacting γ l)
    (hθ : IsSing θ) (hγθ : γ ∈ θ) : ¬ ∃ U, IsFineUltrafilter U l (cardSucc θ) := sorry

/-- **The lift in the proof of Theorem 3.2** (`claim:lift`): if `U` is a fine `ω₁`-complete
ultrafilter on `P_κ(X)` and `κ ≤ l`, then the sets `A ⊆ P_l(X)` with `A ∩ P_κ(X) ∈ U` form a fine
`ω₁`-complete ultrafilter on `P_l(X)`. -/
theorem IsFineUltrafilter.lift {U κ l X : V} (hU : IsFineUltrafilter U κ X) (hl : IsOrd l)
    (hκl : κ ⊆ l) :
    IsFineUltrafilter (sep (power (Pk l X)) fun A => A ∩ Pk κ X ∈ U) l X := sorry

/-- **Theorem 3.2** (`thm:main-second`), second part. If `κ` is an `ω₁`-strongly compact cardinal, then no
cardinal `l > κ` is `γ`-cover exacting for some cardinal `γ`. -/
theorem theorem3_2_second {κ l γ : V} (hκ : IsOmega1StronglyCompact κ) (hl : κ ∈ l)
    (hγ : IsCard γ) : ¬ IsCoverExacting γ l := sorry

/-- **Corollary 3.3** (`cor:successor`). If `κ ≤ γ` are cardinals and there is a fine `ω₁`-complete
ultrafilter on `P_κ(γ^{+ω+1})`, then no cardinal greater than `κ` is `γ`-cover exacting. -/
theorem corollary3_3 {κ γ : V} (hκ : IsCard κ) (hγ : IsCard γ) (hκγ : κ ⊆ γ)
    (hU : ∃ U, IsFineUltrafilter U κ (cardSucc (cardSuccOmega γ))) :
    ∀ l, κ ∈ l → ¬ IsCoverExacting γ l := sorry

end CoverExacting
