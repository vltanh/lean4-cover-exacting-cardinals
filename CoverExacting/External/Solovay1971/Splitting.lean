module

public import CoverExacting.Defs

/-!
# Solovay's splitting theorem in `HOD_{Y}`
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace CoverExacting

universe u

variable {V : Type u} [L.Structure V] [IsZFC V]

/-- **Solovay's fact** (`fact:Solovay`): if the uncountable regular cardinal `κ` is a successor
cardinal in `HOD_{Y}`, then there is a partition of `κ ∩ cof(ω)` into `κ` many stationary subsets
that is an element of `HOD_{Y}`. -/
theorem solovay_splitting {Y κ : V} (hκ : IsReg κ) (hω : omega ∈ κ)
    (hs : IsSuccCardIn (HD Y) κ) :
    ∃ S, HD Y S ∧ IsFn S κ ∧ (∀ ξ, ξ ∈ κ → app S ξ ⊆ cofOmega κ ∧ IsStationary (app S ξ) κ) ∧
      (∀ ξ, ξ ∈ κ → ∀ η, η ∈ κ → ∀ α, α ∈ app S ξ → α ∈ app S η → ξ = η) ∧
      ∀ α, α ∈ cofOmega κ → ∃ ξ, ξ ∈ κ ∧ α ∈ app S ξ := sorry

end CoverExacting
