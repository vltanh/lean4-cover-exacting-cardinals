module

public import CoverExacting.Defs
public import CoverExacting.External.Kunen1971.Inconsistency

/-!
# Exacting cardinals have cofinality `ω`
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace CoverExacting

universe u

variable {V : Type u} [L.Structure V] [IsZFC V]

/-- An exacting cardinal is singular of cofinality `ω` (`abl:cofinality`). -/
theorem IsExacting.isSing {l : V} (h : IsExacting l) :
    IsSing l ∧ ∃ a, a ⊆ l ∧ a ≼ᶜ omega ∧ ∀ α, α ∈ l → ∃ β, β ∈ a ∧ α ∈ β := sorry

/-- In the definition of an exacting cardinal `l`, the critical point of the embedding can be chosen
above any given ordinal below `l` (`abl:critical-point`). -/
theorem IsExacting.exists_witness_above {l ζ μ : V} (h : IsExacting l) (hζ : IsOrd ζ) (hl : l ∈ ζ)
    (hμ : μ ∈ l) : ∃ X j, IsWitness l ζ X j ∧ ∀ α, α ∈ μ → app j α = α := sorry

end CoverExacting
