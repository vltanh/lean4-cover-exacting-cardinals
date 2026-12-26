module

public import CoverExacting.Defs
public import CoverExacting.Basic.ElementaryMaps

/-!
# Cover exacting cardinals and exactness relative to a set
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace CoverExacting

universe u

variable {V : Type u} [L.Structure V] [IsZFC V]

/-- If `l` is `γ`-cover exacting, then every set is an element of a set `Y` of size at most `γ`
relative to which `l` is exacting (`goldberg:prop3.4-forward`). -/
theorem IsCoverExacting.exists_isExactingRel {γ l : V} (hγ : IsCard γ) (h : IsCoverExacting γ l)
    (x : V) : ∃ Y, x ∈ Y ∧ Y ≼ᶜ γ ∧ IsExactingRel Y l := sorry

/-- If every set is an element of a set of size at most `γ` relative to which the cardinal `l` is
exacting, then `l` is `γ`-cover exacting (`goldberg:prop3.4-backward`). -/
theorem isCoverExacting_of_isExactingRel {γ l : V} (hl : IsCard l)
    (h : ∀ x, ∃ Y, x ∈ Y ∧ Y ≼ᶜ γ ∧ IsExactingRel Y l) : IsCoverExacting γ l := sorry

end CoverExacting
