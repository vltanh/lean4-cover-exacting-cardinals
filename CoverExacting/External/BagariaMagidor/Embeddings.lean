module

public import CoverExacting.Defs

/-!
# Fine ultrafilters and elementary embeddings of the universe
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace CoverExacting

universe u

variable {V : Type u} [L.Structure V] [IsZFC V]

/-- The ultrapower embedding of a fine `ω₁`-complete ultrafilter on `P_κ(X)` (`bagmag:ultrapower`). -/
theorem IsFineUltrafilter.exists_isEmbedding {U κ X : V} (hU : IsFineUltrafilter U κ X) :
    ∃ (j : V → V) (M : V → Prop), IsEmbedding j M ∧
      ∃ s, M s ∧ (∀ x, x ∈ X → j x ∈ s) ∧ SizeLtIn M s (j κ) := sorry

/-- The ultrafilter on `P_κ(l)` derived from an elementary embedding `j` of the universe and a cover
`s` of `j[l]` (`bagmag:derived`). -/
theorem IsEmbedding.exists_isFineUltrafilter {j : V → V} {M : V → Prop} (hj : IsEmbedding j M)
    {κ l s : V} (hκ : IsOrd κ) (hl : IsOrd l) (hs : M s) (hsl : ∀ α, α ∈ l → j α ∈ s)
    (hsκ : SizeLtIn M s (j κ)) : ∃ U, IsFineUltrafilter U κ l := sorry

end CoverExacting
