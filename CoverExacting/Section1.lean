module

public import CoverExacting.Section3

/-!
# Section 1: Introduction

The theorems of the introduction follow from Theorem 3.2.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace CoverExacting

universe u

variable {V : Type u} [L.Structure V] [IsZFC V]

/-- An extendible cardinal is `ω₁`-strongly compact. -/
theorem _root_.SetModel.IsExtendible.isOmega1StronglyCompact {κ : V} (h : IsExtendible κ) :
    IsOmega1StronglyCompact κ := sorry

/-- **Theorem 1.1** (`thm:GoldbergMain`, Blue and Goldberg). If `κ` is an extendible cardinal, then no
cardinal `l > κ` is `γ`-cover exacting for some cardinal `γ`. -/
theorem theorem1_1 {κ l γ : V} (hκ : IsExtendible κ) (hl : κ ∈ l) (hγ : IsCard γ) :
    ¬ IsCoverExacting γ l := sorry

/-- **The main theorem** (`thm: answertoGoldberg`). If `κ` is an `ω₁`-strongly compact cardinal, then
no cardinal `l > κ` is `γ`-cover exacting for some cardinal `γ`. -/
theorem main_theorem {κ l γ : V} (hκ : IsOmega1StronglyCompact κ) (hl : κ ∈ l) (hγ : IsCard γ) :
    ¬ IsCoverExacting γ l := sorry

/-- **The answer to Goldberg's question** (`question:Goldberg`). There is no `γ`-cover exacting
cardinal above a strongly compact cardinal. -/
theorem answer_to_question {κ l γ : V} (hκ : IsStronglyCompact κ) (hl : κ ∈ l) (hγ : IsCard γ) :
    ¬ IsCoverExacting γ l := sorry

end CoverExacting
