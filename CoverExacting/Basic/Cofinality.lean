module

public import SetModel.SetTheory.Club
public import SetModel.SetTheory.ConstructibleCodes
public import SetModel.SetTheory.UniformTerms
public import SetModel.Determinacy.InductiveSets

/-!
# Successor cardinals, closed unbounded sets and stationary sets

* `cardSucc x`: the least ordinal that does not inject into `x`; for an infinite cardinal `κ` this
  is `κ⁺`. `cardSuccOmega κ` is `κ^{+ω}`.
* `IsSing θ`: the cardinal `θ` is infinite and singular.
* `IsClub C δ`, `IsStationary S δ`: closed unbounded and stationary subsets of an ordinal `δ`.
* `cofOmega δ`: the limit ordinals below `δ` of cofinality `ω`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace CoverExacting

universe u

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

/-- The least ordinal that does not inject into `x`. For an infinite cardinal `κ` this is the
successor cardinal `κ⁺`. -/
noncomputable def cardSucc (x : V) : V := lst fun μ => ¬ μ ≼ᶜ x

@[defn] protected theorem DT.cardSucc {f : (Fin n → V) → V} (hf : DT f) :
    DT fun c => cardSucc (f c) := by unfold CoverExacting.cardSucc; prove_def

/-- The cardinal `κ^{+ω}`: the supremum of `κ`, `κ⁺`, `κ⁺⁺`, …. -/
noncomputable def cardSuccOmega (x : V) : V := bigU omega (natRec x fun _ y => cardSucc y)

@[defn] protected theorem DT.cardSuccOmega {f : (Fin n → V) → V} (hf : DT f) :
    DT fun c => cardSuccOmega (f c) := by unfold CoverExacting.cardSuccOmega; prove_def

/-- `θ` is a singular cardinal. -/
def IsSing (θ : V) : Prop := IsCard θ ∧ omega ⊆ θ ∧ ¬ IsReg θ

@[defn] protected theorem DP.isSing {f : (Fin n → V) → V} (hf : DT f) :
    DP fun c => IsSing (f c) := by unfold IsSing; prove_def

/-- `C` is a closed unbounded subset of the ordinal `δ`: it contains every nonzero `α < δ` in which
it is unbounded. -/
def IsClub (C δ : V) : Prop :=
  C ⊆ δ ∧ (∀ α, α ∈ δ → ∃ β, β ∈ C ∧ α ∈ β) ∧
    ∀ α, α ∈ δ → ∅ ∈ α → (∀ β, β ∈ α → ∃ η, η ∈ C ∧ η ∈ α ∧ β ∈ η) → α ∈ C

@[defn] protected theorem DP.isClub {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DP fun c => IsClub (f c) (g c) := by unfold IsClub; prove_def

/-- `S` is stationary in `δ`: it meets every closed unbounded subset of `δ`. -/
def IsStationary (S δ : V) : Prop := ∀ C, IsClub C δ → ∃ α, α ∈ S ∧ α ∈ C

@[defn] protected theorem DP.isStationary {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DP fun c => IsStationary (f c) (g c) := by unfold IsStationary; prove_def

/-- The set of the limit ordinals below `δ` that have a countable cofinal subset. -/
noncomputable def cofOmega (δ : V) : V :=
  sep δ fun α => ∅ ∈ α ∧ ∃ a, a ≼ᶜ omega ∧ a ⊆ α ∧ ∀ β, β ∈ α → ∃ η, η ∈ a ∧ β ∈ η

@[defn] protected theorem DT.cofOmega {f : (Fin n → V) → V} (hf : DT f) :
    DT fun c => cofOmega (f c) := by unfold CoverExacting.cofOmega; prove_def

theorem mem_cofOmega {δ α : V} : α ∈ cofOmega δ ↔ α ∈ δ ∧ ∅ ∈ α ∧
    ∃ a, a ≼ᶜ omega ∧ a ⊆ α ∧ ∀ β, β ∈ α → ∃ η, η ∈ a ∧ β ∈ η := by
  rw [cofOmega, mem_sep]

section Uniform

variable {f g h : ∀ A : ZModel.{u}, (Fin n → A) → A}

@[defnu] protected theorem UP.isInj (hf : UT f) (hg : UT g) (hh : UT h) :
    UP fun A c => IsInj (f A c) (g A c) (h A c) := by unfold IsInj IsFunc; prove_up

@[defnu] protected theorem UP.leC (hf : UT f) (hg : UT g) :
    UP fun A c => f A c ≼ᶜ g A c := by unfold LeC; prove_up

@[defnu] protected theorem UT.cardSucc (hf : UT f) : UT fun A c => cardSucc (f A c) := by
  unfold CoverExacting.cardSucc; prove_up

@[defnu] protected theorem UP.isClub (hf : UT f) (hg : UT g) :
    UP fun A c => IsClub (f A c) (g A c) := by unfold IsClub; prove_up

@[defnu] protected theorem UP.isStationary (hf : UT f) (hg : UT g) :
    UP fun A c => IsStationary (f A c) (g A c) := by unfold IsStationary; prove_up

@[defnu] protected theorem UT.cofOmega (hf : UT f) : UT fun A c => cofOmega (f A c) := by
  unfold CoverExacting.cofOmega; prove_up

end Uniform

end CoverExacting
