module

public import CoverExacting.Basic.InnerModels
public import CoverExacting.Basic.PredicateSat

/-!
# The definitions of the paper

`V` is an arbitrary model of ZFC, and all notions are notions of `V`: cardinals, rank-initial
segments `V_ζ`, elementary submodels and elementary embeddings are elements of `V`, and elementarity
is expressed through the satisfaction relation of `V`.

* `IsExacting l`: `l` is an exacting cardinal.
* `IsCoverExacting γ l`: `l` is a `γ`-cover exacting cardinal.
* `IsExactingRel Y l`: `l` is an exacting cardinal relative to `Y`.
* `IsFineUltrafilter U κ X`: `U` is a fine `ω₁`-complete ultrafilter on `P_κ(X)`.
* `IsOmega1StronglyCompact κ`, `IsStronglyCompact κ`.

The inner model `HOD_{Y}` is the class `HD Y` of `SetModel.OrdinalDefinability.HOD`: the sets that
are hereditarily definable from `Y` and ordinals.

The paper prints `X ≺ V_ζ` in the definitions of `γ`-cover exacting cardinals and of exactness
relative to `Y`. The definitions here ask that `(X, X ∩ Y)` is an elementary submodel of `(V_ζ, Y)`,
as Goldberg's do (*Consistency beyond the Kunen inconsistency*, Definitions 2.6, 3.1 and 3.2). This
is the condition that the paper's proofs use, and it implies the printed one.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace CoverExacting

universe u

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

/-- `X` is an elementary submodel of `V_ζ` with `V_l ∪ {l} ⊆ X`, and `j : X → V_ζ` is an elementary
embedding with `j ↾ l ≠ id` and `j(l) = l`. -/
def IsWitness (l ζ X j : V) : Prop :=
  IsElemSub X (Vs ζ) ∧ Vs l ⊆ X ∧ l ∈ X ∧ IsElemEmb j X (Vs ζ) ∧ (∃ α, α ∈ l ∧ app j α ≠ α) ∧
    app j l = l

/-- **Definition 2.1.** The cardinal `l` is **exacting**: for every `ζ > l` there are an elementary
submodel `X` of `V_ζ` with `V_l ∪ {l} ⊆ X` and an elementary embedding `j : X → V_ζ` with
`j ↾ l ≠ id` and `j(l) = l`. -/
def IsExacting (l : V) : Prop :=
  IsCard l ∧ ∀ ζ, IsOrd ζ → l ∈ ζ → ∃ X j, IsWitness l ζ X j

/-- `(X, X ∩ Y)` is an elementary submodel of `(V_ζ, Y)` with `V_l ∪ {l} ⊆ X`, and
`j : (X, X ∩ Y) → (V_ζ, Y)` is an elementary embedding with `j ↾ l ≠ id` and `j(l) = l`. -/
def IsWitnessP (l ζ Y X j : V) : Prop :=
  IsElemSubP X (Vs ζ) Y ∧ Vs l ⊆ X ∧ l ∈ X ∧ IsElemEmbP j X (X ∩ Y) (Vs ζ) Y ∧
    (∃ α, α ∈ l ∧ app j α ≠ α) ∧ app j l = l

/-- **Definition 2.2.** The cardinal `l` is **`γ`-cover exacting**: for all `ζ > l` and `y ∈ V_ζ`
there are `Y ⊆ V_ζ` of size at most `γ` with `y ∈ Y`, an elementary submodel `(X, X ∩ Y)` of
`(V_ζ, Y)` with `V_l ∪ {l} ⊆ X`, and an elementary embedding `j : (X, X ∩ Y) → (V_ζ, Y)` with
`j ↾ l ≠ id` and `j(l) = l`. -/
def IsCoverExacting (γ l : V) : Prop :=
  IsCard l ∧ ∀ ζ, IsOrd ζ → l ∈ ζ → ∀ y, y ∈ Vs ζ →
    ∃ Y, Y ⊆ Vs ζ ∧ Y ≼ᶜ γ ∧ y ∈ Y ∧ ∃ X j, IsWitnessP l ζ Y X j

/-- **Definition 2.3.** The cardinal `l` is **exacting relative to `Y`**: for every
`ζ ≥ max(l + 1, rank Y)` there are an elementary submodel `(X, X ∩ Y)` of `(V_ζ, Y)` with
`V_l ∪ {l} ⊆ X` and an elementary embedding `j : (X, X ∩ Y) → (V_ζ, Y)` with `j ↾ l ≠ id` and
`j(l) = l`. -/
def IsExactingRel (Y l : V) : Prop :=
  IsCard l ∧ ∀ ζ, IsOrd ζ → l ∈ ζ → rk Y ⊆ ζ → ∃ X j, IsWitnessP l ζ Y X j

/-- `U` is a fine `ω₁`-complete ultrafilter on `P_κ(X)`, the set of the subsets of `X` of size less
than `κ`. -/
structure IsFineUltrafilter (U κ X : V) : Prop where
  subset : ∀ A, A ∈ U → A ⊆ Pk κ X
  empty_notMem : ∅ ∉ U
  mono : ∀ A B, A ∈ U → A ⊆ B → B ⊆ Pk κ X → B ∈ U
  ultra : ∀ A, A ⊆ Pk κ X → A ∈ U ∨ Pk κ X \ A ∈ U
  complete : ∀ f, IsFunc f omega U → sep (Pk κ X) (fun s => ∀ k, k ∈ (omega : V) → s ∈ app f k) ∈ U
  fine : ∀ x, x ∈ X → sep (Pk κ X) (fun s => x ∈ s) ∈ U

/-- **Definition 2.6** (Bagaria and Magidor). The cardinal `κ` is **`ω₁`-strongly compact**: for
every cardinal `l ≥ κ` there is a fine `ω₁`-complete ultrafilter on `P_κ(l)`. -/
def IsOmega1StronglyCompact (κ : V) : Prop :=
  IsCard κ ∧ ∀ l, IsCard l → κ ⊆ l → ∃ U, IsFineUltrafilter U κ l

/-- The cardinal `κ` is **strongly compact**: it is uncountable, and for every cardinal `l ≥ κ`
there is a fine `κ`-complete ultrafilter on `P_κ(l)`. -/
def IsStronglyCompact (κ : V) : Prop :=
  IsCard κ ∧ omega ∈ κ ∧ ∀ l, IsCard l → κ ⊆ l → ∃ U, IsFineUltrafilter U κ l ∧
    ∀ α f, α ∈ κ → IsFunc f α U → sep (Pk κ l) (fun s => ∀ ξ, ξ ∈ α → s ∈ app f ξ) ∈ U

/-! ### Definability -/

section Def

variable {f₁ f₂ f₃ f₄ f₅ : (Fin n → V) → V}

@[defn] protected theorem DP.isWitness (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) :
    DP fun c => IsWitness (f₁ c) (f₂ c) (f₃ c) (f₄ c) := by unfold IsWitness; prove_def

@[defn] protected theorem DP.isWitnessP (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄)
    (h₅ : DT f₅) : DP fun c => IsWitnessP (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) := by
  unfold IsWitnessP; prove_def

@[defn] protected theorem DP.isExacting (h₁ : DT f₁) : DP fun c => IsExacting (f₁ c) := by
  unfold IsExacting; prove_def

@[defn] protected theorem DP.isCoverExacting (h₁ : DT f₁) (h₂ : DT f₂) :
    DP fun c => IsCoverExacting (f₁ c) (f₂ c) := by unfold IsCoverExacting; prove_def

@[defn] protected theorem DP.isExactingRel (h₁ : DT f₁) (h₂ : DT f₂) :
    DP fun c => IsExactingRel (f₁ c) (f₂ c) := by unfold IsExactingRel; prove_def

theorem isFineUltrafilter_iff {U κ X : V} : IsFineUltrafilter U κ X ↔
    (∀ A, A ∈ U → A ⊆ Pk κ X) ∧ ∅ ∉ U ∧
    (∀ A, ∀ B, A ∈ U → A ⊆ B → B ⊆ Pk κ X → B ∈ U) ∧
    (∀ A, A ⊆ Pk κ X → A ∈ U ∨ Pk κ X \ A ∈ U) ∧
    (∀ f, IsFunc f omega U →
      sep (Pk κ X) (fun s => ∀ k, k ∈ (omega : V) → s ∈ app f k) ∈ U) ∧
    ∀ x, x ∈ X → sep (Pk κ X) (fun s => x ∈ s) ∈ U :=
  ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5, h.6⟩, fun ⟨h1, h2, h3, h4, h5, h6⟩ =>
    ⟨h1, h2, h3, h4, h5, h6⟩⟩

@[defn] protected theorem DP.isFineUltrafilter (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) :
    DP fun c => IsFineUltrafilter (f₁ c) (f₂ c) (f₃ c) := by
  simp only [isFineUltrafilter_iff]; prove_def

end Def

section Uniform

variable {f₁ f₂ f₃ f₄ f₅ : ∀ A : ZModel.{u}, (Fin n → A) → A}

@[defnu] protected theorem UP.isWitness (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) (h₄ : UT f₄) :
    UP fun A c => IsWitness (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) := by
  unfold IsWitness; prove_up

@[defnu] protected theorem UP.isWitnessP (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) (h₄ : UT f₄)
    (h₅ : UT f₅) : UP fun A c => IsWitnessP (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) (f₅ A c) := by
  unfold IsWitnessP; prove_up

@[defnu] protected theorem UP.isCard (h₁ : UT f₁) : UP fun A c => IsCard (f₁ A c) := by
  unfold IsCard IsOrd SetModel.IsTrans; prove_up

@[defnu] protected theorem UP.isExacting (h₁ : UT f₁) : UP fun A c => IsExacting (f₁ A c) := by
  unfold IsExacting; prove_up

@[defnu] protected theorem UP.isCoverExacting (h₁ : UT f₁) (h₂ : UT f₂) :
    UP fun A c => IsCoverExacting (f₁ A c) (f₂ A c) := by unfold IsCoverExacting; prove_up

@[defnu] protected theorem UP.isExactingRel (h₁ : UT f₁) (h₂ : UT f₂) :
    UP fun A c => IsExactingRel (f₁ A c) (f₂ A c) := by unfold IsExactingRel; prove_up

end Uniform

end CoverExacting
