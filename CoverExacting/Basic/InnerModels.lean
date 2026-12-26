module

public import CoverExacting.Basic.Cofinality
public import SetModel.OrdinalDefinability.HOD

/-!
# Cardinal notions of an inner model, and elementary embeddings of the universe

For a class `N` that contains all ordinals, the notions of a regular cardinal, of a successor
cardinal and of the size of a set are relativized to `N` by restricting the functions in their
definitions to elements of `N`. The bridges `isRegIn_iff`, `isCardIn_iff` and `sizeLtIn_iff` show
that, for a transitive class that is a model of ZF, this is their truth in the structure `(N, ∈)`.

* `IsRegIn N κ`, `IsCardIn N κ`, `SizeLtIn N x κ`, `cardSuccIn N x`, `IsSuccCardIn N κ`.
* `HasCoverProperty N κ α`: the pair `(N, V)` has the `(ω₁, κ)`-cover property at `α`.
* `IsEmbedding j M`: `j` is an elementary embedding of the universe in the transitive class `M`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace CoverExacting

universe u

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

/-- `κ` is an infinite regular cardinal in the class `N`. -/
def IsRegIn (N : V → Prop) (κ : V) : Prop :=
  IsLim κ ∧ ∀ α, α ∈ κ → ∀ f, N f → IsFunc f α κ → ∃ β, β ∈ κ ∧ ∀ ξ, ξ ∈ α → app f ξ ∈ β

/-- `κ` is a cardinal in the class `N`. -/
def IsCardIn (N : V → Prop) (κ : V) : Prop :=
  IsOrd κ ∧ ∀ α, α ∈ κ → ¬ ∃ f, N f ∧ IsInj f κ α

/-- The set `x` has size less than `κ` in the class `N`. -/
def SizeLtIn (N : V → Prop) (x κ : V) : Prop := ∃ α, α ∈ κ ∧ ∃ f, N f ∧ IsInj f x α

/-- The least ordinal that does not inject into `x` by an element of the class `N`. For an infinite
cardinal `κ` of `N` this is `κ⁺` in the sense of `N`. -/
noncomputable def cardSuccIn (N : V → Prop) (x : V) : V := lst fun μ => ¬ ∃ f, N f ∧ IsInj f μ x

/-- `κ` is a successor cardinal in the class `N`. -/
def IsSuccCardIn (N : V → Prop) (κ : V) : Prop := ∃ μ, IsCardIn N μ ∧ κ = cardSuccIn N μ

/-- The pair `(N, V)` has the **`(ω₁, κ)`-cover property at `α`**: every countable subset of `α` is
covered by a subset of `α` that belongs to `N` and has size less than `κ` in `N`. -/
def HasCoverProperty (N : V → Prop) (κ α : V) : Prop :=
  ∀ σ, σ ⊆ α → σ ≼ᶜ omega → ∃ τ, N τ ∧ τ ⊆ α ∧ σ ⊆ τ ∧ SizeLtIn N τ κ

/-- The function `j` is an elementary embedding of the universe in the transitive class `M`. The
function and the class are definable with parameters, and the elementarity is that of each formula
of the language of set theory. -/
structure IsEmbedding (j : V → V) (M : V → Prop) : Prop where
  def_j : DT fun c : Fin 1 → V => j (c 0)
  def_M : DP fun c : Fin 1 → V => M (c 0)
  trans : ∀ x y, M x → y ∈ x → M y
  mem : ∀ x, M (j x)
  elem : ∀ {n : ℕ} (φ : L.BoundedFormula Empty n) (c : Fin n → V),
    RC M φ (fun i => j (c i)) ↔ φ.Realize Empty.elim c

/-- The set `x` belongs to `HOD_{y}` in the sense of the class `M`. -/
def HODIn (M : V → Prop) [IsZF (classSub M)] (y x : V) : Prop :=
  ∃ (hy : M y) (hx : M x), HD (⟨y, hy⟩ : classSub M) ⟨x, hx⟩

/-- `S` is stationary in `δ` in the sense of the class `M`: it meets every closed unbounded subset of
`δ` that belongs to `M`. -/
def IsStationaryIn (M : V → Prop) (S δ : V) : Prop :=
  ∀ C, M C → IsClub C δ → ∃ α, α ∈ S ∧ α ∈ C

section Bridges

variable {N : V → Prop} [IsZF (classSub N)] (htr : ∀ x y, N x → y ∈ x → N y)

include htr

/-- Regularity in `N` is regularity in the structure `(N, ∈)`. -/
theorem isRegIn_iff (κ : classSub N) : IsRegIn N (κ : V) ↔ IsReg κ := by
  let e := classEmb htr
  have he : ∀ x : classSub N, e x = (x : V) := classEmb_apply htr
  unfold IsRegIn IsReg
  rw [← he κ, e.isLim_iff]
  refine and_congr_right fun _ => ⟨fun h α hα f hf => ?_, fun h α hα f hN hf => ?_⟩
  · obtain ⟨β, hβ, h1⟩ := h (e α) (e.mem_iff.2 hα) (e f) f.property (e.isFunc_iff.2 hf)
    obtain ⟨β, hβ', rfl⟩ := e.mem_map.1 hβ
    exact ⟨β, hβ', fun ξ hξ => by simpa using e.mem_iff.1 (by
      have := h1 (e ξ) (e.mem_iff.2 hξ); rwa [← e.map_app] at this)⟩
  · obtain ⟨α, hα', rfl⟩ := e.mem_map.1 hα
    obtain ⟨β, hβ, h1⟩ := h α hα' ⟨f, hN⟩ (e.isFunc_iff.1 (by rwa [he]))
    refine ⟨e β, e.mem_iff.2 hβ, e.forall_mem.2 fun ξ hξ => ?_⟩
    have := e.mem_iff.2 (h1 ξ hξ)
    rwa [e.map_app, he ⟨f, hN⟩] at this

/-- Being a cardinal in `N` is being a cardinal in the structure `(N, ∈)`. -/
theorem isCardIn_iff (κ : classSub N) : IsCardIn N (κ : V) ↔ IsCard κ := by
  let e := classEmb htr
  have he : ∀ x : classSub N, e x = (x : V) := classEmb_apply htr
  unfold IsCardIn IsCard LeC
  rw [← he κ, e.isOrd_iff]
  refine and_congr_right fun _ => ⟨fun h α hα ⟨f, hf⟩ => ?_, fun h α hα ⟨f, hN, hf⟩ => ?_⟩
  · exact h (e α) (e.mem_iff.2 hα) ⟨e f, f.property, e.isInj_iff.2 hf⟩
  · obtain ⟨α, hα', rfl⟩ := e.mem_map.1 hα
    exact h α hα' ⟨⟨f, hN⟩, e.isInj_iff.1 (by rwa [he])⟩

/-- Size in `N` is size in the structure `(N, ∈)`. -/
theorem sizeLtIn_iff (x κ : classSub N) : SizeLtIn N (x : V) (κ : V) ↔ SizeLt x κ := by
  let e := classEmb htr
  have he : ∀ x : classSub N, e x = (x : V) := classEmb_apply htr
  unfold SizeLtIn SizeLt LeC
  rw [← he κ, ← he x]
  constructor
  · rintro ⟨α, hα, f, hN, hf⟩
    obtain ⟨α, hα', rfl⟩ := e.mem_map.1 hα
    exact ⟨α, hα', ⟨f, hN⟩, e.isInj_iff.1 (by rwa [he])⟩
  · rintro ⟨α, hα, f, hf⟩
    exact ⟨e α, e.mem_iff.2 hα, e f, f.property, e.isInj_iff.2 hf⟩

end Bridges

end CoverExacting
