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

section

variable {V : Type u} [L.Structure V] [IsZF V]

/-- `P` contains every subset `s` of `l` in `v` that is the image of some `α ∈ κ` under a function
in `v`. -/
def ContainsSmall (v P l κ : V) : Prop :=
  ∀ s, s ∈ v → ∀ α, α ∈ κ → ∀ f, f ∈ v → (∀ y, y ∈ s → y ∈ l) →
    (∀ y, y ∈ s → ∃ ξ, ξ ∈ α ∧ y = app f ξ) → s ∈ P

theorem D0.containsSmall : D0 fun (A : ZModel.{u}) (c : Fin 4 → A) =>
    ContainsSmall (c 0) (c 1) (c 2) (c 3) := by
  unfold ContainsSmall; prove_d0

theorem isTrans_Vs_of_any (α : V) : SetModel.IsTrans (Vs α) :=
  mem_induction (P := fun α => SetModel.IsTrans (Vs α)) (by prove_def) (fun α ih x hx z hz => by
    obtain ⟨β, hβ, h⟩ := mem_Vs'.1 hx
    exact mem_Vs'.2 ⟨β, hβ, ih β hβ z (h z hz)⟩) α

end

variable {V : Type u} [L.Structure V] [IsZFC V]

/-- An extendible cardinal is `ω₁`-strongly compact: if `j : V_{Λ + 1} → V_{j(Λ) + 1}` has critical
point `κ` and `l < Λ < j(κ)`, then the sets `A ⊆ P_κ(l)` with `j[l] ∈ j(A)` form a fine
`ω₁`-complete ultrafilter. -/
theorem _root_.SetModel.IsExtendible.isOmega1StronglyCompact {κ : V} (h : IsExtendible κ) :
    IsOmega1StronglyCompact κ := by
  obtain ⟨hreg, hω, hext⟩ := h
  have hκO := hreg.1.1
  refine ⟨hreg.isCard, fun l hl hκl => ?_⟩
  -- a limit ordinal `Λ > l`
  have hωl : omega ⊆ l := fun z hz => hκl z (hκO.trans hz hω)
  have hΛ : IsLim (cardSucc l) := (cardSucc_spec (leC_of_subset hωl)).1.1.1
  have hlΛ : l ∈ cardSucc l := mem_cardSucc_self hl.1 hωl
  generalize cardSucc l = Λ at hΛ hlΛ
  have hκΛ : κ ∈ Λ := hκO.mem_of_subset_of_mem hΛ.1 hκl hlΛ
  obtain ⟨j, hj, ⟨hfix, -⟩, hΛκ⟩ := hext Λ hΛ.1 hκΛ
  have hS := hj.setEmb
  have hM := isTrans_Vs hΛ.1.succ
  have hN := isTrans_Vs_of_any (succ (app j Λ))
  have hv : Vs Λ ∈ Vs (succ Λ) := Vs_mem_Vs_of_mem (mem_succ.2 (.inr rfl))
  have hsub : ∀ {x}, x ∈ Vs Λ → x ∈ Vs (succ Λ) := fun {x} hx => hM _ hv x hx
  have hordV : ∀ {α}, α ∈ Λ → α ∈ Vs Λ := fun hα => ord_mem_Vs hΛ hα
  have hlV := hordV hlΛ
  have hκV := hordV hκΛ
  have hωV := hordV (hΛ.1.trans hω hκΛ)
  have hmem : ∀ {x y}, x ∈ Vs Λ → y ∈ Vs (succ Λ) → (app j x ∈ app j y ↔ x ∈ y) :=
    fun hx hy => hS.mem_iff_mem hM hN (hsub hx) hy
  -- the set `P_κ(l)` and the image `s = j[l]`
  have hPV : Pk κ l ∈ Vs Λ :=
    mem_Vs_of_subset (fun s hs => mem_power.2 (mem_Pk.1 hs).1) (power_mem_Vs hΛ hlV)
  have hjκ : IsOrd (app j κ) := hS.isOrd hM hN (hsub hκV) hκO
  have hlκ : l ∈ app j κ := hjκ.trans hlΛ hΛκ
  have hs : ∀ z, z ∈ repl l (app j) ↔ ∃ ξ, ξ ∈ l ∧ z = app j ξ := fun z => mem_repl
  have hsl : repl l (app j) ⊆ app j l := fun z hz => by
    obtain ⟨ξ, hξ, rfl⟩ := (hs z).1 hz
    exact (hmem (hordV (hΛ.1.trans hξ hlΛ)) (hsub hlV)).2 hξ
  -- `j(V_Λ)` contains the subsets of its elements
  have hdown : ∀ x y, y ∈ app j (Vs Λ) → x ⊆ y → x ∈ app j (Vs Λ) := fun x y hy hxy =>
    (hS.all_d0_iff hM hN (P := fun A c x => ∀ y : A, y ∈ c 0 → (∀ z, z ∈ x → z ∈ y) → x ∈ c 0)
      (by prove_d0) ![Vs Λ] fun i => by fin_cases i; exact hv).2
      (fun x _ y hy hxy => mem_Vs_of_subset hxy hy) x
      (mem_Vs_of_subset hxy (hN _ (hS.func.app_mem hv) y hy)) y hy hxy
  have hsP : repl l (app j) ∈ app j (Pk κ l) := by
    have h1 : ContainsSmall (app j (Vs Λ)) (app j (Pk κ l)) (app j l) (app j κ) :=
      (hS.d0_iff hM hN D0.containsSmall ![Vs Λ, Pk κ l, l, κ] fun i => by
        fin_cases i <;> [exact hv; exact hsub hPV; exact hsub hlV; exact hsub hκV]).2
        fun s _ α hα f _ h2 h3 => mem_Pk.2 ⟨h2, α, hα, leC_of_surj (F := fun ξ => app f ξ)
          fun y hy => let ⟨ξ, hξ, h⟩ := h3 y hy; ⟨ξ, hξ, h.symm⟩⟩
    have h2 : ∀ a, a ∈ app j κ → ∀ b, b ∈ app j l → opair a b ∈ app j (prod κ l) :=
      (hS.d0_iff hM hN (P := fun A c => ∀ a : A, a ∈ c 0 → ∀ b : A, b ∈ c 1 → opair a b ∈ c 2)
        (by prove_d0)
        ![κ, l, prod κ l] fun i => by
          fin_cases i <;> [exact hsub hκV; exact hsub hlV; exact hsub (prod_mem_Vs hΛ hκV hlV)]).2
        fun a ha b hb => opair_mem_prod.2 ⟨ha, hb⟩
    refine h1 _ (hdown _ _ ((hmem hlV hv).2 hlV) hsl) l hlκ (lam l (app j))
      (hdown _ _ ((hmem (prod_mem_Vs hΛ hκV hlV) hv).2 (prod_mem_Vs hΛ hκV hlV)) fun z hz => ?_)
      hsl fun y hy => ?_
    · obtain ⟨ξ, hξ, rfl⟩ := (mem_lam).1 hz
      exact h2 _ (hjκ.trans hξ hlκ) _ (hsl _ ((hs _).2 ⟨ξ, hξ, rfl⟩))
    · obtain ⟨ξ, hξ, rfl⟩ := (hs y).1 hy
      exact ⟨ξ, hξ, (app_lam hξ).symm⟩
  -- the ultrafilter
  generalize repl l (app j) = s at hs hsl hsP
  have hU : ∀ A, A ∈ sep (power (Pk κ l)) (fun A => s ∈ app j A) ↔ A ⊆ Pk κ l ∧ s ∈ app j A :=
    fun A => by rw [mem_sep, mem_power]
  have hAV : ∀ {A}, A ⊆ Pk κ l → A ∈ Vs (succ Λ) := fun hA => hsub (mem_Vs_of_subset hA hPV)
  refine ⟨sep (power (Pk κ l)) fun A => s ∈ app j A, fun A hA => ((hU A).1 hA).1, fun h => ?_,
    fun A B hA hAB hB => (hU B).2 ⟨hB, hS.subset hM hN (hAV ((hU A).1 hA).1) (hAV hB) hAB _
      ((hU A).1 hA).2⟩, fun A hA => ?_,
    fun f hf => (hU _).2 ⟨fun t ht => ((mem_sep).1 ht).1, ?_⟩,
    fun x hx => (hU _).2 ⟨fun t ht => ((mem_sep).1 ht).1, ?_⟩⟩
  · have h1 := ((hU ∅).1 h).2
    rw [hS.empty hM hN (hAV ((hU ∅).1 h).1)] at h1
    exact notMem_empty _ h1
  · have hA' : Pk κ l \ A ⊆ Pk κ l := fun z hz => (mem_sdiff.1 hz).1
    exact ((hS.d0_iff hM hN (P := fun A c => ∀ x : A, x ∈ c 0 → x ∈ c 1 ∨ x ∈ c 2) (by prove_d0)
      ![Pk κ l, A, Pk κ l \ A] fun i => by
        fin_cases i <;> [exact hsub hPV; exact hAV hA; exact hAV hA']).2
      (fun x hx => (em (x ∈ A)).imp id fun h => mem_sdiff.2 ⟨hx, h⟩) s hsP).imp
        (fun h => (hU A).2 ⟨hA, h⟩) fun h => (hU _).2 ⟨hA', h⟩
  · have hfV : f ∈ Vs (succ Λ) := hsub (mem_Vs_of_subset (y := prod omega (power (Pk κ l)))
      (fun z hz => by
        obtain ⟨k, A, hk, hA, rfl⟩ := mem_prod.1 (hf.1 z hz)
        exact opair_mem_prod.2 ⟨hk, mem_power.2 ((hU A).1 hA).1⟩)
      (prod_mem_Vs hΛ hωV (power_mem_Vs hΛ hPV)))
    have hBm : ∀ x, x ∈ Pk κ l → (∀ k, k ∈ (omega : V) → x ∈ app f k) →
        x ∈ sep (Pk κ l) fun s => ∀ k, k ∈ (omega : V) → s ∈ app f k :=
      fun x hx h => (mem_sep).2 ⟨hx, h⟩
    have hB : sep (Pk κ l) (fun s => ∀ k, k ∈ (omega : V) → s ∈ app f k) ∈ Vs (succ Λ) :=
      hAV fun t ht => ((mem_sep).1 ht).1
    refine (hS.d0_iff hM hN (P := fun A c => ∀ x : A, x ∈ c 0 →
      (∀ k : A, k ∈ c 3 → x ∈ app (c 1) k) → x ∈ c 2) (by prove_d0)
      ![Pk κ l, f, sep (Pk κ l) fun s => ∀ k, k ∈ (omega : V) → s ∈ app f k, omega] fun i => by
        fin_cases i <;> [exact hsub hPV; exact hfV; exact hB; exact hsub hωV]).2 hBm s hsP
          fun k hk => ?_
    change k ∈ app j omega at hk
    rw [hS.omega hM hN (hsub hωV)] at hk
    have h1 := (hU _).1 (hf.app_mem hk)
    have h2 := h1.2
    rw [hS.app hM hN hfV (hsub (hordV (hΛ.1.trans (hκO.trans hk hω) hκΛ))) (hAV h1.1),
      hfix k (hκO.trans hk hω)] at h2
    exact h2
  · have hBm : ∀ y, y ∈ Pk κ l → x ∈ y → y ∈ sep (Pk κ l) fun s => x ∈ s :=
      fun y hy h => (mem_sep).2 ⟨hy, h⟩
    have hB : sep (Pk κ l) (fun s => x ∈ s) ∈ Vs (succ Λ) := hAV fun t ht => ((mem_sep).1 ht).1
    refine (hS.d0_iff hM hN (P := fun A c => ∀ y : A, y ∈ c 0 → c 1 ∈ y → y ∈ c 2) (by prove_d0)
      ![Pk κ l, x, sep (Pk κ l) fun s => x ∈ s] fun i => by
        fin_cases i <;> [exact hsub hPV; exact hsub (hordV (hΛ.1.trans hx hlΛ));
          exact hB]).2 hBm s hsP ?_
    exact (hs _).2 ⟨x, hx, rfl⟩

/-- **Theorem 1.1** (`thm:GoldbergMain`, Blue and Goldberg). If `κ` is an extendible cardinal, then
no cardinal `l > κ` is `γ`-cover exacting for some cardinal `γ`.

The paper quotes this theorem from Goldberg's note. The proof here is from the main theorem of the
paper: an extendible cardinal is `ω₁`-strongly compact (`IsExtendible.isOmega1StronglyCompact`). -/
theorem theorem1_1 {κ l γ : V} (hκ : IsExtendible κ) (hl : κ ∈ l) (hγ : IsCard γ) :
    ¬ IsCoverExacting γ l := theorem3_2_second hκ.isOmega1StronglyCompact hl hγ

/-- **The main theorem** (`thm: answertoGoldberg`). If `κ` is an `ω₁`-strongly compact cardinal,
then no cardinal `l > κ` is `γ`-cover exacting for some cardinal `γ`. -/
theorem main_theorem {κ l γ : V} (hκ : IsOmega1StronglyCompact κ) (hl : κ ∈ l) (hγ : IsCard γ) :
    ¬ IsCoverExacting γ l := theorem3_2_second hκ hl hγ

/-- **The answer to Goldberg's question** (`question:Goldberg`). There is no `γ`-cover exacting
cardinal above a strongly compact cardinal. -/
theorem answer_to_question {κ l γ : V} (hκ : IsStronglyCompact κ) (hl : κ ∈ l) (hγ : IsCard γ) :
    ¬ IsCoverExacting γ l := main_theorem hκ.isOmega1StronglyCompact hl hγ

end CoverExacting
