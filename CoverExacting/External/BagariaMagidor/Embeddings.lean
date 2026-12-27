module

public import SetModel.Embeddings.CompleteUltrapower
public import SetModel.Embeddings.StronglyCompact

/-!
# Fine ultrafilters and elementary embeddings of the universe

* `IsFineUltrafilter.exists_isEmbedding`: a fine `ω₁`-complete ultrafilter `U` on `P_κ(X)` gives an
  elementary embedding `j : V → M`, the ultrapower embedding, and a set `s ∈ M` with `j[X] ⊆ s` and
  `|s|^M < j(κ)`, the class of the identity function. Fineness gives `j[X] ⊆ s`, and Łoś's theorem
  gives the bound on the size.
* `IsEmbedding.exists_isFineUltrafilter`: conversely, such `j` and `s` give the fine `ω₁`-complete
  ultrafilter of the sets `A ⊆ P_κ(l)` with `s ∩ j(l) ∈ j(A)`.

These are the standard arguments for strongly compact cardinals, which Bagaria and Magidor adapt to
`ω₁`-complete ultrafilters.

## References

* J. Bagaria, M. Magidor, *On ω₁-strongly compact cardinals*, J. Symbolic Logic 79 (2014),
  266–278.
* J. Bagaria, M. Magidor, *Group radicals and strongly compact cardinals*, Trans. Amer. Math.
  Soc. 366 (2014), 1857–1877.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace CoverExacting

universe u

variable {V : Type u} [L.Structure V] [IsZFC V]

theorem _root_.SetModel.IsFineUltrafilter.isCompleteUltrafilter {U κ X : V}
    (hU : IsFineUltrafilter U κ X) : IsCompleteUltrafilter U (Pk κ X) :=
  ⟨hU.1, hU.2, hU.3, hU.4, hU.5⟩

/-- The ultrapower embedding of a fine `ω₁`-complete ultrafilter on `P_κ(X)`
(`bagmag:ultrapower`). -/
theorem _root_.SetModel.IsFineUltrafilter.exists_isEmbedding {U κ X : V}
    (hU : IsFineUltrafilter U κ X) :
    ∃ (j : V → V) (M : V → Prop), IsEmbedding j M ∧
      ∃ s, M s ∧ (∀ x, x ∈ X → j x ∈ s) ∧ SizeLtIn M s (j κ) := by
  have hc := hU.isCompleteUltrafilter
  have hj := isEmbedding_ultrapower hc
  have := hj.isZFC
  have hid : IsFn (lam (Pk κ X) fun s => s) (Pk κ X) := isFn_lam _
  refine ⟨_, _, hj, cl U (Pk κ X) (lam (Pk κ X) fun s => s), ⟨_, hid, rfl⟩, fun x hx => ?_, ?_⟩
  · refine (cl_mem_cl_iff hc hid (isFn_constFn _ x)).2 (hc.ae_mono (hU.fine x hx) fun s hs h => ?_)
    rwa [app_constFn hs, app_lam hs]
  · refine (sizeLtIn_iff hj.trans ⟨_, _, hid, rfl⟩ ⟨_, _, isFn_constFn _ κ, rfl⟩).2 ?_
    refine (los_up hc (P := fun _ c => SizeLt (c 0) (c 1)) (by unfold SizeLt; prove_up)
      ![lam (Pk κ X) fun s => s, constFn (Pk κ X) κ] fun i => ?_).2 ?_
    · fin_cases i
      · exact hid
      · exact isFn_constFn _ _
    · refine hc.ae_of_forall (P := fun s => SizeLt (app (lam (Pk κ X) fun s => s) s)
        (app (constFn (Pk κ X) κ) s)) fun s hs => ?_
      rw [app_constFn hs, app_lam hs]
      exact (mem_Pk.1 hs).2

/-- The ultrafilter on `P_κ(l)` derived from an elementary embedding `j` of the universe and a cover
`s` of `j[l]` (`bagmag:derived`). -/
theorem _root_.SetModel.IsEmbedding.exists_isFineUltrafilter {j : V → V} {M : V → Prop}
    (hj : IsEmbedding j M) {κ l s : V} (hs : M s) (hsl : ∀ α, α ∈ l → j α ∈ s)
    (hsκ : SizeLtIn M s (j κ)) : ∃ U, IsFineUltrafilter U κ l := by
  have := hj.isZFC
  have hd : ∀ {m : ℕ} {f : (Fin m → V) → V}, DT f → DT fun c => j (f c) := hj.dt
  let e := classEmb hj.trans
  let a : classSub M := ⟨s, hs⟩ ∩ hj.toFun l
  have ha : (a : V) = s ∩ j l := e.map_inter _ _
  -- membership in the image of a subset of `P_κ(l)`
  have haP : (a : V) ∈ j (Pk κ l) := by
    have h1 := hj.ut_eq (f := fun _ c => Pk (c 0) (c 1)) (by unfold SetModel.Pk; prove_up) ![κ, l]
    have h2 : a ∈ Pk (hj.toFun κ) (hj.toFun l) := by
      refine mem_Pk.2 ⟨fun z hz => (mem_inter.1 hz).2, ?_⟩
      obtain ⟨β, hβ, h3⟩ := (sizeLtIn_iff hj.trans ⟨s, hs⟩ (hj.toFun κ)).1 hsκ
      exact ⟨β, hβ, .trans (leC_of_subset fun z hz => (mem_inter.1 hz).1) h3⟩
    exact coe_mem_coe.2 (h1 ▸ h2)
  have hU : ∀ A, A ∈ sep (power (Pk κ l)) (fun A => s ∩ j l ∈ j A) ↔
      A ⊆ Pk κ l ∧ (a : V) ∈ j A := fun A => by rw [mem_sep, mem_power, ha]
  refine ⟨sep (power (Pk κ l)) fun A => s ∩ j l ∈ j A, fun A hA => ((hU A).1 hA).1, fun h => ?_,
    fun A B hA hAB hB => (hU B).2 ⟨hB, hj.subset_iff.2 hAB _ ((hU A).1 hA).2⟩, fun A hA => ?_,
    fun f hf => (hU _).2 ⟨fun t ht => ((mem_sep).1 ht).1, ?_⟩,
    fun x hx => (hU _).2 ⟨fun t ht => ((mem_sep).1 ht).1, ?_⟩⟩
  · have h1 := ((hU ∅).1 h).2
    rw [hj.map_empty] at h1
    exact notMem_empty _ h1
  · by_cases h : (a : V) ∈ j A
    · exact .inl ((hU A).2 ⟨hA, h⟩)
    · refine .inr ((hU _).2 ⟨fun t ht => (mem_sdiff.1 ht).1, ?_⟩)
      rw [hj.map_sdiff]
      exact mem_sdiff.2 ⟨haP, h⟩
  · have h1 := hj.ut_eq (f := fun A c => sep (c 0) fun t : A =>
      ∀ k : A, k ∈ (omega : A) → t ∈ app (c 1) k) (by prove_up) ![Pk κ l, f]
    refine coe_mem_coe.2 (h1.subst (motive := fun y => a ∈ y)
      ((mem_sep (by prove_def)).2 ⟨coe_mem_coe.1 haP, fun k hk => ?_⟩))
    have h2 : (k : V) ∈ (omega : V) := by
      have := e.mem_iff.2 hk
      rwa [EndEmb.map_omega] at this
    have h3 := ((hU _).1 (hf.app_mem h2)).2
    rw [hj.map_app, hj.map_nat h2] at h3
    refine coe_mem_coe.1 ?_
    have h4 : ((app (hj.toFun f) k : classSub M) : V) = app (j f) k := e.map_app _ _
    exact h4 ▸ h3
  · have h1 := hj.ut_eq (f := fun A c => sep (c 0) fun t : A => c 1 ∈ t) (by prove_up) ![Pk κ l, x]
    refine coe_mem_coe.2 (h1.subst (motive := fun y => a ∈ y)
      ((mem_sep (by prove_def)).2 ⟨coe_mem_coe.1 haP, coe_mem_coe.1 ?_⟩))
    rw [ha]
    exact mem_inter.2 ⟨hsl x hx, hj.mem_iff.2 hx⟩

end CoverExacting
