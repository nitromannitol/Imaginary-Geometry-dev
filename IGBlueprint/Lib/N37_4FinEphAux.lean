import IGBlueprint.Lib.N37_4FinTipEnd
import IGBlueprint.Lib.N53_4FinOwn
import IGBlueprint.Lib.N28_2P2bRide
import IGBlueprint.Lib.N4_1ChainGeo

/-!
# Node 37.4, `EndPath`: clocks and caps

`inv_cont`: a function is continuous if a strictly increasing function of it is. `dns`: the times at which the fresh part of a chord is in the open
half-plane are dense. `off_arc`: the open cap with its open base is off the edge. `view_cont`: a view is continuous along a chord up to the edge of a cap.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N37_4Fin.Eph

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N27_1Fin (kcap kcap_region kcap_mono capW_valid)
open IGBlueprint.Lib.StrongMarkov (GoodSt)
open IGBlueprint.Lib.N53_4Fin (Pst)

local notation "I" => unitInterval

/-- A function is continuous if a strictly increasing function of it is. -/
theorem inv_cont {A f : ℝ → ℝ} {p q : ℝ} {X : Set ℝ} (hA : StrictMonoOn A (Icc p q)) (hf : MapsTo f X (Icc p q))
    (h : ContinuousOn (fun x => A (f x)) X) : ContinuousOn f X := fun x hx => by
  have hev : ∀ᶠ y in 𝓝[X] x, y ∈ X := self_mem_nhdsWithin
  refine tendsto_order.2 ⟨fun c hc => ?_, fun c hc => ?_⟩
  · by_cases hc' : p ≤ c
    · have hcm : c ∈ Icc p q := ⟨hc', hc.le.trans (hf hx).2⟩
      filter_upwards [hev, (tendsto_order.1 (h x hx)).1 _ (hA hcm (hf hx) hc)] with y h1 h2 using (hA.lt_iff_lt hcm (hf h1)).1 h2
    · filter_upwards [hev] with y h1 using (not_le.1 hc').trans_le (hf h1).1
  · by_cases hc' : c ≤ q
    · have hcm : c ∈ Icc p q := ⟨(hf hx).1.trans hc.le, hc'⟩
      filter_upwards [hev, (tendsto_order.1 (h x hx)).2 _ (hA (hf hx) hcm hc)] with y h1 h2 using (hA.lt_iff_lt (hf h1) hcm).1 h2
    · filter_upwards [hev] with y h1 using (hf h1).2.trans_lt (not_le.1 hc')

theorem kc_valid {h a : ℝ} (hh : 0 < h) (ha : 0 < a) : (kc h a).valid := capW_valid (kcap_region hh ha)

/-- The open cap with its open base is off the edge. -/
theorem off_arc {h a : ℝ} (hh : 0 < h) (ha : 0 < a) {z : ℂ} (hz : z ∈ kcap h a ∪ Complex.ofReal '' Ioo (-a) a) : pt z ∉ (kc h a).edge.trace := by
  have hv := kc_valid hh ha
  rcases hz with hz | ⟨x, hx, rfl⟩
  · refine (N4_1Chain.inside_sub hv ?_).2
    show pt z ∈ onSphere (N27_1Fin.capW (-a) a (N27_1Fin.karc h a) (kcap h a)).inside
    rw [(kcap_region hh ha).onS]
    exact ⟨z, hz, rfl⟩
  · intro h1
    rcases N4_1Chain.real_edge hv h1 with h2 | h2
    · exact hx.1.ne' h2
    · exact hx.2.ne h2

theorem kcap_lt {h a b : ℝ} (hh : 0 < h) (ha : 0 < a) (hab : a < b) {z : ℂ} (hz : z ∈ kcap h a) : z ∈ kcap h b := by
  rcases kcap_mono hh le_rfl ha hab (subset_closure hz) with h1 | ⟨x, -, rfl⟩
  · exact h1
  · have h2 : (0:ℝ) < ((x : ℝ) : ℂ).im := hz.1
    simp at h2

/-- **The times in the open half-plane are dense.** `g` is the clock of the fresh part of a chord, `θ` a clock on it. -/
theorem dns {a : Stage} (ha : a ∈ GoodSt) {t : ℝ≥0} (ht : 0 < t) {d : Curve} (hd : d.trace ⊆ closure half) {Φ : ℝ≥0 → ℝ} (C : N53_4Fin.Clk a.path a Φ)
    {G : ℝ → ℝ} {θ : ℝ → ℝ} {S : ℝ} (hS : 0 < S) (hGc : ContinuousOn G (Icc 0 S)) (hGm : StrictMonoOn G (Icc 0 S)) (hG0 : Φ t ≤ G 0) (hG1 : G S ≤ 1)
    (hθ : ∀ x ∈ Icc 0 S, θ x ∈ I) (hr : ∀ x ∈ Icc 0 S, a.path.run (G x) = a.zipChart t (d.run (θ x))) :
    Icc 0 S ⊆ closure {x ∈ Icc 0 S | d.run (θ x) ∈ half} := by
  have h1 : Ioo 0 S ⊆ closure {x ∈ Icc 0 S | d.run (θ x) ∈ half} := fun x hx => by
    rw [Metric.mem_closure_iff]
    intro ε hε
    set y := min (x + ε / 2) S with hy
    have hxy : x < y := lt_min (by linarith) hx.2
    have hxm : x ∈ Icc 0 S := ⟨hx.1.le, hx.2.le⟩
    have hym : y ∈ Icc 0 S := ⟨hx.1.le.trans hxy.le, min_le_right _ _⟩
    have h0m : (0:ℝ) ∈ Icc 0 S := ⟨le_rfl, hS.le⟩
    have hΦ0 : 0 ≤ Φ t := by rw [← C.zero]; exact C.mono.monotone zero_le
    have hGx : Φ t ≤ G x := hG0.trans (hGm.monotoneOn h0m hxm hx.1.le)
    obtain ⟨v, hv, h2, h3⟩ := C.grow ha (hΦ0.trans hGx) (hGm hxm hym hxy) ((hGm.monotoneOn hym ⟨hS.le, le_rfl⟩ hym.2).trans hG1)
    have hs : Icc x y ⊆ Icc 0 S := Icc_subset_Icc hxm.1 hym.2
    obtain ⟨z, hz, rfl⟩ := intermediate_value_Icc hxy.le (hGc.mono hs) ⟨hv.1.le, hv.2.le⟩
    refine ⟨z, ⟨hs hz, ?_⟩, ?_⟩
    · have hcl := hd ⟨θ z, hθ z (hs hz), rfl⟩
      rw [hr z (hs hz)] at h2 h3
      have h4 : a.zipChart t (d.run (θ z)) ∉ pt '' (a.η '' Icc 0 t) := fun h => h3 (by
        rw [← C.past] at h
        obtain ⟨u, hu, he⟩ := h
        exact ⟨u, ⟨hu.1, hu.2.trans hGx⟩, he⟩)
      rcases N1_1.mem_cl_cases hcl with h | ⟨w, -, h⟩
      · rw [h, (N8_2Fin.zip_facts ha ht).2.2] at h2
        obtain ⟨u, -, hu⟩ := h2
        exact absurd hu (OnePoint.coe_ne_infty _)
      · rw [h] at h2 h4 hcl ⊢
        exact ⟨w, N53_4Fin.inner ha ht hcl ⟨h2, h4⟩, rfl⟩
    · rw [dist_comm, Real.dist_eq, abs_of_nonneg (by linarith [hz.1])]
      linarith [hz.2, min_le_left (x + ε / 2) S]
  calc Icc 0 S = closure (Ioo 0 S) := (closure_Ioo hS.ne).symm
    _ ⊆ _ := closure_minimal h1 isClosed_closure

/-- **A view is continuous along a chord up to the edge of a cap over the interval.** -/
theorem view_cont {v : SlitView} {W : Window} (hv : v.valid W) {A : Cap} (hA : A.valid) (hI : A.flat ⊆ v.I) {b : Curve} (hb : halfChord b) :
    ContinuousOn (fun x => v.f (b.run x)) (Icc 0 (b.firstTime A.edge.trace)) := by
  have hS := N4_1.firstTime_mem b A.edge.trace
  refine hv.2.2.2.2.2.1.comp (N17_2Window.continuous_run b).continuousOn fun x hx => ?_
  have h1 : b.run x ∈ closure half := hb.2.2 ⟨x, ⟨hx.1, hx.2.trans hS.2⟩, rfl⟩
  have h2 := N37_3.run_mem_closure hA hb.1 hb.2.2 hx.1 hx.2
  rcases N1_1.mem_cl_cases h1 with h | ⟨w, hw, h⟩
  · rw [h] at h2; exact absurd h2 hA.2.2.2.2.2.2.2
  · rw [h] at h2 ⊢
    rcases (show 0 ≤ w.im from hw).eq_or_lt with h3 | h3
    · have h4 : w = ((w.re : ℝ) : ℂ) := Complex.ext rfl (by simpa using h3.symm)
      rw [h4] at h2 ⊢
      exact Or.inr ⟨w.re, hI ((N4_1Chain.mem_clos_iff hA).1 h2), rfl⟩
    · exact Or.inl ⟨w, h3, rfl⟩

end IGBlueprint.Lib.N37_4Fin.Eph
