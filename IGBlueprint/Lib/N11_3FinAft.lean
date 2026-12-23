import IGBlueprint.Lib.N11_3FinArr
import IGBlueprint.Lib.N18_1FinChrFacts
import IGBlueprint.Lib.N11_1RepConvWord
import IGBlueprint.Lib.N10_6FinHit
import IGBlueprint.Lib.N15_4FinTail
import IGBlueprint.Lib.N15_3Hit

/-! # Node 11.3: the chord data after a finite part of the path

The word of `d.after a t` is the reworded word, it has the same number of marks and bounded partial sums, and its chart is
again a chart onto a region in the half-plane. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N11_3Fin

open IGBlueprint IGBlueprint.Lib.StrongMarkov InteractingSLE.MartChar.RealFlow

variable {d : ChordData} {a : Stage} {t : ℝ≥0} {w : Word} {B : ℝ} {N : ℕ}

theorem image_right (ha : a ∈ GoodSt) {x : ℝ} (hx : 0 ≤ x) (t : ℝ≥0) :
    a.imageOf .right x t = rightImg (fun r : ℝ => a.W r.toNNReal) x t := by
  have h : InteractingSLE.IsRightForceImage a.W x (a.imageOf .right x) :=
    Classical.epsilon_spec (InteractingSLE.Certify2426.existsUnique_isRightForceImage ha.2.2.1.1 ha.2.2.2 hx).exists
  exact (InteractingSLE.Certify2426.isRightForceImage_iff.1 h).2.2.2 t

theorem image_left (ha : a ∈ GoodSt) {x : ℝ} (hx : x ≤ 0) (t : ℝ≥0) :
    a.imageOf .left x t = -rightImg (fun r : ℝ => -a.W r.toNNReal) (-x) t := by
  have h : InteractingSLE.IsLeftForceImage a.W x (a.imageOf .left x) :=
    Classical.epsilon_spec (InteractingSLE.Certify2426.existsUnique_isLeftForceImage ha.2.2.1.1 ha.2.2.2 hx).exists
  exact (InteractingSLE.Certify2426.isLeftForceImage_iff.1 h).2.2.2 t

theorem map_ofFn {α β : Type} (l : List α) (f : α → β) : l.map f = List.ofFn fun i : Fin l.length => f (l.get i) := by
  conv_lhs => rw [← List.ofFn_get l, List.map_ofFn]
  rfl

/-- **The word after a part of the path.** -/
theorem after_word (ho : d.w.ordered) (ha : a ∈ GoodSt) (hm : a ∈ wordM d.w) (t : ℝ≥0) :
    (d.after a t).w = a.reword d.w t := by
  obtain ⟨h1, h2⟩ := N18_1Fin.img_of_wordM ha hm t
  have e1 : (d.w.left.map fun p => (a.imageOf .left p.1 t - a.W t, p.2)) =
      List.ofFn fun i => (a.toDrive.left d.w i t - a.W t, d.w.ρL i) := by
    rw [map_ofFn]
    refine congrArg List.ofFn (funext fun i => ?_)
    rw [h1 i]
    exact Prod.ext (congrArg (· - a.W t) (image_left ha (ho.2.1 i) t)) rfl
  have e2 : (d.w.right.map fun p => (a.imageOf .right p.1 t - a.W t, p.2)) =
      List.ofFn fun i => (a.toDrive.right d.w i t - a.W t, d.w.ρR i) := by
    rw [map_ofFn]
    refine congrArg List.ofFn (funext fun i => ?_)
    rw [h2 i]
    exact Prod.ext (congrArg (· - a.W t) (image_right ha (ho.2.2.2 i) t)) rfl
  exact congrArg₂ Word.mk e1 e2

theorem after_lengths (ho : d.w.ordered) (hb : d.bounded N B) (ha : a ∈ GoodSt) (hm : a ∈ wordM d.w) (t : ℝ≥0) :
    (d.after a t).bounded N B := by
  have hc : Continuous fun r : ℝ => a.W r.toNNReal := ha.2.2.1.1.comp continuous_real_toNNReal
  have hWt : a.W (t : ℝ).toNNReal = a.W t := by rw [Real.toNNReal_coe]
  obtain ⟨h1, h2⟩ := N18_1Fin.img_of_wordM ha hm t
  intro s
  refine ⟨?_, fun r hr => ?_⟩
  · cases s
    · exact (List.length_map _).trans_le (hb .left).1
    · exact (List.length_map _).trans_le (hb .right).1
  rw [after_word ho ha hm]
  cases s
  · rw [IGBlueprint.Lib.N15_3H.cum_reword_left, ← Finset.sum_filter]
    refine N11_1Rep.sum_seg (x := fun i => -d.w.xL i) _ (fun i hi j hij => ?_) (fun i => neg_nonneg.2 (ho.2.1 i)) fun r hr => ?_
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      have g1 : rightImg (fun r : ℝ => -a.W r.toNNReal) (-d.w.xL j) t ≤
          rightImg (fun r : ℝ => -a.W r.toNNReal) (-d.w.xL i) t := rightImg_mono_index hc.neg t.coe_nonneg hij
      have g2 : -a.W (t : ℝ).toNNReal ≤ rightImg (fun r : ℝ => -a.W r.toNNReal) (-d.w.xL j) t :=
        le_rightImg hc.neg (-d.w.xL j) t.coe_nonneg
      rw [h1] at hi ⊢
      rw [hWt] at g2
      rw [abs_le] at hi ⊢
      constructor <;> linarith [hi.1, hi.2]
    · simp only [abs_neg]
      exact (hb .left).2 r hr
  · have e : (a.reword d.w t).cum .right r = ∑ i : Fin d.w.right.length,
        if |a.toDrive.right d.w i t - a.W t| ≤ r then d.w.ρR i else 0 := by
      show (∑ i : Fin (a.reword d.w t).right.length,
          if |(a.reword d.w t).xR i| ≤ r then (a.reword d.w t).ρR i else 0) = _
      simp_rw [N15_1M.xR_rw, N15_1M.ρR_rw]
      exact Fin.sum_congr' (fun i => if |a.toDrive.right d.w i t - a.W t| ≤ r then d.w.ρR i else 0) N15_1M.length_right_rw
    rw [e, ← Finset.sum_filter]
    refine N11_1Rep.sum_seg (x := d.w.xR) _ (fun i hi j hij => ?_) ho.2.2.2 fun r hr => (hb .right).2 r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    have g1 : rightImg (fun r : ℝ => a.W r.toNNReal) (d.w.xR j) t ≤
        rightImg (fun r : ℝ => a.W r.toNNReal) (d.w.xR i) t := rightImg_mono_index hc t.coe_nonneg hij
    have g2 : a.W (t : ℝ).toNNReal ≤ rightImg (fun r : ℝ => a.W r.toNNReal) (d.w.xR j) t :=
      le_rightImg hc (d.w.xR j) t.coe_nonneg
    rw [h2] at hi ⊢
    rw [hWt] at g2
    rw [abs_le] at hi ⊢
    constructor <;> linarith [hi.1, hi.2]

/-! ### The chart -/

theorem pt_value {p : Sph} (h : p ∈ half) : pt (value p) = p := by
  obtain ⟨z, -, rfl⟩ := h; rfl

/-- A chart into the half-plane maps open sets to open sets. -/
theorem open_img {f : SphereMap} {V : Region} (hf : IsUniformization f half V) (hV : V ⊆ half) {S : Region}
    (hS : IsOpen S) (hSh : S ⊆ half) : IsOpen (f '' S) := by
  have hv : ∀ z : ℂ, 0 < z.im → f (pt z) = pt (localCoord f z) := fun z hz =>
    (pt_value (hV (hf.2.2.1.mapsTo (mem_image_of_mem _ hz)))).symm
  have hd : DifferentiableOn ℂ (localCoord f) QuantumZipper.H := fun z hz =>
    (hf.2.2.2.2 z (mem_image_of_mem _ hz) (by rw [hv z hz]; exact OnePoint.coe_ne_infty _)).differentiableWithinAt
  have hpre : IsPreconnected QuantumZipper.H := (convex_halfSpace_im_gt 0).isPreconnected
  rcases (hd.analyticOnNhd N1_1.isOpen_H).is_constant_or_isOpen hpre with ⟨w, hw⟩ | hopen
  · exfalso
    have h1 : (Complex.I : ℂ) ∈ QuantumZipper.H := by show (0 : ℝ) < Complex.I.im; simp
    have h2 : (2 * Complex.I : ℂ) ∈ QuantumZipper.H := by show (0 : ℝ) < (2 * Complex.I).im; simp
    have h3 : f (pt Complex.I) = f (pt (2 * Complex.I)) := by rw [hv _ h1, hv _ h2, hw _ h1, hw _ h2]
    have h4 := congrArg Complex.im (OnePoint.coe_injective (hf.2.2.1.injOn (mem_image_of_mem _ h1) (mem_image_of_mem _ h2) h3))
    simp at h4
  · have himg : f '' S = pt '' (localCoord f '' (pt ⁻¹' S)) := by
      ext p
      constructor
      · rintro ⟨q, hq, rfl⟩
        obtain ⟨z, hz, rfl⟩ := hSh hq
        exact ⟨localCoord f z, ⟨z, hq, rfl⟩, (hv z hz).symm⟩
      · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
        exact ⟨pt z, hz, hv z (N17_2Chart.mem_half.1 (hSh hz))⟩
    rw [himg]
    exact OnePoint.isOpenMap_coe _ (hopen _ (fun z hz => N17_2Chart.mem_half.1 (hSh hz)) (hS.preimage OnePoint.continuous_coe))

theorem zip_maps (ha : a ∈ GoodSt) (ht : 0 < t) : MapsTo (a.zipChart t) (closure half) (closure half) ∧
    ContinuousOn (a.zipChart t) (closure half) := by
  obtain ⟨U, ⟨z, -, rfl⟩, hc⟩ := zipChart_chord ha.2.2.1 ha.2.2.2 ha.1 ha.2.1 ht
  have hU : connectedComponentIn (half \ (a.segment t).trace) z ⊆ half := (connectedComponentIn_subset _ _).trans sdiff_subset
  refine ⟨?_, hc.1.2⟩
  have h1 : MapsTo (a.zipChart t) half (closure half) := fun p hp => subset_closure (hU (hc.1.1.2.2.1.mapsTo hp))
  have h2 := h1.closure_of_continuousOn hc.1.2
  rwa [closure_closure] at h2

/-- **The data after a part of the path are again good.** -/
theorem after_good (hd : d.good) (ha : a ∈ GoodSt) (ht : 0 < t) (hr : (d.after a t).w.ready) : (d.after a t).good := by
  obtain ⟨U, ⟨z, -, rfl⟩, hc⟩ := zipChart_chord ha.2.2.1 ha.2.2.2 ha.1 ha.2.1 ht
  set U := connectedComponentIn (half \ (a.segment t).trace) z with hUd
  have hU : U ⊆ half := (connectedComponentIn_subset _ _).trans sdiff_subset
  obtain ⟨m1, m2⟩ := zip_maps ha ht
  have hf := hd.2.1.1
  have hg := hc.1.1
  have hreg : (d.f ∘ a.zipChart t) '' half = d.f '' U := by rw [image_comp, hg.2.2.1.image_eq]
  have hsub : d.f '' U ⊆ d.region := image_mono hU
  have hgv : ∀ w : ℂ, 0 < w.im → a.zipChart t (pt w) = pt (localCoord (a.zipChart t) w) := fun w hw =>
    (pt_value (hU (hg.2.2.1.mapsTo (mem_image_of_mem _ hw)))).symm
  refine ⟨hr, ⟨⟨hg.1, ?_, ?_, ?_, ?_⟩, hd.2.1.2.comp m2 m1⟩, ?_⟩
  · show IsRegion ((d.f ∘ a.zipChart t) '' half)
    rw [hreg]
    exact ⟨open_img hf hd.2.2 hg.2.1.1 hU, hg.2.1.2.image _ (hf.2.2.2.1.mono hU)⟩
  · show BijOn (d.f ∘ a.zipChart t) half ((d.f ∘ a.zipChart t) '' half)
    rw [hreg]
    exact (hf.2.2.1.injOn.mono hU).bijOn_image.comp hg.2.2.1
  · exact hf.2.2.2.1.comp hg.2.2.2.1 fun p hp => hU (hg.2.2.1.mapsTo hp)
  · intro w hw _
    have hw' : 0 < w.im := N17_2Chart.mem_half.1 hw
    have h1 : pt (localCoord (a.zipChart t) w) ∈ half := by rw [← hgv w hw']; exact hU (hg.2.2.1.mapsTo hw)
    have hGd := hg.2.2.2.2 w hw (by rw [hgv w hw']; exact OnePoint.coe_ne_infty _)
    have hFd := hf.2.2.2.2 _ h1 (by
      obtain ⟨v, -, e⟩ := hd.2.2 (mem_image_of_mem d.f h1)
      rw [← e]; exact OnePoint.coe_ne_infty _)
    refine (hFd.comp w hGd).congr_of_eventuallyEq ?_
    filter_upwards [N1_1.isOpen_H.mem_nhds hw'] with v hv
    show value (d.f (a.zipChart t (pt v))) = value (d.f (pt (localCoord (a.zipChart t) v)))
    rw [← hgv v hv]
  · show (d.f ∘ a.zipChart t) '' half ⊆ half
    rw [hreg]; exact hsub.trans hd.2.2

end IGBlueprint.Lib.N11_3Fin
