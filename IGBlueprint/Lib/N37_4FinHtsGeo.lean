import IGBlueprint.Lib.N37_4FinHtsBnk
import IGBlueprint.Lib.N37_4FinTipVwC

/-!
# Node 37.4, heights at a tip: a view at a free tip of the second ray

`tipBk_of`: the banks of a view at a free tip run back along the ray. `view_ext`: the room of the view is in the exterior of the ray at the
time of the tip. `valid_self`: a view is a view of its own room.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped NNReal Real

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N25_6Fin IGBlueprint.Lib.N62_7Fin IGBlueprint.Lib.N29_5Fin
open IGBlueprint.Lib.N28_2Fin (Fine low_alive)
open QuantumZipper (H)

variable {e : PlaneRay} {T w : ℝ} {v : SlitView} {B C U : Window} {q : Ray}

/-- A view is a view of its own room. -/
theorem valid_self (hv : v.valid B) : v.valid v.W := by
  refine ⟨le_rfl, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2.1, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hBo : IsOpen (onSphere B) := OnePoint.isOpenEmbedding_coe.isOpenMap _ B.isOpen
  have hWo : IsOpen (onSphere v.W) := OnePoint.isOpenEmbedding_coe.isOpenMap _ v.W.isOpen
  have h1 := hv.2.2.2.2.2.2 ⟨x, hx, rfl⟩
  rw [hBo.frontier_eq] at h1
  rw [hWo.frontier_eq]
  refine ⟨?_, fun h2 => h1.2 (image_mono hv.1 h2)⟩
  have := Lfa.neBot_real x
  refine mem_closure_of_tendsto (view_lim hv hx) ?_
  filter_upwards [self_mem_nhdsWithin] with z hz using hv.2.2.2.2.1.2.2.1.mapsTo ⟨z, hz, rfl⟩

/-- **The room of a view at a fresh tip is in the exterior.** -/
theorem view_ext (p : Seed) (h : Ln e) (hf : ∀ u < T, e.η u ≠ e.η T) (hv : v.valid B) (h0 : v.f (realPt 0) = pt (e.η T))
    (hd : Disjoint (points v.W) (e.trace T)) : points v.W ⊆ e.exterior T := by
  intro z hz
  by_contra hs
  obtain ⟨s₀, s₁, t₀, t₁, P, hzr⟩ := pocket h p (disjoint_left.1 hd hz) hs
  have hconn : IsPreconnected (points v.W) := by
    rw [← (view_conf hv).2.image_eq]
    exact (convex_halfSpace_im_gt 0).isPreconnected.image _ (view_conf hv).1.continuousOn
  have hsub : points v.W ⊆ reg e s₀ s₁ t₀ t₁ := by
    rw [← P.comp h hzr]
    exact hconn.subset_connectedComponentIn hz fun w hw => disjoint_left.1 hd hw
  have hc := P.pinch₁
  have hne : lt s₁ ≠ lt t₁ := fun h1 => by rw [h1] at hc; exact deck_ne _ hc.symm
  have he : e.η (lt s₁) = e.η (lt t₁) := by
    rw [← h.fine.exp, ← h.fine.exp, hc]; exact N29_5Fin.exp_deck 1 _
  have k1 : lt s₁ < T := P.st.lt_of_ne fun h1 => hf _ (P.tt.lt_of_ne fun h2 => hne (h1.trans h2.symm)) (by rw [← he, h1])
  have k2 : lt t₁ < T := P.tt.lt_of_ne fun h1 => hf _ (P.st.lt_of_ne fun h2 => hne (h2.trans h1.symm)) (by rw [he, h1])
  have P' : Pck e (max (lt s₁) (lt t₁)) s₀ s₁ t₀ t₁ := ⟨P.cell, P.s1, P.t1, le_max_left _ _, le_max_right _ _⟩
  obtain ⟨K, -, h1, h2⟩ := P'.reg_closure h
  have htip : e.η T ∈ closure (reg e s₀ s₁ t₀ t₁) := by
    refine closure_mono hsub ?_
    rw [OnePoint.isOpenEmbedding_coe.isInducing.closure_eq_preimage_closure_image]
    show pt (e.η T) ∈ closure (onSphere v.W)
    rw [← h0]
    have := Lfa.neBot_real 0
    refine mem_closure_of_tendsto (view_lim hv hv.2.2.2.1) ?_
    filter_upwards [self_mem_nhdsWithin] with z hz using hv.2.2.2.2.1.2.2.1.mapsTo ⟨z, hz, rfl⟩
  rcases h2 (h1 htip) with h3 | h3 | ⟨u, hu, h3⟩
  · exact disjoint_left.1 (P.reg_trace h) h3 (mem_trace_of le_rfl)
  · exact h.fine.ne T h3
  · exact hf u ((mem_Iic.1 hu).trans_lt (max_lt k1 k2)) h3

/-- An end of a part of the ray is a piece of the ray, or the whole part from the root. -/
theorem end_piece (h : Fine U q) {o : Option ℝ} (hT : T ∈ Alive U q) (ho : ∀ s, o = some s → s < T) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (∃ ρ ≤ T, (Ray.betweenCuts U q o T).part 1 t = nf U q T ρ) ∨ (o = none ∧ (Ray.betweenCuts U q o T).part 1 t = bk (headF U q T) 0) := by
  have key : ∀ F : ℝ → Sph, ContinuousOn F (Icc 0 1) → ∃ r ∈ Icc (0 : ℝ) 1, (Curve.ofFun F).part 1 t = bk F r := fun F hF => by
    refine (bk_iff hF).2 ?_
    rw [bw_run hF]
    exact (bk_iff (N5_2Fin.continuousOn_run _)).1 ⟨t, ht, rfl⟩
  cases o with
  | none =>
    have hF := head_cont h hT
    obtain ⟨r, hr, h1⟩ := key _ hF
    rw [cut_none h hT hF]
    rcases hr.1.eq_or_lt with h0 | h0
    · right; exact ⟨rfl, by rw [h1, ← h0]⟩
    · left
      have hl : Real.log r ≤ 0 := log_nonpos' hr.2 h0
      refine ⟨T + Real.log r, by linarith, ?_⟩
      rw [h1, ← bk_head h hT (by linarith), add_sub_cancel_left, Real.exp_log h0]
  | some s =>
    have hs := ho s rfl
    have hF := mid_cont h hT hs.le
    obtain ⟨r, hr, h1⟩ := key _ hF
    rw [cut_some h hT hs.le]
    left
    refine ⟨s + (T - s) * r, by nlinarith [mul_le_mul_of_nonneg_left hr.2 (sub_nonneg.2 hs.le)], ?_⟩
    rw [h1, ← bk_mid hs, add_sub_cancel_left, mul_div_cancel_left₀ _ (by linarith : T - s ≠ 0)]

/-- **The banks at a free tip.** -/
theorem tipBk_of (h : Fine U q) (m : Mate U q T e) (hT : T ∈ Ray.inFace U q C) (hf : atFreeTip C (Bt U C q T))
    (hv : v.atTip (Rm C (Bt U C q T)) (Bt U C q T)) : TipBk e T v := by
  have hη : ∀ u ≤ T, posAt U q u = e.η u := fun u hu => m.eta h hu
  have ho := entry_lt h hT
  have hfin : (Bt U C q T).finish = pt (posAt U q T) := cut_finish h hT.1 fun s hs => (ho s hs).le
  refine ⟨m.ln, fun u hu he => free_fresh h hT hf u hu (by rw [hη u hu.le, hη T le_rfl, he]), hv.1.2.1, hv.1.2.2.1, hv.1.2.2.2.1, ?_, fun x hx hx0 => ?_⟩
  · rw [← hη T le_rfl, ← hfin, ← hv.2.1]; rfl
  obtain ⟨t, ht, he⟩ := hv.2.2 x hx hx0
  have hm : ∀ t ∈ Icc (0 : ℝ) 1, t * x ∈ v.I := fun t ht => by
    refine hv.1.2.2.1.uIcc_subset hv.1.2.2.2.1 hx ?_
    rcases le_total 0 x with h | h
    · rw [uIcc_of_le h]; exact ⟨mul_nonneg ht.1 h, by nlinarith [ht.2]⟩
    · rw [uIcc_of_ge h]; exact ⟨by nlinarith [ht.2], by nlinarith [ht.1]⟩
  have hbc : ContinuousOn (fun t : ℝ => v.f (realPt (t * x))) (Icc 0 1) := by
    refine hv.1.2.2.2.2.2.1.comp (Continuous.continuousOn ?_) fun t ht => Or.inr ⟨t * x, hm t ht, rfl⟩
    exact OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp (by fun_prop))
  have hbf : (v.bank x).finish = v.f (realPt x) := by
    have := finish_ofFun hbc
    simp only [one_mul] at this
    exact this
  rcases end_piece h hT.1 ho (Ico_subset_Icc_self ht) with ⟨ρ, hρ, h1⟩ | ⟨-, h1⟩
  · right
    have hnc : ContinuousOn (fun x : ℝ => pt (posAt U q (T + (ρ - T) * x))) (Icc 0 1) := fun x hx => by
      have h1 := h.walks.continuousAt_pos (low_alive hT.1 (show T + (ρ - T) * x ≤ T by nlinarith [hx.1]))
      have h2 : ContinuousAt (fun u : ℝ => T + (ρ - T) * u) x := by fun_prop
      exact (OnePoint.continuous_coe.continuousAt.comp (ContinuousAt.comp (f := fun u : ℝ => T + (ρ - T) * u) h1 h2)).continuousWithinAt
    have h2 : v.bank x = nf U q T ρ := he.trans h1
    refine ⟨ρ, hρ, ?_, ?_⟩
    · rw [← hbf, h2]
      unfold nf
      rw [finish_ofFun hnc, mul_one, add_sub_cancel, hη ρ hρ]
    · rw [← bank_set hv.1 hx, h2]
      unfold nf
      rw [N5_2.trace_ofFun hnc]
      ext z
      constructor
      · rintro ⟨y, hy, rfl⟩
        have h3 : T + (ρ - T) * y ≤ T := by nlinarith [hy.1]
        exact ⟨T + (ρ - T) * y, ⟨by nlinarith [hy.2], h3⟩, by simp only; rw [hη _ h3]⟩
      · rintro ⟨r, hr, rfl⟩
        rcases hρ.eq_or_lt with h3 | h3
        · subst h3
          exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simp only; rw [mul_zero, add_zero, le_antisymm hr.2 hr.1, hη _ le_rfl]⟩
        · have h4 : 0 < T - ρ := sub_pos.2 h3
          refine ⟨(T - r) / (T - ρ), ⟨div_nonneg (by linarith [hr.2]) h4.le, (div_le_one h4).2 (by linarith [hr.1])⟩, ?_⟩
          have h5 : T + (ρ - T) * ((T - r) / (T - ρ)) = r := by field_simp; ring
          simp only; rw [h5, hη r hr.2]
  · left
    have h2 : v.bank x = bk (headF U q T) 0 := he.trans h1
    rw [← hbf, h2]
    unfold bk
    refine (finish_ofFun ((head_cont h hT.1).comp (f := fun x : ℝ => 1 + (0 - 1) * x) (by fun_prop) fun x hx => ⟨by linarith [hx.2], by linarith [hx.1]⟩)).trans ?_
    simp [headF]

/-- The room of the view is off the trace. -/
theorem room_off (h : Fine U q) (m : Mate U q T e) (hT : T ∈ Ray.inFace U q C) (h0 : (0 : ℂ) ∉ points C)
    (hv : v.valid (Rm C (Bt U C q T))) : Disjoint (points v.W) (e.trace T) := by
  refine disjoint_left.2 fun z hz hzt => ?_
  have h1 : z ∈ points (Rm C (Bt U C q T)) := hv.1 hz
  rw [points_rm] at h1
  have hz0 : z ≠ 0 := fun h2 => h0 (h2 ▸ h1.1)
  rcases hzt with h2 | ⟨u, hu, h2⟩
  · exact hz0 h2
  · exact h1.2 ((bt_iff h hT hz0 h1.1).2 ⟨u, hu, by rw [m.eta h hu]; exact h2⟩)

end IGBlueprint.Lib.N37_4Fin
