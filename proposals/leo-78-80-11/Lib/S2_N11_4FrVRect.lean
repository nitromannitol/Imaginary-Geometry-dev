import IGBlueprint.Lib.S2_N11_4FrVBox
import IGBlueprint.Lib.S2_N11_4StageChart
import IGBlueprint.Lib.HydroTrack

/-!
# Node 11.4, the comparison of the reversed chord: charts of rectangles in a box
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex

namespace IGBlueprint
namespace Lib.N11_4FrV

open IGBlueprint.Lib.N14_1FinTrcInn IGBlueprint.Lib.SphereRiemann

/-- The closed rectangle lies inside the frame. -/
structure Rc (l r h : ℝ) : Prop where
  l4 : -4 < l
  lr : l < r
  r5 : r < 5
  h0 : 0 < h
  h4 : h < 4

variable {E : EndBox} {l r h : ℝ}

theorem cb_sub (R : Rc l r h) : cb l r h ⊆ ins := fun z hz => by
  obtain ⟨⟨a1, a2⟩, a3⟩ := hz
  obtain ⟨b1, b2⟩ := abs_le.1 a3
  exact ⟨⟨R.l4.trans_le a1, a2.trans_lt R.r5⟩, by linarith [R.h4], by linarith [R.h4]⟩

theorem cb_frame (R : Rc l r h) : cb l r h ⊆ EndBox.frame := (cb_sub R).trans ins_sub

theorem bx_frame (R : Rc l r h) : bx l r h ⊆ EndBox.frame := (bx_sub_cb _ _ _).trans (cb_frame R)

theorem cb_closed (hE : E.valid) (R : Rc l r h) : IsClosed (E.F '' cb l r h) :=
  ((cb_compact l r h).image_of_continuousOn (hE.1.mono (cb_frame R))).isClosed

theorem bx_im_open (hE : E.valid) (R : Rc l r h) : IsOpen (E.F '' bx l r h) :=
  box_open_sub hE (bx_open _ _ _) ((bx_sub_cb _ _ _).trans (cb_sub R))

theorem bx_im_half (hE : E.valid) (R : Rc l r h) : E.F '' bx l r h ⊆ half :=
  (image_mono (bx_frame R)).trans hE.2.2

/-- The outside of a closed rectangle is connected. -/
theorem out_conn (hE : E.valid) (R : Rc l r h) : IsPreconnected (E.F '' cb l r h)ᶜ := by
  have e : E.F '' ins \ E.F '' cb l r h = E.F '' (ins \ cb l r h) := image_diff hE ins_sub (cb_frame R)
  have hc := off_core (X := Sph) isOpen_univ isPreconnected_univ (box_open hE) (subset_univ _) (cb_closed hE R)
    (inter_subset_left.trans (image_mono (cb_sub R))) (by
      rw [e, ins_eq]
      refine (ring_conn R.l4 (R.lr.trans R.r5) R.h0.le R.h4).image _ (hE.1.mono ?_)
      exact sdiff_subset.trans (ins_eq ▸ ins_sub)) (by
      rw [e]
      refine Nonempty.image _ ⟨⟨(l - 4) / 2, 0⟩, ⟨⟨?_, ?_⟩, ?_, ?_⟩, fun k => ?_⟩
      · show -4 < (l - 4) / 2
        linarith [R.l4]
      · show (l - 4) / 2 < 5
        linarith [R.lr, R.r5]
      · show (-4 : ℝ) < 0
        norm_num
      · show (0 : ℝ) < 4
        norm_num
      · have : l ≤ (l - 4) / 2 := k.1.1
        linarith [R.l4])
  rwa [← compl_eq_univ_sdiff] at hc

/-- Points of the rim are limits of points outside. -/
theorem rim_closure (hE : E.valid) (R : Rc l r h) {z : ℂ} (hz : z ∈ cb l r h) (hz' : z ∉ bx l r h) :
    E.F z ∈ closure (E.F '' cb l r h)ᶜ := by
  obtain ⟨m, hm, m1, m2, m3⟩ : ∃ m : ℝ, 0 < m ∧ m ≤ l + 4 ∧ m ≤ 5 - r ∧ m ≤ 4 - h :=
    ⟨min (l + 4) (min (5 - r) (4 - h)), by
      simp only [lt_min_iff]; exact ⟨by linarith [R.l4], by linarith [R.r5], by linarith [R.h4]⟩,
      min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  obtain ⟨⟨a1, a2⟩, a3⟩ := hz
  obtain ⟨b1, b2⟩ := abs_le.1 a3
  have key : ∃ d : ℂ, ‖d‖ = 1 ∧ ∀ s ∈ Ioo 0 m, z + (s : ℂ) * d ∈ ins \ cb l r h := by
    have hcase : z.re = l ∨ z.re = r ∨ z.im = h ∨ z.im = -h := by
      by_contra k
      push Not at k
      exact hz' ⟨⟨lt_of_le_of_ne a1 k.1.symm, lt_of_le_of_ne a2 k.2.1⟩,
        abs_lt.2 ⟨lt_of_le_of_ne b1 k.2.2.2.symm, lt_of_le_of_ne b2 k.2.2.1⟩⟩
    have hlr := R.lr
    have hh := R.h4
    rcases hcase with k | k | k | k
    · refine ⟨-1, by simp, fun s hs => ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, fun c => ?_⟩⟩
      all_goals first
        | (have c1 := c.1.1; simp at c1; linarith [hs.1, hs.2])
        | (simp; linarith [hs.1, hs.2])
    · refine ⟨1, by simp, fun s hs => ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, fun c => ?_⟩⟩
      all_goals first
        | (have c1 := c.1.2; simp at c1; linarith [hs.1, hs.2])
        | (simp; linarith [hs.1, hs.2])
    · refine ⟨I, by simp, fun s hs => ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, fun c => ?_⟩⟩
      all_goals first
        | (have c1 := (abs_le.1 c.2).2; simp at c1; linarith [hs.1, hs.2])
        | (simp; linarith [hs.1, hs.2])
    · refine ⟨-I, by simp, fun s hs => ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, fun c => ?_⟩⟩
      all_goals first
        | (have c1 := (abs_le.1 c.2).1; simp at c1; linarith [hs.1, hs.2])
        | (simp; linarith [hs.1, hs.2])
  obtain ⟨d, hd, hs⟩ := key
  have h1 : z ∈ closure (ins \ cb l r h) := by
    refine Metric.mem_closure_iff.2 fun ε hε => ⟨z + ((min (ε / 2) (m / 2) : ℝ) : ℂ) * d, hs _ ⟨?_, ?_⟩, ?_⟩
    · exact lt_min (by linarith) (by linarith)
    · exact (min_le_right _ _).trans_lt (by linarith)
    · rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_mul, hd, mul_one, norm_real, Real.norm_eq_abs,
        abs_of_pos (lt_min (by linarith) (by linarith))]
      exact (min_le_left _ _).trans_lt (by linarith)
  have hzf : z ∈ EndBox.frame := cb_frame R ⟨⟨a1, a2⟩, a3⟩
  have h2 := ((hE.1 z hzf).mono (sdiff_subset.trans ins_sub : ins \ cb l r h ⊆ _)).mem_closure_image h1
  refine closure_mono ?_ h2
  rw [← image_diff hE ins_sub (cb_frame R)]
  exact fun x hx => hx.2

/-- **The cut without a point of the rim.** -/
theorem cut_punctured (hE : E.valid) (R : Rc l r h) {z : ℂ} (hz : z ∈ cb l r h) :
    IsPreconnected ((E.F '' bx l r h)ᶜ \ {E.F z}) := by
  refine (out_conn hE R).subset_closure (fun x hx => ⟨fun k => hx (image_mono (bx_sub_cb _ _ _) k), fun k => hx ?_⟩)
    fun x hx => ?_
  · rw [mem_singleton_iff.1 k]
    exact mem_image_of_mem _ hz
  · by_cases k : x ∈ E.F '' cb l r h
    · obtain ⟨w, hw, rfl⟩ := k
      exact rim_closure hE R hw fun k => hx.1 (mem_image_of_mem _ k)
    · exact subset_closure k

theorem cut_conn (hE : E.valid) (R : Rc l r h) : IsPreconnected (E.F '' bx l r h)ᶜ := by
  refine (out_conn hE R).subset_closure (compl_subset_compl.2 (image_mono (bx_sub_cb _ _ _))) fun x hx => ?_
  by_cases k : x ∈ E.F '' cb l r h
  · obtain ⟨w, hw, rfl⟩ := k
    exact rim_closure hE R hw fun k => hx (mem_image_of_mem _ k)
  · exact subset_closure k

theorem mid_mem (R : Rc l r h) : (⟨(l + r) / 2, 0⟩ : ℂ) ∈ bx l r h := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · show l < (l + r) / 2
    linarith [R.lr]
  · show (l + r) / 2 < r
    linarith [R.lr]
  · show |(0 : ℝ)| < h
    rw [abs_zero]
    exact R.h0

theorem isComp_bx (hE : E.valid) (R : Rc l r h) : IsComp ((E.F '' bx l r h)ᶜ)ᶜ (E.F '' bx l r h) := by
  rw [compl_compl]
  refine ⟨_, mem_image_of_mem _ (mid_mem R), ?_⟩
  exact (((bx_conn l r h).image _ (hE.1.mono (bx_frame R))).connectedComponentIn
    (mem_image_of_mem _ (mid_mem R))).symm

theorem closure_bx (R : Rc l r h) : closure (bx l r h) = cb l r h := by
  have e1 : bx l r h = Ioo l r ×ℂ Ioo (-h) h := by
    ext z
    simp only [bx, mem_reProdIm, mem_ofPred_eq, abs_lt, mem_Ioo]
  have e2 : cb l r h = Icc l r ×ℂ Icc (-h) h := by
    ext z
    simp only [cb, mem_reProdIm, mem_ofPred_eq, abs_le, mem_Icc]
  rw [e1, e2, closure_reProdIm, closure_Ioo R.lr.ne, closure_Ioo (by linarith [R.h0])]

theorem closure_im (hE : E.valid) (R : Rc l r h) : closure (E.F '' bx l r h) = E.F '' cb l r h := by
  refine Subset.antisymm (closure_minimal (image_mono (bx_sub_cb _ _ _)) (cb_closed hE R)) ?_
  rintro _ ⟨z, hz, rfl⟩
  exact ((hE.1 z (cb_frame R hz)).mono (bx_frame R)).mem_closure_image (closure_bx R ▸ hz)

/-- **A chart of an open rectangle**: it is injective up to the boundary, and onto the closed rectangle. -/
theorem rect_chart (hE : E.valid) (R : Rc l r h) {f : SphereMap} (hf : Extended f half (E.F '' bx l r h)) :
    InjOn f (closure half) ∧ f '' closure half = E.F '' cb l r h ∧
      ∀ u ∈ closure half, u ∉ half → ∃ z ∈ cb l r h, z ∉ bx l r h ∧ f u = E.F z := by
  have him : f '' closure half = E.F '' cb l r h := by
    rw [← N77_3Fin.closure_eq hf, closure_im hE R]
  have hbd : ∀ u ∈ closure half, u ∉ half → ∃ z ∈ cb l r h, z ∉ bx l r h ∧ f u = E.F z := by
    intro u hu hu'
    obtain ⟨z, hz, e⟩ : f u ∈ E.F '' cb l r h := him ▸ mem_image_of_mem _ hu
    refine ⟨z, hz, fun k => ?_, e.symm⟩
    refine N11_4.not_mem_image_of_boundary hf.2 hf.1.2.2.1.injOn
      (fun U hU hUo => N11_4.isOpen_image_uniform hf (bx_im_half hE R) hU hUo) hu hu' ?_
    rw [hf.1.2.2.1.image_eq, ← e]
    exact mem_image_of_mem _ k
  have huniq : ∀ u ∈ closure half, u ∉ half → ∀ v ∈ closure half, f v = f u → v = u := by
    intro u hu hu' v hv e
    obtain ⟨z, hz, hz', e'⟩ := hbd u hu hu'
    exact N11_4.preimage_unique (bx_im_open hE R).isClosed_compl (isComp_bx hE R) hf
      (p := E.F z) (fun k => hz' (by
        obtain ⟨w, hw, e2⟩ := k
        exact hE.2.1 (bx_frame R hw) (cb_frame R hz) e2 ▸ hw)) (cut_punctured hE R hz) hv hu (e.trans e') e'
  refine ⟨fun u hu v hv e => ?_, him, hbd⟩
  by_cases k : u ∈ half
  · by_cases k' : v ∈ half
    · exact hf.1.2.2.1.injOn k k' e
    · exact huniq v hv k' u hu e
  · exact (huniq u hu k v hv e.symm).symm

end Lib.N11_4FrV
end IGBlueprint
