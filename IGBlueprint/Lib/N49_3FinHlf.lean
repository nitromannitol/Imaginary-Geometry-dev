import IGBlueprint.Lib.N49_3FinMrk
import IGBlueprint.Lib.N49_3FinSpl
import IGBlueprint.Lib.N47_2FinRad
import IGBlueprint.Lib.N5_2P

/-!
# Node 49.3: the full fusion in the half-plane

`cell_at`: the component of the target, off a cut which is the image of the radial trace, and its untouched boundary points.
`halfStep`: the step `HalfStep`, from the three steps on the marks.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N49_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N47_2Fin (Whole arcF arc_def)

local notation "I" => unitInterval

variable {W : Angle} {u : ℂ}

theorem norm_tip (hA : AllGen W) (t : ℝ≥0) : ‖radialTip W t‖ ≤ 1 := by
  have h := N23_1Fin.tip_mem_closure hA.cont (hA.gen0 t)
  exact mem_closedBall_zero_iff.1 (closure_ball_subset_closedBall h)

theorem tip_zero (hA : AllGen W) : radialTip W 0 = cis (W 0) := by
  rw [← N23_1.radialCoverTip_exp hA.cont (hA.gen0 0), N23_1.radialCoverTip_zero hA.cont (hA.gen0 0), N23_1Fin.cis_eq_exp, mul_comm]

theorem exists_cis {z : ℂ} (hz : ‖z‖ = 1) : ∃ a : ℝ, cis a = z := ⟨z.arg, by
  have h := Complex.norm_mul_exp_arg_mul_I z
  rw [hz, Complex.ofReal_one, one_mul] at h
  exact h⟩

/-- **The component of the target.** -/
theorem cell_at (hA : AllGen W) (hu : u ∈ H) {t : ℝ≥0} {B : Curve} (hB : B.trace = toH u '' (radialTip W '' Icc 0 t)) :
    pt u ∈ B.atPoint u ∧ (B.collarAt (B.atPoint u) ↔ ∃ a, Free W t a) := by
  have hE : ∀ z ∈ radialTip W '' Icc 0 t, ‖z‖ ≤ 1 := by rintro _ ⟨s, -, rfl⟩; exact norm_tip hA s
  have hdom : radialDomain W t = connectedComponentIn (D \ radialTip W '' Icc 0 t) 0 := (hA.gen0 t).2.2.2.2.2
  have hne : (radialDomain W t).Nonempty := ⟨_, (hA.gen0 t).2.2.1.mapsTo (show (0 : ℂ) ∈ D from mem_ball_self one_pos)⟩
  have h0 : (0 : ℂ) ∈ D \ radialTip W '' Icc 0 t := by
    rw [hdom] at hne; exact connectedComponentIn_nonempty_iff.1 hne
  have hu0 : toH u 0 = pt u := by
    unfold toH
    rw [N33_1Fin.diskToHalf_pt zero_ne_one]
    simp [N33_1Fin.dh]
  have hcell : B.atPoint u = toH u '' radialDomain W t := by
    unfold Curve.atPoint
    rw [hB, ← hu0, ← comp_toH hu hE h0, ← hdom]
  have hsub : radialDomain W t ⊆ D := by rw [hdom]; exact (connectedComponentIn_subset _ _).trans sdiff_subset
  refine ⟨?_, ?_⟩
  · rw [hcell, ← hu0]
    refine ⟨0, ?_, rfl⟩
    rw [hdom]; exact mem_connectedComponentIn h0
  · unfold Curve.collarAt
    rw [hcell, hB, collar_toH hu hE hsub]
    constructor
    · rintro ⟨z, hz, h1, h2⟩
      obtain ⟨a, rfl⟩ := exists_cis hz
      exact ⟨a, fun s hs h => h1 ⟨s, ⟨zero_le, hs⟩, h⟩, h2⟩
    · rintro ⟨a, h1, h2⟩
      refine ⟨cis a, norm_cis a, ?_, h2⟩
      rintro ⟨s, hs, h⟩
      exact h1 s hs.2 h

section Cut

variable {r : Radial} (hw : Whole r) (hA : AllGen r.W) (hu : u ∈ H)
include hw hu

theorem cut_eq (t : ℝ≥0) : (r.arc t).map (diskToHalf u) = Curve.ofFun (diskToHalf u ∘ arcF r t) := by
  rw [arc_def]; exact N5_2.map_ofFun (hw.cont_arc t) (N59_2Fin.continuous_diskToHalf u hu)

theorem cut_cont (t : ℝ≥0) : ContinuousOn (diskToHalf u ∘ arcF r t) I :=
  (N59_2Fin.continuous_diskToHalf u hu).comp_continuousOn (hw.cont_arc t)

theorem cut_trace (t : ℝ≥0) : ((r.arc t).map (diskToHalf u)).trace = toH u '' (radialTip r.W '' Icc 0 t) := by
  rw [cut_eq hw hu, N5_2.trace_ofFun (cut_cont hw hu t), image_comp, ← N5_2.trace_ofFun (hw.cont_arc t), ← arc_def, hw.arc_trace,
    image_image]
  rfl

/-- The proper beginnings of a cut are earlier cuts. -/
theorem cut_strict {t : ℝ≥0} (ht : 0 < t) {B : Curve} (hB : B.StrictPrefix ((r.arc t).map (diskToHalf u))) :
    ∃ s < t, B.trace = toH u '' (radialTip r.W '' Icc 0 s) := by
  rw [cut_eq hw hu] at hB
  obtain ⟨v, hv, h⟩ := strict_trace (cut_cont hw hu t) hB
  have ht' : (0 : ℝ) < t := ht
  refine ⟨t * v.toNNReal, ?_, ?_⟩
  · rw [← NNReal.coe_lt_coe, NNReal.coe_mul, Real.coe_toNNReal _ hv.1]
    exact mul_lt_of_lt_one_right ht' hv.2
  · rw [h, image_comp]
    have h1 : arcF r t '' Icc 0 v = pt '' (radialTip r.W '' Icc 0 (t * v.toNNReal)) := by
      rw [image_image]
      apply Subset.antisymm
      · rintro _ ⟨x, hx, rfl⟩
        refine ⟨((t : ℝ) * x).toNNReal, ⟨zero_le, ?_⟩, rfl⟩
        rw [Real.toNNReal_le_iff_le_coe, NNReal.coe_mul, Real.coe_toNNReal _ hv.1]
        exact mul_le_mul_of_nonneg_left hx.2 ht'.le
      · rintro _ ⟨s, hs, rfl⟩
        have h2 := NNReal.coe_le_coe.2 hs.2
        rw [NNReal.coe_mul, Real.coe_toNNReal _ hv.1] at h2
        refine ⟨s / t, ⟨by positivity, by rw [div_le_iff₀ ht', mul_comm]; exact h2⟩, ?_⟩
        show pt (r.tip ((t : ℝ) * (s / t)).toNNReal) = _
        rw [mul_div_cancel₀ _ ht'.ne', Real.toNNReal_coe]; rfl
    rw [h1, image_image]; rfl

include hA

theorem cut_side (t : ℝ≥0) : ((r.arc t).map (diskToHalf u)).start ∈ frontier half ∧
    ((r.arc t).map (diskToHalf u)).trace ⊆ closure half := by
  constructor
  · rw [cut_eq hw hu, N4_3Rep.start_ofFun (cut_cont hw hu t)]
    have h : (diskToHalf u ∘ arcF r t) 0 = toH u (cis (r.W 0)) := by
      show diskToHalf u (pt (r.tip ((t : ℝ) * 0).toNNReal)) = _
      rw [mul_zero, Real.toNNReal_zero, ← tip_zero hA]; rfl
    rw [h]; exact toH_frontier hu (norm_cis _)
  · rw [cut_trace hw hu]
    rintro _ ⟨_, ⟨s, -, rfl⟩, rfl⟩
    exact toH_mem hu (norm_tip hA s)

end Cut

theorem halfStep : HalfStep := by
  intro d hu hR
  obtain ⟨i, j, hi, hj, hM, hall⟩ := hR.marks
  have hw := hR.whole
  have hA := hR.gen
  have hpi := Real.pi_pos
  set r := Fusion.r d with hr
  have gi : ∀ t, r.gap d.a i t = r.V i.val t - r.W t := fun t => by unfold Radial.gap; rw [hi, add_zero]
  have gj : ∀ t, r.gap d.a j t = r.V j.val t - r.W t := fun t => by unfold Radial.gap; rw [hj, add_zero]
  -- the marks meet exactly when all gaps are zero or a full turn
  have h1 : ∀ t, r.allFused d.a t → r.V i.val t = r.V j.val t := by
    rintro t (h | h)
    · have a1 := h i; have a2 := h j; rw [gi] at a1; rw [gj] at a2; linarith
    · have a1 := h i; have a2 := h j; rw [gi] at a1; rw [gj] at a2; linarith
  have h2 : ∀ t, r.V i.val t = r.V j.val t → ∃ s ≤ t, r.allFused d.a s := fun t ht => by
    obtain ⟨s, hs, e1, e2⟩ := mergeStep _ _ _ hA.cont hM t ht
    refine ⟨s, hs, ?_⟩
    rcases e2 with e2 | e2
    · refine Or.inl fun k => le_antisymm ?_ ?_
      · refine (hall s k).2.trans ?_; rw [gj, ← e1, e2, sub_self]
      · refine le_trans ?_ (hall s k).1; rw [gi, e2, sub_self]
    · refine Or.inr fun k => le_antisymm ?_ ?_
      · refine (hall s k).2.trans ?_; rw [gj, ← e1, e2]; unfold fullTurn; linarith
      · refine le_trans ?_ (hall s k).1; rw [gi, e2]; unfold fullTurn; linarith
  have hcl : IsClosed {t | r.allFused d.a t} := by
    have k1 : IsClosed {t | ∀ k, r.gap d.a k t = 0} := by
      simp only [ofPred_forall]; exact isClosed_iInter fun k => isClosed_eq (hR.cont k) continuous_const
    have k2 : IsClosed {t | ∀ k, r.gap d.a k t = fullTurn} := by
      simp only [ofPred_forall]; exact isClosed_iInter fun k => isClosed_eq (hR.cont k) continuous_const
    exact k1.union k2
  have hne : {t | r.allFused d.a t}.Nonempty := by obtain ⟨t, ht⟩ := hR.fused; exact ⟨t, Or.inl ht⟩
  have hL : IsLeast {t | r.allFused d.a t} (time d) := hcl.isLeast_csInf hne (OrderBot.bddBelow _)
  have h0 : 0 < time d := by
    refine pos_iff_ne_zero.2 fun h => ?_
    have := h1 _ hL.1
    rw [h, hM.startP, hM.startQ] at this
    linarith
  have hside := cut_side hw hA hu (time d)
  have hc := cell_at hA hu (cut_trace hw hu (time d))
  refine ⟨⟨h0, hL, hc.1, fun h => ?_, fun B hB => ?_⟩, hside⟩
  · obtain ⟨a, ha⟩ := hc.2.1 h
    exact endStep _ _ _ hA hM _ (h1 _ hL.1) a ha
  · obtain ⟨s, hs, hB'⟩ := cut_strict hw hu h0 hB
    refine (cell_at hA hu hB').2.2 (openStep _ _ _ hA hM s (lt_of_le_of_ne (hM.le s) fun he => ?_))
    obtain ⟨v, hv, h⟩ := h2 s he
    exact absurd (hL.2 h) (not_le.2 (hv.trans_lt hs))

end IGBlueprint.Lib.N49_3Fin
