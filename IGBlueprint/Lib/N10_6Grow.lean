import IGBlueprint.Lib.N10_6Restart
import InteractingSLE.Spec.Supplement.S9DCuts
import QuantumZipper.Proofs.Loewner.CaraRZ

/-!
# Node 10.6: the sum of the two gaps

The distance between the images of `-b` and `b` starts at `2 b`, never decreases, bounds the driver
and grows at least like `4 √t`. Hence the trace up to `t` lies in the ball whose radius is `7/4`
times this distance.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N10_6

open IGBlueprint IGBlueprint.Lib InteractingSLE
open IGBlueprint.Lib.N4_6PrefixGeom
open InteractingSLE.MartChar.RealFlow

/-- The distance between the images of the two extreme sites. -/
def gapSum (f : ℝ≥0 → ℝ) (b : ℝ) (t : ℝ≥0) : ℝ := gapL f b t + gapR f b t

/-- Two flow points on the two sides move apart: the square of their distance has rate at least
sixteen. -/
theorem flow_sum_sq {w : ℝ → ℝ} (hw : Continuous w) {y y' t : ℝ} (ht : 0 ≤ t)
    (h : Alive w y t) (h' : Alive (fun s => -w s) y' t) :
    0 < gImg w y t + gImg (fun s => -w s) y' t ∧
      16 * t ≤ (gImg w y t + gImg (fun s => -w s) y' t) ^ 2 := by
  have hw' : Continuous fun s => -w s := hw.neg
  have hsum : ∀ s, gImg w y s + gImg (fun s => -w s) y' s =
      cflow w y s + cflow (fun s => -w s) y' s := fun s => by
    unfold gImg
    ring
  have hpos : ∀ s ∈ Icc 0 t, 0 < cflow w y s ∧ 0 < cflow (fun s => -w s) y' s := fun s hs =>
    ⟨h.cflow_pos hw hs, h'.cflow_pos hw' hs⟩
  let F : ℝ → ℝ := fun s => (gImg w y s + gImg (fun s => -w s) y' s) ^ 2 - 16 * s
  have hc : ContinuousOn F (Icc 0 t) := by
    have h1 : ContinuousOn (fun s => gImg w y s + gImg (fun s => -w s) y' s) (Icc 0 t) :=
      ((h.isPosSol hw).1.add (h'.isPosSol hw').1).congr fun s _ => hsum s
    exact (h1.pow 2).sub (continuousOn_const.mul continuousOn_id)
  have hd : ∀ u ∈ Ioo 0 t, HasDerivAt F
      (2 * (gImg w y u + gImg (fun s => -w s) y' u) *
        (2 / cflow w y u + 2 / cflow (fun s => -w s) y' u) - 16) u := by
    intro u hu
    have h1 := ((h.hasDerivAt_gImg hw hu).add (h'.hasDerivAt_gImg hw' hu)).pow 2
    have h2 := h1.sub ((hasDerivAt_id u).const_mul 16)
    refine h2.congr_deriv ?_
    simp only [Pi.add_apply]
    push_cast
    ring
  have hm : MonotoneOn F (Icc 0 t) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t) hc ?_ ?_
    · rw [interior_Icc]
      exact fun u hu => (hd u hu).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro u hu
      rw [(hd u hu).deriv, hsum]
      obtain ⟨h1, h2⟩ := hpos u ⟨hu.1.le, hu.2.le⟩
      set X := cflow w y u
      set X' := cflow (fun s => -w s) y' u
      have h3 : 2 * (X + X') * (2 / X + 2 / X') - 16 = 4 * (X - X') ^ 2 / (X * X') := by
        field_simp
        ring
      rw [h3]
      positivity
  have h0 := hm (left_mem_Icc.2 ht) (right_mem_Icc.2 ht) ht
  refine ⟨?_, ?_⟩
  · rw [hsum]
    obtain ⟨h1, h2⟩ := hpos t ⟨ht, le_rfl⟩
    exact add_pos h1 h2
  · have h1 : F 0 = (gImg w y 0 + gImg (fun s => -w s) y' 0) ^ 2 := by
      simp only [F, mul_zero, sub_zero]
    have h2 : F t = (gImg w y t + gImg (fun s => -w s) y' t) ^ 2 - 16 * t := rfl
    rw [h1, h2] at h0
    nlinarith [sq_nonneg (gImg w y 0 + gImg (fun s => -w s) y' 0)]

section Sum

variable {f : ℝ≥0 → ℝ}

theorem gapSum_eq (f : ℝ≥0 → ℝ) (b : ℝ) (t : ℝ≥0) :
    gapSum f b t = rightImg (fun s : ℝ => -f s.toNNReal) b t +
      rightImg (fun s : ℝ => f s.toNNReal) b t := by
  change (rightImg (fun s : ℝ => -f s.toNNReal) b t - -f t) +
    (rightImg (fun s : ℝ => f s.toNNReal) b t - f t) = _
  ring

theorem gapR_nonneg (hf : Continuous f) (b : ℝ) (t : ℝ≥0) : 0 ≤ gapR f b t := by
  have h := le_rightImg (hf.comp continuous_real_toNNReal) b t.coe_nonneg
  simp only [Function.comp_apply, Real.toNNReal_coe] at h
  exact sub_nonneg.2 h

theorem gapL_nonneg (hf : Continuous f) (b : ℝ) (t : ℝ≥0) : 0 ≤ gapL f b t :=
  gapR_nonneg (f := fun s => -f s) hf.neg b t

theorem continuous_gapL (hf : Continuous f) (b : ℝ) : Continuous (gapL f b) :=
  continuous_gapR (g := fun s => -f s) hf.neg b

theorem gapR_zero (hf : Continuous f) (h0 : f 0 = 0) {b : ℝ} (hb : 0 ≤ b) : gapR f b 0 = b := by
  have h := rightImg_zero (hf.comp continuous_real_toNNReal)
    (by simpa only [Function.comp_apply, Real.toNNReal_zero] using h0) hb
  change rightImg (fun s : ℝ => f s.toNNReal) b ((0 : ℝ≥0) : ℝ) - f 0 = b
  rw [NNReal.coe_zero, h0, sub_zero]
  exact h

theorem gapSum_zero (hf : Continuous f) (h0 : f 0 = 0) {b : ℝ} (hb : 0 ≤ b) :
    gapSum f b 0 = 2 * b := by
  have h1 : gapL f b 0 = b := gapR_zero (f := fun s => -f s) hf.neg (by simp only [h0, neg_zero]) hb
  unfold gapSum
  rw [h1, gapR_zero hf h0 hb]
  ring

theorem gapSum_mono (hf : Continuous f) (b : ℝ) : Monotone (gapSum f b) := fun s t hst => by
  rw [gapSum_eq, gapSum_eq]
  exact add_le_add
    (rightImg_mono_time (hf.comp continuous_real_toNNReal).neg b s.coe_nonneg hst)
    (rightImg_mono_time (hf.comp continuous_real_toNNReal) b s.coe_nonneg hst)

/-- The driver never exceeds the distance of the two images. -/
theorem abs_le_gapSum (hf : Continuous f) (h0 : f 0 = 0) {b : ℝ} (hb : 0 ≤ b) (t : ℝ≥0) :
    |f t| ≤ gapSum f b t := by
  have key : ∀ g : ℝ≥0 → ℝ, Continuous g → g 0 = 0 →
      0 ≤ rightImg (fun s : ℝ => g s.toNNReal) b t := fun g hg hg0 => by
    have h1 := rightImg_mono_time (hg.comp continuous_real_toNNReal) b le_rfl t.coe_nonneg
    have h2 := rightImg_zero (hg.comp continuous_real_toNNReal)
      (by simpa only [Function.comp_apply, Real.toNNReal_zero] using hg0) hb
    exact (hb.trans h2.ge).trans h1
  have h1 := key f hf h0
  have h2 := key (fun s => -f s) hf.neg (by simp only [h0, neg_zero])
  have h3 : 0 ≤ rightImg (fun s : ℝ => f s.toNNReal) b t - f t := gapR_nonneg hf b t
  have h4 : 0 ≤ rightImg (fun s : ℝ => -f s.toNNReal) b t - -f t := gapL_nonneg hf b t
  rw [gapSum_eq, abs_le]
  constructor <;> linarith

/-- The distance of the two images grows at least like four times the root of the time. -/
theorem four_sqrt_le_gapSum (hf : Continuous f) (b : ℝ) (t : ℝ≥0) :
    4 * Real.sqrt t ≤ gapSum f b t := by
  have hw : Continuous fun s : ℝ => f s.toNNReal := hf.comp continuous_real_toNNReal
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  obtain ⟨y, -, hy, hy1⟩ := exists_lt_of_rightImg_lt hw t.coe_nonneg
    (show rightImg (fun s : ℝ => f s.toNNReal) b t <
      rightImg (fun s : ℝ => f s.toNNReal) b t + δ / 2 by linarith)
  obtain ⟨y', -, hy', hy1'⟩ := exists_lt_of_rightImg_lt hw.neg t.coe_nonneg
    (show rightImg (fun s : ℝ => -f s.toNNReal) b t <
      rightImg (fun s : ℝ => -f s.toNNReal) b t + δ / 2 by linarith)
  obtain ⟨h1, h2⟩ := flow_sum_sq hw t.coe_nonneg hy hy'
  have h3 : 4 * Real.sqrt t ≤ gImg (fun s : ℝ => f s.toNNReal) y t +
      gImg (fun s : ℝ => -f s.toNNReal) y' t := by
    refine le_of_sq_le_sq ?_ h1.le
    rw [mul_pow, Real.sq_sqrt t.coe_nonneg]
    linarith
  rw [gapSum_eq]
  change gImg (fun s : ℝ => -f s.toNNReal) y' t < _ at hy1'
  linarith

theorem gapSum_stop (hf : Continuous f) (b : ℝ) (t : ℝ≥0) :
    gapSum (fun s => f (min s t)) b t = gapSum f b t := by
  unfold gapSum
  rw [gapL_stop hf, gapR_stop hf]

/-- Two drivers that agree up to `t` have the same gaps at `t`. -/
theorem gapR_congr {g : ℝ≥0 → ℝ} (hf : Continuous f) (hg : Continuous g) (b : ℝ) {t : ℝ≥0}
    (h : ∀ s ≤ t, f s = g s) : gapR f b t = gapR g b t := by
  rw [← gapR_stop hf, ← gapR_stop hg]
  congr 1
  funext s
  exact h _ (min_le_right _ _)

theorem gapL_congr {g : ℝ≥0 → ℝ} (hf : Continuous f) (hg : Continuous g) (b : ℝ) {t : ℝ≥0}
    (h : ∀ s ≤ t, f s = g s) : gapL f b t = gapL g b t :=
  gapR_congr (f := fun s => -f s) (g := fun s => -g s) hf.neg hg.neg b fun s hs => by
    simp only [h s hs]

end Sum

/-! ### The trace -/

section Trace

variable {a : Stage}

/-- Interior times are dense before the lifetime. -/
theorem dense_interior (hg : a.generated) (hW : Continuous a.W) (h0 : a.W 0 = 0) {t : ℝ≥0}
    (ht0 : 0 < t) (ht : (t : ℝ≥0∞) < a.life) :
    Icc 0 t ⊆ closure {s | s < t ∧ a.η s ∈ QuantumZipper.H} := by
  rw [← closure_Ioo ht0.ne]
  refine closure_minimal (fun s hs => ?_) isClosed_closure
  rw [mem_closure_iff_nhds]
  intro u hu
  obtain ⟨l, r, hlr, hsub⟩ := (mem_nhds_iff_exists_Ioo_subset' ⟨0, hs.1⟩ ⟨t, hs.2⟩).1 hu
  have h1 : s < min r t := lt_min hlr.2 hs.2
  obtain ⟨z, hz, hzH⟩ := Supp9D.exists_mem_H_of_isGeneratingTrace hg.1 hW.continuousOn h0 h1
    ((ENNReal.coe_le_coe.2 (min_le_right r t)).trans_lt ht)
  exact ⟨z, hsub ⟨hlr.1.trans hz.1, hz.2.trans_le (min_le_left _ _)⟩,
    hz.2.trans_le (min_le_right _ _), hzH⟩

/-- The trace up to `t` lies in the ball given by the two gaps. -/
theorem track_subset_closedBall (hg : a.generated) (hW : Continuous a.W) (h0 : a.W 0 = 0)
    {b : ℝ} (hb : 0 ≤ b) {t : ℝ≥0} (ht0 : 0 < t) (ht : (t : ℝ≥0∞) < a.life) :
    a.track t ⊆ Metric.closedBall 0 (7 / 4 * gapSum a.W b t) := by
  have hη := N4_3Start.eta_continuous hg
  have h1 : QuantumZipper.fwdHull (fun s : ℝ => a.W s.toNNReal) t ⊆
      Metric.closedBall 0 (7 / 4 * gapSum a.W b t) := by
    refine (QuantumZipper.CaraR.fwdHull_subset_closedBall (hW.comp continuous_real_toNNReal)
      (NNReal.coe_pos.2 ht0) (M := gapSum a.W b t) fun r hr => ?_).trans
      (Metric.closedBall_subset_closedBall ?_)
    · exact (abs_le_gapSum hW h0 hb _).trans
        (gapSum_mono hW b (Real.toNNReal_le_iff_le_coe.2 hr.2))
    · linarith [four_sqrt_le_gapSum hW b t]
  obtain ⟨⟨z, -, hz⟩, -⟩ := hg.1.2.2 t ht
  have h2 : ∀ s ≤ t, a.η s ∈ QuantumZipper.H →
      a.η s ∈ QuantumZipper.fwdHull (fun s : ℝ => a.W s.toNNReal) t := by
    intro s hs hsH
    by_contra hn
    have h3 : a.η s ∈ QuantumZipper.H \
        QuantumZipper.fwdHull (fun s : ℝ => a.W s.toNNReal) t := ⟨hsH, hn⟩
    rw [← hz] at h3
    exact (connectedComponentIn_subset _ _ h3).2 ⟨s, ⟨zero_le, hs⟩, rfl⟩
  have h4 : Icc 0 t ⊆ a.η ⁻¹' Metric.closedBall 0 (7 / 4 * gapSum a.W b t) :=
    (dense_interior hg hW h0 ht0 ht).trans
      (closure_minimal (fun s hs => h1 (h2 s hs.1.le hs.2)) (Metric.isClosed_closedBall.preimage hη))
  exact image_subset_iff.2 h4

theorem finiteTrace_segment (hg : a.generated) (t : ℝ≥0) :
    (a.segment t).finiteTrace = a.track t := by
  unfold Curve.finiteTrace
  rw [trace_segment_generated hg]
  exact preimage_image_eq _ pt_injective

end Trace

end IGBlueprint.Lib.N10_6
