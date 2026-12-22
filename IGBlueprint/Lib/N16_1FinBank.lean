import IGBlueprint.Lib.N15_5FinRay
import IGBlueprint.Lib.LiftedFuture
import IGBlueprint.Lib.N6_4FinStage
import IGBlueprint.Lib.N7_3FinTrav
import InteractingSLE.Spec.Sec5.Prop49QExitMainNR
import InteractingSLE.Spec.Supplement.BHMeanReal

/-!
# Node 16.1: the chart of the rest of the path at its first visit of a negative point

`Banks`: boundary values of the chart `ψ` of the remaining domain at the first visit of `-x`, for a path which
has not met the positive axis: the negative axis goes to `(-∞,-x)`, the axis beyond `ℓ` to `(0,∞)`, `ℓ` to `0`,
and the interval `(0,ℓ)` to points which are not free boundary points.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N16_1Fin

open IGBlueprint IGBlueprint.Lib.StrongMarkov IGBlueprint.Lib.LiftedFuture
open InteractingSLE InteractingSLE.MartChar.RealFlow
open QuantumZipper (Hbar fwdMapInv fwdHull)

/-- Every value above the right image is attained by a live point. -/
theorem attain {V : ℝ → ℝ} (hV : Continuous V) {t x c : ℝ} (ht : 0 ≤ t) (h : rightImg V x t < c) :
    ∃ y > x, Alive V y t ∧ gImg V y t = c := by
  obtain ⟨y₁, hxy, hal, hlt⟩ := exists_lt_of_rightImg_lt hV ht h
  set y₀ := max y₁ c
  have h10 : y₁ ≤ y₀ := le_max_left _ _
  have hal' : ∀ y, y₁ ≤ y → Alive V y t := fun y hy => hal.of_le hV hy ht
  have hcont : ContinuousOn (fun y => gImg V y t) (Icc y₁ y₀) := by
    refine (LipschitzOnWith.of_dist_le_mul (K := 1) fun a ha b hb => ?_).continuousOn
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul]
    exact abs_gImg_sub_le hV ht (hal' _ hb.1) (hal' _ ha.1)
  obtain ⟨y, hy, hyg⟩ := intermediate_value_Icc h10 hcont
    (show c ∈ Icc (gImg V y₁ t) (gImg V y₀ t) from
      ⟨hlt.le, (le_max_right _ _).trans ((hal' y₀ h10).le_gImg hV ht)⟩)
  exact ⟨y, hxy.trans_le hy.1, hal' y hy.1, hyg⟩

variable {a : Stage} {t : ℝ≥0}

/-- The stage's trace, on real times. -/
theorem good_trace (ha : a ∈ GoodSt) :
    IsLoewnerTrace a.toDrive.realDriver (fun s : ℝ => a.η s.toNNReal) :=
  isLoewnerTrace_of_isGeneratingTrace (ha.2.1 ▸ ha.1.1)

theorem good_traceLT (ha : a ∈ GoodSt) (T : ℝ) :
    IsLoewnerTraceLT a.toDrive.realDriver T (fun s : ℝ => a.η s.toNNReal) := by
  have h := good_trace ha
  exact ⟨h.1, h.2.1.mono Ico_subset_Ici_self, fun u hu _ => h.2.2 u hu⟩

/-- The boundary extension of the inverse map. -/
def bext (a : Stage) (t : ℝ≥0) (z : ℂ) : ℂ :=
  extendFrom QuantumZipper.H (fwdMapInv a.toDrive.realDriver t) z

theorem seg_real (ha : a ∈ GoodSt) (ht : 0 < t) (v : ℝ) :
    segChart (a.segment t) (realPt v) = pt (bext a t v) := by
  have hsm : realPt v ∈ closure half := N9_8.realPt_mem_closure_half v
  rw [segChart_spec ha ht hsm, zipChart_eq_uz ha ht hsm]
  exact N4_6Zip.uzChart_coe_of_mem (by simp [Hbar] : (v : ℂ) ∈ Hbar)

theorem continuous_bext (ha : a ∈ GoodSt) : Continuous fun v : ℝ => bext a t v := by
  have h := ((good_trace ha).hasBdryLimits (realDriver_cont ha.2.2.1.1) (realDriver_zero' ha.2.2.2)
    (NNReal.coe_nonneg t)).continuousOn
  exact h.comp_continuous Complex.continuous_ofReal fun v => by simp [Hbar]

/-- **The left bank.** -/
theorem left_bank (ha : a ∈ GoodSt) (ht : 0 < t) {x : ℝ} (hx : 0 < x) (hxt : a.η t = ((-x : ℝ) : ℂ))
    (hfirst : ∀ s < t, a.η s ≠ ((-x : ℝ) : ℂ)) {v : ℝ} (hv : v < 0) :
    ∃ y < -x, segChart (a.segment t) (realPt v) = realPt y := by
  have hW := realDriver_cont ha.2.2.1.1
  have hW0 := realDriver_zero' ha.2.2.2
  have ht' : (0 : ℝ) < t := NNReal.coe_pos.2 ht
  have hη := good_traceLT ha (t + 1)
  have e0 : a.η (t : ℝ).toNNReal = ((-x : ℝ) : ℂ) := by rw [Real.toNNReal_coe]; exact hxt
  have hf : ∀ u ∈ Ico (0 : ℝ) t, a.η u.toNNReal ≠ ((-x : ℝ) : ℂ) := fun u hu =>
    hfirst _ (by rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hu.1]; exact hu.2)
  obtain ⟨-, hacc⟩ := N4_6ForwardBank.left_record_access hW hW0 hη ht' (by linarith)
    (neg_neg_of_pos hx) e0 hf
  have hη' := Theorem14.SB.Vo.isLoewnerTraceLT_reflect hη
  have hrec := Theorem14.SB.Vr.rightImg_eq_iff_at_first_visit_pt hW.neg (by simp [hW0]) hη'
    ht' (by linarith) hx (by
      show LP.reflectC (a.η (t : ℝ).toNNReal) = _
      rw [e0]; apply Complex.ext <;> simp [LP.reflectC]) (fun r hr he => hf r hr (by
      have hh1 := congrArg Complex.re he
      have hh2 := congrArg Complex.im he
      simp [LP.reflectC] at hh1 hh2
      refine Complex.ext ?_ ?_
      · simp; linarith
      · simpa using hh2)) x
  obtain ⟨y, hy, hal, hyg⟩ := attain hW.neg ht'.le
    (show rightImg (-a.toDrive.realDriver) x t < -a.toDrive.realDriver t - v by
      rw [hrec.2 le_rfl]; show -_ < _; linarith)
  refine ⟨-y, neg_lt_neg hy, ?_⟩
  rw [seg_real ha ht]
  have h := (hacc (-y) (neg_lt_neg hy)).2
  rw [neg_neg, rightImg_eq_gImg hW.neg ht'.le hal, hyg] at h
  have e : -(-a.toDrive.realDriver t - v) - a.toDrive.realDriver t = v := by ring
  rw [e] at h
  exact congrArg pt h

section Right

variable (halive : ∀ y > 0, Alive a.toDrive.realDriver y t)

/-- The right end of the image of the tip and the hull. -/
def ell (a : Stage) (t : ℝ≥0) : ℝ := rightImg a.toDrive.realDriver 0 t - a.toDrive.realDriver t

include halive in
theorem bext_live (ha : a ∈ GoodSt) {y : ℝ} (hy : 0 < y) :
    bext a t ((gImg a.toDrive.realDriver y t - a.toDrive.realDriver t : ℝ) : ℂ) = y := by
  have hW := realDriver_cont ha.2.2.1.1
  have hW0 := realDriver_zero' ha.2.2.2
  have hB := (good_trace ha).hasBdryLimits hW hW0 (NNReal.coe_nonneg t)
  have he := Sec7.SideHeight.extendFrom_eq_of_isForwardSol' hB hW hW0 (NNReal.coe_nonneg t)
    (by simp [Hbar] : (y : ℂ) ∈ Hbar) (WangWu.isForwardSol_of_alive hW (halive y hy))
  have : gImg a.toDrive.realDriver y t - a.toDrive.realDriver t = cflow a.toDrive.realDriver y t := by
    unfold gImg; ring
  rw [this]
  exact he

include halive in
/-- **The right bank.** -/
theorem right_bank (ha : a ∈ GoodSt) (ht : 0 < t) {v : ℝ} (hv : ell a t < v) :
    ∃ y > 0, segChart (a.segment t) (realPt v) = realPt y := by
  have hW := realDriver_cont ha.2.2.1.1
  obtain ⟨y, hy, -, hyg⟩ := attain hW (NNReal.coe_nonneg t) (x := 0) (c := v + a.toDrive.realDriver t)
    (by unfold ell at hv; linarith)
  refine ⟨y, hy, ?_⟩
  have h := bext_live halive ha hy
  rw [hyg, add_sub_cancel_right] at h
  rw [seg_real ha ht, h]
  rfl

include halive in
theorem zero_bank (ha : a ∈ GoodSt) (ht : 0 < t) :
    segChart (a.segment t) (realPt (ell a t)) = pt 0 := by
  have hW := realDriver_cont ha.2.2.1.1
  have ht0 := NNReal.coe_nonneg t
  rw [seg_real ha ht]
  refine congrArg pt ?_
  have h1 : Tendsto (fun v : ℝ => bext a t v) (𝓝[>] ell a t) (𝓝 (bext a t (ell a t))) :=
    ((continuous_bext ha).tendsto _).mono_left nhdsWithin_le_nhds
  refine tendsto_nhds_unique h1 ?_
  rw [Metric.tendsto_nhds]
  intro ε hε
  have h2 : ell a t < gImg a.toDrive.realDriver (ε / 2) t - a.toDrive.realDriver t := by
    have h3 := rightImg_le_gImg hW ht0 (show (0 : ℝ) < ε / 4 by linarith) (halive _ (by linarith))
    have h4 := (cflow_lt_and_sub_le hW (halive (ε / 4) (by linarith))
      (show ε / 4 < ε / 2 by linarith) ht0 ⟨ht0, le_rfl⟩).1
    unfold ell gImg at *
    linarith
  filter_upwards [Ioo_mem_nhdsGT h2] with v hv
  obtain ⟨y, hy, -, hyg⟩ := attain hW ht0 (x := 0) (c := v + a.toDrive.realDriver t)
    (by have := hv.1; unfold ell at this; linarith)
  have h := bext_live halive ha hy
  rw [hyg, add_sub_cancel_right] at h
  rw [h, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy]
  by_contra hn
  have h4 := (cflow_lt_and_sub_le hW (halive (ε / 2) (by linarith))
      (show ε / 2 < y by linarith) ht0 ⟨ht0, le_rfl⟩).1
  have := hv.2
  unfold gImg at *
  linarith

end Right

/-- The real points between are not free. -/
theorem mid_bank (ha : a ∈ GoodSt) (ht : 0 < t) {v y : ℝ} (hv : v ∈ Ioo 0 (ell a t)) (hy : y ≠ 0)
    (h : segChart (a.segment t) (realPt v) = realPt y) :
    (y : ℂ) ∈ closure (fwdHull a.toDrive.realDriver t) := by
  have hW := realDriver_cont ha.2.2.1.1
  have hW0 := realDriver_zero' ha.2.2.2
  have ht0 := NNReal.coe_nonneg t
  by_contra hn
  obtain ⟨u, hu⟩ := Supp8.BHMean.exists_isForwardSol_of_notMem_closure hW hW0 ht0 hn hy
  rw [seg_real ha ht] at h
  rcases Sec5.Prop49Exit.coord_of_extendFrom_alive hW hW0 (good_trace ha) ht0
    (OnePoint.coe_injective h) hu with ⟨h1, h2, h3⟩ | ⟨-, h2⟩
  · have h4 := rightImg_le_gImg hW ht0 h1 h2
    have := hv.2
    unfold ell at this
    linarith
  · linarith [hv.1]

/-- **The boundary values of the chart of the remaining domain.** -/
structure Banks (X : Curve) (x : ℝ) (ψ : SphereMap) (U : Region) (ℓ : ℝ) : Prop where
  comp : IsComp (half \ X.trace) U
  chart : ChordChart ψ U (realPt (-x)) pole
  left : ∀ v < 0, ∃ y < -x, ψ (realPt v) = realPt y
  right : ∀ v > ℓ, ∃ y > 0, ψ (realPt v) = realPt y
  zero : ψ (realPt ℓ) = pt 0
  finite : ∀ v, ψ (realPt v) ≠ pole
  mid : ∀ v ∈ Ioo 0 ℓ, ψ (realPt v) ≠ pt 0 → ∀ N, IsOpen N → ψ (realPt v) ∈ N → ¬ N ∩ half ⊆ U

theorem banks (ha : a ∈ GoodSt) (ht : 0 < t) {x : ℝ} (hx : 0 < x) (hxt : a.η t = ((-x : ℝ) : ℂ))
    (hfirst : ∀ s < t, a.η s ≠ ((-x : ℝ) : ℂ))
    (halive : ∀ y > 0, Alive a.toDrive.realDriver y t) :
    ∃ U, Banks (a.segment t) x (segChart (a.segment t)) U (ell a t) := by
  obtain ⟨U, hU, hc⟩ := segChart_chord ha ht
  have hfin : (a.segment t).finish = realPt (-x) := by
    rw [N6_4Fin.finish_segment ha ht, hxt]
    rfl
  rw [hfin] at hc
  refine ⟨U, hU, hc, fun v hv => left_bank ha ht hx hxt hfirst hv, fun v hv => right_bank halive ha ht hv,
    zero_bank halive ha ht, fun v h => ?_, fun v hv h0 N hN hvN hNU => ?_⟩
  · rw [seg_real ha ht] at h
    exact OnePoint.coe_ne_infty _ h
  have hbd : ∀ p ∈ U, ∃ z ∈ H, p = segChart (a.segment t) (pt z) := by
    intro p hp
    obtain ⟨_, ⟨z, hz, rfl⟩, rfl⟩ := hc.1.1.2.2.1.surjOn hp
    exact ⟨z, hz, rfl⟩
  have hsm : realPt v ∈ closure half := N9_8.realPt_mem_closure_half v
  have hnU : segChart (a.segment t) (realPt v) ∉ U := by
    intro hp
    obtain ⟨z, hz, e⟩ := hbd _ hp
    rw [segChart_spec ha ht hsm, segChart_spec ha ht (subset_closure ⟨z, hz, rfl⟩)] at e
    exact zipChart_ne ha ht hsm (N7_3Fin.realPt_not_half v) hz e
  have hcl : segChart (a.segment t) (realPt v) ∈ closure half := by
    have h1 := hc.1.2.image_closure (mem_image_of_mem _ hsm)
    rw [hc.1.1.2.2.1.image_eq] at h1
    refine closure_mono ?_ h1
    obtain ⟨w, -, rfl⟩ := hU
    exact (connectedComponentIn_subset _ _).trans sdiff_subset
  rcases N5_2Fin.closure_half_cases' hcl with h | h | ⟨y, h⟩
  · exact hnU (hNU ⟨hvN, h⟩)
  · rw [seg_real ha ht] at h
    exact OnePoint.coe_ne_infty _ h
  · have hy : y ≠ 0 := by
      rintro rfl
      exact h0 (h.trans N7_3Fin.realPt_zero)
    have h1 := mid_bank ha ht hv hy h
    rw [h] at hvN
    have hN' : IsOpen (pt ⁻¹' N) := hN.preimage OnePoint.continuous_coe
    obtain ⟨w, hwN, hwK⟩ := mem_closure_iff.1 h1 _ hN' hvN
    have hwH : w ∈ H := hwK.1
    obtain ⟨z, hz, e⟩ := hbd _ (hNU ⟨hwN, w, hwH, rfl⟩)
    rw [segChart_spec ha ht (subset_closure ⟨z, hz, rfl⟩), (zipChart_spec ha ht).2 z hz] at e
    have h2 := QuantumZipper.RS.fwdMapInv_mem_compl_fwdHull (realDriver_cont ha.2.2.1.1)
      (realDriver_zero' ha.2.2.2) (NNReal.coe_nonneg t) hz
    have e' : w = fwdMapInv a.toDrive.realDriver t z := OnePoint.coe_injective e
    rw [e'] at hwK
    exact h2.2 hwK

end IGBlueprint.Lib.N16_1Fin
