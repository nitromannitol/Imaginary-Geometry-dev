import IGBlueprint.Lib.N4_6PhysicalContinuation
import IGBlueprint.Lib.N4_6PathTip
import IGBlueprint.Lib.N4_6LiftDense

/-! The restarted generating stage enters the common receiving component
arbitrarily soon after its opening, because its actual interior tips are
dense and the tip zipping identity preserves their physical values. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N4_6InitialEntry

open IGBlueprint IGBlueprint.Lib.N4_6PhysicalRun IGBlueprint.Lib.N4_6PostPhys
open IGBlueprint.Lib.N4_6ClockAlive IGBlueprint.Lib.N4_6PrefixGeom
open IGBlueprint.Lib.N4_6PathTip IGBlueprint.Lib.N4_6LiftDense
open IGBlueprint.Lib.StrongMarkov IGBlueprint.Lib.N2_8

/-- An actual restarted generating stage whose post-stop half-ball maps into
one receiving component provides an interior entry in every sufficiently
short positive original-clock interval after that stop. -/
theorem continuation_enters {C : Cap} {A : BankView} {a b : Stage}
    (ha : a.generated) (hb : b.generated) (hWa : Continuous a.W) (hWb : Continuous b.W)
    (ha0 : a.W 0 = 0) (hb0 : b.W 0 = 0) (hsa : SimpleStage a)
    {t : ℝ≥0} (ht0 : 0 < t) (htL : (t : ℝ≥0∞) < a.life)
    (hl : b.life = a.life-t)
    (hshift : ∀ s : ℝ≥0, (s : ℝ≥0∞) < b.life → b.W s = a.W (t+s)-a.W t)
    {L : Set ℂ} {r : ℝ} (hr : 0 < r)
    (hPm : MapsTo (postPhys C A a t) (ball (0 : ℂ) r ∩ H) L)
    {q : ℝ} (htq : cl a t < q) :
    ∃ τ ∈ Ioc (cl a t) q, bankRun C A a.path τ ∈ L := by
  have hη := N2_5.continuous_eta_of_generated hb
  have hη0 := hb.1.1
  have hsmall : ∀ᶠ s in 𝓝 (0 : ℝ≥0), b.η s ∈ ball (0 : ℂ) r := by
    have h := (hη.continuousAt (x := 0)).tendsto
    rw [hη0] at h
    exact h.eventually (ball_mem_nhds _ hr)
  have hcc : Continuous (fun s : ℝ≥0 => cl a (t+s)) := (continuous_cl a).comp (continuous_const.add continuous_id)
  have htime : ∀ᶠ s in 𝓝 (0 : ℝ≥0), cl a (t+s) < q := by
    have h := (hcc.continuousAt (x := 0)).tendsto
    simp only [add_zero] at h
    exact h.eventually (Iio_mem_nhds htq)
  obtain ⟨δ,hδ,hδ'⟩ := Metric.eventually_nhds_iff.1 (hsmall.and htime)
  have hlb : 0 < b.life := by rw [hl]; exact tsub_pos_of_lt htL
  obtain ⟨u,hu0,huL⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hlb
  let d : ℝ≥0 := min u ⟨δ/2,by positivity⟩
  have hd : 0 < d := lt_min (ENNReal.coe_pos.1 hu0) (show 0 < (⟨δ/2,by positivity⟩ : ℝ≥0) from by change 0 < δ/2; positivity)
  have hdL : (d : ℝ≥0∞) < b.life := (ENNReal.coe_le_coe.2 (min_le_left _ _)).trans_lt huL
  obtain ⟨s,hs,hsH⟩ := exists_interior_between hb hWb hb0 hd hdL
  have hsL : (s : ℝ≥0∞) < b.life := (ENNReal.coe_le_coe.2 hs.2.le).trans_lt hdL
  have hsδ : dist s (0 : ℝ≥0) < δ := by
    change dist (s : ℝ) 0 < δ
    rw [Real.dist_eq,sub_zero,abs_of_nonneg s.coe_nonneg]
    have hsd : (s : ℝ) ≤ d := hs.2.le
    have hdδ : (d : ℝ) ≤ δ/2 := min_le_right _ _
    linarith
  obtain ⟨hsr,hsq⟩ := hδ' hsδ
  have hts : ((t+s : ℝ≥0) : ℝ≥0∞) < a.life := by
    rw [ENNReal.coe_add,add_comm]
    apply lt_tsub_iff_right.1
    simpa only [hl] using hsL
  have hLa := clock_raw_pos_alive ha hWa ha0 (zero_le.trans_lt htL)
  have hcl := cl_strict ha hsa hLa htL hts (by linarith [show 0 < s from hs.1] : t < t+s)
  refine ⟨cl a (t+s),⟨hcl,hsq.le⟩,?_⟩
  rw [bankRun,run_cl_eq ha hLa,← tip_eq_before ha hb hWa hWb ha0 hb0 ht0 hl hshift hsL]
  exact hPm ⟨hsr,hsH⟩

end IGBlueprint.Lib.N4_6InitialEntry
