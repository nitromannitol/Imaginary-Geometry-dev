import IGBlueprint.Lib.N80_3FinColPts
import IGBlueprint.Lib.N80_3FinClkOne

/-!
# Node 80.3: `ChartStep`, the ray of the stub and the room around it

`rides`: the ray of the stub reads the force mark at a distance in `(0, 2π)` below its driver (the boundary angle of the inner edge is strictly
monotone and turns once per period). `wide_of`: if the capacity is small against a disk in the outer region, the exterior map sends the collar
into the outer region (Koebe). `one_cut` says that the capacity is small when the modulus is large.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex Metric Function
open scoped Real

namespace IGBlueprint.Lib.N80_3Fin.Cht

open N77_4Cht (openStrip)
open Edg Clk Col
open QuantumZipper.CA.Koebe (koebeCovConst)

theorem koebe_pos : 0 < koebeCovConst := by unfold koebeCovConst; norm_num

/-- What the ray reads at a height of the inner edge. -/
theorem reads_edge {I : AnnularCut} (hI : I.marked) {e : PlaneRay} {A : ℂ → ℂ} (hm : 1 ≤ I.modulus) (hA : Uni I.modulus A)
    (hAe : ∀ w ∈ openStrip I.modulus, exp (-A w) = gq e I.time (Pl I w)) (y : ℝ) :
    Tendsto (fun w => value (e.j I.time (I.logPoint w))) (𝓝[I.openStrip] ((y : ℂ) * Complex.I)) (𝓝 (cis (-bdry I.modulus A y))) := by
  have e1 : cis (-bdry I.modulus A y) = exp (-((bdry I.modulus A y : ℂ) * Complex.I)) := by unfold cis; push_cast; ring_nf
  rw [e1]
  refine ((continuous_exp.tendsto _).comp (hA.pre.tendsto hm y).neg).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with w hw
  show exp (-A w) = _
  rw [hAe w hw, gq, (pt_Pl hI hw).1]

/-- **First clause.** -/
theorem rides {I : AnnularCut} (hI : I.marked) (hs : I.separated) (hm : 1 ≤ I.modulus) : ∃ (e : PlaneRay) (x : ℝ), Rides I e x := by
  obtain ⟨e, he, hst, ht⟩ := hI.2.2.2.2.2.2.2.1
  obtain ⟨A, hA, hAe⟩ := inner_uni hI he hst hm
  have hr := reads_edge hI hm hA hAe
  have hmono := hA.pre.strictMono hm
  have h1 : I.driver < I.force := by linarith [hs.1]
  have h2 : I.force < I.driver + 2 * π := by have := hs.2; unfold fullTurn at this; linarith
  have h3 := hmono h2
  rw [hA.bdry_add hm] at h3
  have : (𝓝[I.openStrip] ((I.driver : ℂ) * Complex.I)).NeBot := near_edge hm I.driver
  have h4 : cis (e.w I.time) = cis (-bdry I.modulus A I.driver) := tendsto_nhds_unique ht (hr I.driver)
  refine ⟨e, bdry I.modulus A I.force - bdry I.modulus A I.driver, he, hst, ht,
    ⟨sub_pos.2 (hmono h1), by unfold fullTurn; linarith⟩, ?_⟩
  have h5 : cis (e.w I.time - (bdry I.modulus A I.force - bdry I.modulus A I.driver)) = cis (-bdry I.modulus A I.force) := by
    have hadd : ∀ a b : ℝ, cis (a + b) = cis a * cis b := fun a b => by unfold cis; rw [← exp_add]; push_cast; ring_nf
    rw [sub_eq_add_neg, hadd, h4, ← hadd]; congr 1; ring
  unfold readsForce
  rw [h5]; exact hr I.force

/-- Koebe: away from 0 the reciprocal exterior chart is bounded below by a multiple of `exp (-t)`. -/
theorem recip_lower {e : PlaneRay} (he : e.generated) (t : ℝ) {z : ℂ} {r : ℝ} (hr : r ≤ ‖z‖) (hz : ‖z‖ < 1) :
    koebeCovConst * r * Real.exp (-t) ≤ ‖N21_3.recipChart (e.inv t) z‖ := by
  by_contra hc
  have hf := rec_disk he t
  have h0 := N74_1Ray.zero_mem_trace e t
  have hd := N21_3.differentiableOn_recipChart hf h0
  have hi := N21_3.injOn_recipChart hf h0
  have hsub : ball (0 : ℂ) r ⊆ ball 0 1 := ball_subset_ball (hr.trans hz.le)
  have h1 := QuantumZipper.CA.Koebe.ball_subset_image_koebe (hd.mono hsub) (hi.mono hsub)
  have hder : deriv (N21_3.recipChart (e.inv t)) 0 = (Real.exp (-t) : ℂ) := hf.2.2
  rw [hder, N21_3.recipChart_zero hf, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le] at h1
  obtain ⟨v, hv, h2⟩ := h1 (mem_ball_zero_iff.2 (not_le.1 hc))
  have h3 := hi (hsub hv) (mem_ball_zero_iff.2 hz) h2
  rw [h3, mem_ball_zero_iff] at hv
  linarith

theorem hole_pos : 0 < hole := by unfold hole; positivity

/-- **Second clause**, from a bound on the capacity. -/
theorem wide_of {I : AnnularCut} {e : PlaneRay} (he : e.generated) (hst : I.stub = e.prefixTo I.time) {r : ℝ}
    (hball : ∀ p : ℂ, ‖p‖ < r → pt p ∈ I.outer.region) (ht : 1 < koebeCovConst * (hole / 2) * Real.exp (-I.time) * r) : Wide I e := by
  intro z hz hz1
  have hf := rec_disk he I.time
  have h0 : z ≠ 0 := fun h => by rw [h, norm_zero] at hz; linarith [hole_pos]
  have hzp : z ∈ (N21_3.puncDisc : Set ℂ) := ⟨mem_ball_zero_iff.2 hz1, h0⟩
  have h1 : pt (N21_3.chart (e.inv I.time) z) ∈ unboundedComp (e.trace I.time) := (N21_3.isConformalBijection_chart hf).2.mapsTo hzp
  rw [N21_3.chart_spec hf hzp]
  refine ⟨hball _ ?_, fun h => ?_⟩
  · have h2 := recip_lower he I.time hz hz1
    rw [N21_3.recipChart_eq hf hzp, norm_inv] at h2
    have hk := koebe_pos
    have hh := hole_pos
    have h3 : 0 < koebeCovConst * (hole / 2) * Real.exp (-I.time) := by positivity
    have h4 := inv_anti₀ h3 h2
    rw [inv_inv] at h4
    refine h4.trans_lt ?_
    rw [inv_lt_iff_one_lt_mul₀ h3]; linarith
  · rw [fill_eq he hst] at h; exact h h1

/-- The outer region contains a disk around 0. -/
theorem exists_room {M : OuterObservation} (hM : M.good) : ∃ r > 0, ∀ p : ℂ, ‖p‖ < r → pt p ∈ M.region := by
  have h0 : pt 0 ∈ M.region := by
    have h := (pt_Xm hM (mem_ball_self one_pos)).1 ▸ (pt_Xm hM (mem_ball_self one_pos)).2
    rwa [hM.2.2.1] at h
  have ho : IsOpen (pt ⁻¹' M.region) := (ext_disk hM).1.2.1.1.preimage OnePoint.continuous_coe
  obtain ⟨r, hr, h⟩ := Metric.isOpen_iff.1 ho 0 h0
  exact ⟨r, hr, fun p hp => h (mem_ball_zero_iff.2 hp)⟩

/-- **`ChartStep` of node 80.3.** -/
theorem chartStep : ChartStep := by
  intro M hM
  obtain ⟨r, hr, hball⟩ := exists_room hM
  obtain ⟨s, hs, hcut⟩ := one_cut hM
  set c : ℝ := koebeCovConst * (hole / 2) * r with hc
  have hc0 : 0 < c := by have := koebe_pos; have := hole_pos; positivity
  set d := Real.log ‖deriv (Xm M) 0‖ with hd
  refine ⟨max s (d + 1 - Real.log c), fun I hI hsep hO hsI => ?_⟩
  have h1 : s ≤ I.modulus := (le_max_left _ _).trans hsI
  have h2 : d + 1 - Real.log c ≤ I.modulus := (le_max_right _ _).trans hsI
  obtain ⟨e, x, hR⟩ := rides hI hsep (by linarith [Real.pi_gt_three])
  refine ⟨e, x, hR, wide_of hR.1 hR.2.1 (by rw [hO]; exact hball) ?_⟩
  have h3 := (abs_le.1 (hcut I e hI hO hR.1 hR.2.1 h1)).2
  have h4 : 1 < Real.exp (Real.log c + -I.time) := Real.one_lt_exp_iff.2 (by linarith)
  rw [Real.exp_add, Real.exp_log hc0] at h4
  calc 1 < _ := h4
    _ = _ := by rw [hc]; ring

end IGBlueprint.Lib.N80_3Fin.Cht
