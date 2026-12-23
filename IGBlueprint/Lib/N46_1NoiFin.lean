import IGBlueprint.Lib.N46_1NoiSame
import IGBlueprint.Lib.N46_1NoiEvt
import IGBlueprint.Lib.N25_6FinRed
import IGBlueprint.Lib.N28_2P1Bank

/-!
# Node 46.1, the piece `arc_noise`

The field of the lower wall in its exterior chart, minus the mean of its record, is a zero boundary free field at every natural capacity time, for one
fixed choice of the index; so its bank tests vanish in all arc charts of the disk at one event.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N46_1Noise

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N40_2Rep LQGMetric
open IGBlueprint.Lib.N29_1 (cutExteriorField)
open SupercriticalConformalCovariance SupercriticalConformalCovariance.ZBConformal

/-- A mean which is continuous inside cancels exactly in the chart. -/
theorem pull_cancel {U V : Window} {f : ℂ → ℂ} {m : ℂ → ℝ} (hd : DifferentiableOn ℂ f (points V)) (hi : InjOn f (points V))
    (hm : MapsTo f (points V) (points U)) (hc : ContinuousOn m (points U)) (h : Fld U) :
    pullAdd V f (fun z => -m (f z)) (h + regular U m) = pullAdd V f (fun _ => 0) h := by
  let W : Window := ⟨f '' points V, SmallGammaGeodesics.CC.isOpen_image_conf V.isOpen hd hi⟩
  have hW : W ≤ U := image_subset_iff.2 hm
  have hF : IsConformalBijection f V W := ⟨hd, hi.bijOn_image⟩
  have hb : ContinuousOn (fun z => -m (f z)) (points V) := (hc.comp hd.continuousOn hm).neg
  refine N25_2.fld_ext fun φ => ?_
  rw [← N25_6Fin.pullAdd_restr hd hi hF.2.mapsTo hW hb, ← N25_6Fin.pullAdd_restr hd hi hF.2.mapsTo hW continuousOn_const,
    N9_5Fin.pull_eq hF hb, N9_5Fin.pull_eq hF continuousOn_const]
  rw [N2_3R.restrictField_apply hW, N2_3R.restrictField_apply hW]
  show h (asTest U (confPushTest hF φ)) + regular U m (asTest U (confPushTest hF φ)) + _ = h (asTest U (confPushTest hF φ)) + _
  rw [N25_2.regular_apply (hc.locallyIntegrableOn U.isOpen.measurableSet)]
  have h1 : ∫ z, m z * asTest U (confPushTest hF φ) z = ∫ z, m (f z) * φ z := by
    rw [N2_3.coe_asTest _ ((confPushTest hF φ).tsupport_subset.trans hW)]
    exact integral_mul_confPushTest hF φ m
  rw [h1]
  simp only [neg_mul, zero_mul, integral_neg, integral_zero]
  ring

/-- The wall field is noise plus the mean of its record, at all natural times. -/
theorem ae_wall {p : Seed} {K : ℝ} (hp : p.sector K) {E : Set DiskField} (hE : MeasurableSet E)
    (hEa : ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {g : Ω → DiskField}, IsZeroBoundaryGFF dWin g P → ∀ᵐ sample ∂P, g sample ∈ E) :
    ∀ᵐ x ∂wpField p.r, ∀ s : ℕ, ∃ N ∈ E,
      wallField p x.rep s = restrictField punctured (N + regular dWin (wallMean p x.rep s)) := by
  have hg := hp.2.2.1
  have hr := N21_2.seed_r_pos hg
  have hV := planeVersion_spec hg (sector_q_lt hp)
  have h1 := ae_same hp hE hEa
  rw [N29_2Closed.entrance_eq_map hg hV] at h1
  have h2 := ae_of_ae_map (hV.1.prodMk measurable_id).aemeasurable h1
  rw [← N29_1.wpField_map_raise hg (π/2 * p.σ)] at h2
  have h3 := ae_of_ae_map (N29_1.measurable_modField_raise hr (π/2 * p.σ)).aemeasurable h2
  filter_upwards [h3, (originRay_spec hg (sector_q_lt hp) (π/2)).2] with h h4 h5
  obtain ⟨j, hj⟩ := N21_2.reduce_eq_iff.1 (N21_2.reduce_rep hr (h.raise (π/2 * p.σ)))
  simp only [id] at h4
  intro s
  have h6 : (originRay p (π/2) h.rep).aligned p (shift (h.raise (π/2 * p.σ)).rep (j * p.r)) := hj ▸ h5
  obtain ⟨N, hN, h7⟩ := h4 _ j h6 s
  refine ⟨N, hN, ?_⟩
  rw [← hj] at h7
  exact h7

theorem arc_noise (K : ℝ) (p : Seed) (hK : 8 ≤ K) (hp : p.sector K) :
    ∀ᵐ x ∂wpField p.r, ∀ s : ℕ, ∀ (r : ℚ) (φ : ℂ → ℂ), 0 < r → ArcChart r φ →
      (∀ w ∈ halfDisk r, φ w ≠ 0) →
      Tendsto (fun n => (pullAdd (hCap r) φ (fun w => -(wallMean p x.rep s (φ w)))
          (wallField p x.rep s)) (bankTest (hCap r) (bumpIn (Ioo (-(r:ℝ)/2) (r/2))) n))
        atTop (𝓝 0) := by
  obtain ⟨E, hE, hEa, hEv⟩ := exists_arc_event
  filter_upwards [ae_wall hp hE hEa] with x hx s r φ hr hφ h0
  obtain ⟨N, hN, hs⟩ := hx s
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hb := N28_2P1.bump_Ioo (a := -(r : ℝ) / 2) (b := r / 2) (by linarith)
  have hv := hEv N hN r φ hr hφ _ (⟨hb.1.sm, hb.1.cs, hb.2.trans (Ioo_subset_Ioo (by linarith) (by linarith))⟩ :
    Sm (Ioo (-(r : ℝ)) r) (bumpIn (Ioo (-(r : ℝ) / 2) (r / 2))))
  obtain ⟨ρ, hrρ, hd, hi, -, hup⟩ := hφ
  have hcap : points (hCap (r : ℝ)) = halfDisk r := N62_8Fin.cap_pts _
  have hsub : points (hCap (r : ℝ)) ⊆ ball 0 ρ := by
    rw [hcap]; exact inter_subset_right.trans (ball_subset_ball hrρ.le)
  have hD : MapsTo φ (points (hCap (r : ℝ))) (points dWin) := fun w hw => by
    rw [dpts]; exact mem_ball_zero_iff.2 (hup w (hsub hw) (hcap ▸ hw).1)
  have hP : MapsTo φ (points (hCap (r : ℝ))) (points punctured) := fun w hw => by
    rw [PlaneTurn.points_punctured]; exact ⟨dpts.subset (hD hw), h0 w (hcap ▸ hw)⟩
  have hm : ContinuousOn (wallMean p x.rep s) (points dWin) := contOn_harmonic _ p.q p.C
  have key : pullAdd (hCap r) φ (fun w => -(wallMean p x.rep s (φ w))) (wallField p x.rep s) = pullAdd (hCap r) φ (fun _ => 0) N := by
    have hc : ContinuousOn (fun w => -(wallMean p x.rep s (φ w))) (points (hCap (r : ℝ))) := (hm.comp (hd.mono hsub).continuousOn hD).neg
    rw [hs, N25_6Fin.pullAdd_restr (hd.mono hsub) (hi.mono hsub) hP punctured_le hc]
    exact pull_cancel (hd.mono hsub) (hi.mono hsub) hD hm N
  rw [key]
  exact hv

end IGBlueprint.Lib.N46_1Noise
