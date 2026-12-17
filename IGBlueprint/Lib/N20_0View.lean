import IGBlueprint.Lib.N20_0Generated
import IGBlueprint.Lib.N20_0TraceRead

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N20_0

/-- The driver of an actually generated plane ray is generated in every
reciprocal radial window, also in the unnormalized lift. -/
theorem exteriorGenerated_of_generated {a : PlaneRay} (ha : a.generated) : exteriorGenerated a.U := by
  intro s
  have he := radial_geometry_of_cis (inward_cis_exteriorDriver a s)
  refine ⟨?_, fun u => (diskGenerated_of_cis (inward_cis_exteriorDriver a s) u).1
    (((ha (s + u)).2.2.2 s (le_add_of_nonneg_right u.2)).2.2.2 u le_rfl).1⟩
  rw [← he.2.2.2]
  apply continuous_iff_continuousAt.2
  intro u
  let T := s + (u : ℝ) + 1
  have hs : s ≤ T := by dsimp [T]; linarith [u.2]
  have hu : u ∈ {v : ℝ≥0 | s + v ≤ T} := by dsimp [T]; linarith
  have h := ((ha T).2.2.2 s hs).2.2.1
  refine (h u hu).continuousAt ?_
  have hN : Iio (u + 1) ∈ 𝓝 u := Iio_mem_nhds (lt_add_one u)
  refine mem_of_superset hN ?_
  intro v hv
  change s + (v : ℝ) ≤ T
  have hv' : (v : ℝ) < u + 1 := by exact_mod_cast hv
  dsimp [T]; linarith

theorem cis_fracTurn_view (x : ℝ) : cis (fracTurn x) = cis x := by
  have h := Complex.norm_mul_exp_arg_mul_I (cis x)
  rw [norm_cis, Complex.ofReal_one, one_mul] at h
  exact h

/-- The principal lift chosen in `viewedAt` changes no circle-valued driver
coordinate. -/
theorem viewedAt_cis (a : PlaneRay) (s t : ℝ) : cis ((a.viewedAt s).U t) = cis (a.U (s + t)) := by
  change cis (fracTurn (a.U s) + (a.U (t + s) - a.U s)) = _
  rw [← cis_mul_cis, cis_fracTurn_view, cis_mul_cis]
  congr 1
  rw [add_comm t s]
  ring

theorem viewedAt_exteriorDriver_cis (a : PlaneRay) (s t : ℝ) (u : ℝ≥0) :
    cis (exteriorDriver (a.viewedAt s).U t u) = cis (exteriorDriver a.U (s + t) u) := by
  have hc (x : ℝ) : cis (-x) = (cis x)⁻¹ := by simp [cis, Complex.exp_neg]
  simp only [exteriorDriver, hc, viewedAt_cis, add_assoc]

/-- Changing the capacity origin and renormalizing the lift preserve the
finite radial geometry; the planar chart values are multiplied by exp(-s). -/
theorem viewedAt_finiteExteriorTip (a : PlaneRay) (s r t : ℝ) :
    finiteExteriorTip (a.viewedAt s).U r t = (Real.exp (-s) : ℂ) * finiteExteriorTip a.U (s + r) (s + t) := by
  have he := (radial_geometry_of_cis (viewedAt_exteriorDriver_cis a s r)).2.2.1
  have htime : s + t - (s + r) = t - r := by ring
  have hcis : cis (-(a.viewedAt s).U t) = cis (-a.U (s + t)) := by
    have hc (x : ℝ) : cis (-x) = (cis x)⁻¹ := by simp [cis, Complex.exp_neg]
    rw [hc, hc, viewedAt_cis]
  simp only [finiteExteriorTip, finiteExterior, he, htime, hcis]
  rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, neg_add_cancel_left]

set_option maxHeartbeats 600000 in
/-- The normalized law's deterministic view transformation is generated and
has the same measurable tip readout. -/
theorem generated_viewedAt {a : PlaneRay} (ha : a.generated) (s : ℝ) : (a.viewedAt s).generated := by
  let b := a.viewedAt s
  have hU : Continuous a.U := continuous_iff_continuousAt.2 fun t =>
    ((ha (t + 1)).2.1 t (show t ≤ t + 1 by linarith)).continuousAt (Iic_mem_nhds (by linarith))
  have hUb : Continuous b.U := by
    change Continuous (fun t => fracTurn (a.U s) + (a.U (t+s) - a.U s))
    exact continuous_const.add ((hU.comp (continuous_id.add continuous_const)).sub continuous_const)
  have hE := exteriorGenerated_of_generated ha
  have hEb : exteriorGenerated b.U := by
    intro r
    have he := radial_geometry_of_cis (viewedAt_exteriorDriver_cis a s r)
    refine ⟨?_, fun u => (diskGenerated_of_cis (viewedAt_exteriorDriver_cis a s r) u).2 ((hE (s + r)).2 u)⟩
    rw [he.2.2.2]
    exact (hE (s + r)).1
  have hX : ∀ t, b.X t ∈ Icc 0 (2 * π) := by intro t; exact ((ha (t+s)).2.2.2 (t+s) le_rfl).1
  have hgen := generated_of_exteriorGenerated hUb hEb hX
  have heη : exteriorTipM b.U = b.η := by
    obtain ⟨F, η, -, -, -, hlim, -⟩ := exists_exterior_tip_limit hUb hEb
    have he := exteriorTipM_eq hUb hEb hlim
    rw [he]
    funext t
    have h' : Tendsto (fun n : ℕ => finiteExteriorTip b.U (-(n : ℝ)) t) atTop (𝓝 (b.η t)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hExp : Tendsto (fun n : ℕ => 5 * Real.exp (-(n : ℝ))) atTop (𝓝 0) := by
        have h := (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)).const_mul 5
        simpa only [Function.comp_def, mul_zero] using h
      obtain ⟨M, hM⟩ := eventually_atTop.1 (hExp.eventually (Iio_mem_nhds hε))
      obtain ⟨N, hN⟩ := exists_nat_ge (-t)
      refine ⟨max M N, fun n hn => ?_⟩
      have ht : -(n : ℝ) ≤ t := by linarith [show (N : ℝ) ≤ n from Nat.cast_le.2 ((le_max_right _ _).trans hn)]
      have hb : b.η t = (Real.exp (-s) : ℂ) * a.η (s+t) := by
        change (Real.exp (-s) : ℂ) * a.η (t+s) = _
        rw [add_comm t s]
      rw [dist_eq_norm, show finiteExteriorTip b.U (-(n : ℝ)) t = _ from viewedAt_finiteExteriorTip a s (-(n : ℝ)) t,
        hb, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, norm_sub_rev]
      have h := trace_finiteExteriorTip_distance ha (show s + -(n : ℝ) ≤ s + t by linarith)
      have hk : Real.exp (-s) * (5 * Real.exp (s + -(n : ℝ))) = 5 * Real.exp (-(n : ℝ)) := by
        rw [show Real.exp (-s) * (5 * Real.exp (s + -(n : ℝ))) = 5 * (Real.exp (-s) * Real.exp (s + -(n : ℝ))) by ring,
          ← Real.exp_add, neg_add_cancel_left]
      exact ((mul_le_mul_of_nonneg_left h (Real.exp_pos _).le).trans_eq hk).trans_lt (hM _ ((le_max_left _ _).trans hn))
    exact tendsto_nhds_unique ((hlim t).tendsto_at (mem_Ici.2 le_rfl)) h'
  have he : (⟨b.U, b.X, exteriorTipM b.U⟩ : PlaneRay) = b :=
    congrArg (fun η => (⟨b.U, b.X, η⟩ : PlaneRay)) heη
  exact Eq.mp (congrArg PlaneRay.generated he) hgen

end IGBlueprint.Lib.N20_0
