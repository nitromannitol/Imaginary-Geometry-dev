import IGBlueprint.Lib.N24_4SplitBound
import IGBlueprint.Lib.N24_4CutBound
import IGBlueprint.Seeds

/-! Once the trace has crossed a disk, every continuous test density
in that disk defines a bounded functional on the residual space. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Set Topology QuantumZipper QuantumZipper.K3
open scoped RealInnerProductSpace ENNReal
namespace IGBlueprint.Lib.N24_4
open Real Metric

theorem crosses_disk {e : PlaneRay} (he : e.generated)
    (ht : Tendsto e.η atTop (Bornology.cobounded ℂ)) (b : ℝ) :
    ∀ᶠ m : ℕ in atTop, ∀ r ∈ Ioc 0 b, ∃ z, ‖z‖ = r ∧ z ∉ e.outside m := by
  have h0 : Tendsto (fun t => ‖e.η t‖) atBot (𝓝 0) := by simpa using (he 0).1.norm
  have hfar : Tendsto (fun m : ℕ => ‖e.η m‖) atTop atTop :=
    (tendsto_norm_cobounded_atTop.comp ht).comp tendsto_natCast_atTop_atTop
  filter_upwards [hfar.eventually_ge_atTop b] with m hm
  intro r hr
  obtain ⟨s,hs,hsm⟩ := ((h0.eventually (gt_mem_nhds hr.1)).and (eventually_le_atBot (m : ℝ))).exists
  have hc : ContinuousOn (fun t => ‖e.η t‖) (Icc s m) :=
    (he m).2.2.1.norm.mono Icc_subset_Iic_self
  obtain ⟨t,ht',htr⟩ := intermediate_value_Icc hsm hc ⟨hs.le,hr.2.trans hm⟩
  exact ⟨e.η t,htr,fun h => h (Or.inr ⟨t,ht'.2,rfl⟩)⟩

theorem density_eq {w : ℂ → ℝ} (hw : Continuous w) (hp : ∀ z, 0 ≤ w z) (f : ℂ → ℝ) :
    (∫ z, f z ∂(volume.withDensity fun z => ENNReal.ofReal (w z))) = ∫ z, f z * w z := by
  rw [integral_withDensity_eq_integral_toReal_smul hw.measurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (Eventually.of_forall fun z => by
    change (ENNReal.ofReal (w z)).toReal • f z = f z * w z
    rw [ENNReal.toReal_ofReal (hp z),smul_eq_mul,mul_comm])

theorem disk_admissible {U : Set ℂ} {b : ℝ} (hb : 0 < b)
    (hz : ∀ r ∈ Ioc 0 b, ∃ z, ‖z‖ = r ∧ z ∉ U)
    {w : ℂ → ℝ} (hw : Continuous w) (hk : HasCompactSupport w) (hp : ∀ z, 0 ≤ w z)
    (hs : Function.support w ⊆ closedBall 0 b) :
    IsAdmissibleDual univ (zeroSpace U) (volume.withDensity fun z => ENNReal.ofReal (w z)) := by
  refine admissible_bound (isGoodMeas_withDensity hw hk)
    (C := Real.sqrt (4 * π ^ 2 * (2 * π)) * (b * Real.sqrt (∫ z, w z ^ 2))) ?_
  intro f hf
  have hf' : f ∈ zeroSpace univ := ⟨hf.1,hf.2.1,subset_univ _⟩
  rw [density_eq hw hp,← setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := closedBall 0 b) (fun z h => show f z * w z = 0 from
      mul_eq_zero_of_right _ (not_not.mp fun h' => h (hs h')))]
  refine local_pair_bound hb hf' (center_sq hf' ?_) (compact_mem hw hk)
  intro r hr
  obtain ⟨z,hz',hn⟩ := hz r hr
  exact ⟨z,hz',not_not.mp fun h => hn (hf.2.2 (subset_tsupport f h))⟩

theorem disk_bound {w : ℂ → ℝ} (hk : HasCompactSupport w) :
    ∃ b : ℝ, 0 < b ∧ Function.support w ⊆ closedBall 0 b := by
  obtain ⟨b,hb⟩ := hk.isBounded.subset_ball (0 : ℂ)
  exact ⟨max b 1,by positivity,(subset_tsupport w).trans (hb.trans
    (ball_subset_closedBall.trans (closedBall_subset_closedBall (le_max_left _ _))))⟩

end IGBlueprint.Lib.N24_4
