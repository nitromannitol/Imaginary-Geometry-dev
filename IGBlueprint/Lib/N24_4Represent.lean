import IGBlueprint.Lib.N24_4Banks
import IGBlueprint.Lib.N24_5DCore

/-! Change coordinates on the harmonic representative. The same integer
correction as on the banks must be subtracted from the representative period. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory
namespace IGBlueprint.Lib.N24_4
open N24_5 SupercriticalConformalCovariance.ZBConformal

theorem support_scale {a : ℂ} (ha : a ≠ 0) (φ : PlaneTest) :
    tsupport (push ha φ : ℂ → ℝ) ⊆ (fun w => w/a) ⁻¹' tsupport (φ : ℂ → ℝ) := by
  refine closure_minimal ?_ ((isClosed_tsupport _).preimage (continuous_id.div_const _))
  intro z hz
  apply subset_tsupport
  show φ (z/a) ≠ 0
  intro h
  apply hz
  rw [push_apply,h,zero_div]

theorem integral_add_constant {g : ℂ → ℝ} (φ : PlaneTest)
    (hg : ContinuousOn g (tsupport φ)) (c : ℝ) :
    (∫ z, (g z + c) * φ z) = (∫ z, g z * φ z) + c * mass φ := by
  have hi : Integrable (fun z => g z * φ z) := by
    refine IntegrableOn.integrable_of_forall_notMem_eq_zero (s := tsupport φ)
      ((hg.mul φ.continuous.continuousOn).integrableOn_compact φ.hasCompactSupport.isCompact) ?_
    intro z hz
    rw [image_eq_zero_of_notMem_tsupport hz, mul_zero]
  have hj : Integrable (fun z => c * φ z) :=
    (φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport).const_mul c
  simp only [add_mul]
  rw [integral_add hi hj,integral_const_mul]
  rfl

theorem represents_view {p : Seed} {e : PlaneRay} {s d : ℝ} {M : PlaneField}
    (he : e.generated) (hb : e.hasBanks p (s+d)) {m : ℤ}
    (hm : Represents M (e.outside (s+d)) (fun z => e.mean p (s+d) z + m*p.r)) :
    (e.viewedAt d).hasBanks p s ∧ ∃ k : ℤ,
      Represents (pullAdd ⊤ (fun z => (Real.exp d : ℂ)*z) (fun _ => -p.b*d) M)
        ((e.viewedAt d).outside s) (fun z => (e.viewedAt d).mean p s z + k*p.r) := by
  obtain ⟨h',n,hn⟩ := banks_view he hb
  refine ⟨h',m-n,fun φ hφ => ?_⟩
  have ha : (Real.exp d : ℂ) ≠ 0 := by simp
  have ht : tsupport (push ha φ : ℂ → ℝ) ⊆ e.outside (s+d) := by
    intro z hz
    have hi := (outside_view e d s _).mp (hφ (support_scale ha φ hz))
    simpa only [mul_div_cancel₀ _ ha] using hi
  let g := fun z => e.mean p (s+d) ((Real.exp d : ℂ)*z) + m*p.r
  have hg : ContinuousOn g (tsupport φ) := by
    intro z hz
    have h₁ := (hb.1 _ ((outside_view e d s z).mp (hφ hz))).1.continuousAt
    exact ((h₁.comp (continuousAt_const.mul continuousAt_id)).add
      continuousAt_const).continuousWithinAt
  rw [pullAdd_scale_apply ha,hm _ ht]
  have hc := integral_mul_confPushTest (bij_scale ha) φ (fun z => e.mean p (s+d) z + m*p.r)
  refine (congrArg (· + -p.b*d * mass φ) hc).trans ?_
  refine (integral_add_constant φ hg (-p.b*d)).symm.trans ?_
  apply integral_congr_ae
  filter_upwards with z
  by_cases hz : z ∈ tsupport φ
  · dsimp only [g]
    rw [hn z (hφ hz),Int.cast_sub]
    ring
  · simp [image_eq_zero_of_notMem_tsupport hz]

end IGBlueprint.Lib.N24_4
