import IGBlueprint.Lib.N28_2LogTipIncrement

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N28_2
open IGBlueprint N29_1

/-- The actual boundary log is continuous at every time strictly
before a later recorded geometric exit. -/
theorem continuousAt_tipLog_prefix {e : PlaneRay} {T t₀ : ℝ}
    (hg : e.geometricTo T) (hU : Continuous e.U) (hη : Continuous e.η)
    (hne : ∀ t, e.η t ≠ 0) (ht₀ : t₀ < T) : ContinuousAt e.tipLog t₀ := by
  let d := (T-t₀)/3
  have hd : 0 < d := by dsimp [d]; linarith
  have hdT : t₀+2*d≤T := by dsimp [d]; linarith
  have hdrv : ContinuousAt (drvLog e) t₀ := by
    rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨c₀,hc₀,hinc⟩ := drvLog_increment_prefix hg hU hη hne hd hdT (ε:=ε/2) (by positivity)
    refine ⟨min c₀ d,by positivity,fun t ht => ?_⟩
    rw [Real.dist_eq] at ht
    have ht1 : |t-t₀|<c₀ := ht.trans_le (min_le_left _ _)
    have ht2 : |t-t₀|<d := ht.trans_le (min_le_right _ _)
    rw [dist_eq_norm]
    rcases le_total t₀ t with hle | hle
    · have h := hinc t₀ ⟨by linarith,by linarith⟩ (t-t₀)
        ⟨by linarith,by rw [abs_of_nonneg (by linarith)] at ht1; linarith⟩
      rw [add_sub_cancel] at h
      linarith
    · have h := hinc t ⟨by rw [abs_of_nonpos (by linarith)] at ht2; linarith,by linarith⟩
        (t₀-t) ⟨by linarith,by rw [abs_of_nonpos (by linarith)] at ht1; linarith⟩
      rw [add_sub_cancel,norm_sub_rev] at h
      linarith
  have he : e.tipLog = fun t : ℝ => (t : ℂ) + drvLog e t + e.U t * Complex.I := by
    funext t
    rfl
  rw [he]
  exact (Complex.continuous_ofReal.continuousAt.add hdrv).add
    ((Complex.continuous_ofReal.continuousAt.comp hU.continuousAt).mul continuousAt_const)

/-- The stopped reference is continuous in both actual coordinates
on the full real line and its tip misses zero everywhere if it
misses zero through its recorded exit. -/
theorem stopped_continuous_nonzero {e : PlaneRay} {V : Window} (hs : e.stoppedAt V)
    (hg : e.geometricTo (e.exitTime V)) (hne : ∀ t ≤ e.exitTime V, e.η t ≠ 0) :
    Continuous e.U ∧ Continuous e.η ∧ ∀ t, e.η t ≠ 0 := by
  let T := e.exitTime V
  have hU (t : ℝ) : e.U t = e.U (min T t) :=
    (congrArg (fun a : PlaneRay => a.U t) hs.2.2).symm
  have hη (t : ℝ) : e.η t = e.η (min T t) :=
    (congrArg (fun a : PlaneRay => a.η t) hs.2.2).symm
  refine ⟨?_,?_,?_⟩
  · rw [show e.U = e.U ∘ min T from funext hU]
    exact hg.2.1.comp_continuous (continuous_const.min continuous_id) (fun t => min_le_left _ _)
  · rw [show e.η = e.η ∘ min T from funext hη]
    exact hg.2.2.1.comp_continuous (continuous_const.min continuous_id) (fun t => min_le_left _ _)
  · intro t
    rw [hη]
    exact hne _ (min_le_left _ _)

end IGBlueprint.Lib.N28_2
