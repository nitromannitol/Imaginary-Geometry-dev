import IGBlueprint.Lib.N22_1StoppedModeCov
import IGBlueprint.Lib.N22_1StoppedTraceBound
import IGBlueprint.Lib.N22_1RelativeSlope

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped Real NNReal
open LQGMetric
namespace IGBlueprint.Lib.N22_1
open IGBlueprint N21_3

/-- The covariance drop through the first compact exit is the integral of
the actual three-mode bracket, with density zero after the exit. -/
theorem stopped_three_mode_clock {e : PlaneRay} {V : Window} (hV : 0∈points V)
    (hs : e.stoppedAt V) (he : e.admissibleTo (e.exitTime V))
    {s R δ : ℝ} (hs0 : s≤e.exitTime V)
    (hR : 0<R) (hVR : points V⊆closedBall (0:ℂ) R)
    (hδ0 : 0≤δ) (hδ : δ<R⁻¹)
    {b : ℂ→ℝ} (hbc : Continuous b) (hbs : ∀ x,δ<‖x‖→b x=0)
    (hbr : ∀ (c : Circle) (x : ℂ),b (c*x)=b x)
    (a f g : TestOn puncPlane) (ha : ∫ z,a z=1)
    (has : ∀ x,δ<‖x‖→a x=0) (har : ∀ (c : Circle) (x : ℂ),a (c*x)=a x)
    (hfr : ∀ x,f x=b x*x.re) (hgi : ∀ x,g x=b x*x.im) :
    let T := (e.exitTime V-s).toNNReal
    let tests : Fin 3→TestOn puncPlane := ![a,f,g]
    let C := ∫ z,b z*‖z‖^2
    let d (u : ℝ) : Fin 3→ℝ := ![1,Real.exp (s+u)*Real.cos (e.U (s+u))*C,
      -Real.exp (s+u)*Real.sin (e.U (s+u))*C]
    ∀ t : ℝ≥0,∀ i j,planeCross e s (tests i) (tests j)-
      planeCross e (s+min t T) (tests i) (tests j)=
      ∫ u in (0:ℝ)..t,(Icc 0 (T:ℝ)).indicator (fun u=>d u i*d u j) u := by
  intro T tests C d t i j
  have hT : (T:ℝ)=e.exitTime V-s := Real.coe_toNNReal _ (sub_nonneg.2 hs0)
  have ht : s+(min t T:ℝ≥0)≤e.exitTime V := by
    have hh := NNReal.coe_le_coe.2 (min_le_right t T)
    rw [hT] at hh
    linarith
  have hK := (stopped_capacity_upper hV hs he hR hVR).2 _ ht
  have h := stopped_mode_covariance he.1 ht hR hK hδ0 hδ hbc hbs hbr a f g ha has har hfr hgi i j
  have hUc := (continuous_stopped_plane hs he).1.1
  have hd (i : Fin 3) : Continuous (fun u=>d u i) := by
    fin_cases i <;> simp only [d,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
    all_goals fun_prop
  have hdi (a' b' : ℝ) : IntervalIntegrable ((Icc 0 (T:ℝ)).indicator (fun u=>d u i*d u j)) volume a' b' := by
    have hi := ((hd i).mul (hd j)).intervalIntegrable (μ:=volume) a' b'
    exact ⟨hi.1.indicator measurableSet_Icc,hi.2.indicator measurableSet_Icc⟩
  have hcut := integral_indicator_Icc (f:=fun u=>d u i*d u j) T.2 t.2 hdi
  change planeCross e s (tests i) (tests j)-planeCross e (s+min t T) (tests i) (tests j)=_
  refine (show _=∫ u in (0:ℝ)..(min (t:ℝ) (T:ℝ)),d u i*d u j from ?_).trans hcut.symm
  rw [←NNReal.coe_min]
  refine h.trans (intervalIntegral.integral_congr fun u hu=>?_)
  rw [uIcc_of_le (show (0:ℝ)≤(min t T:ℝ≥0) from (min t T).2)] at hu
  have hcis := cis_neg_inward e s u.toNNReal
  rw [Real.coe_toNNReal _ hu.1] at hcis
  have hr := congrArg Complex.re hcis
  have hi := congrArg Complex.im hcis
  simp [cis,Complex.exp_re,Complex.exp_im,Complex.mul_re,Complex.mul_im] at hr hi
  have heq (k : Fin 3) :
      (![1,Real.exp (s+u)*Real.cos ((e.inward s).W u.toNNReal)*C,
        Real.exp (s+u)*Real.sin ((e.inward s).W u.toNNReal)*C] : Fin 3→ℝ) k=d u k := by
    fin_cases k <;> simp [d,←hr,←hi] <;> ring
  exact congrArg₂ (·*·) (heq i) (heq j)

/-- Index the actual constant and first real modes in the order used
by the relative Itô transformation. -/
def modeFin (i : ModeIndex) : Fin 3 := i.elim 0 Fin.succ

theorem modeFin_noise (C : ℝ) (e : PlaneRay) (u : ℝ) (i : ModeIndex) :
    (![1,Real.exp u*Real.cos (e.U u)*C,-Real.exp u*Real.sin (e.U u)*C] : Fin 3→ℝ) (modeFin i)=
      relativeChartNoise C e u (.inl i) := by
  cases i with
  | none=>rfl
  | some j=>fin_cases j <;> simp [modeFin,relativeChartNoise] <;> ring

end IGBlueprint.Lib.N22_1
