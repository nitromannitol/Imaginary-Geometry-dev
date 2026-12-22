import IGBlueprint.Lib.N21_3ExtLog
import IGBlueprint.Lib.N5_3LiftDivide
import IGBlueprint.Lib.N4_5X
import IGBlueprint.Lib.N4_3

set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex
open scoped Real
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib N21_3 N5_3LiftDivide

/-- The exterior geometric term with the actual logarithms normalized
at infinity. Its phase is that of the squared reciprocal chart over
its derivative. -/
def exteriorPhase (e : PlaneRay) (s : ℝ) (z : ℂ) : ℝ :=
  2*(e.extLog s (fun x=>x*e.jCoord s x/Real.exp s) z).im-
    (e.extLog s (fun x=>-x^2*deriv (e.jCoord s) x/Real.exp s) z).im-π

theorem continuousOn_exteriorPhase {e : PlaneRay} {s : ℝ}
    (hf : reciprocalDisk (e.trace s) s (e.inv s)) :
    ContinuousOn (exteriorPhase e s) (e.exterior s) :=
  ((Complex.continuous_im.comp_continuousOn (extLog_Q_spec hf).1.continuousOn).const_mul 2 |>.sub
    (Complex.continuous_im.comp_continuousOn (extLog_L_spec hf).1.continuousOn)).sub continuousOn_const

theorem exteriorPhase_arg {e : PlaneRay} {s : ℝ}
    (hf : reciprocalDisk (e.trace s) s (e.inv s)) {z : ℂ} (hz : z∈e.exterior s) :
    ArgOf (exteriorPhase e s z) ((e.jCoord s z)^2/deriv (e.jCoord s) z) := by
  let Q := e.extLog s (fun x=>x*e.jCoord s x/Real.exp s) z
  let L := e.extLog s (fun x=>-x^2*deriv (e.jCoord s) x/Real.exp s) z
  have hQ := N4_5X.argOf_exp Q
  have hL := N4_5X.argOf_exp L
  have hQ' : Complex.exp Q=z*e.jCoord s z/Real.exp s := (extLog_Q_spec hf).2.2 z hz
  have hL' : Complex.exp L= -z^2*deriv (e.jCoord s) z/Real.exp s := (extLog_L_spec hf).2.2 z hz
  have hz0 : z≠0 := by
    intro he
    apply hQ.1
    rw [hQ',he,zero_mul,zero_div]
  have hj' : deriv (e.jCoord s) z≠0 := by
    intro he
    apply hL.1
    rw [hL',he,mul_zero,zero_div]
  have hE := N4_5X.argOf_pos (Real.exp_pos s)
  have hneg : ArgOf (-π) (-1:ℂ) := by
    refine ⟨by norm_num,?_⟩
    simp [cis,Complex.ofReal_neg,neg_mul,Complex.exp_neg,Complex.exp_pi_mul_I]
  have h := N4_5X.argOf_mul (N4_5X.argOf_mul (argOf_quotient (N4_5X.argOf_mul hQ hQ) hL) hneg) hE
  have hval : Complex.exp Q*Complex.exp Q/Complex.exp L*(-1)*(Real.exp s:ℂ)=
      (e.jCoord s z)^2/deriv (e.jCoord s) z := by
    rw [hQ',hL']
    field_simp [hz0,hj',Complex.ofReal_ne_zero.2 (Real.exp_pos s).ne'] <;> ring
  rw [hval] at h
  convert h using 1
  unfold exteriorPhase Q L
  ring

/-- Algebraically the untwisted flow seed has this exact geometric
correction, with no discretionary turn beyond the normalized logs. -/
theorem flow_chartTerm_eq (k : ℝ) (hk : 0<k) (e : PlaneRay) (s : ℝ) (z : ℂ) :
    e.chartTerm (Seed.flow k 0 0) s z=chi k*exteriorPhase e s z := by
  have hP := (div_eq_iff (N4_3.lam_pos hk).ne').1 (N4_3.period_div_lam hk)
  have hr : (Seed.flow k 0 0).r=fullTurn*chi k := by
    unfold Seed.flow Seed.r
    simp only [mul_zero,zero_div,add_zero]
    change (2-k+2)*lam k=fullTurn*chi k
    rw [show 2-k+2=4-k by ring,←hP]
    rfl
  have hA : (Seed.flow k 0 0).A=0 := by
    unfold Seed.A Seed.σ
    rw [hr]
    change fullTurn*chi k/fullTurn-chi k=0
    field_simp [show fullTurn≠0 by unfold fullTurn;exact (by positivity : 0<2*π).ne']
    ring
  have ha : (Seed.flow k 0 0).a=2*chi k := by
    unfold Seed.a Seed.σ
    rw [hA]
    simp [Seed.flow]
  unfold PlaneRay.chartTerm exteriorPhase
  rw [ha]
  simp [Seed.σ,Seed.flow]
  ring

/-- Chain-rule lift in the finite physical chart. The disk argument
and disk derivative argument are actual continuous lifts; their
normalization is supplied at the launch collar. -/
theorem exterior_chart_lift {e : PlaneRay} {s : ℝ}
    (hf : reciprocalDisk (e.trace s) s (e.inv s))
    {F : ℂ→ℂ} {δ θ : ℂ→ℝ} {z : ℂ}
    (hF : DifferentiableOn ℂ F H) (hmap : MapsTo (fun w=>F w-z) H (e.exterior s))
    (hδ : ContinuousOn δ H)
    (hδarg : ∀ w∈H,ArgOf (δ w) (e.jCoord s (F w-z)))
    (hθ : Lift H (fun w=>e.jCoord s (F w-z)) θ) :
    Lift H F (fun w=>exteriorPhase e s (F w-z)-2*δ w+θ w) := by
  refine ⟨((continuousOn_exteriorPhase hf).comp (hF.continuousOn.sub continuousOn_const) hmap |>.sub
    (hδ.const_mul 2)).add hθ.1,?_⟩
  intro w hw
  have hB := exteriorPhase_arg hf (hmap hw)
  have hD := hδarg w hw
  have hT := hθ.2 w hw
  have he := (hasDerivAt_jCoord hf (hmap hw)).comp w
    ((hF.differentiableAt (QuantumZipper.isOpen_H.mem_nhds hw)).hasDerivAt.sub_const z)
  have hchain : deriv (fun w=>e.jCoord s (F w-z)) w =
      deriv (e.jCoord s) (F w-z)*deriv F w := by
    exact he.deriv.trans (congrArg (·*deriv F w) (hasDerivAt_jCoord hf (hmap hw)).deriv.symm)
  have h := N4_5X.argOf_mul (argOf_quotient hB (N4_5X.argOf_mul hD hD)) hT
  have hj : deriv (e.jCoord s) (F w-z)≠0 := fun hz=>hT.1 (by rw [hchain,hz,zero_mul])
  rw [hchain] at h
  have hval : (e.jCoord s (F w-z))^2/deriv (e.jCoord s) (F w-z)/
      (e.jCoord s (F w-z)*e.jCoord s (F w-z))*
      (deriv (e.jCoord s) (F w-z)*deriv F w)=deriv F w := by
    field_simp [hD.1,hj] <;> ring
  rw [hval] at h
  convert h using 1 <;> ring

/-- The plane mean corrected by the calibrated derivative lift is
exactly the disk mean plus the two geometric arguments, so the
launch limits can be derived entirely in the regular disk collar. -/
theorem flow_corrected_mean (k : ℝ) (hk : 0<k) (e : PlaneRay) (s : ℝ)
    (F : ℂ→ℂ) (δ θ : ℂ→ℝ) (z w : ℂ) (hw : F w-z∈e.exterior s) :
    let p := Seed.flow k 0 0
    e.mean p s (F w-z)-chi k*(exteriorPhase e s (F w-z)-2*δ w+θ w)=
      (e.lifted p.ρ s).harmonic p.q p.C (e.jCoord s (F w-z))+
      2*chi k*δ w-chi k*θ w := by
  intro p
  unfold PlaneRay.mean PlaneRay.extMean
  rw [if_pos hw,show p=Seed.flow k 0 0 from rfl,flow_chartTerm_eq k hk]
  ring

end IGBlueprint.Lib.N25_6
