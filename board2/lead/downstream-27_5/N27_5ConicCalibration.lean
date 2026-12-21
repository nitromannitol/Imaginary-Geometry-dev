import IGBlueprint.Lib.N27_5Sheet
import IGBlueprint.Lib.PlaneAlignment

/-! Real calibration for the arbitrary conic seed in the same opening
coordinates used by the actual marked disk restart. Both the sheet
logarithm and the derivative argument keep the specified deck. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex
open scoped Real

namespace IGBlueprint.Lib.N27_5ConicCalibration

/-- The coefficient of the reciprocal disk correction is precisely
`Seed.a`, including the conic parameter. -/
theorem reciprocal_strength (p : Seed) (hp : p.good) (e : PlaneRay) (s : ℝ) :
    (e.lifted p.ρ s).strength p.q=p.a := by
  unfold CircleWord.strength CircleWord.total
  change chi p.q+(2+(∑ i : Fin 1,p.ρ))/(2*Real.sqrt p.q)=p.a
  simp only [Fin.sum_univ_one]
  unfold Seed.a Seed.A Seed.σ Seed.r fullTurn
  change chi p.q+(2+p.ρ)/(2*Real.sqrt p.q)=
    2*chi p.q+((p.ρ+2)*(π/Real.sqrt p.q)/(2*π)-chi p.q)
  field_simp [Real.pi_ne_zero,(Real.sqrt_pos.2 hp.1).ne']
  <;> ring

/-- The actual exterior correction and the sheet insertion cancel
exactly on the calibrated conic chart, leaving the reciprocal disk
opening correction and the absolute marked offset. -/
theorem conic_chart_correction (p : Seed) (hp : p.good) (e : PlaneRay) (s : ℝ)
    (o : Opening) (ho : o.a=e.lifted p.ρ s) (l : Sheet) (F : ℂ→ℂ)
    (j : ℤ) (θ : ℝ) (w : ℂ)
    (hSheet : l.log (F w)=deck j ((s:ℂ)+
      e.extLog s (fun z=>z*e.jCoord s z/Real.exp s) (F w-l.z)-o.lift w)) :
    let z := F w-l.z
    let Q := e.extLog s (fun x=>x*e.jCoord s x/Real.exp s) z
    let L := e.extLog s (fun x=>-x^2*deriv (e.jCoord s) x/Real.exp s) z
    let a := 2*Q.im-L.im-π-2*(o.lift w).im+(o.dlift w).im+(j:ℝ)*fullTurn
    l.insertion p (F w)-p.σ*a-θ*p.σ=
      -e.chartTerm p s z+o.correction p.q p.b w-θ*p.σ-(j:ℝ)*p.r := by
  dsimp only
  unfold Sheet.insertion
  rw [hSheet]
  simp only [deck,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,
    Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.intCast_re,Complex.intCast_im,Complex.I_re,Complex.I_im,
    mul_zero,zero_mul,mul_one,add_zero,sub_zero]
  unfold PlaneRay.chartTerm Opening.correction
  rw [ho,reciprocal_strength p hp e s]
  have ht : fullTurn≠0 := by unfold fullTurn;positivity
  have hr : p.A*fullTurn+p.σ*fullTurn=p.r := by
    unfold Seed.A
    rw [sub_mul,div_mul_cancel₀ _ ht]
    ring
  unfold Seed.a
  have hs : chi p.q=p.σ := rfl
  rw [hs]
  linear_combination -(j:ℝ)*hr

/-- In the actual surviving exterior the regular mean therefore has
exactly the translated disk prescription, with the same real offset
that is carried by `Passage.fromRay`. -/
theorem conic_exterior_mean (p : Seed) (hp : p.good) (e : PlaneRay) (s : ℝ)
    (o : Opening) (ho : o.a=e.lifted p.ρ s) (l : Sheet) (F : ℂ→ℂ)
    (j : ℤ) (θ : ℝ) (w : ℂ) (hw : F w-l.z∈e.exterior s)
    (hF : e.jCoord s (F w-l.z)=o.f w)
    (hSheet : l.log (F w)=deck j ((s:ℂ)+
      e.extLog s (fun z=>z*e.jCoord s z/Real.exp s) (F w-l.z)-o.lift w)) :
    let z := F w-l.z
    let Q := e.extLog s (fun x=>x*e.jCoord s x/Real.exp s) z
    let L := e.extLog s (fun x=>-x^2*deriv (e.jCoord s) x/Real.exp s) z
    let a := 2*Q.im-L.im-π-2*(o.lift w).im+(o.dlift w).im+(j:ℝ)*fullTurn
    e.mean p s z+l.insertion p (F w)-p.σ*a-θ*p.σ=
      o.a.harmonic p.q p.C (o.f w)+o.correction p.q p.b w-θ*p.σ-(j:ℝ)*p.r := by
  dsimp only
  have h := conic_chart_correction p hp e s o ho l F j θ w hSheet
  dsimp only at h
  unfold PlaneRay.mean PlaneRay.extMean
  rw [if_pos hw,←ho,hF]
  linarith

end IGBlueprint.Lib.N27_5ConicCalibration

#print axioms IGBlueprint.Lib.N27_5ConicCalibration.reciprocal_strength
#print axioms IGBlueprint.Lib.N27_5ConicCalibration.conic_chart_correction
#print axioms IGBlueprint.Lib.N27_5ConicCalibration.conic_exterior_mean
