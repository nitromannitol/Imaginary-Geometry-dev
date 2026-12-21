
open IGBlueprint.Lib.RadSew

/-- Finite-variation state of the surviving point on an actual radial path. -/
def diskCoordAt (a : CircleWord) (q : ℝ) (r : Radial) (B : Angle) (z : ℂ) (t : ℝ≥0) : DiskCoord a :=
  (r.W t-Real.sqrt q*B t,fun i => r.V i.val t,r.g t z,
    logRatio (r.dom t) (r.g t) t z,logDeriv (r.dom t) (r.g t) t z)

/-- The coordinate density uses the original lifted gaps and the
normalized radial Loewner factors. -/
def diskCoordDensity (a : CircleWord) (q b : ℝ) (r : Radial) (z : ℂ) (u : ℝ) : DiskCoord a :=
  (Real.sqrt q*b-(∑ i : a.Idx,a.ρ i*Real.cot (r.gap a i u.toNNReal/2))/2,
    fun i => Real.cot (r.gap a i u.toNNReal/2),
    r.g u.toNNReal z*radQ (radialImageFactor r.W u z),radQ (radialImageFactor r.W u z),
    radialDerivFactor (radialImageFactor r.W u z))

@[simp] theorem diskCoordW_at (a : CircleWord) (q : ℝ) (r : Radial) (B : Angle) (z : ℂ) (t : ℝ≥0) :
    diskCoordW q (diskCoordAt a q r B z t,B t)=r.W t := by unfold diskCoordW diskCoordAt;ring

@[simp] theorem diskCoordZ_at (a : CircleWord) (q : ℝ) (r : Radial) (B : Angle) (z : ℂ) (t : ℝ≥0) :
    diskCoordZ (diskCoordAt a q r B z t,B t)=r.g t z := rfl

theorem diskObservable_at (a : CircleWord) (q b C : ℝ) (r : Radial) (B : Angle) (z : ℂ) (t : ℝ≥0) :
    diskObservable a q b C (diskCoordAt a q r B z t,B t)=r.survivorMean a q b C t z := by
  rw [radial_survivorMean_complex]
  unfold diskObservable
  simp only [diskCoordW_at,diskCoordZ_at]
  rfl

/-- Lifted gaps change the raw cotangent by a sign, with exact periodicity
in the retained integer turn. -/
theorem radial_cot_gap_eq (r : Radial) (a : CircleWord) (i : a.Idx) (t : ℝ≥0) :
    Real.cot (r.gap a i t/2)= -Real.cot ((r.W t-r.V i.val t)/2) := by
  have he : r.gap a i t/2= -(r.W t-r.V i.val t)/2+(a.turns i:ℝ)*π := by
    unfold Radial.gap CircleWord.offset
    ring
  rw [he,IGBlueprint.Lib.RadialChordal.cot_add_int_mul_pi,neg_div,Real.cot_eq_cos_div_sin,Real.cos_neg,Real.sin_neg,div_neg]
  rw [Real.cot_eq_cos_div_sin]

/-- The actual Itô generator in the surviving radial coordinates is
precisely the earlier complex drift expression, with its imaginary part. -/
theorem diskObservable_itoGen_at {q : ℝ} (hq : 0<q) (a : CircleWord) (b C : ℝ) (r : Radial)
    (B : Angle) (z : ℂ) {u : ℝ} (hz : z∈r.dom u.toNNReal) :
    itoGen (diskObservable a q b C) (diskCoordAt a q r B z u.toNNReal,B u.toNNReal) (diskCoordDensity a q b r z u)=
      (diskComplexDrift (r.atCut a u.toNNReal) q b (radialImageFactor r.W u z)).im := by
  have hp : ‖diskCoordZ (diskCoordAt a q r B z u.toNNReal,B u.toNNReal)‖<1 :=
    mem_ball_zero_iff.1 (radialMap_mem hz)
  rw [itoGen,diskObservable_partialFst a hq b C hp,diskObservable_partialSndSnd a hq b C hp]
  simp only [diskCoordW_at,diskCoordZ_at]
  simp only [diskCoordAt,diskCoordDensity,radial_cot_gap_eq]
  unfold diskComplexDrift
  dsimp only
  simp_rw [← Equiv.sum_comp (cutLabel r a u.toNNReal)]
  simp only [cutLabel_ρ,cutLabel_v,cutWord_strength,show (r.atCut a u.toNNReal).w=r.W u.toNNReal from rfl]
  let x := radialImageFactor r.W u z
  let y (i : a.Idx) := r.g u.toNNReal z*cis (-r.V i.val u.toNNReal)
  let c (i : a.Idx) := Real.cot ((r.W u.toNNReal-r.V i.val u.toNNReal)/2)
  have hy (i : a.Idx) : cis (r.W u.toNNReal-r.V i.val u.toNNReal)*x=y i := by
    unfold x y radialImageFactor
    change _ * (r.g u.toNNReal z * cis (-r.W u.toNNReal)) = _
    calc
      _ = r.g u.toNNReal z*(cis (r.W u.toNNReal-r.V i.val u.toNNReal)*cis (-r.W u.toNNReal)) := by ring
      _ = _ := by rw [← IGBlueprint.Lib.N21_1.cis_add,show r.W u.toNNReal-r.V i.val u.toNNReal + -r.W u.toNNReal = -r.V i.val u.toNNReal by ring]
  have hX : r.g u.toNNReal z*cis (-r.W u.toNNReal)=x := rfl
  have hx : ‖x‖<1 := by
    have hh : ‖radialMap r.W u.toNNReal z‖<1 := mem_ball_zero_iff.1 (radialMap_mem hz)
    simpa [x,radialImageFactor,norm_cis] using hh
  have hx1 : 1-x≠0 := by intro hh; have he := sub_eq_zero.1 hh;rw [← he,norm_one] at hx;exact lt_irrefl _ hx
  have hder : radialDerivFactor x=radQ x+x*(2/(1-x)^2) := by
    unfold radialDerivFactor radQ
    field_simp [hx1]
    ring
  have hhalf (v : ℂ) : (1/2:ℝ)*v.im=((1/2:ℂ)*v).im := by simp [Complex.mul_im]
  rw [hhalf,← Complex.add_im]
  apply congrArg Complex.im
  trace_state
  done
