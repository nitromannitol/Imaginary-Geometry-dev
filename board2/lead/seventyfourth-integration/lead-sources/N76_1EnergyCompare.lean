import IGBlueprint.Lib.N76_1LogCov
import GaussianLQG.Energy.Coupling
import QuantumZipper.Proofs.LQG.GoodSample
import LQGMetric.Field.MarkovWeyl2Pot

/-! Reuse the existing logarithmic energy coupling estimate. For a
positive smoothing width, the logarithmic energies are those of the
actual smooth tests, hence the zero-boundary variance bound applies. -/

set_option autoImplicit false
noncomputable section

open Set MeasureTheory Topology Metric
open scoped ENNReal

namespace IGBlueprint.Lib.N76_1EnergyCompare

open LQGMetric GaussianLQG

/-- Signed test covariance is the exact four-term energy of the two
probability densities. -/
theorem logCov_density_eq (p q : TestC) (hp : ∀ z,0≤p z) (hq : ∀ z,0≤q z) :
    logEnergy (weight volume p) (weight volume q)=logCov p q := by
  unfold logEnergy weight logCov
  rw [QuantumZipper.GoodSample.integral_withDensity_ofReal p.continuous.measurable hp]
  congr 1
  funext x
  rw [QuantumZipper.GoodSample.integral_withDensity_ofReal q.continuous.measurable hq,
    ←integral_const_mul]
  congr 1
  funext y
  ring

/-- The logarithmic potential has a linear difference rule on smooth
tests, with integrable log kernel against each compact support. -/
theorem logConv_sub (p q : TestC) : MarkovWeyl2.logConv (↑(p-q:TestC)) =
    fun x=>MarkovWeyl2.logConv p x-MarkovWeyl2.logConv q x := by
  funext x
  rw [MarkovWeyl2.logConv_apply,MarkovWeyl2.logConv_apply,MarkovWeyl2.logConv_apply]
  simp only [FunLike.coe_sub,Pi.sub_apply,mul_sub]
  exact integral_sub (MarkovWeyl2.integrable_logConv p.continuous p.hasCompactSupport x)
    (MarkovWeyl2.integrable_logConv q.continuous q.hasCompactSupport x)

theorem logCov_sub_self (p q : TestC) :
    logCov (p-q:TestC) (p-q:TestC)=logCov p p-logCov p q-logCov q p+logCov q q := by
  have he (a b : TestC) : logCov a b = -(∫ x,a x*MarkovWeyl2.logConv b x) := by
    unfold logCov
    rw [←integral_neg]
    congr 1
    funext x
    rw [MarkovWeyl2.logConv_apply',←integral_const_mul,←integral_neg]
    congr 1
    funext y
    ring
  have hi (a b : TestC) : Integrable (fun x=>a x*MarkovWeyl2.logConv b x) :=
    (a.continuous.mul (MarkovWeyl2.contDiff_logConv b.contDiff b.hasCompactSupport).continuous).integrable_of_hasCompactSupport a.hasCompactSupport.mul_right
  rw [he (p-q) (p-q),logConv_sub p q,he p p,he p q,he q p,he q q]
  simp only [FunLike.coe_sub,Pi.sub_apply,sub_mul,mul_sub]
  let F (a b : TestC) (x : ℂ) := a x*MarkovWeyl2.logConv b x
  change -(∫ x,((F p p-F q p)-(F p q-F q q)) x)=_
  have hI (a b : TestC) : Integrable (F a b) := hi a b
  rw [integral_sub' ((hI p p).sub (hI q p)) ((hI p q).sub (hI q q)),integral_sub' (hI p p) (hI q p),integral_sub' (hI p q) (hI q q)]
  dsimp [F]
  ring

/-- The covariance bound at the scale of the circle's lower chord bound.
The truncation radius is the geometric mean of the displacement and the
lower chord scale. -/
theorem coupling_logEnergy_bound {μ ν : Measure ℂ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : IsRegular μ) (hν : IsRegular ν) {m D : ℝ} (hm : 0 < m) (hD : 0 < D) (hsmall : D * m ≤ 1)
    (hμball : ∀ u : ℂ,∀ r : ℝ,0<r → r≤1 → (μ (ball u r)).toReal≤(6/m)*r)
    (hνball : ∀ u : ℂ,∀ r : ℝ,0<r → r≤1 → (ν (ball u r)).toReal≤(6/m)*r)
    {P : Measure (ℂ × ℂ)} (h1 : P.map Prod.fst=μ) (h2 : P.map Prod.snd=ν)
    (hdisp : P {p | D<‖p.1-p.2‖}=0) :
    logEnergy μ μ-logEnergy μ ν-logEnergy ν μ+logEnergy ν ν≤14*Real.sqrt (D/m) := by
  let ρ := Real.sqrt (D*m)
  have hρ : 0<ρ := Real.sqrt_pos.2 (mul_pos hD hm)
  have hρ1 : ρ≤1 := by
    change Real.sqrt (D*m)≤1
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hsmall
  have hb : 0≤6/m := by positivity
  have h := energy_sub_le_of_coupling hμ hν (α:=1) zero_lt_one hb hb
    (fun u r hr hr1=>by simpa using hμball u r hr hr1)
    (fun u r hr hr1=>by simpa using hνball u r hr hr1) h1 h2 hdisp hρ hρ1
  rw [energy_sub_eq_logEnergy hμ hν (by rw [measure_univ,measure_univ]),Real.rpow_one,div_one] at h
  have hE : ρ/m=Real.sqrt (D/m) := by
    dsimp [ρ]
    rw [Real.sqrt_mul hD.le,Real.sqrt_div hD.le]
    have hs : Real.sqrt m≠0 := (Real.sqrt_pos.2 hm).ne'
    apply (div_eq_div_iff hm.ne' hs).2
    rw [mul_assoc,Real.mul_self_sqrt hm.le]
  have hQ : D/ρ=ρ/m := by
    rw [div_eq_div_iff hρ.ne' hm.ne']
    dsimp [ρ]
    nlinarith [Real.sq_sqrt (mul_nonneg hD.le hm.le)]
  rw [mul_div_assoc,hQ] at h
  calc
    _ ≤ 2*(ρ/m)+(6/m+6/m)*ρ := h
    _ = 14*Real.sqrt (D/m) := by rw [←hE]; ring

end IGBlueprint.Lib.N76_1EnergyCompare

#print axioms IGBlueprint.Lib.N76_1EnergyCompare.logCov_density_eq
#print axioms IGBlueprint.Lib.N76_1EnergyCompare.logConv_sub
#print axioms IGBlueprint.Lib.N76_1EnergyCompare.logCov_sub_self
#print axioms IGBlueprint.Lib.N76_1EnergyCompare.coupling_logEnergy_bound
