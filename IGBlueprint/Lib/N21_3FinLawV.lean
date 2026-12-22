import IGBlueprint.Lib.N21_3FinLawU

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal Real ENNReal

/-! # Node 21.3: the driver is a functional of the phase and of the noise -/

namespace IGBlueprint.Lib.N21_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N21_3 IGBlueprint.Lib.N20_0 IGBlueprint.Lib.OneRad

local instance : Fact (0 < fullTurn) := ⟨by unfold fullTurn; linarith [Real.pi_pos]⟩

/-- **The passive separator solves the gap equation driven by the noise.** -/
theorem goodGap_of_passive {p : Seed} (hp : p.good) {e : PlaneRay} (he : e.admissible) {s : ℝ}
    (hP : PassiveFrom e.U e.X s) :
    GoodGap p.q p.ρ p.μ (e.X s) (fun u : ℝ≥0 => Bp p (s + u) e - Bp p s e)
      (fun u : ℝ≥0 => e.X (s + u)) := by
  obtain ⟨h1, h2, h3⟩ := hP
  refine ⟨h1, fun t => (h3 t).1, fun t => (h3 t).2.1, fun t => ?_⟩
  have h4 := (h3 t).2.2
  have hq := Real.sqrt_pos.2 hp.1
  have hq2 : Real.sqrt p.q ^ 2 = p.q := Real.sq_sqrt hp.1.le
  have hN : Bp p (s + t) e - Bp p s e = dco p * (e.U (s + t) - e.U s) +
      uco p * (e.X (s + t) - e.X s) + p.b * t := by
    unfold Bp
    rw [noiseN_eq he, noiseN_eq he, noiseN_eq he, centerValue_eq, centerValue_eq, centerValue_eq]
    ring
  simp only [Real.sqrt_one, NNReal.coe_zero, add_zero] at h4
  beta_reduce
  rw [hN]
  set K := cotInt (fun u : ℝ≥0 => e.X (s + u)) t
  have hU : e.U (s + t) - e.U s = e.X s - e.X (s + t) + K := by linarith
  rw [hU]
  unfold dco uco Seed.μ
  have hb : p.q * (-p.b / Real.sqrt p.q) = -(Real.sqrt p.q * p.b) := by
    field_simp; rw [hq2]; ring
  rw [hb]
  field_simp
  ring

/-- Two solutions of the gap equation from every cut agree. -/
theorem goodGap_unique {q ρ μ : ℝ} (hρ : -2 < ρ) {B X Y : ℝ → ℝ}
    (hX : ∀ s : ℝ, GoodGap q ρ μ (X s) (fun u : ℝ≥0 => B (s + u) - B s) (fun u : ℝ≥0 => X (s + u)))
    (hY : ∀ s : ℝ, GoodGap q ρ μ (Y s) (fun u : ℝ≥0 => B (s + u) - B s) (fun u : ℝ≥0 => Y (s + u))) :
    X = Y := by
  funext t
  have hb : ∀ n : ℕ, |X t - Y t| ≤ Real.exp (-((ρ + 2) / 4) * n) * (2 * π) := fun n => by
    have h0 : B (t - n + ((0 : ℝ≥0) : ℝ)) - B (t - n) = 0 := by simp
    have gX := N20_0.gapEq_of_goodGap (hX (t - n)) h0
    have gY := N20_0.gapEq_of_goodGap (hY (t - n)) h0
    have h := GapContraction.gapContraction q ρ μ hρ.le _ _ _ gX gY 0 (n : ℝ≥0) bot_le
    simp only [NNReal.coe_zero, add_zero, sub_zero, NNReal.coe_natCast, sub_add_cancel] at h
    refine h.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
    have hx := (hX (t - n)).2.1 0
    have hy := (hY (t - n)).2.1 0
    simp only [NNReal.coe_zero, add_zero] at hx hy
    rw [abs_le]; constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
  have hlim : Tendsto (fun n : ℕ => Real.exp (-((ρ + 2) / 4) * n) * (2 * π)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => -((ρ + 2) / 4) * (n : ℝ)) atTop atBot :=
      tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (by linarith)
    simpa using (Real.tendsto_exp_atBot.comp h1).mul_const (2 * π)
  have h := ge_of_tendsto' hlim hb
  exact sub_eq_zero.1 (abs_nonpos_iff.1 h)

/-- The stationary gap reads only the path. -/
theorem entranceGap_comp {Ω Ω' : Type} (q ρ μ : ℝ) (B : ℝ → Ω → ℝ) (φ : Ω' → Ω) (ω : Ω') :
    entranceGap q ρ μ (fun t ω => B t (φ ω)) ω = entranceGap q ρ μ B (φ ω) := rfl

/-- The stationary gap as a functional of the noise path. -/
def gapF (p : Seed) (w : CP) (t : ℝ) : ℝ := entranceGap p.q p.ρ p.μ (fun t (w : CP) => w.1 t) w t

theorem measurable_gapF {p : Seed} (hp : p.good) : Measurable (gapF p) :=
  measurable_entranceGap hp.2 (fun t => (measurable_pi_apply t).comp measurable_subtype_coe)
    fun w => w.2

section Law

variable {p : Seed} (hp : p.good) {J : Measure (PlanePair p)} (hJ : PlanePrescription p J)
include hp hJ

/-- **A separator which is passive from every cut is the stationary gap of the noise.** -/
theorem X_eq_gapF (hP : ∀ᵐ x ∂J, ∀ c, PassiveFrom x.1.U x.1.X c) :
    ∀ᵐ x ∂J, x.1.X = gapF p (Bc p x.1) := by
  have : IsProbabilityMeasure J := hJ.1
  have hB : ∀ n : ℕ, IsBrownianReal (entranceIncrement
      (fun t (x : PlanePair p) => Bp p t x.1) n) J := fun n => by
    have h := (noise_brownian hp hJ (-(n : ℝ))).1
    refine (congrArg (fun f => IsBrownianReal f J) (funext fun t => funext fun x => ?_)).mp h
    unfold entranceIncrement Bp; ring
  have h := ae_entranceGap_allCuts (P := J) (μ := p.μ) hp.1 hp.2
    (B := fun t (x : PlanePair p) => Bp p t x.1)
    (fun t => (measurable_Bp p t).comp measurable_fst) (fun x => continuous_Bp p x.1) hB
  filter_upwards [h, hP, hJ.2.2.1] with x hx hPx hadm
  have e : entranceGap p.q p.ρ p.μ (fun t (x : PlanePair p) => Bp p t x.1) x =
      gapF p (Bc p x.1) :=
    entranceGap_comp p.q p.ρ p.μ (fun t (w : CP) => w.1 t) (fun x : PlanePair p => Bc p x.1) x
  rw [← e]
  have hx' : ∀ s : ℝ, GoodGap p.q p.ρ p.μ (entranceGap p.q p.ρ p.μ
      (fun t (x : PlanePair p) => Bp p t x.1) x s) (fun u : ℝ≥0 => Bp p (s + u) x.1 - Bp p s x.1)
      (fun u : ℝ≥0 => entranceGap p.q p.ρ p.μ (fun t (x : PlanePair p) => Bp p t x.1) x (s + u)) :=
    hx
  exact goodGap_unique (B := fun t => Bp p t x.1) hp.2
    (fun s => goodGap_of_passive hp hadm (hPx s)) hx'

/-- The driver as a functional of the phase and of the noise. -/
def drvF (p : Seed) (z : AddCircle fullTurn × CP) (t : ℝ) : ℝ :=
  (circlePhase z.1 * cis (-(p.ρ / (p.ρ + 2) * gapF p z.2 0))).arg + (z.2.1 t - p.b * t) / dco p -
    p.ρ / (p.ρ + 2) * (gapF p z.2 t - gapF p z.2 0)

omit hJ in
theorem measurable_drvF : Measurable (drvF p) := by
  refine Measurable.of_eval fun t => ?_
  have h1 : ∀ s, Measurable fun z : AddCircle fullTurn × CP => gapF p z.2 s := fun s =>
    (measurable_pi_apply s).comp ((measurable_gapF hp).comp measurable_snd)
  have h2 : Measurable fun z : AddCircle fullTurn × CP => z.2.1 t :=
    (measurable_pi_apply t).comp (measurable_subtype_coe.comp measurable_snd)
  have h3 : Measurable fun z : AddCircle fullTurn × CP => circlePhase z.1 :=
    measurable_circlePhase.comp measurable_fst
  have h4 : Measurable fun z : AddCircle fullTurn × CP =>
      cis (-(p.ρ / (p.ρ + 2) * gapF p z.2 0)) :=
    continuous_cis.measurable.comp (measurable_const.mul (h1 0)).neg
  exact ((Complex.measurable_arg.comp (h3.mul h4)).add
    ((h2.sub measurable_const).div_const _)).sub (measurable_const.mul ((h1 t).sub (h1 0)))

/-- **The driver is a functional of the phase and of the noise.** -/
theorem U_eq_drvF : ∀ᵐ x ∂J, x.1.U = drvF p (ph0 p x.1, Bc p x.1) := by
  have hd := dco_pos hp
  have hX : ∀ᵐ x ∂J, ∀ t, p.ρ / (p.ρ + 2) * x.1.X t = p.ρ / (p.ρ + 2) * gapF p (Bc p x.1) t := by
    by_cases hρ : p.ρ = 0
    · exact Eventually.of_forall fun x t => by simp [hρ]
    · have hk : kap p ≠ 0 := by
        have := cco_pos hp
        have hq := Real.sqrt_pos.2 hp.1
        unfold kap uco
        positivity
      filter_upwards [X_eq_gapF hp hJ (ae_passive_charged hp hk hJ)] with x hx t
      rw [← hx]
  filter_upwards [hX, hJ.2.2.1] with x hx hadm
  have hg := goodRay_of_admissible hadm
  have hph : ∀ t, phv p t x.1 = x.1.U t + p.ρ / (p.ρ + 2) * x.1.X t := fun t => by
    unfold phv; rw [rU_eq hg, rX_eq hg]
  funext t
  have h1 := phv_sub hp hadm 0 t
  rw [hph, hph, sub_zero] at h1
  have h0 : x.1.U 0 = (cis (x.1.U 0)).arg := hadm.1
  have h2 : circlePhase (ph0 p x.1) * cis (-(p.ρ / (p.ρ + 2) * gapF p (Bc p x.1) 0)) =
      cis (x.1.U 0) := by
    unfold ph0
    rw [circlePhase_coe, hph, ← hx]
    unfold cis
    rw [← Complex.exp_add]
    congr 1; push_cast; ring
  unfold drvF
  rw [h2, ← h0, mul_sub, ← hx, ← hx]
  show _ = _ + (Bp p t x.1 - p.b * t) / dco p - _
  unfold Bp
  linarith

omit hJ in
/-- **The law of the driver is the same for all prescriptions.** -/
theorem map_U_eq {J J' : Measure (PlanePair p)} (hJ : PlanePrescription p J)
    (hJ' : PlanePrescription p J') :
    J.map (fun x : PlanePair p => x.1.U) = J'.map (fun x : PlanePair p => x.1.U) := by
  have hm : Measurable fun x : PlanePair p => (ph0 p x.1, Bc p x.1) :=
    ((measurable_ph0 p).comp measurable_fst).prodMk ((measurable_Bc p).comp measurable_fst)
  rw [Measure.map_congr (U_eq_drvF hp hJ), Measure.map_congr (U_eq_drvF hp hJ')]
  have h := congrArg (fun μ => μ.map (drvF p)) (map_phase_noise_eq hp hJ hJ')
  rwa [Measure.map_map (measurable_drvF hp) hm, Measure.map_map (measurable_drvF hp) hm] at h

end Law

end IGBlueprint.Lib.N21_3Fin
