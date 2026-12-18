import IGBlueprint.Lib.N4_1ItoContinue
import IGBlueprint.Lib.N4_1ItoClock

/-! Brownian representation on the stopped clock, including the original
filtration at each inverse time and a pointwise identification before the stop. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal
namespace IGBlueprint.Lib.N4_1
open ChartIto InteractingSLE.ZhanGT4

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {𝓕 : Filtration ℝ≥0 mΩ} {M I B : ℝ≥0 → Ω → ℝ} {K c : ℝ} {σ : Ω → ℝ≥0}

theorem stopped_chart_brownian (hB : IsFilteredBrownianReal 𝓕 B P)
    (hBc : ∀ ω, Continuous (B · ω)) (hσ : IsStoppingTime 𝓕 fun ω => (σ ω : WithTop ℝ≥0))
    (hM : Martingale M 𝓕 P) (hQ : Martingale (fun t ω => M t ω ^ 2 - I t ω) 𝓕 P)
    (hmc : ∀ ω, Continuous (M · ω)) (hic : ∀ ω, Continuous (I · ω))
    (him : StronglyAdapted 𝓕 I)
    (hmσ : ∀ t ω, M (min t (σ ω)) ω = M t ω) (hiσ : ∀ t ω, I (min t (σ ω)) ω = I t ω)
    (hmK : ∀ t ω, |M t ω| ≤ K) (hiK : ∀ t ω, |I t ω| ≤ K)
    (hbK : ∀ t ω, |B (min t (σ ω)) ω| ≤ K) (hσK : ∀ ω, (σ ω : ℝ) ≤ K)
    (h0 : ∀ ω, M 0 ω = 0) (hi : ∀ ω, I 0 ω = 0)
    (hc : 0 < c) (hc1 : c ≤ 1) (hk : 0 ≤ K)
    (hl : ∀ ω, ∀ p q : ℝ≥0, p ≤ q → q ≤ σ ω → c * ((q : ℝ) - p) ≤ I q ω - I p ω)
    (hu : ∀ ω, ∀ p q : ℝ≥0, p ≤ q → q ≤ σ ω → I q ω - I p ω ≤ K * ((q : ℝ) - p)) :
    let C := fun ω (t : ℝ≥0) => I t ω + ((t : ℝ) - ↑(min t (σ ω)))
    ∃ (hτ : ∀ u, IsStoppingTime 𝓕 (invClock C u))
      (hmono : ∀ u v, u ≤ v → ∀ ω, invClock C u ω ≤ invClock C v ω)
      (W : ℝ≥0 → Ω → ℝ),
      IsFilteredBrownianReal (Zhan.Retarget.timeChangeFilt 𝓕 hτ hmono) W P ∧
      (∀ ω, Continuous (W · ω)) ∧ (∀ ω, ∀ t ≤ σ ω, W (I t ω).toNNReal ω = M t ω) := by
  intro C
  haveI := hB.isProbabilityMeasure'
  let Y := fun t ω => M t ω + (B t ω - B (min t (σ ω)) ω)
  have hyc : ∀ ω, Continuous (Y · ω) := fun ω =>
    (hmc ω).add ((hBc ω).sub ((hBc ω).comp (continuous_min_stop σ ω)))
  have hbs := measurable_stopped (X := B) hB.2.1 hBc hσ
  have hym : ∀ t, Measurable[𝓕 t] (Y t) := fun t =>
    (hM.stronglyAdapted t).measurable.add ((hB.2.1 t).sub (hbs t))
  have hy0 : ∀ ω, Y 0 ω = 0 := fun ω => by simp [Y, h0]
  have hcc : ∀ ω, Continuous (C ω) := fun ω =>
    (hic ω).add (NNReal.continuous_coe.sub
      (NNReal.continuous_coe.comp (continuous_min_stop σ ω)))
  have hts := measurable_stopped (X := fun t _ => (t : ℝ)) (fun _ => measurable_const)
    (fun _ => NNReal.continuous_coe) hσ
  have hcm : ∀ r : ℝ≥0, Measurable[𝓕 r] fun ω => C ω r := fun r =>
    (him r).measurable.add (measurable_const.sub (hts r))
  have hc0 : ∀ ω, C ω 0 = 0 := fun ω => by simp [C, hi]
  have hb := stopped_clock_bounds hc hc1 hk hiσ hl hu
  have hcs : ∀ ω, StrictMono (C ω) := by
    intro ω s t hst
    exact sub_pos.mp ((mul_pos hc (sub_pos.mpr (NNReal.coe_lt_coe.mpr hst))).trans_le
      (hb s t hst.le ω).2)
  have hcl : ∀ ω r, c * r ≤ C ω r := by
    intro ω r
    have hx : c * ((r : ℝ) - ↑(0 : ℝ≥0)) ≤ C ω r - C ω 0 :=
      (hb 0 r (bot_le) ω).2
    simpa only [hc0, NNReal.coe_zero, sub_zero] using hx
  have he := continued_exp hB hBc hσ hM hQ hmc hic him hmσ hiσ hmK hiK hbK hσK hi
    (fun p q hpq ω => (hb p q hpq ω).1)
  have hw := isFilteredBrownianReal_timeChange (Q := P) hyc hym hy0 hcc hcs hc0 hc hcl hcm he
  refine ⟨_, _, _, hw, fun ω =>
    (hyc ω).comp (continuous_invClockT hcc hcs hc0 hc hcl ω), ?_⟩
  intro ω t ht
  have hci : C ω t = I t ω := by simp only [C,min_eq_left ht,sub_self,add_zero]
  have hn : 0 ≤ I t ω := by
    rw [← hci, ← hc0 ω]
    exact (hcs ω).monotone (bot_le)
  have hx : invClockT C (I t ω).toNNReal ω = t := by
    apply (hcs ω).injective
    rw [(invClock_eq_coe hcc hc0 hc hcl _ ω).2.1, Real.coe_toNNReal _ hn, hci]
  simp only [hx, Y, min_eq_left ht, sub_self, add_zero]

end IGBlueprint.Lib.N4_1
