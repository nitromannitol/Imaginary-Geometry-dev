import IGBlueprint.Lib.N21_3Third
import InteractingSLE.Spec.Zhan.WordsSublinear

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N29_1
open IGBlueprint N21_3

/-- The common linear drift of the two exterior drivers, after eliminating
the bounded separator from the radial equation. -/
def driverDrift (p : Seed) : ℝ := 2*p.q*p.μ/(p.ρ+2)

def driverNoise (p : Seed) : ℝ := 2*Real.sqrt p.q/(p.ρ+2)

def driverError (p : Seed) : ℝ := |p.ρ| *fullTurn/(p.ρ+2)

/-- The reciprocal radial equation has a bounded error from its Brownian
linear phase, uniformly in the initial gap and angle. -/
theorem reciprocal_driver_bound {p : Seed} (hp : p.good) {r : Radial} {w v : ℝ} {B : Angle}
    (hs : r.solves p.q (-p.μ) (CircleWord.reciprocal w v p.ρ) B)
    (hB0 : B 0 = 0) (t : ℝ≥0) :
    |-(r.W t-r.W 0)-driverDrift p*t| ≤ driverNoise p*|B t|+driverError p := by
  rw [reciprocal_eq] at hs
  have htop := life_eq_top_of_solves_sw hp.2 hs
  let a := sw w v p.ρ 1
  let i : a.Idx := ⟨0,by change 0 < 1; decide⟩
  have hlt (u : ℝ≥0) : (u : ℝ≥0∞) ≤ r.life := by rw [htop]; exact le_top
  have hgap (u : ℝ≥0) : r.gap a i u ∈ Icc 0 fullTurn := by
    have h := ((hs.2 u (hlt u)).1).2 i
    change r.gap a i u ∈ Icc 0 fullTurn
    exact h
  have hV (u : ℝ≥0) : r.V 0 u = v+cotInt (r.gap a i) u := by
    have h := ((hs.2 u (hlt u)).2.2.1 i).2
    change r.V 0 u = a.v i+cotInt (r.gap a i) u at h
    rwa [sw_v] at h
  have hW (u : ℝ≥0) : r.W u = w+Real.sqrt p.q*B u+p.q*(-p.μ)*u-
      p.ρ*cotInt (r.gap a i) u/2 := by
    have h := (hs.2 u (hlt u)).2.2.2
    change r.W u = w+Real.sqrt p.q*B u+p.q*(-p.μ)*u-
      (∑ j : a.Idx,a.ρ j*cotInt (r.gap a j) u)/2 at h
    have he : ∑ j : a.Idx,a.ρ j*cotInt (r.gap a j) u = p.ρ*cotInt (r.gap a i) u := by
      rw [Finset.sum_eq_single i]
      · rw [sw_ρ]
      · intro j hj hn
        apply (hn ?_).elim
        apply Fin.ext
        exact (sw_idx_val w v p.ρ 1 j).trans (sw_idx_val w v p.ρ 1 i).symm
      · simp
    rwa [he] at h
  have hg (u : ℝ≥0) : r.gap a i u = r.V 0 u+fullTurn-r.W u := by
    rw [radial_gap_sw]
    simp [fullTurn]
  have hcoeff : p.ρ+2 ≠ 0 := by linarith [hp.2]
  have hidentity : -(r.W t-r.W 0)-driverDrift p*t =
      -driverNoise p*B t+(p.ρ/(p.ρ+2))*(r.gap a i t-r.gap a i 0) := by
    unfold driverDrift driverNoise
    rw [hg,hg]
    field_simp [hcoeff]
    have h0 := hW 0
    rw [hB0] at h0
    simp only [NNReal.coe_zero,mul_zero,add_zero] at h0
    linear_combination -2*hW t+2*h0-p.ρ*hV t+p.ρ*hV 0
  have hgapb : |r.gap a i t-r.gap a i 0| ≤ fullTurn := by
    rw [abs_le]
    exact ⟨by linarith [(hgap t).1,(hgap 0).2],by linarith [(hgap 0).1,(hgap t).2]⟩
  have hpos : 0 < p.ρ+2 := by linarith [hp.2]
  have hn : 0 ≤ driverNoise p := by
    unfold driverNoise
    exact div_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) hpos.le
  rw [hidentity]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_neg,abs_of_nonneg hn,abs_mul,abs_div,abs_of_pos hpos]
  unfold driverError
  calc _ ≤ driverNoise p*|B t|+(|p.ρ|/(p.ρ+2))*fullTurn :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_left hgapb (div_nonneg (abs_nonneg _) hpos.le))
  _ = _ := by ring

/-- The event of a large exterior driving deviation, written in restart coordinates. -/
def radialDriverTail (p : Seed) (t : ℝ≥0) (L : ℝ) : Set Radial :=
  {r | L ≤ |-(r.W t-r.W 0)-driverDrift p*t|}

theorem measurableSet_radialDriverTail (p : Seed) (t : ℝ≥0) (L : ℝ) :
    MeasurableSet (radialDriverTail p t L) := by
  have hm (u : ℝ≥0) := (measurable_pi_apply u).comp (measurable_fst.comp measurable_radial_obs)
  exact measurableSet_le measurable_const (continuous_abs.measurable.comp (((hm t).sub (hm 0)).neg.sub_const _))

/-- A uniform tail bound valid under every reciprocal radial restart law. -/
theorem radial_driver_tail_bound {p : Seed} (hp : p.good) {w v : ℝ}
    (hX : w-v ∈ Icc 0 fullTurn) {t : ℝ≥0} (ht : 0 < t) {L : ℝ} (hL : 0 < L) :
    radial p.q (-p.μ) (CircleWord.reciprocal w v p.ρ) (radialDriverTail p t L) ≤
      ENNReal.ofReal ((driverNoise p*Real.sqrt t+driverError p)/L) := by
  obtain ⟨E,F,X,B,hS,hLaw⟩ := radialLaw_reciprocal p hp hX
  obtain ⟨hP,hXm,hB,-,hsol⟩ := hS
  let ν := E.law
  haveI : IsProbabilityMeasure ν := hP
  have hpre := hB.1.toIsPreBrownianReal
  have hB0 := hpre.eval_zero_ae_eq_zero
  let G := fun ω => driverNoise p*|B t ω|+driverError p
  have hpos : 0 < p.ρ+2 := by linarith [hp.2]
  have hN : 0 ≤ driverNoise p := by
    unfold driverNoise
    exact div_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) hpos.le
  have hE : 0 ≤ driverError p := by
    unfold driverError fullTurn
    exact div_nonneg (mul_nonneg (abs_nonneg _) (by positivity)) hpos.le
  have hG : Integrable G ν := ((hpre.integrable_eval t).abs.const_mul _).add (integrable_const _)
  have hG0 : 0 ≤ᵐ[ν] G := Eventually.of_forall fun ω => by dsimp [G]; positivity
  have hsub : ∀ᵐ ω ∂ν, X ω ∈ radialDriverTail p t L → L ≤ G ω := by
    filter_upwards [hsol,hB0] with ω hh h0 hmem
    exact hmem.trans (reciprocal_driver_bound hp hh h0 t)
  have hmeas := measure_mono_ae hsub
  have hmarkov := mul_meas_ge_le_integral_of_nonneg hG0 hG L
  have hmean : ∫ ω, G ω ∂ν ≤ driverNoise p*Real.sqrt t+driverError p := by
    dsimp [G]
    rw [integral_add ((hpre.integrable_eval t).abs.const_mul _) (integrable_const _),
      integral_const_mul,integral_const,probReal_univ,one_smul]
    exact add_le_add (mul_le_mul_of_nonneg_left (InteractingSLE.Zhan.integral_abs_le_sqrt hpre ht) hN) le_rfl
  rw [← hLaw.2,Measure.map_apply_of_aemeasurable hLaw.1 (measurableSet_radialDriverTail p t L)]
  refine hmeas.trans ?_
  exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top ν _) (by positivity)).2
    ((le_div_iff₀ hL).2 (by rw [mul_comm]; exact hmarkov.trans hmean))

/-- The same uniform tail estimate holds for the whole-plane real driver,
by disintegration at its capacity-zero restart. -/
theorem plane_driver_tail_bound {p : Seed} (hp : p.good) {t : ℝ≥0} (ht : 0 < t)
    {L : ℝ} (hL : 0 < L) :
    p.rayLaw {e | L ≤ |e.U t-e.U 0-driverDrift p*t|} ≤
      ENNReal.ofReal ((driverNoise p*Real.sqrt t+driverError p)/L) := by
  have hPL := rayLaw_planeLaw p hp
  haveI := hPL.1
  let B := radialDriverTail p t L
  have hB := measurableSet_radialDriverTail p t L
  obtain ⟨-, -, -, -,hrect⟩ := (hPL.2.2 0).2.2
  have hr := hrect univ B MeasurableSet.univ hB
  have he : {e : PlaneRay | e.record p.ρ 0 ∈ univ ∧ e.inward 0 ∈ B} =
      {e : PlaneRay | L ≤ |e.U t-e.U 0-driverDrift p*t|} := by
    ext e
    simp only [mem_setOf_eq,mem_univ,true_and,B,radialDriverTail]
    change (L ≤ |-((e.w 0-(e.U (0+(t : ℝ))-e.U 0))-(e.w 0-(e.U (0+(0 : ℝ))-e.U 0)))-driverDrift p*t|) ↔ _
    simp only [zero_add,sub_self,sub_zero]
    rw [show -(e.w 0-(e.U t-e.U 0)-e.w 0) = e.U t-e.U 0 by ring]
  rw [he,preimage_univ,Measure.restrict_univ] at hr
  rw [hr]
  have hpoint : ∀ᵐ e ∂p.rayLaw,
      radial p.q (-p.μ) (e.record p.ρ 0).2.2 B ≤
        ENNReal.ofReal ((driverNoise p*Real.sqrt t+driverError p)/L) := by
    filter_upwards [hPL.2.1] with e he
    have hX := ((he.1 0).2.2.2 0 le_rfl).1
    have hw : e.w 0-e.v 0 ∈ Icc 0 fullTurn := by simpa only [PlaneRay.v,sub_sub_cancel] using hX
    exact radial_driver_tail_bound hp hw ht hL
  exact (lintegral_mono_ae hpoint).trans_eq (by simp)

/-- For every fixed positive capacity step, the real driver minus its deterministic
linear drift is sublinear in probability. -/
theorem plane_driver_sublinear {p : Seed} (hp : p.good) {c : ℝ} (hc : 0 < c)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => p.rayLaw {e | ε*n ≤ |e.U (n*c)-e.U 0-driverDrift p*(n*c)|})
      atTop (𝓝 0) := by
  have hlim : Tendsto (fun n : ℕ => (driverNoise p*Real.sqrt (n*c)+driverError p)/(ε*n)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => (Real.sqrt (n : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    have h2 : Tendsto (fun n : ℕ => ((n : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have h3 := (h1.const_mul (driverNoise p*Real.sqrt c/ε)).add (h2.const_mul (driverError p/ε))
    simp only [mul_zero,add_zero] at h3
    refine h3.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : 0 < (n : ℝ) := by exact_mod_cast Nat.succ_le_iff.1 hn
    rw [Real.sqrt_mul hn0.le]
    have hs0 : Real.sqrt n ≠ 0 := (Real.sqrt_pos.2 hn0).ne'
    have hsq : Real.sqrt (n : ℝ)^2 = n := Real.sq_sqrt hn0.le
    have hrel : Real.sqrt (n : ℝ)*Real.sqrt n = n := by nlinarith [hsq]
    field_simp [hε.ne',hn0.ne',hs0]
    linear_combination -(driverNoise p * Real.sqrt c)*hrel
  have hlim' := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlim
  simp only [ENNReal.ofReal_zero] at hlim'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim'
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast Nat.succ_le_iff.1 hn
  let t := ((n : ℝ)*c).toNNReal
  have ht : (t : ℝ) = n*c := Real.coe_toNNReal _ (by positivity)
  have ht0 : 0 < t := by exact_mod_cast (show 0 < (t : ℝ) by rw [ht]; positivity)
  have h := plane_driver_tail_bound hp ht0 (L := ε*n) (by positivity)
  simpa only [ht,Function.comp_def] using h

end IGBlueprint.Lib.N29_1
