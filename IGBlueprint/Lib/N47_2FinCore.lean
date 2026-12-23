import IGBlueprint.Lib.N47_2FinLow
import IGBlueprint.Lib.N47_2FinSys

/-!
# Node 47.2, no full fusion: a gap system does not collapse

For total weight at least `q / 2 - 2` the last gap, started at a small positive level, almost surely does not vanish
before it leaves the small levels.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal Real ENNReal Classical

namespace IGBlueprint.Lib.N47_2Fin

open IGBlueprint IGBlueprint.Lib.N35_2Fin InteractingSLE

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω}
  {ι : Type*} [Fintype ι] {ρ : ι → ℝ} {e ε η : ℝ} {m i₀ : ι} {X : ι → ℝ≥0 → Ω → ℝ} {B : ℝ≥0 → Ω → ℝ}

/-- The drift of the last gap, on the good set. -/
def vG (ρ : ι → ℝ) (m : ι) (X : ι → ℝ≥0 → Ω → ℝ) (G : Set Ω) (t : ℝ≥0) (ω : Ω) : ℝ :=
  if ω ∈ G then Real.cot (X m t ω / 2) + ∑ j, ρ j / 2 * Real.cot (X j t ω / 2) else 0

/-- The logarithmic rate of the distance, on the good set. -/
def wG (η : ℝ) (m i₀ : ι) (X : ι → ℝ≥0 → Ω → ℝ) (G : Set Ω) (t : ℝ≥0) (ω : Ω) : ℝ :=
  if ω ∈ G then -rate η m i₀ (fun i t => X i t ω) t else 0

theorem Sys.sum_int {X : ι → Angle} {B : Angle} (h : Sys ρ e ε m i₀ X B) (a b : ℝ) :
    IntervalIntegrable (fun u : ℝ => ∑ j, ρ j / 2 * Real.cot (X j u.toNNReal / 2)) volume a b := by
  have := IntervalIntegrable.sum Finset.univ fun j _ => (h.cot_int j a b).const_mul (ρ j / 2)
  exact this.congr fun u _ => by simp

theorem prog_ite {G : Set Ω} (hG : MeasurableSet G) (hGc : P Gᶜ = 0) {f : ℝ≥0 → Ω → ℝ}
    (hf : IsStronglyProgressive 𝓕 f) :
    IsStronglyProgressive (Ito.nullAugmented 𝓕 P) fun t ω => if ω ∈ G then f t ω else 0 := by
  intro i
  have h1 : MeasurableSet[Ito.nullAugmented 𝓕 P i] G := by
    have := Ito.measurableSet_nullAugmented_of_null (𝓕 := 𝓕) hG.compl hGc i
    simpa using this.compl
  have h2 : Measurable[(inferInstance : MeasurableSpace (Iic i)).prod (Ito.nullAugmented 𝓕 P i)] fun p : Iic i × Ω => f p.1 p.2 :=
    (hf i).measurable.mono (sup_le_sup le_rfl (MeasurableSpace.comap_mono (Ito.le_nullAugmented 𝓕 P i))) le_rfl
  exact (Measurable.ite (measurable_snd h1) h2 measurable_const).stronglyMeasurable

theorem dens_v (hX : ∀ i t, Measurable[𝓕 t] (X i t)) (hXc : ∀ i ω, Continuous (X i · ω)) {G : Set Ω}
    (hG : MeasurableSet G) (hGc : P Gᶜ = 0) (hS : ∀ ω ∈ G, Sys ρ e ε m i₀ (fun i t => X i t ω) (B · ω)) :
    Dens (Ito.nullAugmented 𝓕 P) (vG ρ m X G) := by
  have hp : ∀ i, IsStronglyProgressive 𝓕 (X i) := fun i =>
    StronglyAdapted.isStronglyProgressive_of_continuous (fun t => (hX i t).stronglyMeasurable) (hXc i)
  have hcot : Measurable fun x : ℝ => Real.cot (x / 2) := by
    have : (fun x : ℝ => Real.cot (x / 2)) = fun x => Real.cos (x / 2) / Real.sin (x / 2) :=
      funext fun x => Real.cot_eq_cos_div_sin _
    rw [this]; fun_prop
  refine ⟨prog_ite hG hGc fun i => ?_, fun ω a b => ?_⟩
  · refine Measurable.stronglyMeasurable ((hcot.comp (hp m i).measurable).add (Finset.measurable_sum _ fun j _ => ?_))
    exact (hcot.comp (hp j i).measurable).const_mul _
  · by_cases hω : ω ∈ G
    · simp only [vG, hω, ite_true]
      exact ((hS ω hω).cot_int m a b).add ((hS ω hω).sum_int a b)
    · simp only [vG, hω, ite_false]; exact intervalIntegrable_const

theorem dens_w (hη : 0 < η) (hX : ∀ i t, Measurable[𝓕 t] (X i t)) (hXc : ∀ i ω, Continuous (X i · ω)) {G : Set Ω}
    (hG : MeasurableSet G) (hGc : P Gᶜ = 0) (hS : ∀ ω ∈ G, Sys ρ e ε m i₀ (fun i t => X i t ω) (B · ω)) :
    Dens (Ito.nullAugmented 𝓕 P) (wG η m i₀ X G) := by
  have hp : ∀ i, IsStronglyProgressive 𝓕 (X i) := fun i =>
    StronglyAdapted.isStronglyProgressive_of_continuous (fun t => (hX i t).stronglyMeasurable) (hXc i)
  refine ⟨prog_ite hG hGc fun i => ?_, fun ω a b => ?_⟩
  · refine Measurable.stronglyMeasurable (Measurable.neg ?_)
    exact measurable_const.div (((hp m i).measurable.max measurable_const).mul (hp i₀ i).measurable)
  · by_cases hω : ω ∈ G
    · simp only [wG, hω, ite_true]
      exact ((hS ω hω).rate_int hη a b).neg
    · simp only [wG, hω, ite_false]; exact intervalIntegrable_const

/-- The level below which the system is studied. -/
def y₀ (ρ : ι → ℝ) : ℝ := min 1 (1 / (2 * (Cg ρ + 1)))

theorem y₀_pos (ρ : ι → ℝ) : 0 < y₀ ρ := by
  have := Cg_nonneg ρ
  exact lt_min one_pos (by positivity)

theorem y₀_small {x : ℝ} (hx : 0 ≤ x) (h : x ≤ y₀ ρ) : Cg ρ * x ^ 2 ≤ 1 / 2 := by
  have h0 := Cg_nonneg ρ
  have h1 : x ≤ 1 := h.trans (min_le_left _ _)
  have h2 : x ≤ 1 / (2 * (Cg ρ + 1)) := h.trans (min_le_right _ _)
  have h3 : x ^ 2 ≤ x := by nlinarith
  rw [le_div_iff₀ (by positivity)] at h2
  nlinarith

/-- **One localized event.** -/
theorem event_le [IsProbabilityMeasure P] (hB : IsFilteredBrownianReal 𝓕 B P) (hBc : ∀ ω, Continuous (B · ω))
    (hB0 : ∀ ω, B 0 ω = 0) (hX : ∀ i t, Measurable[𝓕 t] (X i t)) (hXc : ∀ i ω, Continuous (X i · ω)) {G : Set Ω}
    (hG : MeasurableSet G) (hGc : P Gᶜ = 0) (hS : ∀ ω ∈ G, Sys ρ e ε m i₀ (fun i t => X i t ω) (B · ω)) (hε : 0 < ε)
    (he : 1 ≤ e ^ 2) (htot : e ^ 2 / 2 - 2 ≤ ∑ j, ρ j) {s : ℝ} (hs : ∀ ω ∈ G, X m 0 ω = s) (hsy : s < y₀ ρ)
    (hη : 0 < η) (hηs : η ≤ s) (hη1 : η < 1) (n : ℕ) (T : ℝ≥0) :
    P {ω | ω ∈ G ∧ ∃ t ≤ T, X m t ω ≤ η ∧ ∀ u ≤ t, |B u ω| < n ∧ X m u ω < y₀ ρ ∧ Gq (vG ρ m X G) (wG η m i₀ X G) u ω < n} ≤
      ENNReal.ofReal ((-Real.log s + 4 * π / ((1 / e ^ 2) * min 1 ε) * s ^ (-(1 / e ^ 2)) + Cg ρ * T) / (-Real.log η)) := by
  have hv := dens_v hX hXc hG hGc hS
  have hw := dens_w hη hX hXc hG hGc hS
  have hB' : IsFilteredBrownianReal (Ito.nullAugmented 𝓕 P) B P := by
    have := (Ito.isFilteredBrownianReal_modify hB MeasurableSet.univ (by simp) fun ω _ => hBc ω).1
    simpa using this
  have hq : 0 < e ^ 2 := by linarith
  set β : ℝ := 1 / e ^ 2 with hβ
  have hβ0 : 0 < β := by positivity
  have hβ1 : β ≤ 1 := by rw [hβ, div_le_one hq]; exact he
  have hm : 0 < min 1 ε := lt_min one_pos hε
  set A : ℝ := 4 * π / (β * min 1 ε) with hA
  have hA0 : 0 ≤ A := by positivity
  -- the process is the last gap
  have hYX : ∀ ω ∈ G, ∀ t, Yq s e (vG ρ m X G) B t ω = X m t ω := fun ω hω t => by
    have h1 := (hS ω hω).eq m t
    have h2 : Iq (vG ρ m X G) t ω = cotInt (fun t => X m t ω) t + ∑ j, ρ j / 2 * cotInt (fun t => X j t ω) t := by
      unfold Iq cotInt
      simp only [vG, hω, ite_true]
      rw [intervalIntegral.integral_add ((hS ω hω).cot_int m _ _)
        ((hS ω hω).sum_int _ _),
        intervalIntegral.integral_finsetSum fun j _ => ((hS ω hω).cot_int j _ _).const_mul _]
      simp only [intervalIntegral.integral_const_mul]
    unfold Yq
    rw [h2, ← hs ω hω]
    linarith
  have hL : ∀ ω ∈ G, ∀ t : ℝ≥0, Iq (wG η m i₀ X G) t ω = -∫ u in (0 : ℝ)..t, rate η m i₀ (fun i t => X i t ω) u.toNNReal := by
    intro ω hω t
    unfold Iq
    simp only [wG, hω, ite_true]
    exact intervalIntegral.integral_neg
  refine measure_low_le (e := e) (G := G) hB' hv hw hBc hB0 ⟨hηs, hsy.le⟩ hη hη1 (min_le_left _ _) (Nat.cast_nonneg n) hA0
    (Cg_nonneg ρ) T (by rw [ae_iff]; exact hGc) (fun ω hω => ?_) fun ω hω hωE => ?_
  · have h := hS ω hω
    have hall : ∀ᵐ u ∂volume.restrict (Icc 0 (T : ℝ)), ∀ j, X j u.toNNReal ω ∈ Ioo 0 (2 * π) :=
      ae_all_iff.2 fun j => h.ae_mem j T
    filter_upwards [hall] with u hu hY
    rw [hYX ω hω] at hY
    set t := u.toNNReal with ht
    set x := X m t ω with hx
    set z := X i₀ t ω with hz
    have hx0 : 0 < x := (hu m).1
    have hz0 : 0 < z := (hu i₀).1
    have hxπ : x ≤ π := hY.2.trans ((min_le_left _ _).trans (by linarith [Real.pi_gt_three]))
    have hzx : z ≤ x := (h.le m t).1
    set V := Real.exp (-(-β * Iq (wG η m i₀ X G) t ω)) * x ^ (-β) with hV
    have hV0 : 0 ≤ V := mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hx0.le _)
    have hVb : (x - z) / x ≤ 2 * π * V := by
      have p0 : 0 ≤ (x - z) / x := div_nonneg (by linarith) hx0.le
      have p1 : (x - z) / x ≤ 1 := (div_le_one hx0).2 (by linarith)
      have p2 : (x - z) / x ≤ ((x - z) / x) ^ β := by
        calc (x - z) / x = ((x - z) / x) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge' p0 p1 hβ0.le hβ1
      have p3 : (x - z) / x ≤ 2 * π * Real.exp (Iq (wG η m i₀ X G) t ω) / x := by
        refine div_le_div_of_nonneg_right ?_ hx0.le
        have := h.decay hη t
        rwa [← hL ω hω] at this
      have p4 : ((x - z) / x) ^ β ≤ (2 * π * Real.exp (Iq (wG η m i₀ X G) t ω) / x) ^ β := Real.rpow_le_rpow p0 p3 hβ0.le
      have p5 : (2 * π * Real.exp (Iq (wG η m i₀ X G) t ω) / x) ^ β = (2 * π) ^ β * V := by
        rw [Real.div_rpow (by positivity) hx0.le, Real.mul_rpow (by positivity) (Real.exp_pos _).le, ← Real.exp_mul,
          hV, Real.rpow_neg hx0.le, div_eq_mul_inv, mul_assoc]
        congr 3; ring
      have p6 : (2 * π) ^ β ≤ 2 * π := by
        have h2π : 1 ≤ 2 * π := by linarith [Real.pi_gt_three]
        calc (2 * π) ^ β ≤ (2 * π) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h2π hβ1
          _ = 2 * π := Real.rpow_one _
      calc _ ≤ _ := p2.trans (p4.trans_eq p5)
        _ ≤ _ := mul_le_mul_of_nonneg_right p6 hV0
    have hgen := gen_ineq (ρ := ρ) (x := fun j => X j t ω) (ε := ε) (X := x) (z := z) (q := e ^ 2) (V := V) (β := β)
      (A := A) (d := 2 * π) (v := vG ρ m X G t ω) hε htot ⟨hx0, hxπ⟩ hz0 (h.le · t) hzx (h.low t)
      (y₀_small hx0.le hY.2) hβ0 (by rw [hβ, one_div, inv_mul_cancel₀ hq.ne']) hA0 hV0 hVb
      (by rw [hA]; field_simp; linarith) (by simp only [vG, hω, ite_true]; rfl)
    refine le_trans (le_of_eq ?_) hgen
    have hwv : wG η m i₀ X G t ω = -(2 / (x * z)) := by
      simp only [wG, hω, ite_true, rate]
      rw [max_eq_left hY.1]
    unfold gLog gPow gnq
    rw [← ht, hYX ω hω, ← hx, hwv]
    have r1 : x ^ (-β - 1) = x ^ (-β) / x := by rw [Real.rpow_sub hx0, Real.rpow_one]
    have r2 : x ^ (-β - 2) = x ^ (-β) / x ^ 2 := by
      rw [Real.rpow_sub hx0, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    beta_reduce
    rw [r1, r2, hV]
    simp only [zero_mul, neg_zero, Real.exp_zero, one_mul]
    field_simp
    ring
  · obtain ⟨-, t, htT, h1, h2⟩ := hωE
    refine ⟨t, htT, by rw [hYX ω hω]; exact h1, fun u hu => ?_⟩
    rw [hYX ω hω]
    exact h2 u hu

end IGBlueprint.Lib.N47_2Fin
