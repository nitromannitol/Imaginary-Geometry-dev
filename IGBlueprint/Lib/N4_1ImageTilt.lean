import IGBlueprint.Lib.N4_1ImageRead
import IGBlueprint.Lib.N4_1ItoRepresent

/-!
# Node 4.1, the law of the image: the change of law and of clock

`Fam.tilt`: under an equivalent law `Q`, the driver of `B` minus the drift of the word of `B`, over
`√q`, is up to the end the path of a Brownian motion `γ` of the filtration of the image clock.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N4_1Image
open IGBlueprint IGBlueprint.Lib.N4_1 IGBlueprint.Lib.N4_1Parts IGBlueprint.Lib.N6_1
open InteractingSLE InteractingSLE.Sec2 InteractingSLE.Girsanov InteractingSLE.MartChar
  InteractingSLE.MartChar.RealFlow InteractingSLE.ZhanGT4

/-- The image clock, run at unit speed after the end. -/
def clk {Ω : Type} (s : Ω → ℝ≥0 → ℝ≥0) (σ : Ω → ℝ≥0) (ω : Ω) (t : ℝ≥0) : ℝ :=
  (s ω (min t (σ ω)) : ℝ) + ((t : ℝ) - ↑(min t (σ ω)))

variable {q : ℝ} {N : Nest} {A B : Launch} {l r K : ℝ} {Ω : Type} [mΩ : MeasurableSpace Ω]
  {P : Measure Ω} {𝓗 : Filtration ℝ≥0 mΩ} {X Y : Ω → Stage} {σ : Ω → ℝ≥0} {s : Ω → ℝ≥0 → ℝ≥0}
  {f : Ω → ℝ≥0 → ℂ → ℂ} {β : ℝ≥0 → Ω → ℝ} {E : Set Ω}

/-- The drift of the change of law: the change of drift, clamped at its bound and cut at a fixed
time after the end. -/
def thP (q K : ℝ) (A B : Launch) (X Y : Ω → Stage) (σ : Ω → ℝ≥0) (s : Ω → ℝ≥0 → ℝ≥0)
    (f : Ω → ℝ≥0 → ℂ → ℂ) : ℝ≥0 → Ω → ℝ :=
  cutAt (fun t ω => clampR (cth q K A B) (thD q A B (X ω) (Y ω) (σ ω) (s ω) (f ω) (pS (σ ω) t)))
    (K.toNNReal + 1)

variable (H : Fam q N A B l r K P 𝓗 X Y σ s f β E)
include H

theorem Fam.exists_mem : ∃ ω, ω ∈ E := by
  have := H.prob
  by_contra hn
  push Not at hn
  have h : Eᶜ = univ := eq_univ_of_forall hn
  have h1 := H.Ep
  rw [h, measure_univ] at h1
  exact one_ne_zero h1

theorem Fam.oneK : 1 ≤ K := by
  obtain ⟨ω, hω⟩ := H.exists_mem
  exact (H.smp ω hω).real.one

theorem Fam.q0 : 0 < q := by
  obtain ⟨ω, hω⟩ := H.exists_mem
  exact (H.smp ω hω).hq

theorem Fam.cth0 : 0 ≤ cth q K A B := by
  have h1 := H.oneK
  have h2 := tw_nonneg A.word
  have h3 := tw_nonneg B.word
  unfold cth
  positivity

theorem Fam.prog_thP : IsStronglyProgressive 𝓗 (thP q K A B X Y σ s f) :=
  isStronglyProgressive_cutAt (fun t => (continuous_clampR _).comp_stronglyMeasurable
    (H.prog_th t)) _

theorem Fam.thP_le (t : ℝ≥0) (ω : Ω) : |thP q K A B X Y σ s f t ω| ≤ |cth q K A B| :=
  abs_cutAt_le (fun _ _ => abs_clampR_le H.cth0 _) _ _ _

theorem Fam.reg_thP : IsRiemannRegular P (thP q K A B X Y σ s f) := by
  refine isRiemannRegular_cutAt ?_ _
  filter_upwards [ae_iff.2 H.Ep] with ω hω
  filter_upwards [(H.smp ω hω).thD_stop] with u hu
  exact (continuous_clampR _).continuousAt.comp_continuousWithinAt hu

theorem Fam.energy (ω : Ω) (t : ℝ≥0) : quadInt (thP q K A B X Y σ s f) t ω ≤
    |cth q K A B| ^ 2 * ((K.toNNReal + 1 : ℝ≥0) : ℝ) := by
  set n : ℝ≥0 := K.toNNReal + 1
  set θ := thP q K A B X Y σ s f with hθ
  have hm : ∀ T : ℝ, IntervalIntegrable (fun u : ℝ => θ u.toNNReal ω ^ 2) volume 0 T := fun T => by
    refine (intervalIntegrable_const (c := |cth q K A B| ^ 2)).mono_fun
      ((measurable_time_of_progressive H.prog_thP ω).pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun u => ?_)
    show ‖θ u.toNNReal ω ^ 2‖ ≤ ‖|cth q K A B| ^ 2‖
    rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (sq_nonneg _), ← sq_abs (θ _ ω)]
    exact pow_le_pow_left₀ (abs_nonneg _) (H.thP_le _ _) 2
  have hb : ∀ T : ℝ≥0, quadInt θ T ω ≤ |cth q K A B| ^ 2 * T := fun T => by
    have h := intervalIntegral.integral_mono_on T.coe_nonneg (hm T)
      (intervalIntegrable_const (c := |cth q K A B| ^ 2)) fun u _ => by
        rw [← sq_abs (θ _ ω)]; exact pow_le_pow_left₀ (abs_nonneg _) (H.thP_le _ _) 2
    refine h.trans (le_of_eq ?_)
    rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  rcases le_total t n with h | h
  · exact (hb t).trans (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.2 h) (sq_nonneg _))
  · refine le_trans (le_of_eq ?_) (hb n)
    unfold quadInt
    rw [← intervalIntegral.integral_add_adjacent_intervals (hm n) ((hm n).symm.trans (hm t))]
    have : ∫ u in (n : ℝ)..t, θ u.toNNReal ω ^ 2 = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun u hu => ?_]
      · simp
      · rw [uIcc_of_le (NNReal.coe_le_coe.2 h)] at hu
        have : n ≤ u.toNNReal := by
          rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (n.coe_nonneg.trans hu.1)]; exact hu.1
        show θ u.toNNReal ω ^ 2 = 0
        rw [hθ, thP, cutAt_of_le this]; ring
    rw [this, add_zero]

/-- **The changed Brownian path up to the end.** -/
theorem Fam.tilt_path {ω : Ω} (hω : ω ∈ E) (t : ℝ≥0) :
    girsanovProcess β (thP q K A B X Y σ s f) (min t (σ ω)) ω =
      Md q B (X ω) (Y ω) (σ ω) (s ω) (f ω) t := by
  have HS := H.smp ω hω
  have e : Md q B (X ω) (Y ω) (σ ω) (s ω) (f ω) t =
      Md q B (X ω) (Y ω) (σ ω) (s ω) (f ω) (min t (σ ω)) := by unfold Md; rw [pS_min]
  rw [e, HS.md_eq (H.pos ω hω) (H.bc ω) (min_le_right _ _)]
  show β _ ω + drift _ _ ω = _
  congr 1
  unfold drift
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [HS.thD_le] with u hu hut
  rw [uIoc_of_le (NNReal.coe_nonneg _)] at hut
  have huS : u ∈ Icc (0 : ℝ) (σ ω) :=
    ⟨hut.1.le, hut.2.trans (NNReal.coe_le_coe.2 (min_le_right _ _))⟩
  obtain ⟨h1, h2⟩ := toNN huS
  have hK : (σ ω : ℝ) ≤ K := HS.real.TK
  have hlt : u.toNNReal < K.toNNReal + 1 := by
    refine lt_of_le_of_lt h1 (lt_of_le_of_lt ?_ (lt_add_one _))
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (zero_le_one.trans H.oneK)]; exact hK
  rw [thP, cutAt_of_lt hlt, pS_of_le h1, h2]
  exact clampR_of_abs_le (hu huS)

/-- **The change of law and of clock.** -/
theorem Fam.tilt : ∃ Q : Measure Ω, MathFin.IsEquivProbMeasure P Q ∧
    ∃ (hτ : ∀ u, IsStoppingTime 𝓗 (invClock (clk s σ) u))
      (hmono : ∀ u v, u ≤ v → ∀ ω, invClock (clk s σ) u ω ≤ invClock (clk s σ) v ω)
      (γ : ℝ≥0 → Ω → ℝ),
      IsFilteredBrownianReal (Zhan.Retarget.timeChangeFilt 𝓗 hτ hmono) γ Q ∧
      (∀ ω, Continuous (γ · ω)) ∧
      ∀ ω ∈ E, ∀ u ≤ s ω (σ ω), √q * γ u ω = (Y ω).toDrive.realDriver u -
        ∫ v in (0 : ℝ)..u, wdrift B.word (Y ω).toDrive.realDriver v := by
  have hK := H.oneK
  have hK0 : 0 < K := by linarith
  have hsq : 0 < √q := Real.sqrt_pos.2 H.q0
  set θ := thP q K A B X Y σ s f with hθ
  obtain ⟨hQ, hbm⟩ := isFilteredBrownianReal_girsanovTail H.bm H.prog_thP H.thP_le H.reg_thP
    (ae_of_all _ H.energy)
  set Q := girsanovMeasureTail P 𝓗 β θ with hQdef
  obtain ⟨C₀, ⟨h1, h2, h3⟩, hito⟩ := Smp.ito H.q0 hK B l
  have hc : ∀ ω, Continuous (girsanovProcess β θ · ω) := fun ω =>
    (H.bc ω).add (Girsanov.continuous_drift H.prog_thP H.thP_le ω)
  have hB0 : ∀ ω ∉ E, ∀ t, girsanovProcess β θ (min t (σ ω)) ω = 0 := fun ω hω t => by
    rw [(H.triv ω hω).S0, min_eq_right (zero_le (a := t))]
    show β 0 ω + drift θ 0 ω = 0
    rw [H.bz ω hω, drift, NNReal.coe_zero, intervalIntegral.integral_same, zero_add]
  have hC0 : 0 ≤ C₀ := by linarith
  have hEQ : ∀ᵐ ω ∂Q, ω ∈ E := hQ.ac.ae_le (ae_iff.2 H.Ep)
  have key := moving_chart_representation (P := Q) (𝓕 := 𝓗) (B := girsanovProcess β θ)
    (G := fun t ω => Gd q B (Y ω) (σ ω) (s ω) t) (D := fun t ω => Dd (X ω) (f ω) (σ ω) t)
    (H := fun t ω => Hd q (X ω) (f ω) (σ ω) t) (I := fun t ω => (s ω (min t (σ ω)) : ℝ))
    (K := C₀) (C := C₀) (c := (K ^ 2)⁻¹) (σ := σ) hbm hc H.stop h1 hC0
    (fun ω => ?_) (fun t ω => ?_) (fun t => (H.meas_D t).stronglyMeasurable)
    (fun t => (((H.meas_Ht t).const_mul √q).div_const 2).stronglyMeasurable)
    (fun t => (H.adapted_G t).stronglyMeasurable)
    (fun t => (measurable_coe_nnreal_real.comp (H.ms t)).stronglyMeasurable)
    (fun t ω => ?_) (fun t ω => ?_) (fun t ω => ?_) (fun t ω => ?_) (fun ω => ?_) H.cD
    (fun t ω => by simp only [Gd, pS_min]) (fun t ω => by simp only [Dd, pS_min])
    (fun t ω => by simp only [min_assoc, min_self]) (fun ω t ht => ?_) ?_ (fun ω => ?_)
    (fun ω => NNReal.continuous_coe.comp (H.cc ω)) (by positivity)
    (inv_le_one_of_one_le₀ (one_le_pow₀ hK)) (fun ω t ht => ?_)
  · obtain ⟨hτ, hmono, γ, hγ, hγc, hγe⟩ := key
    refine ⟨Q, hQ, hτ, hmono, γ, hγ, hγc, fun ω hω u hu => ?_⟩
    obtain ⟨t, ht, rfl⟩ := (H.smp ω hω).onto hu
    have h := hγe ω t ht
    simp only [min_eq_left ht, Real.toNNReal_coe] at h
    rw [h, Gd, clock_pS, min_eq_left ht]
    field_simp
  · by_cases hω : ω ∈ E
    · exact (hito (H.smp ω hω)).1
    · rw [(H.triv ω hω).S0]; exact hC0
  · by_cases hω : ω ∈ E
    · rw [H.tilt_path hω]; exact (hito (H.smp ω hω)).2.1 t
    · rw [hB0 ω hω, abs_zero]; exact hC0
  · by_cases hω : ω ∈ E
    · exact (hito (H.smp ω hω)).2.2.1 t
    · rw [Dd, (H.triv ω hω).Dt_eq, abs_one]; exact h1
  · by_cases hω : ω ∈ E
    · exact (hito (H.smp ω hω)).2.2.2.1 t
    · rw [Hd, (H.triv ω hω).Ht_eq, mul_zero, zero_div, abs_zero]; exact hC0
  · by_cases hω : ω ∈ E
    · exact (hito (H.smp ω hω)).2.2.2.2.1 t
    · rw [Gd, clock_pS, N6_1.realDriver_coe]
      simpa [(H.triv ω hω).s0, (H.triv ω hω).bW] using hC0
  · by_cases hω : ω ∈ E
    · rw [abs_of_nonneg (NNReal.coe_nonneg _)]
      exact le_trans (NNReal.coe_le_coe.2 ((H.smp ω hω).clock_mono (min_le_right _ _)))
        ((H.smp ω hω).two.setup.clock_le.trans h3)
    · simpa [(H.triv ω hω).s0] using hC0
  · by_cases hω : ω ∈ E
    · exact (H.smp ω hω).Gd_cont
    · simp only [Gd, clock_pS, N6_1.realDriver_coe, (H.triv ω hω).s0]
      exact continuous_const
  · by_cases hω : ω ∈ E
    · have HS := H.smp ω hω
      have h := HS.two.setup.clock_eq (coe_mem ht)
      simp only [min_eq_left ht]
      rw [clock_coe ht] at h
      rw [h]
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [uIcc_of_le t.coe_nonneg] at hu
      obtain ⟨k1, k2⟩ := toNN (S := σ ω) ⟨hu.1, hu.2.trans (NNReal.coe_le_coe.2 ht)⟩
      simp only [Dd, pS_of_le k1, k2, Dt]
    · have ht0 : t = 0 := by rw [(H.triv ω hω).S0] at ht; exact le_antisymm ht bot_le
      subst ht0
      simp [(H.triv ω hω).s0]
  · filter_upwards [hEQ] with ω hω
    have h := (hito (H.smp ω hω)).2.2.2.2.2
    have hp : ∀ t, girsanovProcess β θ (min t (σ ω)) ω =
        Md q B (X ω) (Y ω) (σ ω) (s ω) (f ω) t := H.tilt_path hω
    simp only [hp]
    exact h
  · show Gd q B (Y ω) (σ ω) (s ω) 0 = 0
    rw [Gd, clock_pS, H.c0, NNReal.coe_zero, intervalIntegral.integral_same, sub_zero,
      show (Y ω).toDrive.realDriver 0 = (Y ω).W (0 : ℝ).toNNReal from rfl, Real.toNNReal_zero,
      H.zB, zero_div]
  · by_cases hω : ω ∈ E
    · obtain ⟨k1, k2, -⟩ := (H.smp ω hω).Dt_bd (pS_mem (σ ω) t)
      have hKi : 0 < K⁻¹ := inv_pos.2 hK0
      constructor
      · rw [← inv_pow]; exact pow_le_pow_left₀ hKi.le k1 2
      · exact (pow_le_pow_left₀ (hKi.le.trans k1) k2 2).trans h2
    · rw [Dd, (H.triv ω hω).Dt_eq, one_pow]
      exact ⟨inv_le_one_of_one_le₀ (one_le_pow₀ hK), h1⟩

end IGBlueprint.Lib.N4_1Image
