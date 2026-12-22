import IGBlueprint.Lib.N21_3FinGauss
import IGBlueprint.Lib.N21_3FinGMeas
import IGBlueprint.Lib.N21_3FinNoise

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Complex ProbabilityTheory
open scoped Real

/-! # Node 21.3: the joint conditional characters of a mass-zero test and a centre test

`JointData` collects, for a plane prescription, the conditional mean `m u` of a mass-zero test off
the origin: the joint characters with the centre test at every time up to `T`, and the decay of
`m s` as `s → -∞`. -/

namespace IGBlueprint.Lib.N21_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N21_3 IGBlueprint.Lib.N21_2Fin

theorem gen_adm {e : PlaneRay} (he : e.admissible) : e.generated := fun t => (he.2 t).1

/-- The conditional means of the test `φ` against the centre test `ψ`. -/
structure JointData (p : Seed) (K : Measure (PlanePair p)) (T ρ : ℝ) (φ ψ : PlaneTest)
    (m : ℝ → PlanePair p → ℝ) : Prop where
  char : ∀ u ≤ T, ∀ ξ ω : ℝ, (∃ k : ℤ, p.r * ω = 2 * π * k) →
    K[fun x : PlanePair p => x.2.character (ξ • φ + ω • ψ) | recFilt K p.ρ u] =ᵐ[K]
      fun x => charGaussian (ξ * m u x + ω * centerValue x.1 p u)
        (ξ ^ 2 * gq x.1 u φ + 2 * ξ * ω * hq x.1 u φ ψ + ω ^ 2 * gq x.1 u ψ)
  small : ∀ s ≤ T, 161 * Real.exp s ≤ ρ → ∀ᵐ x ∂K,
    |m s x| ≤ (farConst p * (1 / ρ) * ∫ z, |φ z|) * Real.exp s

theorem mass_lin (φ ψ : PlaneTest) (a b : ℝ) :
    mass (a • φ + b • ψ) = a * mass φ + b * mass ψ := by
  have hφ : Integrable (φ : ℂ → ℝ) := φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport
  have hψ : Integrable (ψ : ℂ → ℝ) := ψ.continuous.integrable_of_hasCompactSupport ψ.hasCompactSupport
  show ∫ z, (a * φ z + b * ψ z) = a * (∫ z, φ z) + b * ∫ z, ψ z
  rw [integral_add (hφ.const_mul a) (hψ.const_mul b), integral_const_mul, integral_const_mul]

theorem small_mean {e : PlaneRay} (he : e.admissible) (p : Seed) {ρ s : ℝ} (hρ : 0 < ρ)
    (hs : 161 * Real.exp s ≤ ρ) {φ : PlaneTest} (hφ0 : mass φ = 0) (hφ : OffZero ρ φ)
    {M : PlaneField} {n : ℤ}
    (hM : Represents M (e.outside s) (fun z => e.mean p s z + n * p.r)) :
    |M φ| ≤ (farConst p * (1 / ρ) * ∫ z, |φ z|) * Real.exp s := by
  have hE := Real.exp_pos s
  have hφi : Integrable (φ : ℂ → ℝ) := φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport
  have hext : ∀ z ∈ tsupport (φ : ℂ → ℝ), z ∈ e.exterior s := fun z hz =>
    norm_exterior (gen_adm he) (by have := hφ z hz; linarith)
  have h0 : 0 ≤ (farConst p * (1 / ρ) * ∫ z, |φ z|) * Real.exp s := by
    have := farConst_nonneg p
    have h2 : 0 ≤ ∫ z, |φ z| := integral_nonneg fun z => abs_nonneg _
    positivity
  rw [hM φ fun z hz => exterior_subset_outside (reciprocalDisk_inv he s) (hext z hz)]
  by_cases hi : Integrable (fun z => (e.mean p s z + n * p.r) * φ z)
  · set c := meanDisc e p s 0 + n * p.r with hc
    have e1 : ∫ z, (e.mean p s z + n * p.r) * φ z =
        ∫ z, ((e.mean p s z + n * p.r) * φ z - c * φ z) := by
      rw [integral_sub hi (hφi.const_mul c), integral_const_mul,
        show (∫ z, φ z) = 0 from hφ0, mul_zero, sub_zero]
    rw [e1, ← Real.norm_eq_abs, mul_right_comm, ← integral_const_mul]
    refine norm_integral_le_of_norm_le (hφi.abs.const_mul _) (Eventually.of_forall fun z => ?_)
    by_cases hz : φ z = 0
    · simp [hz]
    · have hzs := subset_tsupport _ hz
      have h1 := far_mean (gen_adm he) p hρ hs (hφ z hzs).le
      rw [PlaneRay.mean, ite_eq_left (hext z hzs), ← sub_mul, norm_mul, Real.norm_eq_abs,
        Real.norm_eq_abs, hc, add_sub_add_right_eq_sub]
      refine mul_le_mul_of_nonneg_right (h1.trans (le_of_eq ?_)) (abs_nonneg _)
      ring
  · rw [integral_undef hi, abs_zero]; exact h0

variable {p : Seed} {K : Measure (PlanePair p)}

theorem exists_jointData (hK : PlanePrescription p K) {T ρ : ℝ} (hρ : 0 < ρ)
    {φ ψ : PlaneTest} (hφ0 : mass φ = 0) (hφ : OffZero ρ φ) (hψ : IsCenter p T ψ)
    (hψρ : OffZero ρ ψ) : ∃ m, JointData p K T ρ φ ψ m := by
  obtain ⟨M, hM, -⟩ := exists_charMart K hK
  refine ⟨fun u x => M u x φ, ⟨fun u hu ξ ω ⟨k, hk⟩ => ?_, fun s hs hsρ => ?_⟩⟩
  · have hres : resonant p.r (ξ • φ + ω • ψ) := ⟨k, by
      rw [mass_lin, hφ0, hψ.mass_one, ← hk]; ring⟩
    filter_upwards [(hM u).2.2.2 _ hres, (hM u).1, hK.2.2.1] with x hx hxM he
    rw [hx]
    obtain ⟨n, hn⟩ := hxM.2
    have hMφ : M u x (ξ • φ + ω • ψ) = ξ * M u x φ + ω * (centerValue x.1 p u + n * p.r) := by
      rw [map_add, map_smul, map_smul, hψ.mean x.1 he u hu _ n hn]; rfl
    have hV := gq_quad' (gen_adm he) hρ u hφ hψρ ξ ω
    unfold gq at hV ⊢
    rw [hMφ, hV]
    have e : ξ * M u x φ + ω * (centerValue x.1 p u + n * p.r) =
        (ξ * M u x φ + ω * centerValue x.1 p u) + 2 * π * ((n * k : ℤ) : ℝ) := by
      push_cast; linear_combination (n : ℝ) * hk
    rw [e, charGaussian_add_period]
  · filter_upwards [(hM s).1, hK.2.2.1] with x hxM he
    obtain ⟨n, hn⟩ := hxM.2
    exact small_mean he p hρ hsρ hφ0 hφ hn

/-- The variance of the centre test is bounded at a fixed time, uniformly over rays. -/
theorem exists_var_bound {T ρ : ℝ} (hρ : 0 < ρ) {ψ : PlaneTest} (hψ : IsCenter p T ψ)
    (hψρ : OffZero ρ ψ) {u : ℝ} (hu : u ≤ T) :
    ∃ B, ∀ e : PlaneRay, e.admissible → |gq e u ψ| ≤ B := by
  set s := min u (Real.log (ρ / 160)) with hs
  have hsu : s ≤ u := min_le_left _ _
  have hE : 160 * Real.exp s ≤ ρ := by
    have h : Real.exp s ≤ ρ / 160 := by
      rw [← Real.exp_log (show 0 < ρ / 160 by positivity)]
      exact Real.exp_le_exp.2 (min_le_right _ _)
    linarith
  obtain ⟨ψ', hψ'⟩ := exists_test_window (W := outWin ρ) ψ hψρ
  refine ⟨|farVar ψ' s| + 130 * Real.exp s / ρ * (∫ z, |ψ' z|) ^ 2 + (u - s), fun e he => ?_⟩
  have h1 := hψ.var e he s u hsu hu
  have h2 := far_green (φ := ψ') (gen_adm he) hρ hE
    (outWin_subset (gen_adm he) (by linarith [Real.exp_pos s])) (by rw [hψ']; exact fun z hz => (hψρ z hz).le)
  have h3 : gq e s ψ = greenCov (e.outside s) ψ' ψ' := by rw [hψ']; rfl
  rw [← h3] at h2
  rw [h1]
  have h4 := abs_sub_abs_le_abs_sub (gq e s ψ) (farVar ψ' s)
  have h5 := abs_sub (gq e s ψ) (u - s)
  rw [abs_of_nonneg (sub_nonneg.2 hsu)] at h5
  linarith

section Moments

variable (hp : p.good) (hK : PlanePrescription p K) {T ρ : ℝ} (hρ : 0 < ρ) {φ ψ : PlaneTest}
  (hφ0 : mass φ = 0) (hφ : OffZero ρ φ) (hψ : IsCenter p T ψ) (hψρ : OffZero ρ ψ)
  {m : ℝ → PlanePair p → ℝ} (hm : JointData p K T ρ φ ψ m)
include hK hφ0 hm

omit hφ0 hK in
theorem meas_mg {u : ℝ} (hu : u ≤ T) : AEStronglyMeasurable (m u) K ∧
    AEStronglyMeasurable (fun x : PlanePair p => gq x.1 u φ) K := by
  refine aestronglyMeasurable_of_charGaussian fun ξ => ?_
  have h := hm.char u hu ξ 0 ⟨0, by simp⟩
  refine ((stronglyMeasurable_condExp.mono ((recFilt K p.ρ).le u)).aestronglyMeasurable.congr
    h).congr (Eventually.of_forall fun x => ?_)
  simp

include hp hρ hφ in
/-- **The second moment of the conditional mean.** -/
theorem moment {u : ℝ} (hu : u ≤ T) : Integrable (fun x => m u x ^ 2) K ∧
    Integrable (fun x : PlanePair p => gq x.1 u φ) K ∧
    (∫ x, m u x ^ 2 ∂K) + ∫ x : PlanePair p, gq x.1 u φ ∂K = planeCov φ φ := by
  have : IsProbabilityMeasure K := hK.1
  obtain ⟨h1, h2⟩ := meas_mg hm hu
  refine second_moment h1 h2 (hK.2.2.1.mono fun x he => gq_nonneg' (gen_adm he) hρ u hφ) fun l => ?_
  have hres : resonant p.r (l • φ + (0 : ℝ) • ψ) := ⟨0, by
    rw [mass_lin, hφ0]; simp⟩
  have h := hm.char u hu l 0 ⟨0, by simp⟩
  have e1 : ∫ x, charGaussian (l * m u x) (l ^ 2 * gq x.1 u φ) ∂K =
      ∫ x : PlanePair p, x.2.character (l • φ + (0 : ℝ) • ψ) ∂K := by
    refine Eq.trans ?_ (integral_condExp ((recFilt K p.ρ).le u))
    refine integral_congr_ae (h.mono fun x hx => ?_)
    beta_reduce
    rw [hx]; simp
  rw [e1, ← integral_map (f := fun h : WPField p.r => h.character (l • φ + (0 : ℝ) • ψ))
    measurable_snd.aemeasurable (N21_2.measurable_character (r_pos hp) hres).aestronglyMeasurable, hK.2.1.2 _ hres, ite_eq_left (by
      rw [mass_lin, hφ0]; simp)]
  congr 1
  rw [zero_smul, add_zero]
  unfold planeCov
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  beta_reduce
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  show -Real.log ‖z - w‖ * (l * φ z) * (l * φ w) = l ^ 2 * (-Real.log ‖z - w‖ * φ z * φ w)
  ring

include hp hρ hφ hψ hψρ in
theorem integrable_parts {u : ℝ} (hu : u ≤ T) : Integrable (m u) K ∧
    Integrable (fun x : PlanePair p => hq x.1 u φ ψ) K := by
  have : IsProbabilityMeasure K := hK.1
  obtain ⟨h1, h2, -⟩ := moment hp hK hρ hφ0 hφ hm hu
  obtain ⟨m1, -⟩ := meas_mg hm hu
  obtain ⟨B, hB⟩ := exists_var_bound hρ hψ hψρ hu
  refine ⟨?_, ?_⟩
  · refine Integrable.mono' (h1.add (integrable_const 1)) m1 (Eventually.of_forall fun x => ?_)
    show |m u x| ≤ m u x ^ 2 + 1
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (m u x - 1), sq_nonneg (m u x + 1)]
  · obtain ⟨G, mG, hG⟩ := exists_meas_hq u φ ψ
    have hm' : AEStronglyMeasurable (fun x : PlanePair p => hq x.1 u φ ψ) K :=
      ((mG.comp measurable_fst).aestronglyMeasurable).congr
        (hK.2.2.1.mono fun x he => hG x.1 (trOk_of (gen_adm he)))
    refine Integrable.mono' ((h2.add (integrable_const B)).div_const 2) hm'
      (hK.2.2.1.mono fun x he => ?_)
    refine (abs_hq_le' (gen_adm he) hρ u hφ hψρ).trans ?_
    have := (abs_le.1 (hB x.1 he)).2
    show _ ≤ (gq x.1 u φ + B) / 2
    linarith

/-- The first-order term of the joint character. -/
def brR (p : Seed) (m : ℝ → PlanePair p → ℝ) (φ ψ : PlaneTest) (ω u : ℝ) (x : PlanePair p) : ℂ :=
  I * (m u x : ℂ) - ((ω * hq x.1 u φ ψ : ℝ) : ℂ)

/-- The character of the centre. -/
def brW (p : Seed) (ψ : PlaneTest) (ω u : ℝ) (x : PlanePair p) : ℂ :=
  charGaussian (ω * centerValue x.1 p u) (ω ^ 2 * gq x.1 u ψ)

end Moments

end IGBlueprint.Lib.N21_3Fin
