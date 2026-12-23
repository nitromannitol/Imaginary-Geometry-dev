import IGBlueprint.Lib.N21_3FinJoint

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Complex ProbabilityTheory
open scoped Real

/-! # Node 21.3: the bracket identity against bounded functions of the past

For a frequency `ω ∈ (2π/r)ℤ` and `s ≤ u ≤ T`, the conditional mean, corrected by the covariance
with the centre, is an eigenfunction of the tilted dynamics. -/

namespace IGBlueprint.Lib.N21_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N21_3 IGBlueprint.Lib.N21_2Fin

/-- A limit of functions measurable for a sub-σ-algebra. -/
theorem aesm_limit {Ω : Type*} {m0 mΩ : MeasurableSpace Ω} {μ : Measure[mΩ] Ω} {f : ℕ → Ω → ℂ}
    {g : Ω → ℂ} (hf : ∀ n, AEStronglyMeasurable[m0] (f n) μ)
    (h : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (g x))) : AEStronglyMeasurable[m0] g μ := by
  refine ⟨fun x => limUnder atTop (fun n => (hf n).mk (f n) x),
    @StronglyMeasurable.limUnder ℕ Ω ℂ m0 _ _ atTop _ _ _ _
      fun n => (hf n).stronglyMeasurable_mk, ?_⟩
  filter_upwards [h, ae_all_iff.2 fun n => (hf n).ae_eq_mk] with x hx he
  exact (Tendsto.limUnder_eq (hx.congr fun n => he n)).symm

section Bracket

variable {p : Seed} {K : Measure (PlanePair p)} (hp : p.good) (hK : PlanePrescription p K)
  {T ρ : ℝ} (hρ : 0 < ρ) {φ ψ : PlaneTest}
  (hφ0 : mass φ = 0) (hφ : OffZero ρ φ) (hψ : IsCenter p T ψ) (hψρ : OffZero ρ ψ)
  {m : ℝ → PlanePair p → ℝ} (hm : JointData p K T ρ φ ψ m)
  {ω : ℝ} (hω : ∃ k : ℤ, p.r * ω = 2 * π * k)
include hp hK hρ hφ0 hφ hψ hψρ hm hω

/-- The bracket on events of the past. -/
theorem set_bracket {s u : ℝ} (hsu : s ≤ u) (hu : u ≤ T) {A : Set (PlanePair p)}
    (hA : MeasurableSet[recFilt K p.ρ s] A) :
    ∫ x in A, brW p ψ ω u x * brR p m φ ψ ω u x ∂K =
      ∫ x in A, brW p ψ ω s x * brR p m φ ψ ω s x ∂K := by
  have : IsProbabilityMeasure K := hK.1
  let χ : ℝ → PlanePair p → ℂ := fun ξ x => x.2.character (ξ • φ + ω • ψ)
  have hχ : ∀ ξ, Integrable (χ ξ) K := fun ξ => by
    have hres : resonant p.r (ξ • φ + ω • ψ) := by
      obtain ⟨k, hk⟩ := hω
      exact ⟨k, by rw [mass_lin, hφ0, hψ.mass_one, ← hk]; ring⟩
    exact Integrable.of_bound ((N21_2.measurable_character (r_pos hp) hres).comp
      measurable_snd).aestronglyMeasurable 1 (Eventually.of_forall fun x => (norm_cis _).le)
  have key : ∀ v, s ≤ v → v ≤ T → Tendsto (fun n : ℕ => ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)⁻¹ *
        ((∫ x in A, χ (1 / ((n : ℝ) + 1)) x ∂K) - ∫ x in A, χ 0 x ∂K)) atTop
      (𝓝 (∫ x in A, brW p ψ ω v x * brR p m φ ψ ω v x ∂K)) := by
    intro v hsv hv
    have hAv : MeasurableSet[recFilt K p.ρ v] A := (recFilt K p.ρ).mono hsv _ hA
    obtain ⟨i1, i2⟩ := integrable_parts hp hK hρ hφ0 hφ hψ hψρ hm hv
    obtain ⟨-, i3, -⟩ := moment hp hK hρ hφ0 hφ hm hv
    have h := tendsto_bracket (μ := K) (A := A) ω (m := m v) (g := fun x => gq x.1 v φ)
      (h := fun x => hq x.1 v φ ψ) (P := fun x => gq x.1 v ψ) (c := fun x => centerValue x.1 p v)
      (Z := fun ξ => K[χ ξ | recFilt K p.ρ v])
      (fun ξ => (stronglyMeasurable_condExp.mono ((recFilt K p.ρ).le v)).aestronglyMeasurable)
      (fun ξ => hm.char v hv ξ ω hω) i1 i3 i2
      (hK.2.2.1.mono fun x he => gq_nonneg' (gen_adm he) hρ v hφ)
      (hK.2.2.1.mono fun x he ξ => by
        have h1 := gq_quad' (gen_adm he) hρ v hφ hψρ ξ ω
        have h2 := gq_nonneg' (φ := ξ • φ + ω • ψ) (gen_adm he) hρ v fun z hz => by
          by_contra hc
          have h3 : z ∉ tsupport (φ : ℂ → ℝ) := fun h => hc (hφ z h)
          have h4 : z ∉ tsupport (ψ : ℂ → ℝ) := fun h => hc (hψρ z h)
          rw [notMem_tsupport_iff_eventuallyEq] at h3 h4
          refine (notMem_tsupport_iff_eventuallyEq.2 ?_) hz
          filter_upwards [h3, h4] with w h5 h6
          show ξ * φ w + ω * ψ w = 0
          rw [h5, h6]; simp
        rw [h1] at h2; exact h2)
    refine h.congr fun n => ?_
    rw [setIntegral_condExp ((recFilt K p.ρ).le v) (hχ _) hAv,
      setIntegral_condExp ((recFilt K p.ρ).le v) (hχ _) hAv]
  exact tendsto_nhds_unique (key u hsu hu) (key s le_rfl (hsu.trans hu))

omit hp hK hρ hφ0 hφ hψ hψρ in
theorem aesm_W {s : ℝ} (hs : s ≤ T) :
    AEStronglyMeasurable[recFilt K p.ρ s] (brW p ψ ω s) K := by
  refine ⟨_, stronglyMeasurable_condExp, ((hm.char s hs 0 ω hω).trans
    (Eventually.of_forall fun x => ?_)).symm⟩
  unfold brW; simp

omit hp hK hρ hφ0 hφ hψ hψρ in
theorem aesm_WR {s : ℝ} (hs : s ≤ T) :
    AEStronglyMeasurable[recFilt K p.ρ s] (fun x => brW p ψ ω s x * brR p m φ ψ ω s x) K := by
  refine aesm_limit (f := fun (n : ℕ) x => ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)⁻¹ *
      ((K[fun x : PlanePair p => x.2.character ((1 / ((n : ℝ) + 1)) • φ + ω • ψ) | recFilt K p.ρ s]) x -
        (K[fun x : PlanePair p => x.2.character ((0 : ℝ) • φ + ω • ψ) | recFilt K p.ρ s]) x))
    (fun n => ((stronglyMeasurable_condExp.sub stronglyMeasurable_condExp).const_mul
      _).aestronglyMeasurable) ?_
  filter_upwards [ae_all_iff.2 fun n : ℕ => hm.char s hs (1 / ((n : ℝ) + 1)) ω hω,
    hm.char s hs 0 ω hω] with x h1 h0
  have h := pointwise_bracket ω (m s x) (gq x.1 s φ) (hq x.1 s φ ψ) (gq x.1 s ψ) (centerValue x.1 p s)
  refine h.congr fun n => ?_
  rw [h1 n, h0]

/-- **The bracket against bounded functions of the past.** -/
theorem mul_bracket {s u : ℝ} (hsu : s ≤ u) (hu : u ≤ T) {Z : PlanePair p → ℂ}
    (hZ : AEStronglyMeasurable[recFilt K p.ρ s] Z K) {B : ℝ} (hB : ∀ᵐ x ∂K, ‖Z x‖ ≤ B) :
    ∫ x, Z x * cexp (I * ((ω * (centerValue x.1 p u - centerValue x.1 p s) : ℝ) : ℂ)) *
        brR p m φ ψ ω u x ∂K =
      ((Real.exp (-(ω ^ 2 * (u - s)) / 2) : ℝ) : ℂ) * ∫ x, Z x * brR p m φ ψ ω s x ∂K := by
  have : IsProbabilityMeasure K := hK.1
  have hs := hsu.trans hu
  have hle := (recFilt K p.ρ).le s
  have hW0 : ∀ v (x : PlanePair p), brW p ψ ω v x ≠ 0 := fun v x => Complex.exp_ne_zero _
  have hRi : ∀ v ≤ T, Integrable (brR p m φ ψ ω v) K := fun v hv => by
    obtain ⟨i1, i2⟩ := integrable_parts hp hK hρ hφ0 hφ hψ hψρ hm hv
    exact (i1.ofReal.const_mul I).sub (i2.const_mul ω).ofReal
  have hWm : ∀ v ≤ T, AEStronglyMeasurable (brW p ψ ω v) K := fun v hv =>
    (aesm_W hm hω hv).mono ((recFilt K p.ρ).le v)
  have hWb : ∀ v, ∀ᵐ x ∂K, ‖brW p ψ ω v x‖ ≤ 1 := fun v => hK.2.2.1.mono fun x he => by
    unfold brW
    rw [norm_charGaussian_cm]
    have := gq_nonneg' (gen_adm he) hρ v hψρ
    exact Real.exp_le_one_iff.2 (by nlinarith [mul_nonneg (sq_nonneg ω) this])
  have hWRi : ∀ v ≤ T, Integrable (fun x => brW p ψ ω v x * brR p m φ ψ ω v x) K := fun v hv =>
    (hRi v hv).bdd_mul (hWm v hv) (hWb v)
  -- the conditional expectation of the tilted term
  have hce : (fun x => brW p ψ ω s x * brR p m φ ψ ω s x) =ᵐ[K]
      K[fun x => brW p ψ ω u x * brR p m φ ψ ω u x | recFilt K p.ρ s] :=
    ae_eq_condExp_of_forall_setIntegral_eq hle (hWRi u hu)
      (fun A _ _ => (hWRi s hs).integrableOn)
      (fun A hA _ => (set_bracket hp hK hρ hφ0 hφ hψ hψρ hm hω hsu hu hA).symm)
      (aesm_WR hm hω hs)
  set c : ℝ := Real.exp (ω ^ 2 * (u - s) / 2) with hc
  have hratio : ∀ᵐ x ∂K, (brW p ψ ω s x)⁻¹ * brW p ψ ω u x =
      (c : ℂ) * cexp (I * ((ω * (centerValue x.1 p u - centerValue x.1 p s) : ℝ) : ℂ)) :=
    hK.2.2.1.mono fun x he => by
      have h1 := hψ.var x.1 he s u hsu hu
      rw [inv_mul_eq_iff_eq_mul₀ (hW0 s x)]
      unfold brW charGaussian
      rw [h1, hc, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
      congr 1; push_cast; ring
  have hZW : AEStronglyMeasurable[recFilt K p.ρ s] (fun x => Z x * (brW p ψ ω s x)⁻¹) K := by
    obtain ⟨W', hW', hWe⟩ := aesm_W hm hω hs
    obtain ⟨Z', hZ', hZe⟩ := hZ
    refine ⟨fun x => Z' x * (W' x)⁻¹, ?_, ?_⟩
    · exact (hZ'.measurable.mul hW'.measurable.inv).stronglyMeasurable
    · filter_upwards [hWe, hZe] with x h1 h2
      rw [h1, h2]
  have hE : ∀ᵐ x ∂K, (Z x * (brW p ψ ω s x)⁻¹) * (brW p ψ ω u x * brR p m φ ψ ω u x) =
      (c : ℂ) * (Z x * cexp (I * ((ω * (centerValue x.1 p u - centerValue x.1 p s) : ℝ) : ℂ)) *
        brR p m φ ψ ω u x) := hratio.mono fun x hx => by
    linear_combination (Z x * brR p m φ ψ ω u x) * hx
  have hEm : AEStronglyMeasurable (fun x => (Z x * (brW p ψ ω s x)⁻¹) *
      (brW p ψ ω u x * brR p m φ ψ ω u x)) K :=
    (hZW.mono hle).mul (hWRi u hu).aestronglyMeasurable
  have hEi : Integrable (fun x => (Z x * (brW p ψ ω s x)⁻¹) *
      (brW p ψ ω u x * brR p m φ ψ ω u x)) K := by
    refine Integrable.mono' ((hRi u hu).norm.const_mul (c * B)) hEm ?_
    filter_upwards [hE, hB] with x h1 h2
    rw [h1, norm_mul, norm_mul, norm_mul, norm_exp_I_mul, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_assoc]
    have := Real.exp_pos (ω ^ 2 * (u - s) / 2)
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 (norm_nonneg _)) this.le
  have hpull := condExp_bilin_of_aestronglyMeasurable_left (m := recFilt K p.ρ s) (.mul ℝ ℂ) hZW hEi
    (hWRi u hu)
  have h1 : ∫ x, (Z x * (brW p ψ ω s x)⁻¹) * (brW p ψ ω u x * brR p m φ ψ ω u x) ∂K =
      ∫ x, Z x * brR p m φ ψ ω s x ∂K := by
    rw [← integral_condExp hle]
    refine integral_congr_ae ?_
    filter_upwards [hpull, hce] with x h2 h3
    refine h2.trans ?_
    show (Z x * (brW p ψ ω s x)⁻¹) * _ = _
    rw [← h3]
    field_simp [hW0 s x]
  rw [integral_congr_ae hE, integral_const_mul] at h1
  rw [← h1, ← mul_assoc, ← Complex.ofReal_mul, hc, ← Real.exp_add,
    show -(ω ^ 2 * (u - s)) / 2 + ω ^ 2 * (u - s) / 2 = 0 by ring, Real.exp_zero, Complex.ofReal_one,
    one_mul]

end Bracket

end IGBlueprint.Lib.N21_3Fin
