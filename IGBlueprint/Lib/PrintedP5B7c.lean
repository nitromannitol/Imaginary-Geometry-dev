import IGBlueprint.Lib.N30_5FinMkMesh

/-!
# Theorem 1.7 of Imaginary Geometry IV: the two limit statements for integer multiples

In the plane, modulo the period, a test which does not have mass zero has a value only up to the period, so only the
integer multiples of the variable are defined. `NorZ`, `LimNorZ` and `MeshNorZ` are `Nor`, `LimNor` and `MeshNor`
of node 30.5 with the multiples `t : ℤ` in place of `t : ℝ`. The mean is then determined up to `2π` only.

`limNorZ` and `meshNorZ` prove the two statements. `integral_sin_four_at`, `cell_eps_at` and `meshNorZ` are copies of
proofs of node 30.5 which ask the laws at the multiples actually used.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.PrintedP5

open IGBlueprint IGBlueprint.Lib.N30_5Fin

/-- `Nor` for integer multiples. -/
def NorZ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (G : MeasurableSpace Ω) (E : Set Ω) (Y V : Ω → ℝ) : Prop :=
  ∃ c : Ω → ℝ, Measurable[G] c ∧ ∀ t : ℤ, ∀ᵐ x ∂P, x ∈ E →
    condExp G P (fun y => cis ((t : ℝ) * Y y)) x = charGaussian ((t : ℝ) * c x) ((t : ℝ) ^ 2 * V x)

/-- **Increasing limits.** -/
def LimNorZ : Prop :=
  ∀ {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (H : ℕ → MeasurableSpace Ω)
    (E : Set Ω) (Y V : Ω → ℝ) (W : ℕ → Ω → ℝ), Monotone H → (∀ k, H k ≤ mΩ) → MeasurableSet[mΩ] E → AEMeasurable Y P →
    (∀ k, NorZ P (H k) E Y (W k)) → (∀ᵐ x ∂P, x ∈ E → Tendsto (fun k => W k x) atTop (𝓝 (V x))) →
    NorZ P (⨆ k, H k) E Y V

/-- **A stopping time between the two ends of a cell**, for integer multiples. -/
def MeshNorZ : Prop :=
  ∀ {Ω : Type} (G : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : ℕ → ℕ) (L H : ℕ → ℕ → MeasurableSpace Ω) (E C : Set Ω) (B : ℕ → ℕ → Set Ω) (Y V : Ω → ℝ)
    (Y' VL VH : ℕ → ℕ → Ω → ℝ) (Λ : ℝ), G ≤ mΩ → (∀ q k, L q k ≤ H q k) → (∀ q k, H q k ≤ mΩ) →
    MeasurableSet[G] E → (∀ q k, MeasurableSet[L q k] C) → (∀ q k, MeasurableSet[G] (B q k)) →
    -- the cells
    (∀ q, E = ⋃ k ∈ Finset.range (N q), B q k) → (∀ q k k', k ≠ k' → Disjoint (B q k) (B q k')) →
    (∀ q k, B q k ⊆ C) → (∀ q k T, MeasurableSet[G] T → MeasurableSet[H q k] (T ∩ B q k)) →
    (∀ q k T, MeasurableSet[L q k] T → MeasurableSet[G] (T ∩ B q k)) →
    -- the variables
    AEMeasurable Y P → (∀ q k, AEMeasurable (Y' q k) P) →
    (∀ q k, ∃ κ : Ω → ℝ, Measurable[G] κ ∧ ∀ᵐ x ∂P, x ∈ B q k → Y x = Y' q k x + κ x) →
    (∀ q k, NorZ P (L q k) C (Y' q k) (VL q k)) → (∀ q k, NorZ P (H q k) C (Y' q k) (VH q k)) →
    -- the variances
    Measurable[G] V → (∀ q k, Measurable[L q k] (VL q k)) → (∀ q k, Measurable[H q k] (VH q k)) →
    (∀ q k, ∀ᵐ x ∂P, x ∈ C → 0 ≤ VH q k x ∧ VH q k x ≤ VL q k x ∧ VL q k x ≤ Λ) →
    (∀ q k, ∀ᵐ x ∂P, x ∈ B q k → VH q k x ≤ V x ∧ V x ≤ VL q k x) →
    (∀ q, ∀ᵐ x ∂P, x ∈ C → ∑ k ∈ Finset.range (N q), (VL q k x - VH q k x) ^ 2 ≤ Λ ^ 2) →
    (∀ᵐ x ∂P, x ∈ C → Tendsto (fun q => ∑ k ∈ Finset.range (N q), (VL q k x - VH q k x) ^ 2) atTop (𝓝 0)) →
    NorZ P G E Y V

/-- The limit of the characters at `t` is the `t`-th power of the limit at `1`, written through its argument. -/
theorem cis_arg_of_tendsto {c : ℕ → ℝ} {w z : ℂ} {t : ℤ} (h1 : Tendsto (fun k => cis (c k)) atTop (𝓝 w))
    (ht : Tendsto (fun k => cis ((t : ℝ) * c k)) atTop (𝓝 z)) : z = cis ((t : ℝ) * w.arg) := by
  have hw : ‖w‖ = 1 := tendsto_nhds_unique (h1.norm.congr fun k => norm_cisR _) tendsto_const_nhds
  have hw0 : w ≠ 0 := by rw [← norm_ne_zero_iff, hw]; exact one_ne_zero
  have hpow : ∀ x : ℝ, cis ((t : ℝ) * x) = cis x ^ t := fun x => by
    simp only [cis]; rw [← Complex.exp_int_mul]; congr 1; push_cast; ring
  have harg : cis w.arg = w := by
    have := Complex.norm_mul_exp_arg_mul_I w
    rw [hw, Complex.ofReal_one, one_mul] at this
    exact this
  rw [hpow, harg]
  exact tendsto_nhds_unique ht ((h1.zpow₀ t (Or.inl hw0)).congr fun k => (hpow _).symm)

section Limit
variable {Ω : Type} {G : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}

theorem subseq_ae {f : ℕ → Ω → ℂ} {g : Ω → ℂ} (hf : ∀ k, Integrable (f k) μ) (hg : Integrable g μ)
    (h : Tendsto (fun k => ∫ x, ‖f k x - g x‖ ∂μ) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ x ∂μ, Tendsto (fun k => f (φ k) x) atTop (𝓝 (g x)) := by
  refine (tendstoInMeasure_of_tendsto_eLpNorm (p := 1) one_ne_zero (fun k => (hf k).aestronglyMeasurable)
    hg.aestronglyMeasurable ?_).exists_seq_tendsto_ae
  have h2 := ENNReal.tendsto_ofReal h
  rw [ENNReal.ofReal_zero] at h2
  refine h2.congr fun k => ?_
  rw [eLpNorm_one_eq_lintegral_enorm]
  exact ofReal_integral_norm_eq_lintegral_enorm ((hf k).sub (hg))

/-- **Characters at integers converging in `L¹` are the characters of one variable read from `G`.** -/
theorem exists_lim_int [IsFiniteMeasure μ] (hG : G ≤ mΩ) {c : ℕ → Ω → ℝ} (hc : ∀ k, Measurable[G] (c k))
    {m : ℤ → Ω → ℂ} (hm : ∀ t, Integrable (m t) μ)
    (h : ∀ t : ℤ, Tendsto (fun k => ∫ x, ‖cis ((t : ℝ) * c k x) - m t x‖ ∂μ) atTop (𝓝 0)) :
    ∃ b : Ω → ℝ, Measurable[G] b ∧ ∀ t : ℤ, ∀ᵐ x ∂μ, m t x = cis ((t : ℝ) * b x) := by
  have hci : ∀ (t : ℤ) k, Integrable (fun x => cis ((t : ℝ) * c k x)) μ := fun t k =>
    Integrable.of_bound (C := 1) (continuous_cisR.measurable.comp
      (measurable_const.mul ((hc k).mono hG le_rfl))).aestronglyMeasurable
      (Eventually.of_forall fun x => (norm_cisR _).le)
  obtain ⟨φ, hφ, h1⟩ := subseq_ae (hci 1) (hm 1) (h 1)
  refine ⟨fun x => Complex.arg (limUnder atTop fun k => cis (c (φ k) x)), ?_, fun t => ?_⟩
  · let := G
    exact Complex.measurable_arg.comp (StronglyMeasurable.limUnder fun k =>
      (continuous_cisR.measurable.comp (hc (φ k))).stronglyMeasurable).measurable
  · obtain ⟨ψ, hψ, ht⟩ := subseq_ae (fun k => hci t (φ k)) (hm t) ((h t).comp hφ.tendsto_atTop)
    filter_upwards [h1, ht] with x h1 ht
    have h1' : Tendsto (fun k => cis (c (φ k) x)) atTop (𝓝 (m 1 x)) := h1.congr fun k => by simp
    rw [h1'.limUnder_eq]
    exact cis_arg_of_tendsto (h1'.comp hψ.tendsto_atTop) ht

end Limit

theorem limNorZ : LimNorZ := by
  intro Ω mΩ P _ H E Y V W hmono hle hE hY hN hW
  have hle' : (⨆ k, H k) ≤ mΩ := iSup_le hle
  choose c hc hcE using hN
  have hZ : ∀ t : ℤ, Integrable (fun y => cis ((t : ℝ) * Y y)) P := fun t =>
    Integrable.of_bound (C := 1) (continuous_cisR.measurable.comp_aemeasurable
      (hY.const_mul (t : ℝ))).aestronglyMeasurable (Eventually.of_forall fun x => (norm_cisR _).le)
  let m : ℤ → Ω → ℂ := fun t x =>
    (condExp (⨆ k, H k) P (fun y => cis ((t : ℝ) * Y y))) x * (Real.exp ((t : ℝ) ^ 2 * V x / 2) : ℂ)
  have hae : ∀ t : ℤ, ∀ᵐ x ∂P.restrict E, Tendsto (fun k => cis ((t : ℝ) * c k x)) atTop (𝓝 (m t x)) := fun t => by
    rw [ae_restrict_iff' hE]
    filter_upwards [IGBlueprint.Lib.N29_7Fin.tendsto_condExp_complex hmono hle (hZ t), ae_all_iff.2 fun k => hcE k t, hW]
      with x h1 h2 h3 hx
    have h4 : Tendsto (fun k => ((Real.exp ((t : ℝ) ^ 2 * W k x / 2) : ℝ) : ℂ)) atTop
        (𝓝 (Real.exp ((t : ℝ) ^ 2 * V x / 2) : ℂ)) :=
      ((Complex.continuous_ofReal.comp (Real.continuous_exp.comp
        ((continuous_const.mul continuous_id).div_const 2))).tendsto _).comp (h3 hx)
    refine (h1.mul h4).congr fun k => ?_
    rw [h2 k hx, charG_cis, mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
    simp
  have hcm : ∀ (t : ℤ) k, AEStronglyMeasurable (fun x => cis ((t : ℝ) * c k x)) (P.restrict E) := fun t k =>
    (continuous_cisR.measurable.comp (measurable_const.mul ((hc k).mono (hle k) le_rfl))).aestronglyMeasurable
  have hmi : ∀ t : ℤ, Integrable (m t) (P.restrict E) := fun t => by
    refine Integrable.of_bound (C := 1) (aestronglyMeasurable_of_tendsto_ae atTop (hcm t) (hae t)) ?_
    filter_upwards [hae t] with x hx
    exact le_of_eq (tendsto_nhds_unique (hx.norm.congr fun k => norm_cisR _) tendsto_const_nhds)
  obtain ⟨b, hb, hbm⟩ := exists_lim_int (μ := P.restrict E) hle'
    (fun k => (hc k).mono (le_iSup H k) le_rfl) hmi fun t => by
      suffices h : Tendsto (fun k => ∫ x in E, ‖cis ((t : ℝ) * c k x) - m t x‖ ∂P) atTop
          (𝓝 (∫ x in E, (0 : ℝ) ∂P)) by simpa using h
      refine tendsto_integral_of_dominated_convergence (fun x => 1 + ‖m t x‖)
        (fun k => ((hcm t k).sub (hmi t).aestronglyMeasurable).norm) ((integrable_const _).add (hmi t).norm)
        (fun k => Eventually.of_forall fun x => ?_) ?_
      · rw [norm_norm]
        exact (norm_sub_le _ _).trans (by rw [norm_cisR])
      · filter_upwards [hae t] with x hx
        simpa using (hx.sub_const (m t x)).norm
  refine ⟨b, hb, fun t => ?_⟩
  filter_upwards [(ae_restrict_iff' hE).1 (hbm t)] with x hx hxE
  rw [charG_cis, ← hx hxE, mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
  simp

section Cell
variable {Ω : Type} {L H : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Copy of `integral_sin_four` (`N30_5FinMkMesh1.lean`) which asks the two laws at `t` and `2 * t` only. -/
theorem integral_sin_four_at (hLH : L ≤ H) (hH : H ≤ mΩ) {C : Set Ω} (hC : MeasurableSet[L] C)
    {Y a b v w : Ω → ℝ} {Λ : ℝ} (hY : AEMeasurable Y P) (ha : Measurable[L] a) (hv : Measurable[L] v)
    (hb : Measurable[H] b) (hw : Measurable[H] w)
    (hvw : ∀ᵐ x ∂P, x ∈ C → 0 ≤ w x ∧ w x ≤ v x ∧ v x ≤ Λ) (t : ℝ)
    (hL1 : ∀ᵐ x ∂P, x ∈ C → (P[fun y => cis (t * Y y) | L]) x = charGaussian (t * a x) (t ^ 2 * v x))
    (hH1 : ∀ᵐ x ∂P, x ∈ C → (P[fun y => cis (t * Y y) | H]) x = charGaussian (t * b x) (t ^ 2 * w x))
    (hL2 : ∀ᵐ x ∂P, x ∈ C → (P[fun y => cis (2 * t * Y y) | L]) x = charGaussian (2 * t * a x) ((2 * t) ^ 2 * v x))
    (hH2 : ∀ᵐ x ∂P, x ∈ C → (P[fun y => cis (2 * t * Y y) | H]) x = charGaussian (2 * t * b x) ((2 * t) ^ 2 * w x)) :
    ∫ x in C, Real.sin (t * (b x - a x) / 2) ^ 4 ∂P ≤
      (2 * t ^ 2 * Real.exp (2 * t ^ 2 * Λ)) ^ 2 * ∫ x in C, (v x - w x) ^ 2 ∂P := by
  have hCm : MeasurableSet C := hH _ (hLH _ hC)
  have ha' := ha.mono (hLH.trans hH) le_rfl
  have hv' := hv.mono (hLH.trans hH) le_rfl
  have hb' := hb.mono hH le_rfl
  have hw' := hw.mono hH le_rfl
  have hr := (ae_restrict_iff' hCm).2 hvw
  have hci : ∀ s : ℝ, Integrable
      (fun x => cis (s * (b x - a x)) * (Real.exp (s ^ 2 * (v x - w x) / 2) : ℂ)) (P.restrict C) := fun s => by
    refine Integrable.of_bound (C := Real.exp (s ^ 2 * Λ / 2)) ?_ ?_
    · exact ((continuous_cisR.measurable.comp (measurable_const.mul (hb'.sub ha'))).mul
        (Complex.measurable_ofReal.comp (Real.measurable_exp.comp
          ((measurable_const.mul (hv'.sub hw')).div_const 2)))).aestronglyMeasurable
    · filter_upwards [hr] with x hx
      rw [norm_mul, norm_cisR, one_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
      have := mul_le_mul_of_nonneg_left (show v x - w x ≤ Λ by linarith) (sq_nonneg s)
      linarith
  have hre : ∀ s x, (cis (s * (b x - a x)) * (Real.exp (s ^ 2 * (v x - w x) / 2) : ℂ)).re =
      Real.cos (s * (b x - a x)) * Real.exp (s ^ 2 * (v x - w x) / 2) := fun s x => by
    rw [Complex.re_mul_ofReal, cis_re]
  have hcos : ∀ s : ℝ,
      (∀ᵐ x ∂P, x ∈ C → (P[fun y => cis (s * Y y) | L]) x = charGaussian (s * a x) (s ^ 2 * v x)) →
      (∀ᵐ x ∂P, x ∈ C → (P[fun y => cis (s * Y y) | H]) x = charGaussian (s * b x) (s ^ 2 * w x)) →
      ∫ x in C, Real.cos (s * (b x - a x)) * Real.exp (s ^ 2 * (v x - w x) / 2) ∂P = P.real C := fun s hLs hHs => by
    have h1 := integral_cis_diff hLH hH hC hY ha hv s (hvw.mono fun x hx hxC => (hx hxC).2.2) hLs hHs
    have h2 := Complex.reCLM.integral_comp_comm (hci s)
    rw [h1] at h2
    simpa only [Complex.reCLM_apply, hre, Complex.ofReal_re] using h2
  have hcosi : ∀ s : ℝ, Integrable
      (fun x => Real.cos (s * (b x - a x)) * Real.exp (s ^ 2 * (v x - w x) / 2)) (P.restrict C) := fun s =>
    (hci s).re.congr (Eventually.of_forall fun x => hre s x)
  have hdi : Integrable (fun x => (v x - w x) ^ 2) (P.restrict C) := by
    refine Integrable.of_bound (C := Λ ^ 2) ((hv'.sub hw').pow_const 2).aestronglyMeasurable ?_
    filter_upwards [hr] with x hx
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (by linarith) (by linarith) 2
  have h2t : ∀ x, Real.cos (2 * t * (b x - a x)) * Real.exp ((2 * t) ^ 2 * (v x - w x) / 2) =
      Real.cos (2 * (t * (b x - a x))) * Real.exp (4 * (t ^ 2 * (v x - w x) / 2)) := fun x => by
    congr 2 <;> ring
  have hK1 : Integrable (fun x => 3 - 4 * (Real.cos (t * (b x - a x)) * Real.exp (t ^ 2 * (v x - w x) / 2)))
      (P.restrict C) := (integrable_const (3 : ℝ)).sub ((hcosi t).const_mul 4)
  have hK : Integrable (fun x => 3 - 4 * (Real.cos (t * (b x - a x)) * Real.exp (t ^ 2 * (v x - w x) / 2)) +
      Real.cos (2 * t * (b x - a x)) * Real.exp ((2 * t) ^ 2 * (v x - w x) / 2)) (P.restrict C) :=
    hK1.add (hcosi (2 * t))
  have hD := hdi.const_mul (4 * (2 * t ^ 2 * Real.exp (2 * t ^ 2 * Λ)) ^ 2)
  have hmono : ∫ x in C, 4 * Real.sin (t * (b x - a x) / 2) ^ 4 ∂P ≤
      ∫ x in C, ((3 - 4 * (Real.cos (t * (b x - a x)) * Real.exp (t ^ 2 * (v x - w x) / 2)) +
        Real.cos (2 * t * (b x - a x)) * Real.exp ((2 * t) ^ 2 * (v x - w x) / 2)) +
        4 * (2 * t ^ 2 * Real.exp (2 * t ^ 2 * Λ)) ^ 2 * (v x - w x) ^ 2) ∂P := by
    refine integral_mono_of_nonneg (Eventually.of_forall fun x => by positivity) (hK.add hD) ?_
    filter_upwards [hr] with x hx
    have h1 := sin_four_le (t * (b x - a x)) (u := t ^ 2 * (v x - w x) / 2)
      (by have := mul_nonneg (sq_nonneg t) (sub_nonneg.2 hx.2.1); linarith)
    have h2 := exp_sub_one_sq_le (t := t) (d := v x - w x) (Λ := Λ) (by linarith) (by linarith)
    simp only [h2t]
    linarith
  rw [integral_add hK hD, integral_add hK1 (hcosi (2 * t)),
    integral_sub (integrable_const _) ((hcosi t).const_mul 4), integral_const_mul, integral_const_mul,
    integral_const_mul, hcos t hL1 hH1, hcos (2 * t) hL2 hH2, integral_const] at hmono
  simp only [measureReal_restrict_apply_univ, smul_eq_mul] at hmono
  linarith

/-- Copy of `cell_eps` (`N30_5FinMkMesh.lean`) which asks the two laws at `t` and `2 * t` only. -/
theorem cell_eps_at (hLH : L ≤ H) (hH : H ≤ mΩ) {B C : Set Ω} (hBm : MeasurableSet B) (hBC : B ⊆ C)
    (hC : MeasurableSet[L] C) {Y a b v w : Ω → ℝ} {Λ : ℝ} (hY : AEMeasurable Y P)
    (ha : Measurable[L] a) (hv : Measurable[L] v) (hb : Measurable[H] b) (hw : Measurable[H] w)
    (hvw : ∀ᵐ x ∂P, x ∈ C → 0 ≤ w x ∧ w x ≤ v x ∧ v x ≤ Λ) (t : ℝ)
    (hL1 : ∀ᵐ x ∂P, x ∈ C → (P[fun y => cis (t * Y y) | L]) x = charGaussian (t * a x) (t ^ 2 * v x))
    (hH1 : ∀ᵐ x ∂P, x ∈ C → (P[fun y => cis (t * Y y) | H]) x = charGaussian (t * b x) (t ^ 2 * w x))
    (hL2 : ∀ᵐ x ∂P, x ∈ C → (P[fun y => cis (2 * t * Y y) | L]) x = charGaussian (2 * t * a x) ((2 * t) ^ 2 * v x))
    (hH2 : ∀ᵐ x ∂P, x ∈ C → (P[fun y => cis (2 * t * Y y) | H]) x = charGaussian (2 * t * b x) ((2 * t) ^ 2 * w x))
    {ε : ℝ} (hε : 0 < ε) :
    ∫ x in B, (2 * |Real.sin (t * (b x - a x) / 2)| + t ^ 2 * (v x - w x) / 2) ∂P ≤
      (2 + t ^ 2 / 2) * ε * P.real B +
        (2 / ε ^ 3 * (2 * t ^ 2 * Real.exp (2 * t ^ 2 * Λ)) ^ 2 + t ^ 2 / 2 / ε) * ∫ x in C, (v x - w x) ^ 2 ∂P := by
  have hCm : MeasurableSet C := hH _ (hLH _ hC)
  have ha' := ha.mono (hLH.trans hH) le_rfl
  have hv' := hv.mono (hLH.trans hH) le_rfl
  have hb' := hb.mono hH le_rfl
  have hw' := hw.mono hH le_rfl
  have hr := (ae_restrict_iff' hCm).2 hvw
  have hrB := (ae_restrict_iff' hBm).2 (hvw.mono fun x hx hxB => hx (hBC hxB))
  have h1 : Integrable (fun x => 2 / ε ^ 3 * Real.sin (t * (b x - a x) / 2) ^ 4) (P.restrict C) := by
    refine Integrable.const_mul (Integrable.of_bound (C := 1) (Measurable.aestronglyMeasurable (by fun_prop))
      (Eventually.of_forall fun x => ?_)) _
    rw [norm_pow, Real.norm_eq_abs]
    exact pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one _)
  have h2 : Integrable (fun x => t ^ 2 / 2 / ε * (v x - w x) ^ 2) (P.restrict C) := by
    refine Integrable.const_mul (Integrable.of_bound (C := Λ ^ 2) (Measurable.aestronglyMeasurable (by fun_prop)) ?_) _
    filter_upwards [hr] with x hx
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (by linarith) (by linarith) 2
  have h3 := h1.add h2
  have h3B : Integrable (fun x => 2 / ε ^ 3 * Real.sin (t * (b x - a x) / 2) ^ 4 + t ^ 2 / 2 / ε * (v x - w x) ^ 2)
      (P.restrict B) := IntegrableOn.mono_set (t := C) h3 hBC
  have h4 : ∫ x in B, (2 * |Real.sin (t * (b x - a x) / 2)| + t ^ 2 * (v x - w x) / 2) ∂P ≤
      ∫ x in B, ((2 + t ^ 2 / 2) * ε + (2 / ε ^ 3 * Real.sin (t * (b x - a x) / 2) ^ 4 +
        t ^ 2 / 2 / ε * (v x - w x) ^ 2)) ∂P := by
    refine integral_mono_of_nonneg ?_ ((integrable_const _).add h3B) ?_
    · filter_upwards [hrB] with x hx
      have := mul_nonneg (sq_nonneg t) (sub_nonneg.2 hx.2.1)
      exact add_nonneg (by positivity) (by linarith)
    · refine Eventually.of_forall fun x => ?_
      have h5 := abs_le_eps_four (Real.sin (t * (b x - a x) / 2)) hε
      have h6 := mul_le_mul_of_nonneg_left (le_eps_sq (v x - w x) hε) (show 0 ≤ t ^ 2 / 2 by positivity)
      calc _ = 2 * |Real.sin (t * (b x - a x) / 2)| + t ^ 2 / 2 * (v x - w x) := by ring
        _ ≤ 2 * (ε + Real.sin (t * (b x - a x) / 2) ^ 4 / ε ^ 3) + t ^ 2 / 2 * (ε + (v x - w x) ^ 2 / ε) :=
          add_le_add (mul_le_mul_of_nonneg_left h5 zero_le_two) h6
        _ = _ := by ring
  have h7 : ∫ x in B, (2 / ε ^ 3 * Real.sin (t * (b x - a x) / 2) ^ 4 + t ^ 2 / 2 / ε * (v x - w x) ^ 2) ∂P ≤
      ∫ x in C, (2 / ε ^ 3 * Real.sin (t * (b x - a x) / 2) ^ 4 + t ^ 2 / 2 / ε * (v x - w x) ^ 2) ∂P :=
    setIntegral_mono_set h3 (Eventually.of_forall fun x => by positivity) (Eventually.of_forall fun x hx => hBC hx)
  have h8 := mul_le_mul_of_nonneg_left (integral_sin_four_at hLH hH hC hY ha hv hb hw hvw t hL1 hH1 hL2 hH2)
    (show 0 ≤ 2 / ε ^ 3 by positivity)
  rw [integral_add (integrable_const _) h3B, integral_const, measureReal_restrict_apply_univ, smul_eq_mul] at h4
  rw [integral_add h1 h2, integral_const_mul, integral_const_mul] at h7
  linarith

end Cell

/-- **A stopping time between the two ends of a cell**, for integer multiples. Copy of `meshNor`
(`N30_5FinMkMesh.lean`). -/
theorem meshNorZ : MeshNorZ := by
  intro Ω G mΩ P _ N L H E C B Y V Y' VL VH Λ hG hLH hH hE hC hB hEU hdisj hBC hGB hLB hY hY' hκ hL hHn hV hVL hVH
    hord hVB hsum hlim
  choose κ hκm hκ using hκ
  choose a ha haE using hL
  choose b hb hbE using hHn
  have hEm : MeasurableSet[mΩ] E := hG _ hE
  have hBm : ∀ q k, MeasurableSet[mΩ] (B q k) := fun q k => hG _ (hB q k)
  have hCm : MeasurableSet[mΩ] C := hH 0 0 _ (hLH 0 0 _ (hC 0 0))
  have hVE : ∀ᵐ x ∂P, x ∈ E → 0 ≤ V x ∧ V x ≤ Λ := by
    filter_upwards [ae_all_iff.2 (hord 0), ae_all_iff.2 (hVB 0)] with x h1 h2 hx
    rw [hEU 0] at hx
    obtain ⟨k, -, hk⟩ := mem_iUnion₂.1 hx
    obtain ⟨h3, h4, h5⟩ := h1 k (hBC 0 k hk)
    exact ⟨h3.trans (h2 k hk).1, (h2 k hk).2.trans h5⟩
  -- the means along the mesh
  let c : ℕ → Ω → ℝ := fun q x => ∑ k ∈ Finset.range (N q), ((B q k).indicator (a q k) x + (B q k).indicator (κ q k) x)
  have hc : ∀ q, Measurable[G] (c q) := fun q => by
    have h1 : ∀ k, Measurable[G] ((B q k).indicator (a q k)) := fun k =>
      measurable_indicator_of_inter (hB q k) (hLB q k) (ha q k)
    let := G
    exact Finset.measurable_sum _ fun k _ => (h1 k).add ((hκm q k).indicator (hB q k))
  have hcB : ∀ q, ∀ k ∈ Finset.range (N q), ∀ x ∈ B q k, c q x = a q k x + κ q k x := fun q k hk x hx => by
    simp only [c]
    rw [Finset.sum_eq_single_of_mem k hk fun j _ hj => ?_, indicator_of_mem hx, indicator_of_mem hx]
    have : x ∉ B q j := fun h => (hdisj q j k hj).le_bot ⟨h, hx⟩
    rw [indicator_of_notMem this, indicator_of_notMem this, add_zero]
  -- the sum of the squares
  let S : ℕ → ℝ := fun q => ∑ k ∈ Finset.range (N q), ∫ x in C, (VL q k x - VH q k x) ^ 2 ∂P
  have hVL' : ∀ q k, Measurable[mΩ] (VL q k) := fun q k => (hVL q k).mono ((hLH q k).trans (hH q k)) le_rfl
  have hVH' : ∀ q k, Measurable[mΩ] (VH q k) := fun q k => (hVH q k).mono (hH q k) le_rfl
  have hdi : ∀ q k, Integrable (fun x => (VL q k x - VH q k x) ^ 2) (P.restrict C) := fun q k => by
    refine Integrable.of_bound (C := Λ ^ 2) (((hVL' q k).sub (hVH' q k)).pow_const 2).aestronglyMeasurable ?_
    filter_upwards [(ae_restrict_iff' hCm).2 (hord q k)] with x hx
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (by linarith) (by linarith) 2
  have hS : Tendsto S atTop (𝓝 0) := by
    suffices h : Tendsto (fun q => ∫ x in C, ∑ k ∈ Finset.range (N q), (VL q k x - VH q k x) ^ 2 ∂P) atTop
        (𝓝 (∫ x in C, (0 : ℝ) ∂P)) by
      rw [integral_zero] at h
      exact h.congr fun q => integral_finsetSum _ fun k _ => hdi q k
    refine tendsto_integral_of_dominated_convergence (fun _ => Λ ^ 2)
      (fun q => (integrable_finsetSum _ fun k _ => hdi q k).aestronglyMeasurable) (integrable_const _) (fun q => ?_)
      ((ae_restrict_iff' hCm).2 hlim)
    filter_upwards [(ae_restrict_iff' hCm).2 (hsum q)] with x hx
    rwa [Real.norm_of_nonneg (Finset.sum_nonneg fun k _ => sq_nonneg _)]
  -- the error of the mesh
  let e : ℤ → ℕ → Ω → ℝ := fun t q x =>
    ‖(P[fun y => cis ((t : ℝ) * Y y) | G]) x - charGaussian ((t : ℝ) * c q x) ((t : ℝ) ^ 2 * V x)‖
  have hV' : Measurable[mΩ] V := hV.mono hG le_rfl
  have hc' : ∀ q, Measurable[mΩ] (c q) := fun q => (hc q).mono hG le_rfl
  have hVr := (ae_restrict_iff' hEm).2 hVE
  have hei : ∀ t q, IntegrableOn (e t q) E P := fun t q => by
    refine (Integrable.sub integrable_condExp.integrableOn (Integrable.of_bound (C := 1) ?_ ?_)).norm
    · have h2 : Continuous fun p : ℝ × ℝ => charGaussian p.1 p.2 := by unfold charGaussian; fun_prop
      exact (h2.measurable.comp ((measurable_const.mul (hc' q)).prodMk
        (measurable_const.mul hV'))).aestronglyMeasurable
    · filter_upwards [hVr] with x hx
      rw [charG_cis, norm_mul, norm_cisR, one_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
        Real.exp_le_one_iff]
      have := mul_nonneg (sq_nonneg (t : ℝ)) hx.1
      linarith
  have hR : ∀ (t : ℤ) q (ε : ℝ), 0 < ε → ∫ x in E, e t q x ∂P ≤ (2 + (t : ℝ) ^ 2 / 2) * ε +
      (2 / ε ^ 3 * (2 * (t : ℝ) ^ 2 * Real.exp (2 * (t : ℝ) ^ 2 * Λ)) ^ 2 + (t : ℝ) ^ 2 / 2 / ε) * S q :=
    fun t q ε hε => by
    have hpd : Set.Pairwise (↑(Finset.range (N q))) (Function.onFun Disjoint (B q)) := fun i _ j _ hij => hdisj q i j hij
    have h1 : ∫ x in E, e t q x ∂P = ∑ k ∈ Finset.range (N q), ∫ x in B q k, e t q x ∂P := by
      have h := hei t q
      rw [hEU q] at h ⊢
      exact integral_biUnion_finset _ (fun k _ => hBm q k) hpd fun k hk =>
        h.mono_set (subset_biUnion_of_mem (u := B q) (Finset.mem_coe.2 hk))
    have h2 : ∑ k ∈ Finset.range (N q), P.real (B q k) ≤ 1 := by
      rw [← measureReal_biUnion_finset hpd fun k _ => hBm q k]
      exact measureReal_le_one
    rw [h1]
    have h3 : ∀ k ∈ Finset.range (N q), ∫ x in B q k, e t q x ∂P ≤ (2 + (t : ℝ) ^ 2 / 2) * ε * P.real (B q k) +
        (2 / ε ^ 3 * (2 * (t : ℝ) ^ 2 * Real.exp (2 * (t : ℝ) ^ 2 * Λ)) ^ 2 + (t : ℝ) ^ 2 / 2 / ε) *
          ∫ x in C, (VL q k x - VH q k x) ^ 2 ∂P := fun k hk => by
      have h2a : ∀ᵐ x ∂P, x ∈ C → (P[fun y => cis (2 * (t : ℝ) * Y' q k y) | L q k]) x =
          charGaussian (2 * (t : ℝ) * a q k x) ((2 * (t : ℝ)) ^ 2 * VL q k x) := by
        simpa only [Int.cast_mul, Int.cast_ofNat] using haE q k (2 * t)
      have h2b : ∀ᵐ x ∂P, x ∈ C → (P[fun y => cis (2 * (t : ℝ) * Y' q k y) | H q k]) x =
          charGaussian (2 * (t : ℝ) * b q k x) ((2 * (t : ℝ)) ^ 2 * VH q k x) := by
        simpa only [Int.cast_mul, Int.cast_ofNat] using hbE q k (2 * t)
      refine le_trans (le_of_eq ?_) ((cell_bound hG (hLH q k) (hH q k) (hB q k) (hBC q k) (hGB q k) (hLB q k) hY (hY' q k)
        (hκm q k) (hκ q k) (ha q k) (hVL q k) (hb q k) (hVH q k) hV (hord q k) (hVB q k) t (hbE q k t)).trans
        (cell_eps_at (hLH q k) (hH q k) (hBm q k) (hBC q k) (hC q k) (hY' q k) (ha q k) (hVL q k) (hb q k) (hVH q k)
          (hord q k) t (haE q k t) (hbE q k t) h2a h2b hε))
      refine setIntegral_congr_fun (hBm q k) fun x hx => ?_
      simp only [e, hcB q k hk x hx]
    refine (Finset.sum_le_sum h3).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    exact add_le_add (mul_le_of_le_one_right (by positivity) h2) le_rfl
  have hR0 : ∀ t : ℤ, Tendsto (fun q => ∫ x in E, e t q x ∂P) atTop (𝓝 0) := fun t => by
    rw [Metric.tendsto_atTop']
    intro η hη
    have hA : 0 < 2 + (t : ℝ) ^ 2 / 2 := by positivity
    set ε := η / (2 * (2 + (t : ℝ) ^ 2 / 2)) with hεd
    have hε : 0 < ε := by positivity
    have h1 := hS.const_mul (2 / ε ^ 3 * (2 * (t : ℝ) ^ 2 * Real.exp (2 * (t : ℝ) ^ 2 * Λ)) ^ 2 + (t : ℝ) ^ 2 / 2 / ε)
    rw [mul_zero] at h1
    obtain ⟨n, hn⟩ := eventually_atTop.1 (h1.eventually (gt_mem_nhds (half_pos hη)))
    refine ⟨n, fun q hq => ?_⟩
    have h2 := hR t q ε hε
    have h3 := hn q hq.le
    have h4 : (2 + (t : ℝ) ^ 2 / 2) * ε = η / 2 := by rw [hεd]; field_simp
    rw [Real.dist_0_eq_abs, abs_of_nonneg (integral_nonneg fun x => norm_nonneg _)]
    linarith
  -- the limit of the characters
  let m : ℤ → Ω → ℂ := fun t x => (P[fun y => cis ((t : ℝ) * Y y) | G]) x * (Real.exp ((t : ℝ) ^ 2 * V x / 2) : ℂ)
  have hexp : ∀ t : ℤ, ∀ᵐ x ∂P.restrict E, ‖(Real.exp ((t : ℝ) ^ 2 * V x / 2) : ℂ)‖ ≤ Real.exp ((t : ℝ) ^ 2 * Λ / 2) := fun t => by
    filter_upwards [hVr] with x hx
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
    have := mul_le_mul_of_nonneg_left hx.2 (sq_nonneg (t : ℝ))
    linarith
  have hmi : ∀ t, Integrable (m t) (P.restrict E) := fun t =>
    Integrable.mul_bdd (c := Real.exp ((t : ℝ) ^ 2 * Λ / 2)) integrable_condExp.integrableOn
      (Complex.measurable_ofReal.comp (Real.measurable_exp.comp
        ((measurable_const.mul hV').div_const 2))).aestronglyMeasurable (hexp t)
  have hkey : ∀ t : ℤ, Tendsto (fun q => ∫ x in E, ‖cis ((t : ℝ) * c q x) - m t x‖ ∂P) atTop (𝓝 0) := fun t => by
    have h1 := (hR0 t).const_mul (Real.exp ((t : ℝ) ^ 2 * Λ / 2))
    rw [mul_zero] at h1
    refine squeeze_zero (fun q => integral_nonneg fun x => norm_nonneg _) (fun q => ?_) h1
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (Eventually.of_forall fun x => norm_nonneg _) ((hei t q).const_mul _) ?_
    filter_upwards [hexp t] with x hx
    have h2 : cis ((t : ℝ) * c q x) - m t x = -((Real.exp ((t : ℝ) ^ 2 * V x / 2) : ℂ) *
        ((P[fun y => cis ((t : ℝ) * Y y) | G]) x - charGaussian ((t : ℝ) * c q x) ((t : ℝ) ^ 2 * V x))) := by
      have h3 : (Real.exp ((t : ℝ) ^ 2 * V x / 2) : ℂ) * (Real.exp (-((t : ℝ) ^ 2 * V x / 2)) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, ← Real.exp_add]; simp
      simp only [m]
      rw [charG_cis]
      linear_combination (-cis ((t : ℝ) * c q x)) * h3
    simp only [h2, norm_neg, norm_mul, e]
    exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
  obtain ⟨d, hd, hdm⟩ := exists_lim_int (μ := P.restrict E) hG hc hmi hkey
  refine ⟨d, hd, fun t => ?_⟩
  filter_upwards [(ae_restrict_iff' hEm).1 (hdm t)] with x hx hxE
  rw [charG_cis, ← hx hxE, mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
  simp

end IGBlueprint.PrintedP5
