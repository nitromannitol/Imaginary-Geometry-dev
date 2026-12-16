import IGBlueprint.Lib.N2_2Integrand

/-!
# Node 2.2, item 3: the limits of the predictable sums are linear in the test

At almost every time the tested chordal kernel is an honest integral: `z ↦ P_s(z) φ(z)` is
integrable (`N2_2Green.ae_integrable_pk`, from the integrability of `|ρ(a)| |ρ(b)| P_s(a) P_s(b)`
in time and both points, the Fubini step of the tested Green identity). Hence the time integrand of
the predictable sums is additive in the test at almost every time (`ae_integrand_add`) and
homogeneous at every time (`integrand_smul`), the block-average sums are linear
(`predSum_integrand_add`, `predSum_integrand_smul`), and so are their `L²` limits
(`ilim_add`, `ilim_smul`), where `ilim` is the limit of `exists_limit_predictableSum`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Function ProbabilityTheory
open scoped ENNReal NNReal

namespace IGBlueprint.Lib.N2_2Green

open QuantumZipper QuantumZipper.K3

variable {W : ℝ → ℝ} {η : ℝ → ℂ} {T : ℝ}

/-- A function whose tensor square is integrable is integrable. -/
theorem integrable_of_integrable_mul_prod {f : ℂ → ℝ} (hf : AEStronglyMeasurable f volume)
    (h : Integrable (fun p : ℂ × ℂ => f p.1 * f p.2) ((volume : Measure ℂ).prod volume)) :
    Integrable f := by
  by_cases h0 : f =ᵐ[volume] 0
  · exact (integrable_zero _ _ _).congr h0.symm
  · have h1 := h.prod_right_ae
    have hex : ∃ a, f a ≠ 0 ∧ Integrable (fun b => f a * f b) := by
      by_contra hc
      push_neg at hc
      apply h0
      filter_upwards [h1] with a ha
      by_contra hne
      exact hc a hne ha
    obtain ⟨a, ha, hi⟩ := hex
    refine (hi.const_mul (f a)⁻¹).congr (Eventually.of_forall fun b => ?_)
    field_simp

/-- **At almost every time before `T` the tested Poisson factor is an integral.** -/
theorem ae_integrable_pk (hg : GenTrace W η) (hT : 0 ≤ T) (ρ : TestFun QuantumZipper.H) :
    ∀ᵐ s ∂(volume.restrict (Ioc 0 T)), Integrable (fun z => pk W s z * ρ.1 z) := by
  have hW := hg.contW
  have hW0 := hg.zeroW
  set μs : Measure ℝ := volume.restrict (Ioc 0 T) with hμs
  set ν : Measure (ℂ × ℂ) := (volume : Measure ℂ).prod volume with hν
  set F : ℝ × (ℂ × ℂ) → ℝ := fun q =>
    ρ.1 q.2.1 * ρ.1 q.2.2 * (pkP W q.1 q.2.1 * pkP W q.1 q.2.2) with hF
  have hpm := measurable_pkP hW
  have hFm : Measurable F :=
    ((ρ.2.1.continuous.measurable.comp (measurable_fst.comp measurable_snd)).mul
      (ρ.2.1.continuous.measurable.comp (measurable_snd.comp measurable_snd))).mul
      ((hpm.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).mul
        (hpm.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))))
  have hsec : ∀ p : ℂ × ℂ, p.1 ≠ p.2 →
      Integrable (fun s => F (s, p)) μs ∧
        ∫ s, ‖F (s, p)‖ ∂μs = |ρ.1 p.1| * |ρ.1 p.2| * (VT W 0 p.1 p.2 - VT W T p.1 p.2) := by
    intro p hp
    by_cases hH : p.1 ∈ QuantumZipper.H ∧ p.2 ∈ QuantumZipper.H
    · obtain ⟨hI, hval⟩ := integral_pk_mul_eq hW hH.1 hH.2 hp hT
      have hIoc := (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).1 hI
      have hFeq : ∀ s ∈ Ioc 0 T, F (s, p) = ρ.1 p.1 * ρ.1 p.2 * (pk W s p.1 * pk W s p.2) :=
        fun s hs => by simp only [hF, pkP_eq hs.1.le hH.1, pkP_eq hs.1.le hH.2]
      have hnorm : ∀ s ∈ Ioc 0 T, ‖F (s, p)‖ = |ρ.1 p.1| * |ρ.1 p.2| * (pk W s p.1 * pk W s p.2) :=
        fun s hs => by
          rw [hFeq s hs, Real.norm_eq_abs, abs_mul, abs_mul,
            abs_of_nonneg (pk_mul_nonneg hW hH.1 hH.2 hs.1.le)]
      have hV0 := VT_zero hW hW0 hH.1 hH.2 hp
      refine ⟨?_, ?_⟩
      · exact IntegrableOn.congr_fun (hIoc.const_mul (ρ.1 p.1 * ρ.1 p.2))
          (fun s hs => (hFeq s hs).symm) measurableSet_Ioc
      · rw [setIntegral_congr_fun measurableSet_Ioc hnorm, integral_const_mul,
          ← intervalIntegral.integral_of_le hT, hval, hV0]
    · have h0 : ∀ s, F (s, p) = 0 := fun s => by
        rcases not_and_or.1 hH with h | h
        · simp [hF, zero_of_notMem_H ρ h]
        · simp [hF, zero_of_notMem_H ρ h]
      have h0'' : |ρ.1 p.1| * |ρ.1 p.2| = 0 := by
        rcases not_and_or.1 hH with h | h
        · simp [zero_of_notMem_H ρ h]
        · simp [zero_of_notMem_H ρ h]
      simp only [h0, norm_zero, integral_zero, h0'', zero_mul]
      exact ⟨integrable_zero _ _ _, trivial⟩
  have hdom := integrable_dom hg ρ ρ
  have hFint : Integrable F (μs.prod ν) := by
    refine (integrable_prod_iff' hFm.aestronglyMeasurable).2 ⟨?_, ?_⟩
    · filter_upwards [ae_ne_diag] with p hp using (hsec p hp).1
    · refine hdom.mono' (hFm.norm.stronglyMeasurable.integral_prod_left').aestronglyMeasurable ?_
      filter_upwards [ae_ne_diag] with p hp
      rw [(hsec p hp).2, dom_eq hW hW0 ρ ρ hp, Real.norm_eq_abs]
      by_cases hH : p ∈ QuantumZipper.H ×ˢ QuantumZipper.H
      · rw [indicator_of_mem hH, ← VT_zero hW hW0 hH.1 hH.2 hp]
        have hle1 := VT_le_greenH hW hW0 hT hH.1 hH.2 hp
        have hle2 := VT_zero hW hW0 hH.1 hH.2 hp
        have hle3 : (0 : ℝ) ≤ VT W T p.1 p.2 := VT_nonneg _ _
        have hnn : 0 ≤ |ρ.1 p.1| * |ρ.1 p.2| * (VT W 0 p.1 p.2 - VT W T p.1 p.2) :=
          mul_nonneg (by positivity) (by linarith)
        rw [abs_of_nonneg hnn]
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      · rcases not_and_or.1 hH with h | h
        · simp [zero_of_notMem_H ρ h]
        · simp [zero_of_notMem_H ρ h]
  filter_upwards [hFint.prod_right_ae, ae_restrict_mem measurableSet_Ioc] with s hs hsI
  have hfm : Measurable fun z => ρ.1 z * pkP W s z :=
    ρ.2.1.continuous.measurable.mul (measurable_pkP_left hW s)
  have hf : Integrable (fun z => ρ.1 z * pkP W s z) := by
    refine integrable_of_integrable_mul_prod hfm.aestronglyMeasurable ?_
    refine hs.congr (Eventually.of_forall fun p => ?_)
    simp only [hF]
    ring
  refine hf.congr (Eventually.of_forall fun z => ?_)
  by_cases hz : z ∈ QuantumZipper.H
  · simp only [pkP_eq hsI.1.le hz]
    ring
  · simp only [zero_of_notMem_H ρ hz, pkP_of_notMem hz, mul_zero]

end IGBlueprint.Lib.N2_2Green

namespace IGBlueprint.Lib.N2_2Integrand

open IGBlueprint IGBlueprint.Lib.N2_2Green IGBlueprint.Lib.N2_2Adapt IGBlueprint.Lib.N2_2Ito
  QuantumZipper InteractingSLE

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {q : ℝ} {w : Word} {P : Measure Ω}
  {F : Filtration ℝ≥0 mΩ} {X : Ω → Stage} {B : ℝ≥0 → Ω → ℝ} {h : Ω → HField}

/-- On the good event, at almost every time the tested factor is an integral. -/
theorem ae_integrable_testPk (hC : SignedCoupling q w P F X B h) {ω : Ω}
    (hω : ω ∈ goodSet P X) (φ : HTest) :
    ∀ᵐ u ∂(volume.restrict (Ioi 0)),
      Integrable (fun z => φ z * pkW (drvW X) (drvζ X) (goodSet P X) u (z, ω)) := by
  obtain ⟨hgen, hcont, hW0⟩ := (goodSet_spec hC).2.2 ω hω
  set G := goodSet P X
  set Pr : ℝ → Prop := fun u => Integrable (fun z => φ z * pkW (drvW X) (drvζ X) G u (z, ω))
  -- after the lifetime the factor vanishes
  have hlate : ∀ u : ℝ, 0 ≤ u → (X ω).life ≤ ((u.toNNReal : ℝ≥0) : ℝ≥0∞) → Pr u := by
    intro u hu hl
    have : ∀ z, φ z * pkW (drvW X) (drvζ X) G u (z, ω) = 0 := fun z => by
      have h1 := chordPoisson_eq_pkW X G hω hu z
      have h2 : chordPoisson (X ω).toDrive u.toNNReal z = 0 := by
        unfold chordPoisson
        rw [if_neg fun h' => absurd h'.1 (not_lt.2 hl)]
      rw [h2] at h1
      rw [show pkW (drvW X) (drvζ X) G u (z, ω) = 0 by linarith, mul_zero]
    simp only [Pr, this]
    exact integrable_zero _ _ _
  -- before a rational time below the lifetime, by the continued trace
  have hq : ∀ r : ℚ, 0 ≤ r → ((Real.toNNReal r : ℝ≥0) : ℝ≥0∞) < (X ω).life →
      ∀ᵐ u ∂(volume.restrict (Ioc 0 (r : ℝ))), Pr u := by
    intro r hr hrl
    obtain ⟨W', η', T', htT', hg, heq, -⟩ :=
      InteractingSLE.IsGeneratingTrace.exists_genTrace hgen hcont hW0 hrl
    have hr' : ((Real.toNNReal r : ℝ≥0) : ℝ) = r := Real.coe_toNNReal _ (by exact_mod_cast hr)
    rw [hr'] at htT'
    filter_upwards [ae_integrable_pk hg (by exact_mod_cast hr) (toTF φ),
      ae_restrict_mem measurableSet_Ioc] with u hu huI
    refine hu.congr (Eventually.of_forall fun z => ?_)
    have hlife : ((u.toNNReal : ℝ≥0) : ℝ≥0∞) < (X ω).life := by
      refine lt_of_le_of_lt ?_ hrl
      exact_mod_cast Real.toNNReal_le_toNNReal huI.2
    have h1 := chordPoisson_eq_pkW X G hω huI.1.le z
    by_cases hz : z ∈ QuantumZipper.H
    · have h2 := chordPoisson_eq heq huI.1.le (lt_of_le_of_lt huI.2 htT') hlife hz
      rw [h2] at h1
      have e : pkW (drvW X) (drvζ X) G u (z, ω) = pk W' u z := by linarith
      show pk W' u z * (toTF φ).1 z = φ z * pkW (drvW X) (drvζ X) G u (z, ω)
      rw [e]
      simp only [toTF]
      ring
    · have h0 : φ z = 0 := zero_of_notMem_H (toTF φ) hz
      simp [h0, toTF]
  -- assemble over rational times
  rw [ae_iff]
  set S := {u | ¬ Pr u} with hS
  have hsub : S ∩ Ioi 0 ⊆ ⋃ r : {r : ℚ // 0 ≤ r ∧ ((Real.toNNReal r : ℝ≥0) : ℝ≥0∞) < (X ω).life},
      S ∩ Ioc 0 (r.1 : ℝ) := by
    intro u ⟨huS, hu0⟩
    have hul : ((u.toNNReal : ℝ≥0) : ℝ≥0∞) < (X ω).life := by
      by_contra hl
      exact huS (hlate u (le_of_lt hu0) (not_lt.1 hl))
    obtain ⟨r, hr0, hur, hrl⟩ := ENNReal.lt_iff_exists_rat_btwn.1 hul
    refine mem_iUnion.2 ⟨⟨r, hr0, hrl⟩, huS, hu0, ?_⟩
    have := (ENNReal.coe_lt_coe.1 hur)
    have h2 : u.toNNReal < Real.toNNReal r := this
    have h3 : u < r := by
      rw [Real.toNNReal_lt_toNNReal_iff' ] at h2
      exact h2.1
    exact h3.le
  rw [Measure.restrict_apply' measurableSet_Ioi]
  refine measure_mono_null hsub (measure_iUnion_null fun r => ?_)
  have := hq r.1 r.2.1 r.2.2
  rw [ae_iff, Measure.restrict_apply' measurableSet_Ioc] at this
  exact this

/-- **The time integrand is additive in the test** at almost every time. -/
theorem ae_integrand_add (hC : SignedCoupling q w P F X B h) (φ ψ : HTest) (ω : Ω) :
    ∀ᵐ u ∂(volume.restrict (Ioi 0)),
      integrand P X (φ + ψ) ω u = integrand P X φ ω u + integrand P X ψ ω u := by
  by_cases hω : ω ∈ goodSet P X
  · filter_upwards [ae_integrable_testPk hC hω φ, ae_integrable_testPk hC hω ψ] with u hφ hψ
    simp only [integrand, testPk]
    rw [← neg_add, ← integral_add hφ hψ]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [FunLike.coe_add, Pi.add_apply]
    ring
  · refine Eventually.of_forall fun u => ?_
    simp [integrand, testPk_of_notMem hω]

/-- The time integrand is homogeneous in the test. -/
theorem integrand_smul (c : ℝ) (φ : HTest) (ω : Ω) (u : ℝ) :
    integrand P X (c • φ) ω u = c * integrand P X φ ω u := by
  simp only [integrand, testPk, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  rw [mul_neg, ← integral_const_mul]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  ring

theorem avgB_integrand_add (hC : SignedCoupling q w P F X B h) (φ ψ : HTest) (ω : Ω) (n i : ℕ) :
    N2_2Avg.avgB n (integrand P X (φ + ψ) ω) i =
      N2_2Avg.avgB n (integrand P X φ ω) i + N2_2Avg.avgB n (integrand P X ψ ω) i := by
  have hφ := (isIntegrand_coupling hC φ).memLp ω
  have hψ := (isIntegrand_coupling hC ψ).memLp ω
  have hle : N2_2Avg.grid n (i - 1) ≤ N2_2Avg.grid n i := by
    unfold N2_2Avg.grid
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le i 1)
      (inv_nonneg.2 (by positivity))
  have h0 := N2_2Avg.grid_nonneg n (i - 1)
  unfold N2_2Avg.avgB
  rw [← add_div, ← intervalIntegral.integral_add (N2_2Avg.intervalIntegrable_of_memLp hφ h0 hle)
    (N2_2Avg.intervalIntegrable_of_memLp hψ h0 hle)]
  congr 1
  refine intervalIntegral.integral_congr_ae ?_
  have hae := ae_integrand_add hC φ ψ ω
  rw [ae_restrict_iff' measurableSet_Ioi] at hae
  filter_upwards [hae] with u hu hu'
  rw [uIoc_of_le hle] at hu'
  exact hu (lt_of_le_of_lt h0 hu'.1)

theorem predSum_integrand_add (hC : SignedCoupling q w P F X B h) (Y : ℝ≥0 → Ω → ℝ)
    (φ ψ : HTest) (n : ℕ) :
    predSum Y (integrand P X (φ + ψ)) n =
      predSum Y (integrand P X φ) n + predSum Y (integrand P X ψ) n := by
  funext ω
  simp only [predSum, elemSum, coef, Pi.add_apply, avgB_integrand_add hC φ ψ ω, add_mul,
    Finset.sum_add_distrib]

theorem predSum_integrand_smul (Y : ℝ≥0 → Ω → ℝ) (c : ℝ) (φ : HTest) (n : ℕ) :
    predSum Y (integrand P X (c • φ)) n = c • predSum Y (integrand P X φ) n := by
  funext ω
  simp only [predSum, elemSum, coef, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : N2_2Avg.avgB n (integrand P X (c • φ) ω) i = c * N2_2Avg.avgB n (integrand P X φ ω) i := by
    unfold N2_2Avg.avgB
    simp_rw [integrand_smul c φ ω]
    rw [intervalIntegral.integral_const_mul, mul_div_assoc]
  rw [this]
  ring

/-! ### The canonical limits -/

/-- The limit of the predictable sums at a stop (chosen). -/
def ilim (hC : SignedCoupling q w P F X B h) (r : RecordedDrive w X) {τ : Ω → ℝ≥0∞}
    (hτ : IsStoppingTime (driveInfo P w X r) τ) (φ : HTest) : Ω → ℝ :=
  Classical.choose (exists_limit_predictableSum hC r hτ φ)

theorem ilim_spec (hC : SignedCoupling q w P F X B h) (r : RecordedDrive w X) {τ : Ω → ℝ≥0∞}
    (hτ : IsStoppingTime (driveInfo P w X r) τ) (φ : HTest) :
    MemLp (ilim hC r hτ φ) 2 P ∧
      Tendsto (fun n => eLpNorm (predSum (stoppedProcess (WholeField.noiseOn B (contSet P B)) τ)
        (integrand P X φ) n - ilim hC r hτ φ) 2 P) atTop (𝓝 0) ∧
      TendstoInMeasure P (predictableSum (fun ω t => against (chordPoisson (X ω).toDrive t) φ) B τ)
        atTop (ilim hC r hτ φ) :=
  Classical.choose_spec (exists_limit_predictableSum hC r hτ φ)

/-- Two `L²` limits of one sequence agree almost everywhere. -/
theorem ae_eq_of_tendsto_eLpNorm {f : ℕ → Ω → ℝ} {g g' : Ω → ℝ} (hg : MemLp g 2 P)
    (hg' : MemLp g' 2 P) (hf : ∀ n, MemLp (f n) 2 P)
    (h1 : Tendsto (fun n => eLpNorm (f n - g) 2 P) atTop (𝓝 0))
    (h2 : Tendsto (fun n => eLpNorm (f n - g') 2 P) atTop (𝓝 0)) : g =ᵐ[P] g' := by
  have hle : ∀ n, eLpNorm (g - g') 2 P ≤ eLpNorm (f n - g) 2 P + eLpNorm (f n - g') 2 P := by
    intro n
    have e : g - g' = -(f n - g) + (f n - g') := by abel
    rw [e]
    refine (eLpNorm_add_le ((hf n).sub hg).neg.aestronglyMeasurable
      ((hf n).sub hg').aestronglyMeasurable one_le_two).trans ?_
    rw [eLpNorm_neg]
  have hlim : Tendsto (fun n => eLpNorm (f n - g) 2 P + eLpNorm (f n - g') 2 P) atTop (𝓝 0) := by
    simpa using h1.add h2
  have h0 : eLpNorm (g - g') 2 P = 0 :=
    le_antisymm (ge_of_tendsto' hlim hle) bot_le
  have := (eLpNorm_eq_zero_iff (hg.sub hg').aestronglyMeasurable two_ne_zero).1 h0
  filter_upwards [this] with ω hω
  simpa [sub_eq_zero] using hω

end IGBlueprint.Lib.N2_2Integrand
