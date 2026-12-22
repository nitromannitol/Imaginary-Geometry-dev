import IGBlueprint.Lib.N26_4FinNormal
import IGBlueprint.Lib.N26_1FinRecover
import IGBlueprint.Lib.N26_3FinRay
import IGBlueprint.Lib.N1_1Cond
import IGBlueprint.Lib.N22_1FinPost

/-!
# Node 26.4: the conditional law of the label and the plateau reading

`label_char`: conditional characters on each label from the joint law. `reading_char`: for a field
with Green conditional law given the trace and the label, the reading of one test is Gaussian on
every label, in the conditional law given the trace alone. `hidden_of_posterior`: together with
`BankLaw` for the conditional mean this is the statement of `HiddenIndex` for one plateau.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N26_4Fin

open IGBlueprint IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N26_1Fin IGBlueprint.Lib.N26_3Fin
  LQGMetric LQGMetric.MarkovHarm LQGMetric.MarkovZB

variable {Ω C : Type} [mΩ : MeasurableSpace Ω] [MeasurableSpace C] {P : Measure Ω}
  [IsProbabilityMeasure P] {Z : Ω → C} {N : Ω → ℤ} {Y : Ω → ℝ}

/-- **Conditional characters on the labels.** -/
theorem label_char (hZ : AEMeasurable Z P) (hN : AEMeasurable N P) (hY : AEMeasurable Y P)
    {Γ : C × ℤ → ℂ} (hΓ : Measurable Γ) (hΓ1 : ∀ p, ‖Γ p‖ ≤ 1) (t : ℝ)
    (h : ∀ (A : Set C) (i : ℤ), MeasurableSet A →
      ∫ x in {x | Z x ∈ A ∧ N x = i}, cis (t * Y x) ∂P =
        ∫ x in {x | Z x ∈ A ∧ N x = i}, Γ (Z x, N x) ∂P) :
    ∀ᵐ z ∂P.map Z, ∀ i : ℤ,
      ∫ y in {y : ℤ × ℝ | y.1 = i}, cis (t * y.2) ∂condDistrib (fun x => (N x, Y x)) Z P z =
        ((condDistrib (fun x => (N x, Y x)) Z P z).real {y | y.1 = i} : ℂ) * Γ (z, i) := by
  have hNY : AEMeasurable (fun x => (N x, Y x)) P := hN.prodMk hY
  set K := condDistrib (fun x => (N x, Y x)) Z P with hK
  have : IsProbabilityMeasure (P.map Z) := (Measure.isProbabilityMeasure_map_iff hZ).2 inferInstance
  have hj : (P.map Z) ⊗ₘ K = P.map fun x => (Z x, (N x, Y x)) := compProd_map_condDistrib hZ hNY
  -- both sides as kernel integrals
  have key : ∀ (f : C × (ℤ × ℝ) → ℂ), Measurable f → (∀ p, ‖f p‖ ≤ 1) → ∀ i : ℤ,
      Integrable (fun z => ∫ y in {y : ℤ × ℝ | y.1 = i}, f (z, y) ∂K z) (P.map Z) ∧
      ∀ A, MeasurableSet A → ∫ z in A, ∫ y in {y : ℤ × ℝ | y.1 = i}, f (z, y) ∂K z ∂P.map Z =
        ∫ x in {x | Z x ∈ A ∧ N x = i}, f (Z x, (N x, Y x)) ∂P := by
    intro f hf hf1 i
    have hint : Integrable f ((P.map Z) ⊗ₘ K) :=
      Integrable.of_bound hf.aestronglyMeasurable 1 (Eventually.of_forall hf1)
    constructor
    · have h1 : StronglyMeasurable fun z => ∫ y, (Prod.snd ⁻¹' {y : ℤ × ℝ | y.1 = i}).indicator f
          (z, y) ∂K z :=
        (hf.indicator ((meas_label i).preimage measurable_snd)).stronglyMeasurable
          |>.integral_kernel_prod_right'
      have h2 : ∀ z, ∫ y, (Prod.snd ⁻¹' {y : ℤ × ℝ | y.1 = i}).indicator f (z, y) ∂K z =
          ∫ y in {y : ℤ × ℝ | y.1 = i}, f (z, y) ∂K z := fun z => by
        rw [← integral_indicator (meas_label i)]
        rfl
      simp only [h2] at h1
      refine Integrable.of_bound h1.aestronglyMeasurable 1 (Eventually.of_forall fun z => ?_)
      refine (norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _) fun y _ => hf1 _).trans ?_
      rw [one_mul]
      exact measureReal_le_one
    · intro A hA
      rw [← Measure.setIntegral_compProd hA (meas_label i) hint.integrableOn, hj,
        setIntegral_map (hA.prod (meas_label i)) hf.aestronglyMeasurable (hZ.prodMk hNY)]
      rfl
  refine ae_all_iff.2 fun i => ?_
  obtain ⟨a1, a2⟩ := key (fun p => cis (t * p.2.2))
    (cont_cis.measurable.comp ((measurable_snd.comp measurable_snd).const_mul t))
    (fun _ => (norm_cis _).le) i
  obtain ⟨b1, b2⟩ := key (fun p => Γ (p.1, p.2.1))
    (hΓ.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))) (fun _ => hΓ1 _) i
  have hab := a1.ae_eq_of_forall_setIntegral_eq _ _ b1 fun A hA _ => by
    rw [a2 A hA, b2 A hA]; exact h A i hA
  filter_upwards [hab] with z hz
  rw [hz]
  have h3 : ∫ y in {y : ℤ × ℝ | y.1 = i}, Γ (z, y.1) ∂K z =
      ∫ _ in {y : ℤ × ℝ | y.1 = i}, Γ (z, i) ∂K z :=
    setIntegral_congr_fun (meas_label i) fun y hy => by
      have hy' : y.1 = i := hy
      show Γ (z, y.1) = _
      rw [hy']
  show ∫ y in {y : ℤ × ℝ | y.1 = i}, Γ (z, y.1) ∂K z = _
  rw [h3, setIntegral_const, Complex.real_smul]

/-- Two conditional laws with the same label give it the same masses. -/
theorem label_mass {S T : Type} [MeasurableSpace S] [MeasurableSpace T] {M : Ω → S} {Y : Ω → T}
    {K₀ : C → Measure (ℤ × S)} {K : C → Measure (ℤ × T)}
    (h₀ : Given P Z (fun x => (N x, M x)) K₀) (h : Given P Z (fun x => (N x, Y x)) K) :
    ∀ᵐ z ∂P.map Z, ∀ i : ℤ, K z {y | y.1 = i} = K₀ z {y | y.1 = i} := by
  have hZ := h.1
  have : IsProbabilityMeasure (P.map Z) := (Measure.isProbabilityMeasure_map_iff hZ).2 inferInstance
  refine ae_all_iff.2 fun i => ?_
  have m1 : MeasurableSet {y : ℤ × S | y.1 = i} := measurable_fst (measurableSet_singleton i)
  have m2 : MeasurableSet {y : ℤ × T | y.1 = i} := measurable_fst (measurableSet_singleton i)
  have k1 : AEMeasurable (fun z => K₀ z {y | y.1 = i}) (P.map Z) :=
    (Measure.measurable_coe m1).comp_aemeasurable h₀.2.2.1
  have k2 : AEMeasurable (fun z => K z {y | y.1 = i}) (P.map Z) :=
    (Measure.measurable_coe m2).comp_aemeasurable h.2.2.1
  have hset : ∀ f : C → ℝ≥0∞, AEMeasurable f (P.map Z) → ∀ A, MeasurableSet A →
      ∫⁻ z in A, f z ∂P.map Z = ∫⁻ x in Z ⁻¹' A, f (Z x) ∂P := fun f hf A hA => by
    rw [Measure.restrict_map_of_aemeasurable hZ hA, lintegral_map' ?_ hZ.restrict]
    rw [← Measure.restrict_map_of_aemeasurable hZ hA]
    exact hf.restrict
  refine AEMeasurable.ae_eq_of_forall_setLIntegral_eq k2 k1 ?_ ?_ fun A hA _ => ?_
  · have h1 := hset _ k2 univ MeasurableSet.univ
    rw [Measure.restrict_univ] at h1
    rw [h1, ← h.2.2.2.2 univ _ MeasurableSet.univ m2]
    exact measure_ne_top _ _
  · have h1 := hset _ k1 univ MeasurableSet.univ
    rw [Measure.restrict_univ] at h1
    rw [h1, ← h₀.2.2.2.2 univ _ MeasurableSet.univ m1]
    exact measure_ne_top _ _
  · rw [hset _ k2 A hA, hset _ k1 A hA, ← h.2.2.2.2 A _ hA m2, ← h₀.2.2.2.2 A _ hA m1]
    rfl

variable {U : Window} {h M : Ω → Fld U} {S : C → Set ℂ}

/-- **The clauses of `HiddenIndex` from the posterior of the conditional mean.** -/
theorem hidden_of_posterior [StandardBorelSpace C] (hP : StdAe P) (hU : ZBAdmissible U)
    (hUne : (U : Set ℂ).Nonempty) (hh : AEMeasurable h P) (hZ : AEMeasurable Z P)
    (hN : AEMeasurable N P) (f : zsSub (U : Set ℂ)) {r : ℝ} (hr : 0 < r)
    (hS : ∀ᵐ z ∂P.map Z, IsClosed (S z))
    (hM : GreenGiven P (readSigma P fun x => (Z x, N x)) h M fun x => points U \ S (Z x))
    {K₀ : C → Measure (ℤ × Fld U)} (hK₀ : Given P Z (fun x => (N x, M x)) K₀)
    (hB : ∀ᵐ z ∂P.map Z, BankLaw r (0 : ℂ → ℝ) f.1 (S z) (K₀ z)) :
    ∀ᵐ z ∂P.map Z, let ν := condDistrib (fun x => (N x, h x (cmTestOn f))) Z P z
      let c := capacity U (S z)
      0 < c ∧ ¬ normal (ν.map Prod.snd) ∧ ∃ B, ν.map Prod.fst = discreteLaw r B c ∧
        ∀ i : ℤ, 0 < ν {y | y.1 = i} ∧
          NormalAt ((normalize (ν.restrict {y | y.1 = i})).map Prod.snd)
            (B + r * c * i) (plateVar U (S z) f.1) := by
  set φ : Test U := cmTestOn f with hφ
  have : Nonempty (Fld U) := ⟨0⟩
  have : StandardBorelSpace (Fld U) := standardBorelSpace_distOn U
  have hF : AEMeasurable (fun x => (Z x, N x)) P := hZ.prodMk hN
  have hY : AEMeasurable (fun x => h x φ) P := apply_aemeasurable hh φ
  -- the mean and the variance as functions of the trace and the label
  obtain ⟨gM, hgM, hMg⟩ := known_factor (P := P) (F := fun x => (Z x, N x)) (M := M)
    fun B hB => known_read (hM.2.1 B hB)
  have hSx : ∀ᵐ x ∂P, IsClosed (S (Z x)) := ae_of_ae_map hZ hS
  obtain ⟨w, hw, hwx⟩ : ∃ w : C × ℤ → ℝ, Measurable w ∧ ∀ᵐ x ∂P,
      greenCov (points U \ S (Z x)) φ φ = w (Z x, N x) := by
    refine inj_factor (P := P) hP hF (c := id) (d := id) ?_ measurable_id measurable_id
      (ae_of_all _ fun _ => rfl) (E := univ) (ae_of_all _ fun _ => mem_univ _) ?_
    · obtain ⟨f₀, hf₀, he⟩ := exists_var_version hM φ
      exact ⟨f₀, hf₀.mono (N21_3.readSigma_le P _) le_rfl, he⟩
    · intro x _ y _ hxy
      rw [show Z x = Z y from congrArg Prod.fst hxy]
  -- the characters
  have hchar : ∀ t : ℝ, ∀ᵐ z ∂P.map Z, ∀ i : ℤ,
      ∫ y in {y : ℤ × ℝ | y.1 = i}, cis (t * y.2) ∂condDistrib (fun x => (N x, h x φ)) Z P z =
        ((condDistrib (fun x => (N x, h x φ)) Z P z).real {y | y.1 = i} : ℂ) *
          charGaussian (t * gM (z, i) φ) (t ^ 2 * max (w (z, i)) 0) := fun t => by
    refine label_char hZ hN hY (Γ := fun p => charGaussian (t * gM p φ) (t ^ 2 * max (w p) 0))
      ?_ (fun p => ?_) t fun A i hA => ?_
    · have h1 : Continuous fun q : ℝ × ℝ => charGaussian q.1 q.2 := by
        unfold charGaussian; fun_prop
      exact h1.measurable.comp ((((measurable_distOn_apply φ).comp hgM).const_mul t).prodMk
        ((hw.max measurable_const).const_mul _))
    · rw [norm_charGaussian, Real.exp_le_one_iff]
      have : 0 ≤ t ^ 2 * max (w p) 0 := mul_nonneg (sq_nonneg _) (le_max_right _ _)
      linarith
    · have hG := N21_3.readSigma_le P fun x => (Z x, N x)
      have hAi : MeasurableSet (A ×ˢ ({i} : Set ℤ)) := hA.prod (measurableSet_singleton i)
      set S₀ : Set Ω := hF.mk _ ⁻¹' (A ×ˢ {i}) with hS₀
      have e0 : ∀ᵐ x ∂P, x ∈ S₀ ↔ (Z x, N x) ∈ A ×ˢ ({i} : Set ℤ) := by
        filter_upwards [hF.ae_eq_mk] with x hx
        rw [hS₀, mem_preimage, ← hx]
      have e1 : ({x | Z x ∈ A ∧ N x = i} : Set Ω) =ᵐ[P] S₀ :=
        e0.mono fun x hx => propext hx.symm
      have hSm : MeasurableSet[readSigma P fun x => (Z x, N x)] S₀ :=
        N22_1Fin.mem_readSigma.2 ⟨hF.measurable_mk hAi, _, hAi, e0⟩
      rw [setIntegral_congr_set e1, setIntegral_congr_set e1]
      have hint : Integrable (fun x => cis (h x (t • φ))) P :=
        Integrable.of_bound (cont_cis.measurable.comp_aemeasurable
          (apply_aemeasurable hh (t • φ))).aestronglyMeasurable 1
          (Eventually.of_forall fun _ => (norm_cis _).le)
      have e2 : ∀ x, cis (t * h x φ) = cis (h x (t • φ)) := fun x => by
        rw [map_smul, smul_eq_mul]
      simp only [e2]
      rw [← setIntegral_condExp hG hint hSm]
      refine integral_congr_ae (ae_restrict_of_ae ?_)
      filter_upwards [hM.2.2 (t • φ), hMg, hwx, hSx] with x h1 h2 h3 h4
      have h5 : 0 ≤ greenCov (points U \ S (Z x)) φ φ := greenCov_nonneg hU (sv_le h4) φ
      rw [h1, greenCov_smul_self hU h4, h3, h2, map_smul, smul_eq_mul]
      rw [h3] at h5
      show _ = charGaussian (t * gM (Z x, N x) φ) (t ^ 2 * max (w (Z x, N x)) 0)
      rw [max_eq_left h5]
  have hchar' : ∀ᵐ z ∂P.map Z, ∀ t : ℚ, ∀ i : ℤ,
      ∫ y in {y : ℤ × ℝ | y.1 = i}, cis (t * y.2) ∂condDistrib (fun x => (N x, h x φ)) Z P z =
        ((condDistrib (fun x => (N x, h x φ)) Z P z).real {y | y.1 = i} : ℂ) *
          charGaussian (t * gM (z, i) φ) ((t : ℝ) ^ 2 * max (w (z, i)) 0) :=
    ae_all_iff.2 fun t => hchar t
  -- the conditional law of the mean
  have hdis : ∀ᵐ z ∂P.map Z, ∀ᵐ y ∂K₀ z, y.2 = gM (z, y.1) ∧
      greenCov (points U \ S z) φ φ = w (z, y.1) := by
    have hMm : AEMeasurable (fun x => (N x, M x)) P := hN.prodMk hM.1
    obtain ⟨κ, hκ, hκK, hκe⟩ := N1_1.map_pair_eq_compProd hK₀
    have h1 : ∀ᵐ s ∂P.map fun x => (Z x, (N x, M x)), s.2.2 = gM (s.1, s.2.1) ∧
        greenCov (points U \ S s.1) φ φ = w (s.1, s.2.1) :=
      ae_push hP (hZ.prodMk hMm) (q := fun s => s.2.2 = gM (s.1, s.2.1) ∧
        greenCov (points U \ S s.1) φ φ = w (s.1, s.2.1)) (hMg.and hwx)
    have : IsProbabilityMeasure (P.map Z) :=
      (Measure.isProbabilityMeasure_map_iff hZ).2 inferInstance
    rw [hκe] at h1
    filter_upwards [Measure.ae_ae_of_ae_compProd h1, hκK] with z h2 h3
    rwa [← h3]
  have hmass := label_mass hK₀ (given_condDistrib hZ (hN.prodMk hY))
  filter_upwards [hchar', hdis, hmass, hB, hS] with z a1 a2 a3 a4 a5
  obtain ⟨hc, hQ, hall⟩ := a4
  obtain ⟨M₀, b1, b2, b3⟩ := hall 0
  -- the values on each label
  have hval : ∀ i : ℤ, gM (z, i) = M₀ + (r * i) • plateU U (S z) f.1 ∧
      w (z, i) = plateVar U (S z) f.1 := fun i => by
    by_contra hn
    refine (b2 i).ne' (measure_mono_null ?_ (ae_iff.1 (a2.and b1)))
    rintro y hy
    have hy' : y.1 = i := hy
    rintro ⟨⟨h1, h2⟩, h3⟩
    refine hn ⟨?_, ?_⟩
    · rw [← hy', ← h1, h3, sub_zero]
    · rw [← hy', ← h2, plateVar, ← coe_cmTestOn f]
  have hB0 : plateB (0 : ℂ → ℝ) f.1 M₀ = M₀ φ := by
    unfold plateB
    rw [asTest_negLap]
    show M₀ φ - regular U (0 : ℂ → ℝ) φ = _
    rw [regular_zs (f := (0 : ℂ → ℝ)) continuous_const]
    simp
  have hmean : ∀ i : ℤ, gM (z, i) φ = plateB (0 : ℂ → ℝ) f.1 M₀ + r * capacity U (S z) * i :=
    fun i => by
      rw [(hval i).1, hB0]
      show M₀ φ + (r * i) * plateU U (S z) f.1 φ = _
      rw [hφ, plateU_plate hUne hU a5, hQ]
      ring
  have hv : 0 ≤ plateVar U (S z) f.1 := by
    have h1 : 0 ≤ greenCov (points U \ S z) φ φ := greenCov_nonneg hU (sv_le a5) φ
    rwa [hφ, coe_cmTestOn] at h1
  have hlaw : ∀ i : ℤ, condDistrib (fun x => (N x, h x φ)) Z P z {y | y.1 = i} =
      discreteLaw r (plateB (0 : ℂ → ℝ) f.1 M₀) (capacity U (S z)) {i} := fun i => by
    rw [a3 i, ← b3.2, Measure.map_apply_of_aemeasurable b3.1 (measurableSet_singleton i)]
    congr 1
    ext y
    show y.1 = i ↔ y.1 - 0 = i
    rw [sub_zero]
  obtain ⟨c1, c2, c3⟩ := law_parts hr hc hv hlaw (fun i => by rw [a3 i]; exact b2 i)
    fun i t => by
      rw [a1 t i, hmean, (hval i).2, max_eq_left hv]
  exact ⟨hc, c1, _, c2, c3⟩

end IGBlueprint.Lib.N26_4Fin
