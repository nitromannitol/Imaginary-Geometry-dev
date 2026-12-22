import IGBlueprint.Lib.N21_2FinMod
import IGBlueprint.Lib.N21_2FinTurn
import IGBlueprint.Lib.N21_1PairCodePast
import IGBlueprint.Lib.N21_1DiskRecordRead
import IGBlueprint.Lib.N21_1PairStrongRecovery
import IGBlueprint.Lib.N20_1Z
import QuantumZipper.Proofs.Probability.StrongMarkov

/-! # Node 21.2: right continuity of the completed past of a radial path

An event known from the radial past at every time after `t` is known from the past at `t`
(`known_past_right`). On the driving space this is the right continuity of the completed Brownian
filtration (`brownian_right`): the difference of the indicator and its conditional expectation is
orthogonal to products of events before `t` and of events of increments after `t + ε`. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_2Fin

open QuantumZipper.StrongMarkov

/-- An event is known for `mt` if it is independent of the second factor in the products
`C₁ ∩ D` of a generating pi-system, with `C₁` an event of `mt`. -/
theorem known_of_products {Ω : Type} {mt mi mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] (hti : mt ≤ mi) (hi : mi ≤ mΩ) {S : Set (Set Ω)} (hS : IsPiSystem S)
    (hgen : mi = MeasurableSpace.generateFrom S) {A : Set Ω} (hA : MeasurableSet[mi] A)
    (h : ∀ C ∈ S, ∃ C₁ D, MeasurableSet[mt] C₁ ∧ MeasurableSet D ∧ C = C₁ ∩ D ∧
      Indep mt (MeasurableSpace.generateFrom {D}) P ∧ P (A ∩ C₁ ∩ D) = P (A ∩ C₁) * P D) :
    ∃ A' : Set Ω, MeasurableSet[mt] A' ∧ ∀ᵐ x ∂P, x ∈ A ↔ x ∈ A' := by
  have hmt : mt ≤ mΩ := hti.trans hi
  have hAm : MeasurableSet A := hi _ hA
  let f : Ω → ℝ := A.indicator 1
  have hf : Integrable f P := (integrable_const 1).indicator hAm
  let Z := condExp mt P f
  have hZ : StronglyMeasurable[mt] Z := stronglyMeasurable_condExp
  have hfC : ∀ C, MeasurableSet C → ∫ x in C, f x ∂P = P.real (A ∩ C) := by
    intro C hC
    rw [integral_indicator_one hAm, measureReal_restrict_apply hAm]
  have huniv : ∫ x, f x ∂P = ∫ x, Z x ∂P := (integral_condExp hmt).symm
  have hid : @Measurable Ω Ω mΩ mi id := fun C hC => hi _ hC
  have key : ∀ C, MeasurableSet[mi] C → ∫ x in C, f x ∂P = ∫ x in C, Z x ∂P := by
    intro C hC
    have hc := setIntegral_eq_of_pi (mX := mi) (μ := P) (ν := P) hid hid
      (f := fun x => (f x : ℂ)) (g := fun x => (Z x : ℂ)) hf.ofReal integrable_condExp.ofReal hS hgen
      (by rw [integral_complex_ofReal, integral_complex_ofReal, huniv]) ?_ hC
    · simp only [preimage_id, integral_complex_ofReal] at hc
      exact_mod_cast hc
    · intro C hC
      simp only [preimage_id, integral_complex_ofReal]
      congr 1
      obtain ⟨C₁, D, hC₁, hD, rfl, hind, hp⟩ := h C hC
      have hC₁m := hmt _ hC₁
      have hDg : MeasurableSet[MeasurableSpace.generateFrom {D}] D :=
        MeasurableSpace.measurableSet_generateFrom rfl
      have hDle : MeasurableSpace.generateFrom {D} ≤ mΩ := by
        refine MeasurableSpace.generateFrom_le ?_
        rintro _ rfl
        exact hD
      rw [hfC _ (hC₁m.inter hD), ← inter_assoc, measureReal_def, hp, ENNReal.toReal_mul]
      have h1 : ∫ x in C₁ ∩ D, Z x ∂P = ∫ x in D, C₁.indicator Z x ∂P := by
        rw [setIntegral_indicator hC₁m, inter_comm]
      rw [h1, setIntegral_eq_of_indep hind.symm hDle hmt hDg (hZ.indicator hC₁),
        integral_indicator hC₁m, setIntegral_condExp hmt hf hC₁, hfC _ hC₁m]
      simp only [measureReal_def]
      ring
  have hfZ : f =ᵐ[P] Z := by
    refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite' hi (fun _ _ _ => hf.integrableOn)
      (fun _ _ _ => integrable_condExp.integrableOn) (fun C hC _ => key C hC) ?_ ?_
    · have h1 : StronglyMeasurable[mi] fun _ : Ω => (1 : ℝ) := stronglyMeasurable_const
      exact (h1.indicator hA).aestronglyMeasurable
    · exact (hZ.mono hti).aestronglyMeasurable
  refine ⟨{x | Z x = 1}, hZ.measurable (measurableSet_singleton 1), ?_⟩
  filter_upwards [hfZ] with x hx
  show _ ↔ Z x = 1
  rw [← hx]
  by_cases h : x ∈ A <;> simp [f, h]

section Brown

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ}

/-- The Brownian past. -/
def bPast (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ≥0 → ℝ := fun s => B (min t s) ω

theorem measurable_bPast (hBm : ∀ t, Measurable (B t)) (t : ℝ≥0) : Measurable (bPast B t) :=
  Measurable.of_eval fun _ => hBm _

omit mΩ in
theorem observed_bPast_mono {s t : ℝ≥0} (h : s ≤ t) :
    observed (bPast B s) ≤ observed (bPast B t) := by
  have : bPast B s = (fun f : ℝ≥0 → ℝ => fun u => f (min s u)) ∘ bPast B t := by
    funext ω u
    simp only [bPast, Function.comp_apply, ← min_assoc, min_eq_right h]
  unfold observed
  rw [this, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono
    (Measurable.comap_le (Measurable.of_eval fun u => measurable_pi_apply (min s u)))

omit [IsProbabilityMeasure P] in
theorem indep_bPast (hB : IsPreBrownianReal B P) (t : ℝ≥0) :
    Indep (observed (bPast B t)) (observed (smPath B fun _ => t)) P := by
  have h := hB.indepFun_shift t
  rw [IndepFun_iff_Indep] at h
  refine indep_of_indep_of_le_left h.symm ?_
  have e : bPast B t = (fun f : Set.Iic t → ℝ => fun u => f ⟨min t u, Set.mem_Iic.2 (min_le_left _ _)⟩) ∘
      (fun ω (r : Set.Iic t) => B r ω) := rfl
  unfold observed
  rw [e, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono
    (Measurable.comap_le (Measurable.of_eval fun u => measurable_pi_apply _))

omit mΩ in
theorem observed_smPath_anti {s t : ℝ≥0} (h : s ≤ t) :
    observed (smPath B fun _ => t) ≤ observed (smPath B fun _ => s) := by
  have : (smPath B fun _ => t) = (fun f : ℝ≥0 → ℝ => fun u => f (t - s + u) - f (t - s)) ∘
      (smPath B fun _ => s) := by
    funext ω u
    simp only [smPath, smShift, Function.comp_apply, ← add_assoc, add_tsub_cancel_of_le h]
    ring
  unfold observed
  rw [this, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono (Measurable.comap_le
    (Measurable.of_eval fun u => (measurable_pi_apply _).sub (measurable_pi_apply _)))

/-- Products of a past event and an event of later increments. -/
def germPi (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) : Set (Set Ω) :=
  {C | ∃ s > t, ∃ C₁ D, MeasurableSet[observed (bPast B t)] C₁ ∧
    MeasurableSet[observed (smPath B fun _ => s)] D ∧ C = C₁ ∩ D}

omit mΩ in
theorem isPiSystem_germPi (t : ℝ≥0) : IsPiSystem (germPi B t) := by
  rintro _ ⟨s, hs, C, D, hC, hD, rfl⟩ _ ⟨s', hs', C', D', hC', hD', rfl⟩ -
  refine ⟨min s s', lt_min hs hs', C ∩ C', D ∩ D', hC.inter hC',
    (observed_smPath_anti (min_le_left _ _) _ hD).inter
      (observed_smPath_anti (min_le_right _ _) _ hD'), ?_⟩
  rw [inter_inter_inter_comm]

omit mΩ in
theorem generate_germPi (hBc : ∀ ω, Continuous (B · ω)) (t : ℝ≥0) :
    observed (fun ω s => B s ω) = MeasurableSpace.generateFrom (germPi B t) := by
  refine le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)
  · have h1 : ∀ u ≤ t, Measurable[MeasurableSpace.generateFrom (germPi B t)] (B u) := by
      intro u hu A hA
      refine MeasurableSpace.measurableSet_generateFrom ⟨t + 1, lt_add_of_pos_right t one_pos,
        B u ⁻¹' A, univ, ⟨(fun f : ℝ≥0 → ℝ => f u) ⁻¹' A, (measurable_pi_apply u) hA, ?_⟩,
        MeasurableSet.univ, (inter_univ _).symm⟩
      ext ω
      simp [bPast, min_eq_right hu]
    have h2 : ∀ s > t, ∀ u, s ≤ u →
        Measurable[MeasurableSpace.generateFrom (germPi B t)] (fun ω => B u ω - B s ω) := by
      intro s hs u hu A hA
      refine MeasurableSpace.measurableSet_generateFrom ⟨s, hs, univ, _, MeasurableSet.univ,
        ⟨(fun f : ℝ≥0 → ℝ => f (u - s)) ⁻¹' A, (measurable_pi_apply (u - s)) hA, rfl⟩, ?_⟩
      rw [univ_inter]
      ext ω
      simp [smPath, smShift, add_tsub_cancel_of_le hu]
    have h3 : ∀ u, Measurable[MeasurableSpace.generateFrom (germPi B t)] (B u) := by
      intro u
      rcases le_or_gt u t with hu | hu
      · exact h1 u hu
      · have hlim : ∀ ω, Tendsto (fun n : ℕ => B u ω - B (t + (u - t) / (n + 1)) ω + B t ω) atTop
            (𝓝 (B u ω)) := by
          intro ω
          have h0 : Tendsto (fun n : ℕ => t + (u - t) / ((n : ℝ≥0) + 1)) atTop (𝓝 t) := by
            have := (tendsto_const_div_atTop_nhds_zero_nat (𝕜 := ℝ≥0) (u - t)).comp
              (tendsto_add_atTop_nat 1)
            simpa [Function.comp_def] using this.const_add t
          have := (((hBc ω).tendsto t).comp h0).const_sub (B u ω) |>.add_const (B t ω)
          simpa using this
        refine @measurable_of_tendsto_metrizable _ _ (MeasurableSpace.generateFrom (germPi B t))
          _ _ _ _ _ _ (fun n => ?_) (tendsto_pi_nhds.2 hlim)
        have hpos : 0 < u - t := tsub_pos_of_lt hu
        refine (h2 (t + (u - t) / ((n : ℝ≥0) + 1))
          (lt_add_of_pos_right t (div_pos hpos (Nat.cast_add_one_pos n))) u ?_).add (h1 t le_rfl)
        have : (u - t) / ((n : ℝ≥0) + 1) ≤ u - t := div_le_self zero_le (by simp)
        calc t + (u - t) / ((n : ℝ≥0) + 1) ≤ t + (u - t) := by gcongr
          _ = u := add_tsub_cancel_of_le hu.le
    have h4 : @Measurable _ _ (MeasurableSpace.generateFrom (germPi B t)) inferInstance
        (fun ω s => B s ω) :=
      @Measurable.of_eval _ _ _ (MeasurableSpace.generateFrom (germPi B t)) _ _ h3
    rintro _ ⟨C, hC, rfl⟩
    exact h4 hC
  · rintro _ ⟨s, hs, C, D, ⟨C', hC', rfl⟩, ⟨D', hD', rfl⟩, rfl⟩
    refine MeasurableSet.inter ⟨(fun f : ℝ≥0 → ℝ => fun u => f (min t u)) ⁻¹' C',
      (Measurable.of_eval fun u => measurable_pi_apply (min t u)) hC', rfl⟩
      ⟨(fun f : ℝ≥0 → ℝ => fun u => f (s + u) - f s) ⁻¹' D',
        (Measurable.of_eval fun u => (measurable_pi_apply (s + u)).sub (measurable_pi_apply s))
          hD', rfl⟩

/-- **Right continuity of the completed Brownian past.** -/
theorem brownian_right (hB : IsPreBrownianReal B P) (hBm : ∀ t, Measurable (B t))
    (hBc : ∀ ω, Continuous (B · ω)) (t : ℝ≥0) {A : Set Ω}
    (hA : ∀ s > t, Known P (observed (bPast B s)) A) : Known P (observed (bPast B t)) A := by
  have hmi : observed (fun ω s => B s ω) ≤ mΩ := (Measurable.of_eval hBm).comap_le
  have hle : ∀ s, observed (bPast B s) ≤ observed (fun ω s => B s ω) := fun s => by
    rintro _ ⟨C, hC, rfl⟩
    exact ⟨(fun f : ℝ≥0 → ℝ => fun u => f (min s u)) ⁻¹' C,
      (Measurable.of_eval fun u => measurable_pi_apply (min s u)) hC, rfl⟩
  obtain ⟨A₁, hA₁, hAe⟩ := hA (t + 1) (lt_add_of_pos_right t one_pos)
  obtain ⟨A₂, hA₂, he⟩ := known_of_products (hle t) hmi (isPiSystem_germPi t)
    (generate_germPi hBc t) (hle _ _ hA₁) (by
      rintro _ ⟨s, hs, C, D, hC, hD, rfl⟩
      obtain ⟨A', hA', hAe'⟩ := hA s hs
      have hi := indep_bPast hB s
      have hDm : MeasurableSet D := (measurable_smPath hBc hBm measurable_const).comap_le _ hD
      refine ⟨C, D, hC, hDm, rfl, ?_, ?_⟩
      · refine indep_of_indep_of_le_left (indep_of_indep_of_le_right hi ?_)
          (observed_bPast_mono hs.le)
        refine MeasurableSpace.generateFrom_le ?_
        rintro _ rfl
        exact hD
      · have h1 : A₁ =ᵐ[P] A' := by
          filter_upwards [hAe, hAe'] with x h1 h2
          exact propext (h1.symm.trans h2)
        rw [measure_congr (h1.inter (ae_eq_refl C)), measure_congr
          ((h1.inter (ae_eq_refl C)).inter (ae_eq_refl D))]
        exact (Indep_iff _ _ _).1 hi _ _ (hA'.inter (observed_bPast_mono hs.le _ hC)) hD)
  refine ⟨A₂, hA₂, ?_⟩
  filter_upwards [hAe, he] with x h1 h2
  exact h1.trans h2

end Brown

/-! ### The radial past -/

section Rad

open N21_1Pair InteractingSLE.Sec2.Assembly

variable {q b w v ρ : ℝ}

/-- The innovation path up to `t`, read from the past at `t`. -/
def innoPast (a : CircleWord) (q b : ℝ) (t : ℝ≥0)
    (p : (ℝ≥0 → ℝ) × (ℕ → ℝ≥0 → ℝ) × ℝ≥0∞) : ℝ≥0 → ℝ := fun s =>
  diskInnovationRead a q b ((enc p.1, fun i => enc (p.2.1 i), p.2.2), min t s)

theorem measurable_innoPast (a : CircleWord) (q b : ℝ) (t : ℝ≥0) :
    Measurable (innoPast a q b t) := by
  refine Measurable.of_eval fun s => (measurable_diskInnovationRead a q b).comp
    (Measurable.prodMk ?_ measurable_const)
  exact (OneStrong.measurable_enc.comp measurable_fst).prodMk
    ((Measurable.of_eval fun i => OneStrong.measurable_enc.comp
      ((measurable_pi_apply i).comp measurable_snd.fst)).prodMk measurable_snd.snd)

theorem innoPast_eq (a : CircleWord) {r : Radial} (hc : r ∈ N21_3.Cset) (t : ℝ≥0) :
    innoPast a q b t (r.past t) = fun s => r.innovation a q b (min t s) := by
  funext s
  have hc' : Continuous (fun s => r.W (min t s)) ∧ ∀ i, Continuous fun s => r.V i (min t s) :=
    ⟨hc.1.comp (continuous_const.min continuous_id),
      fun i => (hc.2 i).comp (continuous_const.min continuous_id)⟩
  let r' : Radial := ⟨fun s => r.W (min t s), fun i s => r.V i (min t s), (r.past t).2.2⟩
  show (decodeRadial (encodeRadial r')).innovation a q b (min t s) = _
  rw [decodeRadial_encode hc']
  refine radial_innovation_congr_past a q b (t := t) (fun u hu => ?_) (fun i u hu => ?_)
    (min_le_left _ _)
  · show r.W (min t u) = r.W u
    rw [min_eq_right hu]
  · show r.V i (min t u) = r.V i u
    rw [min_eq_right hu]

/-- **An event known from the past at every later time is known from the past at `t`.** -/
theorem known_past_right (hq : 0 < q) (hρ : -2 < ρ) (hx : v + 2 * π - w ∈ Icc 0 (2 * π))
    {t : ℝ≥0} {A : Set Radial}
    (hA : ∀ s > t, Known (radial q (b/Real.sqrt q) (CircleWord.reciprocal w v ρ))
      (observed fun r : Radial => r.past s) A) :
    Known (radial q (b/Real.sqrt q) (CircleWord.reciprocal w v ρ))
      (observed fun r : Radial => r.past t) A := by
  set a := CircleWord.reciprocal w v ρ with ha
  obtain ⟨e, F, X, B, hS, hXm, hmap⟩ := radialLaw_recip (q := q) (μ := b/Real.sqrt q) hρ hx
  have hstr := radialStrong_all (μ := b/Real.sqrt q) hq a e F X B hS
  obtain ⟨hP, hX, hB, hAd, hs⟩ := hS
  obtain ⟨B', hBm, hBc, hB0, hB', hBe⟩ := QuantumZipper.RS.exists_good_version0 hB.1
  have hgood := ae_recip (q := q) (μ := b/Real.sqrt q) hρ hx
  rw [← hmap] at hgood
  have hgood' := ae_of_ae_map hXm hgood
  -- the past of `B'` up to `s` and the past of `X` up to `s` determine each other
  have hto : ∀ s, ∀ A : Set Radial, Known (radial q (b/Real.sqrt q) a)
      (observed fun r : Radial => r.past s) A → Known e.law (observed (bPast B' s)) (X ⁻¹' A) := by
    rintro s A ⟨C, ⟨D, hD, rfl⟩, hAC⟩
    rw [← hmap] at hAC
    have hAC' := ae_of_ae_map hXm hAC
    obtain ⟨-, f, hf, hfe⟩ := hstr s
    refine ⟨bPast B' s ⁻¹' (f ⁻¹' D), ⟨f ⁻¹' D, hf hD, rfl⟩, ?_⟩
    filter_upwards [hAC', hfe, hBe] with ω h1 h2 h3
    refine h1.trans ?_
    show (X ω).past s ∈ D ↔ f (fun u => B' (min s u) ω) ∈ D
    rw [← h2]
    simp only [h3]
  obtain ⟨C, ⟨D, hD, rfl⟩, hAC⟩ := brownian_right hB'.toIsPreBrownianReal hBm hBc t
    fun s hs => hto s A (hA s hs)
  -- `A` is measurable up to a null set
  obtain ⟨A₁, ⟨D₁, hD₁, rfl⟩, hA₁⟩ := hA (t + 1) (lt_add_of_pos_right t one_pos)
  have hm : ∀ s, Measurable fun r : Radial => r.past s := N20_1Z.measurable_past
  let A₂ : Set Radial := (fun r : Radial => r.past t) ⁻¹' (innoPast a q b t ⁻¹' D)
  have hA₂ : MeasurableSet A₂ := hm t (measurable_innoPast a q b t hD)
  refine ⟨A₂, ⟨_, measurable_innoPast a q b t hD, rfl⟩, ?_⟩
  have h12 : ∀ᵐ r ∂radial q (b/Real.sqrt q) a,
      r ∈ (fun r : Radial => r.past (t + 1)) ⁻¹' D₁ ↔ r ∈ A₂ := by
    have hA₁' := hA₁
    rw [← hmap] at hA₁' ⊢
    have hA₁'' := ae_of_ae_map hXm hA₁'
    have hM : MeasurableSet {r : Radial |
        r ∈ (fun r : Radial => r.past (t + 1)) ⁻¹' D₁ ↔ r ∈ A₂} := by
      have e1 : {r : Radial | r ∈ (fun r : Radial => r.past (t + 1)) ⁻¹' D₁ ↔ r ∈ A₂} =
          (((fun r : Radial => r.past (t + 1)) ⁻¹' D₁) ∩ A₂) ∪
            (((fun r : Radial => r.past (t + 1)) ⁻¹' D₁)ᶜ ∩ A₂ᶜ) := by
        ext r
        simp only [mem_ofPred_eq, mem_union, mem_inter_iff, mem_compl_iff]
        tauto
      rw [e1]
      exact ((hm _ hD₁).inter hA₂).union ((hm _ hD₁).compl.inter hA₂.compl)
    refine (ae_map_iff hXm hM).2 ?_
    filter_upwards [hA₁'', hAC, hgood', hs, hBe] with ω h1 h2 h3 h4 h5
    refine (h1.symm.trans h2).trans ?_
    show (fun s => B' (min t s) ω) ∈ D ↔ innoPast a q b t ((X ω).past t) ∈ D
    rw [innoPast_eq a ⟨h3.2.1, h3.2.2.1⟩]
    have : ∀ s, (X ω).innovation a q b (min t s) = B (min t s) ω := fun s =>
      radial_innovation_eq hq h4 (by rw [h3.1]; exact le_top)
    simp only [this, h5]
  filter_upwards [hA₁, h12] with r h1 h2
  exact h1.trans h2

end Rad

end IGBlueprint.Lib.N21_2Fin
