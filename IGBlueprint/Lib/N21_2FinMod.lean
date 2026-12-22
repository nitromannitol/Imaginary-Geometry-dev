import IGBlueprint.Lib.N21_2FinModA

/-! # Node 21.2: laws of a quotient field are determined by resonant characters -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N21_2Fin

open IGBlueprint LQGMetric
open N21_2 (cis_add cis_int continuous_cis chiFun continuous_chiFun proj measurable_proj
  ext_of_restrict ext_of_chi lift measurable_lift lift_coe)

variable {V : Window} {r : ℝ}

variable [hV : Fact (points V).Nonempty]

omit hV in
/-- Mass as a linear functional on tests. -/
theorem mass_eq (φ : Test V) : mass φ = regular V (fun _ => (1 : ℝ)) φ := by
  rw [regular_const, one_mul]

omit hV in
theorem mass_sub_smul (φ ψ : Test V) (c : ℝ) : mass (φ - c • ψ) = mass φ - c * mass ψ := by
  rw [mass_eq, mass_eq φ, mass_eq ψ, map_sub, map_smul, smul_eq_mul]

/-- Tests of mass zero. -/
abbrev ZTest (V : Window) := {φ : Test V // mass φ = 0}

def zeroPart (φ : Test V) : ZTest V :=
  ⟨φ - mass φ • unitTest V, by
    have := mass_sub_smul φ (unitTest V) (mass φ)
    rw [mass_unitTest, mul_one, sub_self] at this
    exact this⟩

theorem pair_decomp (g : Fld V) (φ : Test V) :
    g φ = g (zeroPart φ).1 + mass φ * g (unitTest V) := by
  show g φ = g (φ - mass φ • unitTest V) + _
  rw [map_sub, map_smul, smul_eq_mul]
  ring

/-- The coordinates of a lift: mean-zero pairings and the angle of the unit pairing. -/
def coords (r : ℝ) (g : Fld V) : (ZTest V → ℝ) × AddCircle r :=
  (fun φ => g φ.1, ((g (unitTest V) : ℝ) : AddCircle r))

omit hV in
theorem measurable_coords (r : ℝ) : Measurable (coords (V := V) r) :=
  (measurable_pi_iff.2 fun φ : ZTest V => measurable_distOn_apply φ.1).prodMk
    (AddCircle.measurable_mk'.comp (measurable_distOn_apply _))

/-- The representative map is measurable for the sigma field of its coordinates. -/
theorem rep_measurable_coords (hr : 0 < r) :
    Measurable[MeasurableSpace.comap (fun x : ModField V r => coords r x.rep) inferInstance]
      (fun x : ModField V r => x.rep) := by
  have : Fact (0 < r) := ⟨hr⟩
  refine (@measurable_distOn_iff V _
    (MeasurableSpace.comap (fun x : ModField V r => coords r x.rep) inferInstance) _).2 fun φ => ?_
  let F : (ZTest V → ℝ) × AddCircle r → ℝ :=
    fun p => p.1 (zeroPart φ) + mass φ * lift r p.2
  have hF : Measurable F :=
    ((measurable_pi_apply _).comp measurable_fst).add
      (measurable_const.mul ((measurable_lift r).comp measurable_snd))
  have e : (fun x : ModField V r => x.rep φ) = F ∘ fun x : ModField V r => coords r x.rep := by
    funext x
    have hmem := (rep_spec hr x).2 hr.ne'
    rw [abs_of_pos hr] at hmem
    simp only [Function.comp_apply, F, coords, lift_coe r hmem]
    exact pair_decomp x.rep φ
  rw [e]
  exact hF.comp (comap_measurable _)

theorem map_rep_eq_of_coords (hr : 0 < r) {ν₁ ν₂ : Measure (ModField V r)}
    (h : ν₁.map (fun x => coords r x.rep) = ν₂.map (fun x => coords r x.rep)) :
    ν₁.map (fun x : ModField V r => x.rep) = ν₂.map (fun x : ModField V r => x.rep) := by
  have hc : Measurable fun x : ModField V r => coords r x.rep :=
    (measurable_coords r).comp (measurable_rep hr)
  ext S hS
  rw [Measure.map_apply (measurable_rep hr) hS, Measure.map_apply (measurable_rep hr) hS]
  obtain ⟨T, hT, hTS⟩ := rep_measurable_coords hr hS
  rw [← hTS, ← Measure.map_apply hc hT, ← Measure.map_apply hc hT, h]

/-- The resonant test whose character is the given character of the coordinates. -/
def chiTest (r : ℝ) (J : Finset (ZTest V)) (u : J → ℝ) (n : ℤ) : Test V :=
  (∑ j, u j • (j : ZTest V).1) + (2 * π * n / r) • unitTest V

theorem resonant_chiTest (hr : 0 < r) (J : Finset (ZTest V)) (u : J → ℝ) (n : ℤ) :
    resonant r (chiTest r J u n) := by
  refine ⟨n, ?_⟩
  have hm : mass (chiTest r J u n) = 2 * π * n / r := by
    rw [mass_eq, chiTest, map_add, map_sum, map_smul]
    simp only [map_smul, smul_eq_mul]
    have h0 : ∀ j : J, regular V (fun _ => (1 : ℝ)) (j : ZTest V).1 = 0 := by
      intro j
      rw [← mass_eq]
      exact (j : ZTest V).2
    simp only [h0, mul_zero, Finset.sum_const_zero, zero_add]
    rw [← mass_eq, mass_unitTest, mul_one]
  rw [hm]
  field_simp

omit hV in
theorem chiFun_coords (hr : 0 < r) (J : Finset (ZTest V)) (u : J → ℝ) (n : ℤ)
    (g : Fld V) :
    chiFun u n (proj J (coords r g)) = cis (g (chiTest r J u n)) := by
  simp only [chiFun, proj, coords, fourier_coe_apply, chiTest,
    map_add, map_sum, map_smul, smul_eq_mul]
  unfold cis
  rw [← Complex.exp_add]
  congr 1
  push_cast
  field_simp


omit hV in
/-- `g φ` is integrable when `g` is continuous on `V` and `φ` is a test on `V`. -/
theorem integrable_mul_test {g : ℂ → ℝ} (hg : ContinuousOn g (points V)) (φ : Test V) :
    Integrable fun z => g z * φ z := by
  have hK : IsCompact (tsupport φ) := φ.hasCompactSupport.isCompact
  have hsub : tsupport φ ⊆ points V := φ.tsupport_subset
  refine IntegrableOn.integrable_of_forall_notMem_eq_zero (s := tsupport φ)
    (ContinuousOn.integrableOn_compact hK ((hg.mono hsub).mul φ.continuous.continuousOn)) ?_
  intro z hz
  rw [image_eq_zero_of_notMem_tsupport hz, mul_zero]

omit hV in
theorem integrable_test (φ : Test V) : Integrable φ := by
  simpa using integrable_mul_test (continuousOn_const (c := (1 : ℝ))) φ

/-! ### Finite laws are determined by resonant characters -/

theorem finite_law (hr : 0 < r) {μ ν : Measure (ModField V r)}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ φ : Test V, resonant r φ →
      (∫ x, x.character φ ∂μ) = ∫ x, x.character φ ∂ν) : μ = ν := by
  have : Fact (0 < r) := ⟨hr⟩
  rw [← map_rep_map_reduce hr μ, ← map_rep_map_reduce hr ν]
  refine congrArg (fun M => Measure.map _ M) (map_rep_eq_of_coords hr ?_)
  refine ext_of_restrict fun J => ?_
  apply ext_of_chi
  intro u n
  have hc : Measurable fun x : ModField V r => coords r x.rep :=
    (measurable_coords r).comp (measurable_rep hr)
  have hj := measurable_proj (T := r) J
  rw [Measure.map_map hj hc, Measure.map_map hj hc,
    integral_map (hj.comp hc).aemeasurable (continuous_chiFun u n).aestronglyMeasurable,
    integral_map (hj.comp hc).aemeasurable (continuous_chiFun u n).aestronglyMeasurable]
  simp only [Function.comp_apply, chiFun_coords hr]
  exact h _ (resonant_chiTest hr J u n)

omit hV in
theorem measurable_cis_pair (φ : Test V) : Measurable fun g : Fld V => cis (g φ) :=
  continuous_cis.measurable.comp (measurable_distOn_apply φ)

omit hV in
theorem finite_law_fld {μ ν : Measure (Fld V)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ φ : Test V, (∫ x, cis (x φ) ∂μ) = ∫ x, cis (x φ) ∂ν) : μ = ν := by
  let c : Fld V → (Test V → ℝ) × AddCircle (1 : ℝ) := fun g => (fun φ => g φ, 0)
  have hc : Measurable c :=
    (measurable_pi_iff.2 fun φ => measurable_distOn_apply φ).prodMk measurable_const
  have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  have he : μ.map c = ν.map c := by
    refine ext_of_restrict fun J => ?_
    apply ext_of_chi
    intro u n
    have hj := measurable_proj (T := (1 : ℝ)) J
    rw [Measure.map_map hj hc, Measure.map_map hj hc,
      integral_map (hj.comp hc).aemeasurable (continuous_chiFun u n).aestronglyMeasurable,
      integral_map (hj.comp hc).aemeasurable (continuous_chiFun u n).aestronglyMeasurable]
    have hk : ∀ g : Fld V, chiFun u n ((proj J ∘ c) g) = cis (g (∑ j, u j • (j : Test V))) := by
      intro g
      simp only [chiFun, proj, c, Function.comp_apply, map_sum, map_smul, smul_eq_mul]
      rw [show fourier n (0 : AddCircle (1 : ℝ)) = 1 by simp, mul_one]
      rfl
    simp only [hk]
    exact h _
  have hs : (inferInstance : MeasurableSpace (Fld V)) = MeasurableSpace.comap c inferInstance := by
    refine le_antisymm ?_ hc.comap_le
    rintro _ ⟨S, hS, rfl⟩
    exact ⟨Prod.fst ⁻¹' S, measurable_fst hS, rfl⟩
  ext S hS
  have hS' : MeasurableSet[MeasurableSpace.comap c inferInstance] S := hs ▸ hS
  obtain ⟨T, hT, rfl⟩ := hS'
  rw [← Measure.map_apply hc hT, ← Measure.map_apply hc hT, he]

/-- Rectangles with a generating pi-system and characters determine a joint finite law. -/
theorem joint_law {X : Type} [mX : MeasurableSpace X] (hr : 0 < r)
    {μ ν : Measure (X × ModField V r)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ A : Set X, MeasurableSet A → ∀ φ : Test V, resonant r φ →
      (∫ x in Prod.fst ⁻¹' A, x.2.character φ ∂μ) = ∫ x in Prod.fst ⁻¹' A, x.2.character φ ∂ν) :
    μ = ν := by
  have rect (A : Set X) (hA : MeasurableSet A) (B : Set (ModField V r))
      (hB : MeasurableSet B) : μ (A ×ˢ B) = ν (A ×ˢ B) := by
    have he : (μ.restrict (Prod.fst ⁻¹' A)).map Prod.snd =
        (ν.restrict (Prod.fst ⁻¹' A)).map Prod.snd := by
      apply finite_law hr
      intro φ hφ
      have hm := (measurable_character (V := V) hr hφ).stronglyMeasurable
      rw [integral_map measurable_snd.aemeasurable hm.aestronglyMeasurable,
        integral_map measurable_snd.aemeasurable hm.aestronglyMeasurable]
      exact h A hA φ hφ
    have he' := congrArg (fun M : Measure (ModField V r) => M B) he
    simp only [Measure.map_apply measurable_snd hB, Measure.restrict_apply (measurable_snd hB),
      inter_comm (Prod.snd ⁻¹' B)] at he'
    exact he'
  refine ext_of_generate_finite _ generateFrom_prod.symm isPiSystem_prod ?_ ?_
  · rintro _ ⟨A, hA, B, hB, rfl⟩
    exact rect A hA B hB
  · simpa using rect _ MeasurableSet.univ _ MeasurableSet.univ

omit hV in
/-- Two bounded integrands with equal integrals over a generating pi-system have equal
integrals over every measurable set. -/
theorem setIntegral_eq_of_pi {X Ω Ω' : Type} [mX : MeasurableSpace X] [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {μ : Measure Ω} {ν : Measure Ω'} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {F : Ω → X} {F' : Ω' → X} (hF : Measurable F) (hF' : Measurable F')
    {f : Ω → ℂ} {g : Ω' → ℂ} (hf : Integrable f μ) (hg : Integrable g ν)
    {C : Set (Set X)} (hC : IsPiSystem C) (hgen : mX = MeasurableSpace.generateFrom C)
    (huniv : ∫ x, f x ∂μ = ∫ x, g x ∂ν)
    (h : ∀ A ∈ C, ∫ x in F ⁻¹' A, f x ∂μ = ∫ x in F' ⁻¹' A, g x ∂ν)
    {A : Set X} (hA : MeasurableSet A) :
    ∫ x in F ⁻¹' A, f x ∂μ = ∫ x in F' ⁻¹' A, g x ∂ν := by
  induction A, hA using MeasurableSpace.induction_on_inter hgen hC with
  | empty => simp
  | basic A hA => exact h A hA
  | compl A hA ih =>
    rw [preimage_compl, preimage_compl, setIntegral_compl (hF hA) hf,
      setIntegral_compl (hF' hA) hg, ih, huniv]
  | iUnion A hd hA ih =>
    rw [preimage_iUnion, preimage_iUnion,
      integral_iUnion (fun i => hF (hA i)) (fun i j hij => (hd hij).preimage F) hf.integrableOn,
      integral_iUnion (fun i => hF' (hA i)) (fun i j hij => (hd hij).preimage F') hg.integrableOn]
    exact tsum_congr ih

omit hV in
theorem joint_law_fld {X : Type} [mX : MeasurableSpace X]
    {μ ν : Measure (X × Fld V)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ A : Set X, MeasurableSet A → ∀ φ : Test V,
      (∫ x in Prod.fst ⁻¹' A, cis (x.2 φ) ∂μ) = ∫ x in Prod.fst ⁻¹' A, cis (x.2 φ) ∂ν) :
    μ = ν := by
  have rect (A : Set X) (hA : MeasurableSet A) (B : Set (Fld V))
      (hB : MeasurableSet B) : μ (A ×ˢ B) = ν (A ×ˢ B) := by
    have he : (μ.restrict (Prod.fst ⁻¹' A)).map Prod.snd =
        (ν.restrict (Prod.fst ⁻¹' A)).map Prod.snd := by
      apply finite_law_fld
      intro φ
      have hm := (measurable_cis_pair φ).stronglyMeasurable
      rw [integral_map measurable_snd.aemeasurable hm.aestronglyMeasurable,
        integral_map measurable_snd.aemeasurable hm.aestronglyMeasurable]
      exact h A hA φ
    have he' := congrArg (fun M : Measure (Fld V) => M B) he
    simp only [Measure.map_apply measurable_snd hB, Measure.restrict_apply (measurable_snd hB),
      inter_comm (Prod.snd ⁻¹' B)] at he'
    exact he'
  refine ext_of_generate_finite _ generateFrom_prod.symm isPiSystem_prod ?_ ?_
  · rintro _ ⟨A, hA, B, hB, rfl⟩
    exact rect A hA B hB
  · simpa using rect _ MeasurableSet.univ _ MeasurableSet.univ

end IGBlueprint.Lib.N21_2Fin
