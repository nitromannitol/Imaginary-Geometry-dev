import IGBlueprint.Lib.N25_1FinPlaneIso
import IGBlueprint.Lib.N30_2ReadIndependence

/-!
# Node 25.1: completed observations

`cmp m P` is the σ-algebra of the events that are equal modulo `P` to an event of `m`. It is the
form in which `readSigma` is used here. Then two facts about bounded weights: they can be pulled
out of integrals, and they are determined by their integrals against allowed characters.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N25_1Fin

open N21_2Fin

variable {Ω : Type} {m m₁ m₂ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

set_option linter.overlappingInstances false in
/-- Ambient events known from `m`. -/
def Kn (m : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] (P : Measure Ω) (A : Set Ω) : Prop :=
  MeasurableSet A ∧ Known P m A

theorem kn_empty : Kn m P ∅ :=
  ⟨MeasurableSet.empty, ∅, @MeasurableSet.empty Ω m, ae_of_all _ fun _ => Iff.rfl⟩

theorem kn_compl {A : Set Ω} (h : Kn m P A) : Kn m P Aᶜ := by
  obtain ⟨h1, B, hB, hAB⟩ := h
  exact ⟨h1.compl, Bᶜ, @MeasurableSet.compl Ω B m hB, hAB.mono fun _ hx => not_congr hx⟩

theorem kn_iUnion {f : ℕ → Set Ω} (h : ∀ i, Kn m P (f i)) : Kn m P (⋃ i, f i) := by
  have h1 := fun i => (h i).1
  have h2 := fun i => (h i).2
  choose B hB hAB using h2
  refine ⟨MeasurableSet.iUnion h1, ⋃ i, B i, @MeasurableSet.iUnion Ω ℕ m _ B hB, ?_⟩
  filter_upwards [ae_all_iff.2 hAB] with x hx
  simp only [mem_iUnion, hx]

/-- Events known from `m`. -/
@[instance_reducible] def cmp {Ω : Type} (m : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) : MeasurableSpace Ω where
  MeasurableSet' A := Kn m P A
  measurableSet_empty := kn_empty
  measurableSet_compl _ h := kn_compl h
  measurableSet_iUnion _ h := kn_iUnion h

theorem measurableSet_cmp {A : Set Ω} :
    MeasurableSet[cmp m P] A ↔ MeasurableSet A ∧ Known P m A := Iff.rfl

theorem cmp_le : cmp m P ≤ mΩ := fun _ h => h.1

theorem le_cmp (hm : m ≤ mΩ) : m ≤ cmp m P := fun A h =>
  ⟨hm A h, A, h, ae_of_all _ fun _ => Iff.rfl⟩

theorem cmp_mono (h : m₁ ≤ m₂) : cmp m₁ P ≤ cmp m₂ P := fun _ ⟨h1, B, hB, hAB⟩ =>
  ⟨h1, B, h B hB, hAB⟩

theorem known_of_known_cmp {A : Set Ω} (h : Known P (cmp m P) A) : Known P m A := by
  obtain ⟨B, ⟨-, C, hC, hBC⟩, hAB⟩ := h
  exact ⟨C, hC, (hAB.and hBC).mono fun x hx => hx.1.trans hx.2⟩

theorem cmp_cmp_le : cmp (cmp m P) P ≤ cmp m P := fun _ ⟨h1, h2⟩ => ⟨h1, known_of_known_cmp h2⟩

theorem cmp_le_cmp (h : m₁ ≤ cmp m₂ P) : cmp m₁ P ≤ cmp m₂ P := (cmp_mono h).trans cmp_cmp_le

theorem readSigma_eq {H : Type} [MeasurableSpace H] (F : Ω → H) :
    readSigma P F = cmp (observed F) P := by
  refine le_antisymm (fun A hA => ⟨N30_2ReadIndependence.readSigma_le_ambient F A hA,
    N30_2ReadIndependence.known_of_readSigma F hA⟩) fun A hA =>
    MeasurableSpace.measurableSet_generateFrom (measurableSet_cmp.1 hA)

/-- A function measurable for the completion has a version measurable for `m`. -/
theorem aesm_of_cmp {E : Type} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] [CompleteSpace E] {f : Ω → E} (hf : Measurable[cmp m P] f) :
    AEStronglyMeasurable[m] f P := by
  have hs : ∀ s : @SimpleFunc Ω (cmp m P) E, AEStronglyMeasurable[m] s P := by
    intro s
    refine @SimpleFunc.induction Ω E (cmp m P) _ (fun s => AEStronglyMeasurable[m] s P) ?_ ?_ s
    · intro c A hA
      obtain ⟨-, B, hB, hAB⟩ := hA
      refine ⟨B.indicator fun _ => c, (stronglyMeasurable_const.indicator hB), ?_⟩
      filter_upwards [hAB] with x hx
      by_cases h : x ∈ A
      · simp [SimpleFunc.piecewise, h, hx.1 h]
      · simp [SimpleFunc.piecewise, h, mt hx.2 h]
    · intro f g _ hf hg
      exact hf.add hg
  have hsm : StronglyMeasurable[cmp m P] f := hf.stronglyMeasurable
  choose g hg hfg using fun n => hs (hsm.approx n)
  refine ⟨fun x => limUnder atTop fun n => g n x, @StronglyMeasurable.limUnder _ _ _ m _ _ _ _ _ _ _ hg, ?_⟩
  filter_upwards [ae_all_iff.2 hfg] with x hx
  exact ((hsm.tendsto_approx x).congr hx).limUnder_eq.symm

theorem measurable_cmp {E : Type} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    [TopologicalSpace.PseudoMetrizableSpace E] {f : Ω → E} (hf : Measurable f)
    (h : AEStronglyMeasurable[m] f P) : Measurable[cmp m P] f := by
  obtain ⟨g, hg, hfg⟩ := h
  exact fun B hB => ⟨hf hB, g ⁻¹' B, hg.measurable hB, hfg.mono fun x hx => iff_of_eq (congrArg (· ∈ B) hx)⟩

/-- Pull a bounded weight out of an integral. -/
theorem integral_mul_condExp [IsProbabilityMeasure P] (hm : m ≤ mΩ) {W X : Ω → ℂ} {C : ℝ}
    (hW : AEStronglyMeasurable[m] W P) (hWb : ∀ x, ‖W x‖ ≤ C) (hX : Integrable X P) :
    ∫ x, W x * X x ∂P = ∫ x, W x * (P[X | m]) x ∂P := by
  have hWX : Integrable (fun x => W x * X x) P :=
    hX.bdd_mul (hW.mono hm) (ae_of_all _ hWb)
  have h1 := condExp_bilin_of_aestronglyMeasurable_left (μ := P) (m := m)
    (ContinuousLinearMap.mul ℝ ℂ) hW hWX hX
  rw [← integral_condExp hm]
  exact integral_congr_ae h1

/-- A bounded function with constant means on the events of `m`, against a weight. -/
theorem integral_mul_const_mean [IsProbabilityMeasure P] (hm : m ≤ mΩ) {W X : Ω → ℂ} {C : ℝ}
    {c : ℂ} (hW : AEStronglyMeasurable[m] W P) (hWb : ∀ x, ‖W x‖ ≤ C) (hX : Integrable X P)
    (h : ∀ B, MeasurableSet[m] B → ∫ x in B, X x ∂P = P.real B • c) :
    ∫ x, W x * X x ∂P = (∫ x, W x ∂P) * c := by
  have h1 : (fun _ => c) =ᵐ[P] P[X | m] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq hm hX (fun _ _ _ => (integrable_const _).integrableOn)
      (fun B hB _ => ?_) aestronglyMeasurable_const
    rw [setIntegral_const, h B hB]
  rw [integral_mul_condExp hm hW hWb hX, ← integral_mul_const]
  exact integral_congr_ae (h1.mono fun x hx => congrArg (W x * ·) hx.symm)

/-! ### Determination by characters -/

/-- If finite measures are determined by the functions `c i`, then an integrable weight whose
integrals against all `c i (X ·)` vanish has conditional mean zero given `X`. -/
theorem condExp_zero_of_char [IsProbabilityMeasure P] {E ι : Type} [MeasurableSpace E] {X : Ω → E}
    (hX : Measurable X) (c : ι → E → ℂ) (hc : ∀ i, Measurable (c i)) (hc1 : ∀ i e, ‖c i e‖ ≤ 1)
    (hdet : ∀ μ ν : Measure E, IsFiniteMeasure μ → IsFiniteMeasure ν →
      (∀ i, ∫ e, c i e ∂μ = ∫ e, c i e ∂ν) → μ = ν)
    {u : Ω → ℝ} (hu : Integrable u P) (h0 : ∀ i, ∫ x, (u x : ℂ) * c i (X x) ∂P = 0) :
    P[u | observed X] =ᵐ[P] 0 := by
  have hint : ∀ v : Ω → ℝ, Integrable v P → ∀ i,
      ∫ e, c i e ∂((P.withDensity fun x => ENNReal.ofReal (v x)).map X) =
        ∫ x, ((max (v x) 0 : ℝ) : ℂ) * c i (X x) ∂P := fun v hv i => by
    have e : (P.withDensity fun x => ENNReal.ofReal (v x)) =
        P.withDensity fun x => ((v x).toNNReal : ENNReal) := rfl
    rw [integral_map hX.aemeasurable (hc i).aestronglyMeasurable, e,
      integral_withDensity_eq_integral_smul₀ hv.1.aemeasurable.real_toNNReal]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    show (v x).toNNReal • _ = _
    rw [NNReal.smul_def, Real.coe_toNNReal', Complex.real_smul]
  have hp : ∀ v : Ω → ℝ, Integrable v P → IsFiniteMeasure
      (P.withDensity fun x => ENNReal.ofReal (v x)) := fun v hv =>
    isFiniteMeasure_withDensity_ofReal hv.2
  have hun : Integrable (fun x => -u x) P := hu.neg
  have := hp u hu
  have := hp _ hun
  have hci : ∀ i, ∀ g : Ω → ℂ, Integrable g P → Integrable (fun x => g x * c i (X x)) P :=
    fun i g hg => by
      simp_rw [mul_comm (g _)]
      exact hg.bdd_mul ((hc i).comp hX).aestronglyMeasurable (ae_of_all _ fun x => hc1 i _)
  have he := hdet ((P.withDensity fun x => ENNReal.ofReal (u x)).map X)
    ((P.withDensity fun x => ENNReal.ofReal (-u x)).map X) inferInstance inferInstance fun i => by
      have i1 : Integrable (fun x => ((max (u x) 0 : ℝ) : ℂ)) P := hu.pos_part.ofReal
      have i2 : Integrable (fun x => ((max (-u x) 0 : ℝ) : ℂ)) P := hun.pos_part.ofReal
      rw [hint u hu i, hint _ hun i, ← sub_eq_zero, ← integral_sub (hci i _ i1) (hci i _ i2),
        ← h0 i]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      show ((max (u x) 0 : ℝ) : ℂ) * _ - ((max (-u x) 0 : ℝ) : ℂ) * _ = _
      rw [← sub_mul, ← Complex.ofReal_sub]
      congr 2
      have := max_zero_sub_max_neg_zero_eq_self (u x)
      linarith
  refine (ae_eq_condExp_of_forall_setIntegral_eq hX.comap_le hu
    (fun _ _ _ => integrableOn_zero) (fun B hB _ => ?_) aestronglyMeasurable_zero).symm
  obtain ⟨D, hD, rfl⟩ := hB
  have e2 := congrArg (fun μ : Measure E => (μ D).toReal) he
  simp only [Measure.map_apply hX hD, withDensity_apply _ (hX hD)] at e2
  have h3 := integral_eq_lintegral_pos_part_sub_lintegral_neg_part (hu.integrableOn (s := X ⁻¹' D))
  simp only [integral_zero]
  rw [h3, e2, sub_self]

end IGBlueprint.Lib.N25_1Fin
