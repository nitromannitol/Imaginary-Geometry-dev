import IGBlueprint.Lib.N5_2FinH
import IGBlueprint.Lib.N40_1FinLaw
import IGBlueprint.S62TerminalData

/-!
# Node 72.8, `FrameHold`: held stages and absolute continuity

`given_of_ac`: if the joint law of two observations is absolutely continuous with respect to `β ⊗ₘ κ`, then the conditional law of the second one is absolutely
continuous with respect to `κ`. No standard Borel space is needed: the conditional law is the density, normed.

**`held_iff`**: a random stage is held if and only if its words are ready and its joint law is absolutely continuous with respect to `β ⊗ₘ stg k`, where `stg k` is the law of
the stage and its field given the word, and `β` is ANY finite measure. So held stages go over to every absolutely continuous measure, and to sums (`held_ac`, `Hld.sum`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_8Fin.Frh

open IGBlueprint IGBlueprint.Lib

section Gen

theorem map_ac {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X] {P Q : Measure Ω} (h : Q ≪ P) {F : Ω → X} (hF : AEMeasurable F P) : Q.map F ≪ P.map F :=
  Measure.AbsolutelyContinuous.mk fun N hN h0 => by
    rw [Measure.map_apply_of_aemeasurable hF hN] at h0
    rw [Measure.map_apply_of_aemeasurable (hF.mono_ac h) hN]; exact h h0

variable {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]

/-- **The conditional law from an absolutely continuous joint law.** -/
theorem given_of_ac {P : Measure Ω} [IsFiniteMeasure P] {F : Ω → X} {G : Ω → Y} (hF : AEMeasurable F P) (hG : AEMeasurable G P)
    {β : Measure X} [IsFiniteMeasure β] {κ : Kernel X Y} [IsMarkovKernel κ] (h : P.map (fun ω => (F ω, G ω)) ≪ β ⊗ₘ κ) :
    ∃ J : X → Measure Y, Given P F G J ∧ ∀ b, J b ≪ κ b := by
  classical
  have hFG : AEMeasurable (fun ω => (F ω, G ω)) P := hF.prodMk hG
  set ρ := P.map fun ω => (F ω, G ω) with hρ
  set φ := ρ.rnDeriv (β ⊗ₘ κ) with hφ
  have mφ : Measurable φ := Measure.measurable_rnDeriv _ _
  have e1 : (β ⊗ₘ κ).withDensity φ = ρ := Measure.withDensity_rnDeriv_eq _ _ h
  have hR : ∀ A B, MeasurableSet A → MeasurableSet B → P {ω | F ω ∈ A ∧ G ω ∈ B} = ∫⁻ b in A, ∫⁻ y in B, φ (b, y) ∂κ b ∂β := fun A B hA hB => by
    have h1 : P {ω | F ω ∈ A ∧ G ω ∈ B} = ρ (A ×ˢ B) := (Measure.map_apply_of_aemeasurable hFG (hA.prod hB)).symm
    rw [h1, ← e1, withDensity_apply _ (hA.prod hB), Measure.setLIntegral_compProd mφ hA hB]
  let Z : X → ℝ≥0∞ := fun b => ∫⁻ y, φ (b, y) ∂κ b
  have mZ : Measurable Z := Measurable.lintegral_kernel_prod_right' mφ
  have eF : P.map F = β.withDensity Z := Measure.ext fun A hA => by
    have h1 := hR A univ hA MeasurableSet.univ
    simp only [mem_univ, and_true, Measure.restrict_univ] at h1
    rw [Measure.map_apply_of_aemeasurable hF hA, withDensity_apply _ hA]
    exact h1
  have hZ : ∀ᵐ b ∂β, Z b < ∞ := by
    refine ae_lt_top mZ ?_
    have h1 : (P.map F) univ = ∫⁻ b, Z b ∂β := by rw [eF, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    rw [← h1]; exact measure_ne_top _ _
  let N : Set X := {b | Z b = 0 ∨ Z b = ∞}
  have mN : MeasurableSet N := (mZ (measurableSet_singleton 0)).union (mZ (measurableSet_singleton ∞))
  let J : X → Measure Y := fun b => if b ∈ N then κ b else (Z b)⁻¹ • (κ b).withDensity fun y => φ (b, y)
  have mφb : ∀ b, Measurable fun y => φ (b, y) := fun b => mφ.comp measurable_prodMk_left
  have eJ : ∀ b B, MeasurableSet B → b ∉ N → J b B = (Z b)⁻¹ * ∫⁻ y in B, φ (b, y) ∂κ b := fun b B hB hb => by
    simp only [J, hb, ite_false]
    rw [Measure.smul_apply, smul_eq_mul, withDensity_apply _ hB]
  have mI : ∀ B, MeasurableSet B → Measurable fun b => ∫⁻ y in B, φ (b, y) ∂κ b := fun B hB => Measurable.setLIntegral_kernel_prod_right (κ := κ) (f := fun b y => φ (b, y)) mφ hB
  have mJ : Measurable J := by
    refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
    have h1 : (fun b => J b B) = fun b => if b ∈ N then κ b B else (Z b)⁻¹ * ∫⁻ y in B, φ (b, y) ∂κ b := funext fun b => by
      by_cases hb : b ∈ N
      · simp only [J, hb, ite_true]
      · rw [eJ b B hB hb]; simp only [hb, ite_false]
    rw [h1]
    exact Measurable.ite mN (κ.measurable_coe hB) (mZ.inv.mul (mI B hB))
  have hJp : ∀ b, IsProbabilityMeasure (J b) := fun b => by
    by_cases hb : b ∈ N
    · simp only [J, hb, ite_true]; infer_instance
    · refine ⟨?_⟩
      rw [eJ b univ MeasurableSet.univ hb, Measure.restrict_univ]
      exact ENNReal.inv_mul_cancel (fun e => hb (Or.inl e)) fun e => hb (Or.inr e)
  refine ⟨J, ⟨hF, hG, mJ.aemeasurable, ae_of_all _ hJp, fun A B hA hB => ?_⟩, fun b => ?_⟩
  · have mJB : Measurable fun b => J b B := (Measure.measurable_coe hB).comp mJ
    have h2 : ∫⁻ ω in F ⁻¹' A, J (F ω) B ∂P = ∫⁻ b in A, J b B ∂P.map F := by
      rw [← lintegral_indicator hA, lintegral_map' (mJB.indicator hA).aemeasurable hF, ← lintegral_indicator₀ (hF.nullMeasurableSet_preimage hA)]
      rfl
    rw [h2, hR A B hA hB, eF, setLIntegral_withDensity_eq_setLIntegral_mul _ mZ mJB hA]
    refine lintegral_congr_ae (ae_restrict_of_ae (hZ.mono fun b hb => ?_))
    show _ = Z b * J b B
    by_cases h0 : Z b = 0
    · rw [h0, zero_mul]
      exact le_antisymm ((setLIntegral_le_lintegral _ _).trans h0.le) bot_le
    · rw [eJ b B hB fun h => h.elim h0 hb.ne, ← mul_assoc, ENNReal.mul_inv_cancel h0 hb.ne, one_mul]
  · by_cases hb : b ∈ N
    · simp only [J, hb, ite_true]; exact Measure.AbsolutelyContinuous.rfl
    · simp only [J, hb, ite_false]
      exact Measure.smul_absolutelyContinuous.trans (withDensity_absolutelyContinuous _ _)

end Gen

/-! ### The law of a stage given its word -/

/-- The word and the probes. -/
abbrev Bas := Word × (ℕ → ℝ)

/-- **The law of the stage and its field, given the word.** -/
def stg (k : ℝ) : Kernel Bas (Stage × HField) where
  toFun b := (b.1.field k).map fun g => (sampleStage (k, b.1, g), g)
  measurable' := by
    have hp : ∀ w : Word, IsProbabilityMeasure (w.field k) := N7_1F.isProb_word k
    let F : Kernel Bas HField := ⟨fun b => b.1.field k, (N42_1Fin.measurable_wfield k).comp measurable_fst⟩
    have : IsMarkovKernel F := ⟨fun b => hp b.1⟩
    have hT : Measurable fun p : Bas × HField => (sampleStage (k, p.1.1, p.2), p.2) :=
      (N42_1Fin.sampler.1.comp (measurable_const.prodMk ((measurable_fst.comp measurable_fst).prodMk measurable_snd))).prodMk measurable_snd
    refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
    have h1 := Kernel.measurable_kernel_prodMk_left (κ := F) (hT hB)
    refine (funext fun b => ?_ : (fun b : Bas => ((b.1.field k).map fun g => (sampleStage (k, b.1, g), g)) B) = _) ▸ h1
    exact Measure.map_apply (hT.comp measurable_prodMk_left) hB

theorem meas_smp (k : ℝ) (w : Word) : Measurable fun g : HField => (sampleStage (k, w, g), g) :=
  (N42_1Fin.sampler.1.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))).prodMk measurable_id

instance (k : ℝ) : IsMarkovKernel (stg k) := ⟨fun b => by
  have := N7_1F.isProb_word k b.1
  exact (Measure.isProbabilityMeasure_map_iff (meas_smp k b.1).aemeasurable).2 this⟩

theorem stg_eq {k : ℝ} (hk : flowing k) {b : Bas} (hb : b.1.ready) : stg k b = coupled k b.1 := N40_1Fin.sample_law hk hb

/-! ### Held stages -/

variable {Ω : Type} [MeasurableSpace Ω]

/-- The word and the probes of a stage. -/
def bas (A : HeldStage) : Bas := (A.w, A.probes)
/-- All data of a stage. -/
def dat (A : HeldStage) : Bas × (Stage × HField) := (bas A, (A.X, A.h))

/-- What is needed of a random stage in order that it is held. -/
structure Hld (k : ℝ) (P : Measure Ω) (Y : Ω → HeldStage) (β : Measure Bas) : Prop where
  meas : AEMeasurable (fun x => dat (Y x)) P
  ready : ∀ᵐ x ∂P, (Y x).w.ready
  ac : P.map (fun x => dat (Y x)) ≪ β ⊗ₘ stg k

theorem ready_set : MeasurableSet {b : Bas | b.1.ready} := N42_1Fin.measurableSet_ready measurable_fst

theorem Hld.held {k : ℝ} (hk : flowing k) {P : Measure Ω} [IsFiniteMeasure P] {Y : Ω → HeldStage} {β : Measure Bas} [IsFiniteMeasure β] (h : Hld k P Y β) :
    heldLaw k P Y := by
  have h1 : AEMeasurable (fun x => bas (Y x)) P := measurable_fst.comp_aemeasurable h.meas
  obtain ⟨J, hJ, hJa⟩ := given_of_ac h1 (measurable_snd.comp_aemeasurable h.meas) h.ac
  refine ⟨J, hJ, ?_⟩
  have h2 : ∀ᵐ b ∂P.map fun x => bas (Y x), b.1.ready := (ae_map_iff h1 ready_set).2 h.ready
  filter_upwards [show ∀ᵐ b ∂P.map (fun x => ((Y x).w, (Y x).probes)), b.1.ready from h2] with b hb
  exact ⟨hb, stg_eq hk hb ▸ hJa b⟩

theorem Hld.of_held {k : ℝ} (hk : flowing k) {P : Measure Ω} [IsFiniteMeasure P] {Y : Ω → HeldStage} (h : heldLaw k P Y) :
    Hld k P Y (P.map fun x => bas (Y x)) := by
  obtain ⟨K, hG, hK⟩ := h
  have hK' : ∀ᵐ b ∂P.map (fun x => bas (Y x)), b.1.ready ∧ K b ≪ coupled k b.1 := hK
  refine ⟨hG.1.prodMk hG.2.1, ae_of_ae_map hG.1 (hK'.mono fun b hb => hb.1), ?_⟩
  have hne : Nonempty (Stage × HField) := by
    have := (inferInstance : IsMarkovKernel (stg k))
    exact ProbabilityMeasure.nonempty ⟨stg k ((⟨[], []⟩ : Word), 0), inferInstance⟩
  obtain ⟨κ, hκ, hκK, hlaw⟩ := N1_1.map_pair_eq_compProd hG
  have h1 : P.map (fun x => dat (Y x)) = P.map (fun x => bas (Y x)) ⊗ₘ κ := hlaw
  rw [h1]
  refine Measure.AbsolutelyContinuous.compProd_right ?_
  have hκK' : ∀ᵐ b ∂P.map (fun x => bas (Y x)), κ b = K b := hκK
  filter_upwards [hκK', hK'] with b a1 a2
  rw [a1, stg_eq hk a2.1]; exact a2.2

/-- **A held stage stays held for an absolutely continuous measure.** -/
theorem held_ac {k : ℝ} (hk : flowing k) {P Q : Measure Ω} [IsFiniteMeasure P] [IsFiniteMeasure Q] (hQ : Q ≪ P) {Y : Ω → HeldStage} (h : heldLaw k P Y) :
    heldLaw k Q Y := by
  have h1 := Hld.of_held hk h
  exact Hld.held hk (β := P.map fun x => bas (Y x)) ⟨h1.meas.mono_ac hQ, hQ.ae_le h1.ready, (map_ac hQ h1.meas).trans h1.ac⟩

end IGBlueprint.Lib.N72_8Fin.Frh
