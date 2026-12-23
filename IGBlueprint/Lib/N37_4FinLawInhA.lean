import IGBlueprint.Lib.N37_4FinLawDefs
import IGBlueprint.Lib.N27_3K1Ker
import IGBlueprint.Lib.N24_3FinPush
import IGBlueprint.Lib.N25_1FinGerm
import IGBlueprint.Lib.N30_2PatchReplay

/-!
# Node 37.4, inherited data: a code of the germ

`known_of_green`: if two observations give the same Green conditional law of the field, then an event of the finer one, which is read from
the field, is known from the coarser one. `exists_code`: the mean at a window is a countable code of the germ at its boundary.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint IGBlueprint.Lib.N22_1Fin LQGMetric

/-- A field law is determined by its characters. -/
theorem law_ext {U : Window} {μ ν : Measure (Fld U)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ φ : Test U, ∫ k, cis (k φ) ∂μ = ∫ k, cis (k φ) ∂ν) : μ = ν := by
  refine InteractingSLE.RandomTest.ext_of_integral_cexp_rat fun s c => ?_
  have e : ∀ x : ℝ, Complex.exp (Complex.I * (x : ℂ)) = cis x := fun x => by rw [N26_1Fin.cis_eq_exp, mul_comm]
  simp only [e]
  exact h _

section Known

variable {Ω X : Type}

/-- **An event read from the field, which is known at a finer observation with the same Green law, is known at the coarser one.** -/
theorem known_of_green (G : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] [MeasurableSpace X] {P : Measure Ω} [IsProbabilityMeasure P]
    {U : Window} (hG : G ≤ mΩ) (hU : ZBAdmissible U) {h M : Ω → Fld U} (hh : Measurable h)
    {A : Ω → Set ℂ} (hA : ∀ᵐ x ∂P, IsOpen (A x) ∧ A x ⊆ points U) {F : Ω → X} (hF : AEMeasurable F P)
    (h1 : GreenGiven P G h M A) (h2 : GreenGiven P (readSigma P F) h M A) {T : Set Ω} (hT : MeasurableSet[G] T)
    (hTh : Known P (observed h) T) : Known P (observed F) T := by
  have : StandardBorelSpace (Fld U) := standardBorelSpace_distOn U
  have : Nonempty (Fld U) := ⟨0⟩
  set κ := condDistrib h F P with hκ
  have hK : Given P F h κ := given_condDistrib hF hh.aemeasurable
  have hch := N27_3K1.fib_char hU hK hA h2
  have hTm : MeasurableSet T := hG _ hT
  obtain ⟨S, hS, hTS⟩ := known_iff.1 hTh
  have key : ∀ B : Set Ω, MeasurableSet[G] B → ∀ S : Set (Fld U), MeasurableSet S →
      P (h ⁻¹' S ∩ B) = ∫⁻ x in B, κ (F x) S ∂P := by
    intro B hB S hS
    have hFB : AEMeasurable F (P.restrict B) := hF.mono_measure Measure.restrict_le_self
    have hEq : (P.restrict B).map h = (((P.restrict B).map F) ⊗ₘ κ).map Prod.snd := by
      refine law_ext fun φ => ?_
      have hcm : Measurable fun k : Fld U => cis (k φ) := N22_1Fin.continuous_cis.measurable.comp (measurable_distOn_apply φ)
      have hint : Integrable (fun x => cis (h x φ)) P := N22_1Fin.integrable_test hh φ
      have hi2 : Integrable (fun q : X × Fld U => cis (q.2 φ)) (((P.restrict B).map F) ⊗ₘ κ) :=
        Integrable.of_bound (hcm.comp measurable_snd).aestronglyMeasurable 1 (ae_of_all _ fun _ => (N22_1Fin.norm_cis _).le)
      have hi3 : AEStronglyMeasurable (fun y => ∫ k, cis (k φ) ∂κ y) ((P.restrict B).map F) :=
        (((hcm.comp measurable_snd).stronglyMeasurable : StronglyMeasurable fun q : X × Fld U => cis (q.2 φ)).integral_kernel_prod_right'
          (κ := κ)).aestronglyMeasurable
      rw [integral_map hh.aemeasurable hcm.aestronglyMeasurable, integral_map measurable_snd.aemeasurable hcm.aestronglyMeasurable,
        Measure.integral_compProd hi2, integral_map hFB hi3, ← setIntegral_condExp hG hint hB]
      refine integral_congr_ae (ae_restrict_of_ae ?_)
      filter_upwards [h1.2.2 φ, hch] with x h3 h4
      rw [h3, h4 φ]
    have h5 := congrArg (fun μ : Measure (Fld U) => μ S) hEq
    beta_reduce at h5
    rw [Measure.map_apply hh hS, Measure.restrict_apply (hh hS), Measure.map_apply measurable_snd hS,
      Measure.compProd_apply (measurable_snd hS)] at h5
    rw [h5]
    exact lintegral_map' (κ.measurable_coe hS).aemeasurable hFB
  have e1 : ∀ᵐ x ∂P, x ∈ T → κ (F x) Sᶜ = 0 := by
    have h3 := key T hT Sᶜ hS.compl
    have h4 : P (h ⁻¹' Sᶜ ∩ T) = 0 := by
      refine measure_eq_zero_iff_ae_notMem.2 (hTS.mono fun x hx hx' => hx'.1 (hx.1 hx'.2))
    rw [h4] at h3
    exact (ae_restrict_iff' hTm).1 ((lintegral_eq_zero_iff' ((κ.measurable_coe hS.compl).comp_aemeasurable
      (hF.mono_measure Measure.restrict_le_self))).1 h3.symm)
  have e2 : ∀ᵐ x ∂P, x ∈ Tᶜ → κ (F x) S = 0 := by
    have h3 := key Tᶜ (@MeasurableSet.compl _ _ G hT) S hS
    have h4 : P (h ⁻¹' S ∩ Tᶜ) = 0 := by
      refine measure_eq_zero_iff_ae_notMem.2 (hTS.mono fun x hx hx' => hx'.2 (hx.2 hx'.1))
    rw [h4] at h3
    exact (ae_restrict_iff' hTm.compl).1 ((lintegral_eq_zero_iff' ((κ.measurable_coe hS).comp_aemeasurable
      (hF.mono_measure Measure.restrict_le_self))).1 h3.symm)
  refine known_iff.2 ⟨{y | κ y Sᶜ = 0}, (κ.measurable_coe hS.compl) (measurableSet_singleton 0), ?_⟩
  filter_upwards [e1, e2] with x h3 h4
  refine ⟨h3, fun h5 => ?_⟩
  by_contra h6
  have h7 := prob_add_prob_compl (μ := κ (F x)) hS
  rw [h4 h6, show κ (F x) Sᶜ = 0 from h5, add_zero] at h7
  exact zero_ne_one h7

end Known

section Code

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {B W : Window} {m : ℂ → ℝ} {h : Ω → Fld B}

theorem known_prop {Ω : Type} (G : MeasurableSpace Ω) [MeasurableSpace Ω] (P : Measure Ω) (p : Prop) : Known P G {_x | p} := by
  by_cases hp : p
  · exact ⟨univ, @MeasurableSet.univ _ G, ae_of_all _ fun x => by simp [hp]⟩
  · exact ⟨∅, @MeasurableSet.empty _ G, ae_of_all _ fun x => by simp [hp]⟩

/-- The germ of the field at the boundary of a fixed window. -/
@[instance_reducible] def edgeGerm {Ω : Type} [MeasurableSpace Ω] {B : Window} (P : Measure Ω) (h : Ω → Fld B) (W : Window) : MeasurableSpace Ω :=
  germ (.proper B 0) P h (fun _ => ()) (fun _ => W)

/-- A constant window and no further record. -/
theorem srv_const (hh : Measurable h) : N25_1Fin.Srv (.proper B m) P h (fun _ : Ω => ()) (fun _ => W) where
  red := ⟨aemeasurable_const, fun _ => W, measurable_const, ae_of_all _ fun _ => rfl⟩
  loc O hO := by
    have hr : N25_1Fin.sees (.proper B m) h O ≤ mΩ := ((N2_3R.measurable_restrictField hO).comp hh).comap_le
    refine ⟨⊥, ⟨bot_le, fun S hS T hT => ?_⟩, fun S _ => known_prop ⊥ P ((Background.proper B m).wall W ⊆ points O ∧ () ∈ S)⟩
    have hSm : MeasurableSet S := hh.comap_le _ hS
    rcases (MeasurableSpace.measurableSet_bot_iff (s := T)).1 hT with rfl | rfl
    · simp
    · rw [setIntegral_univ, univ_inter]
      unfold N25_1Fin.cp
      rw [integral_condExp hr, integral_indicator_const _ hSm, smul_eq_mul, mul_one]

omit [IsProbabilityMeasure P] in
/-- The germ at the boundary of a fixed window is read from the field. -/
theorem germ_known {T : Set Ω} (hT : MeasurableSet[edgeGerm P h W] T) :
    MeasurableSet T ∧ Known P (observed h) T := by
  have h1 := MeasurableSpace.measurableSet_iInf.1 hT 0
  obtain ⟨h2, C, hC, h3⟩ := mem_readSigma.1 h1
  refine ⟨h2, known_iff.2 ⟨{k | ((), germPatch (.proper B 0) k W 0) ∈ C}, ?_, h3⟩⟩
  have h4 : grid B ((Background.proper B 0).wall W) 0 ≤ B := fun z hz => (interior_subset hz).1
  exact (measurable_const.prodMk ((N30_2PatchReplay.measurable_patch_mk _).comp (N2_3R.measurable_restrictField h4))) hC

/-- **A countable code of the germ**, and the mean at the window as a function of the code. -/
theorem exists_code (hB : Greenian B) (hWB : W ≤ B) (hm : Harmonic (points B) m) (hG : GFF P h m) :
    ∃ (N : (ℕ → Bool) → Fld B) (Y : Ω → ℕ → Bool), Measurable N ∧ AEMeasurable Y P ∧
      (∀ A, Known P (observed Y) A ↔ Known P (edgeGerm P h W) A) ∧
      SplitMean (.proper B 0) P (edgeGerm P h W) h (fun _ => W) (fun x => N (Y x)) ∧
      GreenGiven P (readSigma P Y) h (fun x => N (Y x)) (fun _ => points W) := by
  have hh := hG.2.1
  have : StandardBorelSpace (Fld B) := standardBorelSpace_distOn B
  have : Nonempty (Fld B) := ⟨0⟩
  have hWad : ZBAdmissible W := InteractingSLE.GFF.zbAdmissible_mono hWB hB.2
  obtain ⟨M, hM⟩ := N25_1Fin.exists_germMean (N25_1Fin.fdProper hB hm hG) (Or.inl ⟨rfl, rfl⟩) (srv_const (W := W) hh)
    ⟨ae_of_all _ fun _ => hWB, ae_of_all _ fun _ => hWad⟩
  obtain ⟨hM1, hM2⟩ : GermMean (.proper B 0) P h (fun _ => ()) (fun _ => W) M :=
    hM (fun _ => ()) ⟨aemeasurable_const, fun _ => W, measurable_const, ae_of_all _ fun _ => rfl⟩ ⟨id, measurable_id, ae_of_all _ fun _ => rfl⟩
  have hM1 : SplitMean (.proper B 0) P (edgeGerm P h W) h (fun _ => W) M := hM1
  have hGle : edgeGerm P h W ≤ mΩ := (iInf_le _ 0).trans (N42_1Fin.readSigma_le _)
  have he : MeasurableEmbedding (MeasurableSpace.mapNatBool (Fld B)) := 
    (MeasurableSpace.measurable_mapNatBool _).measurableEmbedding (MeasurableSpace.injective_mapNatBool _)
  have hinv : ∀ k, he.invFun (MeasurableSpace.mapNatBool (Fld B) k) = k := he.leftInverse_invFun
  set Y : Ω → ℕ → Bool := fun x => MeasurableSpace.mapNatBool (Fld B) (M x) with hY
  have hYm : AEMeasurable Y P := he.measurable.comp_aemeasurable hM1.2.1
  have hsig : readSigma P (fun x => ((), (Background.proper B 0).gauge.pin (M x))) = readSigma P Y :=
    N24_3Fin.readSigma_eq (G := fun q : Unit × Fld B => MeasurableSpace.mapNatBool (Fld B) q.2) (G' := fun y => ((), he.invFun y))
      (he.measurable.comp measurable_snd) (measurable_const.prodMk he.measurable_invFun) (ae_of_all _ fun _ => rfl)
      (ae_of_all _ fun x => Prod.ext rfl (hinv (M x)).symm)
  have hM2 : SplitMean (.proper B 0) P (readSigma P Y) h (fun _ => W) M := hsig ▸ hM2
  obtain ⟨-, -, -, hg1⟩ := N27_3K1.green_of_split hGle hh.aemeasurable hM1
  obtain ⟨-, -, -, hg2⟩ := N27_3K1.green_of_split (N42_1Fin.readSigma_le _) hh.aemeasurable hM2
  have hN : (fun x => he.invFun (Y x)) = M := funext fun x => hinv _
  refine ⟨he.invFun, Y, he.measurable_invFun, hYm, fun A => ⟨fun hA => ?_, fun hA => ?_⟩, ?_, ?_⟩
  · obtain ⟨C, hC, h1⟩ := known_iff.1 hA
    obtain ⟨T, hT, h2⟩ := hM1.2.2.1.2 _ (he.measurable hC)
    exact ⟨T, hT, by filter_upwards [h1, h2] with x h3 h4 using h3.trans h4⟩
  · obtain ⟨T, hT, h1⟩ := hA
    obtain ⟨T', hT', h2⟩ := known_of_green (edgeGerm P h W) hGle hB.2 hh (ae_of_all _ fun x => ⟨W.isOpen, hWB⟩) hYm hg1 hg2 hT (germ_known hT).2
    exact ⟨T', hT', by filter_upwards [h1, h2] with x h3 h4 using h3.trans h4⟩
  · rw [hN]; exact hM1
  · rw [hN]; exact hg2

end Code

end IGBlueprint.Lib.N37_4Fin
