import IGBlueprint.Lib.N33_2_WeakHarmonic
import IGBlueprint.Lib.N33_2_Survivor

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

/-! Node 33.2, task 17: the decomposition conditional on the stopped past and the mean. -/

namespace IGBlueprint.Lib.N33_2

theorem MarkedSplit {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (U : Window) (m : ℂ → ℝ) (h : Ω → Fld U) (G : MeasurableSpace Ω) (W : Ω → Window)
    (hG : G ≤ mΩ) (hw : ∀ᵐ x ∂P, W x ≤ U) (hr : letI := mΩ; Recorded P G W)
    (hu : Greenian U) (hm : Harmonic (points U) m) (hh : letI := mΩ; GFF P h m)
    (ht : letI := mΩ; ProjectionTest P G h m (points ∘ W)) :
    ∃ M : Ω → Fld U, letI := mΩ; SplitMean (.proper U m) P (G ⊔ (letI := mΩ; readSigma P M)) h W M := by
  letI : MeasurableSpace Ω := mΩ
  have hhm : Measurable h := hh.2.1
  obtain ⟨B, hg, hb, hc⟩ := TailGaussian P U m h G W hG hw hr hu hm hh ht
  letI : MeasurableSpace Ω := mΩ
  obtain ⟨M, hM, hmn⟩ := MeanReader P U m h G W hG hw hr hu hh B hg hb hc
  have hharm := WeakHarmonic P U m h G W hG hw hr hu hm hh ht B hg hb hc M hM hmn
  have hMm : Measurable M := hM.mono hb le_rfl
  obtain ⟨d, v, r, -, hrm, -, hlim⟩ := Cores P U m h G W hG hw hr hu
  refine ⟨M, ?_⟩
  have hRS : (letI := mΩ; readSigma P M) ≤ mΩ :=
    MeasurableSpace.generateFrom_le fun _ hA => hA.1
  obtain ⟨D, hDdef⟩ : ∃ D : MeasurableSpace Ω,
      D = G ⊔ (letI := mΩ; readSigma P M) := ⟨_, rfl⟩
  letI : MeasurableSpace Ω := mΩ
  change SplitMean (.proper U m) P (G ⊔ (letI := mΩ; readSigma P M)) h W M
  rw [← show (D : MeasurableSpace Ω) = G ⊔ (letI := mΩ; readSigma P M) from hDdef]
  have hD : (D : MeasurableSpace Ω) ≤ mΩ := by
    rw [show (D : MeasurableSpace Ω) = _ from hDdef]; exact sup_le hG hRS
  have hGD : G ≤ (D : MeasurableSpace Ω) := by
    rw [show (D : MeasurableSpace Ω) = _ from hDdef]; exact le_sup_left
  have hRD : (letI := mΩ; readSigma P M) ≤ (D : MeasurableSpace Ω) := by
    rw [show (D : MeasurableSpace Ω) = _ from hDdef]; exact le_sup_right
  -- every set of `D` is almost surely a set of `B`
  have hDB : ∀ s : Set Ω, MeasurableSet[D] s → MeasurableSet[mΩ] s ∧ Known P B s := by
    intro s hs
    let C : MeasurableSpace Ω :=
      { MeasurableSet' := fun A => MeasurableSet[mΩ] A ∧ Known P B A
        measurableSet_empty := ⟨MeasurableSet.empty, ∅, @MeasurableSet.empty Ω B, .of_forall fun _ => Iff.rfl⟩
        measurableSet_compl := fun A hA => by
          obtain ⟨E, hE, hae⟩ := hA.2
          exact ⟨hA.1.compl, Eᶜ, hE.compl, hae.mono fun x hx => not_congr hx⟩
        measurableSet_iUnion := fun A hA => ⟨MeasurableSet.iUnion fun i => (hA i).1,
          known_iUnion fun i => (hA i).2⟩ }
    letI : MeasurableSpace Ω := mΩ
    have h1 : G ≤ (C : MeasurableSpace Ω) := fun A hA =>
      ⟨hG _ hA, A, hg _ hA, .of_forall fun _ => Iff.rfl⟩
    have h2 : (letI := mΩ; readSigma P M) ≤ (C : MeasurableSpace Ω) := by
      refine MeasurableSpace.generateFrom_le fun A hA => ?_
      obtain ⟨E, hE, hae⟩ := hA.2
      obtain ⟨T, hT, rfl⟩ := hE
      exact ⟨hA.1, M ⁻¹' T, hM hT, hae⟩
    have h3 : (D : MeasurableSpace Ω) ≤ C := by
      rw [show (D : MeasurableSpace Ω) = _ from hDdef]; exact sup_le h1 h2
    exact h3 s hs
  have hrec : Recorded P D W := by
    refine ⟨hr.1, fun S hS => ?_⟩
    obtain ⟨E, hE, hae⟩ := hr.2 S hS
    exact ⟨E, hGD _ hE, hae⟩
  have hMrec : Recorded P D M := by
    refine ⟨hMm.aemeasurable, fun S hS => ⟨M ⁻¹' S, hRD _ ?_, .of_forall fun _ => Iff.rfl⟩⟩
    exact MeasurableSpace.measurableSet_generateFrom
      ⟨hMm hS, M ⁻¹' S, ⟨S, hS, rfl⟩, .of_forall fun _ => Iff.rfl⟩
  refine ⟨hrec, hMm.aemeasurable, hMrec, hharm, aemeasurable_const, fun S _ => ?_, fun φ => ?_⟩
  · by_cases h0 : (0 : Fld U) ∈ S
    · exact ⟨univ, MeasurableSet.univ, .of_forall fun _ => iff_of_true h0 (mem_univ _)⟩
    · exact ⟨∅, @MeasurableSet.empty Ω D, .of_forall fun _ => iff_of_false h0 (notMem_empty _)⟩
  -- the Green variance has a `G`-measurable version
  set g : Ω → ℝ := fun x => greenCov (points (W x)) φ φ with hgdef
  set gt : Ω → ℝ := fun x => limUnder atTop (fun n : ℕ => ∑ i, (against (v (r n x) i) φ)^2) with hgt
  have hgtm : Measurable[G] gt := by
    have h1 : ∀ n : ℕ, StronglyMeasurable[G] fun x => ∑ i, (against (v (r n x) i) φ)^2 := fun n => by
      have : Measurable[G] ((fun k : ℕ => ∑ i, (against (v k i) φ)^2) ∘ r n) :=
        (measurable_from_nat (f := fun k : ℕ => ∑ i, (against (v k i) φ)^2)).comp (hrm n)
      exact this.stronglyMeasurable
    letI : MeasurableSpace Ω := G
    exact (StronglyMeasurable.limUnder (l := atTop)
      (f := fun (n : ℕ) x => ∑ i, (against (v (r n x) i) φ)^2) h1).measurable
  have hgae : gt =ᵐ[P] g := by
    filter_upwards [hlim φ] with x hx
    exact hx.limUnder_eq
  have hg0 : ∀ᵐ x ∂P, 0 ≤ gt x := by
    filter_upwards [hlim φ, hgae] with x hx hx'
    rw [hx']
    exact ge_of_tendsto' hx fun n => Finset.sum_nonneg fun i _ => sq_nonneg _
  set R : Ω → ℂ := fun x => charGaussian 0 (gt x) with hR
  have hRm : Measurable[G] R := by
    have : Continuous fun s : ℝ => charGaussian 0 s := by
      unfold charGaussian
      fun_prop
    exact this.measurable.comp hgtm
  have hRi : Integrable R P :=
    Integrable.of_bound (hRm.mono hG le_rfl).aestronglyMeasurable 1
      (hg0.mono fun x hx => norm_charGaussian_le 0 hx)
  have hhφ : Measurable fun x => h x φ := (N25_2.measurable_eval φ).comp hhm
  have hMφ : Measurable fun x => M x φ := (N25_2.measurable_eval φ).comp hMm
  set Y : Ω → ℂ := fun x => cis ((h x - M x) φ) with hY
  have hYm : Measurable Y := continuous_cis.measurable.comp (hhφ.sub hMφ)
  have hYi : Integrable Y P :=
    Integrable.of_bound hYm.aestronglyMeasurable 1 (.of_forall fun x => (norm_cis _).le)
  have hXi : Integrable (fun x => cis (h x φ)) P :=
    Integrable.of_bound (continuous_cis.measurable.comp hhφ).aestronglyMeasurable 1
      (.of_forall fun x => (norm_cis _).le)
  have hZ : StronglyMeasurable[B] fun x => cis (-(M x φ)) := by
    have : Measurable[B] fun x => M x φ := (N25_2.measurable_eval φ).comp hM
    exact (continuous_cis.measurable.comp this.neg).stronglyMeasurable
  have hsplit : ∀ x, Y x = cis (-(M x φ)) * cis (h x φ) := by
    intro x
    change cis (h x φ - M x φ) = _
    unfold cis
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hBY : P[Y|B] =ᵐ[P] R := by
    have e : Y = (fun x => cis (-(M x φ))) * fun x => cis (h x φ) := funext hsplit
    have hYi' : Integrable ((fun x => cis (-(M x φ))) * fun x => cis (h x φ)) P := e ▸ hYi
    have h1 : P[(fun x => cis (-(M x φ))) * (fun x => cis (h x φ))|B] =ᵐ[P]
        (fun x => cis (-(M x φ))) * P[fun x => cis (h x φ)|B] :=
      condExp_bilin_of_stronglyMeasurable_left (μ := P) (B := ContinuousLinearMap.mul ℝ ℂ)
        hZ hYi' hXi
    rw [← e] at h1
    filter_upwards [h1, hc φ, hmn φ, hgae] with x h2 h3 h4 h5
    rw [h2, Pi.mul_apply, h3, ← h4]
    change cis (-(M x φ)) * charGaussian (M x φ) (g x) = charGaussian 0 (gt x)
    rw [h5, charGaussian_eq_cis_mul (M x φ), ← mul_assoc]
    have : cis (-(M x φ)) * cis (M x φ) = 1 := by
      unfold cis
      rw [← Complex.exp_add]
      push_cast
      rw [neg_mul, neg_add_cancel, Complex.exp_zero]
    rw [this, one_mul]
  have hDY : R =ᵐ[P] P[Y|D] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq hD hYi (fun s _ _ => hRi.integrableOn)
      (fun s hs _ => ?_) (hRm.mono hGD le_rfl).aestronglyMeasurable
    obtain ⟨hsm, t, htB, hae⟩ := hDB s hs
    have hst : s =ᵐ[P] t := eventuallyEq_set.2 hae
    rw [setIntegral_congr_set hst, setIntegral_congr_set hst, ← setIntegral_condExp hb hYi htB]
    exact setIntegral_congr_ae (hb _ htB) (hBY.mono fun x hx _ => hx.symm)
  filter_upwards [hDY, hgae] with x h1 h2
  change (P[Y|D]) x = charGaussian 0 (g x)
  rw [← h1]
  change charGaussian 0 (gt x) = _
  rw [h2]

end IGBlueprint.Lib.N33_2
