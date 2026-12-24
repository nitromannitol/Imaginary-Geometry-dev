import IGBlueprint.Lib.PrintedP5LineDefs
import IGBlueprint.Lib.N30_2FinProp

/-!
# The mean is a function of the record, proper window

A field in a proper window is split at a random compact set `K (R x)` which is read from a record `R x`:
a mean `M x`, harmonic off the set, plus a field with zero boundary values off the set. Suppose that any two
samples with the same record have means whose difference tends to zero at the set, in every component of the
complement. Then the mean is a function of the record.

The proof pairs two conditionally independent samples with the same record. Their centred means differ by a
harmonic function off the set which tends to zero at the set in every component, and the set is thin. The
uniqueness theorem for such pairs then shows that the two means agree almost surely, which is the read-off.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedP5

open IGBlueprint IGBlueprint.Lib

/-- **The mean is a function of the record, proper window.** If two samples with the same record have means
whose difference tends to zero at the random set in every component of its complement, then the mean is a
measurable function of the record. -/
theorem read_of_near_proper {U : Window} {m : ℂ → ℝ} (hU : Greenian U) (hUt : U ≠ ⊤)
    (hUc : IsConnected (points U)) (hm : Harmonic (points U) m)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (hP : N22_1Fin.StdAe P)
    {h M : Ω → Fld U} (hh : HasLawOn P h (gffLaw U m))
    {X : Type} [MeasurableSpace X] [StandardBorelSpace X] {R : Ω → X} (hR : AEMeasurable R P) {A : Ω → Window}
    (hM : SplitMean (Background.proper U m) P (readSigma P fun x => (R x, M x)) h A M)
    {K : X → Set ℂ} (hK : ∀ O : Window, MeasurableSet {r | K r ⊆ points O})
    (hA : ∀ᵐ x ∂P, IsCompact (K (R x)) ∧ (K (R x)).Nonempty ∧ K (R x) ⊆ points U ∧
      dimH (K (R x)) < ENNReal.ofReal (7/4 : ℝ) ∧ points (A x) = points U \ K (R x))
    {E : Set Ω} (hE : ∀ᵐ x ∂P, x ∈ E)
    (hnear : ∀ x ∈ E, ∀ y ∈ E, R x = R y → ∀ w ∈ points U \ K (R x), ∀ a > 0,
      ∃ O : Set ℂ, IsOpen O ∧ K (R x) ⊆ O ∧
        ∀ z ∈ connectedComponentIn (points U \ K (R x)) w ∩ O, |hvalue (M x - M y) z| ≤ a) :
    Recovers P R M := by
  -- The σ-algebra of the record and the mean lies in the σ-algebra of the sample space.
  have hG : readSigma P (fun x => (R x, M x)) ≤ ‹MeasurableSpace Ω› :=
    MeasurableSpace.generateFrom_le fun _ h => h.1
  have : StandardBorelSpace (Fld U) := LQGMetric.standardBorelSpace_distOn U
  have hml : LocallyIntegrableOn m (points U) :=
    (show ContinuousOn m (points U) from
      fun w hw => (hm w hw).1.continuousAt.continuousWithinAt).locallyIntegrableOn U.isOpen.measurableSet
  -- A measurable version of the field, and its centred part.
  have hg := N30_2Fin.gff_mk hU hm hh
  set h₀ := hh.1.mk h with hh₀def
  have hz₀ := ((N25_2.gff_iff hml).1 hg).2.2
  have hM' : SplitMean (Background.proper U m) P (readSigma P fun x => (R x, M x)) h₀ A M :=
    N25_1Fin.splitMean_congr hh.1.ae_eq_mk.symm hM
  have hharmA : ∀ᵐ x ∂P, HarmonicDist (M x) (points (A x)) := by
    obtain ⟨-, -, -, h4, -⟩ := hM
    exact h4
  -- A version of the centred mean measurable for the record and the mean.
  obtain ⟨Mc, hMc, hMe⟩ : ∃ Mc : Ω → Fld U, Measurable[readSigma P fun x => (R x, M x)] Mc ∧
      Mc =ᵐ[P] fun ω => M ω - regular U m :=
    N30_2ProperGermRecovery.exists_centered_mean_version (b := Background.proper U m) rfl hM'
  have hAU : ∀ᵐ x ∂P, A x ≤ U := hA.mono fun x hx => SetLike.coe_subset_coe.1 fun z hz => by
    have hz' : z ∈ points (A x) := hz
    rw [hx.2.2.2.2] at hz'
    exact hz'.1
  have hmean : ∀ φ : Test U, (fun ω => Mc ω φ) =ᵐ[P]
      condExp (readSigma P fun x => (R x, M x)) P (fun ω => (h₀ ω - regular U m) φ) :=
    N30_2ProperGermRecovery.centered_split_mean_eval (b := Background.proper U m) rfl hU.2 hm hG hAU hg hM' hMe
  -- The record is measurable for the σ-algebra of the record and the mean.
  have hR' : Measurable[readSigma P fun x => (R x, M x)] (hR.mk R) := fun B hB => N22_1Fin.mem_readSigma.2
    ⟨hR.measurable_mk hB, B ×ˢ univ, hB.prod MeasurableSet.univ, by
      filter_upwards [hR.ae_eq_mk] with x hx
      show hR.mk R x ∈ B ↔ (R x, M x) ∈ B ×ˢ univ
      rw [mem_prod, hx]
      simp only [mem_univ, and_true]⟩
  -- The samples at which every hypothesis holds.
  let good : Ω → Prop := fun x => x ∈ E ∧ hR.mk R x = R x ∧ Mc x = M x - regular U m ∧
    (IsCompact (K (R x)) ∧ (K (R x)).Nonempty ∧ K (R x) ⊆ points U ∧
      dimH (K (R x)) < ENNReal.ofReal (7/4 : ℝ) ∧ points (A x) = points U \ K (R x)) ∧
    HarmonicDist (M x) (points (A x))
  have hgood : ∀ᵐ x ∂P, good x := by
    filter_upwards [hE, hR.ae_eq_mk, hMe, hA, hharmA] with x h1 h2 h3 h4 h5 using ⟨h1, h2.symm, h3, h4, h5⟩
  have hharm : ∀ x, good x → HarmonicDist (M x) (points U \ K (R x)) := fun x hx => by
    rw [← hx.2.2.2.1.2.2.2.2]; exact hx.2.2.2.2
  -- Two samples with the same record, drawn conditionally independently.
  let H : Ω → Fld U × Fld U := fun x => (h₀ x - regular U m, Mc x)
  have hh₀ : Measurable fun x => h₀ x - regular U m := by
    simp only [sub_eq_add_neg]
    exact (N4_1.measurable_add_const (-regular U m)).comp hg.2.1
  have hHm : AEMeasurable H P := (hh₀.prodMk (hMc.mono hG le_rfl)).aemeasurable
  have hRm : AEMeasurable (hR.mk R) P := hR.measurable_mk.aemeasurable
  let qq : X × (Fld U × Fld U) → Prop := fun t => ∃ x, good x ∧ (hR.mk R x, H x) = t
  have hq : ∀ᵐ t ∂P.map (fun x => (hR.mk R x, H x)), qq t :=
    N26_1Fin.ae_push hP (hRm.prodMk hHm) (hgood.mono fun x hx => ⟨x, hx, rfl⟩)
  have hq1 : ∀ᵐ p ∂N30_2PairLaw.pairedLaw P (hR.mk R) H, qq (p.1, p.2.1) := by
    refine MeasureTheory.ae_of_ae_map
      (f := fun p : X × ((Fld U × Fld U) × (Fld U × Fld U)) => (p.1, p.2.1)) (by fun_prop) ?_
    rw [N30_2PairLaw.pairedLaw_fst hRm hHm]
    exact hq
  have hq2 : ∀ᵐ p ∂N30_2PairLaw.pairedLaw P (hR.mk R) H, qq (p.1, p.2.2) := by
    refine MeasureTheory.ae_of_ae_map
      (f := fun p : X × ((Fld U × Fld U) × (Fld U × Fld U)) => (p.1, p.2.2)) (by fun_prop) ?_
    rw [N30_2PairLaw.pairedLaw_snd hRm hHm]
    exact hq
  have hpair : ∀ᵐ p ∂N30_2PairLaw.pairedLaw P (hR.mk R) H, ∃ x₁ x₂, good x₁ ∧ good x₂ ∧ R x₁ = p.1 ∧
      R x₁ = R x₂ ∧ p.2.1.2 - p.2.2.2 = M x₁ - M x₂ := by
    filter_upwards [hq1, hq2] with p ⟨x₁, g1, e1⟩ ⟨x₂, g2, e2⟩
    have a1 : hR.mk R x₁ = p.1 := congrArg Prod.fst e1
    have a2 : hR.mk R x₂ = p.1 := congrArg Prod.fst e2
    have b1 : Mc x₁ = p.2.1.2 := congrArg (fun t => t.2.2) e1
    have b2 : Mc x₂ = p.2.2.2 := congrArg (fun t => t.2.2) e2
    refine ⟨x₁, x₂, g1, g2, g1.2.1.symm.trans a1, ?_, ?_⟩
    · rw [← g1.2.1, ← g2.2.1, a1, a2]
    · rw [← b1, ← b2, g1.2.2.1, g2.2.2.1, sub_sub_sub_cancel_right]
  have hdiff : ∀ x₁ x₂, good x₁ → good x₂ → R x₁ = R x₂ →
      HarmonicDist (M x₁ - M x₂) (points U \ K (R x₁)) := fun x₁ x₂ g1 g2 e => by
    have h2 := hharm x₂ g2
    rw [← e] at h2
    exact N30_2Fin.HD.sub (hharm x₁ g1) h2
  -- The uniqueness theorem for paired samples gives the read-off of the centred mean.
  have key := N30_2PairRecovery.recovers_mean_of_component_pair_inputs (P := P) (U := U)
    (R := hR.mk R) (h := fun x => h₀ x - regular U m) (M := Mc) (K := K)
    (q := fun p => hvalue (p.2.1.2 - p.2.2.2))
    hUc.nonempty hU.2 hz₀ hG hR' hMc hmean ?_ ?_ ?_ ?_ ?_ ?_
  · obtain ⟨-, g, hg1, hg2⟩ := key
    refine ⟨hR, fun r => g r + regular U m, (N4_1.measurable_add_const _).comp hg1, ?_⟩
    filter_upwards [hg2, hgood] with x h1 h2
    show g (R x) + regular U m = M x
    rw [← h2.2.1, h1, h2.2.2.1, sub_add_cancel]
  · filter_upwards [hpair] with p ⟨x₁, x₂, g1, g2, a1, a2, a3⟩
    rw [← a1]; exact g1.2.2.2.1.1
  · filter_upwards [hpair] with p ⟨x₁, x₂, g1, g2, a1, a2, a3⟩
    rw [← a1, a3]
    exact N30_2Fin.HD.value (N30_2Fin.isOpen_off g1.2.2.2.1.1.isClosed) sdiff_subset
      (hdiff x₁ x₂ g1 g2 a2)
  · filter_upwards [hpair] with p ⟨x₁, x₂, g1, g2, a1, a2, a3⟩ w hw a ha
    rw [← a1] at hw ⊢
    rw [a3]
    obtain ⟨O, hO, hKO, hb⟩ := hnear x₁ g1.1 x₂ g2.1 a2 w hw a ha
    exact ⟨O ∩ points U, hO.inter U.isOpen, subset_inter hKO g1.2.2.2.1.2.2.1, inter_subset_right,
      fun z hz => hb z ⟨hz.1, hz.2.1⟩⟩
  · filter_upwards [hpair] with p ⟨x₁, x₂, g1, g2, a1, a2, a3⟩ C _ _
    rw [← a1]
    exact (dimH_mono inter_subset_left).trans_lt g1.2.2.2.1.2.2.2.1
  · intro i
    exact hK ⟨interior (N30_2CountableCutoffs.fixedCutoff i).F, isOpen_interior⟩
  · intro i f _ hf
    have h0 : (fun ω => Mc ω (LQGMetric.MarkovHarm.cmTestOn f)) =ᵐ[P.restrict
        {x | K (hR.mk R x) ⊆ interior (N30_2CountableCutoffs.fixedCutoff i).F}]
        condExp (readSigma P fun x => (R x, M x)) P (fun ω => (h₀ ω - regular U m) (LQGMetric.MarkovHarm.cmTestOn f)) :=
      ae_restrict_of_ae (hmean (LQGMetric.MarkovHarm.cmTestOn f))
    refine Filter.EventuallyEq.trans h0.symm ?_
    have hS : MeasurableSet {x | K (hR.mk R x) ⊆ interior (N30_2CountableCutoffs.fixedCutoff i).F} :=
      hR.measurable_mk (hK ⟨interior (N30_2CountableCutoffs.fixedCutoff i).F, isOpen_interior⟩)
    filter_upwards [ae_restrict_mem hS, ae_restrict_of_ae hgood] with x h1 h2
    have h3 : K (R x) ⊆ interior (N30_2CountableCutoffs.fixedCutoff i).F := by
      rw [← h2.2.1]; exact h1
    have h4 : HarmonicDist (Mc x) (points U \ K (R x)) := by
      rw [h2.2.2.1]
      exact N30_2Fin.HD.sub (hharm x h2) (N30_2Fin.HD.mono (N30_2Fin.HD.regular hm) sdiff_subset)
    exact N30_2Fin.HD.lap (N30_2Fin.isOpen_off h2.2.2.2.1.1.isClosed) h4 f fun w hw =>
      ⟨f.2.2.2 hw, fun h => hf hw (interior_subset (h3 h))⟩

end IGBlueprint.PrintedP5
