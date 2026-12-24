import IGBlueprint.Lib.N78_MyeDom
import IGBlueprint.Lib.N78_MucEnd
import IGBlueprint.Lib.N78_MxdAsm
import IGBlueprint.Lib.N78_MxpCLaw
import IGBlueprint.Lib.N78_MxpBOff
import IGBlueprint.Lib.N78_MxcCum

/-!
# Node 78.1, the means: Borel sets of good data with measurable means

Taken over from the other group (team/w3, commit 627cb14e, `Lib/N78_1MeansFlow.lean`), text and names unchanged, in the name space of this prefix. (l. 2164 to 2275, 3067 to 3127). Changes: the mean of the pair is
`pairMean p Landed`; `cellCorr_integrable`, `pair_integrable` are read from `N78_Mxd.corr_int` and `N78_Mxa.pairMean_integrable`; leaves from `Leaves`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Mye

open IGBlueprint IGBlueprint.E3

open IGBlueprint.Lib.N78_Mxa

variable (H : Leaves) (p : PairParameters) (P : Measure DirectedPair)

include H in
/-- The good data, as Borel sets with jointly measurable versions of the two means, and the success outcomes are in
them. -/
theorem means_data (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (δ : Decor)
    (hm : ∀ e, Measurable (δ e)) (ht : TrueData p P δ) :
    ∃ (G : Bool → Set Held) (GP : Set (AnnularCut × DirectedPair)) (f : Bool → Held × ℂ → ℝ)
      (fP : (AnnularCut × DirectedPair) × ℂ → ℝ),
      (∀ j, MeasurableSet (G j)) ∧ MeasurableSet GP ∧ (∀ j, Measurable (f j)) ∧ Measurable fP ∧
      (∀ j, ∀ z ∈ G j, z.1 = z.2.1.outer ∧ z.2.1.marked ∧
        HeldCross z.2.1 j z.2.2 (heldCross z.2.1 j z.2.2) ∧
        z.2.2.trace ∩ z.2.1.region = inRegion z.2.1 (heldCross z.2.1 j z.2.2) ∩ z.2.1.region ∧
        heldValue p z.2.1 (heldCross z.2.1 j z.2.2) (!j) =ᵐ[volume] fun x => f j (z, x)) ∧
      (∀ w ∈ GP, w.1.marked ∧ w.1.ordered w.2 ∧ pole ∉ w.2.1.trace ∧ pole ∉ w.2.2.trace ∧
        pairMean p Landed w =ᵐ[volume] fun x => fP (w, x)) ∧
      ∀ (J : Measure DirectedPair), (J = P) → ∀ (e : Exp) (S : Source p J e) (D : ℝ),
        AEMeasurable (S.trial δ u D) S.μ → ∀ j : Bool,
          (∀ᵐ y ∂(onSuccess (S.R δ u D)).map (heldOf j), y ∈ G j ∧
            LocallyIntegrable (heldValue p y.2.1 (heldCross y.2.1 j y.2.2) (!j))) ∧
          ∀ (ρ : Measure Seen) (κ : AnnularCut × Curve → Measure Curve), MovingLaw p (S.R δ u D) j ρ κ →
            ∀ᵐ z ∂ρ, 0 < κ (z.1, z.2.2) (Tests z.1 z.2.2 (!j)) →
              (z.1.outer, z.1, z.2.1) ∈ G j ∧ heldCross z.1 j z.2.1 = z.2.2 ∧
                ∀ᵐ B ∂κ (z.1, z.2.2), (z.1, pairAt j z.2.2 B) ∈ GP := by
  obtain ⟨M, MP, hM, hMP, hMG, hMPG, HD⟩ := means_dom H p P hp hP u hu δ hm ht
  have hF := fun j => held_aemeasurable p hp j (M j) ((hMG j).mono fun z hz => ⟨hz.2.1, hz.2.2.1, hz.2.2.2.1, hz.2.2.2.2.1⟩)
  have hFP := pairMean_aemeasurable (fun _ hp M _ h => N78_Muc.pair_aemeasurable_all hp M h) H.second H.landed p hp MP hMPG
  have conull : ∀ {α : Type} [MeasurableSpace α] (μ : Measure α) (Q : α → Prop), (∀ᵐ z ∂μ, Q z) →
      ∃ G : Set α, MeasurableSet G ∧ μ Gᶜ = 0 ∧ ∀ z ∈ G, Q z := by
    intro α _ μ Q h
    refine ⟨(toMeasurable μ {z | ¬ Q z})ᶜ, (measurableSet_toMeasurable _ _).compl, ?_, fun z hz => ?_⟩
    · rw [compl_compl, measure_toMeasurable]
      exact ae_iff.1 h
    · exact not_not.1 fun hn => hz (subset_toMeasurable _ _ hn)
  have hG := fun j => conull (M j) _ ((hMG j).and (Measure.ae_ae_of_ae_prod (hF j).ae_eq_mk))
  have hGP := conull MP _ (hMPG.and (Measure.ae_ae_of_ae_prod hFP.ae_eq_mk))
  choose G hGm hG0 hGf using hG
  obtain ⟨GP, hGPm, hGP0, hGPf⟩ := hGP
  refine ⟨G, GP, fun j => (hF j).mk _, hFP.mk _, hGm, hGPm, fun j => (hF j).measurable_mk, hFP.measurable_mk,
    fun j z hz => ?_, fun w hw => ?_, fun J hJ e S D hae j => ?_⟩
  · obtain ⟨⟨h1, h2, -, -, h3, h4, -⟩, h5⟩ := hGf j z hz
    exact ⟨h1, h2, h3, h4, h5⟩
  · obtain ⟨⟨h1, h2, h3, h4⟩, h5⟩ := hGPf w hw
    exact ⟨h1, h2, h3, h4, h5⟩
  obtain ⟨hac, hmv⟩ := HD J hJ e S D hae j
  refine ⟨?_, fun ρ κ hML => ?_⟩
  · have : ∀ᵐ y ∂(onSuccess (S.R δ u D)).map (heldOf j), y ∈ G j := ae_iff.2 (hac (hG0 j))
    exact this.mono fun y hy => ⟨hy, (hGf j y hy).1.2.2.2.2.2.2⟩
  obtain ⟨h1, h2, h3⟩ := hmv ρ κ hML
  filter_upwards [h1 _ (hG0 j), h2 _ hGP0, h3] with z hz1 hz2 hz3 hpos
  exact ⟨not_not.1 (hz1 hpos), hz3 hpos, (hz2 hpos).mono fun B hB => not_not.1 hB⟩

section Moving

variable (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (δ : Decor)
  (hm : ∀ e, Measurable (δ e)) (ht : TrueData p P δ) (J : Measure DirectedPair) (hJ : J = P) (e : Exp)
  (S : Source p J e) (D : ℝ) (hae : AEMeasurable (S.trial δ u D) S.μ) (j : Bool) (ρ : Measure Seen)
  (κ : AnnularCut × Curve → Measure Curve) (hML : MovingLaw p (S.R δ u D) j ρ κ)
include H hp hP hu hm ht hJ hae hML

theorem held_integrable : ∀ᵐ z ∂ρ, 0 < κ (z.1, z.2.2) (Tests z.1 z.2.2 (!j)) →
    LocallyIntegrable (heldValue p z.1 z.2.2 (!j)) := by
  have hfin : IsFiniteMeasure (S.R δ u D) := by
    unfold Source.R
    infer_instance
  have hL := H.seen p P hp hP u hu δ hm ht J hJ e S D hae j
  have hLI := held_locallyIntegrable H p P hp hP u hu δ hm ht J hJ e S D hae j
  obtain ⟨hρ, hκ, hκm, hlaw, -⟩ := hML
  set proj : Seen → AnnularCut × Curve := fun z => (z.1, z.2.2) with hproj
  have hprojm : Measurable proj := measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  set d : Seen → ℝ≥0∞ := fun z => κ (z.1, z.2.2) (Tests z.1 z.2.2 (!j)) with hd
  set L := (onSuccess (S.R δ u D)).map (seenOf j) with hLdef
  obtain ⟨s, -, b, hb, hsb⟩ := bad_measurable p hp (!j) (ρ.map proj)
  have h1 : ∀ᵐ z ∂ρ, z.1.marked → HeldPath z.1 z.2.2 (!j) →
      (proj z ∈ b ↔ ¬ LocallyIntegrable (heldValue p z.1 z.2.2 (!j))) :=
    ae_of_ae_map hprojm.aemeasurable (hsb.mono fun w h hmk hh => (h hmk hh).1)
  have hdm : AEMeasurable d ρ := by
    have h := ((Measure.measurable_coe MeasurableSet.univ).comp_aemeasurable hκm).comp_measurable hprojm
    refine h.congr (Eventually.of_forall fun z => ?_)
    simp [hd, hproj]
  have hLρ : L = ρ.withDensity d := by
    refine Measure.ext fun A hA => ?_
    rw [hLdef, Measure.map_apply (measurable_seenOf j) hA, onSuccess,
      Measure.restrict_apply ((measurable_seenOf j) hA), withDensity_apply _ hA]
    have h := hlaw A univ hA MeasurableSet.univ
    simp only [mem_univ, and_true, univ_inter] at h
    exact h
  have h2 : ∀ᵐ z ∂L, z.1.marked ∧ HeldPath z.1 z.2.2 (!j) ∧
      (proj z ∈ b ↔ ¬ LocallyIntegrable (heldValue p z.1 z.2.2 (!j))) := by
    have h : ∀ᵐ z ∂L, z.1.marked → HeldPath z.1 z.2.2 (!j) →
        (proj z ∈ b ↔ ¬ LocallyIntegrable (heldValue p z.1 z.2.2 (!j))) :=
      (hLρ ▸ withDensity_absolutelyContinuous ρ d).ae_le h1
    filter_upwards [hL, h] with z hz hz'
    exact ⟨hz.1, hz.2.1, hz' hz.1 hz.2.1⟩
  have h3 : ∀ᵐ x ∂S.R δ u D, x.test = true → seenOf j x ∉ proj ⁻¹' b := by
    have htest : MeasurableSet {x : OuterTrial | x.test = true} := measurableSet_trial_test
    have h4 := (ae_restrict_iff' htest).1 (ae_of_ae_map (measurable_seenOf j).aemeasurable h2)
    have h5 := ae_of_ae_map hae h4
    have hmeas : MeasurableSet {x : OuterTrial | x.test = true → seenOf j x ∉ proj ⁻¹' b} := by
      have e1 : {x : OuterTrial | x.test = true → seenOf j x ∉ proj ⁻¹' b} =
          {x : OuterTrial | x.test = true}ᶜ ∪ (seenOf j ⁻¹' (proj ⁻¹' b))ᶜ := by
        ext x
        simp only [mem_setOf_eq, mem_union, mem_compl_iff, mem_preimage, imp_iff_not_or]
      rw [e1]
      exact htest.compl.union ((measurable_seenOf j) (hprojm hb)).compl
    refine (ae_map_iff hae hmeas).2 ?_
    filter_upwards [h5, hLI] with ω hω hint htst hmem
    exact (hω htst).2.2.1 hmem (hint htst)
  have h6 : ∀ᵐ z ∂L, proj z ∉ b := by
    refine (ae_map_iff (measurable_seenOf j).aemeasurable (hprojm hb).compl).2 ?_
    exact (ae_restrict_iff' measurableSet_trial_test).2 h3
  have h7 : ∀ᵐ z ∂L, LocallyIntegrable (heldValue p z.1 z.2.2 (!j)) := by
    filter_upwards [h2, h6] with z hz hz'
    exact not_not.1 fun hn => hz' (hz.2.2.2 hn)
  rw [hLρ] at h7
  exact ((ae_withDensity_iff' hdm).1 h7).mono fun z h hpos => h (pos_iff_ne_zero.1 hpos)

/-- The correction by the moving path in its chambers is locally integrable (winding of the moving path). -/
theorem cellCorr_integrable : ∀ᵐ z ∂ρ, 0 < κ (z.1, z.2.2) (Tests z.1 z.2.2 (!j)) →
    ∀ᵐ B ∂κ (z.1, z.2.2), LocallyIntegrable (cellCorr p z.1 z.2.2 (!j) B) := by
  have _ := H
  exact N78_Mxd.corr_int hp hP hu hm ht hJ hae hML N78_MxpB.chambersExist N78_MxpB.corrOff
    (fun p hp I hI A second hA => chamberWord_cum_bound p hp I hI A second hA) N78_Mud.flowSq N78_MxpB.heldTrace

theorem pair_integrable : ∀ᵐ z ∂ρ, 0 < κ (z.1, z.2.2) (Tests z.1 z.2.2 (!j)) →
    ∀ᵐ B ∂κ (z.1, z.2.2), LocallyIntegrable (pairMean p Landed (z.1, pairAt j z.2.2 B)) :=
  pairMean_integrable hp hP hu hm ht hJ S D hae j hML H.symm H.matched
    (held_integrable H p P hp hP u hu δ hm ht J hJ e S D hae j ρ κ hML)
    (cellCorr_integrable H p P hp hP u hu δ hm ht J hJ e S D hae j ρ κ hML)

end Moving

include H in
theorem means_sets (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (δ : Decor)
    (hm : ∀ e, Measurable (δ e)) (ht : TrueData p P δ) :
    ∃ (G : Bool → Set Held) (GP : Set (AnnularCut × DirectedPair)),
      (∀ j, MeasurableSet (G j)) ∧ MeasurableSet GP ∧
      (∀ j, ∀ z ∈ G j, z.1 = z.2.1.outer ∧ z.2.1.marked ∧
        HeldCross z.2.1 j z.2.2 (heldCross z.2.1 j z.2.2) ∧
        z.2.2.trace ∩ z.2.1.region = inRegion z.2.1 (heldCross z.2.1 j z.2.2) ∩ z.2.1.region) ∧
      (∀ w ∈ GP, w.1.marked ∧ w.1.ordered w.2 ∧ pole ∉ w.2.1.trace ∧ pole ∉ w.2.2.trace) ∧
      (∀ j, Measurable fun z => regular ⊤ (meanHeld p G j z)) ∧
      Measurable (fun w => regular ⊤ (meanPair p GP w)) ∧
      (∀ φ : PlaneTest, Measurable fun z => greenCov (heldDomain z) φ φ) ∧
      (∀ φ : PlaneTest, Measurable fun w => greenCov (if w ∈ GP then pairDomain w else ∅) φ φ) ∧
      ∀ (J : Measure DirectedPair), (J = P) → ∀ (e : Exp) (S : Source p J e) (D : ℝ),
        AEMeasurable (S.trial δ u D) S.μ → ∀ j : Bool,
          (∀ᵐ y ∂(onSuccess (S.R δ u D)).map (heldOf j), y ∈ G j) ∧
          ∀ (ρ : Measure Seen) (κ : AnnularCut × Curve → Measure Curve), MovingLaw p (S.R δ u D) j ρ κ →
            ∀ᵐ z ∂ρ, 0 < κ (z.1, z.2.2) (Tests z.1 z.2.2 (!j)) →
              (z.1.outer, z.1, z.2.1) ∈ G j ∧ heldCross z.1 j z.2.1 = z.2.2 ∧
                ∀ᵐ B ∂κ (z.1, z.2.2), (z.1, pairAt j z.2.2 B) ∈ GP := by
  obtain ⟨G, GP, f, fP, hGm, hGPm, hf, hfP, hG, hGP, HD⟩ := means_data H p P hp hP u hu δ hm ht
  obtain ⟨Pt, hPt, hPv⟩ := cutPoint_measurable
  set G' : Bool → Set Held := fun j => G j ∩ {z | LocallyIntegrable (fun x => f j (z, x))} with hG'
  set GP' : Set (AnnularCut × DirectedPair) := GP ∩ {w | LocallyIntegrable (fun x => fP (w, x))} with hGP'
  have hG'm : ∀ j, MeasurableSet (G' j) := fun j => (hGm j).inter (measurableSet_locallyIntegrable _ (hf j))
  have hGP'm : MeasurableSet GP' := hGPm.inter (measurableSet_locallyIntegrable _ hfP)
  have congr : ∀ (g g' : ℂ → ℝ), g =ᵐ[volume] g' → LocallyIntegrable g → LocallyIntegrable g' := by
    intro g g' h hg x
    obtain ⟨s, hs, hi⟩ := hg x
    exact ⟨s, hs, hi.congr_fun_ae (ae_restrict_of_ae h)⟩
  refine ⟨G', GP', hG'm, hGP'm, fun j z hz => ?_, fun w hw => ?_, fun j => ?_, ?_,
    measurable_greenCov_heldDomain, fun φ => ?_, fun J hJ e S D hae j => ?_⟩
  · obtain ⟨h1, h2, h3, h4, -⟩ := hG j z hz.1
    exact ⟨h1, h2, h3, h4⟩
  · obtain ⟨h1, h2, h3, h4, -⟩ := hGP w hw.1
    exact ⟨h1, h2, h3, h4⟩
  · refine measurable_regular (f j) (hf j) (meanHeld p G' j) (G' j) (hG'm j) (fun z hz => ?_) (fun z hz => ?_)
      fun z hz => if_neg hz
    · rw [show meanHeld p G' j z = heldValue p z.2.1 (heldCross z.2.1 j z.2.2) (!j) from if_pos hz]
      exact (hG j z hz.1).2.2.2.2
    · rw [show meanHeld p G' j z = heldValue p z.2.1 (heldCross z.2.1 j z.2.2) (!j) from if_pos hz]
      exact congr _ _ (hG j z hz.1).2.2.2.2.symm hz.2
  · refine measurable_regular fP hfP (meanPair p GP') GP' hGP'm (fun w hw => ?_) (fun w hw => ?_)
      fun w hw => if_neg hw
    · rw [show meanPair p GP' w = pairMean p Landed w from if_pos hw]
      exact (hGP w hw.1).2.2.2.2
    · rw [show meanPair p GP' w = pairMean p Landed w from if_pos hw]
      exact congr _ _ (hGP w hw.1).2.2.2.2.symm hw.2
  · refine measurable_greenCov_pairDomain hGP'm (fun w hw => ?_) Pt hPt hPv φ
    obtain ⟨h1, h2, h3, h4, -⟩ := hGP w hw.1
    exact ⟨h1, h2, h3, h4⟩
  obtain ⟨ha, hb⟩ := HD J hJ e S D hae j
  refine ⟨ha.mono fun y hy => ⟨hy.1, congr _ _ (hG j y hy.1).2.2.2.2 hy.2⟩, fun ρ κ hML => ?_⟩
  filter_upwards [hb ρ κ hML, held_integrable H p P hp hP u hu δ hm ht J hJ e S D hae j ρ κ hML,
    pair_integrable H p P hp hP u hu δ hm ht J hJ e S D hae j ρ κ hML] with z hz hint hint' hpos
  obtain ⟨hzG, hzA, hzP⟩ := hz hpos
  refine ⟨⟨hzG, congr _ _ (hG j _ hzG).2.2.2.2 ?_⟩, hzA, ?_⟩
  · change LocallyIntegrable (heldValue p z.1 (heldCross z.1 j z.2.1) (!j))
    rw [hzA]
    exact hint hpos
  · filter_upwards [hzP, hint' hpos] with B hB h
    exact ⟨hB, congr _ _ (hGP _ hB).2.2.2.2 h⟩

end IGBlueprint.Lib.N78_Mye
