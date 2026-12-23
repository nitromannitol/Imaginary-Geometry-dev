import IGBlueprint.Lib.N79_1DkrBas
import IGBlueprint.Lib.GaLines79
import IGBlueprint.Lib.N79_1CrossMeas
import IGBlueprint.Lib.N79_1CrossSets
import IGBlueprint.Lib.N79_1DkfCrs
import IGBlueprint.Lib.N80_4MapAnalytic
import IGBlueprint.Lib.N80_5FinGan
import IGBlueprint.Lib.N80_5FinGrwNul
import IGBlueprint.Lib.N80_5FinJnDrf2
import IGBlueprint.Lib.Steps79
import IGBlueprint.Lib.N79_1Dkr03
import IGBlueprint.Lib.N79_1Dkr05
import IGBlueprint.Lib.N79_1Dkr09
import IGBlueprint.Lib.N79_1Dkr10
import IGBlueprint.Lib.N79_1Dkr16
import IGBlueprint.Lib.N79_1Dkr17
import IGBlueprint.Lib.N79_1Dkr18
import IGBlueprint.Lib.N79_1Dkr27
import IGBlueprint.Lib.N79_1Dkr29

/-! Taken over from the other group: `roots/79.1/Line1CutRef.lean`, branch `team/x2`, commit d5767ffc, text and names unchanged, from lines 34541 to 34765. What stands in our tree is imported and not repeated; `set_option maxHeartbeats` is left out. -/

/-! ### from Line1.lean -/
section

section Part_P36_cutWordMeas

/-! ## The reference word of a cut -/
section File_CutWord
set_option autoImplicit false

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace Metric IGBlueprint.Lib.CurveBorel
open scoped NNReal ENNReal Real Classical
attribute [local instance] IGBlueprint.Lib.N79_1Cross.sph_borel IGBlueprint.Lib.CurveBorel.sphMetric
  IGBlueprint.Lib.CurveBorel.sph_secondCountable

/-! ### new words -/
namespace IGBlueprint.CutRoute
open IGBlueprint IGBlueprint.QLines

/-- The reference word of a marked cut is a measurable function of the cut. -/
theorem word_measurable (p : PairParameters) : ∃ W : AnnularCut → CircleWord, Measurable W ∧
    ∀ J : AnnularCut, J.marked → refWord p J = W J := by
  obtain ⟨G, hG, hGe⟩ := stubMap_read
  have h1 : Measurable (fun I : AnnularCut => (I.outer, I.stub, I.time, I.modulus, I.driver, I.force)) :=
    comap_measurable _
  have hmod : Measurable fun J : AnnularCut => J.modulus := h1.snd.snd.snd.fst
  have hdrv : Measurable fun J : AnnularCut => J.driver := h1.snd.snd.snd.snd.fst
  have hfrc : Measurable fun J : AnnularCut => J.force := h1.snd.snd.snd.snd.snd
  set c : AnnularCut → ℝ := fun J => min J.modulus 1 with hc
  have hcm : Measurable c := hmod.min measurable_const
  set tipSeq : ℕ → AnnularCut → ℂ := fun n J => ((c J / (n + 2) : ℝ) : ℂ) + (J.driver : ℂ) * Complex.I with htip
  set frcSeq : ℕ → AnnularCut → ℂ := fun n J => ((c J / (n + 2) : ℝ) : ℂ) + (J.force : ℂ) * Complex.I with hfrcq
  have hseq : ∀ (n : ℕ) (y : AnnularCut → ℝ), Measurable y →
      Measurable fun J : AnnularCut => ((c J / (n + 2) : ℝ) : ℂ) + (y J : ℂ) * Complex.I := fun n y hy =>
    (Complex.measurable_ofReal.comp (hcm.div_const _)).add ((Complex.measurable_ofReal.comp hy).mul_const _)
  have htm : ∀ n, Measurable (tipSeq n) := fun n => hseq n _ hdrv
  have hfm : ∀ n, Measurable (frcSeq n) := fun n => hseq n _ hfrc
  -- the tip
  set T : AnnularCut → ℂ := fun J => limUnder atTop fun n => G (J, tipSeq n J) with hT
  have hTm : Measurable T := StronglyMeasurable.measurable (StronglyMeasurable.limUnder fun n =>
    (hG.comp (measurable_id.prodMk (htm n))).stronglyMeasurable)
  set W1 : AnnularCut → ℝ := fun J => if Complex.arg (T J) < π then Complex.arg (T J) else -π with hW1
  have hargT : Measurable fun J => Complex.arg (T J) := Complex.measurable_arg.comp hTm
  have hW1m : Measurable W1 := Measurable.ite (measurableSet_lt hargT measurable_const) hargT measurable_const
  -- the force point
  set D : AnnularCut → ℂ → ℂ → ℝ := fun J a b => turnAlong (fun w => G (J, w)) a b with hDdef
  set C : AnnularCut → Prop := fun J => ∀ k : ℕ, ∃ m : ℕ, ∀ i j : ℕ, denseSeq ℂ i ∈ J.openStrip →
    denseSeq ℂ j ∈ J.openStrip → ‖denseSeq ℂ i - (J.force : ℂ) * Complex.I‖ < 1 / (m + 1) →
    ‖denseSeq ℂ j - (J.force : ℂ) * Complex.I‖ < 1 / (m + 1) →
    |D J (denseSeq ℂ i) (denseSeq ℂ j)| ≤ 1 / (k + 1) with hC
  have hCm : MeasurableSet {J | C J} := by
    have hmem : ∀ i : ℕ, MeasurableSet {J : AnnularCut | denseSeq ℂ i ∈ J.openStrip} := by
      intro i
      show MeasurableSet {J : AnnularCut | (denseSeq ℂ i).re ∈ Ioo 0 J.modulus}
      by_cases h : 0 < (denseSeq ℂ i).re
      · have : {J : AnnularCut | (denseSeq ℂ i).re ∈ Ioo 0 J.modulus} = {J | (denseSeq ℂ i).re < J.modulus} := by
          ext J
          exact ⟨fun hJ => hJ.2, fun hJ => ⟨h, hJ⟩⟩
        rw [this]
        exact measurableSet_lt measurable_const hmod
      · have : {J : AnnularCut | (denseSeq ℂ i).re ∈ Ioo 0 J.modulus} = ∅ := by
          ext J
          exact ⟨fun hJ => (h hJ.1).elim, fun hJ => hJ.elim⟩
        rw [this]
        exact MeasurableSet.empty
    have hnear : ∀ i m : ℕ, MeasurableSet {J : AnnularCut | ‖denseSeq ℂ i - (J.force : ℂ) * Complex.I‖ <
        1 / ((m : ℝ) + 1)} := fun i m => measurableSet_lt
      ((measurable_const.sub ((Complex.measurable_ofReal.comp hfrc).mul_const _)).norm) measurable_const
    have hsmall : ∀ i j k : ℕ, MeasurableSet {J : AnnularCut | |D J (denseSeq ℂ i) (denseSeq ℂ j)| ≤
        1 / ((k : ℝ) + 1)} := by
      intro i j k
      have hDm : Measurable fun J => D J (denseSeq ℂ i) (denseSeq ℂ j) :=
        measurable_turnAlong hG measurable_const measurable_const
      exact measurableSet_le (continuous_abs.measurable.comp hDm) measurable_const
    have : {J | C J} = ⋂ k : ℕ, ⋃ m : ℕ, ⋂ i : ℕ, ⋂ j : ℕ,
        ({J : AnnularCut | denseSeq ℂ i ∈ J.openStrip}ᶜ ∪ {J : AnnularCut | denseSeq ℂ j ∈ J.openStrip}ᶜ ∪
          {J : AnnularCut | ‖denseSeq ℂ i - (J.force : ℂ) * Complex.I‖ < 1 / ((m : ℝ) + 1)}ᶜ ∪
          {J : AnnularCut | ‖denseSeq ℂ j - (J.force : ℂ) * Complex.I‖ < 1 / ((m : ℝ) + 1)}ᶜ ∪
          {J : AnnularCut | |D J (denseSeq ℂ i) (denseSeq ℂ j)| ≤ 1 / ((k : ℝ) + 1)}) := by
      ext J
      simp only [hC, mem_setOf_eq, mem_iInter, mem_iUnion, mem_union, mem_compl_iff]
      refine forall_congr' fun k => exists_congr fun m => forall_congr' fun i => forall_congr' fun j => ?_
      tauto
    rw [this]
    exact MeasurableSet.iInter fun k => MeasurableSet.iUnion fun m => MeasurableSet.iInter fun i =>
      MeasurableSet.iInter fun j => ((((hmem i).compl.union (hmem j).compl).union (hnear i m).compl).union
        (hnear j m).compl).union (hsmall i j k)
  set c₀ : ℝ := Classical.epsilon (fun _ : ℝ => False) with hc₀
  set b : AnnularCut → ℝ := fun J => if C J then
    W1 J + limUnder atTop (fun n => D J (tipSeq n J) (tipSeq 0 J)) +
      limUnder atTop (fun n => D J (tipSeq 0 J) (frcSeq n J)) else c₀ with hb
  have hbm : Measurable b := by
    refine Measurable.ite hCm ((hW1m.add ?_).add ?_) measurable_const
    · exact StronglyMeasurable.measurable (StronglyMeasurable.limUnder fun n =>
        (measurable_turnAlong hG (htm n) (htm 0)).stronglyMeasurable)
    · exact StronglyMeasurable.measurable (StronglyMeasurable.limUnder fun n =>
        (measurable_turnAlong hG (htm 0) (hfm n)).stronglyMeasurable)
  refine ⟨fun J => CircleWord.reciprocal (W1 J) (b J) p.ρ,
    (IGBlueprint.Lib.N21_3.measurable_reciprocal p.ρ).comp (hW1m.prodMk hbm), fun J hJ => ?_⟩
  obtain ⟨hval, hcont, hne, htl⟩ := hGe J hJ
  have hs : 0 < J.modulus := hJ.2.2.2.1
  have hcpos : 0 < c J := lt_min hs one_pos
  have hSo : IsOpen J.openStrip := isOpen_Ioo.preimage Complex.continuous_re
  have hSc : Convex ℝ J.openStrip := (convex_Ioo 0 J.modulus).linear_preimage Complex.reLm
  have hmemseq : ∀ (n : ℕ) (y : ℝ), ((c J / (n + 2) : ℝ) : ℂ) + (y : ℂ) * Complex.I ∈ J.openStrip := by
    intro n y
    show (((c J / (n + 2) : ℝ) : ℂ) + (y : ℂ) * Complex.I).re ∈ Ioo 0 J.modulus
    have hre : (((c J / (n + 2) : ℝ) : ℂ) + (y : ℂ) * Complex.I).re = c J / (n + 2) := by
      rw [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
        Complex.I_im]
      ring
    rw [hre]
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    refine ⟨by positivity, ?_⟩
    have h2 : c J / (n + 2) < c J := div_lt_self hcpos (by linarith)
    exact h2.trans_le (min_le_left _ _)
  have hlim : ∀ y : ℝ, Tendsto (fun n : ℕ => ((c J / (n + 2) : ℝ) : ℂ) + (y : ℂ) * Complex.I) atTop
      (𝓝[J.openStrip] ((y : ℂ) * Complex.I)) := by
    intro y
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => hmemseq n y⟩
    have h2 : Tendsto (fun n : ℕ => c J / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      (tendsto_const_nhds (x := c J)).div_atTop
        (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    have h3 := ((Complex.continuous_ofReal.tendsto 0).comp h2).add_const ((y : ℂ) * Complex.I)
    rwa [Complex.ofReal_zero, zero_add] at h3
  have hTJ : T J = cis ((refRay J).w J.time) := by
    have h2 : Tendsto (fun n => G (J, tipSeq n J)) atTop (𝓝 (cis ((refRay J).w J.time))) :=
      (htl.comp (hlim J.driver)).congr fun n => hval _ (hmemseq n J.driver)
    exact h2.limUnder_eq
  have hW1J : W1 J = (refRay J).w J.time := by
    set θ : ℝ := Complex.arg (cis ((refRay J).U J.time)) with hθ
    have hθm : θ ∈ Ioc (-π) π := Complex.arg_mem_Ioc _
    have hw : (refRay J).w J.time = -θ := rfl
    have hTθ : T J = cis (-θ) := by rw [hTJ, hw]
    show (if Complex.arg (T J) < π then Complex.arg (T J) else -π) = (refRay J).w J.time
    rw [hw, hTθ]
    by_cases h : θ = π
    · have h2 : cis (-θ) = -1 := by
        rw [h]
        unfold cis
        rw [show (((-π : ℝ)) : ℂ) * Complex.I = -((π : ℂ) * Complex.I) by push_cast; ring, Complex.exp_neg,
          Complex.exp_pi_mul_I]
        norm_num
      rw [h2, Complex.arg_neg_one, if_neg (lt_irrefl π), h]
    · have h2 : Complex.arg (cis (-θ)) = -θ := by
        unfold cis
        rw [Complex.arg_exp_mul_I, toIocMod_eq_self]
        refine ⟨?_, ?_⟩
        · have := lt_of_le_of_ne hθm.2 h
          linarith
        · have := hθm.1
          linarith [Real.pi_pos]
      rw [h2, if_pos]
      have := hθm.1
      linarith
  -- the continuous argument
  have hex : ∃ a : ℂ → ℝ, ContinuousOn a J.openStrip ∧ (∀ w ∈ J.openStrip, ArgOf (a w) (stubMap J w)) ∧
      Tendsto a (𝓝[J.openStrip] ((J.driver : ℂ) * Complex.I)) (𝓝 ((refRay J).w J.time)) :=
    exists_argument hcont hs hne _ _ htl
  have href : ContinuousOn (refArg J) J.openStrip ∧ (∀ w ∈ J.openStrip, ArgOf (refArg J w) (stubMap J w)) ∧
      Tendsto (refArg J) (𝓝[J.openStrip] ((J.driver : ℂ) * Complex.I)) (𝓝 ((refRay J).w J.time)) :=
    Classical.epsilon_spec hex
  obtain ⟨hac, haa, hat⟩ := href
  set a := refArg J with ha
  have hturn : ∀ x ∈ J.openStrip, ∀ y ∈ J.openStrip, D J x y = a y - a x := by
    intro x hx y hy
    refine turnAlong_eq hSc hac (fun w hw => ?_) hx hy
    rw [← hval w hw]
    exact haa w hw
  have hpcl : (J.force : ℂ) * Complex.I ∈ closure J.openStrip :=
    mem_closure_of_tendsto ((hlim J.force).mono_right nhdsWithin_le_nhds) (Eventually.of_forall fun n => hmemseq n J.force)
  have hCiff : C J ↔ ∃ L, Tendsto a (𝓝[J.openStrip] ((J.force : ℂ) * Complex.I)) (𝓝 L) := by
    rw [exists_limit_iff hSo hac hpcl]
    refine forall_congr' fun k => exists_congr fun m => forall_congr' fun i => forall_congr' fun j => ?_
    refine forall_congr' fun hi => forall_congr' fun hj => ?_
    rw [hturn _ hi _ hj]
  have hbJ : b J = refForce J := by
    by_cases hCJ : C J
    · obtain ⟨L, hL⟩ := hCiff.1 hCJ
      have hne' : (𝓝[J.openStrip] ((J.force : ℂ) * Complex.I)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hpcl
      have hF : refForce J = L := hL.limUnder_eq
      have h0 : tipSeq 0 J ∈ J.openStrip := hmemseq 0 J.driver
      have h2 : Tendsto (fun n => D J (tipSeq n J) (tipSeq 0 J)) atTop
          (𝓝 (a (tipSeq 0 J) - (refRay J).w J.time)) :=
        (tendsto_const_nhds.sub (hat.comp (hlim J.driver))).congr fun n =>
          (hturn _ (hmemseq n J.driver) _ h0).symm
      have h3 : Tendsto (fun n => D J (tipSeq 0 J) (frcSeq n J)) atTop (𝓝 (L - a (tipSeq 0 J))) :=
        ((hL.comp (hlim J.force)).sub tendsto_const_nhds).congr fun n =>
          (hturn _ h0 _ (hmemseq n J.force)).symm
      show (if C J then _ else c₀) = refForce J
      rw [if_pos hCJ, h2.limUnder_eq, h3.limUnder_eq, hW1J, hF]
      ring
    · show (if C J then _ else c₀) = refForce J
      rw [if_neg hCJ]
      have hfalse : (fun x : ℝ => map a (𝓝[J.openStrip] ((J.force : ℂ) * Complex.I)) ≤ 𝓝 x) = fun _ => False := by
        funext x
        exact propext ⟨fun h => hCJ (hCiff.2 ⟨x, h⟩), False.elim⟩
      show Classical.epsilon (fun _ : ℝ => False) =
        Classical.epsilon (fun x : ℝ => map a (𝓝[J.openStrip] ((J.force : ℂ) * Complex.I)) ≤ 𝓝 x)
      rw [hfalse]
  show CircleWord.reciprocal ((refRay J).w J.time) (refForce J) p.ρ = CircleWord.reciprocal (W1 J) (b J) p.ρ
  rw [hW1J, hbJ]

theorem cutWordMeas (p : PairParameters) (hp : p.good) : CutWordMeas p := by
  intro I _ _ s _ τ _
  obtain ⟨W, hW, h⟩ := word_measurable p
  refine ⟨W, hW, Eventually.of_forall fun r J hJ _ => ⟨0, ?_⟩⟩
  obtain ⟨A, -, -, hm, -⟩ := hJ
  rw [h J hm]
  simp [shiftWord]

end IGBlueprint.CutRoute

end

end File_CutWord

end Part_P36_cutWordMeas

open IGBlueprint in
/-- The first line of 79.1: what is left is `linesGiven`, `CutRef` and `RefFollowsS`. -/
theorem IGBlueprint.Cut79.remainderFull_one (p : PairParameters) (hp : p.good)
    (hL : ∀ J : AnnularCut, J.marked → J.separated → J.linesGiven p)
    (hcr : IGBlueprint.RefRoot.CutRef p) (hrf : IGBlueprint.RefRoot.RefFollowsS p) :
    IGBlueprint.Root79Transport.RemainderFull p false := by
  have hGA : IGBlueprint.CutRoute.GrowthAnalytic := IGBlueprint.Piece.growthAnalytic IGBlueprint.PieceRay.rayAnalytic
  have hGA2 : IGBlueprint.QMeas.GrowthAnalytic := IGBlueprint.Piece.growthAnalytic IGBlueprint.PieceRay.rayAnalytic
  have hstop : IGBlueprint.CutRoute.CutStop p := IGBlueprint.CutRoute.cutStop_of_ref_reach p hp
    (fun I hI hs ht => IGBlueprint.QLines.ref_ordered p I hp hI hs ht)
    (fun I hI hs ht x hx => IGBlueprint.QLines.ref_line p I hp hI hs ht x hx)
    (fun I hI hs => IGBlueprint.CutRoute.reachAll_marked I hI hs) hGA
  have hj : IGBlueprint.CutRoute.CutJ p := IGBlueprint.CutRoute.cutJ_of_parts p (IGBlueprint.Cut79.cutStubMeas p hp)
    IGBlueprint.Cut79.capTimeMeas (IGBlueprint.Cut79.cutMarksMeas p hp hGA2) (IGBlueprint.CutRoute.cutWordMeas p hp)
  exact IGBlueprint.RefRoot.remainderFull_one_of_pieces p hp hL
    (IGBlueprint.FullStopped.fullFromStopped_holds p)
    (fun I hI hs s h => ⟨_, (hL I hI hs).2.2.2.2.2 s h⟩)
    (IGBlueprint.Lib.N79_2KernelShift.kernel_shift p hp)
    hstop hj hcr
    (fun I hI hs ht => IGBlueprint.QLines.ref_ordered p I hp hI hs ht)
    (fun I hI hs ht x hx => IGBlueprint.QLines.ref_line p I hp hI hs ht x hx)
    hrf
    (fun I hI hs ht x hx => IGBlueprint.QLines.collar_equivalent p I hp hI hs ht x hx)
    (fun I hI hs ht x hx => IGBlueprint.QLines.ref_chart p I hp hI hs ht x hx)

end
