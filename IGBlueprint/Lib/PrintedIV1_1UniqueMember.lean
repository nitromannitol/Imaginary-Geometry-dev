import IGBlueprint.Lib.PrintedIV1_1UniqueDefs
import IGBlueprint.Lib.N22_1FinExistsExit
import IGBlueprint.Lib.N22_1FinCore
import IGBlueprint.Lib.N22_1ChgRec
import IGBlueprint.Lib.N22_1GroundClip
import IGBlueprint.Lib.N22_1LiftGeometry
import IGBlueprint.Lib.N22_1PosteriorRead
import IGBlueprint.Lib.N21_2PlaneCode
import IGBlueprint.Lib.N21_2FinKnown
import IGBlueprint.Lib.N25_2FieldMeas
import IGBlueprint.Lib.N2_3Obs

/-!
# Theorem 1.1 in a proper domain: the exit law has the printed property

The law `exitJoint` satisfies `PrintedExitPrescription`: at every stopping time of the path,
with the lift of the angle forgotten, the field is a mixture of grounded Gaussian fields over
the number of full turns. Result: `printed_member : PrintedMemberStmt`.

* `ae_map_of_ae`: between standard Borel spaces, a property of the values of a measurable map
  that holds almost everywhere holds almost everywhere for the image measure, also when the
  property is not measurable (used for `grounded`).
* `condExp_eq_of_ae_sets`: two σ-algebras that differ by null sets give the same conditional
  expectation.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedIV.Member
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N20_0 IGBlueprint.Lib.N21_2
open IGBlueprint.Lib.N22_1 (liftRay)

/-! ### Two facts of measure theory -/

theorem exists_compact_images {W Z : Type*} [TopologicalSpace W] [PolishSpace W]
    [MeasurableSpace W] [BorelSpace W] [TopologicalSpace Z] [T2Space Z] [MeasurableSpace Z]
    [OpensMeasurableSpace Z] (ρ : Measure W) [IsFiniteMeasure ρ] {Φ : W → Z} (hΦ : Continuous Φ)
    {A : Set W} (hA : MeasurableSet A) (hA0 : ρ Aᶜ = 0) :
    ∃ B : Set Z, MeasurableSet B ∧ B ⊆ Φ '' A ∧ ∀ᵐ w ∂ρ, Φ w ∈ B := by
  have hK : ∀ k : ℕ, ∃ K, K ⊆ A ∧ IsCompact K ∧ ρ A < ρ K + ((k : ℝ≥0∞) + 1)⁻¹ := fun k =>
    hA.exists_isCompact_lt_add (measure_ne_top ρ _)
      (ENNReal.inv_ne_zero.2 (ENNReal.add_ne_top.2 ⟨ENNReal.natCast_ne_top k, ENNReal.one_ne_top⟩))
  choose K hKA hKc hKm using hK
  have hBm : MeasurableSet (⋃ k, Φ '' K k) :=
    MeasurableSet.iUnion fun k => ((hKc k).image hΦ).isClosed.measurableSet
  refine ⟨⋃ k, Φ '' K k, hBm, iUnion_subset fun k => image_mono (hKA k), ?_⟩
  have h1 : ∀ n : ℕ, ρ (A \ ⋃ k, K k) ≤ ((n : ℝ≥0∞) + 1)⁻¹ := by
    intro n
    refine (measure_mono (diff_subset_diff_right (subset_iUnion K n))).trans ?_
    rw [measure_diff (hKA n) (hKc n).measurableSet.nullMeasurableSet (measure_ne_top _ _)]
    exact tsub_le_iff_left.2 (hKm n).le
  have h0 : ρ (A \ ⋃ k, K k) = 0 := by
    by_contra h
    obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt h
    exact not_le.2 hn ((h1 n).trans (ENNReal.inv_le_inv.2 le_self_add))
  have hw : ∀ᵐ w ∂ρ, w ∈ ⋃ k, K k := by
    rw [ae_iff]
    refine measure_mono_null (t := Aᶜ ∪ (A \ ⋃ k, K k)) (fun w hw => ?_) (measure_union_null hA0 h0)
    by_cases h : w ∈ A
    · exact Or.inr ⟨h, hw⟩
    · exact Or.inl h
  filter_upwards [hw] with w hw
  obtain ⟨k, hk⟩ := mem_iUnion.1 hw
  exact mem_iUnion.2 ⟨k, mem_image_of_mem Φ hk⟩

theorem ae_map_of_ae {W Z : Type*} [MeasurableSpace W] [StandardBorelSpace W]
    [MeasurableSpace Z] [StandardBorelSpace Z] {ρ : Measure W} [IsFiniteMeasure ρ]
    {Φ : W → Z} (hΦ : Measurable Φ) {P : Z → Prop} (h : ∀ᵐ w ∂ρ, P (Φ w)) :
    ∀ᵐ z ∂ρ.map Φ, P z := by
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  have key : ∃ B : Set Z, MeasurableSet B ∧ B ⊆ Φ '' Nᶜ ∧ ∀ᵐ w ∂ρ, Φ w ∈ B := by
    letI := upgradeStandardBorel W
    letI := upgradeStandardBorel Z
    have hpW : PolishSpace W := inferInstance
    have hbW : ‹MeasurableSpace W› = borel W := BorelSpace.measurable_eq
    obtain ⟨t', hle, hc, hp⟩ := hΦ.exists_continuous
    have hb : @BorelSpace W t' _ := by
      refine @BorelSpace.mk W t' _ ?_
      rw [borel_eq_borel_of_le hp hpW hle]
      exact hbW
    exact @exists_compact_images W Z t' hp _ hb _ _ _ _ ρ _ Φ hc Nᶜ hNm.compl
      (by rwa [compl_compl])
  obtain ⟨B, hB, hBs, hae⟩ := key
  filter_upwards [(ae_map_iff hΦ.aemeasurable hB).2 hae] with z hz
  obtain ⟨w, hw, rfl⟩ := hBs hz
  exact not_not.1 fun hn => hw (hN hn)

theorem condExp_eq_of_ae_sets {Ω : Type*} {m1 m2 m0 : MeasurableSpace Ω} {μ : @Measure Ω m0}
    [IsFiniteMeasure μ] (h12 : m1 ≤ m2) (h2 : m2 ≤ m0)
    (hs : ∀ s, MeasurableSet[m2] s → ∃ t, MeasurableSet[m1] t ∧ s =ᵐ[μ] t)
    {f : Ω → ℂ} (hf : Integrable f μ) : μ[f|m2] =ᵐ[μ] μ[f|m1] := by
  refine (ae_eq_condExp_of_forall_setIntegral_eq h2 hf
    (fun s _ _ => integrable_condExp.integrableOn) (fun s hs2 _ => ?_)
    (stronglyMeasurable_condExp.mono h12).aestronglyMeasurable).symm
  obtain ⟨t, ht, hst⟩ := hs s hs2
  rw [setIntegral_congr_set hst, setIntegral_condExp (h12.trans h2) hf ht,
    setIntegral_congr_set hst]

/-! ### Rays -/

theorem noLift_cont {e : PlaneRay} (he : e ∈ planeCont) (t : ℝ) : e.noLift t ∈ planeCont :=
  ⟨⟨continuous_const.add ((he.1.1.comp (continuous_id.min continuous_const)).sub continuous_const),
    he.1.2.comp (continuous_const.min continuous_id)⟩,
    he.2.comp (continuous_const.min continuous_id)⟩

theorem liftRay_noLift_index (e : PlaneRay) (t : ℝ) :
    liftRay (e.noLift t) (e.index t) = e.absolute t := by
  have h := IGBlueprint.Lib.N22_1.liftRay_noLift e 0 t
  have h0 : liftRay e 0 = e := by
    cases e
    simp [liftRay]
  rw [h0, add_zero] at h
  exact h.symm

theorem known_past_absolute {P : Measure PlaneRay} {τ : PlaneRay → ℝ}
    (hτ : RecordStop P PlaneRay.past τ) : RecordStop P PlaneRay.absolute τ := by
  refine ⟨hτ.1, fun t => ?_⟩
  obtain ⟨B, hB, h⟩ := hτ.2 t
  refine ⟨B, ?_, h⟩
  let g (e : PlaneRay) (s : ℝ) : ℂ × ℝ × ℂ := (cis (e.U s), e.X s, e.η s)
  have hg : Measurable g := by
    refine Measurable.of_eval fun s => ?_
    exact (N21_2.continuous_cis.measurable.comp ((measurable_pi_apply s).comp measurable_planeU)).prodMk
      (((measurable_pi_apply s).comp measurable_planeX).prodMk
        ((measurable_pi_apply s).comp measurable_planeη))
  have he : (fun a : PlaneRay => a.past t) = g ∘ fun a => a.absolute t := by
    funext a s
    simp [g, PlaneRay.past, PlaneRay.absolute, min_comm]
  have hle : observed (fun a : PlaneRay => a.past t) ≤ observed (fun a : PlaneRay => a.absolute t) := by
    unfold observed
    rw [he, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hg.comap_le
  exact hle _ hB

end IGBlueprint.PrintedIV.Member

/-! ### The member -/

namespace IGBlueprint.PrintedIV
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N20_0 IGBlueprint.Lib.N21_2 Member
open IGBlueprint.Lib.N22_1 (liftRay)

theorem printed_member : PrintedMemberStmt := by
  intro p hp U m hU V hV
  have hJ := IGBlueprint.Lib.N22_1Fin.exitJoint_spec
    (IGBlueprint.Lib.N22_1Fin.exists_exit p hp U m hU V hV)
  generalize exitJoint p m V U = J at hJ ⊢
  haveI := hJ.1.1
  haveI : StandardBorelSpace (Fld U) := LQGMetric.standardBorelSpace_distOn U
  haveI : Nonempty (Fld U) := ⟨0⟩
  refine ⟨hJ.1, hJ.2.1, fun τ hτ hle => ?_⟩
  intro F
  obtain ⟨M0, hground, hGG⟩ := hJ.2.2 τ ⟨known_past_absolute hτ, hle⟩
  -- a measurable version of the time, and the good paths
  have hτ1 : AEMeasurable τ (J.map Prod.fst) := hτ.1
  set τm : PlaneRay → ℝ := hτ1.mk τ with hτm_def
  have hτm : Measurable τm := hτ1.measurable_mk
  have hτae : ∀ᵐ x ∂J, τ x.1 = τm x.1 :=
    ae_of_ae_map measurable_fst.aemeasurable hτ1.ae_eq_mk
  have hadm : ∀ᵐ x ∂J, IGBlueprint.Lib.N22_1Fin.Adm p V x.1 :=
    IGBlueprint.Lib.N22_1Fin.ae_adm hJ
  have hcont : ∀ᵐ x ∂J, x.1 ∈ planeCont := hadm.mono fun x h =>
    ⟨⟨h.continuous_U, h.continuous_η⟩, h.continuous_X⟩
  -- codes
  set wc : ExitPair U → PlaneCode := fun x => encodePlane (planeContinuous x.1) with hwc_def
  have hwc : Measurable wc := measurable_encodePlane.comp (measurable_planeContinuous.comp measurable_fst)
  set sW : PlaneCode → ℝ := fun c => τm (decodePlane c) with hsW_def
  have hsW : Measurable sW := hτm.comp measurable_decodePlane
  set Φ : PlaneCode → (ℝ × PlaneCode) × ℤ := fun c =>
    ((sW c, encodePlane ((decodePlane c).noLift (sW c))), (decodePlane c).index (sW c)) with hΦ_def
  have hΦ : Measurable Φ := by
    have h1 : Measurable fun c => (decodePlane c).noLift (sW c) :=
      IGBlueprint.Lib.N22_1.measurable_noLift_cont measurable_decodePlane decodePlane_cont hsW
    have h2 : Measurable fun c => (decodePlane c).index (sW c) := by
      simp only [IGBlueprint.Lib.N22_1.turnIndex_eq]
      exact IGBlueprint.Lib.N22_1.measurable_turnIndex.comp
        (measurable_planeEval measurable_decodePlane decodePlane_cont hsW).1
    exact (hsW.prodMk (measurable_encodePlane.comp h1)).prodMk h2
  set yy : ExitPair U → ℝ × PlaneCode := fun x => (Φ (wc x)).1 with hyy_def
  set nn : ExitPair U → ℤ := fun x => (Φ (wc x)).2 with hnn_def
  have hyy : Measurable yy := measurable_fst.comp (hΦ.comp hwc)
  have hnn : Measurable nn := measurable_snd.comp (hΦ.comp hwc)
  have hgood : ∀ᵐ x ∂J, decodePlane (wc x) = x.1 ∧ sW (wc x) = τ x.1 := by
    filter_upwards [hcont, hτae] with x hx ht
    have h1 : decodePlane (wc x) = x.1 := by
      simp only [hwc_def, planeContinuous, if_pos hx]
      exact decodePlane_encode hx
    exact ⟨h1, by simp only [hsW_def, h1, ht]⟩
  have hdec : ∀ᵐ x ∂J, (yy x).1 = τ x.1 ∧ decodePlane (yy x).2 = x.1.noLift (τ x.1) ∧
      nn x = x.1.index (τ x.1) := by
    filter_upwards [hgood, hcont] with x hx hc
    refine ⟨hx.2, ?_, ?_⟩
    · simp only [hyy_def, hΦ_def, hx.1, hx.2]
      exact decodePlane_encode (noLift_cont hc _)
    · simp only [hnn_def, hΦ_def, hx.1, hx.2]
  -- the two σ-algebras
  set H : ExitPair U → ℝ × PlaneRay := fun x => (τ x.1, x.1.absolute (τ x.1)) with hH_def
  have hyyF : ∀ᵐ x ∂J, yy x = ((F x).1, encodePlane (planeContinuous (F x).2)) := by
    filter_upwards [hdec, hgood, hcont] with x hx hg hc
    have hn := noLift_cont hc (τ x.1)
    refine Prod.ext hx.1 ?_
    simp only [F, planeContinuous, if_pos hn, hyy_def, hΦ_def, hg.1, hg.2]
  have hFy : ∀ᵐ x ∂J, F x = ((yy x).1, decodePlane (yy x).2) := by
    filter_upwards [hdec] with x hx
    exact Prod.ext hx.1.symm hx.2.1.symm
  have hyG : MeasurableSpace.comap yy inferInstance ≤ readSigma J F := by
    rintro s ⟨C, hC, rfl⟩
    let k (z : ℝ × PlaneRay) : ℝ × PlaneCode := (z.1, encodePlane (planeContinuous z.2))
    have hk : Measurable k := measurable_fst.prodMk
      (measurable_encodePlane.comp (measurable_planeContinuous.comp measurable_snd))
    refine IGBlueprint.Lib.N21_2FinK.mem_readSigma.2 ⟨hyy hC, k ⁻¹' C, hk hC, ?_⟩
    filter_upwards [hyyF] with x hx
    change yy x ∈ C ↔ k (F x) ∈ C
    rw [hx]
  have hGy : ∀ s, MeasurableSet[readSigma J F] s →
      ∃ t, MeasurableSet[MeasurableSpace.comap yy inferInstance] t ∧ s =ᵐ[J] t := by
    intro s hs
    obtain ⟨_, C, hC, hsC⟩ := IGBlueprint.Lib.N21_2FinK.mem_readSigma.1 hs
    let k (y : ℝ × PlaneCode) : ℝ × PlaneRay := (y.1, decodePlane y.2)
    have hk : Measurable k := measurable_fst.prodMk (measurable_decodePlane.comp measurable_snd)
    refine ⟨yy ⁻¹' (k ⁻¹' C), ⟨k ⁻¹' C, hk hC, rfl⟩, eventuallyEq_set.2 ?_⟩
    filter_upwards [hsC, hFy] with x h1 h2
    rw [h1, h2]
    rfl
  have hyH : MeasurableSpace.comap yy inferInstance ≤ readSigma J H := by
    rintro s ⟨C, hC, rfl⟩
    let k (z : ℝ × PlaneRay) : ℝ × PlaneCode :=
      (z.1, encodePlane ((planeContinuous z.2).noLift z.1))
    have hk : Measurable k := measurable_fst.prodMk (measurable_encodePlane.comp
      (IGBlueprint.Lib.N22_1.measurable_noLift_cont
        (measurable_planeContinuous.comp measurable_snd) (fun z => planeContinuous_cont _)
        measurable_fst))
    refine IGBlueprint.Lib.N21_2FinK.mem_readSigma.2 ⟨hyy hC, k ⁻¹' C, hk hC, ?_⟩
    filter_upwards [hdec, hgood, hcont] with x hx hg hc
    have ha : x.1.absolute (τ x.1) ∈ planeCont :=
      ⟨⟨hc.1.1.comp (continuous_const.min continuous_id),
        hc.1.2.comp (continuous_const.min continuous_id)⟩,
        hc.2.comp (continuous_const.min continuous_id)⟩
    have hna : (x.1.absolute (τ x.1)).noLift (τ x.1) = x.1.noLift (τ x.1) := by
      simp [PlaneRay.absolute, PlaneRay.noLift]
      exact ⟨funext fun s => by simp [Function.comp], funext fun s => by simp [Function.comp]⟩
    have hk' : yy x = k (H x) := by
      refine Prod.ext hx.1 ?_
      simp only [k, hH_def, planeContinuous, if_pos ha, hna, hyy_def, hΦ_def, hg.1, hg.2]
    change yy x ∈ C ↔ k (H x) ∈ C
    rw [hk']
  -- the field of the clock time, factored through the record
  have hfac : ∀ B : Set (Fld U), MeasurableSet B → ∃ C : Set (ℝ × PlaneRay), MeasurableSet C ∧
      ∀ᵐ x ∂J, x ∈ M0 ⁻¹' B ↔ H x ∈ C := by
    intro B hB
    obtain ⟨A, hA, h1⟩ := hGG.2.1 B hB
    obtain ⟨_, C, hC, h2⟩ := IGBlueprint.Lib.N21_2FinK.mem_readSigma.1 hA
    refine ⟨C, hC, ?_⟩
    filter_upwards [h1, h2] with x a b
    exact a.trans b
  obtain ⟨g, hg, hgM⟩ := IGBlueprint.Lib.N21_2FinK.known_factor hfac
  set N : ℤ → ℝ × PlaneCode → Fld U := fun n y => g (y.1, liftRay (decodePlane y.2) n) with hN_def
  have hN : ∀ n, Measurable (N n) := fun n => hg.comp (measurable_fst.prodMk
    (IGBlueprint.Lib.N22_1.measurable_liftRay (measurable_decodePlane.comp measurable_snd)
      (fun y => decodePlane_cont _) measurable_const))
  have hNM : ∀ᵐ x ∂J, N (nn x) (yy x) = M0 x := by
    filter_upwards [hdec, hgM] with x hx h
    simp only [hN_def, hx.1, hx.2.1, hx.2.2, liftRay_noLift_index]
    exact h.symm
  -- the Green covariance off the trace
  set dom : ℝ × PlaneCode → Set ℂ := fun y =>
    points U ∩ N21_2Fin.outR (IGBlueprint.Lib.N22_1Chg.etaRec (y.1, decodePlane y.2)) with hdom_def
  have hgreen : ∀ φ : Test U, Measurable fun y => greenCov (dom y) φ φ := by
    intro φ
    refine N21_2Fin.measurable_greenCov_open (fun y => U.isOpen.inter (N21_2Fin.isOpen_outR _))
      (fun K hK => ?_) _ _
    have hrec : Measurable fun y : ℝ × PlaneCode =>
        IGBlueprint.Lib.N22_1Chg.etaRec (y.1, decodePlane y.2) :=
      IGBlueprint.Lib.N22_1Chg.measurable_etaRec.comp
        (measurable_fst.prodMk (measurable_decodePlane.comp measurable_snd))
    have he : {y | K ⊆ dom y} = {_y : ℝ × PlaneCode | K ⊆ points U} ∩
        (fun y => IGBlueprint.Lib.N22_1Chg.etaRec (y.1, decodePlane y.2)) ⁻¹'
          {z | K ⊆ N21_2Fin.outR z} := by
      ext y
      exact subset_inter_iff
    change MeasurableSet {y | K ⊆ dom y}
    rw [he]
    exact (MeasurableSet.const _).inter (hrec (N21_2Fin.measurableSet_subset_outR hK))
  have hdom : ∀ᵐ x ∂J, dom (yy x) = points U \ x.1.trace (τ x.1) := by
    filter_upwards [hdec, hadm] with x hx ha
    have he : IGBlueprint.Lib.N22_1Chg.etaRec ((yy x).1, decodePlane (yy x).2) =
        IGBlueprint.Lib.N22_1Chg.etaRec (τ x.1, x.1.absolute (τ x.1)) := by
      rw [hx.1, hx.2.1]
      rfl
    simp only [hdom_def, he, IGBlueprint.Lib.N22_1Chg.outR_etaRec ha]
    rfl
  -- the weights
  set κ := condDistrib nn yy J with hκ_def
  refine ⟨fun n x => N n (yy x), fun n x => (κ (yy x)).real {n}, fun n => ?_, ?_⟩
  · -- the clusters are grounded where their weight is not zero
    let P (z : (ℝ × PlaneCode) × ℤ) : Prop :=
      (liftRay (decodePlane z.1.2) z.2).grounded p m z.1.1 (N z.2 z.1)
    have h1 : ∀ᵐ x ∂J, P (Φ (wc x)) := by
      filter_upwards [hdec, hNM, hground, hadm, hcont] with x hx hM hgr ha hc
      change (liftRay (decodePlane (yy x).2) (nn x)).grounded p m (yy x).1 (N (nn x) (yy x))
      rw [hM, hx.1, hx.2.1, hx.2.2, liftRay_noLift_index]
      exact IGBlueprint.Lib.N22_1.grounded_absolute le_rfl p m (M0 x) ha.tendsto
        hc.1.2.continuousOn hgr
    have h2 : ∀ᵐ z ∂J.map (fun x => (yy x, nn x)), P z := by
      let Ψ (c : PlaneCode × Fld U) : ExitPair U := (decodePlane c.1, c.2)
      let wF (x : ExitPair U) : PlaneCode × Fld U := (wc x, x.2)
      have hΨ : Measurable Ψ := (measurable_decodePlane.comp measurable_fst).prodMk measurable_snd
      have hwF : Measurable wF := hwc.prodMk measurable_snd
      have h3 : ∀ᵐ x ∂J, P (Φ (wc x)) ∧ x.1 ∈ planeCont := h1.and hcont
      obtain ⟨Z, hZ, hZm, hZ0⟩ := exists_measurable_superset_of_null (ae_iff.1 h3)
      have h4 : ∀ᵐ c ∂J.map wF, P (Φ c.1) := by
        have h5 : ∀ᵐ c ∂J.map wF, c ∈ (Ψ ⁻¹' Z)ᶜ := by
          refine (ae_map_iff hwF.aemeasurable (hΨ hZm).compl).2 ?_
          filter_upwards [measure_eq_zero_iff_ae_notMem.1 hZ0, hgood] with x hx hg
          have he : Ψ (wF x) = x := Prod.ext hg.1 rfl
          change Ψ (wF x) ∉ Z
          rwa [he]
        filter_upwards [h5] with c hc
        have h6 : P (Φ (wc (Ψ c))) ∧ (Ψ c).1 ∈ planeCont := not_not.1 fun hn => hc (hZ hn)
        have h7 : decodePlane (wc (Ψ c)) = decodePlane c.1 := by
          simp only [hwc_def, planeContinuous, if_pos h6.2]
          exact decodePlane_encode h6.2
        have h8 : Φ (wc (Ψ c)) = Φ c.1 := by simp only [hΦ_def, hsW_def, h7]
        rw [← h8]
        exact h6.1
      have h9 := ae_map_of_ae (ρ := J.map wF) (Φ := fun c => Φ c.1) (hΦ.comp measurable_fst)
        (P := P) h4
      rwa [Measure.map_map (show Measurable fun c : PlaneCode × Fld U => Φ c.1 from
        hΦ.comp measurable_fst) hwF] at h9
    rw [← compProd_map_condDistrib hyy.aemeasurable hnn.aemeasurable] at h2
    have h10 := ae_of_ae_map hyy.aemeasurable (Measure.ae_ae_of_ae_compProd h2)
    filter_upwards [h10, hdec] with x hx hd hw
    have h11 : (κ (yy x)) {n} ≠ 0 := fun h0 => hw (by simp [measureReal_def, h0])
    have h12 : P (yy x, n) := ae_iff_of_countable.1 hx n h11
    simpa only [P, hd.1, hd.2.1] using h12
  · -- the mixture identity
    have hle1 : MeasurableSpace.comap yy inferInstance ≤ (inferInstance : MeasurableSpace (ExitPair U)) :=
      hyy.comap_le
    refine ⟨fun n => ⟨((hN n).comp hyy).aemeasurable, fun B hB => ?_⟩, fun n => ?_, ?_, ?_⟩
    · exact ⟨_, hyG _ ⟨N n ⁻¹' B, hN n hB, rfl⟩, Eventually.of_forall fun _ => Iff.rfl⟩
    · have h1 : Measurable[MeasurableSpace.comap yy inferInstance] fun x => (κ (yy x)).real {n} :=
        ((κ.measurable_coe (measurableSet_singleton n)).ennreal_toReal).comp (comap_measurable yy)
      exact h1.mono hyG le_rfl
    · refine Eventually.of_forall fun x => ⟨fun n => measureReal_nonneg, ?_⟩
      have h1 : ∑' n : ℤ, κ (yy x) {n} = 1 := by
        rw [← measure_iUnion (fun a b h => disjoint_singleton.2 h) (fun n => measurableSet_singleton n),
          iUnion_of_singleton, measure_univ]
      have h2 := ENNReal.hasSum_toReal (f := fun n : ℤ => κ (yy x) {n})
        (by rw [h1]; exact ENNReal.one_ne_top)
      rw [← ENNReal.tsum_toReal_eq (fun n => measure_ne_top _ _), h1] at h2
      exact h2
    · intro φ
      set f : (ℝ × PlaneCode) × ℤ → ℂ := fun z =>
        charGaussian (N z.2 z.1 φ) (greenCov (dom z.1) φ φ) with hf_def
      have hfm : Measurable f := by
        have h1 : Measurable fun z : (ℝ × PlaneCode) × ℤ => N z.2 z.1 φ :=
          measurable_from_prod_countable_left fun n =>
            (IGBlueprint.Lib.N25_2.measurable_eval φ).comp (hN n)
        have h2 : Measurable fun z : (ℝ × PlaneCode) × ℤ => greenCov (dom z.1) φ φ :=
          (hgreen φ).comp measurable_fst
        simp only [hf_def, charGaussian, neg_div]
        exact Complex.measurable_exp.comp
          ((measurable_const.mul (Complex.measurable_ofReal.comp h1)).add
            ((Complex.measurable_ofReal.comp h2).div_const 2).neg)
      have hcis : Integrable (fun x : ExitPair U => cis (x.2 φ)) J := by
        have hm : Measurable fun x : ExitPair U => cis (x.2 φ) :=
          N21_2.continuous_cis.measurable.comp
            ((IGBlueprint.Lib.N25_2.measurable_eval φ).comp measurable_snd)
        refine Integrable.of_bound hm.aestronglyMeasurable 1 (Eventually.of_forall fun x => ?_)
        simp [cis, Complex.norm_exp]
      have e1 : (fun x => f (yy x, nn x)) =ᵐ[J] J[fun x => cis (x.2 φ)|readSigma J H] := by
        filter_upwards [hGG.2.2 φ, hNM, hdom] with x h1 h2 h3
        rw [h1]
        simp only [hf_def, h2, h3]
      have hfi : Integrable (fun x => f (yy x, nn x)) J := integrable_condExp.congr e1.symm
      have e2 : J[fun x => cis (x.2 φ)|readSigma J F] =ᵐ[J]
          J[fun x => cis (x.2 φ)|MeasurableSpace.comap yy inferInstance] :=
        condExp_eq_of_ae_sets hyG (IGBlueprint.Lib.N21_3.readSigma_le J F) hGy hcis
      have e3 : J[fun x => cis (x.2 φ)|MeasurableSpace.comap yy inferInstance] =ᵐ[J]
          J[fun x => f (yy x, nn x)|MeasurableSpace.comap yy inferInstance] :=
        (condExp_condExp_of_le hyH (IGBlueprint.Lib.N21_3.readSigma_le J H)).symm.trans
          (condExp_congr_ae e1.symm)
      have e4 := condExp_prod_ae_eq_integral_condDistrib (μ := J) (X := yy) (Y := nn) (f := f)
        hyy hnn.aemeasurable hfm.stronglyMeasurable hfi
      have e5 := e2.trans (e3.trans e4)
      filter_upwards [e5, hdom] with x hx hd
      refine hx.trans ?_
      have hint : Integrable (fun n => f (yy x, n)) (κ (yy x)) := by
        refine Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable
          ‖Complex.exp (-(greenCov (dom (yy x)) φ φ : ℂ) / 2)‖ (Eventually.of_forall fun n => ?_)
        simp only [hf_def, charGaussian, Complex.norm_exp]
        refine le_of_eq (congrArg Real.exp ?_)
        simp [neg_div]
      rw [integral_countable' hint]
      refine tsum_congr fun n => ?_
      simp only [hf_def, hd, Complex.real_smul]

end IGBlueprint.PrintedIV

#print axioms IGBlueprint.PrintedIV.printed_member
