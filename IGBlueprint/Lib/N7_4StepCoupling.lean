import IGBlueprint.Lib.N7_4RandomLocality
import IGBlueprint.Lib.N7_4OppFactor
import IGBlueprint.Lib.N7_4DownFiber
import IGBlueprint.Lib.N7_4TwoWallOrderB
import IGBlueprint.Lib.N7_4ZipConj
import IGBlueprint.Lib.N7_4SampleStage
import IGBlueprint.Lib.N7_4PocketReader
import IGBlueprint.Lib.N42_1StrandGeometry
import IGBlueprint.Lib.N42_1OutwardCode
import IGBlueprint.Lib.N4_5CapacityRead
import IGBlueprint.Lib.N6_1Thr
import IGBlueprint.Lib.N15_3Up
import IGBlueprint.Lib.N4_1Stage
import IGBlueprint.Lib.N31_6
import IGBlueprint.Lib.N30_1Subparts
import IGBlueprint.Lib.N15_1Simple
import IGBlueprint.Lib.N17_2Close
import IGBlueprint.Lib.N14_3Strict
import IGBlueprint.Lib.N21_2PullRestrict
import IGBlueprint.Lib.N5_3FieldShift
import IGBlueprint.Lib.N6_4Bank
import IGBlueprint.Lib.N42_1UpdateExact
import IGBlueprint.Lib.N42_1JoinGeometry
import IGBlueprint.Lib.N42_1StageCurve
import IGBlueprint.Lib.LiftedFuture
import IGBlueprint.Lib.N4_5E
import IGBlueprint.Lib.N14_1LocalField
import IGBlueprint.Lib.N6_4Tip
import IGBlueprint.Lib.N4_6LandingDensity
import IGBlueprint.Lib.N22_1CurveParts
import IGBlueprint.Lib.N4_6ClosedHit
import IGBlueprint.Lib.N3_2FullBranch
import IGBlueprint.Lib.N42_1ClosedChart
import IGBlueprint.Lib.N42_1PhysicalMarks
import IGBlueprint.Lib.N42_1SurvivingMarks
import InteractingSLE.Spec.Supplement.GB7aB
import InteractingSLE.Spec.Supplement.GB6LifeBase
import IGBlueprint.Lib.N1_2Mark
import IGBlueprint.Lib.N22_1CurveParts
import IGBlueprint.Lib.N5_2W
import IGBlueprint.Lib.N1_1RestartJoin
import IGBlueprint.S05
import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal
import IGBlueprint.Lib.N7_4CurveTools
import IGBlueprint.Lib.N7_4RootMarks
import IGBlueprint.Lib.N7_4PocketCursor
import IGBlueprint.Lib.N7_4PocketConj
import IGBlueprint.Lib.N14_4
import IGBlueprint.Lib.N5_2P
import IGBlueprint.Lib.N4_3Rep
import IGBlueprint.Lib.N1_1Cond

/-!
# Node 7.4: One step of the ambient and pocket cursors
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Complex Metric
open scoped NNReal ENNReal Real Classical BigOperators

namespace IGBlueprint.Lib.N7_4

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N3_2
open QuantumZipper (H Hbar)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel

local instance : CompactSpace N42_1ChartRead.K := isCompact_iff_compactSpace.1 isClosed_closure.isCompact
local instance : Nonempty N42_1ChartRead.K := ⟨⟨pole, N1_1.pole_mem_closure_half⟩⟩

/-- A conditional law on a pushforward space pulls back along the pushing map. -/
theorem n7_4_given_comp_map {Ω Ω' X Y : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace X] [MeasurableSpace Y] {P : Measure Ω} {g : Ω → Ω'} (hg : Measurable g)
    {F : Ω' → X} {G : Ω' → Y} (hF : Measurable F) (hG : Measurable G) {K : X → Measure Y}
    (h : Given (P.map g) F G K) : Given P (F ∘ g) (G ∘ g) K := by
  obtain ⟨-, -, h3, h4, h5⟩ := h
  have hm : (P.map g).map F = P.map (F ∘ g) := Measure.map_map hF hg
  refine ⟨(hF.comp hg).aemeasurable, (hG.comp hg).aemeasurable, hm ▸ h3, hm ▸ h4, fun A B hA hB => ?_⟩
  have hK : AEMeasurable (fun x => K (F x) B) ((P.restrict (g ⁻¹' (F ⁻¹' A))).map g) := by
    have h0 : AEMeasurable (fun x => K (F x) B) (P.map g) :=
      (Measure.measurable_coe hB).comp_aemeasurable (h3.comp_measurable hF)
    refine h0.mono_measure ?_
    rw [← Measure.restrict_map hg (hF hA)]
    exact Measure.restrict_le_self
  have h1 := h5 A B hA hB
  rw [Measure.map_apply (μ := P) (f := g) (s := {x | F x ∈ A ∧ G x ∈ B}) hg ((hF hA).inter (hG hB)),
    Measure.restrict_map hg (hF hA), lintegral_map' hK hg.aemeasurable] at h1
  exact h1

/-- Two conditional laws of the same pair agree almost everywhere. -/
theorem n7_4_given_ae_eq {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    [StandardBorelSpace Y] [Nonempty Y] {P : Measure Ω} [IsFiniteMeasure P] {F : Ω → X} {G : Ω → Y}
    {K K' : X → Measure Y} (h : Given P F G K) (h' : Given P F G K') :
    ∀ᵐ x ∂P.map F, K x = K' x := by
  obtain ⟨κ, hκ, hκK, hFG⟩ := N1_1.map_pair_eq_compProd h
  obtain ⟨κ', hκ', hκK', hFG'⟩ := N1_1.map_pair_eq_compProd h'
  letI := hκ
  letI := hκ'
  have he : P.map F ⊗ₘ κ = P.map F ⊗ₘ κ' := by rw [← hFG, ← hFG']
  filter_upwards [Kernel.ae_eq_of_compProd_eq he, hκK, hκK'] with x e1 e2 e3
  rw [← e2, ← e3, e1]

/-- Transport `ambStep_fresh` to `condKernel` of `(paired k (p.actual k)).restrict S_nA` along `Z_enc`. -/
theorem condKernel_map_eq_of_ambStep_fresh {k : ℝ} {p : Profile} {s : Side}
    (hk : ordinary k) (hp : p.valid) (hend : p.endsOK) (hreq : p.required s)
    (hsamp : Sampler sampleStage) (n : ℕ) [IsFiniteMeasure (paired k (p.actual k))]
    (hG_amb : Given (((p.actual k).field k).restrict {h | (ambCodeN p k s n h).1.2.2.1 = false})
      (ambHistCode p k s n) (fun h => (ambCodeN p k s n h).2) (fun z => (z (Fin.last n)).2.1.field k)) :
    let ν_r := (paired k (p.actual k)).restrict {z : Curve × HField | (ambCodeN p k s n z.2).1.2.2.1 = false}
    let Z_enc : Curve × HField → (Fin (n + 1) → CursorCodeSB) :=
      fun z i => encodeCursorCode (ambHistCode p k s n z.2 i)
    ∀ᵐ z_c ∂ν_r.map Z_enc,
      let w_A := (decodeCursorCode (z_c (Fin.last n))).2.1
      (((ν_r.map (fun ω => (Z_enc ω, ω))).condKernel z_c).map (fun ω => (ambCodeN p k s n ω.2).2)) =
        w_A.field k := by
  intro ν_r Z_enc
  have hw₀ : (p.actual k).ready :=
    N61_1.ready_of (Profile.wordFor_ordered hp k id) fun d => Profile.actual_cum_zero_gt_neg_two hk hp hend d
  haveI : IsProbabilityMeasure (paired k (p.actual k)) := N4_5K.isProb_paired hk hw₀
  haveI : IsFiniteMeasure ν_r := by show IsFiniteMeasure (Measure.restrict _ _); infer_instance
  have hSn_m : MeasurableSet {h : HField | (ambCodeN p k s n h).1.2.2.1 = false} :=
    (measurable_fst.snd.snd.fst.comp (measurable_ambCodeN p s hsamp n)) (MeasurableSet.singleton false)
  have hZm : Measurable Z_enc :=
    measurable_pi_lambda fun i => measurable_encodeCursorCode.comp
      ((measurable_pi_apply i).comp ((measurable_ambHistCode p s hsamp n).comp measurable_snd))
  have hfld_m : Measurable (fun ω : Curve × HField => (ambCodeN p k s n ω.2).2) :=
    measurable_snd.comp ((measurable_ambCodeN p s hsamp n).comp measurable_snd)
  have hν_snd : ν_r.map Prod.snd = ((p.actual k).field k).restrict {h | (ambCodeN p k s n h).1.2.2.1 = false} := by
    ext A hA
    rw [Measure.map_apply measurable_snd hA, Measure.restrict_apply (measurable_snd hA),
      Measure.restrict_apply hA, ← N37_3.paired_snd hk.1 hw₀.1, Measure.map_apply measurable_snd (hA.inter hSn_m)]
    rfl
  -- Both `((ν_r.map (Z_enc, id)).condKernel z_c).map h_A` and `w_A.field k` satisfy `Given ν_r Z_enc h_A`!
  let πJ := ν_r.map (fun ω => (Z_enc ω, ω))
  have hfst : πJ.fst = ν_r.map Z_enc := by
    show (ν_r.map (fun ω => (Z_enc ω, ω))).map Prod.fst = _
    rw [Measure.map_map measurable_fst (show Measurable (fun ω => (Z_enc ω, ω)) from hZm.prodMk measurable_id)]; rfl
  have hG1 : Given ν_r Z_enc (fun ω => (ambCodeN p k s n ω.2).2)
      (fun z_c => (πJ.condKernel z_c).map (fun ω => (ambCodeN p k s n ω.2).2)) := by
    refine given_map_snd hfld_m ⟨hZm.aemeasurable, measurable_id.aemeasurable, πJ.condKernel.measurable.aemeasurable,
      Eventually.of_forall fun _ => inferInstance, fun A B hA hB => ?_⟩
    have h1 : ν_r {ω | Z_enc ω ∈ A ∧ ω ∈ B} = πJ (A ×ˢ B) := by
      show _ = (ν_r.map (fun ω => (Z_enc ω, ω))) _
      rw [Measure.map_apply (show Measurable (fun ω => (Z_enc ω, ω)) from hZm.prodMk measurable_id) (hA.prod hB)]; rfl
    rw [h1]
    conv_lhs => rw [← πJ.disintegrate πJ.condKernel]
    rw [Measure.compProd_apply_prod hA hB, hfst,
      ← setLIntegral_map hA (πJ.condKernel.measurable_coe hB) hZm]
  have hG2 : Given ν_r Z_enc (fun ω => (ambCodeN p k s n ω.2).2)
      (fun z_c => (decodeCursorCode (z_c (Fin.last n))).2.1.field k) := by
    let encF : (Fin (n + 1) → CursorCode) → (Fin (n + 1) → CursorCodeSB) := fun f i => encodeCursorCode (f i)
    let decF : (Fin (n + 1) → CursorCodeSB) → (Fin (n + 1) → CursorCode) := fun f i => decodeCursorCode (f i)
    have henc_m : Measurable encF := measurable_pi_lambda fun i => measurable_encodeCursorCode.comp (measurable_pi_apply i)
    have hdec_m : Measurable decF := measurable_pi_lambda fun i => measurable_decodeCursorCode.comp (measurable_pi_apply i)
    have hdec_enc : ∀ f, decF (encF f) = f := fun f => funext fun i => decode_encodeCursorCode (f i)
    have hG_amb' : Given ν_r (ambHistCode p k s n ∘ Prod.snd) ((fun h => (ambCodeN p k s n h).2) ∘ Prod.snd)
        (fun z => (z (Fin.last n)).2.1.field k) :=
      n7_4_given_comp_map measurable_snd (measurable_ambHistCode p s hsamp n)
        (measurable_snd.comp (measurable_ambCodeN p s hsamp n)) (by rw [hν_snd]; exact hG_amb)
    exact (N14_4.given_comp_iff henc_m hdec_m hdec_enc).2 hG_amb'
  exact n7_4_given_ae_eq hG1 hG2

/-- Transport `pocStep_fresh` to `condKernel` of `(restrictedPaired p k).restrict S_nP` along `X_enc`. -/
theorem condKernel_map_eq_of_pocStep_fresh {k : ℝ} {p : Profile} {s : Side}
    (hk : ordinary k) (hp : p.valid) (hend : p.endsOK) (hreq : p.required s)
    (hsamp : Sampler sampleStage) {R_inp_s : Curve × HField → HField} (hRm : Measurable R_inp_s) (n : ℕ) [IsFiniteMeasure (restrictedPaired p k)]
    (hG_poc : Given ((restrictedPaired p k).restrict {z | (pocCodeN k p s R_inp_s n z).1.2.2.1 = false})
      (fun z => (z.1, pocHistCode k p s R_inp_s n z))
      (fun z => (pocCodeN k p s R_inp_s n z).2) (fun x => (x.2 (Fin.last n)).2.1.field k)) :
    let μ_P := (restrictedPaired p k).restrict {z | (pocCodeN k p s R_inp_s n z).1.2.2.1 = false}
    let X_enc : Curve × HField → Curve × (Fin (n + 1) → CursorCodeSB) :=
      fun z => (z.1, fun i => encodeCursorCode (pocHistCode k p s R_inp_s n z i))
    ∀ᵐ x_c ∂μ_P.map X_enc,
      let w_P := (decodeCursorCode (x_c.2 (Fin.last n))).2.1
      (((μ_P.map (fun ω => (X_enc ω, ω))).condKernel x_c).map (fun ω => (pocCodeN k p s R_inp_s n ω).2)) =
        w_P.field k := by
  intro μ_P X_enc
  haveI : IsFiniteMeasure μ_P := by show IsFiniteMeasure (Measure.restrict _ _); infer_instance
  have hXm : Measurable X_enc :=
    measurable_fst.prodMk (measurable_pi_lambda fun i => measurable_encodeCursorCode.comp
      ((measurable_pi_apply i).comp (measurable_pocHistCode p s hsamp hRm n)))
  have hfld_m : Measurable (fun ω : Curve × HField => (pocCodeN k p s R_inp_s n ω).2) :=
    measurable_snd.comp (measurable_pocCodeN p s hsamp hRm n)
  let πJ := μ_P.map (fun ω => (X_enc ω, ω))
  have hfst : πJ.fst = μ_P.map X_enc := by
    show (μ_P.map (fun ω => (X_enc ω, ω))).map Prod.fst = _
    rw [Measure.map_map measurable_fst (show Measurable (fun ω => (X_enc ω, ω)) from hXm.prodMk measurable_id)]; rfl
  have hG1 : Given μ_P X_enc (fun ω => (pocCodeN k p s R_inp_s n ω).2)
      (fun x_c => (πJ.condKernel x_c).map (fun ω => (pocCodeN k p s R_inp_s n ω).2)) := by
    refine given_map_snd hfld_m ⟨hXm.aemeasurable, measurable_id.aemeasurable, πJ.condKernel.measurable.aemeasurable,
      Eventually.of_forall fun _ => inferInstance, fun A B hA hB => ?_⟩
    have h1 : μ_P {ω | X_enc ω ∈ A ∧ ω ∈ B} = πJ (A ×ˢ B) := by
      show _ = (μ_P.map (fun ω => (X_enc ω, ω))) _
      rw [Measure.map_apply (show Measurable (fun ω => (X_enc ω, ω)) from hXm.prodMk measurable_id) (hA.prod hB)]; rfl
    rw [h1]
    conv_lhs => rw [← πJ.disintegrate πJ.condKernel]
    rw [Measure.compProd_apply_prod hA hB, hfst,
      ← setLIntegral_map hA (πJ.condKernel.measurable_coe hB) hXm]
  let encX : Curve × (Fin (n + 1) → CursorCode) → Curve × (Fin (n + 1) → CursorCodeSB) :=
    fun x => (x.1, fun i => encodeCursorCode (x.2 i))
  let decX : Curve × (Fin (n + 1) → CursorCodeSB) → Curve × (Fin (n + 1) → CursorCode) :=
    fun x => (x.1, fun i => decodeCursorCode (x.2 i))
  have henc_m : Measurable encX := measurable_fst.prodMk (measurable_pi_lambda fun i => measurable_encodeCursorCode.comp ((measurable_pi_apply i).comp measurable_snd))
  have hdec_m : Measurable decX := measurable_fst.prodMk (measurable_pi_lambda fun i => measurable_decodeCursorCode.comp ((measurable_pi_apply i).comp measurable_snd))
  have hdec_enc : ∀ x, decX (encX x) = x := fun x => Prod.ext rfl (funext fun i => decode_encodeCursorCode (x.2 i))
  have hG2 : Given μ_P X_enc (fun ω => (pocCodeN k p s R_inp_s n ω).2)
      (fun x_c => (decodeCursorCode (x_c.2 (Fin.last n))).2.1.field k) :=
    (N14_4.given_comp_iff henc_m hdec_m hdec_enc).2 hG_poc
  exact n7_4_given_ae_eq hG1 hG2

/-- **Step-`n` pocket conjugacy invariant (`StepPocketCoupling`)** between the ambient cursor `c_A`
and the pocket cursor `c_P` on `restrictedPaired p k`. -/
structure StepPocketCoupling (k : ℝ) (s : Side) (M : Curve) (n : ℕ) (c_A c_P : Cursor) : Prop where
  done_eq : c_A.done = c_P.done
  past_eq : c_A.past = c_P.past.map (incident M s.sign).chart
  past_trace_sub_P : c_P.past.trace ⊆ closure half
  active_conj : c_A.done = false →
    ∃ (q_n : Pocket) (M_n : Curve),
      M_n.Simple ∧ halfChord M_n ∧ Disjoint M_n.realTrace s.ray ∧
      q_n.ofChord M_n ∧ q_n.side = s ∧ q_n.base = s.physicalRay ∧
      q_n.chart (pt 0) = pt 0 ∧ q_n.chart pole = pole ∧
      EqOn (c_A.chart ∘ q_n.chart) ((incident M s.sign).chart ∘ c_P.chart) (closure half) ∧
      q_n.inPocket k c_A.h = c_P.h ∧
      (∀ x ∈ s.ray, x ∈ c_P.w.marks ↔ q_n.atReal x ∈ c_A.w.marks) ∧
      (∀ x ∈ s.ray, c_P.w.cum s |x| = c_A.w.cum s |q_n.atReal x|) ∧
      c_P.w.cum s 0 = c_A.w.cum s 0 ∧
      (0 < n →
        (∀ d : Side, c_P.w.cum d 0 = c_A.w.cum d 0) ∧
        ∃ r₀ > 0,
          (∀ x ∈ Ioo (-r₀) r₀, ∃ y : ℝ, q_n.chart (realPt x) = realPt y ∧ (x < 0 → y < 0) ∧ (0 < x → 0 < y)) ∧
          (∀ x ∈ Ioo (-r₀) r₀, Tendsto q_n.arg (𝓝[H] (x : ℂ)) (𝓝 0)))

/-- **Deterministic connector step preservation (`stepCoupling_connect`)**:
if `StepPocketCoupling` holds at step `n` with `c_A.done = false` and `¬ c_A.w.ready`,
then `¬ c_P.w.ready` and `StepPocketCoupling` holds at step `n + 1`! -/
theorem stepCoupling_connect {k : ℝ} {s : Side} {M : Curve} {n : ℕ} {c_A c_P : Cursor}
    (hk : ordinary k)
    (hMs : M.Simple) (hMh : halfChord M) (hMf : Disjoint M.realTrace s.ray)
    (hordA : c_A.w.ordered) (hordP : c_P.w.ordered)
    (hoppA : ∀ r : ℝ, 0 ≤ r → avoid k ≤ c_A.w.cum s.opp r)
    (hoppP : ∀ r : ℝ, 0 ≤ r → avoid k ≤ c_P.w.cum s.opp r)
    (hchA_c : ContinuousOn c_A.chart (closure half)) (hchA_m : MapsTo c_A.chart (closure half) (closure half))
    (hchP_c : ContinuousOn c_P.chart (closure half)) (hchP_m : MapsTo c_P.chart (closure half) (closure half))
    (hfinA : c_A.past.finish = c_A.chart (pt 0)) (hfinP : c_P.past.finish = c_P.chart (pt 0))
    (hcp : StepPocketCoupling k s M n c_A c_P)
    (hdfA : c_A.done = false) (hnrA : ¬ c_A.w.ready) :
    ¬ c_P.w.ready ∧ StepPocketCoupling k s M (n + 1) (c_A.step k s) (c_P.step k s) := by
  have hdfP : c_P.done = false := hcp.done_eq.symm.trans hdfA
  obtain ⟨q_n, M_n, hMns, hMnh, hMnf, hqn, hqn_s, hqn_b, hqn0, hqn1, hcomm, hfld, hmk, hcum, hcum0, -⟩ :=
    hcp.active_conj hdfA
  obtain ⟨-, hqM, -, -, -, -, -, -, -⟩ := incident_side_of_free hMs hMh hMf
  have hqM_pc : ContinuousOn (incident M s.sign).chart (closure half) := hqM.2.2.2.2.1.1.1.2
  have hqn_pc : ContinuousOn q_n.chart (closure half) := hqn.2.2.2.2.1.1.1.2
  have hqn_pi : InjOn q_n.chart (closure half) := hqn.2.2.2.2.1.2
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  have hpf := N4_5J.pocket_facts hqn
  have hprop := atReal_realInv_props hqn hqn_s hqn_b hqn0 hqn1
  -- Since `c_A.w.cum s.opp 0 ≥ avoid k > -2` and `¬ c_A.w.ready`, we have `c_A.w.cum s 0 ≤ -2`, hence `c_P.w.cum s 0 ≤ -2`, hence `¬ c_P.w.ready`!
  have hnrP : ¬ c_P.w.ready := by
    have hoppA0 : -2 < c_A.w.cum s.opp 0 := by have := hoppA 0 le_rfl; unfold avoid at this; linarith [hk.1]
    have hA_le : c_A.w.cum s 0 ≤ -2 := by
      by_contra hgt; push_neg at hgt
      apply hnrA; refine ⟨hordA, ?_⟩
      intro hth; rw [N15_1.threshold_iff_cum] at hth
      cases s with
      | left => simp only [Side.opp] at hoppA0; rcases hth with hL | hR <;> linarith
      | right => simp only [Side.opp] at hoppA0; rcases hth with hL | hR <;> linarith
    intro hrP
    have hP_gt : -2 < c_P.w.cum s 0 := by
      by_contra hle; push_neg at hle
      exact hrP.2 ((N15_1.threshold_iff_cum _).2 (by cases s <;> [exact Or.inl hle; exact Or.inr hle]))
    linarith [hcum0]
  refine ⟨hnrP, ?_⟩
  rw [Cursor.step, if_neg (by rw [hdfA]; decide), if_neg hnrA,
      Cursor.step, if_neg (by rw [hdfP]; decide), if_neg hnrP]
  unfold Cursor.connect
  -- On `s.ray`, `x ∈ w.sites s ↔ x ∈ w.marks` for any ordered word!
  have hsites_iff_marks : ∀ (w : Word), w.ordered → ∀ x ∈ s.ray, x ∈ w.sites s ↔ x ∈ w.marks := fun w hw x hx => by
    have hx0 : x ≠ 0 := fun h0 => by rw [h0] at hx; simp [Side.ray] at hx
    constructor
    · rintro ⟨b, hb⟩
      cases s with
      | left =>
        obtain ⟨i, hi⟩ := List.mem_iff_get.1 (show (x, b) ∈ w.left from hb)
        exact Or.inr (Or.inl ⟨i, by simpa [Word.xL, Word.atSide] using congrArg Prod.fst hi⟩)
      | right =>
        obtain ⟨i, hi⟩ := List.mem_iff_get.1 (show (x, b) ∈ w.right from hb)
        exact Or.inr (Or.inr ⟨i, by simpa [Word.xR, Word.atSide] using congrArg Prod.fst hi⟩)
    · intro hm
      rcases hm with rfl | ⟨i, hi⟩ | ⟨i, hi⟩
      · exact (hx0 rfl).elim
      · cases s with
        | left => exact ⟨(w.left.get i).2, by rw [← hi]; exact List.get_mem _ _⟩
        | right => exfalso; have := hw.2.1 i; (try simp [Side.ray, Side.sign] at hx); linarith [hi]
      · cases s with
        | right => exact ⟨(w.right.get i).2, by rw [← hi]; exact List.get_mem _ _⟩
        | left => exfalso; have := hw.2.2.2 i; (try simp [Side.ray, Side.sign] at hx); linarith [hi]
  have hemp_iff : c_A.w.sites s ∩ s.ray = ∅ ↔ c_P.w.sites s ∩ s.ray = ∅ := by
    constructor <;> intro hemp
    · ext x; simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
      intro hxs hxr
      have hmA : q_n.atReal x ∈ c_A.w.marks := (hmk x hxr).1 ((hsites_iff_marks c_P.w hordP x hxr).1 hxs)
      have hqr : q_n.atReal x ∈ s.ray := (hprop.1 x hxr).1
      have : q_n.atReal x ∈ c_A.w.sites s ∩ s.ray := ⟨(hsites_iff_marks c_A.w hordA _ hqr).2 hmA, hqr⟩
      rw [hemp] at this; exact this
    · ext y; simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
      intro hys hyr
      set x := q_n.realInv y
      have hxr : x ∈ s.ray := (hprop.2.2.1 y hyr).1
      have hqy : q_n.atReal x = y := (hprop.2.2.1 y hyr).2
      have hmP : x ∈ c_P.w.marks := (hmk x hxr).2 (hqy.symm ▸ (hsites_iff_marks c_A.w hordA y hyr).1 hys)
      have : x ∈ c_P.w.sites s ∩ s.ray := ⟨(hsites_iff_marks c_P.w hordP x hxr).2 hmP, hxr⟩
      rw [hemp] at this; exact this
  by_cases hempA : c_A.w.sites s ∩ s.ray = ∅
  · have hempP : c_P.w.sites s ∩ s.ray = ∅ := hemp_iff.1 hempA
    simp only [hempA, hempP, ↓reduceIte, Cursor.complete]
    refine ⟨rfl, ?_, ?_, fun h => by simp at h⟩
    · -- `c_A.past.join ((alongRay s).map c_A.chart) = (c_P.past.join ((alongRay s).map c_P.chart)).map q_M.chart`!
      have hray_map : (alongRay s).map q_n.chart = alongRay s := by
        have htr_r : (alongRay s).trace ⊆ closure half := alongRay_trace_sub_closure_half s
        have hst_r : ((alongRay s).map q_n.chart).start = pt 0 := by
          rw [start_map_of_continuousOn hK htr_r hqn_pc, alongRay_start, hqn0]
        have hfn_r : ((alongRay s).map q_n.chart).finish = pole := by
          rw [finish_map_of_continuousOn hK htr_r hqn_pc, alongRay_finish, hqn1]
        have hs_r : ((alongRay s).map q_n.chart).Simple :=
          (N6_4.map_simple_ends hK htr_r hqn_pc hqn_pi (alongRay_simple s)).1
        have htr_eq : ((alongRay s).map q_n.chart).trace = (alongRay s).trace := by
          rw [N4_1.trace_map_compact hK htr_r hqn_pc]
          rw [trace_eq_ends_union_openTrace (alongRay s), alongRay_start, alongRay_finish, alongRay_openTrace]
          rw [image_union, image_pair, hqn0, hqn1]
          have hbase_eq : q_n.chart '' s.physicalRay = s.physicalRay := by
            have := hqn_b; unfold Pocket.base bank at this; rwa [hqn_s] at this
          rw [hbase_eq]
        exact eq_of_simple_trace_ends hs_r (alongRay_simple s) (hst_r.trans (alongRay_start s).symm)
          (hfn_r.trans (alongRay_finish s).symm) htr_eq
      have hseg_eq : ((alongRay s).map c_P.chart).map (incident M s.sign).chart = (alongRay s).map c_A.chart := by
        rw [N17_2Chart.map_map hK hK (alongRay_trace_sub_closure_half s) hchP_c hchP_m hqM_pc,
          ← N17_2Chart.map_congr (alongRay_trace_sub_closure_half s) (fun z hz => hcomm hz),
          ← N17_2Chart.map_map hK hK (alongRay_trace_sub_closure_half s) hqn_pc
            (fun _ hz => pocket_image_sub_closure hqn (mem_image_of_mem _ hz)) hchA_c,
          hray_map]
      rw [map_join_eq hK hcp.past_trace_sub_P
        ((N4_1.trace_map_compact hK (alongRay_trace_sub_closure_half s) hchP_c).le.trans (hchP_m.mono_left (alongRay_trace_sub_closure_half s)).image_subset)
        hqM_pc (by rw [hfinP, start_map_of_continuousOn hK (alongRay_trace_sub_closure_half s) hchP_c, alongRay_start]),
        ← hcp.past_eq, hseg_eq]
    · rw [N42_1JoinGeometry.trace_join (by rw [hfinP, start_map_of_continuousOn hK (alongRay_trace_sub_closure_half s) hchP_c, alongRay_start])]
      exact union_subset hcp.past_trace_sub_P
        ((N4_1.trace_map_compact hK (alongRay_trace_sub_closure_half s) hchP_c).le.trans (hchP_m.mono_left (alongRay_trace_sub_closure_half s)).image_subset)
  · have hempP : c_P.w.sites s ∩ s.ray ≠ ∅ := mt hemp_iff.2 hempA
    simp only [hempA, hempP, ↓reduceIte]
    set x_A := s.sign * sInf (abs '' (c_A.w.sites s ∩ s.ray))
    set x_P := s.sign * sInf (abs '' (c_P.w.sites s ∩ s.ray))
    -- Because `q_n.atReal` is strictly monotone on `s.ray` matching `sites s ∩ s.ray`, `q_n.atReal x_P = x_A`!
    have hmin_A : x_A ∈ c_A.w.sites s ∩ s.ray ∧ ∀ y ∈ c_A.w.sites s ∩ s.ray, |x_A| ≤ |y| := by
      have hneA : (abs '' (c_A.w.sites s ∩ s.ray)).Nonempty := (Set.nonempty_iff_ne_empty.2 hempA).image abs
      have hfinA' : (abs '' (c_A.w.sites s ∩ s.ray)).Finite :=
        ((N4_1.marks_finite c_A.w).subset fun y hy => (hsites_iff_marks c_A.w hordA y hy.2).1 hy.1).image abs
      obtain ⟨m, hm, hmin⟩ := Set.exists_min_image _ id hfinA' hneA
      have hsInf : sInf (abs '' (c_A.w.sites s ∩ s.ray)) = m :=
        le_antisymm (csInf_le ⟨0, by rintro _ ⟨_, -, rfl⟩; exact abs_nonneg _⟩ hm) (le_csInf hneA fun y hy => hmin y hy)
      obtain ⟨y₀, hy₀, rfl⟩ := hm
      have hxA_eq : x_A = y₀ := by
        dsimp [x_A]; rw [hsInf]
        have hy0_pos : 0 < s.sign * y₀ := hy₀.2
        cases s with
        | left => simp [Side.sign] at hy0_pos ⊢; rw [abs_of_neg (by linarith)]; ring
        | right => simp [Side.sign] at hy0_pos ⊢; first | rw [abs_of_pos hy0_pos] | exact hy0_pos.le
      refine ⟨hxA_eq ▸ hy₀, fun y hy => ?_⟩
      rw [hxA_eq]; exact hmin |y| ⟨y, hy, rfl⟩
    have hmin_P : x_P ∈ c_P.w.sites s ∩ s.ray ∧ ∀ y ∈ c_P.w.sites s ∩ s.ray, |x_P| ≤ |y| := by
      have hneP : (abs '' (c_P.w.sites s ∩ s.ray)).Nonempty := (Set.nonempty_iff_ne_empty.2 hempP).image abs
      have hfinP' : (abs '' (c_P.w.sites s ∩ s.ray)).Finite :=
        ((N4_1.marks_finite c_P.w).subset fun y hy => (hsites_iff_marks c_P.w hordP y hy.2).1 hy.1).image abs
      obtain ⟨m, hm, hmin⟩ := Set.exists_min_image _ id hfinP' hneP
      have hsInf : sInf (abs '' (c_P.w.sites s ∩ s.ray)) = m :=
        le_antisymm (csInf_le ⟨0, by rintro _ ⟨_, -, rfl⟩; exact abs_nonneg _⟩ hm) (le_csInf hneP fun y hy => hmin y hy)
      obtain ⟨y₀, hy₀, rfl⟩ := hm
      have hxP_eq : x_P = y₀ := by
        dsimp [x_P]; rw [hsInf]
        have hy0_pos : 0 < s.sign * y₀ := hy₀.2
        cases s with
        | left => simp [Side.sign] at hy0_pos ⊢; rw [abs_of_neg (by linarith)]; ring
        | right => simp [Side.sign] at hy0_pos ⊢; first | rw [abs_of_pos hy0_pos] | exact hy0_pos.le
      refine ⟨hxP_eq ▸ hy₀, fun y hy => ?_⟩
      rw [hxP_eq]; exact hmin |y| ⟨y, hy, rfl⟩
    have hq_xP : q_n.atReal x_P = x_A := by
      have h1 : q_n.atReal x_P ∈ c_A.w.sites s ∩ s.ray :=
        ⟨(hsites_iff_marks c_A.w hordA _ (hprop.1 x_P hmin_P.1.2).1).2
          ((hmk x_P hmin_P.1.2).1 ((hsites_iff_marks c_P.w hordP x_P hmin_P.1.2).1 hmin_P.1.1)),
          (hprop.1 x_P hmin_P.1.2).1⟩
      have h2 : q_n.realInv x_A ∈ c_P.w.sites s ∩ s.ray :=
        ⟨(hsites_iff_marks c_P.w hordP _ (hprop.2.2.1 x_A hmin_A.1.2).1).2
          ((hmk _ (hprop.2.2.1 x_A hmin_A.1.2).1).2 ((hprop.2.2.1 x_A hmin_A.1.2).2.symm ▸
            (hsites_iff_marks c_A.w hordA x_A hmin_A.1.2).1 hmin_A.1.1)),
          (hprop.2.2.1 x_A hmin_A.1.2).1⟩
      have hle1 : |x_A| ≤ |q_n.atReal x_P| := hmin_A.2 _ h1
      have hle2 : |x_P| ≤ |q_n.realInv x_A| := hmin_P.2 _ h2
      have hle2' : |q_n.atReal x_P| ≤ |x_A| := by
        by_contra hgt; push_neg at hgt
        have hlt_inv := (realInv_abs_lt hqn hqn_s hqn_b hqn0 hqn1) hmin_A.1.2 h1.2 hgt
        rw [hprop.2.2.2 x_P hmin_P.1.2] at hlt_inv; linarith
      have habs_eq : |q_n.atReal x_P| = |x_A| := le_antisymm hle2' hle1
      have hsign1 : 0 < s.sign * q_n.atReal x_P := h1.2
      have hsign2 : 0 < s.sign * x_A := hmin_A.1.2
      cases s with
      | left => simp [Side.sign] at hsign1 hsign2; rw [abs_of_neg (by linarith), abs_of_neg (by linarith)] at habs_eq; linarith
      | right => simp [Side.sign] at hsign1 hsign2; rw [abs_of_pos hsign1, abs_of_pos hsign2] at habs_eq; exact habs_eq
    have hq_xP_pt : q_n.chart (realPt x_P) = realPt x_A := by
      rw [(hprop.1 x_P hmin_P.1.2).2, hq_xP]
    -- Build `q_{n+1}` = `translate (-x_A) ∘ q_n ∘ translate x_P` and `M_{n+1} = join (linePiece 0 (-x_A)) (M_n.map (translate (-x_A)))`!
    let M_next : Curve := (linePiece 0 (-x_A)).join (M_n.map (translate (-x_A : ℂ)))
    let dom_next : Window := ⟨(fun z : ℂ => z - (x_A : ℂ)) '' points q_n.dom,
      (Homeomorph.subRight (x_A : ℂ)).isOpenMap _ q_n.dom.isOpen⟩
    let q_next : Pocket :=
      ⟨s, 0, 1, dom_next, translate (-x_A : ℂ) ∘ q_n.chart ∘ translate (x_P : ℂ),
        fun z => q_n.arg (z + (x_P : ℂ))⟩
    -- Prove `linePiece 0 x_P` maps to `linePiece 0 x_A` under `q_n.chart`!
    have hline_map : (linePiece 0 x_P).map q_n.chart = linePiece 0 x_A := by
      have htr_l : (linePiece 0 x_P).trace ⊆ closure half := linePiece_trace_sub_closure_half 0 x_P
      have hxP0 : x_P ≠ 0 := fun h0 => by have := hmin_P.1.2; rw [h0] at this; simp [Side.ray] at this
      have hxA0 : x_A ≠ 0 := fun h0 => by have := hmin_A.1.2; rw [h0] at this; simp [Side.ray] at this
      have hs_l : ((linePiece 0 x_P).map q_n.chart).Simple :=
        (N6_4.map_simple_ends hK htr_l hqn_pc hqn_pi (linePiece_simple hxP0.symm)).1
      have hst_l : ((linePiece 0 x_P).map q_n.chart).start = pt 0 := by
        rw [start_map_of_continuousOn hK htr_l hqn_pc, linePiece_start]; exact hqn0
      have hfn_l : ((linePiece 0 x_P).map q_n.chart).finish = realPt x_A := by
        rw [finish_map_of_continuousOn hK htr_l hqn_pc, linePiece_finish, hq_xP_pt]
      have htr_eq : ((linePiece 0 x_P).map q_n.chart).trace = (linePiece 0 x_A).trace := by
        rw [N4_1.trace_map_compact hK htr_l hqn_pc, linePiece_trace, linePiece_trace]
        ext p; constructor
        · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
          simp only [zero_add, sub_zero]
          by_cases ht0 : t = 0
          · subst ht0; rw [zero_mul, show realPt 0 = pt 0 by rfl, hqn0]
            exact ⟨0, unitInterval.zero_mem, by simp [realPt, pt]⟩
          · have htx_r : t * x_P ∈ s.ray := by
              show 0 < s.sign * (t * x_P); rw [mul_left_comm]
              exact mul_pos (lt_of_le_of_ne ht.1 (Ne.symm ht0)) hmin_P.1.2
            have hle : |q_n.atReal (t * x_P)| ≤ |x_A| := by
              rcases lt_or_eq_of_le ht.2 with ht1 | rfl
              · rw [← hq_xP]
                exact ((atReal_abs_lt hqn hqn_s hqn_b hqn0 hqn1) htx_r hmin_P.1.2 (by
                  rw [abs_mul, abs_of_pos (lt_of_le_of_ne ht.1 (Ne.symm ht0))]
                  exact mul_lt_of_lt_one_left (abs_pos.2 hxP0) ht1)).le
              · rw [one_mul, hq_xP]
            have hrat : q_n.atReal (t * x_P) / x_A ∈ unitInterval := by
              have hs1 : 0 < s.sign * q_n.atReal (t * x_P) := (hprop.1 _ htx_r).1
              have hs2 : 0 < s.sign * x_A := hmin_A.1.2
              cases s with
              | left =>
                simp [Side.sign] at hs1 hs2
                rw [abs_of_neg (by linarith), abs_of_neg (by linarith)] at hle
                exact ⟨div_nonneg_of_nonpos (by linarith) (by linarith), (div_le_one_of_neg (by linarith)).2 (by linarith)⟩
              | right =>
                simp [Side.sign] at hs1 hs2
                rw [abs_of_pos hs1, abs_of_pos hs2] at hle
                exact ⟨div_nonneg hs1.le hs2.le, (div_le_one hs2).2 hle⟩
            refine ⟨q_n.atReal (t * x_P) / x_A, hrat, ?_⟩
            show realPt (q_n.atReal (t * x_P) / x_A * x_A) = _
            rw [(hprop.1 _ htx_r).2]; congr 1
            simp [linePiece, div_mul_cancel₀ _ hxA0]
        · rintro ⟨t, ht, rfl⟩
          by_cases ht0 : t = 0
          · subst ht0; exact ⟨pt 0, ⟨0, unitInterval.zero_mem, by simp [linePiece, realPt, pt]⟩, by have := hqn0; simp [linePiece, realPt, pt] at this ⊢; exact this⟩
          · have hty_r : t * x_A ∈ s.ray := by
              show 0 < s.sign * (t * x_A); rw [mul_left_comm]
              exact mul_pos (lt_of_le_of_ne ht.1 (Ne.symm ht0)) hmin_A.1.2
            set u := q_n.realInv (t * x_A)
            have hur : u ∈ s.ray := (hprop.2.2.1 _ hty_r).1
            have hle : |u| ≤ |x_P| := by
              rcases lt_or_eq_of_le ht.2 with ht1 | rfl
              · have := (realInv_abs_lt hqn hqn_s hqn_b hqn0 hqn1) hty_r hmin_A.1.2 (by
                  rw [abs_mul, abs_of_pos (lt_of_le_of_ne ht.1 (Ne.symm ht0))]
                  exact mul_lt_of_lt_one_left (abs_pos.2 hxA0) ht1)
                have e : q_n.realInv x_A = x_P := by rw [← hq_xP]; exact hprop.2.2.2 x_P hmin_P.1.2
                rw [e] at this; exact this.le
              · have e : q_n.realInv x_A = x_P := by rw [← hq_xP]; exact hprop.2.2.2 x_P hmin_P.1.2
                show |q_n.realInv (1 * x_A)| ≤ |x_P|
                rw [one_mul, e]
            have hrat : u / x_P ∈ unitInterval := by
              have hs1 : 0 < s.sign * u := hur; have hs2 : 0 < s.sign * x_P := hmin_P.1.2
              cases s with
              | left =>
                simp [Side.sign] at hs1 hs2
                rw [abs_of_neg (by linarith), abs_of_neg (by linarith)] at hle
                exact ⟨div_nonneg_of_nonpos (by linarith) (by linarith), (div_le_one_of_neg (by linarith)).2 (by linarith)⟩
              | right =>
                simp [Side.sign] at hs1 hs2
                rw [abs_of_pos hs1, abs_of_pos hs2] at hle
                exact ⟨div_nonneg hs1.le hs2.le, (div_le_one hs2).2 hle⟩
            refine ⟨realPt u, ⟨u / x_P, hrat, by simp [linePiece, div_mul_cancel₀ _ hxP0]⟩, ?_⟩
            rw [(hprop.1 u hur).2, (hprop.2.2.1 _ hty_r).2]; simp [linePiece]
      exact eq_of_simple_trace_ends hs_l (linePiece_simple hxA0.symm) (hst_l.trans (linePiece_start 0 x_A).symm)
        (hfn_l.trans (linePiece_finish 0 x_A).symm) htr_eq
    have hpast_eq' : c_A.past.join ((linePiece 0 x_A).map c_A.chart) =
        (c_P.past.join ((linePiece 0 x_P).map c_P.chart)).map (incident M s.sign).chart := by
      have hseg_eq : ((linePiece 0 x_P).map c_P.chart).map (incident M s.sign).chart = (linePiece 0 x_A).map c_A.chart := by
        rw [N17_2Chart.map_map hK hK (linePiece_trace_sub_closure_half 0 x_P) hchP_c hchP_m hqM_pc,
          ← N17_2Chart.map_congr (linePiece_trace_sub_closure_half 0 x_P) (fun z hz => hcomm hz),
          ← N17_2Chart.map_map hK hK (linePiece_trace_sub_closure_half 0 x_P) hqn_pc
            (fun _ hz => pocket_image_sub_closure hqn (mem_image_of_mem _ hz)) hchA_c, hline_map]
      rw [map_join_eq hK hcp.past_trace_sub_P
        ((N4_1.trace_map_compact hK (linePiece_trace_sub_closure_half 0 x_P) hchP_c).le.trans (hchP_m.mono_left (linePiece_trace_sub_closure_half 0 x_P)).image_subset)
        hqM_pc (by rw [hfinP, start_map_of_continuousOn hK (linePiece_trace_sub_closure_half 0 x_P) hchP_c, linePiece_start]; rfl),
        ← hcp.past_eq, hseg_eq]
    have hpast_sub' : (c_P.past.join ((linePiece 0 x_P).map c_P.chart)).trace ⊆ closure half := by
      rw [N42_1JoinGeometry.trace_join (by rw [hfinP, start_map_of_continuousOn hK (linePiece_trace_sub_closure_half 0 x_P) hchP_c, linePiece_start]; rfl)]
      exact union_subset hcp.past_trace_sub_P
        ((N4_1.trace_map_compact hK (linePiece_trace_sub_closure_half 0 x_P) hchP_c).le.trans (hchP_m.mono_left (linePiece_trace_sub_closure_half 0 x_P)).image_subset)
    refine ⟨rfl, hpast_eq', hpast_sub', fun _ => ?_⟩
    -- Verify all properties of `q_next` and `M_next`!
    have hxA_ne : x_A ≠ 0 := fun h0 => by have := hmin_A.1.2; rw [h0] at this; simp [Side.ray] at this
    have hxP_ne : x_P ≠ 0 := fun h0 => by have := hmin_P.1.2; rw [h0] at this; simp [Side.ray] at this
    have hMnext_s : M_next.Simple := by
      have htrM : (M_n.map (translate (-x_A : ℂ))).Simple :=
        (N6_4.map_simple_ends hK hMnh.2.2 (N5_2.continuous_translate _).continuousOn (N5_2L.translate_injective _).injOn hMns).1
      refine N42_1JoinGeometry.simple_join (linePiece_simple (neg_ne_zero.2 hxA_ne).symm) htrM ?_ ?_
      · rw [linePiece_finish, start_map_of_continuousOn hK hMnh.2.2 (N5_2.continuous_translate _).continuousOn, hMnh.1]
        show pt ((-x_A : ℝ) : ℂ) = pt (0 + -(x_A : ℂ))
        rw [zero_add, Complex.ofReal_neg]
      · rintro p ⟨hpL, hpM⟩
        rw [N4_1.trace_map_compact hK hMnh.2.2 (N5_2.continuous_translate _).continuousOn] at hpM
        obtain ⟨q, hqM', rfl⟩ := hpM
        rw [linePiece_trace] at hpL
        obtain ⟨t, ht, htp⟩ := hpL
        have ht_eq : translate (-x_A : ℂ) q = realPt (t * (-x_A)) := by
          rw [← htp]; change realPt (0 + t * (-x_A - 0)) = realPt (t * -x_A); congr 1; ring
        have hq_real : q = realPt ((1 - t) * x_A) := by
          have := congrArg (translate (x_A : ℂ)) ht_eq
          simp only [translate_comp_neg_apply, translate_realPt] at this
          rw [this]; congr 1; ring
        by_cases ht1 : t = 1
        · subst ht1; rw [ht_eq, one_mul, linePiece_finish]
        · exfalso
          have hpos : 0 < 1 - t := sub_pos.2 (lt_of_le_of_ne ht.2 ht1)
          have hmem_ray : (1 - t) * x_A ∈ s.ray := by
            show 0 < s.sign * ((1 - t) * x_A); rw [mul_left_comm]; exact mul_pos hpos hmin_A.1.2
          exact Set.disjoint_left.1 hMnf (show (1 - t) * x_A ∈ M_n.realTrace from by
            show realPt ((1 - t) * x_A) ∈ M_n.trace; rw [← hq_real]; exact hqM') hmem_ray
    have hMnext_h : halfChord M_next := by
      have hjoin_st : (linePiece 0 (-x_A)).finish = (M_n.map (translate (-x_A : ℂ))).start := by
        rw [linePiece_finish, start_map_of_continuousOn hK hMnh.2.2 (N5_2.continuous_translate _).continuousOn, hMnh.1]
        show pt ((-x_A : ℝ) : ℂ) = pt (0 + -(x_A : ℂ))
        rw [zero_add, Complex.ofReal_neg]
      refine ⟨by rw [N31_6.start_join hjoin_st, linePiece_start]; rfl,
        by rw [N31_6.finish_join hjoin_st, finish_map_of_continuousOn hK hMnh.2.2 (N5_2.continuous_translate _).continuousOn, hMnh.2.1]; rfl, ?_⟩
      rw [N42_1JoinGeometry.trace_join hjoin_st]
      exact union_subset (linePiece_trace_sub_closure_half 0 (-x_A))
        ((N4_1.trace_map_compact hK hMnh.2.2 (N5_2.continuous_translate _).continuousOn).le.trans
          (image_subset_iff.2 fun z hz => by
            rw [Set.mem_preimage, ← Complex.ofReal_neg]
            exact mapsTo_translate_closure_half (-x_A) (hMnh.2.2 hz)))
    have hMnext_f : Disjoint M_next.realTrace s.ray := by
      have hjoin_st : (linePiece 0 (-x_A)).finish = (M_n.map (translate (-x_A : ℂ))).start := by
        rw [linePiece_finish, start_map_of_continuousOn hK hMnh.2.2 (N5_2.continuous_translate _).continuousOn, hMnh.1]
        show pt ((-x_A : ℝ) : ℂ) = pt (0 + -(x_A : ℂ))
        rw [zero_add, Complex.ofReal_neg]
      rw [Set.disjoint_left]; intro y hyM hyr
      have hmem : realPt y ∈ M_next.trace := hyM
      rw [N42_1JoinGeometry.trace_join hjoin_st, linePiece_trace] at hmem
      rcases hmem with ⟨t, ht, htp⟩ | htrM
      · have hy_eq : t * (-x_A) = y := by simpa using N61_1.realPt_injective htp
        have h1 : 0 < s.sign * y := hyr
        have h2 : 0 < s.sign * x_A := hmin_A.1.2
        have h3 : s.sign * y = -(t * (s.sign * x_A)) := by rw [← hy_eq]; ring
        have : 0 ≤ t * (s.sign * x_A) := mul_nonneg ht.1 h2.le
        linarith
      · rw [N4_1.trace_map_compact hK hMnh.2.2 (N5_2.continuous_translate _).continuousOn] at htrM
        obtain ⟨q, hqM', hqe⟩ := htrM
        have hq_r : q = realPt (y + x_A) := by
          have := congrArg (translate (x_A : ℂ)) hqe
          rwa [translate_comp_neg_apply, translate_realPt] at this
        have hyx_r : y + x_A ∈ s.ray := by
          show 0 < s.sign * (y + x_A); rw [mul_add]; exact add_pos hyr hmin_A.1.2
        exact Set.disjoint_left.1 hMnf (show realPt (y + x_A) ∈ M_n.trace from hq_r ▸ hqM') hyx_r
    have hqn_next : q_next.ofChord M_next :=
      pocket_ofChord_translate_conj hqn hqn_s hqn_b hqn0 hqn1 hmin_P.1.2 hmin_A.1.2 hq_xP_pt hMns hMnh hMnf rfl hMnext_s hMnext_h hMnext_f
    have hqn_next0 : q_next.chart (pt 0) = pt 0 := by
      change translate (-x_A : ℂ) (q_n.chart (translate (x_P : ℂ) (pt 0))) = pt 0
      rw [show translate (x_P : ℂ) (pt 0) = realPt x_P by
        rw [show pt 0 = realPt 0 from rfl, translate_realPt, zero_add], hq_xP_pt]
      show pt ((x_A : ℂ) + -(x_A : ℂ)) = pt 0
      rw [add_neg_cancel]
    have hqn_next1 : q_next.chart pole = pole := by
      change translate (-x_A : ℂ) (q_n.chart (translate (x_P : ℂ) pole)) = pole
      rw [show translate (x_P : ℂ) pole = pole from rfl, hqn1]; rfl
    have hcomm_next : EqOn ((c_A.chart ∘ translate (x_A : ℂ)) ∘ q_next.chart)
        ((incident M s.sign).chart ∘ (c_P.chart ∘ translate (x_P : ℂ))) (closure half) := fun z hz => by
      change c_A.chart (translate (x_A : ℂ) (translate (-x_A : ℂ) (q_n.chart (translate (x_P : ℂ) z)))) =
        (incident M s.sign).chart (c_P.chart (translate (x_P : ℂ) z))
      rw [translate_comp_neg_apply]; exact hcomm (mapsTo_translate_closure_half x_P hz)
    have hfld_next : q_next.inPocket k (pullAdd hWin (fun z : ℂ => z + (x_A : ℂ)) (fun _ => 0) c_A.h) =
        pullAdd hWin (fun z : ℂ => z + (x_P : ℂ)) (fun _ => 0) c_P.h := by
      rw [← hfld]; unfold Pocket.inPocket coordField
      rw [N4_6FieldCompose.pullAdd_comp (U := hWin) (V := hWin) (W := hWin)
        (g := localCoord q_next.chart) (b := fun z => -chi k * q_next.arg z)
        (show DifferentiableOn ℂ (fun z : ℂ => z + (x_A : ℂ)) H from differentiableOn_id.add (differentiableOn_const _))
        (fun z₁ _ z₂ _ h => add_right_cancel h) (fun z hz => show 0 < (z + (x_A : ℂ)).im by rw [Complex.add_im, Complex.ofReal_im, add_zero]; exact hz) continuousOn_const
        (by
          have hd : DifferentiableOn ℂ (fun z : ℂ => localCoord q_n.chart (z + (x_P : ℂ)) - (x_A : ℂ)) H :=
            (hpf.1.comp (differentiableOn_id.add (differentiableOn_const _)) (fun z hz => show 0 < (z + (x_P : ℂ)).im by rw [Complex.add_im, Complex.ofReal_im, add_zero]; exact hz)).sub (differentiableOn_const _)
          exact hd.congr fun z hz => by
            change value (translate (-x_A : ℂ) (q_n.chart (translate (x_P : ℂ) (pt z)))) = _
            have hne : q_n.chart (pt (z + (x_P : ℂ))) ≠ pole := fun hp => by
              obtain ⟨u, -, hu⟩ := hqn.2.2.2.2.1.1.1.1.2.2.1.1 ⟨z + (x_P : ℂ), show 0 < (z + (x_P : ℂ)).im by rw [Complex.add_im, Complex.ofReal_im, add_zero]; exact hz, rfl⟩
              exact OnePoint.coe_ne_infty u (hu.trans hp)
            rw [show translate (x_P : ℂ) (pt z) = pt (z + (x_P : ℂ)) by rfl, ← N17_2Chart.pt_value hne]
            simp [translate, value, pt, sub_eq_add_neg]
            rfl)
        (fun z₁ hz₁ z₂ hz₂ heq => by
          have h1 : localCoord q_n.chart (z₁ + (x_P : ℂ)) = localCoord q_n.chart (z₂ + (x_P : ℂ)) := by
            have hne1 : q_n.chart (pt (z₁ + (x_P : ℂ))) ≠ pole := fun hp => by
              obtain ⟨u, -, hu⟩ := hqn.2.2.2.2.1.1.1.1.2.2.1.1 ⟨z₁ + (x_P : ℂ), show 0 < (z₁ + (x_P : ℂ)).im by rw [Complex.add_im, Complex.ofReal_im, add_zero]; exact hz₁, rfl⟩; exact OnePoint.coe_ne_infty u (hu.trans hp)
            have hne2 : q_n.chart (pt (z₂ + (x_P : ℂ))) ≠ pole := fun hp => by
              obtain ⟨u, -, hu⟩ := hqn.2.2.2.2.1.1.1.1.2.2.1.1 ⟨z₂ + (x_P : ℂ), show 0 < (z₂ + (x_P : ℂ)).im by rw [Complex.add_im, Complex.ofReal_im, add_zero]; exact hz₂, rfl⟩; exact OnePoint.coe_ne_infty u (hu.trans hp)
            have e1 : localCoord q_next.chart z₁ = localCoord q_n.chart (z₁ + (x_P : ℂ)) - (x_A : ℂ) := by
              change value (translate (-x_A : ℂ) (q_n.chart (pt (z₁ + (x_P : ℂ))))) = _
              rw [← N17_2Chart.pt_value hne1]; simp [translate, value, pt, sub_eq_add_neg] <;> rfl
            have e2 : localCoord q_next.chart z₂ = localCoord q_n.chart (z₂ + (x_P : ℂ)) - (x_A : ℂ) := by
              change value (translate (-x_A : ℂ) (q_n.chart (pt (z₂ + (x_P : ℂ))))) = _
              rw [← N17_2Chart.pt_value hne2]; simp [translate, value, pt, sub_eq_add_neg] <;> rfl
            have heq' : localCoord q_next.chart z₁ = localCoord q_next.chart z₂ := heq
            rw [e1, e2] at heq'; exact sub_left_inj.1 heq'
          exact add_right_cancel (hpf.2.2.1 (show 0 < (z₁ + (x_P : ℂ)).im by rw [Complex.add_im, Complex.ofReal_im, add_zero]; exact hz₁) (show 0 < (z₂ + (x_P : ℂ)).im by rw [Complex.add_im, Complex.ofReal_im, add_zero]; exact hz₂) h1))
        (fun z hz => by
          have hne : q_n.chart (pt (z + (x_P : ℂ))) ≠ pole := fun hp => by
            obtain ⟨u, -, hu⟩ := hqn.2.2.2.2.1.1.1.1.2.2.1.1 ⟨z + (x_P : ℂ), show 0 < (z + (x_P : ℂ)).im by rw [Complex.add_im, Complex.ofReal_im, add_zero]; exact hz, rfl⟩; exact OnePoint.coe_ne_infty u (hu.trans hp)
          change (value (translate (-x_A : ℂ) (q_n.chart (pt (z + (x_P : ℂ)))))).im > 0
          rw [← N17_2Chart.pt_value hne]
          change (localCoord q_n.chart (z + (x_P : ℂ)) + -(x_A : ℂ)).im > 0
          simp only [Complex.add_im, Complex.neg_im, Complex.ofReal_im, neg_zero, add_zero]
          exact hpf.2.1 (show 0 < (z + (x_P : ℂ)).im by rw [Complex.add_im, Complex.ofReal_im, add_zero]; exact hz))
        (continuousOn_const.mul (hpf.2.2.2.2.comp (continuousOn_id.add continuousOn_const) (fun z hz => show 0 < (z + (x_P : ℂ)).im by rw [Complex.add_im, Complex.ofReal_im, add_zero]; exact hz))),
        N4_6FieldCompose.pullAdd_comp (U := hWin) (V := hWin) (W := hWin) hpf.1 hpf.2.2.1 hpf.2.1 (show ContinuousOn (fun z => -chi k * q_n.arg z) H from continuousOn_const.mul hpf.2.2.2.2)
        (show DifferentiableOn ℂ (fun z : ℂ => z + (x_P : ℂ)) H from differentiableOn_id.add (differentiableOn_const _)) (fun z₁ _ z₂ _ h => add_right_cancel h)
        (fun z hz => show 0 < (z + (x_P : ℂ)).im by rw [Complex.add_im, Complex.ofReal_im, add_zero]; exact hz) continuousOn_const]
      refine N14_1.pullAdd_congrOn (fun z hz => ?_) (fun z _ => show 0 + -chi k * q_n.arg (z + (x_P : ℂ)) = -chi k * q_n.arg (z + (x_P : ℂ)) + 0 by rw [zero_add, add_zero]) c_A.h
      have hne : q_n.chart (pt (z + (x_P : ℂ))) ≠ pole := fun hp => by
        obtain ⟨u, -, hu⟩ := hqn.2.2.2.2.1.1.1.1.2.2.1.1 ⟨z + (x_P : ℂ), show 0 < (z + (x_P : ℂ)).im by rw [Complex.add_im, Complex.ofReal_im, add_zero]; exact hz, rfl⟩; exact OnePoint.coe_ne_infty u (hu.trans hp)
      change value (translate (-x_A : ℂ) (q_n.chart (pt (z + (x_P : ℂ))))) + (x_A : ℂ) = value (q_n.chart (pt (z + (x_P : ℂ))))
      obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.1 hne
      rw [← hw]
      show (w + -(x_A : ℂ)) + (x_A : ℂ) = w
      exact neg_add_cancel_right w _
    -- Word marks & cumulative match for `atNewRoot`:
    have hatReal_next : ∀ x : ℝ, x + x_P ∈ s.ray → q_next.atReal x = q_n.atReal (x + x_P) - x_A := fun x hx => by
      unfold Pocket.atReal
      rw [show q_next.chart (realPt x) = translate (-x_A : ℂ) (q_n.chart (realPt (x + x_P))) from by
        show translate (-x_A : ℂ) (q_n.chart (translate (x_P : ℂ) (realPt x))) = _
        rw [translate_realPt]]
      rw [(hprop.1 _ hx).2]; simp [translate, realPt, value, pt, sub_eq_add_neg] <;> rfl
    have hmk_next : ∀ x ∈ s.ray, x ∈ (c_P.w.atNewRoot k x_P).marks ↔ q_next.atReal x ∈ (c_A.w.atNewRoot k x_A).marks := fun x hx => by
      have hxp : x + x_P ∈ s.ray := by show 0 < s.sign * (x + x_P); rw [mul_add]; exact add_pos hx hmin_P.1.2
      have hqa : q_next.atReal x + x_A = q_n.atReal (x + x_P) := by rw [hatReal_next x hxp]; ring
      have hx0 : x ≠ 0 := fun h0 => by rw [h0] at hx; simp [Side.ray] at hx
      have hqr : q_next.atReal x ∈ s.ray :=
        (atReal_realInv_props hqn_next rfl (pocket_ofChord_translate_conj_base hqn hqn_s hqn_b hqn0 hqn1 hmin_P.1.2 hmin_A.1.2 hq_xP_pt) hqn_next0 hqn_next1).1 x hx |>.1
      have hqr0 : q_next.atReal x ≠ 0 := fun h0 => by rw [h0] at hqr; simp [Side.ray] at hqr
      rw [mem_marks_atNewRoot_iff_jump c_P.w x_P x hx0,
          mem_marks_atNewRoot_iff_jump c_A.w x_A (q_next.atReal x) hqr0, hqa]
      -- A point `z ∈ s.ray` is in `jumpSet (w.heights k) (marksF w)` iff `w.cum s` jumps at `|z|`!
      -- Since `q_n.atReal` is a homeomorphism `s.ray ≃ₜ s.ray` with `c_P.w.cum s |u| = c_A.w.cum s |q_n.atReal u|`,
      -- `x + x_P` is a genuine jump of `c_P.w` iff `q_n.atReal (x + x_P)` is a genuine jump of `c_A.w`!
      have hjump_iff : ∀ (w : Word) (hw : w.ordered) (z : ℝ) (hz : z ∈ s.ray),
          z ∈ InteractingSLE.PiecewiseConstantBoundaryData.jumpSet (w.heights k) (N7_1H.marksF w) ↔
            ∀ ε > 0, ∃ u₁ ∈ s.ray, ∃ u₂ ∈ s.ray, |u₁ - z| < ε ∧ |u₂ - z| < ε ∧ w.cum s |u₁| ≠ w.cum s |u₂| := fun w hw z hz => by
        constructor
        · intro hzj ε hε
          have hne_lim := (Finset.mem_filter.1 hzj).2
          have hfin_m := N4_1.marks_finite w
          obtain ⟨δ, hδ, hδ_lt, hno⟩ : ∃ δ > 0, δ < ε ∧ ∀ r ∈ Ioo (0 : ℝ) δ,
              z - r ∈ s.ray ∧ z + r ∈ s.ray ∧ z - r ∉ w.marks ∧ z + r ∉ w.marks := by
            have hz_pos : 0 < |z| := abs_pos.2 fun h0 => by rw [h0] at hz; simp [Side.ray] at hz
            have hfin_d : ((fun m => |m - z|) '' w.marks ∩ Ioi 0).Finite := (hfin_m.image _).inter_of_left _
            obtain ⟨δ₁, hδ₁, hδ₁_no⟩ : ∃ δ₁ > 0, ∀ m ∈ w.marks, m ≠ z → δ₁ ≤ |m - z| := by
              by_cases hne : ((fun m => |m - z|) '' w.marks ∩ Ioi 0).Nonempty
              · obtain ⟨d, hd, hmin⟩ := hfin_d.exists_minimalFor id _ hne
                exact ⟨d, hd.2, fun m hm hmz => by
                  by_contra hlt; push_neg at hlt
                  exact (not_lt_of_ge (hmin ⟨⟨m, hm, rfl⟩, abs_pos.2 (sub_ne_zero.2 hmz)⟩ hlt.le)) hlt⟩
              · rw [Set.not_nonempty_iff_eq_empty] at hne
                exact ⟨1, one_pos, fun m hm hmz => by
                  have : |m - z| ∈ (fun m => |m - z|) '' w.marks ∩ Ioi 0 := ⟨⟨m, hm, rfl⟩, abs_pos.2 (sub_ne_zero.2 hmz)⟩
                  rw [hne] at this; exact this.elim⟩
            refine ⟨min (min ε |z|) δ₁ / 2, by positivity, by linarith [min_le_left ε |z|, min_le_left (min ε |z|) δ₁], fun r hr => ?_⟩
            have hr1 : r < |z| := hr.2.trans_le (by linarith [min_le_right ε |z|, min_le_left (min ε |z|) δ₁])
            have hr2 : r < δ₁ := hr.2.trans_le (by linarith [min_le_right (min ε |z|) δ₁])
            refine ⟨?_, ?_, fun hm => by linarith [hδ₁_no _ hm (by intro h; linarith [hr.1]), show |(z - r) - z| = r by rw [sub_sub_cancel_left, abs_neg, abs_of_pos hr.1]],
              fun hm => by linarith [hδ₁_no _ hm (by intro h; linarith [hr.1]), show |(z + r) - z| = r by rw [add_sub_cancel_left, abs_of_pos hr.1]]⟩
            · cases s <;> simp [Side.ray, Side.sign] at hz ⊢ <;> [(have hab := abs_of_neg hz); (have hab := abs_of_pos hz)] <;> linarith [hr.1]
            · cases s <;> simp [Side.ray, Side.sign] at hz ⊢ <;> [(have hab := abs_of_neg hz); (have hab := abs_of_pos hz)] <;> linarith [hr.1]
          refine ⟨z - δ / 2, (hno (δ / 2) ⟨half_pos hδ, half_lt_self hδ⟩).1,
            z + δ / 2, (hno (δ / 2) ⟨half_pos hδ, half_lt_self hδ⟩).2.1,
            by rw [sub_sub_cancel_left, abs_neg, abs_of_pos (half_pos hδ)]; linarith,
            by rw [add_sub_cancel_left, abs_of_pos (half_pos hδ)]; linarith, fun hceq => hne_lim ?_⟩
          have hl : InteractingSLE.PiecewiseConstantBoundaryData.leftLim (w.heights k) z = w.heights k (z - δ / 2) := by
            have hconst : ∀ y ∈ Ioo (z - δ) z, w.heights k y = w.heights k (z - δ / 2) := fun y hy => by
              have hyr : y ∈ s.ray := (hno (z - y) ⟨by linarith [hy.2], by linarith [hy.1]⟩).1 |> fun h => by rwa [sub_sub_cancel] at h
              have hynm : y ∉ w.marks := (hno (z - y) ⟨by linarith [hy.2], by linarith [hy.1]⟩).2.2.1 |> fun h => by rwa [sub_sub_cancel] at h
              rw [N42_1ConnectorRead.heights_side hw k hyr hynm,
                  N42_1ConnectorRead.heights_side hw k (hno _ ⟨half_pos hδ, half_lt_self hδ⟩).1 (hno _ ⟨half_pos hδ, half_lt_self hδ⟩).2.2.1]
              congr 1; congr 1
              -- Both `y` and `z - δ / 2` lie in `(z - δ, z)` which contains no marks of `w`!
              cases le_total |y| |z - δ / 2| with
              | inl hle =>
                refine cum_const_of_noMarks_Ioc hw s (abs_nonneg _) hle fun u hu1 hu2 hm => ?_
                have hsr : s.sign * u ∈ Ioo (z - δ) z := by
                  cases s with
                  | left => have hz1 : z < 0 := by simpa [Side.ray, Side.sign] using hz
                            have hy1 : y < 0 := by simpa [Side.ray, Side.sign] using hyr
                            have hz2 : z - δ / 2 < 0 := by simpa [Side.ray, Side.sign] using (hno _ ⟨half_pos hδ, half_lt_self hδ⟩).1
                            rw [abs_of_neg hy1] at hu1; rw [abs_of_neg hz2] at hu2; simp [Side.sign]; constructor <;> linarith [hy.1, hy.2]
                  | right => have hz1 : 0 < z := by simpa [Side.ray, Side.sign] using hz
                             have hy1 : 0 < y := by simpa [Side.ray, Side.sign] using hyr
                             have hz2 : 0 < z - δ / 2 := by simpa [Side.ray, Side.sign] using (hno _ ⟨half_pos hδ, half_lt_self hδ⟩).1
                             rw [abs_of_pos hy1] at hu1; rw [abs_of_pos hz2] at hu2; simp [Side.sign]; constructor <;> linarith [hy.1, hy.2]
                exact (hno (z - s.sign * u) ⟨by linarith [hsr.2], by linarith [hsr.1]⟩).2.2.1 (by rwa [sub_sub_cancel])
              | inr hle =>
                refine (cum_const_of_noMarks_Ioc hw s (abs_nonneg _) hle fun u hu1 hu2 hm => ?_).symm
                have hsr : s.sign * u ∈ Ioo (z - δ) z := by
                  cases s with
                  | left => have hy1 : y < 0 := by simpa [Side.ray, Side.sign] using hyr
                            have hz2 : z - δ / 2 < 0 := by simpa [Side.ray, Side.sign] using (hno _ ⟨half_pos hδ, half_lt_self hδ⟩).1
                            rw [abs_of_neg hy1] at hu2; rw [abs_of_neg hz2] at hu1; simp [Side.sign]; constructor <;> linarith [hy.1, hy.2]
                  | right => have hy1 : 0 < y := by simpa [Side.ray, Side.sign] using hyr
                             have hz2 : 0 < z - δ / 2 := by simpa [Side.ray, Side.sign] using (hno _ ⟨half_pos hδ, half_lt_self hδ⟩).1
                             rw [abs_of_pos hy1] at hu2; rw [abs_of_pos hz2] at hu1; simp [Side.sign]; constructor <;> linarith [hy.1, hy.2]
                exact (hno (z - s.sign * u) ⟨by linarith [hsr.2], by linarith [hsr.1]⟩).2.2.1 (by rwa [sub_sub_cancel])
            unfold InteractingSLE.PiecewiseConstantBoundaryData.leftLim; exact (show Filter.Tendsto (w.heights k) (𝓝[Iio z] z) (𝓝 (w.heights k (z - δ / 2))) from tendsto_const_nhds.congr' (eventually_nhdsWithin_iff.2 (Metric.eventually_nhds_iff.2 ⟨δ, hδ, fun y hy (hylt : y ∈ Iio z) =>
              (hconst y ⟨by linarith [(abs_lt.1 (Real.dist_eq y z ▸ hy)).1], hylt⟩).symm⟩))).limUnder_eq
          have hr : InteractingSLE.PiecewiseConstantBoundaryData.rightLim (w.heights k) z = w.heights k (z + δ / 2) := by
            have hconst : ∀ y ∈ Ioo z (z + δ), w.heights k y = w.heights k (z + δ / 2) := fun y hy => by
              have hyr : y ∈ s.ray := (hno (y - z) ⟨by linarith [hy.1], by linarith [hy.2]⟩).2.1 |> fun h => by rwa [add_sub_cancel] at h
              have hynm : y ∉ w.marks := (hno (y - z) ⟨by linarith [hy.1], by linarith [hy.2]⟩).2.2.2 |> fun h => by rwa [add_sub_cancel] at h
              rw [N42_1ConnectorRead.heights_side hw k hyr hynm,
                  N42_1ConnectorRead.heights_side hw k (hno _ ⟨half_pos hδ, half_lt_self hδ⟩).2.1 (hno _ ⟨half_pos hδ, half_lt_self hδ⟩).2.2.2]
              congr 1; congr 1
              cases le_total |y| |z + δ / 2| with
              | inl hle =>
                refine cum_const_of_noMarks_Ioc hw s (abs_nonneg _) hle fun u hu1 hu2 hm => ?_
                have hsr : s.sign * u ∈ Ioo z (z + δ) := by
                  cases s with
                  | left => have hy1 : y < 0 := by simpa [Side.ray, Side.sign] using hyr
                            have hz2 : z + δ / 2 < 0 := by simpa [Side.ray, Side.sign] using (hno _ ⟨half_pos hδ, half_lt_self hδ⟩).2.1
                            rw [abs_of_neg hy1] at hu1; rw [abs_of_neg hz2] at hu2; simp [Side.sign]; constructor <;> linarith [hy.1, hy.2]
                  | right => have hy1 : 0 < y := by simpa [Side.ray, Side.sign] using hyr
                             have hz2 : 0 < z + δ / 2 := by simpa [Side.ray, Side.sign] using (hno _ ⟨half_pos hδ, half_lt_self hδ⟩).2.1
                             rw [abs_of_pos hy1] at hu1; rw [abs_of_pos hz2] at hu2; simp [Side.sign]; constructor <;> linarith [hy.1, hy.2]
                exact (hno (s.sign * u - z) ⟨by linarith [hsr.1], by linarith [hsr.2]⟩).2.2.2 (by rwa [add_sub_cancel])
              | inr hle =>
                refine (cum_const_of_noMarks_Ioc hw s (abs_nonneg _) hle fun u hu1 hu2 hm => ?_).symm
                have hsr : s.sign * u ∈ Ioo z (z + δ) := by
                  cases s with
                  | left => have hy1 : y < 0 := by simpa [Side.ray, Side.sign] using hyr
                            have hz2 : z + δ / 2 < 0 := by simpa [Side.ray, Side.sign] using (hno _ ⟨half_pos hδ, half_lt_self hδ⟩).2.1
                            rw [abs_of_neg hy1] at hu2; rw [abs_of_neg hz2] at hu1; simp [Side.sign]; constructor <;> linarith [hy.1, hy.2]
                  | right => have hy1 : 0 < y := by simpa [Side.ray, Side.sign] using hyr
                             have hz2 : 0 < z + δ / 2 := by simpa [Side.ray, Side.sign] using (hno _ ⟨half_pos hδ, half_lt_self hδ⟩).2.1
                             rw [abs_of_pos hy1] at hu2; rw [abs_of_pos hz2] at hu1; simp [Side.sign]; constructor <;> linarith [hy.1, hy.2]
                exact (hno (s.sign * u - z) ⟨by linarith [hsr.1], by linarith [hsr.2]⟩).2.2.2 (by rwa [add_sub_cancel])
            unfold InteractingSLE.PiecewiseConstantBoundaryData.rightLim; exact (show Filter.Tendsto (w.heights k) (𝓝[Ioi z] z) (𝓝 (w.heights k (z + δ / 2))) from tendsto_const_nhds.congr' (eventually_nhdsWithin_iff.2 (Metric.eventually_nhds_iff.2 ⟨δ, hδ, fun y hy (hygt : y ∈ Ioi z) =>
              (hconst y ⟨hygt, by linarith [(abs_lt.1 (Real.dist_eq y z ▸ hy)).2]⟩).symm⟩))).limUnder_eq
          rw [hl, hr, N42_1ConnectorRead.heights_side hw k (hno _ ⟨half_pos hδ, half_lt_self hδ⟩).1 (hno _ ⟨half_pos hδ, half_lt_self hδ⟩).2.2.1,
              N42_1ConnectorRead.heights_side hw k (hno _ ⟨half_pos hδ, half_lt_self hδ⟩).2.1 (hno _ ⟨half_pos hδ, half_lt_self hδ⟩).2.2.2, hceq]
        · intro hall
          by_contra hnot
          have hzm : z ∈ N7_1H.marksF w → InteractingSLE.PiecewiseConstantBoundaryData.leftLim (w.heights k) z = InteractingSLE.PiecewiseConstantBoundaryData.rightLim (w.heights k) z := fun hm =>
            not_not.1 fun hne => hnot (Finset.mem_filter.2 ⟨hm, hne⟩)
          -- Away from `jumpSet`, `w.heights k` is locally constant near `z`, so `w.cum s` is locally constant near `|z|`!
          obtain ⟨ε, hε, hconst⟩ : ∃ ε > 0, ∀ u₁ ∈ s.ray, ∀ u₂ ∈ s.ray, |u₁ - z| < ε → |u₂ - z| < ε → w.cum s |u₁| = w.cum s |u₂| := by
            have hfin_m := N4_1.marks_finite w
            have hfin_d : ((fun m => |m - z|) '' w.marks ∩ Ioi 0).Finite := (hfin_m.image _).inter_of_left _
            obtain ⟨δ₁, hδ₁, hδ₁_no⟩ : ∃ δ₁ > 0, ∀ m ∈ w.marks, m ≠ z → δ₁ ≤ |m - z| := by
              by_cases hne : ((fun m => |m - z|) '' w.marks ∩ Ioi 0).Nonempty
              · obtain ⟨d, hd, hmin⟩ := hfin_d.exists_minimalFor id _ hne
                exact ⟨d, hd.2, fun m hm hmz => by
                  by_contra hlt; push_neg at hlt
                  exact (not_lt_of_ge (hmin ⟨⟨m, hm, rfl⟩, abs_pos.2 (sub_ne_zero.2 hmz)⟩ hlt.le)) hlt⟩
              · rw [Set.not_nonempty_iff_eq_empty] at hne
                exact ⟨1, one_pos, fun m hm hmz => by
                  have : |m - z| ∈ (fun m => |m - z|) '' w.marks ∩ Ioi 0 := ⟨⟨m, hm, rfl⟩, abs_pos.2 (sub_ne_zero.2 hmz)⟩
                  rw [hne] at this; exact this.elim⟩
            have hz_pos : 0 < |z| := abs_pos.2 fun h0 => by rw [h0] at hz; simp [Side.ray] at hz
            refine ⟨min δ₁ |z| / 2, by positivity, fun u₁ hu₁ u₂ hu₂ hd₁ hd₂ => ?_⟩
            -- If `z ∉ w.marks`, no marks in `(z - ε, z + ε)` at all; if `z ∈ w.marks`, `leftLim = rightLim` forces `w.cum` jump at `|z|` to be `0`!
            have hstep : ∀ u ∈ s.ray, |u - z| < min δ₁ |z| / 2 → w.cum s |u| = w.cum s (|z| + min δ₁ |z| / 4) := fun u hu hdu => by
              have hno_u : ∀ m ∈ w.marks, m ≠ z → |u - z| < |m - z| := fun m hm hmz =>
                hdu.trans_le ((half_le_self (by positivity)).trans ((min_le_left _ _).trans (hδ₁_no m hm hmz)))
              by_cases hzm' : z ∈ w.marks
              · have hlr := hzm (by rw [← Finset.mem_coe, N7_1H.coe_marksF]; exact hzm')
                -- Compare via `z - ε/2` and `z + ε/2` where `leftLim = rightLim` gives `w.cum s |z - ε/2| = w.cum s |z + ε/2|`!
                have hpt_eq : w.cum s (|z| - min δ₁ |z| / 4) = w.cum s (|z| + min δ₁ |z| / 4) := by
                  have hzl_r : z - min δ₁ |z| / 4 ∈ s.ray := by
                    cases s <;> simp [Side.ray, Side.sign] at hz ⊢ <;> [(have hab := abs_of_neg hz); (have hab := abs_of_pos hz)] <;>
                      linarith [min_le_right δ₁ |z|, show (0:ℝ) < min δ₁ |z| by positivity]
                  have hzr_r : z + min δ₁ |z| / 4 ∈ s.ray := by
                    cases s <;> simp [Side.ray, Side.sign] at hz ⊢ <;> [(have hab := abs_of_neg hz); (have hab := abs_of_pos hz)] <;>
                      linarith [min_le_right δ₁ |z|, show (0:ℝ) < min δ₁ |z| by positivity]
                  have hzl_nm : z - min δ₁ |z| / 4 ∉ w.marks := fun hm => by
                    have hne : z - min δ₁ |z| / 4 ≠ z := fun h => by linarith [show 0 < min δ₁ |z| / 4 by positivity]
                    have := hδ₁_no _ hm hne
                    rw [sub_sub_cancel_left, abs_neg, abs_of_pos (by positivity)] at this; linarith [min_le_left δ₁ |z|]
                  have hzr_nm : z + min δ₁ |z| / 4 ∉ w.marks := fun hm => by
                    have hne : z + min δ₁ |z| / 4 ≠ z := fun h => by linarith [show 0 < min δ₁ |z| / 4 by positivity]
                    have := hδ₁_no _ hm hne
                    rw [add_sub_cancel_left, abs_of_pos (by positivity)] at this; linarith [min_le_left δ₁ |z|]
                  have hL_eq : InteractingSLE.PiecewiseConstantBoundaryData.leftLim (w.heights k) z = w.heights k (z - min δ₁ |z| / 4) := by
                    unfold InteractingSLE.PiecewiseConstantBoundaryData.leftLim; exact Filter.Tendsto.limUnder_eq (show Filter.Tendsto (w.heights k) (𝓝[Iio z] z) (𝓝 (w.heights k (z - min δ₁ |z| / 4))) from tendsto_const_nhds.congr' (eventually_nhdsWithin_iff.2 (Metric.eventually_nhds_iff.2 ⟨min δ₁ |z| / 2, by positivity, fun y hy (hylt : y ∈ Iio z) => by
                        have hyr : y ∈ s.ray := by
                          have h1 := (abs_lt.1 (Real.dist_eq y z ▸ hy))
                          cases s <;> simp [Side.ray, Side.sign] at hz ⊢ <;> [(have hab := abs_of_neg hz); (have hab := abs_of_pos hz)] <;>
                      linarith [min_le_right δ₁ |z|, show (0:ℝ) < min δ₁ |z| by positivity]
                        have hynm : y ∉ w.marks := fun hm => by
                          have := hδ₁_no _ hm (ne_of_lt hylt); rw [Real.dist_eq] at hy; linarith [min_le_left δ₁ |z|]
                        symm; rw [N42_1ConnectorRead.heights_side hw k hyr hynm, N42_1ConnectorRead.heights_side hw k hzl_r hzl_nm]
                        congr 1; congr 1
                        cases le_total |y| |z - min δ₁ |z| / 4| with
                        | inl hle =>
                          exact cum_const_of_noMarks_Ioc hw s (abs_nonneg _) hle fun r hr1 hr2 hm => by
                            have hsr_ne : s.sign * r ≠ z := by
                              cases s with
                              | left => have hz1 : z < 0 := by simpa [Side.ray, Side.sign] using hz
                                        have h1 : y < 0 := by simpa [Side.ray, Side.sign] using hyr
                                        rw [abs_of_neg h1] at hr1; simp [Side.sign]; linarith [show y < z from hylt]
                              | right => have h2 : 0 < z - min δ₁ |z| / 4 := by simpa [Side.ray, Side.sign] using hzl_r
                                         rw [abs_of_pos h2] at hr2; simp [Side.sign]; linarith [show 0 < min δ₁ |z| / 4 by positivity]
                            have hsr_d : |s.sign * r - z| < δ₁ := by
                              rw [Real.dist_eq] at hy
                              cases s with
                              | left => have h1 : y < 0 := by simpa [Side.ray, Side.sign] using hyr
                                        have h2 : z - min δ₁ |z| / 4 < 0 := by simpa [Side.ray, Side.sign] using hzl_r
                                        rw [abs_of_neg h1] at hr1; rw [abs_of_neg h2] at hr2; simp [Side.sign]
                                        rw [abs_lt]; constructor <;> linarith [(abs_lt.1 hy).1, (abs_lt.1 hy).2, min_le_left δ₁ |z|]
                              | right => have h1 : 0 < y := by simpa [Side.ray, Side.sign] using hyr
                                         have h2 : 0 < z - min δ₁ |z| / 4 := by simpa [Side.ray, Side.sign] using hzl_r
                                         rw [abs_of_pos h1] at hr1; rw [abs_of_pos h2] at hr2; simp [Side.sign]
                                         rw [abs_lt]; constructor <;> linarith [(abs_lt.1 hy).1, (abs_lt.1 hy).2, min_le_left δ₁ |z|]
                            linarith [hδ₁_no _ hm hsr_ne]
                        | inr hle =>
                          exact (cum_const_of_noMarks_Ioc hw s (abs_nonneg _) hle fun r hr1 hr2 hm => by
                            have hsr_ne : s.sign * r ≠ z := by
                              cases s with
                              | left => have h2 : z - min δ₁ |z| / 4 < 0 := by simpa [Side.ray, Side.sign] using hzl_r
                                        rw [abs_of_neg h2] at hr1; simp [Side.sign]; linarith [show 0 < min δ₁ |z| / 4 by positivity]
                              | right => have h1 : 0 < y := by simpa [Side.ray, Side.sign] using hyr
                                         rw [abs_of_pos h1] at hr2; simp [Side.sign]; linarith [show y < z from hylt]
                            have hsr_d : |s.sign * r - z| < δ₁ := by
                              rw [Real.dist_eq] at hy
                              cases s with
                              | left => have h1 : y < 0 := by simpa [Side.ray, Side.sign] using hyr
                                        have h2 : z - min δ₁ |z| / 4 < 0 := by simpa [Side.ray, Side.sign] using hzl_r
                                        rw [abs_of_neg h1] at hr2; rw [abs_of_neg h2] at hr1; simp [Side.sign]
                                        rw [abs_lt]; constructor <;> linarith [(abs_lt.1 hy).1, (abs_lt.1 hy).2, min_le_left δ₁ |z|]
                              | right => have h1 : 0 < y := by simpa [Side.ray, Side.sign] using hyr
                                         have h2 : 0 < z - min δ₁ |z| / 4 := by simpa [Side.ray, Side.sign] using hzl_r
                                         rw [abs_of_pos h1] at hr2; rw [abs_of_pos h2] at hr1; simp [Side.sign]
                                         rw [abs_lt]; constructor <;> linarith [(abs_lt.1 hy).1, (abs_lt.1 hy).2, min_le_left δ₁ |z|]
                            linarith [hδ₁_no _ hm hsr_ne]).symm⟩)))
                  have hR_eq : InteractingSLE.PiecewiseConstantBoundaryData.rightLim (w.heights k) z = w.heights k (z + min δ₁ |z| / 4) := by
                    unfold InteractingSLE.PiecewiseConstantBoundaryData.rightLim; exact Filter.Tendsto.limUnder_eq (show Filter.Tendsto (w.heights k) (𝓝[Ioi z] z) (𝓝 (w.heights k (z + min δ₁ |z| / 4))) from tendsto_const_nhds.congr' (eventually_nhdsWithin_iff.2 (Metric.eventually_nhds_iff.2 ⟨min δ₁ |z| / 2, by positivity, fun y hy (hygt : y ∈ Ioi z) => by
                        have hyr : y ∈ s.ray := by
                          have h1 := (abs_lt.1 (Real.dist_eq y z ▸ hy))
                          cases s <;> simp [Side.ray, Side.sign] at hz ⊢ <;> [(have hab := abs_of_neg hz); (have hab := abs_of_pos hz)] <;>
                      linarith [min_le_right δ₁ |z|, show (0:ℝ) < min δ₁ |z| by positivity]
                        have hynm : y ∉ w.marks := fun hm => by
                          have := hδ₁_no _ hm (ne_of_gt hygt); rw [Real.dist_eq] at hy; linarith [min_le_left δ₁ |z|]
                        symm; rw [N42_1ConnectorRead.heights_side hw k hyr hynm, N42_1ConnectorRead.heights_side hw k hzr_r hzr_nm]
                        congr 1; congr 1
                        cases le_total |y| |z + min δ₁ |z| / 4| with
                        | inl hle =>
                          exact cum_const_of_noMarks_Ioc hw s (abs_nonneg _) hle fun r hr1 hr2 hm => by
                            have hsr_ne : s.sign * r ≠ z := by
                              cases s with
                              | left => have h2 : z + min δ₁ |z| / 4 < 0 := by simpa [Side.ray, Side.sign] using hzr_r
                                        rw [abs_of_neg h2] at hr2; simp [Side.sign]; linarith [show 0 < min δ₁ |z| / 4 by positivity]
                              | right => have h1 : 0 < y := by simpa [Side.ray, Side.sign] using hyr
                                         rw [abs_of_pos h1] at hr1; simp [Side.sign]; linarith [show z < y from hygt]
                            have hsr_d : |s.sign * r - z| < δ₁ := by
                              rw [Real.dist_eq] at hy
                              cases s with
                              | left => have h1 : y < 0 := by simpa [Side.ray, Side.sign] using hyr
                                        have h2 : z + min δ₁ |z| / 4 < 0 := by simpa [Side.ray, Side.sign] using hzr_r
                                        rw [abs_of_neg h1] at hr1; rw [abs_of_neg h2] at hr2; simp [Side.sign]
                                        rw [abs_lt]; constructor <;> linarith [(abs_lt.1 hy).1, (abs_lt.1 hy).2, min_le_left δ₁ |z|]
                              | right => have h1 : 0 < y := by simpa [Side.ray, Side.sign] using hyr
                                         have h2 : 0 < z + min δ₁ |z| / 4 := by simpa [Side.ray, Side.sign] using hzr_r
                                         rw [abs_of_pos h1] at hr1; rw [abs_of_pos h2] at hr2; simp [Side.sign]
                                         rw [abs_lt]; constructor <;> linarith [(abs_lt.1 hy).1, (abs_lt.1 hy).2, min_le_left δ₁ |z|]
                            linarith [hδ₁_no _ hm hsr_ne]
                        | inr hle =>
                          exact (cum_const_of_noMarks_Ioc hw s (abs_nonneg _) hle fun r hr1 hr2 hm => by
                            have hsr_ne : s.sign * r ≠ z := by
                              cases s with
                              | left => have h1 : y < 0 := by simpa [Side.ray, Side.sign] using hyr
                                        rw [abs_of_neg h1] at hr2; simp [Side.sign]; linarith [show z < y from hygt]
                              | right => have h2 : 0 < z + min δ₁ |z| / 4 := by simpa [Side.ray, Side.sign] using hzr_r
                                         rw [abs_of_pos h2] at hr1; simp [Side.sign]; linarith [show 0 < min δ₁ |z| / 4 by positivity]
                            have hsr_d : |s.sign * r - z| < δ₁ := by
                              rw [Real.dist_eq] at hy
                              cases s with
                              | left => have h1 : y < 0 := by simpa [Side.ray, Side.sign] using hyr
                                        have h2 : z + min δ₁ |z| / 4 < 0 := by simpa [Side.ray, Side.sign] using hzr_r
                                        rw [abs_of_neg h1] at hr2; rw [abs_of_neg h2] at hr1; simp [Side.sign]
                                        rw [abs_lt]; constructor <;> linarith [(abs_lt.1 hy).1, (abs_lt.1 hy).2, min_le_left δ₁ |z|]
                              | right => have h1 : 0 < y := by simpa [Side.ray, Side.sign] using hyr
                                         have h2 : 0 < z + min δ₁ |z| / 4 := by simpa [Side.ray, Side.sign] using hzr_r
                                         rw [abs_of_pos h1] at hr2; rw [abs_of_pos h2] at hr1; simp [Side.sign]
                                         rw [abs_lt]; constructor <;> linarith [(abs_lt.1 hy).1, (abs_lt.1 hy).2, min_le_left δ₁ |z|]
                            linarith [hδ₁_no _ hm hsr_ne]).symm⟩)))
                  rw [hL_eq, hR_eq, N42_1ConnectorRead.heights_side hw k hzl_r hzl_nm,
                      N42_1ConnectorRead.heights_side hw k hzr_r hzr_nm] at hlr
                  have hlam : lam k ≠ 0 := (div_pos Real.pi_pos (Real.sqrt_pos.2 hk.1)).ne'
                  have hsne : s.sign * lam k ≠ 0 := mul_ne_zero (by cases s <;> simp [Side.sign]) hlam
                  have hceq : w.cum s |z - min δ₁ |z| / 4| = w.cum s |z + min δ₁ |z| / 4| := by
                    have : s.sign * lam k * (w.cum s |z - min δ₁ |z| / 4| + 1) = s.sign * lam k * (w.cum s |z + min δ₁ |z| / 4| + 1) := by
                      linear_combination hlr
                    linarith [mul_left_cancel₀ hsne this]
                  cases s with
                  | left =>
                    have h1 : z < 0 := by simpa [Side.ray, Side.sign] using hz
                    have h2 : z - min δ₁ |z| / 4 < 0 := by simpa [Side.ray, Side.sign] using hzl_r
                    have h3 : z + min δ₁ |z| / 4 < 0 := by simpa [Side.ray, Side.sign] using hzr_r
                    rw [abs_of_neg h1] at *; rw [abs_of_neg h2, abs_of_neg h3] at hceq
                    have e1 : -(z + min δ₁ (-z) / 4) = -z - min δ₁ (-z) / 4 := by ring
                    have e2 : -(z - min δ₁ (-z) / 4) = -z + min δ₁ (-z) / 4 := by ring
                    rw [e1, e2] at hceq
                    exact hceq.symm
                  | right =>
                    have h1 : 0 < z := by simpa [Side.ray, Side.sign] using hz
                    have h2 : 0 < z - min δ₁ |z| / 4 := by simpa [Side.ray, Side.sign] using hzl_r
                    have h3 : 0 < z + min δ₁ |z| / 4 := by simpa [Side.ray, Side.sign] using hzr_r
                    rw [abs_of_pos h1] at *; rw [abs_of_pos h2, abs_of_pos h3] at hceq; exact hceq
                -- Now split `|u| < |z|` vs `|z| ≤ |u|`:
                rcases lt_or_ge |u| |z| with hlt | hge
                · rw [← hpt_eq]
                  cases le_total |u| (|z| - min δ₁ |z| / 4) with
                  | inl hle =>
                    exact cum_const_of_noMarks_Ioc hw s (abs_nonneg _) hle fun r hr1 hr2 hm => by
                      have hne : s.sign * r ≠ z := by intro h; have := congrArg abs h; rw [abs_mul, N14_1.abs_sign, one_mul, abs_of_pos ((abs_nonneg u).trans_lt hr1)] at this; linarith [show 0 < min δ₁ |z| / 4 by positivity]
                      have hd : |s.sign * r - z| < δ₁ := by
                        cases s <;> simp [Side.sign] at * <;> [have := abs_of_neg (by simpa [Side.ray, Side.sign] using hz : z < 0); have := abs_of_pos (by simpa [Side.ray, Side.sign] using hz : 0 < z)] <;>
                          [have := abs_of_neg (by simpa [Side.ray, Side.sign] using hu : u < 0); have := abs_of_pos (by simpa [Side.ray, Side.sign] using hu : 0 < u)] <;>
                          rw [abs_lt] <;> constructor <;> linarith [(abs_lt.1 hdu).1, (abs_lt.1 hdu).2, min_le_left δ₁ |z|]
                      linarith [hδ₁_no _ hm hne]
                  | inr hle =>
                    exact (cum_const_of_noMarks_Ioc hw s (by linarith [min_le_right δ₁ |z|]) hle fun r hr1 hr2 hm => by
                      have hne : s.sign * r ≠ z := by intro h; have := congrArg abs h; rw [abs_mul, N14_1.abs_sign, one_mul, abs_of_pos (by linarith [min_le_right δ₁ |z|])] at this; linarith
                      have hd : |s.sign * r - z| < δ₁ := by
                        cases s <;> simp [Side.sign] at * <;> [have := abs_of_neg (by simpa [Side.ray, Side.sign] using hz : z < 0); have := abs_of_pos (by simpa [Side.ray, Side.sign] using hz : 0 < z)] <;>
                          [have := abs_of_neg (by simpa [Side.ray, Side.sign] using hu : u < 0); have := abs_of_pos (by simpa [Side.ray, Side.sign] using hu : 0 < u)] <;>
                          rw [abs_lt] <;> constructor <;> linarith [(abs_lt.1 hdu).1, (abs_lt.1 hdu).2, min_le_left δ₁ |z|]
                      linarith [hδ₁_no _ hm hne]).symm
                · cases le_total |u| (|z| + min δ₁ |z| / 4) with
                  | inl hle =>
                    exact cum_const_of_noMarks_Ioc hw s (abs_nonneg _) hle fun r hr1 hr2 hm => by
                      have hne : s.sign * r ≠ z := by intro h; have := congrArg abs h; rw [abs_mul, N14_1.abs_sign, one_mul, abs_of_pos ((abs_nonneg u).trans_lt hr1)] at this; linarith
                      have hd : |s.sign * r - z| < δ₁ := by
                        cases s <;> simp [Side.sign] at * <;> [have := abs_of_neg (by simpa [Side.ray, Side.sign] using hz : z < 0); have := abs_of_pos (by simpa [Side.ray, Side.sign] using hz : 0 < z)] <;>
                          [have := abs_of_neg (by simpa [Side.ray, Side.sign] using hu : u < 0); have := abs_of_pos (by simpa [Side.ray, Side.sign] using hu : 0 < u)] <;>
                          rw [abs_lt] <;> constructor <;> linarith [(abs_lt.1 hdu).1, (abs_lt.1 hdu).2, min_le_left δ₁ |z|]
                      linarith [hδ₁_no _ hm hne]
                  | inr hle =>
                    exact (cum_const_of_noMarks_Ioc hw s (by positivity) hle fun r hr1 hr2 hm => by
                      have hne : s.sign * r ≠ z := by intro h; have := congrArg abs h; rw [abs_mul, N14_1.abs_sign, one_mul, abs_of_pos (lt_of_le_of_lt (by positivity) hr1)] at this; linarith [show 0 < min δ₁ |z| / 4 by positivity]
                      have hd : |s.sign * r - z| < δ₁ := by
                        cases s <;> simp [Side.sign] at * <;> [have := abs_of_neg (by simpa [Side.ray, Side.sign] using hz : z < 0); have := abs_of_pos (by simpa [Side.ray, Side.sign] using hz : 0 < z)] <;>
                          [have := abs_of_neg (by simpa [Side.ray, Side.sign] using hu : u < 0); have := abs_of_pos (by simpa [Side.ray, Side.sign] using hu : 0 < u)] <;>
                          rw [abs_lt] <;> constructor <;> linarith [(abs_lt.1 hdu).1, (abs_lt.1 hdu).2, min_le_left δ₁ |z|]
                      linarith [hδ₁_no _ hm hne]).symm
              · cases le_total |u| (|z| + min δ₁ |z| / 4) with
                | inl hle =>
                  exact cum_const_of_noMarks_Ioc hw s (abs_nonneg _) hle fun r hr1 hr2 hm => by
                    have hne : s.sign * r ≠ z := fun h => hzm' (h ▸ hm)
                    have hd : |s.sign * r - z| < δ₁ := by
                      cases s <;> simp [Side.sign] at * <;> [have := abs_of_neg (by simpa [Side.ray, Side.sign] using hz : z < 0); have := abs_of_pos (by simpa [Side.ray, Side.sign] using hz : 0 < z)] <;>
                        [have := abs_of_neg (by simpa [Side.ray, Side.sign] using hu : u < 0); have := abs_of_pos (by simpa [Side.ray, Side.sign] using hu : 0 < u)] <;>
                        rw [abs_lt] <;> constructor <;> linarith [(abs_lt.1 hdu).1, (abs_lt.1 hdu).2, min_le_left δ₁ |z|]
                    linarith [hδ₁_no _ hm hne]
                | inr hle =>
                  exact (cum_const_of_noMarks_Ioc hw s (by positivity) hle fun r hr1 hr2 hm => by
                    have hne : s.sign * r ≠ z := fun h => hzm' (h ▸ hm)
                    have hd : |s.sign * r - z| < δ₁ := by
                      cases s <;> simp [Side.sign] at * <;> [have := abs_of_neg (by simpa [Side.ray, Side.sign] using hz : z < 0); have := abs_of_pos (by simpa [Side.ray, Side.sign] using hz : 0 < z)] <;>
                        [have := abs_of_neg (by simpa [Side.ray, Side.sign] using hu : u < 0); have := abs_of_pos (by simpa [Side.ray, Side.sign] using hu : 0 < u)] <;>
                        rw [abs_lt] <;> constructor <;> linarith [(abs_lt.1 hdu).1, (abs_lt.1 hdu).2, min_le_left δ₁ |z|]
                    linarith [hδ₁_no _ hm hne]).symm
            exact (hstep u₁ hu₁ hd₁).trans (hstep u₂ hu₂ hd₂).symm
          obtain ⟨u₁, hu₁, u₂, hu₂, hd₁, hd₂, hne⟩ := hall ε hε
          exact hne (hconst u₁ hu₁ u₂ hu₂ hd₁ hd₂)
      rw [hjump_iff c_P.w hordP _ hxp, hjump_iff c_A.w hordA _ ((hprop.1 _ hxp).1)]
      -- Transfer via continuity of `q_n.atReal` and `q_n.realInv` on `s.ray`!
      have hcont_at : ContinuousOn q_n.atReal s.ray := by
        intro u hu
        have h1 : ContinuousWithinAt (fun r : ℝ => (value (q_n.chart (realPt r))).re) s.ray u := by
          have hc1 : ContinuousWithinAt q_n.chart (closure half) (realPt u) := hqn_pc (realPt u) (N9_8.realPt_mem_closure_half u)
          have hne_p : q_n.chart (realPt u) ≠ pole := by rw [(hprop.1 u hu).2]; exact OnePoint.coe_ne_infty _
          exact Complex.continuous_re.continuousAt.comp_continuousWithinAt
            ((N4_5.continuousAt_value hne_p).comp_continuousWithinAt (f := fun r : ℝ => q_n.chart (realPt r))
              (hc1.comp N6_6.isEmbedding_realPt.continuous.continuousWithinAt fun r _ => N9_8.realPt_mem_closure_half r))
        exact h1
      have hcont_inv : ContinuousOn q_n.realInv s.ray := by
        intro u hu
        have h1 : ContinuousOn (InverseOn q_n.chart (closure half)) (q_n.chart '' closure half) :=
          N14_1.continuousOn_inverseOn hK hqn_pc hqn_pi
        have hmem_im : realPt u ∈ q_n.chart '' closure half :=
          ⟨realPt (q_n.realInv u), N9_8.realPt_mem_closure_half _, by rw [(hprop.1 _ (hprop.2.2.1 u hu).1).2, (hprop.2.2.1 u hu).2]⟩
        have hne_p : InverseOn q_n.chart (closure half) (realPt u) ≠ pole := by
          have hinv_eq : InverseOn q_n.chart (closure half) (realPt u) = realPt (q_n.realInv u) := by
            rw [show realPt u = q_n.chart (realPt (q_n.realInv u)) from by
              rw [(hprop.1 _ (hprop.2.2.1 u hu).1).2, (hprop.2.2.1 u hu).2]]
            exact N6_4.inverseOn_self (N9_8.realPt_mem_closure_half _) hqn_pi
          rw [hinv_eq]; exact OnePoint.coe_ne_infty _
        refine (Complex.continuous_re.continuousAt.comp_continuousWithinAt
          ((N4_5.continuousAt_value hne_p).comp_continuousWithinAt (f := fun r : ℝ => InverseOn q_n.chart (closure half) (realPt r))
            ((h1 (realPt u) hmem_im).comp N6_6.isEmbedding_realPt.continuous.continuousWithinAt fun r hr =>
              ⟨realPt (q_n.realInv r), N9_8.realPt_mem_closure_half _, by rw [(hprop.1 _ (hprop.2.2.1 r hr).1).2, (hprop.2.2.1 r hr).2]⟩))).congr
          (fun r hr => rfl) rfl
      constructor
      · intro h ε hε
        obtain ⟨δ, hδ, hδ_sub⟩ := Metric.continuousWithinAt_iff.1 (hcont_at _ hxp) ε hε
        obtain ⟨u₁, hu₁, u₂, hu₂, hd₁, hd₂, hne⟩ := h δ hδ
        refine ⟨q_n.atReal u₁, (hprop.1 u₁ hu₁).1, q_n.atReal u₂, (hprop.1 u₂ hu₂).1,
          by simpa [Real.dist_eq] using hδ_sub hu₁ (by simpa [Real.dist_eq] using hd₁),
          by simpa [Real.dist_eq] using hδ_sub hu₂ (by simpa [Real.dist_eq] using hd₂),
          by rw [← hcum u₁ hu₁, ← hcum u₂ hu₂]; exact hne⟩
      · intro h ε hε
        obtain ⟨δ, hδ, hδ_sub⟩ := Metric.continuousWithinAt_iff.1 (hcont_inv _ (hprop.1 _ hxp).1) ε hε
        obtain ⟨v₁, hv₁, v₂, hv₂, hd₁, hd₂, hne⟩ := h δ hδ
        refine ⟨q_n.realInv v₁, (hprop.2.2.1 v₁ hv₁).1, q_n.realInv v₂, (hprop.2.2.1 v₂ hv₂).1,
          by simpa [Real.dist_eq, hprop.2.2.2 _ hxp] using hδ_sub hv₁ (by simpa [Real.dist_eq] using hd₁),
          by simpa [Real.dist_eq, hprop.2.2.2 _ hxp] using hδ_sub hv₂ (by simpa [Real.dist_eq] using hd₂),
          by rw [hcum _ (hprop.2.2.1 v₁ hv₁).1, hcum _ (hprop.2.2.1 v₂ hv₂).1, (hprop.2.2.1 v₁ hv₁).2, (hprop.2.2.1 v₂ hv₂).2]; exact hne⟩
    have hcum_next : ∀ x ∈ s.ray, (c_P.w.atNewRoot k x_P).cum s |x| = (c_A.w.atNewRoot k x_A).cum s |q_next.atReal x| := fun x hx => by
      have hxp : x + x_P ∈ s.ray := by show 0 < s.sign * (x + x_P); rw [mul_add]; exact add_pos hx hmin_P.1.2
      have hqa : q_next.atReal x + x_A = q_n.atReal (x + x_P) := by rw [hatReal_next x hxp]; ring
      have hqr : q_next.atReal x ∈ s.ray := by
        have h1 : |x_A| < |q_n.atReal (x + x_P)| := by
          rw [← hq_xP]
          exact (atReal_abs_lt hqn hqn_s hqn_b hqn0 hqn1) hmin_P.1.2 hxp (by
            have h1' : 0 < s.sign * x := hx; have h2' : 0 < s.sign * x_P := hmin_P.1.2
            cases s with
            | left => simp [Side.sign] at h1' h2'; rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]; linarith
            | right => simp [Side.sign] at h1' h2'; rw [abs_of_pos h2', abs_of_pos (by linarith)]; linarith)
        rw [hatReal_next x hxp]
        have h2' : 0 < s.sign * x_A := hmin_A.1.2; have h3' : 0 < s.sign * q_n.atReal (x + x_P) := (hprop.1 _ hxp).1
        cases s with
        | left => simp [Side.sign] at h2' h3'; rw [abs_of_neg (by linarith), abs_of_neg (by linarith)] at h1; show 0 < (-1 : ℝ) * _; linarith
        | right => simp [Side.sign] at h2' h3'; rw [abs_of_pos h2', abs_of_pos h3'] at h1; show 0 < (1 : ℝ) * _; linarith
      rw [cum_same_atNewRoot hk.1 hordP hmin_P.1.2 hx,
        cum_same_atNewRoot hk.1 hordA hmin_A.1.2 hqr,
        hqa, hcum (x + x_P) hxp]
    have hcum0_s : (c_P.w.atNewRoot k x_P).cum s 0 = (c_A.w.atNewRoot k x_A).cum s 0 := by
      rw [cum_same_zero_atNewRoot hk.1 hordP hmin_P.1.2,
        cum_same_zero_atNewRoot hk.1 hordA hmin_A.1.2, ← hq_xP, hcum x_P hmin_P.1.2]
    have hcum0_opp : (c_P.w.atNewRoot k x_P).cum s.opp 0 = (c_A.w.atNewRoot k x_A).cum s.opp 0 := by
      -- Immediately on the `s.opp`-side of `x_P` / `x_A` (between `0` and `x_P` / `x_A`), there are NO marks of `c_P.w` / `c_A.w`,
      -- so the height is `c_P.w.cum s 0 = c_A.w.cum s 0`!
      rw [cum_opp_zero_atNewRoot_of_noMarks hk.1 hordP hmin_P.1.2 (fun y hy hyl => fun hm =>
            not_lt_of_ge (hmin_P.2 y ⟨(hsites_iff_marks c_P.w hordP y hy).2 hm, hy⟩) hyl),
        cum_opp_zero_atNewRoot_of_noMarks hk.1 hordA hmin_A.1.2 (fun y hy hyl => fun hm =>
            not_lt_of_ge (hmin_A.2 y ⟨(hsites_iff_marks c_A.w hordA y hy).2 hm, hy⟩) hyl),
        hcum0]
    -- Conformal at `0` on `(-|x_P|/2, |x_P|/2)`!
    refine ⟨q_next, M_next, hMnext_s, hMnext_h, hMnext_f, hqn_next, rfl,
      pocket_ofChord_translate_conj_base hqn hqn_s hqn_b hqn0 hqn1 hmin_P.1.2 hmin_A.1.2 hq_xP_pt,
      hqn_next0, hqn_next1, hcomm_next, hfld_next, hmk_next, hcum_next, hcum0_s, fun _ => ⟨fun d => by
        cases s <;> cases d <;> first | exact hcum0_s | exact hcum0_opp, |x_P| / 2, half_pos (abs_pos.2 hxP_ne), fun x hx => ?_, fun x hx => ?_⟩⟩
    · have hxp : x + x_P ∈ s.ray := by
        have h1 : 0 < s.sign * x_P := hmin_P.1.2
        cases s with
        | left => simp [Side.sign] at h1; rw [abs_of_neg (by linarith)] at hx; show 0 < (-1 : ℝ) * (x + x_P); linarith [hx.1, hx.2]
        | right => simp [Side.sign] at h1; rw [abs_of_pos h1] at hx; show 0 < (1 : ℝ) * (x + x_P); linarith [hx.1, hx.2]
      refine ⟨q_n.atReal (x + x_P) - x_A, ?_, fun hxn => ?_, fun hxp' => ?_⟩
      · rw [show q_next.chart (realPt x) = translate (-x_A : ℂ) (q_n.chart (realPt (x + x_P))) from by
          show translate (-x_A : ℂ) (q_n.chart (translate (x_P : ℂ) (realPt x))) = _
          rw [translate_realPt]]
        rw [(hprop.1 _ hxp).2]; simp [translate, realPt, pt, sub_eq_add_neg] <;> rfl
      · rw [← hq_xP]
        have hlt_s : ∀ {a b : ℝ}, a ∈ s.ray → b ∈ s.ray → |a| < |b| → |q_n.atReal a| < |q_n.atReal b| :=
        fun ha hb h => atReal_abs_lt hqn hqn_s hqn_b hqn0 hqn1 ha hb h
        cases s with
        | left =>
          have h1 : x + x_P < x_P := by linarith
          have h2 : |x_P| < |x + x_P| := by
            have hxP_n : x_P < 0 := by have := hmin_P.1.2; simp [Side.ray, Side.sign] at this; linarith
            rw [abs_of_neg hxP_n, abs_of_neg (by linarith)]; linarith
          have h3 := hlt_s hmin_P.1.2 hxp h2
          have h4 : q_n.atReal x_P < 0 := by have := (hprop.1 _ hmin_P.1.2).1; simp [Side.ray, Side.sign] at this; linarith
          have h5 : q_n.atReal (x + x_P) < 0 := by have := (hprop.1 _ hxp).1; simp [Side.ray, Side.sign] at this; linarith
          rw [abs_of_neg h4, abs_of_neg h5] at h3; linarith
        | right =>
          have h2 : |x + x_P| < |x_P| := by
            have hxP_p : 0 < x_P := by have := hmin_P.1.2; simp [Side.ray, Side.sign] at this; exact this
            have hxp_p : 0 < x + x_P := by have := hxp; simp [Side.ray, Side.sign] at this; exact this
            rw [abs_of_pos hxP_p, abs_of_pos hxp_p]; linarith
          have h3 := hlt_s hxp hmin_P.1.2 h2
          have h4 : 0 < q_n.atReal x_P := by have := (hprop.1 _ hmin_P.1.2).1; simp [Side.ray, Side.sign] at this; exact this
          have h5 : 0 < q_n.atReal (x + x_P) := by have := (hprop.1 _ hxp).1; simp [Side.ray, Side.sign] at this; exact this
          rw [abs_of_pos h4, abs_of_pos h5] at h3; linarith
      · rw [← hq_xP]
        have hlt_s : ∀ {a b : ℝ}, a ∈ s.ray → b ∈ s.ray → |a| < |b| → |q_n.atReal a| < |q_n.atReal b| :=
        fun ha hb h => atReal_abs_lt hqn hqn_s hqn_b hqn0 hqn1 ha hb h
        cases s with
        | left =>
          have h2 : |x + x_P| < |x_P| := by
            have hxP_n : x_P < 0 := by have := hmin_P.1.2; simp [Side.ray, Side.sign] at this; linarith
            have hxp_n : x + x_P < 0 := by have := hxp; simp [Side.ray, Side.sign] at this; linarith
            rw [abs_of_neg hxP_n, abs_of_neg hxp_n]; linarith
          have h3 := hlt_s hxp hmin_P.1.2 h2
          have h4 : q_n.atReal x_P < 0 := by have := (hprop.1 _ hmin_P.1.2).1; simp [Side.ray, Side.sign] at this; linarith
          have h5 : q_n.atReal (x + x_P) < 0 := by have := (hprop.1 _ hxp).1; simp [Side.ray, Side.sign] at this; linarith
          rw [abs_of_neg h4, abs_of_neg h5] at h3; linarith
        | right =>
          have h2 : |x_P| < |x + x_P| := by
            have hxP_p : 0 < x_P := by have := hmin_P.1.2; simp [Side.ray, Side.sign] at this; exact this
            rw [abs_of_pos hxP_p, abs_of_pos (by linarith)]; linarith
          have h3 := hlt_s hmin_P.1.2 hxp h2
          have h4 : 0 < q_n.atReal x_P := by have := (hprop.1 _ hmin_P.1.2).1; simp [Side.ray, Side.sign] at this; exact this
          have h5 : 0 < q_n.atReal (x + x_P) := by have := (hprop.1 _ hxp).1; simp [Side.ray, Side.sign] at this; exact this
          rw [abs_of_pos h4, abs_of_pos h5] at h3; linarith
    · have hxp : x + x_P ∈ s.ray := by
        have h1 : 0 < s.sign * x_P := hmin_P.1.2
        cases s with
        | left => simp [Side.sign] at h1; rw [abs_of_neg (by linarith)] at hx; show 0 < (-1 : ℝ) * (x + x_P); linarith [hx.1, hx.2]
        | right => simp [Side.sign] at h1; rw [abs_of_pos h1] at hx; show 0 < (1 : ℝ) * (x + x_P); linarith [hx.1, hx.2]
      have hcal : Tendsto q_n.arg (𝓝[H] ((x + x_P : ℝ) : ℂ)) (𝓝 0) :=
        hqn.2.2.2.2.2.2.2.2.2.2 (x + x_P) (hqn_s ▸ hxp)
      have hconv : Tendsto (fun z : ℂ => z + (x_P : ℂ)) (𝓝[H] (x : ℂ)) (𝓝[H] ((x + x_P : ℝ) : ℂ)) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨by simpa [Complex.ofReal_add] using (show Continuous (fun z : ℂ => z + (x_P : ℂ)) by fun_prop).continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
          eventually_nhdsWithin_of_forall fun z hz => show 0 < (z + (x_P : ℂ)).im by
            rw [Complex.add_im, Complex.ofReal_im, add_zero]; exact hz⟩
      exact hcal.comp hconv

/-- **Active SLE step preservation (`stepCoupling_active`)**:
if `StepPocketCoupling` holds at step `n` with `c_A.done = false`, `c_A.w.ready`, `c_P.w.ready`,
and `b.path.map q_n.chart = a.path`, then `StepPocketCoupling` holds at step `n + 1`! -/
theorem stepCoupling_active {k : ℝ} {s : Side} {M : Curve} {n : ℕ} {c_A c_P : Cursor}
    (hk : ordinary k)
    (hMs : M.Simple) (hMh : halfChord M) (hMf : Disjoint M.realTrace s.ray)
    (hordA : c_A.w.ordered) (hordP : c_P.w.ordered)
    (hoppA : ∀ r : ℝ, 0 ≤ r → avoid k ≤ c_A.w.cum s.opp r)
    (hoppP : ∀ r : ℝ, 0 ≤ r → avoid k ≤ c_P.w.cum s.opp r)
    (hchA_c : ContinuousOn c_A.chart (closure half)) (hchA_m : MapsTo c_A.chart (closure half) (closure half))
    (hchP_c : ContinuousOn c_P.chart (closure half)) (hchP_m : MapsTo c_P.chart (closure half) (closure half))
    (hfinA : c_A.past.finish = c_A.chart (pt 0)) (hfinP : c_P.past.finish = c_P.chart (pt 0))
    (hcp : StepPocketCoupling k s M n c_A c_P)
    (hdfA : c_A.done = false) (hrdyA : c_A.w.ready) (hrdyP : c_P.w.ready)
    (hga : (sampleStage (k, c_A.w, c_A.h)) ∈ N4_6Gen.Gen)
    (hsa : sampleStage (k, c_A.w, c_A.h) ∈ N2_8Transfer.G8)
    (hposa : 0 < (sampleStage (k, c_A.w, c_A.h)).life)
    (hopp_a : Disjoint (sampleStage (k, c_A.w, c_A.h)).path.realTrace s.opp.ray)
    (hfin_a_ok : (sampleStage (k, c_A.w, c_A.h)).life ≠ ⊤ →
      let a := sampleStage (k, c_A.w, c_A.h)
      let T := a.life.toNNReal
      ¬ (a.reword c_A.w T).ready ∧ (a.reword c_A.w T).ordered ∧
      (∀ i : Fin c_A.w.left.length,
        a.toDrive.left c_A.w i T = -InteractingSLE.MartChar.RealFlow.rightImg
          (fun r => -a.toDrive.realDriver r) (-c_A.w.xL i) T) ∧
      (∀ j : Fin c_A.w.right.length,
        a.toDrive.right c_A.w j T = InteractingSLE.MartChar.RealFlow.rightImg
          a.toDrive.realDriver (c_A.w.xR j) T))
    (hgb : (sampleStage (k, c_P.w, c_P.h)) ∈ N4_6Gen.Gen)
    (hsb : sampleStage (k, c_P.w, c_P.h) ∈ N2_8Transfer.G8)
    (hposb : 0 < (sampleStage (k, c_P.w, c_P.h)).life)
    (hopp_b : Disjoint (sampleStage (k, c_P.w, c_P.h)).path.realTrace s.opp.ray)
    (hfin_b_ok : (sampleStage (k, c_P.w, c_P.h)).life ≠ ⊤ →
      let b := sampleStage (k, c_P.w, c_P.h)
      let T := b.life.toNNReal
      ¬ (b.reword c_P.w T).ready ∧ (b.reword c_P.w T).ordered ∧
      (∀ i : Fin c_P.w.left.length,
        b.toDrive.left c_P.w i T = -InteractingSLE.MartChar.RealFlow.rightImg
          (fun r => -b.toDrive.realDriver r) (-c_P.w.xL i) T) ∧
      (∀ j : Fin c_P.w.right.length,
        b.toDrive.right c_P.w j T = InteractingSLE.MartChar.RealFlow.rightImg
          b.toDrive.realDriver (c_P.w.xR j) T))
    (hmatch_ab : ∀ q_n : Pocket, ∀ M_n : Curve,
      M_n.Simple → halfChord M_n → Disjoint M_n.realTrace s.ray →
      q_n.ofChord M_n → q_n.side = s → q_n.base = s.physicalRay →
      q_n.chart (pt 0) = pt 0 → q_n.chart pole = pole →
      EqOn (c_A.chart ∘ q_n.chart) ((incident M s.sign).chart ∘ c_P.chart) (closure half) →
      (sampleStage (k, c_P.w, c_P.h)).path.map q_n.chart = (sampleStage (k, c_A.w, c_A.h)).path) :
    StepPocketCoupling k s M (n + 1) (c_A.step k s) (c_P.step k s) := by
  have hdfP : c_P.done = false := hcp.done_eq.symm.trans hdfA
  obtain ⟨q_n, M_n, hMns, hMnh, hMnf, hqn, hqn_s, hqn_b, hqn0, hqn1, hcomm, hfld, hmk, hcum, hcum0, -⟩ :=
    hcp.active_conj hdfA
  set a := sampleStage (k, c_A.w, c_A.h)
  set b := sampleStage (k, c_P.w, c_P.h)
  have hla : ZipConj.Lands a c_A.w := fun h =>
    ⟨(hfin_a_ok h).1, (hfin_a_ok h).2.2.1, (hfin_a_ok h).2.2.2⟩
  have hlb : ZipConj.Lands b c_P.w := fun h =>
    ⟨(hfin_b_ok h).1, (hfin_b_ok h).2.2.1, (hfin_b_ok h).2.2.2⟩
  have hab : b.path.map q_n.chart = a.path := hmatch_ab q_n M_n hMns hMnh hMnf hqn hqn_s hqn_b hqn0 hqn1 hcomm
  obtain ⟨-, hqM, -, -, -, -, -, -, -⟩ := incident_side_of_free hMs hMh hMf
  have hqM_pc : ContinuousOn (incident M s.sign).chart (closure half) := hqM.2.2.2.2.1.1.1.2
  have hqn_pc : ContinuousOn q_n.chart (closure half) := hqn.2.2.2.2.1.1.1.2
  have hqn_pi : InjOn q_n.chart (closure half) := hqn.2.2.2.2.1.2
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  have ha_tr : a.path.trace ⊆ closure half := stage_path_trace_sub_closure_half (N4_6Gen.generated_of_mem hga)
  have hb_tr : b.path.trace ⊆ closure half := stage_path_trace_sub_closure_half (N4_6Gen.generated_of_mem hgb)
  have ha_0 : a.path.start = pt 0 := stage_path_start_eq_zero (N4_6Gen.generated_of_mem hga)
  have hb_0 : b.path.start = pt 0 := stage_path_start_eq_zero (N4_6Gen.generated_of_mem hgb)
  -- Past equality `c_A.past.join (a.path.map c_A.chart) = (c_P.past.join (b.path.map c_P.chart)).map q_M.chart`:
  have hpast_eq' : c_A.past.join (a.path.map c_A.chart) =
      (c_P.past.join (b.path.map c_P.chart)).map (incident M s.sign).chart := by
    have hseg_eq : (b.path.map c_P.chart).map (incident M s.sign).chart = a.path.map c_A.chart := by
      rw [N17_2Chart.map_map hK hK hb_tr hchP_c hchP_m hqM_pc,
        ← N17_2Chart.map_congr hb_tr (fun z hz => hcomm hz),
        ← N17_2Chart.map_map hK hK hb_tr hqn_pc
          (fun _ hz => pocket_image_sub_closure hqn (mem_image_of_mem _ hz)) hchA_c, hab]
    rw [map_join_eq hK hcp.past_trace_sub_P
      ((N4_1.trace_map_compact hK hb_tr hchP_c).le.trans (hchP_m.mono_left hb_tr).image_subset) hqM_pc
      (by rw [hfinP, start_map_of_continuousOn hK hb_tr hchP_c, hb_0]),
      ← hcp.past_eq, hseg_eq]
  have hpast_sub' : (c_P.past.join (b.path.map c_P.chart)).trace ⊆ closure half := by
    rw [N42_1JoinGeometry.trace_join (by rw [hfinP, start_map_of_continuousOn hK hb_tr hchP_c, hb_0])]
    exact union_subset hcp.past_trace_sub_P
      ((N4_1.trace_map_compact hK hb_tr hchP_c).le.trans (hchP_m.mono_left hb_tr).image_subset)
  -- `a.life = ⊤ ↔ b.life = ⊤` (via `a.path.finish = pole ↔ b.path.finish = pole`)!
  have hfin_eq : q_n.chart b.path.finish = a.path.finish := by
    rw [← hab, finish_map_of_continuousOn hK hb_tr hqn_pc]
  have htop_iff : a.life = ⊤ ↔ b.life = ⊤ := by
    constructor <;> intro htop
    · by_contra hbf
      have hoppP_gt : ∀ r : ℝ, 0 ≤ r → -2 < c_P.w.cum s.opp r := fun r hr => by
        have := hoppP r hr; unfold avoid at this; linarith [hk.1]
      obtain ⟨x_b, -, hx_bfin, -, -, -⟩ := ZipConj.endpoint_of_gen hgb hsb hposb hopp_b hrdyP.1 hoppP_gt
              hlb hbf
      have ha_fin : a.path.finish = pole := (N42_1InfiniteGeometry.infinite_geometry (N4_6Gen.generated_of_mem hga) (N2_8Transfer.simpleStage_of_mem hsa) htop).2.1
      have hxb_p : realPt x_b = pole := hqn_pi (N9_8.realPt_mem_closure_half x_b) N17_2Chart.pole_mem
        ((hx_bfin.symm ▸ hfin_eq).trans (ha_fin.trans hqn1.symm))
      exact OnePoint.coe_ne_infty _ hxb_p
    · by_contra haf
      have hoppA_gt : ∀ r : ℝ, 0 ≤ r → -2 < c_A.w.cum s.opp r := fun r hr => by
        have := hoppA r hr; unfold avoid at this; linarith [hk.1]
      obtain ⟨x_a, -, hx_afin, -, -, -⟩ := ZipConj.endpoint_of_gen hga hsa hposa hopp_a hrdyA.1 hoppA_gt
              hla haf
      have hb_fin : b.path.finish = pole := (N42_1InfiniteGeometry.infinite_geometry (N4_6Gen.generated_of_mem hgb) (N2_8Transfer.simpleStage_of_mem hsb) htop).2.1
      rw [hb_fin, hqn1, hx_afin] at hfin_eq
      exact OnePoint.coe_ne_infty _ hfin_eq.symm
  rw [Cursor.step, if_neg (by rw [hdfA]; decide), if_pos hrdyA,
      Cursor.step, if_neg (by rw [hdfP]; decide), if_pos hrdyP]
  unfold Cursor.activeStep
  change StepPocketCoupling k s M (n + 1)
    (if a.life = ⊤ then c_A.complete a.path else _)
    (if b.life = ⊤ then c_P.complete b.path else _)
  by_cases htopA : a.life = ⊤
  · have htopB : b.life = ⊤ := htop_iff.1 htopA
    simp only [htopA, htopB, ↓reduceIte, Cursor.complete]
    exact ⟨rfl, hpast_eq', hpast_sub', fun h => by simp at h⟩
  · have htopB : b.life ≠ ⊤ := mt htop_iff.2 htopA
    simp only [htopA, htopB, ↓reduceIte]
    set T_a := a.life.toNNReal
    set T_b := b.life.toNNReal
    have hTa_pos : 0 < T_a := ENNReal.toNNReal_pos hposa.ne' htopA
    have hTb_pos : 0 < T_b := ENNReal.toNNReal_pos hposb.ne' htopB
    have hTa_le : (T_a : ℝ≥0∞) ≤ a.life := (ENNReal.coe_toNNReal htopA).le
    have hTb_le : (T_b : ℝ≥0∞) ≤ b.life := (ENNReal.coe_toNNReal htopB).le
    have hoppA_gt : ∀ r : ℝ, 0 ≤ r → -2 < c_A.w.cum s.opp r := fun r hr => by
      have := hoppA r hr; unfold avoid at this; linarith [hk.1]
    have hoppP_gt : ∀ r : ℝ, 0 ≤ r → -2 < c_P.w.cum s.opp r := fun r hr => by
      have := hoppP r hr; unfold avoid at this; linarith [hk.1]
    obtain ⟨x_a, hxa_r, hxa_fin, hxa_η, hrec_a, -⟩ := ZipConj.endpoint_of_gen hga hsa hposa hopp_a hrdyA.1 hoppA_gt
              hla htopA
    obtain ⟨x_b, hxb_r, hxb_fin, hxb_η, hrec_b, -⟩ := ZipConj.endpoint_of_gen hgb hsb hposb hopp_b hrdyP.1 hoppP_gt
              hlb htopB
    obtain ⟨-, hordA', hLa, hRa⟩ := hfin_a_ok htopA
    obtain ⟨-, hordP', hLb, hRb⟩ := hfin_b_ok htopB
    have hprop := atReal_realInv_props hqn hqn_s hqn_b hqn0 hqn1
    have hq_xb : q_n.atReal x_b = x_a := by
      have h1 : realPt (q_n.atReal x_b) = realPt x_a := by
        rw [← (hprop.1 x_b hxb_r).2, ← hxb_fin, hfin_eq, hxa_fin]
      exact N61_1.realPt_injective h1
    obtain ⟨hrsa, -, hcum_a, -⟩ :=
      ZipConj.recStage_of_gen hga hsa hposa hopp_a hordA hoppA_gt hla htopA
    obtain ⟨hrsb, -, hcum_b, -⟩ :=
      ZipConj.recStage_of_gen hgb hsb hposb hopp_b hordP hoppP_gt hlb htopB
    -- Construct the post-cut pocket `q_next` and curve `M_next` via `a.zipChart T_a` and `b.zipChart T_b`!
    obtain ⟨q_next, M_next, hMns', hMnh', hMnf', hqn', hqn'_s, hqn'_b, hqn'0, hqn'1,
        hcomm_step, hfld_step, hreal_step, hr₀, hconf_step⟩ :=
      ZipConj.exists_conj_pocket (k := k) hqn hqn_s hqn_b hqn0 hqn1 hrsa hrsb hab
    -- Chart commutation: `(c_A.chart ∘ a.zipChart T_a) ∘ q_next.chart = q_M.chart ∘ (c_P.chart ∘ b.zipChart T_b)`!
    have hcomm_next : EqOn ((c_A.chart ∘ a.zipChart T_a) ∘ q_next.chart)
        ((incident M s.sign).chart ∘ (c_P.chart ∘ b.zipChart T_b)) (closure half) := fun z hz => by
      change c_A.chart (a.zipChart T_a (q_next.chart z)) = (incident M s.sign).chart (c_P.chart (b.zipChart T_b z))
      have h1 := hcomm_step hz
      have h2 := hcomm (hrsb.toLiveStage.closed.2.1 hz)
      simp only [Function.comp_apply] at h1 h2
      rw [h1, h2]
    -- Field identity: `q_next.inPocket k (a.active k c_A.h T_a) = b.active k c_P.h T_b`!
    have hfld_next : q_next.inPocket k (a.active k c_A.h T_a) = b.active k c_P.h T_b := by
      rw [← hfld]; exact hfld_step c_A.h
    -- Word correspondence on `s.ray` via `reword_readings_of_force_eq` + `hreal_step`!
    have hmk_next : ∀ x ∈ s.ray, x ∈ (b.reword c_P.w T_b).marks ↔ q_next.atReal x ∈ (a.reword c_A.w T_a).marks := fun x hx =>
      reword_marks_iff_of_zip_conj hordA hordA' hordP hordP' (N4_6Gen.generated_of_mem hga) hga.1.1.1 hga.1.2.1 hTa_pos hTa_le hLa hRa
        (N4_6Gen.generated_of_mem hgb) hgb.1.1.1 hgb.1.2.1 hTb_pos hTb_le hLb hRb hqn hqn_s hqn_b hqn0 hqn1 hqn' hqn'_s hqn'_b hqn'0 hqn'1
        hmk hreal_step x hx
    have hcum_next : ∀ x ∈ s.ray, (b.reword c_P.w T_b).cum s |x| = (a.reword c_A.w T_a).cum s |q_next.atReal x| := fun x hx =>
      reword_cum_eq_of_zip_conj hordA hordA' hordP hordP' (N4_6Gen.generated_of_mem hga) hga.1.1.1 hga.1.2.1 hTa_pos hTa_le hLa hRa
        (N4_6Gen.generated_of_mem hgb) hgb.1.1.1 hgb.1.2.1 hTb_pos hTb_le hLb hRb hqn hqn_s hqn_b hqn0 hqn1 hqn' hqn'_s hqn'_b hqn'0 hqn'1
        hmk hcum hreal_step x hx
    -- Exact `cum` equality at `0` on BOTH sides `s` (by `reword_cum_at_newRecord`) and `s.opp` (both `= 0` on the new active flank)!
    have hcum0_s : (b.reword c_P.w T_b).cum s 0 = (a.reword c_A.w T_a).cum s 0 := by
      have h1 : ZipConj.land b T_b = x_b := by
        unfold ZipConj.land; rw [hxb_η, Complex.ofReal_re]
      have h2 : ZipConj.land a T_a = x_a := by
        unfold ZipConj.land; rw [hxa_η, Complex.ofReal_re]
      rw [hcum_b, hcum_a, h1, h2, ← hq_xb]
      exact hcum x_b hxb_r
    have hcum0_opp : (b.reword c_P.w T_b).cum s.opp 0 = (a.reword c_A.w T_a).cum s.opp 0 := by
      have h1 : (b.reword c_P.w T_b).cum s.opp 0 = 0 :=
        reword_cum_opp_zero_of_newRecord hordP hordP' (N4_6Gen.generated_of_mem hgb) hgb.1.1.1 hgb.1.2.1 hTb_pos hTb_le hLb hRb hrec_b
      have h2 : (a.reword c_A.w T_a).cum s.opp 0 = 0 :=
        reword_cum_opp_zero_of_newRecord hordA hordA' (N4_6Gen.generated_of_mem hga) hga.1.1.1 hga.1.2.1 hTa_pos hTa_le hLa hRa hrec_a
      rw [h1, h2]
    refine ⟨rfl, hpast_eq', hpast_sub', fun _ => ⟨q_next, M_next, hMns', hMnh', hMnf', hqn', hqn'_s, hqn'_b, hqn'0, hqn'1,
      hcomm_next, hfld_next, hmk_next, hcum_next, hcum0_s, fun _ => ⟨fun d => by
        cases s <;> cases d <;> first | exact hcum0_s | exact hcum0_opp, hr₀, hconf_step⟩⟩⟩

/-- A sampled stage of positive life ends away from its start. -/
theorem stage_path_start_ne_finish {a : Stage} (ha : a ∈ N4_6Gen.Gen) (ha8 : a ∈ N2_8Transfer.G8)
    (hpos : 0 < a.life) : a.path.start ≠ a.path.finish := by
  have hg := N4_6Gen.generated_of_mem ha
  have hgood := PathMeasurable.good_of_generated hg
  have hf : a.path.finish = a.endPoint := by
    rw [PathMeasurable.path_eq_raw hgood, N4_3Rep.finish_ofRaw, PathMeasurable.raw_apply,
      if_pos hgood]
    simp [Stage.fromTime]
  rw [stage_path_start_eq_zero hg, hf]
  intro h
  unfold Stage.endPoint at h
  split_ifs at h with hl
  · exact OnePoint.coe_ne_infty _ h
  · have h0 : a.η 0 = 0 := ha8.2.2.2.2.2.1
    have hT : a.η a.life.toNNReal = a.η 0 := by rw [h0]; exact (OnePoint.coe_injective h).symm
    have := injOn_of_G8 ha8 (show (a.life.toNNReal : ℝ≥0∞) ≤ a.life from (ENNReal.coe_toNNReal hl).le)
      (show ((0 : ℝ≥0) : ℝ≥0∞) ≤ a.life by simp) hT
    exact (ENNReal.toNNReal_pos hpos.ne' hl).ne' this

/-- A constant first piece does not change a join. -/
theorem join_of_const_left {a b : Curve} (hab : a.finish = b.start)
    (ha : ∀ x ∈ unitInterval, a.run x = a.run 0) : a.join b = b := by
  have h1 : a.join b = Curve.ofFun (b.run ∘ fun t : ℝ => max 0 (2 * t - 1)) := by
    refine N1_2.ofFun_congr fun u hu => ?_
    show (if u ≤ 1 / 2 then a.run (2 * u) else b.run (2 * u - 1)) = b.run (max 0 (2 * u - 1))
    split_ifs with h
    · rw [max_eq_left (by linarith), ha (2 * u) ⟨by linarith [hu.1], by linarith⟩,
        ← ha 1 ⟨zero_le_one, le_rfl⟩]
      exact hab
    · rw [max_eq_right (by linarith [not_le.1 h])]
  rw [h1, StrongMarkov.ofFun_comp' (φ := fun t : ℝ => max 0 (2 * t - 1)) (N1_2.continuousOn_run b)
    (fun u hu => ⟨le_max_left _ _, max_le zero_le_one (by linarith [hu.2])⟩) (by fun_prop)
    (fun x _ y _ hxy => max_le_max le_rfl (by linarith)) (by norm_num) (by norm_num)]
  exact N1_2.ofFun_run (N4_3Rep.hasRep b)

/-- The second piece of a join is determined when it does not close up. -/
theorem join_left_cancel {a b b' : Curve} (hab : a.finish = b.start) (hab' : a.finish = b'.start)
    (hb : b.start ≠ b.finish) (hb' : b'.start ≠ b'.finish) (h : a.join b = a.join b') : b = b' := by
  by_cases ha : ∃ x ∈ unitInterval, a.run x ≠ a.run 0
  · refine N1_1.join_right_unique hab hab' ha hb hb' h ?_
    have hs : b.start ∈ (a.join b).trace := by
      rw [N42_1JoinGeometry.trace_join hab]; exact Or.inr ⟨0, unitInterval.zero_mem, rfl⟩
    have hf : b.finish ∈ (a.join b).trace := by
      rw [N42_1JoinGeometry.trace_join hab]; exact Or.inr ⟨1, unitInterval.one_mem, rfl⟩
    obtain ⟨u, hu, e1⟩ := hs
    obtain ⟨v, hv, e2⟩ := hf
    refine N5_2.clock_pos_of_ne (a.join b).rep (a := ⟨u, hu⟩) (b := ⟨v, hv⟩) ?_
    rw [← N1_2.run_eq_rep, ← N1_2.run_eq_rep]
    show (a.join b).run u ≠ (a.join b).run v
    rw [e1, e2]; exact hb
  · push Not at ha
    have hab'' : b'.start = b.start := hab'.symm.trans hab
    rw [join_of_const_left hab ha, join_of_const_left hab' ha] at h
    exact h

/-- The force readings of a finite stage are the real-flow images of the old sites. -/
def StageReadsOK (w : Word) (a : Stage) : Prop :=
  (∀ i : Fin w.left.length,
    a.toDrive.left w i a.life.toNNReal = -InteractingSLE.MartChar.RealFlow.rightImg
      (fun r => -a.toDrive.realDriver r) (-w.xL i) a.life.toNNReal) ∧
  (∀ j : Fin w.right.length,
    a.toDrive.right w j a.life.toNNReal = InteractingSLE.MartChar.RealFlow.rightImg
      a.toDrive.realDriver (w.xR j) a.life.toNNReal)

/-- Two sampled stages on one word with the same path give the same lifetime, piece,
chart and new word. -/
theorem stage_codes_eq_of_path_eq {w : Word} {a b : Stage}
    (ha : a ∈ N4_6Gen.Gen) (hb : b ∈ N4_6Gen.Gen) (ha8 : a ∈ N2_8Transfer.G8)
    (hb8 : b ∈ N2_8Transfer.G8) (hpos : 0 < a.life)
    (hRa : a.life ≠ ⊤ → StageReadsOK w a) (hRb : b.life ≠ ⊤ → StageReadsOK w b)
    (hpath : a.path = b.path) :
    a.life = b.life ∧ Curve.ofRaw (PathMeasurable.raw a) = Curve.ofRaw (PathMeasurable.raw b) ∧
      (a.life ≠ ⊤ →
        N42_1StageChartCode.chartCode a a.life.toNNReal =
          N42_1StageChartCode.chartCode b a.life.toNNReal ∧
        N42_1WordReads.rewordC a w a.life.toNNReal =
          N42_1WordReads.rewordC b w a.life.toNNReal) := by
  have hga := N4_6Gen.generated_of_mem ha
  have hgb := N4_6Gen.generated_of_mem hb
  have hca : Continuous a.W ∧ ∀ s i, Continuous (a.V s i) := of_decide_eq_true ha8.1
  have hcb : Continuous b.W ∧ ∀ s i, Continuous (b.V s i) := of_decide_eq_true hb8.1
  have hWa0 : a.W 0 = 0 := ha8.2.1
  have hWb0 : b.W 0 = 0 := hb8.2.1
  obtain ⟨hl, hη⟩ := N4_5CapacityRead.life_eta_eq_of_path_eq hga hgb
    ((injOn_of_G8 ha8).mono fun x (ht : (x : ℝ≥0∞) < a.life) => le_of_lt ht)
    ((injOn_of_G8 hb8).mono fun x (ht : (x : ℝ≥0∞) < b.life) => le_of_lt ht)
    hca.1 hcb.1 hWa0 hWb0 hpath
  have hW := N4_5CapacityRead.driver_eq_before_end hga hgb hca.1 hcb.1 hWa0 hWb0 hl hη
  refine ⟨hl, ?_, fun hfin => ?_⟩
  · rw [← PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated hga),
      ← PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated hgb)]
    exact hpath
  have hfinb : b.life ≠ ⊤ := hl ▸ hfin
  have hbT : b.life.toNNReal = a.life.toNNReal := by rw [hl]
  have hRb' := hRb hfinb
  have hRa' := hRa hfin
  unfold StageReadsOK at hRb' hRa'
  rw [hbT] at hRb'
  have hTl : (a.life.toNNReal : ℝ≥0∞) = a.life := ENNReal.coe_toNNReal hfin
  have hT0 : 0 < a.life.toNNReal := ENNReal.toNNReal_pos hpos.ne' hfin
  have hWT : EqOn a.W b.W (Iic a.life.toNNReal) := by
    have h1 : EqOn a.W b.W (Iio a.life.toNNReal) := fun t ht => hW (by
      show (t : ℝ≥0∞) < a.life
      exact (ENNReal.coe_lt_coe.2 ht).trans_le hTl.le)
    have h2 := h1.closure hca.1 hcb.1
    rwa [closure_Iio' (show (Iio a.life.toNNReal).Nonempty from ⟨0, hT0⟩)] at h2
  generalize a.life.toNNReal = T at hWT hRa' hRb' ⊢
  refine ⟨?_, ?_⟩
  · unfold N42_1StageChartCode.chartCode
    rw [N42_1StageChartCode.driver_eq hca.1 hWa0, N42_1StageChartCode.driver_eq hcb.1 hWb0]
    congr 1
    unfold InteractingSLE.Exist.StagedLaw.recOf InteractingSLE.Exist.StagedLaw.retOf
    congr 1
    refine Prod.ext (funext fun r => ?_) rfl
    refine hWT ?_
    have h1 : min (r : ℝ≥0∞) (min (T : ℝ≥0∞) ⊤) ≤ (T : ℝ≥0∞) :=
      (min_le_right _ _).trans (min_le_left _ _)
    have h2 := ENNReal.toNNReal_mono ENNReal.coe_ne_top h1
    exact h2.trans_eq (ENNReal.toNNReal_coe _)
  · have hdr : ∀ r ∈ Icc (0 : ℝ) T, a.toDrive.realDriver r = b.toDrive.realDriver r := fun r hr =>
      hWT (Real.toNNReal_le_iff_le_coe.2 hr.2)
    have hL : ∀ i : Fin w.left.length, a.V .left i.val T = b.V .left i.val T := fun i => by
      have e1 : a.V .left i.val T = _ := hRa'.1 i
      have e2 : b.V .left i.val T = _ := hRb'.1 i
      rw [e1, e2]
      congr 1
      exact InteractingSLE.Supp8.GB6.rightImg_congr
        (w' := fun r => -b.toDrive.realDriver r)
        (hcb.1.comp continuous_real_toNNReal).neg T.coe_nonneg
        fun r hr => by rw [hdr r hr]
    have hR : ∀ i : Fin w.right.length, a.V .right i.val T = b.V .right i.val T := fun i => by
      have e1 : a.V .right i.val T = _ := hRa'.2 i
      have e2 : b.V .right i.val T = _ := hRb'.2 i
      rw [e1, e2]
      exact InteractingSLE.Supp8.GB6.rightImg_congr (w' := b.toDrive.realDriver)
        (hcb.1.comp continuous_real_toNNReal) T.coe_nonneg hdr
    have hW' : a.W T = b.W T := hWT Set.self_mem_Iic
    unfold N42_1WordReads.rewordC
    simp only [StageLaw.reg_eq hca.1, StageLaw.reg_eq hcb.1, StageLaw.reg_eq (hca.2 _ _),
      StageLaw.reg_eq (hcb.2 _ _), hL, hR, hW']

/-- **Pointwise determination of `ambHistCode` by `(M, pocHistCode)` (`stepCoupling_det_next`)**:
on the full-measure step-`n + 1` event where `StepPocketCoupling` holds at steps `0, …, n + 1`,
`(z.1, pocHistCode (n + 1) z)` uniquely determines `ambHistCode (n + 1) z` via
`N4_5CapacityRead.stage_eq_of_path_eq`! -/
theorem stepCoupling_det_next {k : ℝ} {p : Profile} {s : Side} {R_inp_s : Curve × HField → HField}
    {n : ℕ} {z₁ z₂ : Curve × HField}
    (hM1 : z₁.1.Simple ∧ halfChord z₁.1 ∧ Disjoint z₁.1.realTrace s.ray)
    (hprev : ambHistCode p k s n z₁.2 = ambHistCode p k s n z₂.2)
    (hinv1_n : (ambCodeN p k s n z₁.2).1.2.2.1 = (ambCursor p k s z₁.2 n).done ∧
      (ambCodeN p k s n z₁.2).1.2.1 = (ambCursor p k s z₁.2 n).w ∧
      (ambCodeN p k s n z₁.2).2 = (ambCursor p k s z₁.2 n).h ∧
      (ambCodeN p k s n z₁.2).1.2.2.2 = (ambCursor p k s z₁.2 n).past ∧
      ContinuousOn (ambCursor p k s z₁.2 n).chart (closure half) ∧
      InjOn (ambCursor p k s z₁.2 n).chart (closure half) ∧
      (∀ ζ : N42_1ChartRead.K, (ambCodeN p k s n z₁.2).1.1 ζ = (ambCursor p k s z₁.2 n).chart ζ) ∧
      ((ambCursor p k s z₁.2 n).done = false → (ambCursor p k s z₁.2 n).w.ready →
        let a := sampleStage (k, (ambCursor p k s z₁.2 n).w, (ambCursor p k s z₁.2 n).h)
        a ∈ N4_6Gen.Gen ∧ a ∈ N2_8Transfer.G8 ∧ 0 < a.life ∧
        (a.life ≠ ⊤ → StageReadsOK (ambCursor p k s z₁.2 n).w a) ∧
        (ambCursor p k s z₁.2 n).past.finish = (ambCursor p k s z₁.2 n).chart (pt 0)))
    (hinv2_n : (ambCodeN p k s n z₂.2).1.2.2.1 = (ambCursor p k s z₂.2 n).done ∧
      (ambCodeN p k s n z₂.2).1.2.1 = (ambCursor p k s z₂.2 n).w ∧
      (ambCodeN p k s n z₂.2).2 = (ambCursor p k s z₂.2 n).h ∧
      (ambCodeN p k s n z₂.2).1.2.2.2 = (ambCursor p k s z₂.2 n).past ∧
      ContinuousOn (ambCursor p k s z₂.2 n).chart (closure half) ∧
      InjOn (ambCursor p k s z₂.2 n).chart (closure half) ∧
      (∀ ζ : N42_1ChartRead.K, (ambCodeN p k s n z₂.2).1.1 ζ = (ambCursor p k s z₂.2 n).chart ζ) ∧
      ((ambCursor p k s z₂.2 n).done = false → (ambCursor p k s z₂.2 n).w.ready →
        let a := sampleStage (k, (ambCursor p k s z₂.2 n).w, (ambCursor p k s z₂.2 n).h)
        a ∈ N4_6Gen.Gen ∧ a ∈ N2_8Transfer.G8 ∧ 0 < a.life ∧
        (a.life ≠ ⊤ → StageReadsOK (ambCursor p k s z₂.2 n).w a) ∧
        (ambCursor p k s z₂.2 n).past.finish = (ambCursor p k s z₂.2 n).chart (pt 0)))
    (hpast1 : (ambCodeN p k s (n + 1) z₁.2).1.2.2.2 =
      ((pocCodeN k p s R_inp_s (n + 1) z₁).1.2.2.2).map (incident z₁.1 s.sign).chart)
    (hpast2 : (ambCodeN p k s (n + 1) z₂.2).1.2.2.2 =
      ((pocCodeN k p s R_inp_s (n + 1) z₂).1.2.2.2).map (incident z₂.1 s.sign).chart)
    (hjoin1 : (ambCodeN p k s n z₁.2).1.2.2.1 = false → (ambCodeN p k s n z₁.2).1.2.1.ready →
      (ambCodeN p k s (n + 1) z₁.2).1.2.2.2 =
        (ambCursor p k s z₁.2 n).past.join
          ((sampleStage (k, (ambCursor p k s z₁.2 n).w, (ambCursor p k s z₁.2 n).h)).path.map (ambCursor p k s z₁.2 n).chart))
    (hjoin2 : (ambCodeN p k s n z₂.2).1.2.2.1 = false → (ambCodeN p k s n z₂.2).1.2.1.ready →
      (ambCodeN p k s (n + 1) z₂.2).1.2.2.2 =
        (ambCursor p k s z₂.2 n).past.join
          ((sampleStage (k, (ambCursor p k s z₂.2 n).w, (ambCursor p k s z₂.2 n).h)).path.map (ambCursor p k s z₂.2 n).chart))
    (hEqX : (z₁.1, pocHistCode k p s R_inp_s (n + 1) z₁) = (z₂.1, pocHistCode k p s R_inp_s (n + 1) z₂)) :
    ambHistCode p k s (n + 1) z₁.2 = ambHistCode p k s (n + 1) z₂.2 := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · -- Prove `(ambCodeN p k s (n + 1) z₁.2).1 = (ambCodeN p k s (n + 1) z₂.2).1`!
    have hn_eq : (ambCodeN p k s n z₁.2).1 = (ambCodeN p k s n z₂.2).1 :=
      congrFun hprev (Fin.last n)
    have hch_eq : (ambCodeN p k s n z₁.2).1.1 = (ambCodeN p k s n z₂.2).1.1 := congrArg Prod.fst hn_eq
    have hw_eq : (ambCodeN p k s n z₁.2).1.2.1 = (ambCodeN p k s n z₂.2).1.2.1 := congrArg (fun q => q.2.1) hn_eq
    have hd_eq : (ambCodeN p k s n z₁.2).1.2.2.1 = (ambCodeN p k s n z₂.2).1.2.2.1 := congrArg (fun q => q.2.2.1) hn_eq
    have hp_eq : (ambCodeN p k s n z₁.2).1.2.2.2 = (ambCodeN p k s n z₂.2).1.2.2.2 := congrArg (fun q => q.2.2.2) hn_eq
    have hM_eq : z₁.1 = z₂.1 := (Prod.mk.inj hEqX).1
    have hU_n1_eq : (ambCodeN p k s (n + 1) z₁.2).1.2.2.2 = (ambCodeN p k s (n + 1) z₂.2).1.2.2.2 := by
      have hpoc_n1 : (pocCodeN k p s R_inp_s (n + 1) z₁).1 = (pocCodeN k p s R_inp_s (n + 1) z₂).1 :=
        congrFun (Prod.mk.inj hEqX).2 (Fin.last (n + 1))
      rw [hpast1, hpast2, hM_eq, congrArg (fun q => q.2.2.2) hpoc_n1]
    have hst1 : ambCodeN p k s (n + 1) z₁.2 = stepCode k s (ambCodeN p k s n z₁.2) := Function.iterate_succ_apply' _ n _
    have hst2 : ambCodeN p k s (n + 1) z₂.2 = stepCode k s (ambCodeN p k s n z₂.2) := Function.iterate_succ_apply' _ n _
    change (ambCodeN p k s (n + 1) z₁.2).1 = (ambCodeN p k s (n + 1) z₂.2).1
    rw [hst1, hst2]
    unfold stepCode
    by_cases hdn : (ambCodeN p k s n z₁.2).1.2.2.1 = true
    · have hdn2 : (ambCodeN p k s n z₂.2).1.2.2.1 = true := hd_eq.symm.trans hdn
      simp only [hdn, hdn2, ↓reduceIte]
      exact hn_eq
    · have hdf : (ambCodeN p k s n z₁.2).1.2.2.1 = false := Bool.eq_false_iff.2 hdn
      have hdf2 : (ambCodeN p k s n z₂.2).1.2.2.1 = false := hd_eq.symm.trans hdf
      simp only [hdf, hdf2, Bool.false_eq_true, ↓reduceIte]
      by_cases hrdy : (ambCodeN p k s n z₁.2).1.2.1.ready
      · have hrdy2 : (ambCodeN p k s n z₂.2).1.2.1.ready := hw_eq ▸ hrdy
        simp only [hrdy, hrdy2, ↓reduceIte]
        set a₁ := sampleStage (k, (ambCodeN p k s n z₁.2).1.2.1, (ambCodeN p k s n z₁.2).2)
        set a₂ := sampleStage (k, (ambCodeN p k s n z₂.2).1.2.1, (ambCodeN p k s n z₂.2).2)
        -- Equal `past` after `join` + equal `past` before `join` + equal injective chart → `a₁.path = a₂.path`!
        have hga1 : a₁ ∈ N4_6Gen.Gen ∧ a₁ ∈ N2_8Transfer.G8 ∧ 0 < a₁.life ∧
            (a₁.life ≠ ⊤ → StageReadsOK (ambCodeN p k s n z₁.2).1.2.1 a₁) ∧
            (ambCursor p k s z₁.2 n).past.finish = (ambCursor p k s z₁.2 n).chart (pt 0) := by
          have := hinv1_n.2.2.2.2.2.2.2 (hinv1_n.1.symm.trans hdf) (hinv1_n.2.1 ▸ hrdy)
          simpa only [a₁, hinv1_n.2.1, hinv1_n.2.2.1] using this
        have hga2 : a₂ ∈ N4_6Gen.Gen ∧ a₂ ∈ N2_8Transfer.G8 ∧ 0 < a₂.life ∧
            (a₂.life ≠ ⊤ → StageReadsOK (ambCodeN p k s n z₂.2).1.2.1 a₂) ∧
            (ambCursor p k s z₂.2 n).past.finish = (ambCursor p k s z₂.2 n).chart (pt 0) := by
          have := hinv2_n.2.2.2.2.2.2.2 (hinv2_n.1.symm.trans hdf2) (hinv2_n.2.1 ▸ hrdy2)
          simpa only [a₂, hinv2_n.2.1, hinv2_n.2.2.1] using this
        have hchart_same : EqOn (ambCursor p k s z₁.2 n).chart (ambCursor p k s z₂.2 n).chart (closure half) := fun ζ hζ => by
          rw [← hinv1_n.2.2.2.2.2.2.1 ⟨ζ, hζ⟩, hch_eq, hinv2_n.2.2.2.2.2.2.1 ⟨ζ, hζ⟩]
        have hj1 := hjoin1 hdf hrdy
        have hj2 := hjoin2 hdf2 hrdy2
        have h1' : a₁.path = (sampleStage (k, (ambCursor p k s z₁.2 n).w, (ambCursor p k s z₁.2 n).h)).path := by
          simp only [a₁, hinv1_n.2.1, hinv1_n.2.2.1]
        have h2' : a₂.path = (sampleStage (k, (ambCursor p k s z₂.2 n).w, (ambCursor p k s z₂.2 n).h)).path := by
          simp only [a₂, hinv2_n.2.1, hinv2_n.2.2.1]
        have hpath_eq : a₁.path = a₂.path := by
          have hK : IsCompact (closure half) := isClosed_closure.isCompact
          have hchc : ContinuousOn (ambCursor p k s z₁.2 n).chart (closure half) := hinv1_n.2.2.2.2.1
          have hchi : InjOn (ambCursor p k s z₁.2 n).chart (closure half) := hinv1_n.2.2.2.2.2.1
          have htr1 : a₁.path.trace ⊆ closure half :=
            stage_path_trace_sub_closure_half (N4_6Gen.generated_of_mem hga1.1)
          have htr2 : a₂.path.trace ⊆ closure half :=
            stage_path_trace_sub_closure_half (N4_6Gen.generated_of_mem hga2.1)
          have hp_c : (ambCursor p k s z₁.2 n).past = (ambCursor p k s z₂.2 n).past := by
            rw [← hinv1_n.2.2.2.1, hp_eq, hinv2_n.2.2.2.1]
          have hmap_same : a₂.path.map (ambCursor p k s z₂.2 n).chart = a₂.path.map (ambCursor p k s z₁.2 n).chart :=
            N17_2Chart.map_congr htr2 (fun ζ hζ => (hchart_same hζ).symm)
          have hjoin_eq' : (ambCursor p k s z₁.2 n).past.join (a₁.path.map (ambCursor p k s z₁.2 n).chart) =
              (ambCursor p k s z₁.2 n).past.join (a₂.path.map (ambCursor p k s z₁.2 n).chart) := by
            rw [← hmap_same]
            conv_rhs => rw [hp_c]
            rw [h1', h2', ← hj1, ← hj2, hU_n1_eq]
          have hstart : ∀ {a : Stage}, a ∈ N4_6Gen.Gen →
              (a.path.map (ambCursor p k s z₁.2 n).chart).start = (ambCursor p k s z₁.2 n).chart (pt 0) := by
            intro a ha
            rw [start_map_of_continuousOn hK
              (stage_path_trace_sub_closure_half (N4_6Gen.generated_of_mem ha)) hchc,
              stage_path_start_eq_zero (N4_6Gen.generated_of_mem ha)]
          have hne : ∀ {a : Stage}, a ∈ N4_6Gen.Gen → a ∈ N2_8Transfer.G8 → 0 < a.life →
              (a.path.map (ambCursor p k s z₁.2 n).chart).start ≠
                (a.path.map (ambCursor p k s z₁.2 n).chart).finish := by
            intro a ha ha8 hpos heq
            have htr := stage_path_trace_sub_closure_half (N4_6Gen.generated_of_mem ha)
            rw [start_map_of_continuousOn hK htr hchc, finish_map_of_continuousOn hK htr hchc] at heq
            exact stage_path_start_ne_finish ha ha8 hpos
              (hchi (htr ⟨0, unitInterval.zero_mem, rfl⟩) (htr ⟨1, unitInterval.one_mem, rfl⟩) heq)
          have hmap_eq : a₁.path.map (ambCursor p k s z₁.2 n).chart = a₂.path.map (ambCursor p k s z₁.2 n).chart := by
            have hf := hga1.2.2.2.2
            exact join_left_cancel (hf.trans (hstart hga1.1).symm) (hf.trans (hstart hga2.1).symm)
              (hne hga1.1 hga1.2.1 hga1.2.2.1) (hne hga2.1 hga2.2.1 hga2.2.2.1) hjoin_eq'
          exact map_injective_on hK htr1 htr2 hchc hchi hmap_eq
        have hR2 : a₂.life ≠ ⊤ → StageReadsOK (ambCodeN p k s n z₁.2).1.2.1 a₂ := hw_eq ▸ hga2.2.2.2.1
        obtain ⟨hl, hpiece, hrest⟩ := stage_codes_eq_of_path_eq hga1.1 hga2.1 hga1.2.1 hga2.2.1
          hga1.2.2.1 hga1.2.2.2.1 hR2 hpath_eq
        rw [← hch_eq, ← hw_eq, ← hp_eq, ← hpiece, ← hl]
        by_cases htop : a₁.life = ⊤
        · simp only [htop, ↓reduceIte]
        · obtain ⟨hc, hr⟩ := hrest htop
          simp only [htop, ↓reduceIte]
          rw [← hc, ← hr]
      · have hrdy2 : ¬ (ambCodeN p k s n z₂.2).1.2.1.ready := hw_eq ▸ hrdy
        simp only [hrdy, hrdy2, ↓reduceIte, hch_eq, hw_eq, hp_eq]
        split_ifs <;> rfl
  · exact congrFun hprev j

end IGBlueprint.Lib.N7_4
