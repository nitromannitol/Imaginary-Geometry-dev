import IGBlueprint.Lib.N79_1DkxWrd
import IGBlueprint.Lib.N79_1DkxDef
import IGBlueprint.Lib.N72_8FinTla
import IGBlueprint.Lib.N5_3FieldShift
import IGBlueprint.Lib.N2_9G
import IGBlueprint.Lib.N27_4StdCoupling

/-!
# Node 79.1, second line: `pocketUsual` and `pocketUsualLow`

By 5.3 the branch and the field in a pocket have the joint law of the word of the pocket. `Tgt U k`: the triples (word, path, field) in `U` whose path is the path of a
good stage, a Borel set of full measure for every legal word. `seen_ae`: with the Borel word `pocW` it passes from the fibres to the joint law of the two paths.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1Dkx.Pok

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N5_3Fin
open IGBlueprint.Lib.N65_1Fin (lam_pos)
open IGBlueprint.Lib.N27_4Fin (Clear paired_eq_of_cum)
open IGBlueprint.Lib.N72_8Fin.Tsn.Tla (Smp smp_path measurableSet_smp of_given)
open IGBlueprint.Line2Contacts (Usual PocketAt PocketAtLow PocketUsual PocketUsualLow)

variable {k b : ℝ} {u : Word}

/-- Stages with a simple trace and an infinite life. -/
def Gst : Set Stage := {a | a ∈ N2_9.Egen ∧ N2_8Transfer.InjCond a ∧ a.life = ⊤}

theorem measurableSet_gst : MeasurableSet Gst :=
  N2_9.measurableSet_Egen.inter ((measurableSet_setOfPred.2 N2_8Transfer.measurable_injCond).inter (N2_8Transfer.measurable_life (measurableSet_singleton ⊤)))

theorem gst_facts {a : Stage} (h : a ∈ Gst) : a.generated ∧ Continuous a.W ∧ a.W 0 = 0 ∧ a.life = ⊤ ∧ N2_8.SimpleStage a := by
  have hg := N2_9.generated_of_mem h.1
  have hW : Continuous a.W := (of_decide_eq_true h.1.1).1
  exact ⟨hg, hW, h.1.2.1, h.2.2, N2_8.simpleStage_of hg.1 hW h.1.2.1 (N2_8Transfer.injOn_of_injCond (of_decide_eq_true h.1.2.2.1) h.2.1)⟩

theorem ae_gst (hk : ordinary k) {v : Word} (hv : v.legal) : ∀ᵐ z ∂coupled k v, z.1 ∈ Gst := by
  have hr := N5_2.ready_of_legal hv
  have h0 : IsStageLaw k v (stageLaw k v) := Classical.epsilon_spec (StageLaw.exists_isStageLaw hk.1 hv.1)
  have h1 := N2_9.ae_mem_Egen h0
  rw [← N15_6.coupled_fst hk.1 hv.1] at h1
  filter_upwards [ae_of_ae_map measurable_fst.aemeasurable h1, N4_6BankSample.ae_bank_stage hk hr, N27_4.ae_coupled_life hk.1 hv] with z a1 a2 a3
  refine ⟨a1, N2_8Transfer.injCond_of_injOn (of_decide_eq_true a1.2.2.1) ?_, a3⟩
  have h2 := a2.2.2.2.2.1.1
  rw [a3] at h2 ⊢
  exact fun s _ t _ e => h2 (ENNReal.coe_lt_top) (ENNReal.coe_lt_top) e

/-- Good samples in `U`. -/
def Tgt (U : Set (Word × (Curve × HField))) (k : ℝ) : Set (Word × (Curve × HField)) := Smp {y | y.2.1 ∈ Gst} k ∩ U

theorem measurableSet_tgt {U : Set (Word × (Curve × HField))} (hU : MeasurableSet U) (k : ℝ) : MeasurableSet (Tgt U k) :=
  (measurableSet_smp ((measurable_fst.comp measurable_snd) measurableSet_gst) k).inter hU

theorem tgt_usual {U : Set (Word × (Curve × HField))} {x : Word × (Curve × HField)} (h : x ∈ Tgt U k) : ∃ a : Stage, Usual U a x.1 x.2.2 ∧ x.2.1 = a.path := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := gst_facts h.1.1
  have e := smp_path h.1
  exact ⟨_, ⟨g1, g2, g3, g4, g5, by rw [e]; exact h.2⟩, e.symm⟩

theorem tgt_paired (hk : ordinary k) {U : Set (Word × (Curve × HField))} (hU : ∀ w : Word, w.ready → ∀ᵐ z ∂paired k w, (w, z) ∈ U) {v : Word}
    (hv : v.legal) : ∀ᵐ x ∂paired k v, (v, x) ∈ Tgt U k := by
  have hr := N5_2.ready_of_legal hv
  refine Filter.Eventually.and ?_ (hU v hr)
  unfold paired
  refine (ae_map_iff (N37_3.aemeasurable_pathPair hk.1 hv.1)
    (measurable_prodMk_left (measurableSet_smp ((measurable_fst.comp measurable_snd) measurableSet_gst) k))).2 ?_
  filter_upwards [ae_gst hk hv, N42_1Fin.sampler.2 k hk v hr, N37_3.ae_good2 hk.1 hv.1] with a h1 h2 h3
  refine ⟨?_, ?_, ?_⟩
  · show sampleStage (k, v, a.2) ∈ Gst
    rw [h2]; exact h1
  · show sampleStage (k, v, a.2) ∈ _
    rw [h2]; exact h3.1
  · show Curve.ofRaw (PathMeasurable.raw (sampleStage (k, v, a.2))) = a.1.path
    rw [h2]; exact (PathMeasurable.path_eq_raw h3.1).symm

/-- The pocket of the first path at the mark `e·r` shows a good sample. -/
def Seen (T : Set (Word × (Curve × HField))) (e : Side) (r : ℝ) (u : Word) (b : ℝ) (Φ : Curve × HField → HField) : Set (Curve × (Curve × HField)) :=
  {x | x.1 ∈ Clear e → (pocW e r u b x.1, (obsBranch e r (x.1, x.2.1), Φ (x.1, x.2.2))) ∈ T}

theorem measurableSet_seen {T : Set (Word × (Curve × HField))} (hT : MeasurableSet T) (e : Side) (r : ℝ) (u : Word) (b : ℝ) {Φ : Curve × HField → HField}
    (hΦ : Measurable Φ) : MeasurableSet (Seen T e r u b Φ) := by
  have h1 : Measurable fun x : Curve × (Curve × HField) => (pocW e r u b x.1, (obsBranch e r (x.1, x.2.1), Φ (x.1, x.2.2))) :=
    ((measurable_pocW e r u b).comp measurable_fst).prodMk
      (((measurable_obsBranch e r).comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk
        (hΦ.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))))
  have e1 : Seen T e r u b Φ = (Prod.fst ⁻¹' Clear e)ᶜ ∪
      (fun x : Curve × (Curve × HField) => (pocW e r u b x.1, (obsBranch e r (x.1, x.2.1), Φ (x.1, x.2.2)))) ⁻¹' T := by
    ext x; exact imp_iff_not_or
  rw [e1]
  exact (measurable_fst (N27_4Fin.measurableSet_clear e)).compl.union (h1 hT)

/-- **One mark.** -/
theorem seen_ae (hk : ordinary k) {T : Set (Word × (Curve × HField))} (hT : MeasurableSet T) (hTv : ∀ v : Word, v.legal → ∀ᵐ x ∂paired k v, (v, x) ∈ T)
    (hu : u.legal) (hb : -2 < b) {e : Side} {r : ℚ} (hr : 0 < r) {Φ : Curve × HField → HField} (hΦ : Measurable Φ)
    (hΦe : ∀ c ∈ Clear e, ∀ p, At e r c p → ∀ h, Φ (c, h) = p.inPocket k h)
    {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {A B : Ω → Curve} {F : Ω → HField}
    (hC : Conditional P A (fun ω => (B ω, F ω)) (ReadsSecond k e u b)) : ∀ᵐ ω ∂P, (A ω, (B ω, F ω)) ∈ Seen T e r u b Φ := by
  obtain ⟨K, hG, hR⟩ := hC
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  refine of_given hG (measurableSet_seen hT e r u b hΦ) ?_
  filter_upwards [ae_of_ae_map hG.1 hR] with ω h1
  by_cases hc : A ω ∈ Clear e
  swap
  · exact Eventually.of_forall fun y h => absurd h hc
  obtain ⟨p, hp⟩ := at_ex hc hr
  obtain ⟨v, hv, hP, -⟩ := h1.2.1 p hp.1 hp.2.1
  have hv' := pocW_reads (b := b) hp hu.1
  have hl := N14_4FinStk.legal_read hu hb hv
  have hl' := N14_4FinStk.legal_read hu hb hv'
  have hP' : PathOf k (pocW e r u b (A ω)) (K (A ω)) (fun x => p.inPocket k x.2) fun x => p.branch x.1 :=
    ⟨hP.1, hP.2.trans (paired_eq_of_cum hk hl hl' fun s t ht => read_unique hv hv' (fun _ _ => rfl) s ht)⟩
  have h4 : ∀ᵐ y ∂K (A ω), Pasted (A ω) y.1 e := ae_of_ae_map measurable_fst.aemeasurable h1.1.2.1
  have h5 := hTv _ hl'
  rw [← hP'.2] at h5
  filter_upwards [ae_of_ae_map hP'.1 h5, h4] with y h5 h6 _
  show (_, (obsBranch e r (A ω, y.1), Φ (A ω, y.2))) ∈ T
  rw [hΦe _ hc p hp, (obs_eq (good_pasted h6) hp.1 hp.2.2.2 (inside_branch h6 hp.1 hp.2.1)).2]
  exact h5

/-- **All rational marks of one side.** -/
theorem pockets_ae (hk : ordinary k) {U : Set (Word × (Curve × HField))} (hU : MeasurableSet U) (hUe : ∀ w : Word, w.ready → ∀ᵐ z ∂paired k w, (w, z) ∈ U)
    (hu : u.legal) (hb : -2 < b) (e : Side)
    {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {A B : Ω → Curve} {F : Ω → HField}
    (hC : Conditional P A (fun ω => (B ω, F ω)) (ReadsSecond k e u b)) (hA : ∀ᵐ ω ∂P, A ω ∈ Clear e) :
    ∀ᵐ ω ∂P, ∀ r : ℚ, 0 < r → realPt (e.sign * r) ∉ (A ω).trace ∧ ∃ p : Pocket, p.ofChord (A ω) ∧ p.side = e ∧ realPt (e.sign * r) ∈ p.base ∧
      ∃ v, p.readsWord u v b ∧ ∃ a, Usual U a v (p.inPocket k (F ω)) ∧ p.branch (B ω) = a.path := by
  have hS : ∀ᵐ ω ∂P, ∀ r : {r : ℚ // 0 < r}, (A ω, (B ω, F ω)) ∈ Seen (Tgt U k) e r.1 u b (exists_fld e k r.2).choose :=
    ae_all_iff.2 fun r => seen_ae hk (measurableSet_tgt hU k) (fun v hv => tgt_paired hk hUe hv) hu hb r.2 (exists_fld e k r.2).choose_spec.1
      (exists_fld e k r.2).choose_spec.2 hC
  filter_upwards [hA, N65_1Fin.pasted_ae hC hA, hS] with ω a1 a5 a6 r hr
  refine ⟨a1.2 r (by exact_mod_cast hr) (notMem_empty _), ?_⟩
  obtain ⟨p, hp⟩ := at_ex a1 hr
  have h7 : (pocW e r u b (A ω), (obsBranch e r (A ω, B ω), (exists_fld e k hr).choose (A ω, F ω))) ∈ Tgt U k := a6 ⟨r, hr⟩ a1
  rw [(exists_fld e k hr).choose_spec.2 _ a1 p hp, (obs_eq (good_pasted a5) hp.1 hp.2.2.2 (inside_branch a5 hp.1 hp.2.1)).2] at h7
  obtain ⟨a, h8, h9⟩ := tgt_usual h7
  exact ⟨p, hp.1, hp.2.1, hp.2.2.1, _, pocW_reads hp hu.1, a, h8, h9⟩

/-- Both conditional laws of 5.3 for the two paths of the field. -/
theorem both {d : ℝ} (hk : flowing k) (hd : 0 < d) {wL wR : Word} (hL : wL.legal) (hR : wR.legal) (hw : DiffBy k d wL wR) :
    (∀ᵐ g ∂wL.field k, (∀ e, graphPath k wL g ∈ Clear e) ∧ ∀ e, graphPath k wR (shift g (-d)) ∈ Clear e) ∧
    Conditional (wL.field k) (graphPath k wL) (fun g => (graphPath k wR (shift g (-d)), shift g (-d))) (ReadsSecond k .right wR (d/lam k - 2)) ∧
    Conditional (wL.field k) (fun g => graphPath k wR (shift g (-d))) (fun g => (graphPath k wL g, g)) (ReadsSecond k .left wL (d/lam k - 2)) := by
  have hk' : ordinary k := ⟨hk.1, hk.2.le⟩
  have hPp : IsProbabilityMeasure (wL.field k) := N7_1F.isProb_word k _
  have hlaw : HasLawOn (wL.field k) (fun g => shift g (-d)) (wR.field k) :=
    ⟨(N25_2.measurable_add_fld _).aemeasurable, (N5_3.field_shift_of_diffBy hw).symm⟩
  have hA := N69_4Fin.path_graph hk.1 hL.1 (P := wL.field k) (F := id) ⟨aemeasurable_id, Measure.map_id⟩
  have hB := N69_4Fin.path_graph hk.1 hR.1 hlaw
  have law : ∀ {w : Word} {F : HField → HField} {X : HField → Curve} (e : Side), w.legal → PathOf k w (wL.field k) F X → ∀ᵐ ω ∂wL.field k, X ω ∈ Clear e := by
    intro w F X e hw hX
    have hp := ae_ready hk' hw e
    rw [← N15_6.paired_fst hk.1 hw.1, ← hX.2] at hp
    exact ae_of_ae_map hX.1 (ae_of_ae_map measurable_fst.aemeasurable hp)
  exact ⟨(ae_all_iff.2 fun e => law e hL hA).and (ae_all_iff.2 fun e => law e hR hB),
    N5_3Fin.n5_3 _ hPp k d hk' hd _ _ hL hR hw (fun h => absurd h hk.2.ne) id _ _ hA hB⟩

/-- **In the pockets on the right of the line of `wL` the line of `wR` is a usual sample.** -/
theorem pocketUsualLow : PocketUsualLow := by
  intro k d hk hd wL wR hL hR hw U hU hUe
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have hPp : IsProbabilityMeasure (wL.field k) := N7_1F.isProb_word k _
  have hb : -2 < d / lam k - 2 := by linarith [div_pos hd (lam_pos hk.1)]
  obtain ⟨h1, h2, -⟩ := both hk hd hL hR hw
  filter_upwards [h1, pockets_ae ⟨hk.1, hk.2.le⟩ hU hUe hR hb .right h2 (h1.mono fun _ h => h.1 .right)] with g a1 a2
  refine ⟨(a1.1 .right).1.1, (a1.2 .right).1.1, fun q hq => ?_⟩
  have h3 := a2 q (by exact_mod_cast hq)
  have e : realPt (Side.right.sign * q) = pt ((q : ℚ) : ℂ) := by simp [realPt, Side.sign]
  rwa [e] at h3

/-- **In the pockets on the left of the line of `wR` the line of `wL` is a usual sample.** -/
theorem pocketUsual : PocketUsual := by
  intro k d hk hd wL wR hL hR hw U hU hUe
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have hPp : IsProbabilityMeasure (wL.field k) := N7_1F.isProb_word k _
  have hb : -2 < d / lam k - 2 := by linarith [div_pos hd (lam_pos hk.1)]
  obtain ⟨h1, -, h2⟩ := both hk hd hL hR hw
  filter_upwards [h1, pockets_ae ⟨hk.1, hk.2.le⟩ hU hUe hL hb .left h2 (h1.mono fun _ h => h.2 .left)] with g a1 a2
  refine ⟨(a1.1 .left).1.1, (a1.2 .left).1.1, fun q hq => ?_⟩
  have h3 := a2 (-q) (by have : q < 0 := by exact_mod_cast hq
                         linarith)
  have e : realPt (Side.left.sign * ((-q : ℚ) : ℝ)) = pt ((q : ℚ) : ℂ) := by simp [realPt, Side.sign]
  rwa [e] at h3

end IGBlueprint.Lib.N79_1Dkx.Pok
