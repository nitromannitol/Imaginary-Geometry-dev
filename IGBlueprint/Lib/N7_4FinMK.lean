import IGBlueprint.Lib.N42_1FinMPiece
import IGBlueprint.Lib.N7_4FinBJ
import IGBlueprint.Lib.N7_4FinEKA
import IGBlueprint.Lib.N7_4FinYCD
import IGBlueprint.Lib.N37_3Transfer

/-!
# Node 7.4: the parts of a random stage at a random time

`nullMeas_reg`: for measurable families of words and stages the regular pairs form a null-measurable set.
`joint_ae`: a null-measurable nested statement holds jointly. `Fam`: a random stage that is almost surely
regular; its segment, word, chart and images at a random time are almost everywhere measurable.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N7_4FinMK

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N42_1Fin
open IGBlueprint.Lib.N7_3Fin (loc measurable_fillChart)
open IGBlueprint.Lib.N8_1Fin (bk fill_bk measurable_bk evals_embedding)
open IGBlueprint.Lib.N3_2 (BankMap BankDomain fillChart)
open IGBlueprint.Lib.N17_2Chart (aff)
open IGBlueprint.Lib.N30_2Rec InteractingSLE.MartChar.RealFlow

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

variable {Ω : Type} [MeasurableSpace Ω] {V : Ω → Word} {X : Ω → Stage}

/-! ### Regular pairs -/

/-- **The regular pairs are null-measurable.** -/
theorem nullMeas_reg [StandardBorelSpace Ω] (P : Measure Ω) [SFinite P]
    (hV : Measurable V) (hX : Measurable X) :
    NullMeasurableSet {ω | (V ω).ordered ∧ N42_1Fin.Reg (V ω) (X ω) ∧ 0 < (X ω).life} P := by
  set Y := contVer X with hY
  have hYm : Measurable Y := measurable_contVer hX
  have hYc : ∀ ω, Cont (Y ω) := contVer_cont X
  have hlen : ∀ s : Side, Measurable fun ω => ((V ω).atSide s).length := fun s =>
    measurable_length.comp (measurable_atSide hV s)
  have hent : ∀ (s : Side) (i : ℕ), Measurable fun ω => (entry ((V ω).atSide s) i).1 := fun s i =>
    measurable_fst.comp (measurable_getD (measurable_atSide hV s) i)
  have hYf : Measurable fun q : Ω × ℝ≥0 => Y q.1 := hYm.comp measurable_fst
  have hcf : ∀ q : Ω × ℝ≥0, Cont (Y q.1) := fun q => hYc q.1
  have hlf : Measurable fun q : Ω × ℝ≥0 => (Y q.1).life := meas_life hYf
  have hLf : Measurable fun q : Ω × ℝ≥0 => (Y q.1).life.toNNReal := ENNReal.measurable_toNNReal.comp hlf
  have hcoe : Measurable fun q : Ω × ℝ≥0 => (q.2 : ℝ≥0∞) := measurable_coe_nnreal_ennreal.comp measurable_snd
  have hge : MeasurableSet {q : Ω × ℝ≥0 | (Y q.1).life ≤ (q.2 : ℝ≥0∞)} := measurableSet_le hlf hcoe
  have hlt : MeasurableSet {q : Ω × ℝ≥0 | (q.2 : ℝ≥0∞) < (Y q.1).life} := measurableSet_lt hcoe hlf
  have c0 : NullMeasurableSet {ω | (V ω).ordered ∧ X ω ∈ N4_6Gen.Gen} P :=
    ((measurableSet_ordered hV).inter (hX N4_6Gen.measurableSet_gen)).nullMeasurableSet
  have hside : ∀ {p : Side → Ω → Prop}, (∀ s, NullMeasurableSet {ω | p s ω} P) →
      NullMeasurableSet {ω | ∀ s, p s ω} P := fun {p} h => by
    convert (h .left).inter (h .right) using 1
    ext ω
    exact ⟨fun h => ⟨h _, h _⟩, fun h s => by cases s; exacts [h.1, h.2]⟩
  have hnat : ∀ {p : ℕ → Ω → Prop}, (∀ i, NullMeasurableSet {ω | p i ω} P) →
      NullMeasurableSet {ω | ∀ i, p i ω} P := fun {p} h => by
    simp only [ofPred_forall]
    exact NullMeasurableSet.iInter h
  have c1 : NullMeasurableSet {ω | ∀ s i, ((V ω).atSide s).length ≤ i → ∀ t, (Y ω).V s i t = 0} P := by
    refine hside fun s => hnat fun i => ?_
    have h1 : NullMeasurableSet {ω | ∀ t, (Y ω).V s i t = 0} P :=
      null_forall P (p := fun ω t => (Y ω).V s i t = 0)
        (measurableSet_eq_fun (meas_V_at hYf hcf measurable_snd s i) measurable_const)
    exact ((measurableSet_le (hlen s) measurable_const).nullMeasurableSet.compl.union h1).congr
      (Eventually.of_forall fun ω => propext (by
        show (¬ _ ∨ _) ↔ (_ → _)
        exact imp_iff_not_or.symm))
  have c2 : NullMeasurableSet {ω | ∀ t : ℝ≥0, (Y ω).life ≤ t → (Y ω).W t = (Y ω).W (Y ω).life.toNNReal} P :=
    null_forall P (p := fun ω t => (Y ω).life ≤ t → (Y ω).W t = (Y ω).W (Y ω).life.toNNReal)
      (hge.imp (measurableSet_eq_fun (meas_W_at hYf hcf measurable_snd) (meas_W_at hYf hcf hLf)))
  have c3 : NullMeasurableSet {ω | ∀ s i, ∀ t : ℝ≥0, (Y ω).life ≤ t →
      (Y ω).V s i t = (Y ω).V s i (Y ω).life.toNNReal} P := by
    refine hside fun s => hnat fun i => ?_
    exact null_forall P (p := fun ω t => (Y ω).life ≤ t → (Y ω).V s i t = (Y ω).V s i (Y ω).life.toNNReal)
      (hge.imp (measurableSet_eq_fun (meas_V_at hYf hcf measurable_snd s i) (meas_V_at hYf hcf hLf s i)))
  have hr : ∀ (sg : ℝ) {x : Ω × ℝ≥0 → ℝ}, Measurable x → Measurable fun q : Ω × ℝ≥0 =>
      rightImg (fun r : ℝ => sg * (Y q.1).W r.toNNReal) (x q) q.2 := fun sg x hx =>
    InteractingSLE.Theorem14.GW2Nv.measurable_rightImg_at (W := fun t (q : Ω × ℝ≥0) => sg * (Y q.1).W t)
      (fun t => (meas_W hYf t).const_mul sg) (fun q => (hcf q).1.1.const_mul sg |>.comp continuous_id) hx
      measurable_snd
  have c4 : NullMeasurableSet {ω | ∀ i, ∀ t : ℝ≥0, (t : ℝ≥0∞) < (Y ω).life → i < (V ω).left.length →
        (Y ω).V .left i t = -rightImg (fun r : ℝ => -(Y ω).W r.toNNReal) (-(entry (V ω).left i).1) t} P := by
    refine hnat fun i => ?_
    refine null_forall P (p := fun ω t => (t : ℝ≥0∞) < (Y ω).life → i < (V ω).left.length →
        (Y ω).V .left i t = -rightImg (fun r : ℝ => -(Y ω).W r.toNNReal) (-(entry (V ω).left i).1) t)
      (hlt.imp (MeasurableSet.imp (measurableSet_lt measurable_const ((hlen .left).comp measurable_fst))
        (measurableSet_eq_fun (meas_V_at hYf hcf measurable_snd .left i) ?_)))
    have h1 := hr (-1) ((hent .left i).comp measurable_fst).neg
    simp only [neg_one_mul] at h1
    exact h1.neg
  have c5 : NullMeasurableSet {ω | ∀ i, ∀ t : ℝ≥0, (t : ℝ≥0∞) < (Y ω).life → i < (V ω).right.length →
        (Y ω).V .right i t = rightImg (fun r : ℝ => (Y ω).W r.toNNReal) (entry (V ω).right i).1 t} P := by
    refine hnat fun i => ?_
    refine null_forall P (p := fun ω t => (t : ℝ≥0∞) < (Y ω).life → i < (V ω).right.length →
        (Y ω).V .right i t = rightImg (fun r : ℝ => (Y ω).W r.toNNReal) (entry (V ω).right i).1 t)
      (hlt.imp (MeasurableSet.imp (measurableSet_lt measurable_const ((hlen .right).comp measurable_fst))
        (measurableSet_eq_fun (meas_V_at hYf hcf measurable_snd .right i) ?_)))
    have h1 := hr 1 ((hent .right i).comp measurable_fst)
    simp only [one_mul] at h1
    exact h1
  have c6 : NullMeasurableSet {ω | N2_8Transfer.InjCond (Y ω) ∧ 0 < (Y ω).life} P :=
    ((measurableSet_setOfPred.2 (N2_8Transfer.measurable_injCond.comp hYm)).inter
      (measurableSet_lt measurable_const (meas_life hYm))).nullMeasurableSet
  convert c0.inter (c1.inter (c2.inter (c3.inter (c4.inter (c5.inter c6))))) using 1
  ext ω
  simp only [mem_inter_iff, mem_ofPred_eq]
  constructor
  · rintro ⟨ho, h⟩
    have hg : X ω ∈ N4_6Gen.Gen := N4_6Gen.mem_gen_of_regular (w := V ω) (regular_of h.1 h.2)
    have hXY : Y ω = X ω := ite_eq_left hg
    rw [hXY]
    exact ⟨⟨ho, hg⟩, (reg_iff ho hg).1 h⟩
  · rintro ⟨⟨ho, hg⟩, h1⟩
    have hXY : Y ω = X ω := ite_eq_left hg
    rw [hXY] at h1
    exact ⟨ho, (reg_iff ho hg).2 h1⟩

/-! ### From nested to joint -/

/-- **A null-measurable nested statement holds jointly.** -/
theorem joint_ae {α β : Type} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} [SFinite μ]
    {κ : Kernel α β} [IsSFiniteKernel κ] {p : α × β → Prop} (hp : NullMeasurableSet {x | p x} (μ ⊗ₘ κ))
    (h : ∀ᵐ a ∂μ, ∀ᵐ b ∂κ a, p (a, b)) : ∀ᵐ x ∂μ ⊗ₘ κ, p x := by
  obtain ⟨t, hts, ht, he⟩ := hp.exists_measurable_subset_ae_eq
  have h1 : ∀ᵐ x ∂μ ⊗ₘ κ, (x ∈ t) = p x := he
  have h2 : ∀ᵐ x ∂μ ⊗ₘ κ, x ∈ t := by
    refine (Measure.ae_compProd_iff (p := fun x => x ∈ t) ht).2 ?_
    filter_upwards [h, Measure.ae_ae_of_ae_compProd h1] with a ha hb
    filter_upwards [ha, hb] with b h3 h4
    rw [h4]; exact h3
  exact h2.mono fun x hx => hts hx

/-! ### A random regular stage -/

local instance : Nonempty BankDomain := ⟨⟨pole, N17_2Chart.pole_mem⟩⟩

/-- The chart of a random map is almost everywhere measurable when its values are. -/
theorem aemeas_bk {Q : Measure Ω} {F : Ω → SphereMap}
    (hF : ∀ p ∈ closure half, AEMeasurable (fun ω => F ω p) Q) : AEMeasurable (fun ω => bk (F ω)) Q :=
  evals_embedding.measurable_invFun.comp_aemeasurable
    (aemeasurable_pi_iff.2 fun n => hF _ (Subtype.prop (TopologicalSpace.denseSeq BankDomain n)))

/-- A random stage which is almost surely regular. -/
structure Fam (Q : Measure Ω) (V : Ω → Word) (X : Ω → Stage) : Prop where
  meas : AEMeasurable X Q
  reg : ∀ᵐ ω ∂Q, N42_1Fin.Reg (V ω) (X ω) ∧ 0 < (X ω).life

theorem pre_of_reg {v : Word} {a : Stage} (h : N42_1Fin.Reg v a) : N8_2Fin.Pre a :=
  ⟨h.gen, h.inj.mono (fun _ ht => le_of_lt (show _ < a.life from ht)), h.fr.1, h.zero, fun t ht => (h.fr.2.2.2 t ht).1⟩

namespace Fam

variable {Q : Measure Ω} {T : Ω → ℝ≥0} (h : Fam Q V X)
include h

theorem fix : ∃ Y : Ω → Stage, Measurable Y ∧ (∀ ω, Cont (Y ω)) ∧ (∀ ω, (Y ω).W 0 = 0) ∧ X =ᵐ[Q] Y := by
  refine ⟨fun ω => fixS (h.meas.mk X ω), measurable_fixS.comp h.meas.measurable_mk, fun ω => cont_fixS _,
    fun ω => fixS_zero _, ?_⟩
  filter_upwards [h.reg, h.meas.ae_eq_mk] with ω h1 h2
  have h3 : normS (X ω) = X ω := normS_eq (N2_3.good_of_regular (regular_of h1.1 h1.2))
  rw [← h2]
  unfold fixS
  rw [h3]
  exact (ite_eq_left h1.1.zero).symm

theorem segment (ht : AEMeasurable T Q) : AEMeasurable (fun ω => (X ω).segment (T ω)) Q := by
  obtain ⟨Y, hY, hc, h0, he⟩ := h.fix
  let T' := ht.mk T
  have hT : Measurable T' := ht.measurable_mk
  let R : Ω → RawCurve := fun ω => ⟨fun u => pt ((Y ω).η ((T' ω : ℝ) * (u : ℝ)).toNNReal),
    OnePoint.continuous_coe.comp ((hc ω).2.comp (continuous_real_toNNReal.comp
      (continuous_const.mul continuous_subtype_val)))⟩
  have hR : Measurable R := by
    refine ContinuousMap.measurable_iff_eval.2 fun u => ?_
    exact OnePoint.continuous_coe.measurable.comp (meas_eta_at hY hc
      ((hT.coe_nnreal_real.mul_const (u : ℝ)).real_toNNReal))
  refine ⟨fun ω => Curve.ofRaw (R ω), measurable_ofRaw.comp hR, ?_⟩
  filter_upwards [he, ht.ae_eq_mk, h.reg] with ω h1 h2 h3
  obtain ⟨R', h4, h5⟩ := h3.1.segment_eq (T ω)
  rw [h4]
  refine congrArg Curve.ofRaw (ContinuousMap.ext fun u => ?_)
  rw [h5, h1, h2]
  rfl

theorem reword (ht : AEMeasurable T Q) {U : Ω → Word} (hU : AEMeasurable U Q) :
    AEMeasurable (fun ω => (X ω).reword (U ω) (T ω)) Q := by
  obtain ⟨Y, hY, hc, h0, he⟩ := h.fix
  refine ⟨_, measurable_reword hY hc ht.measurable_mk hU.measurable_mk, ?_⟩
  filter_upwards [he, ht.ae_eq_mk, hU.ae_eq_mk] with ω h1 h2 h3
  rw [h1, h2, h3]

theorem loc (s : Side) (ht : AEMeasurable T Q) {x : Ω → ℝ} (hx : AEMeasurable x Q) :
    AEMeasurable (fun ω => loc s (X ω).toDrive.realDriver (T ω) (x ω)) Q := by
  obtain ⟨Y, hY, hc, h0, he⟩ := h.fix
  let T' := ht.mk T
  let x' := hx.mk x
  have hT : Measurable T' := ht.measurable_mk
  have hx' : Measurable x' := hx.measurable_mk
  have hr : ∀ (sg : ℝ) {z : Ω → ℝ}, Measurable z → Measurable fun ω =>
      rightImg (fun r : ℝ => sg * (Y ω).W r.toNNReal) (z ω) (T' ω) := fun sg z hz =>
    InteractingSLE.Theorem14.GW2Nv.measurable_rightImg_at (W := fun t ω => sg * (Y ω).W t)
      (fun t => (meas_W hY t).const_mul sg) (fun ω => (hc ω).1.1.const_mul sg |>.comp continuous_id) hz hT
  have hW : Measurable fun ω => (Y ω).toDrive.realDriver (T' ω) := by
    have h1 := meas_W_at hY hc hT
    simpa only [Drive.realDriver, Real.toNNReal_coe] using h1
  refine ⟨fun ω => N7_3Fin.loc s (Y ω).toDrive.realDriver (T' ω) (x' ω), ?_, ?_⟩
  · cases s
    · have h1 := hr (-1) hx'.neg
      simp only [neg_one_mul] at h1
      exact h1.neg.sub hW
    · have h1 := hr 1 hx'
      simp only [one_mul] at h1
      exact h1.sub hW
  · filter_upwards [he, ht.ae_eq_mk, hx.ae_eq_mk] with ω h1 h2 h3
    rw [h1, h2, h3]

theorem zip (ht : AEMeasurable T Q) (htl : ∀ᵐ ω ∂Q, 0 < T ω ∧ (T ω : ℝ≥0∞) < (X ω).life)
    {p : Sph} (hp : p ∈ closure half) : AEMeasurable (fun ω => (X ω).zipChart (T ω) p) Q := by
  obtain ⟨Y, hY, hc, h0, he⟩ := h.fix
  refine aemeasurable_closure (D := half) (F := fun ω => (X ω).zipChart (T ω)) ?_ ?_ hp
  · filter_upwards [h.reg, htl] with ω h1 h3
    exact ((pre_of_reg h1.1).zips h3.1).1
  · rintro _ ⟨z, hz, rfl⟩
    have h1 := OnePoint.continuous_coe.measurable.comp
      (N37_3Gm.measurable_unzip hY (fun g => (hc g).1.1) h0 ht.measurable_mk hz)
    refine ⟨_, h1, ?_⟩
    filter_upwards [h.reg, htl, he, ht.ae_eq_mk] with ω h1 h3 h4 h5
    rw [(h1.1.unzip h3.2.le).1 z hz, h4, h5]
    rfl

end Fam

end IGBlueprint.Lib.N7_4FinMK
