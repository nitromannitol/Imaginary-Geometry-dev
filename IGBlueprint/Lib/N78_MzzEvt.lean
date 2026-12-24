import IGBlueprint.Lib.N78_MzzSet
import IGBlueprint.Lib.N78_MzzWit
import IGBlueprint.Lib.N78_MzrCut
import IGBlueprint.Lib.N78_MziEnd
import IGBlueprint.Lib.N78_MxuStp

/-!
# Node 78.1, `EventStep`: one pair

`both_null`: `both` is a null measurable set of fields. `same_meas`: two curves with the same points in the open half plane are a measurable condition.
**`event_null`**: for one good pair `x` and a set `G` of trials which is seen from the outside as a Borel set `V₁` (of what is read of a trial), the event of `EventStep` is null
measurable: it is the projection of a Borel set along the standard space `Rd`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Mzz
open IGBlueprint IGBlueprint.Lib IGBlueprint.E3
open IGBlueprint.Lib.N77_1Fin (Ana)
open IGBlueprint.Lib.N78_Mxf (Stop SameLens Witness)
open IGBlueprint.Lib.N78_Mxy (look lineAt lensM zM zH TipFits HeadClaim)
open IGBlueprint.Lib.N78_Mxv
open IGBlueprint.Lib.N78_Mzf (both)
open IGBlueprint.Lib.N78_Mzr (WitAt)
open IGBlueprint.Lib.N78_Muf (wOf)

attribute [-instance] IGBlueprint.curveTopology
attribute [local instance] IGBlueprint.Piece.GACross.sph_borel IGBlueprint.Lib.CurveBorel.sphMetric IGBlueprint.Lib.CurveBorel.sph_secondCountable

/-- **`both` is null measurable.** -/
theorem both_null {p : PairParameters} (hp : p.good) {e : Exp} {j : Bool} {x : DirectedPair} (hs : e.side false ≠ e.side true) (hx : SameLens e j (pr x j)) :
    NullMeasurableSet {h | both p e j x h} ((movingWord p j).field p.q) := by
  have h1 := N78_Mzi.reads_condH.meas p hp j (near e j (!j)) (zM e j x) (zH e j x) (N78_Mxf.point_mem hx.1) (N78_Mxf.point_mem hx.2.1)
  refine h1.congr (Filter.eventuallyEqSet_iff.2 ?_)
  filter_upwards [N78_Mom.ae_chordX ⟨hp.1.1, hp.1.2⟩ (N78_Mpk.moving_legal hp j)] with h a
  refine ⟨fun b => N78_Mzi.gives_joinedH p e j x h hs b, fun b => ⟨⟨a.1, b.1⟩, ?_⟩⟩
  have hl : ∃ y : ℝ, GapLands (zH e j x) (seedLine p.q (movingWord p j) (zH e j x) (turn p j (e.side j)) h) y := b.2
  rw [flag_other hs]; exact hl

theorem half_isOpen : IsOpen half := by
  have h : IsOpen QuantumZipper.H := isOpen_lt continuous_const Complex.continuous_im
  exact OnePoint.isOpen_image_coe.2 h

theorem sub_iff {a b : Curve} : a.trace ∩ half ⊆ b.trace ↔ ∀ q : ℚ, ((q : ℝ) ∈ Ioo (0 : ℝ) 1 ∧ a.run q ∈ half) → a.run q ∈ b.trace := by
  constructor
  · rintro h q ⟨h1, h2⟩
    exact h ⟨⟨q, Ioo_subset_Icc_self h1, rfl⟩, h2⟩
  · rintro h _ ⟨⟨t, ht, rfl⟩, h2⟩
    by_contra hn
    have hb : IsClosed b.trace := N9_8.isClosed_trace b
    have ho : IsOpen (a.run ⁻¹' (half ∩ b.traceᶜ)) := (half_isOpen.inter hb.isOpen_compl).preimage (N17_2Window.continuous_run a)
    have hc : t ∈ closure (Ioo (0 : ℝ) 1) := by rw [closure_Ioo zero_ne_one]; exact ht
    obtain ⟨s, s1, s2⟩ := mem_closure_iff.1 hc _ ho ⟨h2, hn⟩
    obtain ⟨q, q1⟩ := (Rat.denseRange_cast (𝕜 := ℝ)).exists_mem_open (ho.inter isOpen_Ioo) ⟨s, s1, s2⟩
    exact q1.1.2 (h q ⟨q1.2, q1.1.1⟩)

theorem sub_meas {Ω : Type} [MeasurableSpace Ω] {a b : Ω → Curve} (ha : Measurable a) (hb : Measurable b) : MeasurableSet {ω | (a ω).trace ∩ half ⊆ (b ω).trace} := by
  simp only [sub_iff]
  have hr : ∀ q : ℚ, Measurable fun ω => (a ω).run q := fun q => (N1_1.measurable_run _).comp ha
  refine measurableSet_setOfPred.2 (.forall fun q => .imp (measurable_const.and (measurableSet_setOfPred.1 ((hr q) half_isOpen.measurableSet))) ?_)
  exact measurableSet_setOfPred.1 (((hr q).prodMk hb) N43_4Fin.measurableSet_mem_trace)

theorem same_meas {Ω : Type} [MeasurableSpace Ω] {a b : Ω → Curve} (ha : Measurable a) (hb : Measurable b) :
    MeasurableSet {ω | (a ω).trace ∩ half = (b ω).trace ∩ half} := by
  convert (sub_meas ha hb).inter (sub_meas hb ha) using 1
  ext ω
  exact ⟨fun h => ⟨fun z hz => (h ▸ hz : z ∈ (b ω).trace ∩ half).1, fun z hz => (h.symm ▸ hz : z ∈ (a ω).trace ∩ half).1⟩,
    fun h => Subset.antisymm (fun z hz => ⟨h.1 hz, hz.2⟩) fun z hz => ⟨h.2 hz, hz.2⟩⟩

theorem head_meas {S : Stop} (hS : S.good) : Measurable S.head := by
  cases S with
  | none => exact measurable_const
  | some S => exact N78_Mxu.head_meas hS.1

theorem ax_eq {e : Exp} (δ : Decor) (u D : ℝ) (j : Bool) (x' : DirectedPair) (γ : Ray × Ray) (b : Bool) : aux e x' γ b = ax b (Dat e δ u D j (x', γ)) := by
  cases b <;> rfl

/-- The relation between a field and what is read of a trial is Borel. -/
theorem rel_meas {A : Type} [MeasurableSpace A] {j : Bool} {V₁ : Set Rd} (hV : MeasurableSet V₁) {k₀ : ℕ} {c : Prop} {F : HField → Sph} (hF : Measurable F)
    {R : DirectedPair → Curve × (ℕ → Curve)} {T : DirectedPair → Curve} (hR : Measurable R) (hT : Measurable T) {r₀ : Curve × (ℕ → Curve)}
    {τ : HField → Curve × Curve × Curve × A} (hτ : Measurable τ) :
    Measurable fun w : HField × Rd => w.2 ∈ V₁ ∧ w.2.2.1.1 = true ∧ w.2.2.1.2.1 = k₀ ∧ (c → F w.1 = w.2.2.1.2.2) ∧ R w.2.1 = r₀ ∧ T w.2.1 = (τ w.1).1 ∧
      ax (!j) w.2 = (τ w.1).2.1 ∧ ax j w.2 = (τ w.1).2.2.1 := by
  have i1 : StandardBorelSpace Curve := N56_3Fin.borel_curve
  have i3 : StandardBorelSpace Sph := inferInstance
  have E {A : Type} [MeasurableSpace A] [StandardBorelSpace A] {f g : HField × Rd → A} (hf : Measurable f) (hg : Measurable g) : Measurable fun w => f w = g w :=
    measurableSet_setOfPred.1 (measurableSet_eq_fun hf hg)
  have t : Measurable fun w : HField × Rd => τ w.1 := hτ.comp measurable_fst
  have v : Measurable fun w : HField × Rd => w.2 := measurable_snd
  have q1 : Measurable fun w : HField × Rd => w.2 ∈ V₁ := measurableSet_setOfPred.1 (v hV)
  have q2 : Measurable fun w : HField × Rd => w.2.2.1.1 = true := E v.snd.fst.fst measurable_const
  have q3 : Measurable fun w : HField × Rd => w.2.2.1.2.1 = k₀ := E v.snd.fst.snd.fst measurable_const
  have q4 : Measurable fun w : HField × Rd => F w.1 = w.2.2.1.2.2 := E (hF.comp measurable_fst) v.snd.fst.snd.snd
  have q5 : Measurable fun w : HField × Rd => R w.2.1 = r₀ := E (hR.comp v.fst) measurable_const
  have q6 : Measurable fun w : HField × Rd => T w.2.1 = (τ w.1).1 := E (hT.comp v.fst) t.fst
  have q7 : Measurable fun w : HField × Rd => ax (!j) w.2 = (τ w.1).2.1 := E ((ax_meas _).comp v) t.snd.fst
  have q8 : Measurable fun w : HField × Rd => ax j w.2 = (τ w.1).2.2.1 := E ((ax_meas _).comp v) t.snd.snd.fst
  exact q1.and (q2.and (q3.and ((measurable_const.imp q4).and (q5.and (q6.and (q7.and q8))))))

/-- **The event for one pair.** -/
theorem event_null {p : PairParameters} (hp : p.good) {e : Exp} {j : Bool} {δ : Decor} {u D : ℝ} {x : DirectedPair} (hx : SeedM.Good (sj j x)) (hsame : SameLens e j (pr x j))
    (hc : ContinuousOn (look (lensM e j x)) (closure half)) {G : Set (DirectedPair × (Ray × Ray))} {V₁ : Set Rd} (hV : MeasurableSet V₁)
    (h1 : ∀ z ∈ G, Dat e δ u D j z ∈ V₁) (h2 : ∀ v ∈ V₁, ∃ z ∈ G, Dat e δ u D j z = v) (h3 : ∀ z ∈ G, SeedM.Good (sj j z.1))
    {R : ℂ → DirectedPair → Curve × (ℕ → Curve)} {T : ℂ → DirectedPair → Curve} (hR : ∀ s, Measurable (R s)) (hT : ∀ s, Measurable (T s))
    (h4 : ∀ z ∈ G, ∀ s, Complex.exp s = e.seed (!j) → rec j s z.1 = R s z.1 ∧ (Same (pr z.1 j) s s → trv s (sj j z.1) = T s z.1))
    (hH : HeadClaim p u δ e D j G x) {S : Stop} (hS : S.good) (k₀ : ℕ) :
    NullMeasurableSet {h | both p e j x h ∧ ∃ x' γ, WitAt p u δ e D j G x S k₀ h x' γ} ((movingWord p j).field p.q) := by
  have i0 := rd_std
  have i1 : StandardBorelSpace Curve := N56_3Fin.borel_curve
  have i2 : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have i3 : IsProbabilityMeasure ((movingWord p j).field p.q) := N7_1F.isProb_word _ _
  by_cases ex : ∃ h x₁ γ₁, Witness p e δ u D j G x h x₁ γ₁
  swap
  · rw [show {h | both p e j x h ∧ ∃ x' γ, WitAt p u δ e D j G x S k₀ h x' γ} = ∅ from
      eq_empty_of_forall_notMem fun h ⟨_, x', γ, w⟩ => ex ⟨h, x', γ, w.1⟩]
    exact MeasurableSet.empty.nullMeasurableSet
  obtain ⟨h₀, x₁, γ₁, hin, hsuc, hpr, -⟩ := ex
  have hs : e.side false ≠ e.side true := hsuc.1.2.2.2.1
  obtain ⟨sm, sh, hL⟩ := logs_of_base hp hsuc.1 (h3 _ hin)
  have hL : Logs e j (pr x j) sm sh := by
    have e1 : pr x₁ j = pr x j := hpr
    rwa [e1] at hL
  obtain ⟨a1, a2, a3⟩ := (same_iff (good_lifts hx)).1 hL.2.2
  have hself : Same (pr x j) sm sm := same_self.2 a1
  obtain ⟨τ, hτ, hτe⟩ := (field_law hp j (near e j (!j)) a1 a2 a3).1
  obtain ⟨Sk, hSk, hHk⟩ := hH k₀
  have hX : Measurable fun h : HField => lineAt p j h :=
    (N78_Mpk.given_chord ⟨hp.1.1, hp.1.2.le⟩ (N5_2.ready_of_legal (N78_Mpk.moving_legal hp j))).1
  have hlk : Measurable (look (lensM e j x)) := N78_Mxy.look_meas hc
  have m1 : MeasurableSet {h : HField | (Sk.head (lineAt p j h)).trace ∩ half = (S.head (lineAt p j h)).trace ∩ half} :=
    same_meas ((head_meas hSk).comp hX) ((head_meas hS).comp hX)
  have hF : Measurable fun h : HField => look (lensM e j x) (S.head (lineAt p j h)).finish := hlk.comp ((N1_1.measurable_run 1).comp ((head_meas hS).comp hX))
  have hB := rel_meas (j := j) hV (k₀ := k₀) (c := S ≠ none) hF (hR sm) (hT sm) (r₀ := rec j sm x) hτ
  have m2 : NullMeasurableSet {h : HField | ∃ v : Rd, v ∈ V₁ ∧ v.2.1.1 = true ∧ v.2.1.2.1 = k₀ ∧ (S ≠ none → look (lensM e j x) (S.head (lineAt p j h)).finish = v.2.1.2.2) ∧
      R sm v.1 = rec j sm x ∧ T sm v.1 = (τ h).1 ∧ ax (!j) v = (τ h).2.1 ∧ ax j v = (τ h).2.2.1} ((movingWord p j).field p.q) := (Ana.ex (.of_meas hB)).null _
  refine ((both_null hp hs hsame).inter (m1.nullMeasurableSet.inter m2)).congr (Filter.eventuallyEqSet_iff.2 ?_)
  filter_upwards [hτe, hHk] with h b1 b2
  constructor
  · rintro ⟨c1, c2, v, d1, d2, d3, d4, d5, d6, d7, d8⟩
    obtain ⟨⟨x', γ⟩, g1, rfl⟩ := h2 v d1
    obtain ⟨r1, r2⟩ := h4 _ g1 sm hL.1
    have hrec : rec j sm x' = rec j sm x := r1.trans d5
    have hq : pr x' j = pr x j := congrArg Prod.fst hrec
    have hw : Witness p e δ u D j G x h x' γ := by
      refine (wit_iff hx hL hs).2 ⟨g1, (N78_Muf.test_iff x' γ 0).1 d2, hrec, ?_, ?_, ?_⟩
      · rw [b1]; exact (r2 (show Same (pr x' j) sm sm by rw [hq]; exact hself)).trans d6
      · rw [b1]; exact (ax_eq δ u D j x' γ (!j)).trans d7
      · rw [b1]; exact (ax_eq δ u D j x' γ j).trans d8
    have hf := (b2 x' γ hw d3).2
    exact ⟨c1, x', γ, hw, d3, hf.1.trans c2, d4⟩
  · rintro ⟨c1, x', γ, hw, d3, hf⟩
    have hk := (b2 x' γ hw d3).2
    obtain ⟨g1, g2, g3, g4, g5, g6⟩ := (wit_iff hx hL hs).1 hw
    obtain ⟨r1, r2⟩ := h4 _ g1 sm hL.1
    have hq : pr x' j = pr x j := congrArg Prod.fst g3
    rw [b1] at g4 g5 g6
    refine ⟨c1, hk.1.symm.trans hf.1, Dat e δ u D j (x', γ), h1 _ g1, (N78_Muf.test_iff x' γ 0).2 g2, d3, hf.2, r1.symm.trans g3, ?_, (ax_eq δ u D j x' γ (!j)).symm.trans g5, (ax_eq δ u D j x' γ j).symm.trans g6⟩
    exact (r2 (show Same (pr x' j) sm sm by rw [hq]; exact hself)).symm.trans g4

end IGBlueprint.Lib.N78_Mzz
