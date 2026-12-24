import IGBlueprint.Lib.N11_4StrokesUp
import IGBlueprint.Lib.N36_3NullAnalytic
import IGBlueprint.Lib.N11_1RepRec

/-!
# Node 11.4, the downward stroke

`StrokesDown`, word for word as in the sub-root of 11.4. The wall left by the upward walk is a choice
from the arc, and the entry cursor of the downward walk is a function of this wall. Its word is also read
off the history of the downward pass, so it is almost everywhere a measurable function of the arc (an
analytic set is null measurable). The fresh field at the entry cursor gives the first stage.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N11_4Strokes

open IGBlueprint
open IGBlueprint.Lib.N7_3Fin

attribute [local instance] PathMeasurable.sph_borel
attribute [-instance] IGBlueprint.curveTopology

/-- The exposed wall left by a walk with arc `c`. -/
def remOf (s : Side) (u : Wall) (c : Curve) : Wall :=
  Classical.epsilon fun v : Wall => v.valid ∧ (∀ i, v.diff i ≠ 0) ∧
    (∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), v.val r =
      if (∀ᶠ a in 𝓝 r, (incident c s.opp.sign).chart (realPt (s.sign*a)) ∈ s.physicalRay)
      then u.val |(incident c s.opp.sign).atReal (s.sign*r)| else 0)

def connectedDown (k : ℝ) (s : Side) (u : Wall) (c : Curve) : Cursor := connected k s.opp (remOf s u c).flip

def StrokesDown : Prop :=
  ∀ (k : ℝ), ordinary k → ∀ (s : Side) (u : Wall), u.valid →
    ∃ (κ : Kernel Curve Stage) (J : Measure ((Curve × Stage) × Curve)), IsMarkovKernel κ ∧
      (∀ᵐ c ∂upLaw k s u, (connectedDown k s u c).done = false →
        (connectedDown k s u c).w.ready ∧ κ c = stageLaw k (connectedDown k s u c).w) ∧
      J.map Prod.fst = upLaw k s u ⊗ₘ κ ∧
      J.map (fun z => (z.1.1, z.2)) = directWalkLaw k s u ∧
      ∀ᵐ z ∂J, (connectedDown k s u z.1.1).done = false →
        (((connectedDown k s u z.1.1).past.join
            (z.1.2.path.map (connectedDown k s u z.1.1).chart)).map
          ((incident z.1.1 s.opp.sign).chart ∘ exchange)).Prefix z.2

/-! ### Arbitrary properties of an image measure -/

section Image

variable {X Y Z : Type*} [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace Y]
  [StandardBorelSpace Y] [MeasurableSpace Z] {P : Measure X} [IsFiniteMeasure P] {a : X → Y}

theorem image_null {b : X → Y} (hb : Measurable b) {s : Set X} (hs : MeasurableSet s) (μ : Measure Y)
    [IsFiniteMeasure μ] : NullMeasurableSet (b '' s) μ := by
  letI := upgradeStandardBorel Y
  exact N36_3.nullMeasurableSet_of_analytic μ (hs.analyticSet_image hb)

theorem image_full {b : X → Y} (hb : Measurable b) {G : Set X} (hG : MeasurableSet G) (h0 : P Gᶜ = 0) :
    ∀ᵐ y ∂P.map b, y ∈ b '' G := by
  have h1 := (image_null hb hG (P.map b)).compl
  rw [ae_iff]
  show (P.map b) (b '' G)ᶜ = 0
  rw [Measure.map_apply₀ hb.aemeasurable h1]
  exact measure_mono_null (fun x hx hxG => hx (mem_image_of_mem b hxG)) h0

/-- A property that holds at almost every `a x` holds almost everywhere for the image measure. No
measurability of the property is needed. -/
theorem ae_map_any (ha : AEMeasurable a P) {Q : Y → Prop} (h : ∀ᵐ x ∂P, Q (a x)) :
    ∀ᵐ y ∂P.map a, Q y := by
  set b := ha.mk a
  have hb : Measurable b := ha.measurable_mk
  have h1 : ∀ᵐ x ∂P, Q (a x) ∧ a x = b x := h.and ha.ae_eq_mk
  set G : Set X := (toMeasurable P {x | ¬ (Q (a x) ∧ a x = b x)})ᶜ with hGdef
  have hG : MeasurableSet G := (measurableSet_toMeasurable _ _).compl
  have h0 : P Gᶜ = 0 := by
    rw [hGdef, compl_compl, measure_toMeasurable]
    exact ae_iff.1 h1
  have hGQ : ∀ x ∈ G, Q (a x) ∧ a x = b x := fun x hx => by
    by_contra hc
    exact hx (subset_toMeasurable _ _ hc)
  rw [Measure.map_congr ha.ae_eq_mk]
  filter_upwards [image_full hb hG h0] with y hy
  obtain ⟨x, hx, rfl⟩ := hy
  rw [← (hGQ x hx).2]
  exact (hGQ x hx).1

/-- A function on `Y` whose composition with `a` is measurable is measurable for the image measure. -/
theorem aemeasurable_of_comp [MeasurableSpace.CountablyGenerated Z] [Nonempty Z] (ha : AEMeasurable a P)
    {F : X → Z} (hF : AEMeasurable F P) {f : Y → Z} (h : ∀ᵐ x ∂P, F x = f (a x)) :
    AEMeasurable f (P.map a) := by
  set b := ha.mk a
  have hb : Measurable b := ha.measurable_mk
  set F' := hF.mk F
  have hF' : Measurable F' := hF.measurable_mk
  have h1 : ∀ᵐ x ∂P, F x = f (a x) ∧ a x = b x ∧ F x = F' x := by
    filter_upwards [h, ha.ae_eq_mk, hF.ae_eq_mk] with x u v w using ⟨u, v, w⟩
  set G : Set X := (toMeasurable P {x | ¬ (F x = f (a x) ∧ a x = b x ∧ F x = F' x)})ᶜ with hGdef
  have hG : MeasurableSet G := (measurableSet_toMeasurable _ _).compl
  have h0 : P Gᶜ = 0 := by
    rw [hGdef, compl_compl, measure_toMeasurable]
    exact ae_iff.1 h1
  have hGQ : ∀ x ∈ G, f (b x) = F' x := fun x hx => by
    have h2 : F x = f (a x) ∧ a x = b x ∧ F x = F' x := by
      by_contra hc
      exact hx (subset_toMeasurable _ _ hc)
    rw [← h2.2.1, ← h2.1, h2.2.2]
  rw [Measure.map_congr ha.ae_eq_mk]
  refine NullMeasurable.aemeasurable fun B hB => ?_
  refine (image_null hb (hG.inter (hF' hB)) (P.map b)).congr ?_
  filter_upwards [image_full hb hG h0] with y hy
  obtain ⟨x, hx, rfl⟩ := hy
  refine propext ⟨?_, fun hy => ⟨x, ⟨hx, ?_⟩, rfl⟩⟩
  · rintro ⟨x', ⟨hx', hB'⟩, e⟩
    show f (b x) ∈ B
    rw [← e, hGQ x' hx']
    exact hB'
  · show F' x ∈ B
    rw [← hGQ x hx]
    exact hy

end Image

/-! ### One pass, at its entry cursor -/

theorem entry {k : ℝ} (hk : ordinary k) {s : Side} {v : Wall} (hv : v.valid) {h : HField}
    (hR : Regular (upPass k s v h)) :
    ∃ m, (∀ j < m, ¬ Halt ((upPass k s v h).cursor j)) ∧ Halt ((upPass k s v h).cursor m) ∧
      Same ((upPass k s v h).cursor m) (connected k s v) := by
  have hs := fun j => same_iter (k := k) (s := s) (c := Cursor.beginPass k s v h)
    (d := Cursor.beginPass k s v 0) ⟨rfl, rfl, rfl, rfl⟩ j
  set N := v.steps.length + 1 with hN
  have hex : ∃ n, n ≤ N ∧ Halt ((adv k s)^[n] (Cursor.beginPass k s v 0)) := by
    by_contra hcon
    have hno : ∀ j ≤ N, ¬ Halt ((adv k s)^[j] (Cursor.beginPass k s v h)) := fun j hj hh =>
      hcon ⟨j, hj, (hs j).halt.1 hh⟩
    have hc := cursor_adv (k := k) (s := s) (u := v) (h := h) N fun j hj => hno j hj.le
    have hnd : ((upPass k s v h).cursor N).done = false := by
      rw [hc, ← Bool.not_eq_true]
      exact fun x => hno N le_rfl (Or.inl x)
    have h1 : N + (ahead ((upPass k s v h).cursor N).w s).card ≤ (ahead (passWord k s v) s).card :=
      (st_all (p := upPass k s v h) hk hv hR N hnd).2
    have h2 := ahead_card k s hv
    omega
  have hex' : ∃ n, Halt ((adv k s)^[n] (Cursor.beginPass k s v 0)) :=
    let ⟨n, _, h⟩ := hex
    ⟨n, h⟩
  set m := Nat.find hex' with hm
  have hmH : Halt ((adv k s)^[m] (Cursor.beginPass k s v 0)) := Nat.find_spec hex'
  have hmN : m ≤ N := by
    obtain ⟨n, hn, h⟩ := hex
    exact (Nat.find_min' hex' h).trans hn
  have hcon : connected k s v = (adv k s)^[m] (Cursor.beginPass k s v 0) := by
    show (adv k s)^[N] (Cursor.beginPass k s v 0) = _
    conv_lhs => rw [← Nat.sub_add_cancel hmN, Function.iterate_add_apply]
    refine Function.iterate_fixed ?_ _
    unfold Halt at hmH
    exact if_pos hmH
  have hcur : ∀ j ≤ m, (upPass k s v h).cursor j = (adv k s)^[j] (Cursor.beginPass k s v h) :=
    fun j hj => cursor_adv j fun i hi x => Nat.find_min hex' (hi.trans_le hj) ((hs i).halt.1 x)
  refine ⟨m, fun j hj x => ?_, ?_, ?_⟩
  · rw [hcur j hj.le] at x
    exact Nat.find_min hex' hj ((hs j).halt.1 x)
  · rw [hcur m le_rfl]
    exact (hs m).halt.2 hmH
  · rw [hcur m le_rfl, hcon]
    exact hs m

theorem ordered_all {p : Pass} (hk : ordinary p.k) (hu : p.data.valid) (hR : Regular p) (n : ℕ) :
    (p.cursor n).w.ordered := by
  by_cases hd : (p.cursor n).done = false
  · exact (st_all hk hu hR n hd).1.ord
  · rw [Bool.not_eq_false] at hd
    obtain ⟨j, hj0, hj1⟩ := exists_end hk hu hR
    have h1 : j + 1 ≤ n := by
      by_contra hc
      have h2 := cursor_done hd j (by omega)
      rw [h2, hd] at hj0
      exact Bool.noConfusion hj0
    rw [cursor_done hj1 n h1, done_of_last hj0 (last_of_done hk hu hR hj0 hj1)]
    exact (st_all hk hu hR j hj0).1.ord

/-- The trace up to the end of the first stochastic piece is a prefix of the arc. -/
theorem arc_prefix {p : Pass} (hk : ordinary p.k) (hu : p.data.valid) (hR : Regular p) {m : ℕ}
    (hmd : (p.cursor m).done = false) (hr : (p.cursor m).w.ready) :
    ((p.cursor m).past.join ((sampleStage (p.k, (p.cursor m).w, (p.cursor m).h)).path.map
      (p.cursor m).chart)).Prefix p.arc := by
  have hpast : (p.cursor (m + 1)).past = (p.cursor m).past.join
      ((sampleStage (p.k, (p.cursor m).w, (p.cursor m).h)).path.map (p.cursor m).chart) := by
    rw [cursor_succ, N9_3Fin.step_past hmd]
    unfold N9_3Fin.pieceOf
    rw [if_pos hr]
  have hchain : ∀ n, m + 1 ≤ n → (p.cursor (m + 1)).past.Prefix (p.cursor n).past := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact prefix_refl _
    | succ n _ ih =>
      by_cases hdn : (p.cursor n).done = true
      · rw [cursor_done hdn (n + 1) (Nat.le_succ n)]
        exact ih
      · exact StrongMarkov.prefix_trans ih (N10_9Fin.grow hk hu hR (Bool.not_eq_true _ ▸ hdn)).1
  obtain ⟨j, hj0, hj1⟩ := exists_end hk hu hR
  have hlen := length_eq hj0 hj1
  show ((p.cursor m).past.join ((sampleStage (p.k, (p.cursor m).w, (p.cursor m).h)).path.map
    (p.cursor m).chart)).Prefix (p.cursor p.length).past
  rw [hlen, ← cursor_done hj1 (max (j + 1) (m + 1)) (le_max_left _ _), ← hpast]
  exact hchain _ (le_max_right _ _)

/-! ### The entry cursor, read off the records -/

/-- A record at which the walk is finished or can launch. -/
def HaltR (r : N8_1Fin.Rec) : Prop := r.2.2.1 = true ∨ N42_1EventRead.ready r.2.1

def atR (H : ℕ → N8_1Fin.Rec) : ℕ := sInf {n | HaltR (H n)}

theorem measurableSet_haltR (n : ℕ) : MeasurableSet {H : ℕ → N8_1Fin.Rec | HaltR (H n)} := by
  have h1 : Measurable fun H : ℕ → N8_1Fin.Rec => (H n).2.2.1 :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_pi_apply n)))
  have h2 : Measurable fun H : ℕ → N8_1Fin.Rec => (H n).2.1 :=
    measurable_fst.comp (measurable_snd.comp (measurable_pi_apply n))
  exact (h1 (measurableSet_singleton true)).union (h2 N42_1EventRead.measurableSet_ready)

theorem measurable_atR : Measurable atR := by
  refine measurable_to_countable' fun n => ?_
  have e : atR ⁻¹' {n} = ({H | HaltR (H n)} ∩ ⋂ j ∈ Iio n, {H | HaltR (H j)}ᶜ) ∪
      {H | n = 0 ∧ ∀ j, ¬ HaltR (H j)} := by
    ext H
    simp only [mem_preimage, mem_singleton_iff, mem_union, mem_inter_iff, mem_iInter, mem_Iio,
      mem_compl_iff, mem_setOf_eq]
    by_cases hex : ∃ j, HaltR (H j)
    · have h1 : atR H = Nat.find hex := Nat.sInf_def hex
      rw [h1, Nat.find_eq_iff]
      constructor
      · exact fun h => Or.inl h
      · rintro (h | ⟨-, h⟩)
        · exact h
        · exact absurd hex (not_exists.2 h)
    · have h1 : atR H = 0 := by
        have : {j | HaltR (H j)} = ∅ := eq_empty_of_forall_notMem fun j hj => hex ⟨j, hj⟩
        unfold atR
        rw [this, Nat.sInf_empty]
      rw [h1]
      constructor
      · exact fun h => Or.inr ⟨h.symm, not_exists.1 hex⟩
      · rintro (⟨h, -⟩ | ⟨h, -⟩)
        · exact absurd ⟨n, h⟩ hex
        · exact h.symm
  rw [e]
  refine ((measurableSet_haltR n).inter (.biInter (to_countable _) fun j _ =>
    (measurableSet_haltR j).compl)).union ?_
  by_cases hn : n = 0
  · simp only [hn, true_and, setOf_forall]
    exact .iInter fun j => (measurableSet_haltR j).compl
  · simp only [hn, false_and, setOf_false, MeasurableSet.empty]

theorem measurable_recAt {β : Type} [MeasurableSpace β] {g : N8_1Fin.Rec → β} (hg : Measurable g) :
    Measurable fun H : ℕ → N8_1Fin.Rec => g (H (atR H)) := by
  have h1 : Measurable fun z : ℕ × (ℕ → N8_1Fin.Rec) => g (z.2 z.1) :=
    measurable_from_prod_countable_right fun n => hg.comp (measurable_pi_apply n)
  exact h1.comp (measurable_atR.prodMk measurable_id)

/-! ### The stage kernel of a word -/

def stageK (k : ℝ) : Kernel Word Stage :=
  (Kernel.id ×ₖ WK k).map fun z => sampleStage (k, z.1, z.2)

theorem measurable_stageS (k : ℝ) : Measurable fun z : Word × HField => sampleStage (k, z.1, z.2) :=
  N42_1Fin.sampler.1.comp (measurable_const.prodMk (measurable_fst.prodMk measurable_snd))

instance (k : ℝ) : IsMarkovKernel (stageK k) :=
  Kernel.IsMarkovKernel.map _ (measurable_stageS k)

theorem stageK_apply (k : ℝ) (w : Word) :
    stageK k w = (WK k w).map fun y => sampleStage (k, w, y) := by
  unfold stageK
  rw [Kernel.map_apply _ (measurable_stageS k), Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod,
    Measure.map_map (measurable_stageS k) measurable_prodMk_left]
  rfl

theorem stageK_ready {k : ℝ} (hk : ordinary k) {w : Word} (hw : w.ready) : stageK k w = stageLaw k w := by
  rw [stageK_apply, WK_eq hk hw.1]
  have hsm : Measurable fun y : HField => sampleStage (k, w, y) :=
    (measurable_stageS k).comp (measurable_const.prodMk measurable_id)
  have h1 : (coupled k w).map Prod.fst = stageLaw k w := N15_6.coupled_fst hk.1 hw.1
  have h2 : (coupled k w).map Prod.snd = w.field k := N37_3.coupled_snd hk.1 hw.1
  rw [← h2, Measure.map_map hsm measurable_snd, ← h1]
  exact Measure.map_congr (N42_1Fin.sampler.2 k hk w hw)

theorem good_ae {k : ℝ} {w : Word} (hk : 0 < k) (hw : w.ordered) :
    ∀ᵐ a ∂stageLaw k w, a ∈ PathMeasurable.good := by
  have hS : IsStageLaw k w (stageLaw k w) :=
    Classical.epsilon_spec (StageLaw.exists_isStageLaw hk hw)
  obtain ⟨e, X, ⟨-, -, hae⟩, hXa, hlaw⟩ := hS
  rw [← hlaw, ae_map_iff (p := fun a : Stage => a ∈ PathMeasurable.good) hXa
    PathMeasurable.measurableSet_good]
  filter_upwards [hae] with ω h
  exact PathMeasurable.good_of_generated h.2

/-! ### The downward stroke -/

theorem strokes_down : StrokesDown := by
  intro k hk s u hu
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have : SecondCountableTopology Curve := UniformSpace.secondCountable_of_separable Curve
  set P := (passWord k s u).field k with hPdef
  have hP : IsProbabilityMeasure P := N7_1F.isProb_word k _
  have hb := N7_3Fin.base k hk s u hu
  have hmeas : AEMeasurable (bothPasses k s u) P := (N8_1Fin.dbl_of hb).meas
  set A : HField → Curve := fun h => (upPass k s u h).arc with hAdef
  set B : HField → Curve := fun h => (upPass k s u h).downArc with hBdef
  have hA : AEMeasurable A P := hmeas.fst
  have hB : AEMeasurable B P := hmeas.snd
  set p' : HField → Pass := fun h => (upPass k s u h).down with hp'
  have hE : AEMeasurable (fun h => (p' h).endHistory) P := hb.dn.2.1.snd.fst
  set eH := hE.mk _ with heH
  have heHm : Measurable eH := hE.measurable_mk
  set M : HField → ℕ := fun h => atR (eH h) with hMdef
  have hMm : Measurable M := measurable_atR.comp heHm
  -- the almost sure facts
  have hregD := (N9_3Fin.two_of hk hu hb.up hb.dn hmeas).regD
  have hfact : ∀ᵐ h ∂P, ∃ m, M h = m ∧ (∀ j < m, ¬ Halt ((p' h).cursor j)) ∧ Halt ((p' h).cursor m) ∧
      Same ((p' h).cursor m) (connectedDown k s u (A h)) ∧ (p' h).data.valid ∧ Regular (p' h) ∧
      (upPass k s u h).good ∧ (p' h).good := by
    filter_upwards [two_good hk hu, hregD, hE.ae_eq_mk] with h hg hR he0
    have he : (p' h).endHistory = eH h := he0
    have hv : (p' h).data.valid := N8_1Fin.flip_valid hg.1.2.2.2.2.2.2.1.1
    obtain ⟨m, h1, h2, h3⟩ := entry (k := k) (s := s.opp) hk (v := (p' h).data) hv
      (h := (p' h).field) hR
    have hrem : remOf s u (A h) = (upPass k s u h).remaining := rfl
    refine ⟨m, ?_, h1, h2, ?_, hv, hR, hg.1, hg.2.1⟩
    · have hiff : ∀ j, HaltR (eH h j) ↔ Halt ((p' h).cursor j) := fun j => by
        rw [← he]
        show _ ∨ N42_1EventRead.ready ((p' h).cursor j).w ↔ _
        rw [N42_1EventRead.ready_eq (ordered_all (p := p' h) hk hv hR j)]
        rfl
      have hex : {j | HaltR (eH h j)}.Nonempty := ⟨m, (hiff m).2 h2⟩
      show sInf {n | HaltR (eH h n)} = m
      rw [Nat.sInf_def hex]
      exact (Nat.find_eq_iff hex).2 ⟨(hiff m).2 h2, fun j hj x => h1 j hj ((hiff j).1 x)⟩
    · unfold connectedDown
      rw [hrem]
      exact h3
  -- the word at the entry cursor is a function of the arc
  set wF : HField → Word := fun h => (eH h (M h)).2.1 with hwF
  have hwFm : Measurable wF :=
    (measurable_recAt (g := fun r => r.2.1) (measurable_fst.comp measurable_snd)).comp heHm
  set f : Curve → Word := fun c => (connectedDown k s u c).w with hf
  have hFf : ∀ᵐ h ∂P, wF h = f (A h) := by
    filter_upwards [hfact, hE.ae_eq_mk] with h ⟨m, hm, _, _, hsame, _⟩ he0
    have he : (p' h).endHistory = eH h := he0
    show (eH h (M h)).2.1 = _
    rw [hm, ← he]
    exact hsame.2.1
  have : Nonempty Word := ⟨Word.bare⟩
  have hfm : AEMeasurable f (P.map A) := aemeasurable_of_comp hA hwFm.aemeasurable hFf
  set g := hfm.mk f with hg
  have hgm : Measurable g := hfm.measurable_mk
  set κ : Kernel Curve Stage := (stageK k).comap g hgm with hκ
  have hκm : IsMarkovKernel κ := by rw [hκ]; infer_instance
  have hfg : ∀ᵐ h ∂P, wF h = g (A h) := by
    filter_upwards [hFf, ae_of_ae_map hA hfm.ae_eq_mk] with h h1 h2
    exact h1.trans h2
  have hup : upLaw k s u = P.map A := by
    unfold upLaw directWalkLaw
    rw [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hmeas]
    rfl
  -- measurable versions
  set A' := hA.mk A with hA'
  have hA'm : Measurable A' := hA.measurable_mk
  set B' := hB.mk B with hB'
  have hB'm : Measurable B' := hB.measurable_mk
  set dF : HField → Bool := fun h => (eH h (M h)).2.2.1 with hdF
  have hdFm : Measurable dF :=
    (measurable_recAt (g := fun r => r.2.2.1)
      (measurable_fst.comp (measurable_snd.comp measurable_snd))).comp heHm
  set D : Set HField := {h | dF h = false} with hD
  have hDm : MeasurableSet D := hdFm (measurableSet_singleton false)
  set st : HField → Stage := fun h => sampleStage (k, wF h, ((p' h).cursor (M h)).h) with hst
  have hdone : ∀ᵐ h ∂P, dF h = (connectedDown k s u (A h)).done := by
    filter_upwards [hfact, hE.ae_eq_mk] with h ⟨m, hm, _, _, hsame, _⟩ he0
    have he : (p' h).endHistory = eH h := he0
    show (eH h (M h)).2.2.1 = _
    rw [hm, ← he]
    exact hsame.2.2.2
  set E : ℕ → Set HField := fun n => D ∩ {h | M h = n} with hEn
  have hEm : ∀ n, MeasurableSet (E n) := fun n => hDm.inter (hMm (measurableSet_singleton n))
  have hDE : D = ⋃ n, E n := by
    ext h
    simp only [mem_iUnion, hEn, mem_inter_iff, mem_setOf_eq, exists_and_left, exists_eq', and_true]
  have hEd : Pairwise (Function.onFun Disjoint E) := fun i j hij =>
    Set.disjoint_left.2 fun h hi hj => hij (hi.2.symm.trans hj.2)
  -- on `E n` the entry cursor is the cursor number `n`
  have hat : ∀ n, ∀ᵐ h ∂P, h ∈ E n → ((p' h).cursor n).done = false ∧ ((p' h).cursor n).w.ready ∧
      wF h = ((p' h).cursor n).w := by
    intro n
    filter_upwards [hfact, hE.ae_eq_mk] with h ⟨m, hm, _, hH, _⟩ he0 hmem
    have he : (p' h).endHistory = eH h := he0
    have e1 : m = n := hm.symm.trans hmem.2
    subst e1
    have e2 : eH h (M h) = ((p' h).cursor m).record := by
      rw [hm, ← he]
      rfl
    have h1 : ((p' h).cursor m).done = false := by
      have : (eH h (M h)).2.2.1 = false := hmem.1
      rwa [e2] at this
    refine ⟨h1, ?_, by show (eH h (M h)).2.1 = _; rw [e2]; rfl⟩
    rcases hH with x | x
    · exact absurd (h1.symm.trans x) Bool.noConfusion
    · exact x
  have hEle : ∀ n, P.restrict (E n) ≤ P.restrict {h | ((p' h).cursor n).done = false} := fun n => by
    refine Measure.restrict_mono_ae ?_
    filter_upwards [hat n] with h hh hmem using (hh hmem).1
  have hstD : AEMeasurable st (P.restrict D) := by
    rw [hDE, aemeasurable_iUnion_iff]
    intro n
    have h1 : AEMeasurable (fun h => ((p' h).cursor n).h) (P.restrict (E n)) :=
      (hb.dn.1 n).2.1.mono_measure (hEle n)
    refine ((measurable_stageS k).comp_aemeasurable (hwFm.aemeasurable.prodMk h1)).congr ?_
    filter_upwards [ae_restrict_mem (hEm n)] with h hh
    show sampleStage (k, wF h, ((p' h).cursor n).h) = sampleStage (k, wF h, ((p' h).cursor (M h)).h)
    rw [hh.2]
  set stm := hstD.mk st with hstm
  have hstmm : Measurable stm := hstD.measurable_mk
  have hstae : ∀ᵐ h ∂P, h ∈ D → st h = stm h :=
    (ae_restrict_iff'₀ hDm.nullMeasurableSet).1 hstD.ae_eq_mk
  -- freshness at the cursor number `n`
  have hfr : ∀ n (S : Set Curve), MeasurableSet S → ∀ (T : Set Stage), MeasurableSet T →
      P (E n ∩ A' ⁻¹' S ∩ stm ⁻¹' T) = ∫⁻ h in E n ∩ A' ⁻¹' S, κ (A' h) T ∂P := by
    intro n S hS T hT
    set nd : Set HField := {h | ((p' h).cursor n).done = false} with hnd
    have hgiv := hb.dn.1 n
    set X : HField → (ℕ → N8_1Fin.Rec) × (ℕ → N8_1Fin.Rec) × Word := fun h =>
      ((upPass k s u h).endHistory, (p' h).history n, ((p' h).cursor n).w) with hX
    have hm2 : Measurable fun x : (ℕ → N8_1Fin.Rec) × (ℕ → N8_1Fin.Rec) × Word => x.2.2 :=
      measurable_snd.comp measurable_snd
    have hord : ∀ᵐ h ∂P.restrict nd, (X h).2.2.field k = (WK k).comap (fun x => x.2.2) hm2 (X h) := by
      refine ae_restrict_of_ae ?_
      filter_upwards [hfact] with h ⟨_, _, _, _, _, hv, hR, _⟩
      rw [Kernel.comap_apply]
      exact (WK_eq hk (ordered_all (p := p' h) hk hv hR n)).symm
    have hcl : CL (P.restrict nd) X (fun h => ((p' h).cursor n).h)
        ((WK k).comap (fun x => x.2.2) hm2) := cl_of_given hgiv hord
    set ndm : Set HField := {h | (eH h n).2.2.1 = false} with hndm
    have hndmm : MeasurableSet ndm :=
      (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp
        ((measurable_pi_apply n).comp heHm)))) (measurableSet_singleton false)
    have hndae : nd =ᵐ[P] ndm := by
      filter_upwards [hE.ae_eq_mk] with h he0
      have he : (p' h).endHistory = eH h := he0
      show (((p' h).cursor n).done = false) = ((eH h n).2.2.1 = false)
      rw [← he]
      rfl
    set V : Set ((ℕ → N8_1Fin.Rec) × (ℕ → N8_1Fin.Rec) × Word) :=
      {x | N8_1Fin.arcH x.1 ∈ S ∧ (∀ j < n, ¬ HaltR (x.2.1 j)) ∧ HaltR (x.2.1 n) ∧
        (x.2.1 n).2.2.1 = false} with hV
    have hVm : MeasurableSet V := by
      have h1 : MeasurableSet {x : (ℕ → N8_1Fin.Rec) × (ℕ → N8_1Fin.Rec) × Word | N8_1Fin.arcH x.1 ∈ S} :=
        (N8_1Fin.measurable_arcH.comp measurable_fst) hS
      have h2 : Measurable fun x : (ℕ → N8_1Fin.Rec) × (ℕ → N8_1Fin.Rec) × Word => x.2.1 :=
        measurable_fst.comp measurable_snd
      have h3 : MeasurableSet {x : (ℕ → N8_1Fin.Rec) × (ℕ → N8_1Fin.Rec) × Word |
          ∀ j < n, ¬ HaltR (x.2.1 j)} := by
        simp only [setOf_forall]
        exact .iInter fun j => .iInter fun _ => (h2 (measurableSet_haltR j)).compl
      have h4 : MeasurableSet {x : (ℕ → N8_1Fin.Rec) × (ℕ → N8_1Fin.Rec) × Word |
          (x.2.1 n).2.2.1 = false} :=
        (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp
          ((measurable_pi_apply n).comp h2)))) (measurableSet_singleton false)
      exact h1.inter (h3.inter ((h2 (measurableSet_haltR n)).inter h4))
    set Wt : Set (((ℕ → N8_1Fin.Rec) × (ℕ → N8_1Fin.Rec) × Word) × HField) :=
      (Prod.fst ⁻¹' V) ∩ (fun z => sampleStage (k, z.1.2.2, z.2)) ⁻¹' T with hWt
    have hWm : MeasurableSet Wt := (measurable_fst hVm).inter
      (((measurable_stageS k).comp ((hm2.comp measurable_fst).prodMk measurable_snd)) hT)
    have htest := hcl.test (Wt.indicator 1) (measurable_one.indicator hWm)
    rw [Measure.restrict_congr_set hndae, ← lintegral_indicator hndmm, ← lintegral_indicator hndmm]
      at htest
    have hXV : ∀ᵐ h ∂P, (X h ∈ V ↔ h ∈ E n ∩ A' ⁻¹' S) := by
      filter_upwards [hfact, hE.ae_eq_mk, hA.ae_eq_mk] with h
        ⟨m, hm, hmin, hH, _, hv, hR, hg, _⟩ he0 ha0
      have he : (p' h).endHistory = eH h := he0
      have ha : A h = A' h := ha0
      have hhist : ∀ j ≤ n, (p' h).history n j = ((p' h).cursor j).record := fun j hj => by
        show ((p' h).cursor (min j n)).record = _
        rw [min_eq_left hj]
      have hiff : ∀ j, HaltR (((p' h).cursor j).record) ↔ Halt ((p' h).cursor j) := fun j => by
        show _ ∨ N42_1EventRead.ready ((p' h).cursor j).w ↔ _
        rw [N42_1EventRead.ready_eq (ordered_all (p := p' h) hk hv hR j)]
        rfl
      have harc : N8_1Fin.arcH (upPass k s u h).endHistory = A' h := by
        rw [← ha]
        rfl
      have hdFh : M h = n → dF h = ((p' h).cursor n).done := fun hMn => by
        show (eH h (M h)).2.2.1 = _
        rw [hMn, ← he]
        rfl
      constructor
      · rintro ⟨h1, h2, h3, h4⟩
        have e3 : (X h).2.1 n = ((p' h).cursor n).record := hhist n le_rfl
        rw [e3] at h3 h4
        have hmn : m = n := by
          rcases lt_trichotomy m n with x | x | x
          · refine absurd ?_ (h2 m x)
            rw [show (X h).2.1 m = ((p' h).cursor m).record from hhist m x.le]
            exact (hiff m).2 hH
          · exact x
          · exact absurd ((hiff n).1 h3) (hmin n x)
        have hMn : M h = n := hm.trans hmn
        refine ⟨⟨(hdFh hMn).trans h4, hMn⟩, ?_⟩
        show A' h ∈ S
        rw [← harc]
        exact h1
      · rintro ⟨⟨h1, hMn⟩, h2⟩
        have hmn : m = n := hm.symm.trans hMn
        refine ⟨harc ▸ h2, fun j hj x => ?_, ?_, ?_⟩
        · rw [show (X h).2.1 j = ((p' h).cursor j).record from hhist j hj.le] at x
          exact hmin j (hmn ▸ hj) ((hiff j).1 x)
        · show HaltR ((p' h).history n n)
          rw [hhist n le_rfl]
          exact (hiff n).2 (hmn ▸ hH)
        · show ((p' h).history n n).2.2.1 = false
          rw [hhist n le_rfl]
          exact (hdFh hMn).symm.trans h1
    have hL : ∫⁻ h, ndm.indicator (fun h => Wt.indicator (1 : (((ℕ → N8_1Fin.Rec) × (ℕ → N8_1Fin.Rec) × Word) × HField) → ℝ≥0∞) (X h, ((p' h).cursor n).h)) h ∂P
        = ∫⁻ h, (E n ∩ A' ⁻¹' S ∩ stm ⁻¹' T).indicator 1 h ∂P := by
      refine lintegral_congr_ae ?_
      filter_upwards [hXV, hat n, hndae, hstae] with h h1 h2 h3 h4
      by_cases hmem : h ∈ E n ∩ A' ⁻¹' S
      · have hnd' : h ∈ ndm := Eq.mp h3 (h2 hmem.1).1
        have e : sampleStage (k, (X h).2.2, ((p' h).cursor n).h) = stm h := by
          rw [← h4 hmem.1.1]
          show sampleStage (k, ((p' h).cursor n).w, ((p' h).cursor n).h)
            = sampleStage (k, wF h, ((p' h).cursor (M h)).h)
          rw [(h2 hmem.1).2.2, hmem.1.2]
        rw [indicator_of_mem hnd']
        by_cases hT' : stm h ∈ T
        · rw [indicator_of_mem (show (X h, ((p' h).cursor n).h) ∈ Wt from
            ⟨h1.2 hmem, by show sampleStage (k, (X h).2.2, ((p' h).cursor n).h) ∈ T; rw [e]; exact hT'⟩),
            indicator_of_mem (show h ∈ E n ∩ A' ⁻¹' S ∩ stm ⁻¹' T from ⟨hmem, hT'⟩)]
          rfl
        · rw [indicator_of_notMem (show (X h, ((p' h).cursor n).h) ∉ Wt from fun x => hT' (e ▸ x.2)),
            indicator_of_notMem (show h ∉ E n ∩ A' ⁻¹' S ∩ stm ⁻¹' T from fun x => hT' x.2)]
      · rw [indicator_of_notMem (show h ∉ E n ∩ A' ⁻¹' S ∩ stm ⁻¹' T from fun x => hmem x.1)]
        refine indicator_apply_eq_zero.2 fun _ => ?_
        exact indicator_of_notMem (fun x => hmem (h1.1 x.1)) _
    have hRR : ∫⁻ h, ndm.indicator (fun h => ∫⁻ c, Wt.indicator (1 : (((ℕ → N8_1Fin.Rec) × (ℕ → N8_1Fin.Rec) × Word) × HField) → ℝ≥0∞) (X h, c)
          ∂(WK k).comap (fun x => x.2.2) hm2 (X h)) h ∂P
        = ∫⁻ h, (E n ∩ A' ⁻¹' S).indicator (fun h => κ (A' h) T) h ∂P := by
      refine lintegral_congr_ae ?_
      filter_upwards [hXV, hat n, hndae, hfg, hA.ae_eq_mk] with h h1 h2 h3 h5 h6
      by_cases hmem : h ∈ E n ∩ A' ⁻¹' S
      · have hnd' : h ∈ ndm := Eq.mp h3 (h2 hmem.1).1
        have ew : (X h).2.2 = g (A' h) := by
          show ((p' h).cursor n).w = _
          rw [← (h2 hmem.1).2.2, h5, h6]
        have hsm : Measurable fun c : HField => sampleStage (k, (X h).2.2, c) :=
          (measurable_stageS k).comp (measurable_const.prodMk measurable_id)
        have hsec : (fun c => Wt.indicator (1 : (((ℕ → N8_1Fin.Rec) × (ℕ → N8_1Fin.Rec) × Word) × HField) → ℝ≥0∞) (X h, c))
            = ((fun c => sampleStage (k, (X h).2.2, c)) ⁻¹' T).indicator 1 := by
          funext c
          by_cases hc : sampleStage (k, (X h).2.2, c) ∈ T
          · rw [indicator_of_mem (show (X h, c) ∈ Wt from ⟨h1.2 hmem, hc⟩),
              indicator_of_mem (show c ∈ (fun c => sampleStage (k, (X h).2.2, c)) ⁻¹' T from hc)]
            rfl
          · rw [indicator_of_notMem (show (X h, c) ∉ Wt from fun x => hc x.2),
              indicator_of_notMem (show c ∉ (fun c => sampleStage (k, (X h).2.2, c)) ⁻¹' T from hc)]
        rw [indicator_of_mem hnd', indicator_of_mem hmem, Kernel.comap_apply, hsec,
          lintegral_indicator_one (hsm hT), hκ, Kernel.comap_apply, stageK_apply,
          Measure.map_apply (by rw [← ew]; exact hsm) hT, ← ew]
      · rw [indicator_of_notMem hmem]
        refine indicator_apply_eq_zero.2 fun _ => ?_
        have : (fun c => Wt.indicator (1 : (((ℕ → N8_1Fin.Rec) × (ℕ → N8_1Fin.Rec) × Word) × HField) → ℝ≥0∞) (X h, c)) = fun _ => 0 :=
          funext fun c => indicator_of_notMem (fun x => hmem (h1.1 x.1)) _
        rw [this]
        exact lintegral_zero
    have h := hL.symm.trans (htest.trans hRR)
    have hm1 : MeasurableSet (E n ∩ A' ⁻¹' S) := (hEm n).inter (hA'm hS)
    rwa [lintegral_indicator_one (hm1.inter (hstmm hT)), lintegral_indicator hm1] at h
  have hgoodP : ∀ᵐ h ∂P, h ∈ D → stm h ∈ PathMeasurable.good := by
    have h0 : P (⋃ n, E n ∩ A' ⁻¹' univ ∩ stm ⁻¹' PathMeasurable.goodᶜ) = 0 := by
      refine measure_iUnion_null fun n => ?_
      rw [hfr n univ .univ _ PathMeasurable.measurableSet_good.compl,
        lintegral_eq_zero_iff (show Measurable fun h => κ (A' h) PathMeasurable.goodᶜ from
          (κ.measurable_coe PathMeasurable.measurableSet_good.compl).comp hA'm)]
      refine (ae_restrict_iff'₀ ((hEm n).inter (hA'm .univ)).nullMeasurableSet).2 ?_
      filter_upwards [hat n, hfg, hA.ae_eq_mk] with h h1 h2 h30 hmem
      have h3 : A h = A' h := h30
      obtain ⟨-, hr, hw⟩ := h1 hmem.1
      show κ (A' h) PathMeasurable.goodᶜ = 0
      rw [hκ, Kernel.comap_apply, ← h3, ← h2, hw, stageK_ready hk hr]
      exact ae_iff.1 (good_ae hk.1 hr.1)
    refine ae_iff.2 (measure_mono_null (fun h hh => ?_) h0)
    obtain ⟨hD1, hg1⟩ := Classical.not_imp.1 hh
    rw [hDE] at hD1
    obtain ⟨n, hn⟩ := mem_iUnion.1 hD1
    exact mem_iUnion.2 ⟨n, ⟨hn, mem_univ _⟩, hg1⟩
  -- the joint law
  set κA : Kernel HField Stage := κ.comap A' hA'm with hκA
  have : IsMarkovKernel κA := by rw [hκA]; infer_instance
  set Φ : HField → (Curve × Stage) × Curve := fun h => ((A' h, stm h), B' h) with hΦd
  have hΦ : Measurable Φ := (hA'm.prodMk hstmm).prodMk hB'm
  set Ψ : HField × Stage → (Curve × Stage) × Curve := fun z => ((A' z.1, z.2), B' z.1) with hΨd
  have hΨ : Measurable Ψ := ((hA'm.comp measurable_fst).prodMk measurable_snd).prodMk
    (hB'm.comp measurable_fst)
  set J1 := (P.restrict D).map Φ with hJ1
  set J2 := ((P.restrict Dᶜ) ⊗ₘ κA).map Ψ with hJ2
  refine ⟨κ, J1 + J2, hκm, ?_, ?_, ?_, ?_⟩
  · rw [hup]
    refine ae_map_any hA ?_
    filter_upwards [hfact, hFf, hfg] with h ⟨m, _, _, hH, hsame, _⟩ h2 h3 hnd
    have hw : (connectedDown k s u (A h)).w.ready := by
      rw [← hsame.2.1]
      rcases hH with x | x
      · exact absurd ((hsame.2.2.2.trans hnd).symm.trans x) Bool.noConfusion
      · exact x
    refine ⟨hw, ?_⟩
    rw [hκ, Kernel.comap_apply, ← h3, h2]
    exact stageK_ready hk hw
  · have hupA : upLaw k s u = P.map A' := by
      rw [hup]
      exact Measure.map_congr hA.ae_eq_mk
    rw [hupA]
    refine Measure.ext_prod fun {S T} hS hT => ?_
    rw [Measure.map_apply measurable_fst (hS.prod hT), Measure.add_apply,
      Measure.compProd_apply_prod hS hT, setLIntegral_map hS (κ.measurable_coe hT) hA'm, hJ1, hJ2,
      Measure.map_apply hΦ (measurable_fst (hS.prod hT)),
      Measure.map_apply hΨ (measurable_fst (hS.prod hT))]
    have e1 : Φ ⁻¹' (Prod.fst ⁻¹' (S ×ˢ T)) = A' ⁻¹' S ∩ stm ⁻¹' T := rfl
    have e2 : Ψ ⁻¹' (Prod.fst ⁻¹' (S ×ˢ T)) = (A' ⁻¹' S) ×ˢ T := rfl
    rw [e1, e2, Measure.restrict_apply ((hA'm hS).inter (hstmm hT)),
      Measure.compProd_apply_prod (hA'm hS) hT, Measure.restrict_restrict (hA'm hS),
      ← lintegral_inter_add_diff (μ := P) (fun h => κ (A' h) T) (A' ⁻¹' S) hDm]
    congr 1
    have e3 : A' ⁻¹' S ∩ stm ⁻¹' T ∩ D = ⋃ n, E n ∩ A' ⁻¹' S ∩ stm ⁻¹' T := by
      rw [hDE, inter_iUnion]
      exact iUnion_congr fun n => by ac_rfl
    have e4 : A' ⁻¹' S ∩ D = ⋃ n, E n ∩ A' ⁻¹' S := by
      rw [hDE, inter_iUnion]
      exact iUnion_congr fun n => inter_comm _ _
    have hsub1 : ∀ n, E n ∩ A' ⁻¹' S ⊆ E n := fun n => inter_subset_left
    have hsub2 : ∀ n, E n ∩ A' ⁻¹' S ∩ stm ⁻¹' T ⊆ E n := fun n => inter_subset_left.trans (hsub1 n)
    rw [e3, e4, measure_iUnion (fun i j hij => (hEd hij).mono (hsub2 i) (hsub2 j))
        (fun n => ((hEm n).inter (hA'm hS)).inter (hstmm hT)),
      lintegral_iUnion (fun n => (hEm n).inter (hA'm hS))
        (fun i j hij => (hEd hij).mono (hsub1 i) (hsub1 j))]
    exact tsum_congr fun n => hfr n S hS T hT
  · have hm3 : Measurable fun z : (Curve × Stage) × Curve => (z.1.1, z.2) :=
      (measurable_fst.comp measurable_fst).prodMk measurable_snd
    have hAB : Measurable fun h => (A' h, B' h) := hA'm.prodMk hB'm
    have h1 : J1.map (fun z => (z.1.1, z.2)) = (P.restrict D).map fun h => (A' h, B' h) :=
      Measure.map_map hm3 hΦ
    have h2 : J2.map (fun z => (z.1.1, z.2)) = (P.restrict Dᶜ).map fun h => (A' h, B' h) := by
      rw [hJ2, Measure.map_map hm3 hΨ]
      have e : (fun z : (Curve × Stage) × Curve => (z.1.1, z.2)) ∘ Ψ
          = (fun h => (A' h, B' h)) ∘ Prod.fst := rfl
      rw [e, ← Measure.map_map hAB measurable_fst]
      congr 1
      exact Measure.fst_compProd _ _
    rw [Measure.map_add _ _ hm3, h1, h2, ← Measure.map_add _ _ hAB,
      Measure.restrict_add_restrict_compl hDm]
    show _ = P.map (bothPasses k s u)
    refine Measure.map_congr ?_
    filter_upwards [hA.ae_eq_mk, hB.ae_eq_mk] with h a0 b0
    have a : A h = A' h := a0
    have b : B h = B' h := b0
    show (A' h, B' h) = (A h, B h)
    rw [← a, ← b]
  · rw [ae_add_measure_iff]
    constructor
    · have hgood : ∀ᵐ z ∂J1, z.1.2 ∈ PathMeasurable.good := by
        rw [hJ1, ae_map_iff (p := fun z : (Curve × Stage) × Curve => z.1.2 ∈ PathMeasurable.good)
          hΦ.aemeasurable ((measurable_snd.comp measurable_fst) PathMeasurable.measurableSet_good)]
        exact (ae_restrict_iff'₀ hDm.nullMeasurableSet).2 hgoodP
      set ψ : (Curve × Stage) × Curve → Curve × Curve × Curve := fun z =>
        (z.1.1, Curve.ofRaw (PathMeasurable.raw z.1.2), z.2) with hψd
      have hψ : Measurable ψ := (measurable_fst.comp measurable_fst).prodMk
        ((PathMeasurable.measurable_path'.comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd)
      have hQ : ∀ᵐ y ∂(P.restrict D).map (fun h => ψ (Φ h)),
          (connectedDown k s u y.1).done = false →
          (((connectedDown k s u y.1).past.join (y.2.1.map (connectedDown k s u y.1).chart)).map
            ((incident y.1 s.opp.sign).chart ∘ exchange)).Prefix y.2.2 := by
        refine ae_map_any (hψ.comp hΦ).aemeasurable ?_
        refine (ae_restrict_iff'₀ hDm.nullMeasurableSet).2 ?_
        filter_upwards [hfact, hstae, hgoodP, hA.ae_eq_mk, hB.ae_eq_mk, hE.ae_eq_mk] with h
          ⟨m, hm, _, hH, hsame, hv, hR, hg, hg'⟩ hst1 hgd a0 b0 he0 hhD
        have a : A h = A' h := a0
        have b : B h = B' h := b0
        have he : (p' h).endHistory = eH h := he0
        show (connectedDown k s u (A' h)).done = false →
          (((connectedDown k s u (A' h)).past.join ((Curve.ofRaw (PathMeasurable.raw (stm h))).map
              (connectedDown k s u (A' h)).chart)).map
            ((incident (A' h) s.opp.sign).chart ∘ exchange)).Prefix (B' h)
        rw [← a, ← b, ← PathMeasurable.path_eq_raw (hgd hhD), ← hst1 hhD]
        intro hnd
        have hmd : ((p' h).cursor m).done = false := hsame.2.2.2.trans hnd
        have hr : ((p' h).cursor m).w.ready := by
          rcases hH with x | x
          · exact absurd (hmd.symm.trans x) Bool.noConfusion
          · exact x
        have hw : wF h = ((p' h).cursor m).w := by
          show (eH h (M h)).2.1 = _
          rw [hm, ← he]
          rfl
        have est : st h = sampleStage (k, ((p' h).cursor m).w, ((p' h).cursor m).h) := by
          show sampleStage (k, wF h, ((p' h).cursor (M h)).h) = _
          rw [hw, hm]
        have key := arc_prefix (p := p' h) hk hv hR hmd hr
        have hr' := hg.2.2.2.2.1
        have hcont : ContinuousOn ((upPass k s u h).retained.chart ∘ exchange) (p' h).arc.trace :=
          (((hr'.2.2.2.2.1.1.1.2).comp N17_2Rev.continuous_exchange.continuousOn
            N17_2Raw.mapsTo_exchange)).mono hg'.2.1.2.2
        have := N11_1Rep.prefix_map key hcont
        rw [← hsame.2.2.1, ← hsame.1, est]
        exact this
      have hmap : J1.map ψ = (P.restrict D).map (fun h => ψ (Φ h)) := Measure.map_map hψ hΦ
      rw [← hmap] at hQ
      filter_upwards [ae_of_ae_map hψ.aemeasurable hQ, hgood] with z h1 h2 hnd
      rw [show z.1.2.path = Curve.ofRaw (PathMeasurable.raw z.1.2) from PathMeasurable.path_eq_raw h2]
      exact h1 hnd
    · have h1 : J2.map (fun z => z.1.1) = (P.restrict Dᶜ).map A' := by
        rw [hJ2, Measure.map_map (g := fun z : (Curve × Stage) × Curve => z.1.1)
          (measurable_fst.comp measurable_fst) hΨ]
        have e : (fun z : (Curve × Stage) × Curve => z.1.1) ∘ Ψ = A' ∘ Prod.fst := rfl
        rw [e, ← Measure.map_map hA'm measurable_fst]
        congr 1
        exact Measure.fst_compProd _ _
      have h2 : ∀ᵐ c ∂(P.restrict Dᶜ).map A', (connectedDown k s u c).done ≠ false := by
        refine ae_map_any hA'm.aemeasurable ((ae_restrict_iff'₀ hDm.compl.nullMeasurableSet).2 ?_)
        filter_upwards [hdone, hA.ae_eq_mk] with h h3 a0 hmem hnd
        have a : A h = A' h := a0
        rw [← a] at hnd
        exact hmem (h3.trans hnd)
      rw [← h1] at h2
      filter_upwards [ae_of_ae_map (f := fun z : (Curve × Stage) × Curve => z.1.1)
        (measurable_fst.comp measurable_fst).aemeasurable h2] with z h3 hnd
      exact absurd hnd h3

end IGBlueprint.Lib.N11_4Strokes
