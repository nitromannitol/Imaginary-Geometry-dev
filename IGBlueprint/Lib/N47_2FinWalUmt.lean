import IGBlueprint.Lib.N47_2FinWalPth
import IGBlueprint.Lib.N47_2FinWalOrd
import IGBlueprint.Lib.N14_1RecordRead
import IGBlueprint.Lib.N18_1FinPrbB
import IGBlueprint.Lib.N17_2Rev

/-!
# Node 47.2, universally measurable sets of curves: the conditions for the frontier order

`um_tri`: the conditions `Tri L R T` are a universally measurable set of triples of curves.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N47_2Fin.Wal

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N16_1Fin
open InteractingSLE

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

section Atoms

variable {X : Type} [MeasurableSpace X] {c d : X → Curve} {x y : X → Sph}

theorem meas_on (hc : Measurable c) (hx : Measurable x) : Measurable fun a => x a ∈ (c a).trace :=
  measurableSet_setOfPred.1 (N10_9Fin.measurableSet_on.preimage (hx.prodMk hc))

theorem meas_prec (hc : Measurable c) (hx : Measurable x) (hy : Measurable y) : Measurable fun a => (c a).precedes (x a) (y a) := by
  have h1 := N14_1.measurable_firstTime_point.comp (hc.prodMk hx)
  have h2 := N14_1.measurable_firstTime_point.comp (hc.prodMk hy)
  exact (meas_on hc hx).and ((meas_on hc hy).and (measurableSet_setOfPred.1 (measurableSet_le h1 h2)))

theorem meas_run (hc : Measurable c) {t : X → ℝ} (ht : Measurable t) : Measurable fun a => (c a).run (t a) := by
  have h1 : Measurable fun a => ((c a).rep, projIcc (0 : ℝ) 1 zero_le_one (t a)) :=
    (CurveRepMeasurable.measurable_rep.comp hc).prodMk (continuous_projIcc.measurable.comp ht)
  have h2 : Continuous fun p : RawCurve × unitInterval => p.1 p.2 := continuous_eval
  have e : (fun a => (c a).run (t a)) = (fun p : RawCurve × unitInterval => p.1 p.2) ∘
      fun a => ((c a).rep, projIcc (0 : ℝ) 1 zero_le_one (t a)) := funext fun a => N17_2Window.run_eq _ _
  rw [e]
  exact h2.measurable.comp h1

theorem meas_sub (hc : Measurable c) (hd : Measurable d) : Measurable fun a => (c a).trace ⊆ (d a).trace :=
  measurableSet_setOfPred.1 (measurableSet_sub.preimage (hc.prodMk hd))

theorem meas_simple (hc : Measurable c) : Measurable fun a => (c a).Simple :=
  measurableSet_setOfPred.1 (N4_5I.measurableSet_simple.preimage hc)

theorem UM.and {p q : X → Prop} (hp : UM {a | p a}) (hq : UM {a | q a}) : UM {a | p a ∧ q a} := hp.inter hq

theorem UM.imp_pre {Y : Type} [MeasurableSpace Y] {s : Set Y} (hs : UM s) {f : X → Y} (hf : Measurable f) : UM (f ⁻¹' s) :=
  fun _ _ => hs.pre hf.aemeasurable

theorem UM.sub_pre {Y : Type} [MeasurableSpace Y] {p : Y → Prop} (hs : UM {y | p y}) {f : X → Y} (hf : Measurable f) :
    UM {a | p (f a)} := hs.imp_pre hf

end Atoms

theorem um_right : UM {z : Curve × Curve | z.1.finiteTrace ∩ rightSideOf z.2.finiteTrace = ∅} := by
  simp only [right_eq]
  exact um_side isOpen_Ioi

theorem um_left : UM {z : Curve × Curve | z.1.finiteTrace ∩ leftSideOf z.2.finiteTrace = ∅} := by
  simp only [left_eq]
  exact um_side isOpen_Iio

/-- The three curves. -/
abbrev Tr : Type := Curve × Curve × Curve

theorem mL : Measurable fun z : Tr => z.1 := measurable_fst
theorem mR : Measurable fun z : Tr => z.2.1 := measurable_fst.comp measurable_snd
theorem mT : Measurable fun z : Tr => z.2.2 := measurable_snd.comp measurable_snd
theorem mC : Measurable fun z : Tr => z.2.2.map exchange := (N61_1.measurable_cmap N17_2Rev.continuous_exchange).comp mT

theorem um_same : UM {z : Tr | ∀ p : Sph × Sph, p.1 ∈ z.1.trace ∩ z.2.1.trace → p.2 ∈ z.1.trace ∩ z.2.1.trace →
    (z.1.precedes p.1 p.2 ↔ z.2.1.precedes p.1 p.2)} := by
  refine UM.all (S := {q : Tr × (Sph × Sph) | q.2.1 ∈ q.1.1.trace ∩ q.1.2.1.trace → q.2.2 ∈ q.1.1.trace ∩ q.1.2.1.trace →
    (q.1.1.precedes q.2.1 q.2.2 ↔ q.1.2.1.precedes q.2.1 q.2.2)}) (measurableSet_setOfPred.2 ?_)
  have h1 : Measurable fun q : Tr × (Sph × Sph) => q.2.1 := measurable_fst.comp measurable_snd
  have h2 : Measurable fun q : Tr × (Sph × Sph) => q.2.2 := measurable_snd.comp measurable_snd
  have h3 : Measurable fun q : Tr × (Sph × Sph) => q.1.1 := mL.comp measurable_fst
  have h4 : Measurable fun q : Tr × (Sph × Sph) => q.1.2.1 := mR.comp measurable_fst
  exact ((meas_on h3 h1).and (meas_on h4 h1)).imp (((meas_on h3 h2).and (meas_on h4 h2)).imp
    ((meas_prec h3 h1 h2).iff (meas_prec h4 h1 h2)))

theorem um_noArc : UM {z : Tr | ∀ d : Curve, d.Simple → ¬ d.trace ⊆ z.1.trace ∩ z.2.1.trace} := by
  refine UM.all (S := {q : Tr × Curve | q.2.Simple → ¬ q.2.trace ⊆ q.1.1.trace ∩ q.1.2.1.trace}) (measurableSet_setOfPred.2 ?_)
  simp only [subset_inter_iff]
  exact (meas_simple measurable_snd).imp ((meas_sub measurable_snd (mL.comp measurable_fst)).and
    (meas_sub measurable_snd (mR.comp measurable_fst))).not

theorem um_thin : UM {z : Tr | ∀ x y : ℝ, x < y → y < 0 → ∃ r ∈ Icc x y, realPt r ∉ z.2.1.trace} := by
  have e : {z : Tr | ∀ x y : ℝ, x < y → y < 0 → ∃ r ∈ Icc x y, realPt r ∉ z.2.1.trace} =
      ⋂ p : ℚ × ℚ, {z : Tr | p.1 < p.2 → p.2 < 0 → ¬ realPt '' Icc (p.1 : ℝ) p.2 ⊆ z.2.1.trace} := by
    ext z
    rw [mem_iInter]
    constructor
    · intro h p h1 h2 h3
      obtain ⟨r, hr, hn⟩ := h p.1 p.2 (by exact_mod_cast h1) (by exact_mod_cast h2)
      exact hn (h3 ⟨r, hr, rfl⟩)
    · intro h x y hxy hy
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hxy
      obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn hq2
      by_contra hn
      push Not at hn
      refine h (q, r) (by exact_mod_cast hr1) (by exact_mod_cast hr2.trans hy) ?_
      rintro _ ⟨v, hv, rfl⟩
      exact hn v ⟨hq1.le.trans hv.1, hv.2.trans hr2.le⟩
  rw [e]
  refine UM.iInter fun p => UM.of (measurableSet_setOfPred.2 (measurable_const.imp (measurable_const.imp (Measurable.not ?_))))
  exact measurableSet_setOfPred.1 ((N10_9Fin.measurableSet_covers _).preimage mR)

theorem um_back {f : Tr → Curve} (hf : Measurable f) : UM {z : Tr | BackwardsOn (z.2.2.map exchange) (f z)} := by
  have e : {z : Tr | BackwardsOn (z.2.2.map exchange) (f z)} = {z | (f z).trace ⊆ (z.2.2.map exchange).trace} ∩
      {z | ∀ p : Sph × Sph, p.1 ∈ (f z).trace → p.2 ∈ (f z).trace →
        ((f z).precedes p.1 p.2 ↔ (z.2.2.map exchange).precedes p.2 p.1)} := by
    ext z
    exact and_congr Iff.rfl ⟨fun h p h1 h2 => h p.1 h1 p.2 h2, fun h x h1 y h2 => h (x, y) h1 h2⟩
  rw [e]
  refine (UM.of (measurableSet_setOfPred.2 (meas_sub hf mC))).inter (UM.all (S := {q : Tr × (Sph × Sph) |
    q.2.1 ∈ (f q.1).trace → q.2.2 ∈ (f q.1).trace →
      ((f q.1).precedes q.2.1 q.2.2 ↔ (q.1.2.2.map exchange).precedes q.2.2 q.2.1)}) (measurableSet_setOfPred.2 ?_))
  have h1 : Measurable fun q : Tr × (Sph × Sph) => q.2.1 := measurable_fst.comp measurable_snd
  have h2 : Measurable fun q : Tr × (Sph × Sph) => q.2.2 := measurable_snd.comp measurable_snd
  have h3 : Measurable fun q : Tr × (Sph × Sph) => f q.1 := hf.comp measurable_fst
  have h4 : Measurable fun q : Tr × (Sph × Sph) => q.1.2.2.map exchange := mC.comp measurable_fst
  exact (meas_on h3 h1).imp ((meas_on h3 h2).imp ((meas_prec h3 h1 h2).iff (meas_prec h4 h2 h1)))

/-- No common point has two times. -/
def Single (z : Tr) : Prop := ∀ p : Sph × ℝ × ℝ, p.1 ∈ z.1.trace ∩ z.2.1.trace → p.2.1 ∈ unitInterval → p.2.2 ∈ unitInterval →
  (z.2.2.map exchange).run p.2.1 = p.1 → (z.2.2.map exchange).run p.2.2 = p.1 → p.2.1 = p.2.2

theorem um_single : UM {z : Tr | Single z} := by
  refine UM.all (S := {q : Tr × (Sph × ℝ × ℝ) | q.2.1 ∈ q.1.1.trace ∩ q.1.2.1.trace → q.2.2.1 ∈ unitInterval →
    q.2.2.2 ∈ unitInterval → (q.1.2.2.map exchange).run q.2.2.1 = q.2.1 → (q.1.2.2.map exchange).run q.2.2.2 = q.2.1 →
      q.2.2.1 = q.2.2.2}) (measurableSet_setOfPred.2 ?_)
  have h1 : Measurable fun q : Tr × (Sph × ℝ × ℝ) => q.2.1 := measurable_fst.comp measurable_snd
  have h2 : Measurable fun q : Tr × (Sph × ℝ × ℝ) => q.2.2.1 := measurable_fst.comp (measurable_snd.comp measurable_snd)
  have h2' : Measurable fun q : Tr × (Sph × ℝ × ℝ) => q.2.2.2 := measurable_snd.comp (measurable_snd.comp measurable_snd)
  have h3 : Measurable fun q : Tr × (Sph × ℝ × ℝ) => q.1.1 := mL.comp measurable_fst
  have h4 : Measurable fun q : Tr × (Sph × ℝ × ℝ) => q.1.2.1 := mR.comp measurable_fst
  have h5 : Measurable fun q : Tr × (Sph × ℝ × ℝ) => q.1.2.2.map exchange := mC.comp measurable_fst
  exact ((meas_on h3 h1).and (meas_on h4 h1)).imp ((measurableSet_setOfPred.1 (measurableSet_Icc.preimage h2)).imp
    ((measurableSet_setOfPred.1 (measurableSet_Icc.preimage h2')).imp
      ((measurableSet_setOfPred.1 (measurableSet_eq_fun (meas_run h5 h2) h1)).imp
        ((measurableSet_setOfPred.1 (measurableSet_eq_fun (meas_run h5 h2') h1)).imp
          (measurableSet_setOfPred.1 (measurableSet_eq_fun h2 h2'))))))

theorem single_iff {z : Tr} (hs : z.1.trace ⊆ (z.2.2.map exchange).trace) :
    Single z ↔ ∀ x ∈ z.1.trace ∩ z.2.1.trace, (z.2.2.map exchange).visits x = 1 := by
  constructor
  · intro h x hx
    obtain ⟨t, ht, htx⟩ := hs hx.1
    refine encard_eq_one.2 ⟨t, eq_singleton_iff_unique_mem.2 ⟨⟨ht, htx⟩, fun s hs => ?_⟩⟩
    exact h (x, s, t) hx hs.1 ht hs.2 htx
  · rintro h ⟨x, s, t⟩ hx hs ht hs' ht'
    obtain ⟨y, hy⟩ := encard_eq_one.1 (h x hx)
    have h1 : s ∈ (z.2.2.map exchange).times x := ⟨hs, hs'⟩
    have h2 : t ∈ (z.2.2.map exchange).times x := ⟨ht, ht'⟩
    rw [hy] at h1 h2
    exact (show s = y from h1).trans (show t = y from h2).symm

theorem tri_iff (z : Tr) : Tri z.1 z.2.1 z.2.2 ↔ ((∃ a, Nice a ∧ a.path = z.2.2) ∧ z.1.Simple ∧ z.2.1.Simple ∧ halfChord z.1 ∧
    halfChord z.2.1) ∧ ((∀ p : Sph × Sph, p.1 ∈ z.1.trace ∩ z.2.1.trace → p.2 ∈ z.1.trace ∩ z.2.1.trace →
      (z.1.precedes p.1 p.2 ↔ z.2.1.precedes p.1 p.2)) ∧ (∀ d : Curve, d.Simple → ¬ d.trace ⊆ z.1.trace ∩ z.2.1.trace) ∧
      (∀ x y : ℝ, x < y → y < 0 → ∃ r ∈ Icc x y, realPt r ∉ z.2.1.trace) ∧ BackwardsOn (z.2.2.map exchange) z.1 ∧
      BackwardsOn (z.2.2.map exchange) z.2.1) ∧ NoSimplePiece z.2.2 ∧ Single z ∧
      (z.2.2.map exchange).finiteTrace ∩ rightSideOf z.2.1.finiteTrace = ∅ ∧
      (z.2.2.map exchange).finiteTrace ∩ leftSideOf z.1.finiteTrace = ∅ := by
  constructor
  · intro h
    exact ⟨⟨h.nice, h.sL, h.sR, h.hL, h.hR⟩, ⟨fun p hx hy => h.same p.1 hx p.2 hy, h.noArc, h.thin, h.backL, h.backR⟩, h.rough,
      (single_iff h.backL.1).2 h.once, h.offR, h.offL⟩
  · rintro ⟨⟨h1, h2, h3, h4, h5⟩, ⟨h6, h7, h8, h9, h10⟩, h11, h12, h13, h14⟩
    exact ⟨h1, h2, h3, h4, h5, fun x hx y hy => h6 (x, y) hx hy, h7, h8, h9, h10, h11, (single_iff h9.1).1 h12, h13, h14⟩

theorem um_half {f : Tr → Curve} (hf : Measurable f) : UM {z | halfChord (f z)} :=
  UM.of (N18_1Fin.measurableSet_halfChord.preimage hf)

theorem um_simple {f : Tr → Curve} (hf : Measurable f) : UM {z | (f z).Simple} :=
  UM.of (N4_5I.measurableSet_simple.preimage hf)

theorem um_t1 : UM {z : Tr | ∃ a, Nice a ∧ a.path = z.2.2} := um_nice.imp_pre mT
theorem um_t2 : UM {z : Tr | NoSimplePiece z.2.2} := um_rough.imp_pre mT
theorem um_t3 : UM {z : Tr | (z.2.2.map exchange).finiteTrace ∩ rightSideOf z.2.1.finiteTrace = ∅} :=
  um_right.sub_pre (f := fun z : Tr => (z.2.2.map exchange, z.2.1)) (mC.prodMk mR)
theorem um_t4 : UM {z : Tr | (z.2.2.map exchange).finiteTrace ∩ leftSideOf z.1.finiteTrace = ∅} :=
  um_left.sub_pre (f := fun z : Tr => (z.2.2.map exchange, z.1)) (mC.prodMk mL)
theorem um_a : UM {z : Tr | (∃ a, Nice a ∧ a.path = z.2.2) ∧ z.1.Simple ∧ z.2.1.Simple ∧ halfChord z.1 ∧ halfChord z.2.1} :=
  um_t1.and ((um_simple mL).and ((um_simple mR).and ((um_half mL).and (um_half mR))))
theorem um_b : UM {z : Tr | (∀ p : Sph × Sph, p.1 ∈ z.1.trace ∩ z.2.1.trace → p.2 ∈ z.1.trace ∩ z.2.1.trace →
      (z.1.precedes p.1 p.2 ↔ z.2.1.precedes p.1 p.2)) ∧ (∀ d : Curve, d.Simple → ¬ d.trace ⊆ z.1.trace ∩ z.2.1.trace) ∧
      (∀ x y : ℝ, x < y → y < 0 → ∃ r ∈ Icc x y, realPt r ∉ z.2.1.trace) ∧ BackwardsOn (z.2.2.map exchange) z.1 ∧
      BackwardsOn (z.2.2.map exchange) z.2.1} :=
  um_same.and (um_noArc.and (um_thin.and ((um_back mL).and (um_back mR))))
theorem um_c : UM {z : Tr | NoSimplePiece z.2.2 ∧ Single z ∧
      (z.2.2.map exchange).finiteTrace ∩ rightSideOf z.2.1.finiteTrace = ∅ ∧
      (z.2.2.map exchange).finiteTrace ∩ leftSideOf z.1.finiteTrace = ∅} :=
  um_t2.and (um_single.and (um_t3.and um_t4))

/-- **The conditions for the frontier order are universally measurable.** -/
theorem um_tri : UM {z : Tr | Tri z.1 z.2.1 z.2.2} := by
  have h := um_a.and (um_b.and um_c)
  exact (congrArg UM (Set.ext fun z => tri_iff z)).mpr h

end IGBlueprint.Lib.N47_2Fin.Wal
