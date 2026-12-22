import IGBlueprint.Lib.N10_10FinMsb
import IGBlueprint.Lib.N10_9MsFinC
import IGBlueprint.Lib.N10_9TsFinB
import IGBlueprint.Lib.N10_3FinC2
import IGBlueprint.Lib.N26_3FinStop

/-!
# Node 10.10: the visible tests are measurable

`measurable_view`: the local view is a measurable function of the visible curves, for every width (for a width `≤ 0` the collapse is
not continuous and takes two values). `aem_visible`: for a Borel test the mask of the visible tests is almost everywhere measurable.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Classical

namespace IGBlueprint.Lib.N10_10Fin

open IGBlueprint

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

/-- The collapse of a band without interior. -/
theorem clip_neg {V : ℝ} (hV : V ≤ 0) {p : Sph} (hp : high (-V) p) : clipBand V p = pole := by
  have h1 : ¬ low (-V) p := by
    rcases hp with rfl | ⟨h0, h⟩
    · rintro (h | h)
      · exact OnePoint.infty_ne_coe _ h
      · exact h.1 rfl
    · rintro (h' | h')
      · exact h0 h'
      · exact lt_asymm h h'.2
  have h2 : high V p := hp.imp_right fun h => ⟨h.1, lt_of_le_of_lt (by linarith) h.2⟩
  unfold clipBand
  rw [ite_eq_right (by rintro (h | h); exacts [h1 h, h.1 hp]), ite_eq_left (Or.inl h2)]

theorem map_const {c : Curve} {F : SphereMap} {z : Sph} (h : ∀ p ∈ c.trace, F p = z) : c.map F = .const z := by
  show Curve.ofRaw _ = Curve.ofRaw _
  congr 2
  funext p
  refine propext (forall_congr' fun u => ?_)
  have : (F ∘ c.run) (u : ℝ) = z := h _ ⟨u, u.2, rfl⟩
  rw [this]

theorem measurable_clip (V : ℝ) : Measurable fun c : Curve => c.map (clipBand V) := by
  rcases lt_or_ge 0 V with hV | hV
  · exact N26_3Fin.measurable_mapCurve (N10_9Fin.Ts.continuous_clip hV)
  · have hcl : IsClosed {p : Sph | ¬ high (-V) p} := (N14_1.isOpen_high _).isClosed_compl
    have m1 : MeasurableSet {c : Curve | c.trace ⊆ {p | ¬ high (-V) p}} := (N10_3Fin.isClosed_sub hcl).measurableSet
    have m2 : MeasurableSet {c : Curve | Disjoint c.trace {p | ¬ high (-V) p}} := (N10_3Fin.isOpen_miss hcl).measurableSet
    have e : (fun c : Curve => c.map (clipBand V)) = fun c =>
        if c.trace ⊆ {p | ¬ high (-V) p} then Curve.const (pt 0) else
          if Disjoint c.trace {p | ¬ high (-V) p} then Curve.const pole else
            Curve.ofRaw (Classical.epsilon fun _ => False) := by
      funext c
      split_ifs with h1 h2
      · exact map_const fun p hp => N10_9Fin.Ts.clip_lo (h1 hp)
      · exact map_const fun p hp => clip_neg hV (by_contra fun h => disjoint_left.1 h2 hp h)
      · show Curve.ofRaw _ = Curve.ofRaw _
        congr 2
        funext r
        refine propext (iff_false_intro fun hr => ?_)
        obtain ⟨p, hp, h3⟩ := not_subset.1 h1
        obtain ⟨p', hp', h4⟩ := not_disjoint_iff.1 h2
        obtain ⟨t, ht, rfl⟩ := hp
        obtain ⟨t', ht', rfl⟩ := hp'
        have hr1 : r ⟨t, ht⟩ = pole := (hr ⟨t, ht⟩).trans (clip_neg hV (not_not.1 h3))
        have hr2 : r ⟨t', ht'⟩ = pt 0 := (hr ⟨t', ht'⟩).trans (N10_9Fin.Ts.clip_lo h4)
        have h5 : ∀ u, r u = pole ∨ r u = pt 0 := fun u => by
          by_cases h : high (-V) (c.run u)
          · exact Or.inl ((hr u).trans (clip_neg hV h))
          · exact Or.inr ((hr u).trans (N10_9Fin.Ts.clip_lo h))
        have hcon : IsPreconnected (range r) := isPreconnected_range (map_continuous r)
        obtain ⟨x, -, h6, h7⟩ := isPreconnected_closed_iff.1 hcon {pole} {pt 0} isClosed_singleton isClosed_singleton
          (by rintro _ ⟨u, rfl⟩; exact h5 u) ⟨_, ⟨_, rfl⟩, hr1⟩ ⟨_, ⟨_, rfl⟩, hr2⟩
        exact OnePoint.infty_ne_coe _ ((Eq.symm h6).trans h7)
    rw [e]
    exact measurable_const.ite m1 (measurable_const.ite m2 measurable_const)

theorem measurable_view (h V : ℝ) : Measurable fun v : Visible => v.localView h V := by
  have m : Measurable fun c : Curve => (moveHeight h c).map (clipBand V) :=
    (measurable_clip V).comp (N26_3Fin.measurable_mapCurve (N61_1.continuous_dilation (Real.exp_pos (-h)).ne'))
  exact (m.comp measurable_fst).prodMk (((m.comp (measurable_fst.comp (measurable_fst.comp measurable_snd))).prodMk
    (m.comp (measurable_snd.comp (measurable_fst.comp measurable_snd)))).prodMk
      (m.comp (measurable_snd.comp measurable_snd)))

theorem visible_true {T : BandTests} {p : Profile} {k : ℝ} {e : End} {L D : ℝ} {X : Chain} {z : Site} :
    T.mask p k e L D false X z = true ↔ ∃ j ∈ ({z.1 - 1, z.1} : Set ℤ), ¬ T.shown p k e L D (j, z.2) X := by
  unfold BandTests.mask BandTests.visibleMask
  rw [Bool.false_and, Bool.or_false, decide_eq_true_iff]
  rfl

theorem mask_true {T : BandTests} {p : Profile} {k : ℝ} {e : End} {L D : ℝ} {X : Chain} {z : Site} :
    T.mask p k e L D true X z = true ↔ ∃ j ∈ ({z.1 - 1, z.1} : Set ℤ), T.bad p k e L D (j, z.2) X := by
  unfold BandTests.mask BandTests.visibleMask
  rw [Bool.true_and, Bool.or_eq_true, decide_eq_true_iff, decide_eq_true_iff]
  constructor
  · rintro (⟨j, hj, h⟩ | ⟨j, hj, h⟩)
    · exact ⟨j, hj, Or.inl h⟩
    · exact ⟨j, hj, Or.inr h⟩
  · rintro ⟨j, hj, h | h⟩
    · exact Or.inl ⟨j, hj, h⟩
    · exact Or.inr ⟨j, hj, h⟩

/-- A mask given by the two incident steps. -/
theorem aem_steps {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {B : Ω → BadMask} {U : Site → Ω → Prop}
    (h : ∀ ω z, B ω z = true ↔ ∃ j ∈ ({z.1 - 1, z.1} : Set ℤ), U (j, z.2) ω)
    (hU : ∀ z, NullMeasurableSet {ω | U z ω} P) : AEMeasurable B P := aem_mask fun z => by
  rw [show {ω | B ω z = true} = {ω | U (z.1 - 1, z.2) ω} ∪ {ω | U (z.1, z.2) ω} from ext fun ω => by
    show B ω z = true ↔ _
    rw [h]
    constructor
    · rintro ⟨j, rfl | rfl, H⟩
      exacts [Or.inl H, Or.inr H]
    · rintro (H | H)
      exacts [⟨_, Or.inl rfl, H⟩, ⟨_, Or.inr rfl, H⟩]]
  exact (hU _).union (hU _)

/-- **The mask of a Borel visible test.** -/
theorem aem_visible {T : BandTests} (hm : MeasurableSet T.accept) {p : Profile} {k : ℝ} (hp : p.valid) (hw : p.one = none)
    (hk : ordinary k) (e : End) (L D : ℝ) {P : Measure Chain} (hP : StripChain p k P) :
    AEMeasurable (T.mask p k e L D false) P :=
  aem_steps (U := fun z X => ¬ T.shown p k e L D z X) (fun _ _ => visible_true) fun z =>
    (((measurable_view _ T.view).comp_aemeasurable (N10_9Fin.visible_aem p k hp hw hk hP z.1)).nullMeasurableSet_preimage
      hm).compl

end IGBlueprint.Lib.N10_10Fin
