import IGBlueprint.Lib.N57_2FinMch
import IGBlueprint.Lib.N11_1RepRec
import IGBlueprint.Lib.N79_1FedBevCrv
import MoT.S08S1B

/-!
# Piece 16.C2c, part B: the relation "`b` is the crossing of the piece" is Borel

For a random chart `F ω` on the closed half-plane (measurable at each point, continuous for each `ω` in `T`), a random curve `B ω`:
`meas_mem_image` (the image of the half-plane), `meas_firstIn`, `meas_lastIn` (random open set), `meas_map` (image of a curve in the closed
half-plane), and `meas_crossing`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped Real Classical

namespace MoT.S16C2L

open MoT.S08S1

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

variable {Ω : Type} [MeasurableSpace Ω]

/-- A curve given by continuous paths which are measurable at each time. -/
theorem meas_ofFun {f : Ω → ℝ → Sph} (hc : ∀ ω, ContinuousOn (f ω) unitInterval) (hm : ∀ t ∈ unitInterval, Measurable fun ω => f ω t) :
    Measurable fun ω => Curve.ofFun (f ω) := by
  let R : Ω → RawCurve := fun ω => ⟨fun u => f ω u, continuousOn_iff_continuous_domRestrict.1 (hc ω)⟩
  have hR : Measurable R := ContinuousMap.measurable_iff_eval.2 fun u => hm u u.2
  have e : (fun ω => Curve.ofFun (f ω)) = Curve.ofRaw ∘ R := funext fun ω => N17_2Chart.ofFun_eq fun _ => rfl
  rw [e]; exact N57_2Fin.meas_ofRaw.comp hR

/-- Rational times near a time in an open set. -/
theorem exists_rat_near {c : Curve} {V : Region} (hV : IsOpen V) {t : ℝ} (ht : t ∈ c.inRegion V) {δ : ℝ} (hδ : 0 < δ) :
    ∃ q : ℚ, (q : ℝ) ∈ c.inRegion V ∧ |(q : ℝ) - t| < δ := by
  have h1 : c.run ⁻¹' V ∈ 𝓝 t := (hV.preimage (N17_2Window.continuous_run c)).mem_nhds ht.2
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 h1
  have hm : 0 < min ε δ := lt_min hε hδ
  have h2 : max 0 (t - min ε δ) < min 1 (t + min ε δ) := by
    have := ht.1.1; have := ht.1.2
    refine max_lt (lt_min one_pos (by linarith)) (lt_min (by linarith) (by linarith))
  obtain ⟨q, q1, q2⟩ := exists_rat_btwn h2
  have a1 := (max_lt_iff.1 q1).1; have a2 := (max_lt_iff.1 q1).2; have a3 := (lt_min_iff.1 q2).1; have a4 := (lt_min_iff.1 q2).2
  have h3 : |(q : ℝ) - t| < min ε δ := abs_lt.2 ⟨by linarith, by linarith⟩
  exact ⟨q, ⟨⟨a1.le, a3.le⟩, hb (by rw [Metric.mem_ball, Real.dist_eq]; exact h3.trans_le (min_le_left _ _))⟩, h3.trans_le (min_le_right _ _)⟩

section times
variable {B : Ω → Curve} {V : Ω → Region}

theorem meas_nonempty (hV : ∀ ω, IsOpen (V ω)) (hm : ∀ t : ℝ, MeasurableSet {ω | (B ω).run t ∈ V ω}) :
    MeasurableSet {ω | ((B ω).inRegion (V ω)).Nonempty} := by
  have e : {ω | ((B ω).inRegion (V ω)).Nonempty} = ⋃ q : ℚ, {ω | (q : ℝ) ∈ unitInterval ∧ (B ω).run q ∈ V ω} := by
    ext ω
    simp only [mem_iUnion, mem_ofPred_eq]
    exact ⟨fun ⟨t, ht⟩ => (exists_rat_near (hV ω) ht one_pos).imp fun q hq => hq.1, fun ⟨q, hq⟩ => ⟨q, hq⟩⟩
  rw [e]; exact .iUnion fun q => (MeasurableSet.const _).inter (hm q)

theorem bdd (c : Curve) (U : Region) : BddBelow (c.inRegion U) ∧ BddAbove (c.inRegion U) :=
  ⟨⟨0, fun _ h => h.1.1⟩, ⟨1, fun _ h => h.1.2⟩⟩

/-- The first time in a random open set. -/
theorem meas_firstIn (hV : ∀ ω, IsOpen (V ω)) (hm : ∀ t : ℝ, MeasurableSet {ω | (B ω).run t ∈ V ω}) :
    Measurable fun ω => (B ω).firstIn (V ω) := by
  refine measurable_of_Iio fun a => ?_
  have e : (fun ω => (B ω).firstIn (V ω)) ⁻¹' Iio a = (⋃ q : ℚ, {ω | ((q : ℝ) ∈ unitInterval ∧ (q : ℝ) < a) ∧ (B ω).run q ∈ V ω}) ∪
      ({ω | ((B ω).inRegion (V ω)).Nonempty}ᶜ ∩ {_ω | 0 < a}) := by
    ext ω
    simp only [mem_preimage, mem_Iio, mem_union, mem_iUnion, mem_ofPred_eq, mem_inter_iff, mem_compl_iff]
    constructor
    · intro h
      by_cases hn : ((B ω).inRegion (V ω)).Nonempty
      · obtain ⟨t, ht, hta⟩ := exists_lt_of_csInf_lt hn h
        obtain ⟨q, hq, hd⟩ := exists_rat_near (hV ω) ht (sub_pos.2 hta)
        exact Or.inl ⟨q, ⟨hq.1, by linarith [(abs_lt.1 hd).2]⟩, hq.2⟩
      · refine Or.inr ⟨hn, ?_⟩
        rw [Curve.firstIn, not_nonempty_iff_eq_empty.1 hn, Real.sInf_empty] at h; exact h
    · rintro (⟨q, ⟨h1, h2⟩, h3⟩ | ⟨hn, h⟩)
      · exact (csInf_le (bdd _ _).1 ⟨h1, h3⟩).trans_lt h2
      · rw [Curve.firstIn, not_nonempty_iff_eq_empty.1 hn, Real.sInf_empty]; exact h
  rw [e]
  exact (MeasurableSet.iUnion fun q : ℚ => (MeasurableSet.const _).inter (hm q)).union ((meas_nonempty hV hm).compl.inter (MeasurableSet.const _))

/-- The last time in a random open set. -/
theorem meas_lastIn (hV : ∀ ω, IsOpen (V ω)) (hm : ∀ t : ℝ, MeasurableSet {ω | (B ω).run t ∈ V ω}) :
    Measurable fun ω => (B ω).lastIn (V ω) := by
  refine measurable_of_Ioi fun a => ?_
  have e : (fun ω => (B ω).lastIn (V ω)) ⁻¹' Ioi a = (⋃ q : ℚ, {ω | ((q : ℝ) ∈ unitInterval ∧ a < (q : ℝ)) ∧ (B ω).run q ∈ V ω}) ∪
      ({ω | ((B ω).inRegion (V ω)).Nonempty}ᶜ ∩ {_ω | a < 0}) := by
    ext ω
    simp only [mem_preimage, mem_Ioi, mem_union, mem_iUnion, mem_ofPred_eq, mem_inter_iff, mem_compl_iff]
    constructor
    · intro h
      by_cases hn : ((B ω).inRegion (V ω)).Nonempty
      · obtain ⟨t, ht, hta⟩ := exists_lt_of_lt_csSup hn h
        obtain ⟨q, hq, hd⟩ := exists_rat_near (hV ω) ht (sub_pos.2 hta)
        exact Or.inl ⟨q, ⟨hq.1, by linarith [(abs_lt.1 hd).1]⟩, hq.2⟩
      · refine Or.inr ⟨hn, ?_⟩
        rw [Curve.lastIn, not_nonempty_iff_eq_empty.1 hn, Real.sSup_empty] at h; exact h
    · rintro (⟨q, ⟨h1, h2⟩, h3⟩ | ⟨hn, h⟩)
      · exact h2.trans_le (le_csSup (bdd _ _).2 ⟨h1, h3⟩)
      · rw [Curve.lastIn, not_nonempty_iff_eq_empty.1 hn, Real.sSup_empty]; exact h
  rw [e]
  exact (MeasurableSet.iUnion fun q : ℚ => (MeasurableSet.const _).inter (hm q)).union ((meas_nonempty hV hm).compl.inter (MeasurableSet.const _))

theorem meas_inBlock (hB : Measurable B) (hV : ∀ ω, IsOpen (V ω)) (hm : ∀ t : ℝ, MeasurableSet {ω | (B ω).run t ∈ V ω}) :
    Measurable fun ω => (B ω).inBlock (V ω) :=
  CurveMeas.measurable_part.comp (hB.prodMk ((meas_firstIn hV hm).prodMk (meas_lastIn hV hm)))

end times

/-! ### Random charts -/

section charts
variable {F : Ω → SphereMap}

/-- Joint measurability of a random continuous map on the closed half-plane. -/
theorem meas_joint (hF : ∀ x ∈ closure half, Measurable fun ω => F ω x) (hc : ∀ ω, ContinuousOn (F ω) (closure half)) :
    Measurable fun q : Ω × Kh => F q.1 q.2 := by
  have h : Measurable (Function.uncurry fun (x : Kh) (ω : Ω) => F ω x) :=
    measurable_uncurry_of_continuous_of_measurable (fun ω => continuousOn_iff_continuous_domRestrict.1 (hc ω)) fun x => hF x x.2
  exact h.comp measurable_swap

theorem half_meas : MeasurableSet (half : Set Sph) := (OnePoint.isOpenEmbedding_coe.isOpenMap _ QuantumZipper.isOpen_H).measurableSet

/-- The image of the half-plane under a random chart is a measurable random set. -/
theorem meas_image [StandardBorelSpace Ω] (hF : ∀ x ∈ closure half, Measurable fun ω => F ω x) (hc : ∀ ω, ContinuousOn (F ω) (closure half))
    (hi : ∀ ω, InjOn (F ω) half) : MeasurableSet {q : Ω × Sph | q.2 ∈ F q.1 '' half} := by
  have h1 : MeasurableSet {q : Ω × Kh | (q.2 : Sph) ∈ half} := (measurable_subtype_coe.comp measurable_snd) half_meas
  have h2 : Measurable fun q : Ω × Kh => (q.1, F q.1 q.2) := measurable_fst.prodMk (meas_joint hF hc)
  have h3 := h1.image_of_measurable_injOn h2 fun x hx y hy h => by
    have e1 : x.1 = y.1 := (Prod.mk.inj h).1
    have e2 : F x.1 x.2 = F y.1 y.2 := (Prod.mk.inj h).2
    rw [← e1] at e2
    exact Prod.ext e1 (Subtype.ext (hi _ hx hy e2))
  convert h3 using 1
  ext ⟨ω, z⟩
  constructor
  · rintro ⟨w, hw, h⟩; exact ⟨(ω, ⟨w, subset_closure hw⟩), hw, Prod.ext rfl h⟩
  · rintro ⟨⟨ω', w⟩, hw, h⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact ⟨w, hw, rfl⟩

/-- The image of a random curve in the closed half-plane under a random chart. -/
theorem meas_map (hF : ∀ x ∈ closure half, Measurable fun ω => F ω x) (hc : ∀ ω, ContinuousOn (F ω) (closure half)) {b : Ω → Curve}
    (hb : Measurable b) (hs : ∀ ω, (b ω).trace ⊆ closure half) : Measurable fun ω => (b ω).map (F ω) := by
  have hr : ∀ ω, ∀ t ∈ unitInterval, (b ω).run t ∈ closure half := fun ω t ht => hs ω ⟨t, ht, rfl⟩
  refine meas_ofFun (f := fun ω => F ω ∘ (b ω).run) (fun ω => (hc ω).comp (N17_2Window.continuous_run _).continuousOn (hr ω)) fun t ht => ?_
  have h1 : Measurable fun ω => (⟨(b ω).run t, hr ω t ht⟩ : Kh) := ((N1_1.measurable_run t).comp hb).subtype_mk
  exact (meas_joint hF hc).comp (measurable_id.prodMk h1)

/-- **The relation "`b` is the crossing" is Borel.** -/
theorem meas_crossing [StandardBorelSpace Ω] (hF : ∀ x ∈ closure half, Measurable fun ω => F ω x) (hc : ∀ ω, ContinuousOn (F ω) (closure half))
    (hi : ∀ ω, InjOn (F ω) half) (ho : ∀ ω, IsOpen (F ω '' half)) :
    MeasurableSet {q : (Ω × Curve) × Curve | IsChord half (pt 0) pole q.2 ∧ q.2.map (F q.1.1) = q.1.2.inBlock (F q.1.1 '' half)} := by
  let S : Set ((Ω × Curve) × Curve) := {q | q.2.trace ⊆ closure half}
  have hS : MeasurableSet S := measurable_snd (N11_1Rep.meas_sub isClosed_closure)
  have m1 : Measurable fun q : S => q.1.2.map (F q.1.1.1) :=
    meas_map (F := fun q : S => F q.1.1.1) (fun x hx => (hF x hx).comp (by fun_prop)) (fun q => hc _) (b := fun q : S => q.1.2) (by fun_prop) fun q => q.2
  have m2 : Measurable fun q : S => q.1.1.2.inBlock (F q.1.1.1 '' half) :=
    meas_inBlock (B := fun q : S => q.1.1.2) (V := fun q : S => F q.1.1.1 '' half) (by fun_prop) (fun q => ho _) fun t => by
      have h : Measurable fun q : S => (q.1.1.1, q.1.1.2.run t) :=
        Measurable.prodMk (by fun_prop) ((N1_1.measurable_run t).comp (by fun_prop))
      exact h (meas_image hF hc hi)
  have m3 := hS.subtype_image (measurableSet_eq_fun m1 m2)
  have h0 : MeasurableSet {q : (Ω × Curve) × Curve | q.2.run 0 = pt 0 ∧ q.2.run 1 = pole} :=
    (((N1_1.measurable_run 0).comp measurable_snd) (measurableSet_singleton _)).inter
      (((N1_1.measurable_run 1).comp measurable_snd) (measurableSet_singleton _))
  convert h0.inter m3 using 1
  ext q
  constructor
  · rintro ⟨⟨a, b, c⟩, d⟩; exact ⟨⟨a, b⟩, ⟨⟨q, c⟩, d, rfl⟩⟩
  · rintro ⟨⟨a, b⟩, ⟨⟨q', c⟩, d, rfl⟩⟩; exact ⟨⟨a, b, c⟩, d⟩

end charts

end MoT.S16C2L
