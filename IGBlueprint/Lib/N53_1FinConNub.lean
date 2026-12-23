import IGBlueprint.Lib.N53_1FinConNul

/-!
# Node 53.1: `Between` holds on a set which is measurable up to null sets

`bank_null`: the failures of a bank. `btw_null`: the set of all triples with `Between`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Metric

namespace IGBlueprint.Lib.N53_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N3_2 (BankMap BankDomain)
open IGBlueprint.Lib.N29_12Fin (Pt)
open IGBlueprint.Lib.N46_2Fin (rayOf boxOf raw_injective ofRaw_simple measurable_box measurable_start measurable_kap)
open IGBlueprint.Lib.N27_1Fin (proj_null)

attribute [-instance] curveTopology
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

local instance : CompactSpace BankDomain := isCompact_iff_compactSpace.mp isClosed_closure.isCompact

/-- The failure of a bank of the path `A`, for the times `t₁ < t₂` and the half disk of radius `r` at `x`. -/
def Fal (A a b : Pt) (Y : Curve) (s : ℝ) (y : ℝ × ℝ × ℝ × ℝ) : Prop :=
  let c := Curve.ofRaw (rwa' A y.1 y.2.1)
  (0 ≤ y.1 ∧ y.1 < y.2.1 ∧ 0 < y.2.2.2 ∧ y.2.2.2 < |y.2.2.1|) ∧ Function.Injective (rwa' A y.1 y.2.1) ∧
    Ofb (boxOf c) (value c.start) y.2.2.1 y.2.2.2 a b ∧ ¬ (Inp' (boxOf c) (value c.start) y.2.2.1 y.2.2.2 Y ↔ 0 < s * y.2.2.1)

theorem bank_iff (A a b : Pt) (Y : Curve) (s : ℝ) : BankSide (rayOf A) (armPts (rayOf a) ∪ armPts (rayOf b)) (pts Y) s ↔ ¬ ∃ y, Fal A a b Y s y := by
  constructor
  · rintro h ⟨⟨t₁, t₂, x, r⟩, ⟨h1, h2, h3, h4⟩, h5, h6, h7⟩
    have hs := ofRaw_simple h5
    have hp := rwa_off A t₁ t₂
    refine h7 ?_
    have h8 := h t₁ t₂ h1 h2 ((rwa_inj h2).1 h5) x r h3 h4 (by rw [rwa_arc]; exact (ofb_iff hs hp h3).2 h6)
    rw [rwa_arc, inp_iff hs hp h3 h6] at h8
    exact h8
  · intro h t₁ t₂ h1 h2 hi x r h3 h4 h5
    have h6 := (rwa_inj h2).2 hi
    have hs := ofRaw_simple h6
    have hp := rwa_off A t₁ t₂
    rw [rwa_arc] at h5 ⊢
    have h7 := (ofb_iff hs hp h3).1 h5
    rw [inp_iff hs hp h3 h7]
    by_contra h8
    exact h ⟨(t₁, t₂, x, r), ⟨h1, h2, h3, h4⟩, h6, h7, h8⟩

theorem meas_vl {Ω : Type} [MeasurableSpace Ω] {F : Ω → BankMap} {s w : Ω → ℂ} {x r : Ω → ℝ} (hF : Measurable F) (hs : Measurable s) (hx : Measurable x) (hr : Measurable r)
    (hw : Measurable w) : Measurable fun ω => vl (F ω) (s ω) (x ω) (r ω) (w ω) :=
  hs.add (measurable_kap.comp (obs_cont.measurable.comp (hF.prodMk (hx.prodMk (hr.prodMk hw)))))

theorem meas_fal {Ω : Type} [MeasurableSpace Ω] {A a b : Ω → Pt} {Y : Ω → Curve} (hA : Measurable A) (ha : Measurable a) (hb : Measurable b) (hY : Measurable Y) (s : ℝ) :
    MeasurableSet {z : Ω × (ℝ × ℝ × ℝ × ℝ) | Fal (A z.1) (a z.1) (b z.1) (Y z.1) s z.2} := by
  have m1 : Measurable fun z : Ω × (ℝ × ℝ × ℝ × ℝ) => z.2.1 := by fun_prop
  have m2 : Measurable fun z : Ω × (ℝ × ℝ × ℝ × ℝ) => z.2.2.1 := by fun_prop
  have mx : Measurable fun z : Ω × (ℝ × ℝ × ℝ × ℝ) => z.2.2.2.1 := by fun_prop
  have mr : Measurable fun z : Ω × (ℝ × ℝ × ℝ × ℝ) => z.2.2.2.2 := by fun_prop
  have hraw : Measurable fun z : Ω × (ℝ × ℝ × ℝ × ℝ) => rwa' (A z.1) z.2.1 z.2.2.1 := rwa_cont.measurable.comp ((hA.comp measurable_fst).prodMk (m1.prodMk m2))
  have hc : Measurable fun z : Ω × (ℝ × ℝ × ℝ × ℝ) => Curve.ofRaw (rwa' (A z.1) z.2.1 z.2.2.1) := CurveBorel.continuous_ofRaw.measurable.comp hraw
  have hF := measurable_box.comp hc
  have hst := measurable_start.comp hc
  have h1 : MeasurableSet {z : Ω × (ℝ × ℝ × ℝ × ℝ) | 0 ≤ z.2.1 ∧ z.2.1 < z.2.2.1 ∧ 0 < z.2.2.2.2 ∧ z.2.2.2.2 < |z.2.2.2.1|} :=
    (measurableSet_le measurable_const m1).inter ((measurableSet_lt m1 m2).inter ((measurableSet_lt measurable_const mr).inter (measurableSet_lt mr (continuous_abs.measurable.comp mx))))
  have h2 := (((hF.prodMk (hst.prodMk (mx.prodMk mr))).prodMk ((ha.comp measurable_fst).prodMk (hb.comp measurable_fst)))) meas_ofb
  have h3 : MeasurableSet {z : Ω × (ℝ × ℝ × ℝ × ℝ) | Inp' (boxOf (Curve.ofRaw (rwa' (A z.1) z.2.1 z.2.2.1))) (value (Curve.ofRaw (rwa' (A z.1) z.2.1 z.2.2.1)).start) z.2.2.2.1 z.2.2.2.2 (Y z.1)} := by
    unfold Inp'
    rw [ofPred_forall]
    exact MeasurableSet.iInter fun i => meas_pts (meas_vl hF hst mx mr measurable_const) (hY.comp measurable_fst)
  have h4 : MeasurableSet {z : Ω × (ℝ × ℝ × ℝ × ℝ) | 0 < s * z.2.2.2.1} := measurableSet_lt measurable_const (mx.const_mul s)
  have h5 : MeasurableSet {z : Ω × (ℝ × ℝ × ℝ × ℝ) | ¬ (Inp' (boxOf (Curve.ofRaw (rwa' (A z.1) z.2.1 z.2.2.1))) (value (Curve.ofRaw (rwa' (A z.1) z.2.1 z.2.2.1)).start) z.2.2.2.1 z.2.2.2.2 (Y z.1) ↔
      0 < s * z.2.2.2.1)} := (measurableSet_setOfPred.2 ((measurableSet_setOfPred.1 h3).iff (measurableSet_setOfPred.1 h4))).compl
  exact h1.inter ((hraw raw_injective).inter (h2.inter h5))

theorem front_iff {P : Set ℂ} (hP : IsClosed P) (z : ℂ) : z ∈ frontier P ↔ z ∈ P ∧ ∀ n : ℕ, ∃ i : ℕ, dist (TopologicalSpace.denseSeq ℂ i) z < 1 / (n + 1) ∧ TopologicalSpace.denseSeq ℂ i ∉ P := by
  rw [hP.frontier_eq]
  refine and_congr_right fun hz => ?_
  constructor
  · intro h n
    have hn : (0:ℝ) < 1 / (n + 1) := by positivity
    have h1 : (ball z (1 / ((n:ℝ) + 1)) ∩ Pᶜ).Nonempty := by
      by_contra h2
      refine h (mem_interior.2 ⟨ball z (1 / ((n:ℝ) + 1)), fun y hy => ?_, isOpen_ball, mem_ball_self hn⟩)
      by_contra h3; exact h2 ⟨y, hy, h3⟩
    obtain ⟨i, h2, h3⟩ := (TopologicalSpace.denseRange_denseSeq ℂ).exists_mem_open (isOpen_ball.inter hP.isOpen_compl) h1
    exact ⟨i, h2, h3⟩
  · intro h h1
    obtain ⟨ε, hε, h2⟩ := Metric.isOpen_iff.1 isOpen_interior z h1
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    obtain ⟨i, h3, h4⟩ := h n
    exact h4 (interior_subset (h2 (mem_ball.2 (h3.trans hn))))

/-- **The triples with `Between`.** -/
theorem btw_null (Q : Measure Trp) [IsFiniteMeasure Q] : NullMeasurableSet {q : Trp | Between (rayOf q.1) (rayOf q.2.1) (pts q.2.2)} Q := by
  have : PolishSpace Pt := inferInstance
  have hQ : N22_1Fin.StdAe Q := N24_2Fin.stdAe_std Q
  have ma : Measurable fun q : Trp => q.1 := measurable_fst
  have mb : Measurable fun q : Trp => q.2.1 := measurable_fst.comp measurable_snd
  have mY : Measurable fun q : Trp => q.2.2 := measurable_snd.comp measurable_snd
  have h1 : MeasurableSet {z : Trp × ℂ | z.2 ∈ frontier (pts z.1.2.2) ∧ z.2 ∉ armPts (rayOf z.1.1) ∧ z.2 ∉ armPts (rayOf z.1.2.1)} := by
    refine MeasurableSet.inter ?_ ((meas_out measurable_snd (ma.comp measurable_fst)).inter (meas_out measurable_snd (mb.comp measurable_fst)))
    have e : {z : Trp × ℂ | z.2 ∈ frontier (pts z.1.2.2)} = {z | z.2 ∈ pts z.1.2.2} ∩ ⋂ n : ℕ, ⋃ i : ℕ,
        ({z | dist (TopologicalSpace.denseSeq ℂ i) z.2 < 1 / (n + 1)} ∩ {z | TopologicalSpace.denseSeq ℂ i ∈ pts z.1.2.2}ᶜ) := by
      ext z
      rw [mem_ofPred_eq, front_iff (pts_closed _)]
      simp
    show MeasurableSet {z : Trp × ℂ | z.2 ∈ frontier (pts z.1.2.2)}
    rw [e]
    refine (meas_pts measurable_snd (mY.comp measurable_fst)).inter (MeasurableSet.iInter fun n => MeasurableSet.iUnion fun i => ?_)
    exact (measurableSet_lt (measurable_const.dist measurable_snd) measurable_const).inter (meas_pts measurable_const (mY.comp measurable_fst)).compl
  have h2 : ∀ {A : Trp → Pt}, Measurable A → MeasurableSet {z : Trp × ℝ | 0 ≤ z.2 ∧ A z.1 z.2 ∉ pts z.1.2.2} := fun {A} hA =>
    (measurableSet_le measurable_const measurable_snd).inter (meas_pts ((continuous_eval (F := Pt)).measurable.comp ((hA.comp measurable_fst).prodMk measurable_snd)) (mY.comp measurable_fst)).compl
  have n1 := proj_null hQ h1
  have n2 := proj_null hQ (h2 ma)
  have n3 := proj_null hQ (h2 mb)
  have n4 := proj_null hQ (meas_fal ma ma mb mY 1)
  have n5 := proj_null hQ (meas_fal mb ma mb mY (-1))
  refine (n1.compl.inter (n2.compl.inter (n3.compl.inter (n4.compl.inter n5.compl)))).congr (ae_of_all _ fun q => ?_)
  refine propext ⟨?_, fun h => ?_⟩
  · rintro ⟨a1, a2, a3, a4, a5⟩
    refine ⟨fun z hz => ?_, ?_, (bank_iff _ _ _ _ _).2 a4, (bank_iff _ _ _ _ _).2 a5⟩
    · by_contra h
      exact a1 ⟨z, hz, fun h' => h (.inl h'), fun h' => h (.inr h')⟩
    · rintro _ (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
      · by_contra h; exact a2 ⟨t, ht, h⟩
      · by_contra h; exact a3 ⟨t, ht, h⟩
  · refine ⟨?_, ?_, ?_, (bank_iff _ _ _ _ _).1 h.left, (bank_iff _ _ _ _ _).1 h.right⟩
    · rintro ⟨z, hz, h1, h2⟩
      rcases h.bdry hz with h' | h'
      exacts [h1 h', h2 h']
    · rintro ⟨t, ht, h1⟩; exact h1 (h.arms (.inl ⟨t, ht, rfl⟩))
    · rintro ⟨t, ht, h1⟩; exact h1 (h.arms (.inr ⟨t, ht, rfl⟩))

/-- **The event in a sample space.** -/
theorem btw_event {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {a b : Ω → Pt} {Y : Ω → Curve} (ha : AEMeasurable a P) (hb : AEMeasurable b P)
    (hY : AEMeasurable Y P) : NullMeasurableSet {ω | Between (rayOf (a ω)) (rayOf (b ω)) (pts (Y ω))} P := by
  have hm : AEMeasurable (fun ω => ((a ω, b ω, Y ω) : Trp)) P := ha.prodMk (hb.prodMk hY)
  have h1 := btw_null (P.map (hm.mk _))
  have h2 := h1.preimage (hm.measurable_mk.quasiMeasurePreserving P)
  refine h2.congr ?_
  filter_upwards [hm.ae_eq_mk] with ω hω
  show Between _ _ _ = Between _ _ _
  rw [← hω]

end IGBlueprint.Lib.N53_1Fin
