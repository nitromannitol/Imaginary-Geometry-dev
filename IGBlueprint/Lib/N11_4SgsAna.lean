import IGBlueprint.Lib.N11_4SdyFin
import IGBlueprint.Lib.N11_4SdpDir

/-!
# Node 11.4, `GoodStepW`: the event `Mid` is analytic in both walks

`ana_begin₂`: a beginning on a curve which varies. `meas_box₀`, `meas_box₁`: the clauses of the boxed ends are Borel. `ana_mid₂`: the pairs
`(y, c)` with `Mid y c` form an analytic set, when the junctions at both ends are made of the labels of the scheme.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory

namespace IGBlueprint.Lib.N11_4Sgs

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rdd2
open IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sdj IGBlueprint.Lib.N11_4Sdy
open Strand (Based)

/-- The times of a beginning of `z.1.2` on the wall or on the curve `z.1.1`. -/
def Cuts₂ (Z : Region) (R : Set Sph) (fl tw : Prop) : Set ((Curve × Curve) × (ℝ × ℝ)) :=
  {z | (z.1.2, z.2.1) ∈ Off Z} ∩ ({z | fl → (z.1.2.part 0 z.2.1).trace ⊆ R} ∩
    {z | tw → z.2.2 ∈ unitInterval ∧ z.1.1.part 0 z.2.2 = z.1.2.part 0 z.2.1})

theorem mem_cuts₂ {Z : Region} {R : Set Sph} {fl tw : Prop} {C a : Curve} {t t' : ℝ} : ((C, a), (t, t')) ∈ Cuts₂ Z R fl tw ↔
    (a, t) ∈ Off Z ∧ (fl → (a.part 0 t).trace ⊆ R) ∧ (tw → t' ∈ unitInterval ∧ C.part 0 t' = a.part 0 t) := Iff.rfl

theorem meas_cuts₂ {Z : Region} (hZ : IsOpen Z) {R : Set Sph} (hR : IsClosed R) (fl tw : Prop) : MeasurableSet (Cuts₂ Z R fl tw) := by
  have p1 : Measurable fun z : (Curve × Curve) × (ℝ × ℝ) => z.1.1 := measurable_fst.comp measurable_fst
  have p2 : Measurable fun z : (Curve × Curve) × (ℝ × ℝ) => z.1.2 := measurable_snd.comp measurable_fst
  have t1 : Measurable fun z : (Curve × Curve) × (ℝ × ℝ) => z.2.1 := measurable_fst.comp measurable_snd
  have t2 : Measurable fun z : (Curve × Curve) × (ℝ × ℝ) => z.2.2 := measurable_snd.comp measurable_snd
  have g1 : Measurable fun z : (Curve × Curve) × (ℝ × ℝ) => z.1.2.part 0 z.2.1 := meas_part₀ p2 t1
  have g2 : Measurable fun z : (Curve × Curve) × (ℝ × ℝ) => z.1.1.part 0 z.2.2 := meas_part₀ p1 t2
  exact (measurableSet_preimage (p2.prodMk t1) (meas_off hZ)).inter ((measurableSet_imp fl (measurableSet_preimage g1 (measurableSet_trace_sub hR))).inter
    (measurableSet_imp tw ((measurableSet_preimage t2 measurableSet_Icc).inter (measurableSet_curve_eq g2 g1))))

/-- A beginning on the wall or on a second curve, after which the curve avoids an open set. -/
theorem ana_begin₂ {Z : Region} (hZ : IsOpen Z) {R : Set Sph} (hR : IsClosed R) (fl tw : Prop) :
    Ana {z : Curve × Curve | ∃ d, d.Prefix z.2 ∧ Disjoint (z.2.after d).trace Z ∧ (fl → d.trace ⊆ R) ∧ (tw → d.Prefix z.1)} := by
  have h := (meas_cuts₂ hZ hR fl tw).ana.proj
  refine (congrArg Ana (Set.ext fun z => ?_)).mpr h
  obtain ⟨C, a⟩ := z
  constructor
  · rintro ⟨d, ⟨t, ht, e⟩, h1, h2, h3⟩
    change a.part 0 t = d at e
    rw [← e] at h1 h2 h3
    by_cases h : tw
    · obtain ⟨t', ht', e'⟩ := h3 h
      exact ⟨(t, t'), mem_cuts₂.2 ⟨mem_off.2 ⟨ht, h1⟩, h2, fun _ => ⟨ht', e'⟩⟩⟩
    · exact ⟨(t, 0), mem_cuts₂.2 ⟨mem_off.2 ⟨ht, h1⟩, h2, fun h' => absurd h' h⟩⟩
  · rintro ⟨⟨t, t'⟩, h0⟩
    obtain ⟨h1, h2, h3⟩ := mem_cuts₂.1 h0
    obtain ⟨h4, h5⟩ := mem_off.1 h1
    exact ⟨a.part 0 t, ⟨t, h4, rfl⟩, h5, h2, fun h => ⟨t', (h3 h).1, (h3 h).2⟩⟩

/-! ### The boxed ends -/

section
variable {J : Junction} {s : Side}

theorem meas_core (hJ : J.OK) (hw : J.e.wallValue (J.p.wall s) ≠ 0) (e : End) (n m : ℝ) :
    MeasurableSet {r : Curve | startIn (J.edgePiece s).K e n m r ∧ r.through (J.edgePiece s).F.box.w ∈ (J.edgePiece s).F.K ∧
      Disjoint ((J.edgePiece s).F.box.fromW r).trace ((J.edgePiece s).F.box.F '' {z ∈ EndBox.frame | z.re ≤ 3/2 ∧ |z.im| ≤ 2})} := by
  have kc : IsClosed (Curve.ofRaw ⁻¹' (J.edgePiece s).K) := box_closed hJ (κ := .walk s) hw
  obtain ⟨hv, hK⟩ := box_valid hJ (κ := .walk s) hw
  exact (measurableSet_startIn kc _ _ _).inter ((measurableSet_preimage (N37_3.measurable_through (w_closed hv)) hK.1).inter
    (measurableSet_preimage (meas_fromW hv) (N4_1.measurableSet_disjoint_trace (isCompact_core hv))))

end

variable {A : Scheme} {Φ : Strand A}

theorem wall₀ (B : Based Φ.p Φ.L A Φ.a Φ.J₀) (h : N11_4Sde.Boxed Φ.i Φ.a Φ.u) : Φ.J₀.e.wallValue (Φ.J₀.p.wall Φ.s) ≠ 0 := by
  rw [B.prof, B.at_]; exact (act_box h).2

theorem wall₁ (B : Based Φ.p Φ.L A Φ.b Φ.J₁) (h : N11_4Sde.Boxed Φ.i Φ.b Φ.u) : Φ.J₁.e.wallValue (Φ.J₁.p.wall Φ.s) ≠ 0 := by
  rw [B.prof, B.at_]; exact (act_box h).2

theorem meas_front (G : Geo Φ) (B : Based Φ.p Φ.L A Φ.a Φ.J₀) :
    MeasurableSet {c | N11_4Sde.Boxed Φ.i Φ.a Φ.u → Φ.F₀.F.front (zoomEnd Φ.a (Φ.h Φ.a) (Φ.path c))} := by
  by_cases h : N11_4Sde.Boxed Φ.i Φ.a Φ.u
  · have mF : MeasurableSet {c : Curve | Φ.F₀.F.front c} :=
      (N11_4Protected.front_arcsR (B.ok.models.edgeBox Φ.J₀.h Φ.s (wall₀ B h)).valid).meas
    exact measurableSet_imp _ (((N11_4ProtectedStroke.meas_zoom Φ.a (Φ.h Φ.a)).comp (meas_path G)) mF)
  · simp [h]

theorem meas_box₀ (G : Geo Φ) (B : Based Φ.p Φ.L A Φ.a Φ.J₀) : MeasurableSet {c | N11_4Sde.Boxed Φ.i Φ.a Φ.u →
      startIn Φ.F₀.K Φ.a (20 * Φ.L) (15 * Φ.L)
        ((zoomEnd Φ.a (Φ.h Φ.a) (Φ.cross c)).join (zoomEnd Φ.a (Φ.h Φ.a) (Φ.arc c))) ∧
      Disjoint (zoomEnd Φ.a (Φ.h Φ.a) (Φ.arc c)).trace
        (interior (Φ.F₀.F.box.F '' {z ∈ EndBox.frame | z.re ≤ 3/2 ∧ |z.im| ≤ 2}))} := by
  have mz := N11_4ProtectedStroke.meas_zoom Φ.a (Φ.h Φ.a)
  have ma := meas_arc G
  by_cases h : N11_4Sde.Boxed Φ.i Φ.a Φ.u
  · have kc : IsClosed (Curve.ofRaw ⁻¹' Φ.F₀.K) := box_closed B.ok (κ := .walk Φ.s) (wall₀ B h)
    refine measurableSet_imp _ (MeasurableSet.inter ?_ ?_)
    · exact (CurveMeas.measurable_join.comp ((mz.comp (meas_cross G)).prodMk (mz.comp ma))) (measurableSet_startIn kc _ _ _)
    · have h1 := (mz.comp ma) (measurableSet_trace_sub (isOpen_interior
        (s := Φ.F₀.F.box.F '' {z ∈ EndBox.frame | z.re ≤ 3/2 ∧ |z.im| ≤ 2})).isClosed_compl)
      exact (congrArg MeasurableSet (Set.ext fun c => (subset_compl_iff_disjoint_right (s := (zoomEnd Φ.a (Φ.h Φ.a) (Φ.arc c)).trace)).symm)).mpr h1
  · simp [h]

theorem meas_box₁ (G : Geo Φ) (B : Based Φ.p Φ.L A Φ.b Φ.J₁) : MeasurableSet {c | N11_4Sde.Boxed Φ.i Φ.b Φ.u →
    startIn Φ.F₁.K Φ.b (20 * Φ.L) (15 * Φ.L) (zoomEnd Φ.b (Φ.h Φ.b) (Φ.arc c).rev) ∧
      (zoomEnd Φ.b (Φ.h Φ.b) (Φ.arc c).rev).through Φ.F₁.F.box.w ∈ Φ.F₁.F.K ∧
      Disjoint (Φ.F₁.F.box.fromW (zoomEnd Φ.b (Φ.h Φ.b) (Φ.arc c).rev)).trace
        (Φ.F₁.F.box.F '' {z ∈ EndBox.frame | z.re ≤ 3/2 ∧ |z.im| ≤ 2})} := by
  by_cases h : N11_4Sde.Boxed Φ.i Φ.b Φ.u
  · exact measurableSet_imp _ (measurableSet_preimage ((N11_4ProtectedStroke.meas_zoom Φ.b (Φ.h Φ.b)).comp (meas_rev.comp (meas_arc G)))
      (meas_core B.ok (wall₁ B h) _ _ _))
  · simp [h]

theorem simple_out (e : End) {y : Curve} (h : y.Simple) : (e.outward y).Simple := by
  cases e
  · exact h
  · exact N14_1.simple_rev h

/-- The part of a simple curve up to its last visit is a beginning. -/
theorem read_prefix (e : End) (Z : Region) {y : Curve} (h : y.Simple) : (N14_1.cutToRead e Z y).Prefix (e.outward y) := by
  have hc := simple_out e h
  set c := e.outward y with hcd
  have ha := N14_1.simple_rev hc
  have hr : c.rev.rev = c := N14_1.rev_rev_curve c
  have ht := N15_3G1Cut.firstTime_mem c.rev Z
  show ((c.rev).part (c.rev.firstTime Z) 1).rev.Prefix c
  rcases ht.1.eq_or_lt with h0 | h0
  · rw [← h0, N1_1.part_zero_one, hr]
    exact ⟨1, ⟨zero_le_one, le_rfl⟩, N1_1.part_zero_one c⟩
  · rcases ht.2.eq_or_lt with h1 | h1
    · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
      have e1 : c.run 0 = c.rev.run 1 := ((N11_4.rev_ends c).2).symm
      rw [h1, N12_2Fin.rev_part]
      show Curve.ofFun _ = Curve.ofFun _
      refine N1_2.ofFun_congr fun u _ => ?_
      show c.run (0 + (0 - 0) * u) = c.rev.run (1 + (1 - 1) * u)
      rw [sub_self, sub_self, zero_mul, add_zero, add_zero, e1]
    · obtain ⟨θ, hθ, e1, -⟩ := N10_7Fin.rev_parts ha h0 h1
      rw [hr] at e1
      exact ⟨θ, hθ, e1⟩

/-- **The event `Mid` is analytic in the two walks**; the first walk is simple if it is used. -/
theorem ana_mid₂ (G : Geo Φ) (B₀ : Based Φ.p Φ.L A Φ.a Φ.J₀) (B₁ : Based Φ.p Φ.L A Φ.b Φ.J₁) :
    Ana {z : Curve × Curve | (Φ.i = false → z.1.Simple) ∧ Φ.Mid z.1 z.2} := by
  have mp := meas_path G
  have ma := meas_arc G
  have mo : ∀ e : End, Measurable fun z : Curve × Curve => e.outward z.1 := fun e => (measurable_outward e).comp measurable_fst
  have d1 : MeasurableSet {c | (Φ.path c).finish ∈ Φ.W Φ.a} := mp (meas_finish (G.W_closed _))
  have d3 : MeasurableSet {c | Flat Φ.i Φ.a Φ.u → (Φ.path c).trace ⊆ closure Φ.s.physicalRay} :=
    measurableSet_imp _ (mp (measurableSet_trace_sub isClosed_closure))
  have d4 : MeasurableSet {z : Curve × Curve | Twin Φ.i Φ.a Φ.u → Φ.path z.2 = Φ.path (Φ.a.outward z.1)} :=
    measurableSet_imp _ (measurableSet_curve_eq (mp.comp measurable_snd) (mp.comp (mo _)))
  have d0 : MeasurableSet {z : Curve × Curve | Φ.i = false → z.1.Simple} :=
    measurableSet_imp _ (measurable_fst N4_5I.measurableSet_simple)
  have m1 : MeasurableSet {c | (Φ.arc c).Simple} := ma N4_5I.measurableSet_simple
  have m2 : MeasurableSet {c | (Φ.arc c).finish ∈ Φ.V Φ.b} := ma (meas_finish (G.V_closed _))
  have a0 : Ana {z : Curve × Curve | ¬N11_4Sde.Boxed Φ.i Φ.a Φ.u → ∃ d, d.Prefix (Φ.arc z.2) ∧
      Disjoint ((Φ.arc z.2).after d).trace (Φ.a.near (Φ.h Φ.a - 40 * Φ.L)) ∧ (Flat Φ.i Φ.a Φ.u → d.trace ⊆ closure Φ.s.physicalRay) ∧
      (Twin Φ.i Φ.a Φ.u → d.Prefix ((Φ.a.outward z.1).after (Φ.path (Φ.a.outward z.1))))} :=
    Ana.imp _ ((ana_begin₂ (N12_2Fin.near_open _ _) isClosed_closure _ _).preimage
      (((N11_4Sdj.meas_after G).comp (mo _)).prodMk (ma.comp measurable_snd)))
  have a1 : Ana {z : Curve × Curve | ¬N11_4Sde.Boxed Φ.i Φ.b Φ.u → ∃ d, d.Prefix (Φ.arc z.2).rev ∧
      Disjoint ((Φ.arc z.2).rev.after d).trace (Φ.b.near (Φ.h Φ.b - 40 * Φ.L)) ∧ (Flat Φ.i Φ.b Φ.u → d.trace ⊆ closure Φ.s.physicalRay) ∧
      (Twin Φ.i Φ.b Φ.u → d.Prefix (N10_9Fin.aft (Φ.b.outward z.1, N14_1.cutToRead Φ.b (Φ.V Φ.b) z.1)))} :=
    Ana.imp _ ((ana_begin₂ (N12_2Fin.near_open _ _) isClosed_closure _ _).preimage
      ((N10_9Fin.measurable_aft.comp ((mo _).prodMk ((N14_1.measurable_cutToRead _ (G.V_closed _)).comp measurable_fst))).prodMk (meas_rev.comp (ma.comp measurable_snd))))
  have h := (((measurable_snd (d1.inter ((meas_front G B₀).inter (d3.inter (m1.inter (m2.inter
    ((meas_box₀ G B₀).inter (meas_box₁ G B₁)))))))).inter (d4.inter d0)).ana).inter (a0.inter a1)
  refine (congrArg Ana (Set.ext fun z => ?_)).mp h
  have ha : (Φ.i = false → z.1.Simple) → Twin Φ.i Φ.b Φ.u →
      (Φ.b.outward z.1).after (N14_1.cutToRead Φ.b (Φ.V Φ.b) z.1) = N10_9Fin.aft (Φ.b.outward z.1, N14_1.cutToRead Φ.b (Φ.V Φ.b) z.1) :=
    fun hs ht => N10_9Fin.after_eq (read_prefix _ _ (hs ht.1))
  constructor
  · rintro ⟨⟨⟨h1, h2, h3, h5, h6, h7, h10⟩, h4, h0⟩, h8, h9⟩
    refine ⟨h0, ⟨h1, h2, h3, h4⟩, h5, h6, h7, h8, h10, fun hb => ?_⟩
    obtain ⟨d, k1, k2, k3, k4⟩ := h9 hb
    exact ⟨d, k1, k2, k3, fun ht => (ha h0 ht).symm ▸ k4 ht⟩
  · rintro ⟨h0, h⟩
    refine ⟨⟨⟨h.dep.hit, h.dep.boxed, h.dep.flat, h.simple, h.hit, h.boxed₀, h.boxed₁⟩, h.dep.twin, h0⟩, h.free₀, fun hb => ?_⟩
    obtain ⟨d, k1, k2, k3, k4⟩ := h.free₁ hb
    exact ⟨d, k1, k2, k3, fun ht => ha h0 ht ▸ k4 ht⟩

/-- The event `Mid` for a given first walk. -/
theorem ana_mid₁ (G : Geo Φ) (B₀ : Based Φ.p Φ.L A Φ.a Φ.J₀) (B₁ : Based Φ.p Φ.L A Φ.b Φ.J₁) {y : Curve} (hy : Φ.i = false → y.Simple) :
    Ana {c | Φ.Mid y c} := by
  have h := (ana_mid₂ G B₀ B₁).preimage (f := fun c : Curve => (y, c)) (measurable_const.prodMk measurable_id)
  exact (congrArg Ana (Set.ext fun c => (and_iff_right hy : _ ↔ Φ.Mid y c))).mp h

end IGBlueprint.Lib.N11_4Sgs

end
