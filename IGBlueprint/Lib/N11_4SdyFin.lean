import IGBlueprint.Lib.N11_4SdyCut
import IGBlueprint.Lib.N36_3NullAnalytic

/-!
# Node 11.4: `StayStep`

`ana_mid`: the event `Mid` is analytic at an end without a box. `stayStep`: `N11_4Sda.StayStep`, for both walks.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory

namespace IGBlueprint.Lib.N11_4Sdy

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rdd2
open IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sdj

/-- An analytic set is null measurable. -/
theorem ana_null' {Y : Type} [MeasurableSpace Y] [StandardBorelSpace Y] {S : Set Y} (h : Ana S) (μ : Measure Y) [IsFiniteMeasure μ] :
    NullMeasurableSet S μ := by
  let _ := upgradeStandardBorel Y
  exact N36_3.nullMeasurableSet_of_analytic μ h.analyticSet

/-- The times of a beginning on the wall or on a fixed curve. -/
def Cuts (Z : Region) (R : Set Sph) (fl tw : Prop) (C : Curve) : Set (Curve × (ℝ × ℝ)) :=
  {z | (z.1, z.2.1) ∈ Off Z} ∩ ({z | fl → (z.1.part 0 z.2.1).trace ⊆ R} ∩
    {z | tw → z.2.2 ∈ unitInterval ∧ C.part 0 z.2.2 = z.1.part 0 z.2.1})

theorem meas_cut₁ : Measurable fun z : Curve × (ℝ × ℝ) => (z.1, z.2.1) := measurable_fst.prodMk (measurable_fst.comp measurable_snd)

theorem meas_part₀ {X : Type} [MeasurableSpace X] {f : X → Curve} {t : X → ℝ} (hf : Measurable f) (ht : Measurable t) :
    Measurable fun x => (f x).part 0 (t x) :=
  CurveMeas.measurable_part.comp (hf.prodMk (measurable_const.prodMk ht))

theorem meas_wallCut {R : Set Sph} (hR : IsClosed R) (fl : Prop) :
    MeasurableSet {z : Curve × (ℝ × ℝ) | fl → (z.1.part 0 z.2.1).trace ⊆ R} := by
  have g : Measurable fun z : Curve × (ℝ × ℝ) => z.1.part 0 z.2.1 := meas_part₀ measurable_fst (measurable_fst.comp measurable_snd)
  exact measurableSet_imp fl (measurableSet_preimage g (measurableSet_trace_sub hR))

theorem meas_sameCut (tw : Prop) (C : Curve) :
    MeasurableSet {z : Curve × (ℝ × ℝ) | tw → z.2.2 ∈ unitInterval ∧ C.part 0 z.2.2 = z.1.part 0 z.2.1} := by
  have g1 : Measurable fun z : Curve × (ℝ × ℝ) => z.1.part 0 z.2.1 := meas_part₀ measurable_fst (measurable_fst.comp measurable_snd)
  have g2 : Measurable fun z : Curve × (ℝ × ℝ) => C.part 0 z.2.2 := meas_part₀ measurable_const (measurable_snd.comp measurable_snd)
  have g3 : Measurable fun z : Curve × (ℝ × ℝ) => z.2.2 := measurable_snd.comp measurable_snd
  have h2 : MeasurableSet ((fun z : Curve × (ℝ × ℝ) => z.2.2) ⁻¹' unitInterval) := measurableSet_preimage g3 measurableSet_Icc
  exact measurableSet_imp tw (h2.inter (measurableSet_curve_eq g2 g1))

theorem meas_cuts {Z : Region} (hZ : IsOpen Z) {R : Set Sph} (hR : IsClosed R) (fl tw : Prop) (C : Curve) :
    MeasurableSet (Cuts Z R fl tw C) :=
  (measurableSet_preimage meas_cut₁ (meas_off hZ)).inter ((meas_wallCut hR fl).inter (meas_sameCut tw C))

theorem mem_cuts {Z : Region} {R : Set Sph} {fl tw : Prop} {C a : Curve} {t t' : ℝ} : (a, (t, t')) ∈ Cuts Z R fl tw C ↔
    (a, t) ∈ Off Z ∧ (fl → (a.part 0 t).trace ⊆ R) ∧ (tw → t' ∈ unitInterval ∧ C.part 0 t' = a.part 0 t) := Iff.rfl

/-- A beginning on the wall or on a fixed curve, after which the curve avoids an open set. -/
theorem ana_begin {Z : Region} (hZ : IsOpen Z) {R : Set Sph} (hR : IsClosed R) (fl tw : Prop) (C : Curve) :
    Ana {a : Curve | ∃ d, d.Prefix a ∧ Disjoint (a.after d).trace Z ∧ (fl → d.trace ⊆ R) ∧ (tw → d.Prefix C)} := by
  have h := (meas_cuts hZ hR fl tw C).ana.proj
  refine (congrArg Ana (Set.ext fun a => ?_)).mpr h
  constructor
  · rintro ⟨d, ⟨t, ht, e⟩, h1, h2, h3⟩
    rw [← e] at h1 h2 h3
    by_cases h : tw
    · obtain ⟨t', ht', e'⟩ := h3 h
      exact ⟨(t, t'), mem_cuts.2 ⟨mem_off.2 ⟨ht, h1⟩, h2, fun _ => ⟨ht', e'⟩⟩⟩
    · exact ⟨(t, 0), mem_cuts.2 ⟨mem_off.2 ⟨ht, h1⟩, h2, fun h' => absurd h' h⟩⟩
  · rintro ⟨⟨t, t'⟩, h0⟩
    obtain ⟨h1, h2, h3⟩ := mem_cuts.1 h0
    obtain ⟨h4, h5⟩ := mem_off.1 h1
    exact ⟨a.part 0 t, ⟨t, h4, rfl⟩, h5, h2, fun h => ⟨t', (h3 h).1, (h3 h).2⟩⟩

variable {A : Scheme} {Φ : Strand A}

/-- **The event `Mid` is analytic.** -/
theorem ana_mid (P : Place Φ) (hb : ¬N11_4Sde.Boxed Φ.i Φ.b Φ.u) (y : Curve) : Ana {c | Φ.Mid y c} := by
  have G := P.geo
  have mp := meas_path G
  have ma := meas_arc G
  have mz := N11_4ProtectedStroke.meas_zoom Φ.a (Φ.h Φ.a)
  have d1 : MeasurableSet {c | (Φ.path c).finish ∈ Φ.W Φ.a} := mp (meas_finish (G.W_closed _))
  have d2 : MeasurableSet {c | N11_4Sde.Boxed Φ.i Φ.a Φ.u → Φ.F₀.F.front (zoomEnd Φ.a (Φ.h Φ.a) (Φ.path c))} := by
    by_cases h : N11_4Sde.Boxed Φ.i Φ.a Φ.u
    · obtain ⟨ok, he, hL, hp, hl, -⟩ := P.at₀
      have hw' : Φ.J₀.e.wallValue (Φ.J₀.p.wall Φ.s) ≠ 0 := by rw [hp, he]; exact (act_box h).2
      have mF : MeasurableSet {c : Curve | Φ.F₀.F.front c} :=
        (N11_4Protected.front_arcsR (ok.models.edgeBox Φ.J₀.h Φ.s hw').valid).meas
      exact measurableSet_imp _ ((mz.comp mp) mF)
    · simp [h]
  have d3 : MeasurableSet {c | Flat Φ.i Φ.a Φ.u → (Φ.path c).trace ⊆ closure Φ.s.physicalRay} :=
    measurableSet_imp _ (mp (measurableSet_trace_sub isClosed_closure))
  have d4 : MeasurableSet {c | Twin Φ.i Φ.a Φ.u → Φ.path c = Φ.path (Φ.a.outward y)} :=
    measurableSet_imp _ (measurableSet_curve_eq mp measurable_const)
  have m1 : MeasurableSet {c | (Φ.arc c).Simple} := ma N4_5I.measurableSet_simple
  have m2 : MeasurableSet {c | (Φ.arc c).finish ∈ Φ.V Φ.b} := ma (meas_finish (G.V_closed _))
  have m3 : MeasurableSet {c | N11_4Sde.Boxed Φ.i Φ.a Φ.u →
      startIn Φ.F₀.K Φ.a (20 * Φ.L) (15 * Φ.L)
        ((zoomEnd Φ.a (Φ.h Φ.a) (Φ.cross c)).join (zoomEnd Φ.a (Φ.h Φ.a) (Φ.arc c))) ∧
      Disjoint (zoomEnd Φ.a (Φ.h Φ.a) (Φ.arc c)).trace
        (interior (Φ.F₀.F.box.F '' {z ∈ EndBox.frame | z.re ≤ 3/2 ∧ |z.im| ≤ 2}))} := by
    by_cases h : N11_4Sde.Boxed Φ.i Φ.a Φ.u
    · obtain ⟨ok, he, hL, hp, hl, -⟩ := P.at₀
      have hw' : Φ.J₀.e.wallValue (Φ.J₀.p.wall Φ.s) ≠ 0 := by rw [hp, he]; exact (act_box h).2
      have kc : IsClosed (Curve.ofRaw ⁻¹' Φ.F₀.K) := box_closed ok (κ := .walk Φ.s) hw'
      refine measurableSet_imp _ (MeasurableSet.inter ?_ ?_)
      · exact (CurveMeas.measurable_join.comp ((mz.comp (meas_cross G)).prodMk (mz.comp ma))) (measurableSet_startIn kc _ _ _)
      · have h1 := (mz.comp ma) (measurableSet_trace_sub (isOpen_interior
          (s := Φ.F₀.F.box.F '' {z ∈ EndBox.frame | z.re ≤ 3/2 ∧ |z.im| ≤ 2})).isClosed_compl)
        exact (congrArg MeasurableSet (Set.ext fun c => (subset_compl_iff_disjoint_right (s := (zoomEnd Φ.a (Φ.h Φ.a) (Φ.arc c)).trace)).symm)).mpr h1
    · simp [h]
  have a0 : Ana {c | ¬N11_4Sde.Boxed Φ.i Φ.a Φ.u → ∃ d, d.Prefix (Φ.arc c) ∧
      Disjoint ((Φ.arc c).after d).trace (Φ.a.near (Φ.h Φ.a - 40 * Φ.L)) ∧ (Flat Φ.i Φ.a Φ.u → d.trace ⊆ closure Φ.s.physicalRay) ∧
      (Twin Φ.i Φ.a Φ.u → d.Prefix ((Φ.a.outward y).after (Φ.path (Φ.a.outward y))))} :=
    Ana.imp _ ((ana_begin (N12_2Fin.near_open _ _) isClosed_closure _ _ _).preimage ma)
  have a1 : Ana {c | ¬N11_4Sde.Boxed Φ.i Φ.b Φ.u → ∃ d, d.Prefix (Φ.arc c).rev ∧
      Disjoint ((Φ.arc c).rev.after d).trace (Φ.b.near (Φ.h Φ.b - 40 * Φ.L)) ∧ (Flat Φ.i Φ.b Φ.u → d.trace ⊆ closure Φ.s.physicalRay) ∧
      (Twin Φ.i Φ.b Φ.u → d.Prefix ((Φ.b.outward y).after (N14_1.cutToRead Φ.b (Φ.V Φ.b) y)))} :=
    Ana.imp _ ((ana_begin (N12_2Fin.near_open _ _) isClosed_closure _ _ _).preimage (meas_rev.comp ma))
  have h := ((d1.inter (d2.inter (d3.inter (d4.inter (m1.inter (m2.inter m3)))))).ana).inter (a0.inter a1)
  refine (congrArg Ana (Set.ext fun c => ?_)).mp h
  constructor
  · rintro ⟨⟨h1, h2, h3, h4, h5, h6, h7⟩, h8, h9⟩
    exact ⟨⟨h1, h2, h3, h4⟩, h5, h6, h7, h8, fun h => absurd h hb, h9⟩
  · intro h
    exact ⟨⟨h.dep.hit, h.dep.boxed, h.dep.flat, h.dep.twin, h.simple, h.hit, h.boxed₀⟩, h.free₀, h.free₁⟩

theorem run_fin (x y : Curve) : IsFiniteMeasure (Φ.run x y) := by
  have : IsProbabilityMeasure (Φ.p.sideKernel Φ.k Φ.s x) := N7_4Fin.sidek_prob x
  unfold Strand.run
  split_ifs <;> infer_instance

/-- **`StayStep` holds**, for both walks. -/
theorem stayStep (i : Bool) (k : ℝ) (p : Profile) (hk : ordinary k) (hp : p.valid) (hw : p.one = none) : N11_4Sda.StayStep i k p := by
  refine Eventually.of_forall fun L A hA J₀ J₁ B₀ B₁ s hb => ?_
  have hv : ∀ e, (A e).valid p e L := hA.1.1.redraw.1
  have sh : ∀ {e : End} {J : Junction}, Strand.Based p L A e J → ∃ M, e.wallValue (p.wall s) ≠ 0 → Short J s M := fun {e J} B => by
    by_cases h : e.wallValue (p.wall s) = 0
    · exact ⟨0, fun h' => absurd h h'⟩
    · obtain ⟨M, hM⟩ := shortStep J B.ok s (by rw [B.at_, B.prof]; exact h)
      exact ⟨M, fun _ => hM⟩
  obtain ⟨M₀, m₀⟩ := sh B₀
  obtain ⟨M₁, m₁⟩ := sh B₁
  refine ⟨80 * L + |M₀| + |M₁|, fun C D D₀ D₁ => ?_⟩
  intro Φ ok x hx
  have P : Place Φ := place_of (Φ := Φ) hv B₀ B₁ m₀ m₁ le_rfl ok
  have G := P.geo
  have L0 : 0 < L := G.pos
  have hd : ∀ e, Φ.p.clearEnds (Φ.h e - 40 * Φ.L) := fun e => clear_mono ok.clear (sub_le_sub_right
    ((le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) L0.le)).trans (le_max_left _ _)) _)
  filter_upwards [ae_walk wallStep hk hp hw G hd hx.1, ae_stay (Φ := Φ) hk hp hw hx.1 (hd Φ.b)] with y ⟨hy, h1⟩ h2
  have := run_fin (Φ := Φ) x y
  refine ⟨(meas_pieces G).aemeasurable, ana_null' (ana_mid P hb y) _, ?_⟩
  filter_upwards [h1, h2] with c ⟨h3, h4, _⟩ h5 M
  exact stay_tail G hb hy h3 h4 h5 M

end IGBlueprint.Lib.N11_4Sdy

end
