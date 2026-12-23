import IGBlueprint.Lib.N11_4WlkDefs
import IGBlueprint.Lib.S2_N11_4FrJoinDep
import IGBlueprint.Lib.S2_N11_4ProtectedStroke

/-!
# Node 11.4, the departure of a walk: the junction and the chord of a walk

`Fit` holds for every junction with `OK` and for `twin J s`; the chord of a walk is a `Chd` of the twin; and what
`DepartureDesign` asks at the shape `walk s` is what it asks at the shape `redraw` for the twin.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Complex

namespace IGBlueprint
namespace Lib.N11_4Wlk

open IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4R IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Fre
  IGBlueprint.Lib.N11_4Rdg

variable {J : Junction} {s : Side}

theorem fit_of_ok (hJ : J.OK) : Fit J :=
  ⟨hJ.pos, hJ.models.midBox J.i, hJ.models.midInner J.i, (hJ.valid.1 J.i).2.1, 8, le_rfl, (hJ.models.midThrough J.i).1⟩

theorem twin_fit (hJ : J.OK) (hs : J.allows (.walk s)) : Fit (twin J s) :=
  ⟨hJ.pos, hJ.models.edgeBox J.h s hs, hJ.models.edgeInner J.h s hs, (hJ.valid.2.1 J.h s hs).2.1, 12, by norm_num,
    hJ.models.edgeThrough J.h s hs⟩

theorem const_value (e : End) (x : ℝ) : e.wallValue (Wall.constant x) = x := by
  cases e
  · rfl
  · show (Wall.constant x).top = x
    have h : IsEmpty (Wall.constant x).Idx := inferInstanceAs (IsEmpty (Fin 0))
    exact (congrArg (x + ·) (Fintype.sum_empty _)).trans (add_zero x)

theorem twin_wall (J : Junction) (s : Side) : (twin J s).e.wallValue ((twin J s).p.wall s) = 0 := by
  cases s <;> exact const_value _ 0

theorem twin_shield (J : Junction) (s : Side) : (twin J s).e.wallValue ((twin J s).p.wall s.opp) ≠ 0 := by
  have h : (twin J s).e.wallValue ((twin J s).p.wall s.opp) = 1 := by cases s <;> exact const_value _ 1
  rw [h]
  exact one_ne_zero

theorem twin_value {t : Side} (h : (twin J s).e.wallValue ((twin J s).p.wall t) ≠ 0) : t = s.opp := by
  cases s <;> cases t <;> first | rfl | exact absurd (twin_wall J _) h

theorem twin_height (J : Junction) (s : Side) (x : DepChord) :
    (twinChord J x).height (twin J s) .redraw = x.height J (.walk s) := by
  show J.deep x.D + ((0 : ℕ) : ℝ) * J.L = x.D + ((max J.a J.b : ℕ) : ℝ) * J.L
  rw [Nat.cast_zero, zero_mul, add_zero]
  rfl

theorem twin_zoomed (J : Junction) (s : Side) (x : DepChord) :
    (twinChord J x).zoomed (twin J s) .redraw = x.zoomed J (.walk s) := by
  unfold DepChord.zoomed
  rw [twin_height]
  rfl

theorem twin_key (J : Junction) (s : Side) (x : DepChord) : (twinChord J x).key (twin J s) = x.key J := by
  have h : (twin J s).deep (J.deep x.D) = J.deep x.D := by
    show J.deep x.D + ((max 0 0 : ℕ) : ℝ) * J.L = _
    rw [max_self, Nat.cast_zero, zero_mul, add_zero]
  show ((fun t => (twin J s).nearArc ((twin J s).deep (J.deep x.D)) (x.c t)), (default : Curve)) = _
  rw [h]
  rfl

theorem twin_depShift (J : Junction) (s : Side) (x : DepChord) :
    depShift (twin J s) .redraw (twinChord J x) = depShift J (.walk s) x := by
  ext q
  show dilation (Real.exp (-(J.e.sign * (twinChord J x).height (twin J s) .redraw))) q =
    dilation (Real.exp (-(J.e.sign * x.height J (.walk s)))) q
  rw [twin_height]

theorem twin_depCut (J : Junction) (s : Side) (x : DepChord) :
    depCut (twin J s) .redraw (twinChord J x) = depCut J (.walk s) x := by
  unfold depCut
  rw [twin_depShift]
  rfl

theorem twin_depFlank (J : Junction) (s t : Side) (x : DepChord) :
    depFlank (twin J s) .redraw (twinChord J x) t = depFlank J (.walk s) x t := by
  unfold depFlank
  rw [twin_depShift]
  rfl

/-- The near part of a flank is in the coordinates of the box already. -/
theorem twin_shift (J : Junction) (s : Side) (q : Sph) : shiftH (twin J s) q = q := by
  show dilation (Real.exp (J.e.sign * ((((max 0 0 : ℕ) : ℝ) - ((0 : ℕ) : ℝ)) * J.L))) q = q
  rw [max_self, sub_self, zero_mul, mul_zero, Real.exp_zero]
  induction q using OnePoint.rec with
  | infty => rfl
  | coe z => show pt (((1 : ℝ) : ℂ) * z) = pt z; rw [Complex.ofReal_one, one_mul]

/-- The chord of a walk is a chord of the twin. -/
theorem twin_chd {x : DepChord} {r : Side → ℝ} {N₀ : ℕ} {B₀ : ℝ} (ok : x.OK J (.walk s) r N₀ B₀) :
    Chd (twin J s) (twinChord J x) r N₀ B₀ := by
  have e := twin_zoomed J s x
  refine ⟨e ▸ ok.good, e ▸ ok.bounded, e ▸ ok.launch, e ▸ ok.goal, fun t ht => ?_, ok.region, ok.banks, ?_, ?_, ?_⟩
  · have h0 := ok.flanks t
    rw [twin_value ht, show J.flank (.walk s) s.opp = some J.midPiece by cases s <;> simp [Junction.flank, Side.opp]] at h0
    rw [twin_value ht]
    have u1 := h0.1.1
    exact N11_4ProtectedStroke.zoom_cancel_neg J.e (x.D + J.midPiece.off) (x.c s.opp) ▸
      N6_5.halfChord_map_dilation u1 (Real.exp_pos _)
  · rw [e]; exact ok.meets
  · rw [e]; exact ok.readings
  · rw [e]; exact ok.clean

/-- What `DepartureDesign` asks at the shape `redraw`, for a set of chords. -/
def DesignOn (J : Junction) (r : Side → ℝ) (X : DepChord → Prop) : Prop :=
    ∃ (N : ℕ) (B δ H : ℝ), 0 < B ∧ 0 < δ ∧ 0 < H ∧
      ∃ (alt : Key → ChordData) (core : Key → SphereMap) (gate : Key → Fin 1 → Gate),
        Measurable alt ∧
        ∀ x : DepChord, X x →
          let k := x.key J
          let Q := altPart alt core gate k
          (Partition.validW Q N B δ ∧
            (alt k).launch = (J.box .redraw).F.point ∧
            (J.box .redraw).F.changes (alt k) r δ ∧
            (∀ c, (J.box .redraw).F.front c → (alt k).launch = c.start →
              (J.box .redraw).F.small.beyond (alt k) (fun _ => 0) δ c) ∧
            (∃ E : Comparison 1, Comparison.validW E N B δ ∧ E.bands H ∧
              E.before.d = (alt k).reverse ∧ E.alt.d = (J.box .redraw).F.fixed ∧
              E.shieldsAll (J.box .redraw).F.rear) ∧
            (∀ i, |level ((alt k).f (gate k i rCenter))| ≤ H)) ∧
          (∃ K : Set Sph, IsClosed K ∧ halfᶜ ⊆ K ∧ IsComp Kᶜ (alt k).region ∧ (alt k).f pole ∈ K ∧
            (∃ q ∈ fitDom Q, (alt k).f q ∈ (x.zoomed J .redraw).region) ∧
            (∀ q ∈ fitDom Q, (alt k).f q ∉ closure (depCut J .redraw x \ K)) ∧
            (∀ q ∈ fitDom Q, (alt k).f q ∈ K →
              (alt k).f q ∈ depCut J .redraw x ∧ IsPreconnected (K \ {(alt k).f q}))) ∧
          (∀ s : Side, ∀ y ∈ s.ray, realPt y ∈ fitDom Q →
            (alt k).f (realPt y) ∈ J.e.near (-(20 * J.L)) ∧
            (alt k).f (realPt y) ∉ depFlank J .redraw x s.opp ∧
            (alt k).f (realPt y) ≠ (x.zoomed J .redraw).launch ∧
            (alt k).f (realPt y) ≠ (x.zoomed J .redraw).goal ∧
            (alt k).w.cum s |y| = r s) ∧
          (pole ∉ closure Q.common ∧ ∃ i, Q.inCap i pole ∧
            ∃ S : Set Sph, IsPreconnected S ∧ S ⊆ closure half ∧ pole ∈ S ∧
              (∃ u ∈ S, (x.zoomed J .redraw).f u = (alt k).f (gate k i (1 + rCenter))) ∧
              Disjoint ((x.zoomed J .redraw).f '' S) ((alt k).f '' (gate k i '' transverse))) ∧
          (∀ c : Curve, c.Simple → c.start = pt 0 → c.trace ⊆ closure half →
            ((J.box .redraw).F.front (c.map (alt k).f) →
              c.trace ⊆ closure Q.common ∧ Disjoint c.trace Q.excluded) ∧
            ((J.box .redraw).F.front (c.map (x.zoomed J .redraw).f) →
              (∃ c' : Curve, c'.Simple ∧ c'.start = pt 0 ∧ c'.trace ⊆ closure half ∧
                c'.map (alt k).f = c.map (x.zoomed J .redraw).f ∧
                (x.zoomed J .redraw).f '' c.trace ⊆ (alt k).f '' c'.trace) ∧
              ∀ u ∈ c.trace, ∀ v ∈ closure half,
                (x.zoomed J .redraw).f v = (x.zoomed J .redraw).f u → v = u))

/-- **The design of a walk from the design of its twin.** -/
theorem design_of_twin {r : Side → ℝ} {N₀ : ℕ} {B₀ : ℝ}
    (h : DesignOn (twin J s) r fun x => ∃ y : DepChord, y.OK J (.walk s) r N₀ B₀ ∧ x = twinChord J y) :
    DesignAt J (.walk s) r N₀ B₀ := by
  obtain ⟨N, B, δ, H, hB, hδ, hH, alt, core, gate, hm, h⟩ := h
  refine ⟨N, B, δ, H, hB, hδ, hH, alt, core, gate, hm, fun x ok => ?_⟩
  have h1 := h _ ⟨x, ok, rfl⟩
  rw [twin_key, twin_zoomed, twin_depCut] at h1
  simp only [twin_depFlank] at h1
  obtain ⟨⟨a1, a2, a3, a4, a5, a6⟩, b, c, d, e⟩ := h1
  exact ⟨⟨a1, a2, a3, a4, a5, fun k => absurd k (by simp), a6⟩, b, c, d, e⟩

/-- The design of a redrawn chord in the same words. -/
theorem design_redraw {r : Side → ℝ} {N₀ : ℕ} {B₀ : ℝ} (h : DesignOn J r fun x => x.OK J .redraw r N₀ B₀) :
    DesignAt J .redraw r N₀ B₀ := by
  obtain ⟨N, B, δ, H, hB, hδ, hH, alt, core, gate, hm, h⟩ := h
  refine ⟨N, B, δ, H, hB, hδ, hH, alt, core, gate, hm, fun x ok => ?_⟩
  obtain ⟨⟨a1, a2, a3, a4, a5, a6⟩, b, c, d, e⟩ := h _ ok
  exact ⟨⟨a1, a2, a3, a4, a5, fun k => absurd k (by simp), a6⟩, b, c, d, e⟩

end Lib.N11_4Wlk
end IGBlueprint
