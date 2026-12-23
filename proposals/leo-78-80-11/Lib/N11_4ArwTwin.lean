import IGBlueprint.Lib.N11_4ArwDefs
import IGBlueprint.Lib.N11_4WlkTwin
import IGBlueprint.Lib.N11_4ArvRoot

/-!
# Node 11.4, the arrival of a walk: the junction and the chord of a walk

`Arcs` holds for every junction with `OK` and for `twin J s`; an arrival chord of a walk is a `ChdA` of the twin; and what `DesignAtW`
asks at the shape `walk s` is what it asks at the shape `redraw` for the twin.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Complex

namespace IGBlueprint
namespace Lib.N11_4Arw

open IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4R IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Fre IGBlueprint.Lib.N11_4Arv
open IGBlueprint.Lib.N11_4Wlk (Fit twin twin_value)

variable {J : Junction} {s : Side} {r : Side → ℝ} {N₀ : ℕ} {B₀ : ℝ}

/-- The arrival chord of a walk, with its base height moved to the height of the shields. -/
def twinArr (J : Junction) (x : ArrChord) : ArrChord := ⟨J.deep x.D, x.d, x.c, x.P⟩

theorem arcs_of_ok (hJ : J.OK) : Arcs J := by
  obtain ⟨h1, h2⟩ := hJ.central.midCompact J.i
  refine ⟨h1, fun c hc => ?_, fun c hc _ t _ => ?_⟩
  · obtain ⟨a1, -, a3, -, a5, a6⟩ := h2 c hc
    exact ⟨a1, a3, a5, a6⟩
  · exact disjoint_left.2 fun p hp hr => ray_line hr ((h2 c hc).2.1 hp)

theorem twin_arcs (hJ : J.OK) (hs : J.allows (.walk s)) : Arcs (twin J s) := by
  obtain ⟨h1, h2⟩ := hJ.central.edgeCompact J.h s hs
  have hB := (hJ.valid.2.1 J.h s hs).1
  refine ⟨h1, fun c hc => ?_, fun c hc hv t ht => ?_⟩
  · obtain ⟨a1, -, a3, a5, a6⟩ := h2 c hc
    exact ⟨a1, a3, a5, a6⟩
  · obtain ⟨-, hw, -⟩ := h2 c hc
    have hst : c.start ∈ half := by
      obtain ⟨z, hz, e⟩ := hv
      exact hB.2.2 ⟨z, hz.1, e⟩
    unfold WallShape at hw
    split_ifs at hw with h
    · exact absurd hst (ray_line (hw (mem_image_of_mem _ ⟨le_rfl, zero_le_one⟩)))
    · rw [twin_value ht]
      exact hw.1

theorem chdA_of_ok {x : ArrChord} (ok : x.OK J .redraw r N₀ B₀) : ChdA J x r N₀ B₀ := by
  refine ⟨ok.good, ok.bounded, ok.tip, ok.launch, ok.goal, ok.central, ok.crossing, ok.first, fun t ht => ?_, ok.region, ok.banks,
    ok.meets, ok.readings, ok.clean, ok.path_simple, ok.path_base, ok.tip_off, ok.far_off, ok.center⟩
  have h0 := ok.flanks t
  rw [show J.flank .redraw t = some (J.edgePiece t) by simp [Junction.flank, ht]] at h0
  exact N11_4ProtectedStroke.zoom_cancel_neg J.e (x.D + (J.edgePiece t).off) (x.c t) ▸
    N6_5.halfChord_map_dilation h0.1.1 (Real.exp_pos _)

theorem twin_height (J : Junction) (s : Side) (x : ArrChord) :
    (twinArr J x).height (twin J s) .redraw = x.height J (.walk s) := by
  show J.deep x.D + ((0 : ℕ) : ℝ) * J.L = x.D + ((max J.a J.b : ℕ) : ℝ) * J.L
  rw [Nat.cast_zero, zero_mul, add_zero]
  rfl

theorem twin_zoomed (J : Junction) (s : Side) (x : ArrChord) :
    (twinArr J x).zoomed (twin J s) .redraw = x.zoomed J (.walk s) := by
  unfold ArrChord.zoomed
  rw [twin_height]
  rfl

theorem twin_back (J : Junction) (s : Side) (x : ArrChord) :
    (twinArr J x).back (twin J s) .redraw = x.back J (.walk s) := by
  unfold ArrChord.back
  rw [twin_height]
  rfl

theorem twin_key (J : Junction) (s : Side) (x : ArrChord) :
    (twinArr J x).key (twin J s) .redraw = x.key J (.walk s) := by
  have h : (twin J s).deep (J.deep x.D) = J.deep x.D := by
    show J.deep x.D + ((max 0 0 : ℕ) : ℝ) * J.L = _
    rw [max_self, Nat.cast_zero, zero_mul, add_zero]
  show ((fun t => (twin J s).nearArc ((twin J s).deep (J.deep x.D)) (x.c t)),
    (twin J s).nearSlit ((twinArr J x).height (twin J s) .redraw) x.P) = _
  rw [h, twin_height]
  rfl

theorem twin_arrShift (J : Junction) (s : Side) (x : ArrChord) :
    arrShift (twin J s) .redraw (twinArr J x) = arrShift J (.walk s) x := by
  ext q
  show dilation (Real.exp (-(J.e.sign * (twinArr J x).height (twin J s) .redraw))) q =
    dilation (Real.exp (-(J.e.sign * x.height J (.walk s)))) q
  rw [twin_height]

theorem twin_arrCut (J : Junction) (s : Side) (x : ArrChord) :
    arrCut (twin J s) .redraw (twinArr J x) = arrCut J (.walk s) x := by
  unfold arrCut
  rw [twin_arrShift]
  rfl

theorem twin_arrPath (J : Junction) (s : Side) (x : ArrChord) :
    arrPath (twin J s) .redraw (twinArr J x) = arrPath J (.walk s) x := by
  unfold arrPath
  rw [twin_arrShift]
  rfl

theorem twin_arrFlank (J : Junction) (s t : Side) (x : ArrChord) :
    arrFlank (twin J s) .redraw (twinArr J x) t = arrFlank J (.walk s) x t := by
  unfold arrFlank
  rw [twin_arrShift]
  rfl

/-- The arrival chord of a walk is a chord of the twin. -/
theorem twin_chdA {x : ArrChord} (ok : x.OK J (.walk s) r N₀ B₀) : ChdA (twin J s) (twinArr J x) r N₀ B₀ := by
  have e := twin_zoomed J s x
  have e' := twin_back J s x
  refine ⟨e ▸ ok.good, e ▸ ok.bounded, ok.tip, ?_, e ▸ ok.goal, ?_, ?_, ?_, fun t ht => ?_, ok.region, ok.banks, ?_, ?_, ?_,
    ok.path_simple, ok.path_base, ok.tip_off, ok.far_off, ?_⟩
  · rw [e]; exact ok.launch
  · rw [e']; exact ok.central
  · rw [e']; exact ok.crossing
  · rw [e']; exact ok.first
  · have h0 := ok.flanks t
    rw [twin_value ht, show J.flank (.walk s) s.opp = some J.midPiece by cases s <;> simp [Junction.flank, Side.opp]] at h0
    rw [twin_value ht]
    exact N11_4ProtectedStroke.zoom_cancel_neg J.e (x.D + J.midPiece.off) (x.c s.opp) ▸
      N6_5.halfChord_map_dilation h0.1.1 (Real.exp_pos _)
  · rw [e]; exact ok.meets
  · rw [e]; exact ok.readings
  · rw [e]; exact ok.clean
  · rw [e']; exact ok.center

/-- The design of one chord of a walk from that of its twin. -/
theorem designW_of_twin {N : ℕ} {B δ H : ℝ} {Q : Partition 2} {x : ArrChord}
    (D : DesignW (twin J s) .redraw r N B δ H Q (twinArr J x)) : DesignW J (.walk s) r N B δ H Q x := by
  obtain ⟨d1, d2, d3, d4, d5, d6, -, d8, d9, d10, d11, d12, d13, d14, d15, d16⟩ := D
  rw [twin_zoomed] at d9
  rw [twin_zoomed, twin_arrCut] at d10
  rw [twin_zoomed] at d11
  rw [twin_zoomed, twin_arrPath] at d12
  simp only [twin_arrFlank] at d12
  rw [twin_zoomed] at d16
  exact ⟨d1, d2, d3, d4, d5, d6, fun k => absurd k (by simp), d8, d9, d10, d11, d12, d13, d14, d15, d16⟩

/-- **The design of a walk from the design of its twin.** -/
theorem designOn_walk (h : DesignOnW (twin J s) .redraw r fun x => ∃ y : ArrChord, y.OK J (.walk s) r N₀ B₀ ∧ x = twinArr J y) :
    DesignOnW J (.walk s) r fun x => x.OK J (.walk s) r N₀ B₀ := by
  obtain ⟨N, B, δ, H, hB, hδ, hH, alt, core, gate, hm, h⟩ := h
  refine ⟨N, B, δ, H, hB, hδ, hH, alt, core, gate, hm, fun x ok => ?_⟩
  have h1 := h _ ⟨x, ok, rfl⟩
  rw [twin_key] at h1
  exact designW_of_twin h1

end Lib.N11_4Arw
end IGBlueprint
