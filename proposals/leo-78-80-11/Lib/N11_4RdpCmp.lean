import IGBlueprint.Lib.N11_4RdpDes
import IGBlueprint.Lib.N11_4RdpLaw
import IGBlueprint.Lib.S2_N11_4Protected
import IGBlueprint.Lib.N11_4CrlCore
import IGBlueprint.Lib.N11_3Rmu

/-!
# Node 11.4, `DepPart`: the comparison at the bottom box with a lower bound for the crossing

`compare`: the comparison of 11.3 for the redrawn chord, with named alternative chord, and with the lower bound for the crossing of its
fronts. At an end with an active wall the room is `RearStep`; at an end without one `redraw` is `free` and the room is that of the free chord
in the longer tube.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N11_4Rdp

open IGBlueprint IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Ext IGBlueprint.Lib.N11_3Rmu IGBlueprint.Lib.N11_4Protected
open IGBlueprint.Lib.N14_1FinTrcRom (beyondU)

/-- At an end without active walls the redrawn chord is a chord between the walls. -/
theorem ok_free {J : Junction} (h0 : ∀ s, J.e.wallValue (J.p.wall s) = 0) {x : DepChord} {r : Side → ℝ} {N₀ : ℕ} {B₀ : ℝ}
    (h : x.OK J .redraw r N₀ B₀) : x.OK J .free r N₀ B₀ := by
  have e : ∀ t, J.flank .redraw t = J.flank .free t := fun t => by
    show (if J.e.wallValue (J.p.wall t) ≠ 0 then some (J.edgePiece t) else none) = none
    rw [ite_eq_right (not_not.2 (h0 t))]
  exact ⟨h.good, h.bounded, h.launch, h.goal, fun t => (e t) ▸ h.flanks t, h.region, h.banks, h.meets, h.readings, h.clean⟩

/-- A narrower outer tube has fewer fronts. -/
theorem frontLaw_narrow {F : BoxData} {X : Tube} {N N' : ℕ} {H : ℝ} (hF : F.valid N' H) (hX : Narrower F X N) (k : ℝ) (d : ChordData) :
    frontLaw (narrowBox F X) k d ≤ frontLaw F k d :=
  Measure.map_mono (f := F.box.toW) (Measure.restrict_mono (fun _ hc => front_narrow hX hc) le_rfl) (meas_toW' hF)

theorem compare (hRear : RearStep) {J : Junction} (hJ : J.OK) (hL : 64 ≤ J.L) (hU : ∃ c, Uses (J.A.mid J.i) J.e c)
    (hsite : (∃ s, J.e.wallValue (J.p.wall s) ≠ 0) → R11w.Rom.Site J .redraw) {k : ℝ} (hk : ordinary k) {r : Side → ℝ}
    (hr : ∀ s, -2 < r s) (N₀ : ℕ) (B₀ : ℝ) :
    ∃ (N : ℕ) (B δ H c : ℝ), 0 < B ∧ 0 < δ ∧ 0 < H ∧ 0 < c ∧ N11_4R.boxValid (J.box .redraw).F N H ∧
      ∃ (alt : Key → ChordData) (place : Key → Fin 1 → ℂ → Sph), Measurable alt ∧
        ∀ x : DepChord, x.OK J .redraw r N₀ B₀ →
          ∃ A : Comparison 1, departureW (J.box .redraw).F A r N B δ H ∧
            A.before.d = x.zoomed J .redraw ∧ A.alt.d = alt (x.key J) ∧
            A.alt.d.launch = (J.box .redraw).F.point ∧ A.alt.d.good ∧
            (∀ i, EqOn (A.before.place i) (place (x.key J) i) withRails) ∧
            ENNReal.ofReal c • (J.box .redraw).F.base k ≤ (frontLaw (J.box .redraw).F k A.alt.d).map (J.box .redraw).F.box.crossing := by
  by_cases h0 : ∃ s, J.e.wallValue (J.p.wall s) ≠ 0
  · obtain ⟨N, B, δ, H, hB, hδ, hH, hv, alt, place, ma, hx⟩ :=
      redraw_room hJ hU (T := (J.box .redraw).F.outer) (hRear J hL (hsite h0)) r hr N₀ B₀
    obtain ⟨p, M, hp, hM, -, hd⟩ := n11_3WU k δ B H hk hδ hB hH N r hr _ hv (R11w.Crl.launch_far hv (hJ.models.midInner J.i))
    refine ⟨N, B, δ, H, p * Real.exp (-M), hB, hδ, hH, by positivity, hv, alt, place, ma, fun x ok => ?_⟩
    obtain ⟨A, a1, a2, a3, a4, a5, a6⟩ := hx x ok
    refine ⟨A, a1, a2, a3, a4, (a1.1.2.2.2.1 true).1, a6, ?_⟩
    exact (front_cross (valid_of_boxValid hv) hd a1 a4).2 fun c u hu _ => a5 u hu hu.2.2.1
  · push Not at h0
    obtain ⟨N, B, δ, H, hB, hδ, hH, hv, alt, place, ma, hx⟩ := departureLocalStmtU_free J hJ hU r hr N₀ B₀
    set F : BoxData := (J.box .redraw).F with hF
    set X := (J.A.mid J.i).longer with hX
    have hv : N11_4R.boxValid F N H := hv
    have nar : Narrower F X (N + X.n) := by
      refine ⟨((hJ.valid.1 J.i).2.2.2.2.2.2 rfl).1, by omega, fun c hc => ?_⟩
      have e1 : F.outer = (J.A.mid J.i).broad := (hJ.models.midBox J.i).outer
      rw [e1]
      exact hJ.models.narrower J.i c hc
    have hv' := valid_narrow (N11_4ProtectedStroke.boxValid_monoR (Nat.le_add_right N X.n) le_rfl hv) nar
    have far : F.fixed.launch ∉ F.box.w := R11w.Crl.launch_far hv (hJ.models.midInner J.i)
    obtain ⟨p, M, hp, hM, -, hd⟩ := n11_3WU k δ B H hk hδ hB hH (N + X.n) r hr (narrowBox F X) hv' far
    refine ⟨N, B, δ, H, p * Real.exp (-M), hB, hδ, hH, by positivity, hv, alt, place, ma, fun x ok => ?_⟩
    obtain ⟨A, a1, a2, a3, a4, a5, a6⟩ := hx x (ok_free h0 ok)
    have a1 : departureW F A r N B δ H := a1
    refine ⟨A, a1, a2, a3, a4, (a1.1.2.2.2.1 true).1, a6, ?_⟩
    have b1 := departureW_narrow nar (departureW_mono (Nat.le_add_right N X.n) le_rfl hδ le_rfl le_rfl a1)
    have hv0 := valid_of_boxValid hv
    refine ((front_cross (valid_of_boxValid hv') hd b1 a4).2 fun c u hu hs => ?_).trans
      (Measure.map_mono (frontLaw_narrow hv0 nar k _) (N11_3Fin.meas_crossing hv0.1))
    exact a5 rfl (fun s hs => absurd (h0 s) hs) c (hs ▸ hu.2.2.1) u hu hs

end IGBlueprint.Lib.N11_4Rdp
