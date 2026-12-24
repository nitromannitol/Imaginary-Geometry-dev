import IGBlueprint.Lib.N78_MyuChd
import IGBlueprint.Lib.N78_MxvOut
import IGBlueprint.Lib.N34_4BandAssembly

/-!
# Node 78.1, `ObsStepJ`: the moving path in the lens of the seeds and after it

`path_out`: all moving paths with the same chords in the other lenses have the same tail `T` after the lens `l`, and in `l` the path is its chord, read in the plane. `look_plane`: on the open
half plane `look` is the map `l.project`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology TopologicalSpace

namespace IGBlueprint.Lib.N78_Myu
open IGBlueprint IGBlueprint.Lib IGBlueprint.E3 IGBlueprint.Lib.N78_Muf
open IGBlueprint.Lib.N77_5Second (Span pl gap)
open IGBlueprint.Lib.N77_5FinFst.Len (ex Clk exists_clk)
open IGBlueprint.Lib.N78_Mxy (look)

attribute [-instance] IGBlueprint.curveTopology

local notation "I" => unitInterval

/-- **The tail and the chord.** -/
theorem path_out {A B : Curve} (hW : Whole A) (hB : Moves A B) {l : Lens} (hl : l.incident (heldLift A) ((heldLift A).translate 1)) (hs : l.scaled) :
    ∃ T : Curve, ∀ B' : Curve, Moves A B' →
      (∀ k : Lens, k.incident (heldLift A) ((heldLift A).translate 1) → k.scaled → k.dom ≠ l.dom →
        k.traversal (relativeLift (heldLift A) B').packedLine = k.traversal (relativeLift (heldLift A) B).packedLine) →
      ∃ r s : ℝ, 0 ≤ r ∧ r < s ∧ s ≤ 1 ∧ (l.traversal (relativeLift (heldLift A) B').packedLine).map (look l) = B'.part r s ∧ B'.part s 1 = T := by
  obtain ⟨y, hy, ey⟩ := hl.2.1
  obtain ⟨m, hm, em⟩ := exists_idx hW hB (y := y) hy
  have hk := lensAt_spec hm
  have hd : points (lensAt A m).dom = points l.dom := em.trans ey.symm
  have hd' : (lensAt A m).dom = l.dom := Opens.ext hd
  obtain ⟨σ, τ, S⟩ := hB.span hm
  obtain ⟨φ, ψ, hc⟩ := exists_clk hB.lifts.2.1
  refine ⟨B.part (φ τ) 1, fun B' hB' hsame => ?_⟩
  obtain ⟨p, q, U⟩ := N77_5Second.exists_span hl.1 (N77_5Second.triple_of hB'.lifts).1.hb (hB'.cross l ⟨hl, hs⟩).1
  obtain ⟨φ', ψ', hc'⟩ := exists_clk hB'.lifts.2.1
  have hcore := SeedM.core_of_ordered hB'.lifts
  obtain ⟨n0, n1⟩ := N78_Mlp.ends_same (c := (heldLift A).translate 1) hcore.lf (SeedM.proper_deck hcore.lf 1) (hcore.lo.trans hcore.hi) hk.1.1 hl hd
  have S' : Span (lensAt A m) (relativeLift (heldLift A) B') p q := ⟨U.s0, U.t1, U.lt, n0.trans U.entry, n1.trans U.exit⟩
  refine ⟨φ' p, φ' q, (hc'.mφ U.s0).1, hc'.mono U.s0 U.t1 U.lt, (hc'.mφ U.t1).2, chord_plane hB'.lifts.2.1 hl.1 (hB'.cross l ⟨hl, hs⟩) U hc', ?_⟩
  refine exit_tail hW hm hB hB' (fun n hn => ?_) S S' hc hc'
  have hn1 := (lensAt_spec hn.1).1
  refine (hsame _ hn1.1 hn1.2 fun e => ?_).symm
  have e2 : n = m := lensAt_injOn A hn.1 hm (e.trans hd'.symm)
  rw [e2] at hn
  exact later_asymm hB hn hn

/-- On the open half plane `look` is the map of the lens. -/
theorem look_plane {l : Lens} (hv : l.valid) {z : Sph} (hz : z ∈ half) : look l z = atInfinity l.project z := by
  obtain ⟨w, hw, rfl⟩ := id hz
  obtain ⟨y, -, ey⟩ := hv.2.1 hz
  unfold N78_Mxy.look
  rw [ite_eq_left (subset_closure hz)]
  show expPacked (l.chart (pt w)) = pt (Complex.exp (unpack (l.chart (pt w))))
  rw [← ey, N34_4.expPacked_packed, N29_5.unpack_packed]

end IGBlueprint.Lib.N78_Myu
