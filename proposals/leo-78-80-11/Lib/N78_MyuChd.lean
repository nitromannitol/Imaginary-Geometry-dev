import IGBlueprint.Lib.N78_MxyMea
import IGBlueprint.Lib.N78_MufTal
import IGBlueprint.Lib.N78_MofCrv
import IGBlueprint.Lib.N60_4FinSuf
import IGBlueprint.Lib.N78_MyuTal

/-!
# Node 78.1, `ObsStepJ`: the chord of a lens, read in the plane

`chord_plane`: the chord of the moving path in the chart of a lens, carried to the plane by `look`, is the part of the path between its visits of the two ends of the lens.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N78_Myu
open IGBlueprint IGBlueprint.Lib IGBlueprint.E3
open IGBlueprint.Lib.N29_5Fin (lineArc lt)
open IGBlueprint.Lib.N77_5Second (Span pl)
open IGBlueprint.Lib.N77_5FinFst.Len (ex Clk exists_clk)
open IGBlueprint.Lib.N78_Mxy (look)
open IGBlueprint.Lib.N47_2Fin (part_of)

attribute [-instance] IGBlueprint.curveTopology

local notation "I" => unitInterval

theorem arcs_cont {b : Passage} (hb : b.line) {p q : ℝ} (hp : p ∈ I) (hq : q ∈ I) :
    ContinuousOn (fun s => pt (lineArc b.pos (p + (q - p) * s))) I ∧ ContinuousOn (fun s => ex b (p + (q - p) * s)) I := by
  have hJ : MapsTo (fun s : ℝ => p + (q - p) * s) I I := fun s hs => by
    have e : p + (q - p) * s = (1 - s) * p + s * q := by ring
    have h0 : 0 ≤ 1 - s := sub_nonneg.2 hs.2
    show p + (q - p) * s ∈ I
    rw [e]
    refine ⟨add_nonneg (mul_nonneg h0 hp.1) (mul_nonneg hs.1 hq.1), ?_⟩
    calc (1 - s) * p + s * q ≤ (1 - s) * 1 + s * 1 := add_le_add (mul_le_mul_of_nonneg_left hp.2 h0) (mul_le_mul_of_nonneg_left hq.2 hs.1)
      _ = 1 := by ring
  have h1 : ContinuousOn (fun s => pt (lineArc b.pos (p + (q - p) * s))) I := (N77_2Fin.arc_cont (pl hb)).comp (by fun_prop) hJ
  exact ⟨h1, N53_2Fin.exp_cont.comp h1 fun s hs => N78_SlnFin.arc_Pts b (hJ hs)⟩

/-- The part of the packed lift between two times, read in the plane. -/
theorem part_plane {b : Passage} {M : Curve} (hb : b.lifts M) {p q : ℝ} (hp : p ∈ I) (hq : q ∈ I) (hpq : p < q) {φ ψ ω : ℝ → ℝ} (hc : Clk M b φ ψ)
    (P : N29_5Fin.Par b.packedLine (fun t => pt (lineArc b.pos t)) ω) : (b.packedLine.part (ω p) (ω q)).map expPacked = M.part (φ p) (φ q) := by
  have hsI : Icc p q ⊆ I := Icc_subset_Icc hp.1 hq.2
  obtain ⟨c1, c2⟩ := arcs_cont hb.1 hp hq
  have e3 : b.packedLine.part (ω p) (ω q) = Curve.ofFun fun s => pt (lineArc b.pos (p + (q - p) * s)) :=
    part_of (d := b.packedLine) (G := fun t => pt (lineArc b.pos t)) hpq.le ((N78_SlnFin.par_cont P).mono hsI) ((P.mono.mono hsI).monotoneOn)
      fun t ht => P.run t (hsI ht)
  have e4 : M.part (φ p) (φ q) = Curve.ofFun fun s => ex b (p + (q - p) * s) :=
    part_of (d := M) (G := ex b) hpq.le (hc.cφ.mono hsI) ((hc.mono.mono hsI).monotoneOn) fun t ht => hc.run t (hsI ht)
  rw [e3, e4]
  exact N62_7Fin.map_ofFun (F := fun s => pt (lineArc b.pos (p + (q - p) * s))) (P := expPacked) c1 c2

/-- The chord in the chart, carried back, is the chord of the packed lift. -/
theorem chord_exp {l : Lens} (hv : l.valid) {c : Curve} (hx : l.crosses c) : (l.traversal c).map (look l) = (c.between l.entry l.exit).map expPacked := by
  have hbij : BijOn l.chart (closure half) (closure l.room) := hv.2.2.2.1
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  have hR : IsCompact (closure l.room) := by rw [← hbij.image_eq]; exact hK.image_of_continuousOn hv.2.2.1
  have hco : ContinuousOn (InverseOn l.chart (closure half)) (closure l.room) := by
    rw [← hbij.image_eq]
    exact N14_1.continuousOn_inverseOn hK hv.2.2.1 hbij.injOn
  have hsub : (c.between l.entry l.exit).trace ⊆ closure l.room := by rw [hx.2.1]; exact inter_subset_right
  have hinv : ∀ y ∈ closure l.room, InverseOn l.chart (closure half) y ∈ closure half ∧ l.chart (InverseOn l.chart (closure half) y) = y := fun y hy =>
    Classical.epsilon_spec (p := fun x => x ∈ closure half ∧ l.chart x = y) (hbij.surjOn hy)
  unfold Lens.traversal
  rw [N78_Mof.map_map' hR hsub hco]
  refine N78_Mof.map_congr' fun y hy => ?_
  obtain ⟨h1, h2⟩ := hinv y (hsub hy)
  show look l (InverseOn l.chart (closure half) y) = expPacked y
  unfold N78_Mxy.look
  rw [ite_eq_left h1, h2]

/-- **The chord in the plane.** -/
theorem chord_plane {b : Passage} {M : Curve} (hb : b.lifts M) {l : Lens} (hv : l.valid) (hx : l.crosses b.packedLine) {p q : ℝ}
    (S : Span l b p q) {φ ψ : ℝ → ℝ} (hc : Clk M b φ ψ) : (l.traversal b.packedLine).map (look l) = M.part (φ p) (φ q) := by
  obtain ⟨ω, P⟩ := N29_5Fin.packed_par (pl hb.1)
  have e1 : ∀ x ∈ Icc (0 : ℝ) 1, b.packedLine.firstTime {pt (lineArc b.pos x)} = ω x := fun x hx => by
    rw [← P.run x hx]; exact N29_5Fin.firstTime_run P.simple (P.mem x hx)
  have e2 : b.packedLine.between l.entry l.exit = b.packedLine.part (ω p) (ω q) := by
    unfold Curve.between
    rw [S.entry, S.exit, e1 p S.s0, e1 q S.t1]
  rw [chord_exp hv hx, e2]
  exact part_plane hb S.s0 S.t1 S.lt hc P

end IGBlueprint.Lib.N78_Myu
