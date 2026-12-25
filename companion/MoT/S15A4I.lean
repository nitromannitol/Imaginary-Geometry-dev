import MoT.S15A4E
import MoT.S15A4H
import MoT.S13C0D
import MoT.S13C1

/-!
# 15.A42, part I: the pieces on the left of the chord and the beads in the gaps of the stub

`pocket_piece_chart`: the piece of a bead with the chart of the bead. `gap_data`: at a gap the data are those of a bead. `kfield_bead`: the
field which is read near the root is the field of the piece, as a surface.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

namespace MoT.S15A4

open MoT.Anc MoT.Sk15 MoT.S13C0 MoT.S12E1 MoT.S28C1 MoT.S28C3
open MoT.S05M2 (cpt)
open IGBlueprint.Lib.N5_3Fin (Good)

variable {c : Curve} {q : Pocket} {p p' : Piece} {γ r x y t b : ℝ} {h : HField}

/-- The walls of the sector on the left of `c`. -/
abbrev lw (c : Curve) : Side → Curve := walls 0 fun _ : Fin 1 => c

theorem lw_left : lw c .left = rayCurve .left := wall_out .left c
theorem lw_right : lw c .right = c := wall_in .left c

theorem lw_good (hc : Good c) : GoodWalls (lw c) := goodWalls_chord (c := fun _ => c) hc.1 (S12G.order_contacts hc) 0

/-- The piece in a pocket on the left, with the chart of the pocket and its times on the chord. -/
theorem pocket_piece_chart (hc : Good c) (hq : q.ofChord c) (hs : q.side = .left) :
    ∃ p, IsPiece half (lw c) p ∧ p.U = onSphere q.dom ∧ p.F = q.chart ∧ p.a .right = q.first ∧ p.b .right = q.last := by
  have hF := hq.2.2.2.2.1
  obtain ⟨v, v', h0, h1, h2, e, e', hb⟩ := base_ray hc hq
  obtain ⟨u, hu⟩ := runs_along hF (ray_simple q.side) h0 h1 h2 e hb
  obtain ⟨u', hu'⟩ := runs_along hF hc.1 hq.1 hq.2.1 hq.2.2.1 rfl
    (hq.2.2.2.2.2.2.2.1.trans (N15_1.openTrace_part' hc.1 hq.1 hq.2.1 hq.2.2.1))
  rw [hs] at e e' hu hu'
  refine ⟨⟨onSphere q.dom, q.chart, fun s => s.select v q.first, fun s => s.select v' q.last, fun s => s.select u u'⟩, ⟨?_, fun s => ?_⟩, rfl, rfl,
    rfl, rfl⟩
  · show IsComp (half \ ((walls (sideOf .left) (fun _ : Fin 1 => c) .left).trace ∪ (walls (sideOf .left) (fun _ : Fin 1 => c) .right).trace))
      (onSphere q.dom)
    rw [half_walls .left c]; exact pocket_comp hq
  · cases s
    · show ChordChart q.chart (onSphere q.dom) ((lw c .left).run v) ((lw c .left).run v') ∧ RunsAlong q.chart .left (lw c .left) v v' u
      rw [lw_left]; exact ⟨by rw [e, e']; exact hF.1, hu⟩
    · show ChordChart q.chart (onSphere q.dom) ((lw c .right).run q.first) ((lw c .right).run q.last) ∧
        RunsAlong q.chart .right (lw c .right) q.first q.last u'
      rw [lw_right]; exact ⟨hF.1, hu'⟩

/-- The pocket of a piece, with a piece in the chart of the pocket. -/
theorem piece_pocket (hc : Good c) (hp : IsPiece half (lw c) p) : ∃ (q : Pocket) (p' : Piece), q.ofChord c ∧ q.side = .left ∧ p.U = onSphere q.dom ∧
    IsPiece half (lw c) p' ∧ p'.U = p.U ∧ p'.F = q.chart ∧ p.a .right = q.first ∧ p.b .right = q.last := by
  obtain ⟨q, hq, hs, hU, ha, hb⟩ := S13C1.piece_pocket_times (s := .left) hc hp
  obtain ⟨p', hp', hU', hF, -⟩ := pocket_piece_chart hc hq hs
  exact ⟨q, p', hq, hs, hU.symm, hp', hU'.trans hU, hF, ha.symm, hb.symm⟩

/-- **At a gap the data are those of a bead.** -/
theorem gap_data (hc : Good c) (hr : 0 < r) (hr' : r ≤ 1) (ht : 0 < t) (hg : IsGap (c.stub r) t) :
    ∃ q x y, InStub c r q x y ∧ t ∈ Ioo x y ∧ lo (c.stub r) t = x ∧ hi (c.stub r) t = y ∧ GapOk r (c.stub r) t ∧
      ∃ α : ℝ, 0 < α ∧ ∀ w ∈ H, localCoord q.chart w = kchart r (c.stub r) t (α * w) := by
  obtain ⟨q, x, y, hq, hxy⟩ := exists_inStub hc hr hr' ht hg
  have hk := stub_sub hc hr hr'
  have h1 := hq.lo_eq hk (con_zero hc hr hr') hxy
  have h2 := hq.hi_eq hr' hk hxy
  have hb := hq.base_mem hk hxy
  have hd := hq.dom_eq hr hk hb
  have hW : cpt (off r (c.stub r)) (base (c.stub r) t) = q.dom := TopologicalSpace.Opens.ext hd
  have hz : base (c.stub r) t ∈ points (off r (c.stub r)) := S05M2.cpt_sub _ _ (hd.symm ▸ hb)
  have hne : points (off r (c.stub r)) ≠ univ := fun e => by
    have h3 : (0 : ℂ) ∈ points (off r (c.stub r)) := e ▸ mem_univ _
    rw [points_off, points_ballWin] at h3
    exact lt_irrefl _ (show (0 : ℝ) < (0 : ℂ).im from h3.1.2)
  have hF : StripChart q.chart (onSphere (cpt (off r (c.stub r)) (base (c.stub r) t))) (pt (-(lo (c.stub r) t : ℂ))) (pt (-(hi (c.stub r) t : ℂ))) := by
    have h3 := hq.chord.2.2.2.2.1
    rw [hq.first, hq.last] at h3
    rw [hW, h1, h2]
    simpa [realPt] using h3
  obtain ⟨hok, α, hα, h4⟩ := chart_match hF hz hne
  exact ⟨q, x, y, hq, hxy, h1, h2, ⟨ht, hg, hok⟩, α, hα, h4⟩

theorem piece_conf (hp : IsPiece half (lw c) p) : Conf (localCoord p.F) hWin hWin := by
  have hsub : p.U ⊆ half := by
    obtain ⟨z, -, e⟩ := hp.1
    rw [e]; exact (connectedComponentIn_subset _ _).trans sdiff_subset
  have hU : pole ∉ p.U := fun hx => S13C1.pole_notMem_half (hsub hx)
  obtain ⟨-, d1, b1⟩ := chart_fin (hp.2 .left).1 hU
  exact ⟨d1, b1.injOn, fun z hz => pt_mem.1 (hsub (b1.mapsTo hz))⟩

theorem bead_dil {α : ℝ} (hα : 0 < α) (k : HField) : Bead.of γ (chg γ hWin (mulChart α) k) = Bead.of γ k :=
  ((DBead.mk_eq_iff γ (k, Fin.elim0) (chg γ hWin (mulChart α) k, Fin.elim0)).2 ⟨α, hα, Prod.ext rfl (funext fun i => i.elim0)⟩).symm

theorem chg_shift {U V : Window} {f : ℂ → ℂ} (hf : Conf f V U) (h : Fld U) (b : ℝ) :
    chg γ V f (shift h b) = shift (chg γ V f h) b := by
  have := Lib.PlaneTurn.pullAdd_shift hf.diff hf.inj hf.maps (g := corr γ f) (g' := corr γ f) (hf.corr_cont γ) b 0 (fun z _ => by simp) h
  simpa [chg] using this

/-- A map into the half-disk sees the field on radius `r` only. -/
theorem chg_near {f : ℂ → ℂ} (hf : Conf f hWin (ballWin hWin r)) (h : HField) (b : ℝ) :
    chg γ hWin f (shift (near r h) b) = chg γ hWin f (shift h b) := by
  have hsub : ballWin hWin r ≤ hWin := fun z hz => ((points_ballWin r).subset hz).2
  have hf' : Conf f hWin hWin := ⟨hf.diff, hf.inj, fun z hz => hsub (hf.maps hz)⟩
  rw [chg_shift hf, chg_shift hf', near, S03S2.chg_rest γ hf hsub]

/-- **The field which is read is the field of the piece.** -/
theorem kfield_bead (hc : Good c) (hp : IsPiece half (lw c) p) (hq : q.ofChord c) (hs : q.side = .left) (hU : p.U = onSphere q.dom)
    (hg : GapOk r (c.stub r) t) {α : ℝ} (hα : 0 < α) (e : ∀ w ∈ H, localCoord q.chart w = kchart r (c.stub r) t (α * w)) :
    Bead.of γ (kfield γ r (b, near r h, c.stub r) t) = Bead.of γ (chg γ hWin (localCoord p.F) (shift h b)) := by
  obtain ⟨p', hp', hU', hF, -⟩ := pocket_piece_chart hc hq hs
  have hconf := hg.conf
  have hsub : ballWin hWin r ≤ hWin := fun z hz => ((points_ballWin r).subset hz).2
  have hf' : Conf (kchart r (c.stub r) t) hWin hWin := ⟨hconf.diff, hconf.inj, fun z hz => hsub (hconf.maps hz)⟩
  rw [same_surface (lw_good hc) (V := hWin) (Subset.rfl : half ⊆ onSphere hWin) hp hp' (hU.trans hU'.symm) (shift h b), hF]
  show Bead.of γ (chg γ hWin (kchart r (c.stub r) t) (shift (near r h) b)) = _
  rw [chg_near hconf, ← bead_dil hα, chg_comp γ hf' (conf_mul_half hα)]
  exact congrArg _ (S13C0.chg_congr _ fun w hw => (e w hw).symm)

end MoT.S15A4
