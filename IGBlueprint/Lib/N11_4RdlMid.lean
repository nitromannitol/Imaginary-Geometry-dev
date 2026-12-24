import IGBlueprint.Lib.N11_4RdlOff
import IGBlueprint.Lib.N11_4RflSet
import IGBlueprint.Lib.N11_4RdmFlank

/-! # Node 11.4, `LivePart`: a middle misses the ends of ALL tested shields

`mid_off`: from its box on, away from the tip, a middle of the test misses the end pieces of the shields of every walk of the test, not
only of the walk it was drawn with. Up to the level `14L` the shields of every tested walk lie in the closed set `N11_4Rfl.hold`, which the
first part of a middle misses (`hold_mid`); its later part does not come back within `15L`; and the end pieces lie within `4L`. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N11_4Rdl
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4ProtectedStroke

local notation "I" => unitInterval

/-- The point of a curve on the clock from an end. -/
theorem on_pth (e : End) (h : ℝ) (c : Curve) {z : Sph} (hz : z ∈ c.trace) : ∃ u ∈ I, N11_4Rdn.pth e h c.run u = zm e h z := by
  obtain ⟨v, hv, rfl⟩ := hz
  cases e
  · exact ⟨v, hv, rfl⟩
  · refine ⟨1 - v, N11_4Rdn.flip_mem hv, ?_⟩
    show zm .top h (c.run (1 - (1 - v))) = _
    rw [sub_sub_cancel]

/-- **Up to `14L` the shields lie in the set `hold`.** -/
theorem shield_hold {J : Junction} (hJ : J.OK) {D : ℝ} {c : Curve} {t : Side}
    (h0 : J.flankOK (J.flank .redraw t) t D (D + J.a * J.L) c) {z : Sph} (hz : z ∈ c.trace)
    (hn : zm J.e (D + J.a * J.L) z ∈ J.e.near (-(14 * J.L))) : zm J.e (D + J.a * J.L) z ∈ N11_4Rfl.hold J := by
  have hL := hJ.pos
  obtain ⟨-, l1⟩ := N11_4Rfl.lag_mem hJ
  by_cases h : J.e.wallValue (J.p.wall t) = 0
  · rw [show J.flank .redraw t = none by simp [Junction.flank, h]] at h0
    have h1 : c.trace ∩ J.e.near (D + J.a * J.L - 20 * J.L) ⊆ closure t.physicalRay := h0
    have h2 := (zoom_mem_near J.e (D + J.a * J.L) (-(14 * J.L)) z).1 hn
    have h3 := h1 ⟨hz, R11w.Crl.near_mono' _ (by linarith) h2⟩
    refine Or.inl fun k => N11_4F.physicalRay_compl_half t h3 ?_
    have := dil_half (t := J.e.sign * (D + J.a * J.L)) k
    rwa [show dilation (Real.exp (J.e.sign * (D + J.a * J.L))) (zm J.e (D + J.a * J.L) z) = z from dil_cancel _ z] at this
  · rw [show J.flank .redraw t = some (J.edgePiece t) by simp [Junction.flank, h]] at h0
    obtain ⟨⟨u1, u2, u3⟩, h2⟩ := h0
    have e1 := zoom_cancel_neg J.e (D + (J.edgePiece t).off) c
    have u1' : halfChord c := e1 ▸ N6_5.halfChord_map_dilation u1 (Real.exp_pos _)
    have u2' : c.Simple := e1 ▸ simple_zoom J.e _ u2
    have hB := hJ.models.edgeBox J.h t h
    obtain ⟨s, T, P⟩ := N11_4Rfl.flankPath_of hJ.pos (hB.box ▸ hB.valid.1) (hJ.models.edgeThrough J.h t h)
      (fun y hy => ((hJ.central.edgeCompact J.h t h).2 y hy).2.2.2.1) u1' u2' u3 h2
    obtain ⟨u, hu, eu⟩ := on_pth J.e (D + (J.edgePiece t).off) c hz
    have e2 : N11_4Rdg.shiftH J (zm J.e (D + (J.edgePiece t).off) z) = zm J.e (D + J.a * J.L) z := N11_4Rfl.shift_zm J D z
    rw [← e2] at hn ⊢
    refine Or.inr (mem_biUnion (show t ∈ N11_4Rfl.used J from ⟨h, _, P.arc⟩) (mem_image_of_mem _ ?_))
    rw [← eu] at hn ⊢
    exact N11_4Rfl.path_reach (hJ.models.edgeThrough J.h t h) P hu
      (R11w.Crl.near_mono' _ (by linarith) ((N11_4Rfl.shift_near J _ _).1 hn))

/-- Up to `15L` the rest of a middle misses the set `hold`. -/
theorem rest_hold {J : Junction} (hJ : J.OK) {h : ℝ} {x : Curve} (hU : Uses (J.A.mid J.i) J.e (zoomEnd J.e h x)) {q : Sph}
    (hq : q ∈ rest (J.A.mid J.i).B J.e h x) (hn : zm J.e h q ∈ J.e.near (-(15 * J.L))) : zm J.e h q ∉ N11_4Rfl.hold J := by
  obtain ⟨t, ht, hK, -, hfar⟩ := hJ.central.midArc J.i _ hU
  obtain ⟨u, hu, eu⟩ := hq
  have eu' : (centralPart (J.A.mid J.i) J.e (zoomEnd J.e h x)).run u = zm J.e h q := eu
  rcases le_total u t with k | k
  · intro hh
    refine disjoint_left.1 (N11_4Rfl.hold_mid hJ _ hK) hh ?_
    rw [part_trace unitInterval.zero_mem ht ht.1, ← eu']
    exact mem_image_of_mem _ ⟨hu.1, k⟩
  · exact absurd (eu' ▸ hn) (hfar u ⟨k, hu.2⟩)

/-- An end piece lies within `4L`, or on the line. -/
theorem end_near {J : Junction} (hJ : J.OK) {B : Labels} (eB : J.A = B) {j : Fin B.w} (ej : (j : ℕ) = J.h) {d : ℝ} {w : Walks}
    (hw : w.proper) (hok : B.shieldOK J.p J.e J.L j d w) {s : Side} {θ : ℝ} (hθ : LastIn (J.e.outward (walkArc w s false))
      (if J.e.activePart (J.p.wall s) false then (B.edge j s).gate J.e d else extendedLevel J.e d) θ) {u : ℝ} (hu : u ∈ Icc 0 θ) :
    zm J.e d ((J.e.outward (walkArc w s false)).run u) ∈ J.e.near (-(4 * J.L)) ∨
      (J.e.outward (walkArc w s false)).run u ∈ closure s.physicalRay := by
  subst eB
  obtain rfl : j = J.h := Fin.ext ej
  by_cases h : J.e.wallValue (J.p.wall s) = 0
  · rw [ite_eq_right (show ¬ J.e.activePart (J.p.wall s) false from not_not.2 h)] at hθ
    exact Or.inr (end_ray hJ.pos hw hok h hθ hu)
  · rw [ite_eq_left (show J.e.activePart (J.p.wall s) false from h)] at hθ
    have hB := hJ.models.edgeBox J.h s h
    have hv : (J.A.edge J.h s).B.valid := hB.box ▸ hB.valid.1
    have hc := hw.2 s false
    have hf := hok.2 s h
    have m := end_toV hv hc.1 hc.2 hf hθ hu
    refine Or.inl (N11_4Rdn.follows_near (hJ.models.edgeThrough J.h s h).banks hf.2.2 ?_ ?_)
    · rw [N14_1.trace_rev_eq]
      intro p hp
      have h1 : p ∈ (J.e.outward (zoomEnd J.e d (walkArc w s false))).trace := by
        obtain ⟨T, σ, k, -, -⟩ := N11_3Fin.exists_cut hv (J.e.outward (zoomEnd J.e d (walkArc w s false)))
        have hσ : σ ∈ I := ⟨k.σ_mem.1, k.σ_mem.2.trans k.T_mem.2⟩
        rw [k.toV, N11_3Fin.seg_trace (N11_3Fin.run_cont _) unitInterval.zero_mem hσ, uIcc_of_le hσ.1] at hp
        obtain ⟨v, hv, rfl⟩ := hp
        exact mem_image_of_mem _ ⟨hv.1, hv.2.trans hσ.2⟩
      rw [R11w.Rdm.outward_trace] at h1
      exact (half_zoom hc.2 J.e d).2.2 h1
    · rw [N14_1.trace_rev_eq]; exact m

/-- **The middle misses the end pieces of every tested walk.** -/
theorem mid_off {J : Junction} (hJ : J.OK) {A : Scheme} {p : Profile} {e : End} {L D D' : ℝ} (C : Copy A) (eA : J.A = A e) (ep : J.p = p)
    (ee : J.e = e) (eL : J.L = L) (eh : (C.h e : ℕ) = J.h) (eH : C.shieldHeight L D e = J.deep D')
    (hA : ∀ e, (A e).valid p e L) (hD : 40 * L < D) {w : Walks} (hw : w ∈ C.wTest p L D) {x : Curve} (hx : Middle x)
    (hU : Uses (J.A.mid J.i) e (zoomEnd e (D' + J.a * L) x)) (s : Side) {q : Sph}
    (hq : q ∈ rest (J.A.mid J.i).B e (D' + J.a * L) x) : q ∉ ((walkArc w s false).ends (C.wCut p L D s false) e).trace := by
  have hL := hJ.pos
  obtain ⟨l0, l1⟩ := N11_4Rfl.lag_mem hJ
  have fl := R11w.Rdm.flanks_tied hJ eA ep ee eL eh eH hw.1 (hw.2 e) s
  subst ep ee eL
  intro hm
  obtain ⟨θ, hθ, hlow⟩ := walk_last hL hA C hD hw s J.e
  rw [ends_trace (hw.1.2 s false).1 (hw.1.2 s false).2 hθ] at hm
  obtain ⟨u, hu, rfl⟩ := hm
  have hlow' : low 0 (J.e.turn ((J.e.outward (walkArc w s false)).run u)) := hlow u hu
  have hθ' : LastIn (J.e.outward (walkArc w s false)) (if J.e.activePart (J.p.wall s) false then ((A J.e).edge (C.h J.e) s).gate J.e
      (C.shieldHeight J.L D J.e) else extendedLevel J.e (C.shieldHeight J.L D J.e)) θ := hθ
  have hv : (J.A.mid J.i).B.valid := (hJ.valid.1 J.i).1
  rcases end_near hJ eA eh hw.1 (hw.2 J.e) hθ' hu with k | k
  · rw [eH] at k
    have k1 := (N11_4Rfl.shift_near J _ (-(5 * J.L))).2 (R11w.Crl.near_mono' _ (by linarith) k)
    rw [show N11_4Rdg.shiftH J (zm J.e (J.deep D') _) = zm J.e (D' + J.a * J.L) _ from N11_4Rfl.shift_zm J D' _] at k1
    have hz : (J.e.outward (walkArc w s false)).run u ∈ (s.select (shields w).1 (shields w).2).trace := by
      have : (J.e.outward (walkArc w s false)).run u ∈ (J.e.outward (walkArc w s false)).trace :=
        ⟨u, ⟨hu.1, hu.2.trans hθ.mem.2.le⟩, rfl⟩
      rw [R11w.Rdm.outward_trace] at this
      cases s <;> exact this
    exact rest_hold hJ hU hq (R11w.Crl.near_mono' _ (by linarith) k1)
      (shield_hold hJ fl hz (R11w.Crl.near_mono' _ (by linarith) k1))
  · rcases (rest_facts hv hx hU.2.2.1).2.2.2 _ hq with h | h
    · exact N11_4F.physicalRay_compl_half s k (hx.2.2 h)
    · rw [h] at hlow'
      rcases hlow' with h1 | h1
      · exact OnePoint.infty_ne_coe _ h1
      · exact h1.1 rfl

end IGBlueprint.Lib.N11_4Rdl
