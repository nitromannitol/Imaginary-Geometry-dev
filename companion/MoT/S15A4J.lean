import MoT.S15A4I
import MoT.S13C0

/-!
# 15.A42, part J: the beads in the gaps of the stub are an initial part of the left sector
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

namespace MoT.S15A4

open MoT.Anc MoT.Sk15 MoT.S13C0 MoT.S12E1
open IGBlueprint.Lib.N5_3Fin (Good)
open IGBlueprint.Lib.N3_2 (heightOf)

variable {c : Curve} {q q' : Pocket} {p p' : Piece} {γ r x y x' y' t b L : ℝ} {h k : HField} {d : CutData}

/-- The distance of the first point of a piece from `0`. -/
def pos (p : Piece) : ℝ := -(value (p.F (pt 0))).re

/-- The last point of the piece is on the stub. -/
def InS (c : Curve) (r : ℝ) (p : Piece) : Prop := c.run (p.b .right) ∈ (c.stub r).trace

theorem piece_first (hp : IsPiece half (lw c) p) : p.F (pt 0) = c.run (p.a .right) := by
  have := (hp.2 .right).1.2.1; rwa [lw_right] at this

theorem pos_of (e : p.F (pt 0) = realPt (-x)) : pos p = x := by
  rw [pos, e]; show -((-x : ℝ) : ℂ).re = x; simp

/-- The first point of a piece is on the left ray or `0`. -/
theorem first_real (hc : Good c) (hp : IsPiece half (lw c) p) : 0 ≤ pos p ∧ p.F (pt 0) = realPt (-pos p) := by
  obtain ⟨q, -, hq, hs, -, -, -, -, ha, -⟩ := piece_pocket hc hp
  obtain ⟨a, h1, ea, -⟩ := (S12G.pocket_shape hc hq).interval
  rw [hs] at h1
  simp only [Side.sign, neg_mul, one_mul] at h1
  have e : p.F (pt 0) = realPt (- -a) := by rw [piece_first hp, ha, ea, neg_neg]
  rw [pos_of e]; exact ⟨h1, e⟩

/-- The order along the ray is the order of the first points. -/
theorem left_order (hc : Good c) (hp : IsPiece half (lw c) p) (hp' : IsPiece half (lw c) p') :
    p.a .left < p'.a .left ↔ pos p < pos p' := by
  have key : ∀ {p : Piece}, IsPiece half (lw c) p → p.a .left ∈ Icc (0 : ℝ) 1 ∧ (rayCurve .left).run (p.a .left) = realPt (-pos p) := fun {p} hp => by
    obtain ⟨h1, h2, h3, h4, -⟩ := hp.2 .left
    refine ⟨⟨h2, h3.le.trans h4⟩, ?_⟩
    rw [← (first_real hc hp).2, h1.2.1, lw_left]
  obtain ⟨h1, e1⟩ := key hp
  obtain ⟨h2, e2⟩ := key hp'
  have h3 := (ray_height .left).lt_iff_lt h1 h2
  simp only [Function.comp_apply, e1, e2] at h3
  rw [← h3, S12G.height_iff, abs_neg, abs_neg, abs_of_nonneg (first_real hc hp).1, abs_of_nonneg (first_real hc hp').1]

theorem inS_data (hc : Good c) (hr : 0 < r) (hr' : r ≤ 1) (hp : IsPiece half (lw c) p) (hS : InS c r p) :
    ∃ q x y, InStub c r q x y ∧ p.U = onSphere q.dom ∧ pos p = x := by
  obtain ⟨q, -, hq, hs, hU, -, -, -, ha, hb⟩ := piece_pocket hc hp
  obtain ⟨x, y, h1⟩ := inStub hc hr hr' hq hs (by rw [← hb]; exact hS)
  exact ⟨q, x, y, h1, hU, pos_of (by rw [piece_first hp, ha, h1.first])⟩

theorem of_pocket (hc : Good c) (hq : InStub c r q x y) (hp : IsPiece half (lw c) p) (hU : p.U = onSphere q.dom) :
    InS c r p ∧ pos p = x := by
  obtain ⟨p', hp', hU', -, ha, hb⟩ := pocket_piece_chart hc hq.chord hq.side
  obtain ⟨-, -, -, -, -, ea, eb⟩ := determined (lw_good hc) hp hp' (hU.trans hU'.symm) S13C1.pole_notMem_half
  refine ⟨?_, pos_of (by rw [piece_first hp, ea, ha, hq.first])⟩
  show c.run (p.b .right) ∈ _
  rw [eb, hb]; exact hq.arc _ ⟨hq.chord.2.1.le, le_rfl⟩

/-- Two beads at the stub with the same first point are equal. -/
theorem dom_unique (hc : Good c) (hr : 0 < r) (hr' : r ≤ 1) (h1 : InStub c r q x y) (h2 : InStub c r q' x y') : q.dom = q'.dom := by
  have hk := stub_sub hc hr hr'
  obtain ⟨t, ht, ht'⟩ := exists_between (lt_min h1.lt h2.lt)
  have a1 := h1.base_mem hk ⟨ht, ht'.trans_le (min_le_left _ _)⟩
  have a2 := h2.base_mem hk ⟨ht, ht'.trans_le (min_le_right _ _)⟩
  exact TopologicalSpace.Opens.ext ((h1.dom_eq hr hk a1).symm.trans (h2.dom_eq hr hk a2))

/-- **A bead at the stub comes before every other one.** -/
theorem in_before (hc : Good c) (hr : 0 < r) (hr' : r ≤ 1) (hp : IsPiece half (lw c) p) (hp' : IsPiece half (lw c) p')
    (hS : InS c r p) (hS' : ¬ InS c r p') : pos p < pos p' := by
  obtain ⟨T, hT, h1, -⟩ := stub_spec hc.2.1 hr hr'
  obtain ⟨q, x, y, hq, -, hx⟩ := inS_data hc hr hr' hp hS
  obtain ⟨q', -, hq', hs', -, -, -, -, ha', hb'⟩ := piece_pocket hc hp'
  obtain ⟨a, h2, ea, h3⟩ := (S12G.pocket_shape hc hq').interval
  rw [hs'] at h2 h3
  simp only [Side.sign, neg_mul, one_mul] at h2 h3
  have hpos : pos p' = -a := pos_of (by rw [piece_first hp', ha', ea, neg_neg])
  have hl' : T < q'.last := by
    by_contra h4
    refine hS' ?_
    show c.run (p'.b .right) ∈ _
    rw [h1, hb']
    exact mem_image_of_mem _ ⟨hq'.1.trans hq'.2.1.le, not_lt.1 h4⟩
  have hqI : q.last ∈ Icc (0 : ℝ) 1 := ⟨hq.chord.1.trans hq.chord.2.1.le, hq.chord.2.2.1⟩
  have hl : q.last ≤ T := by
    have h4 := hq.arc q.last ⟨hq.chord.2.1.le, le_rfl⟩
    rw [h1] at h4
    obtain ⟨u, hu, e⟩ := h4
    exact hc.1 ⟨hu.1, hu.2.trans hT.2⟩ hqI e ▸ hu.2
  rw [hx, hpos]
  by_contra hcon
  have hay : -a < y := (not_lt.1 hcon).trans_lt hq.lt
  have hy0 : 0 < y := hq.nonneg.trans_lt hq.lt
  have hdis : realPt (-y) ∈ q'.base → False := fun h6 => disjoint_left.1 hq'.2.2.2.2.2.2.1 h6 ⟨q.last, hqI, hq.last⟩
  refine hdis ?_
  rcases h3 with ⟨-, hB, -⟩ | ⟨-, b, hab, eb, hB, -⟩
  · rw [hB]; exact ⟨-y, by show -a < - -y; rwa [neg_neg], rfl⟩
  · have hb0 : 0 < -b := h2.trans_lt hab
    have h5 := (S12G.order_contacts hc .left (-y) (by show 0 < -1 * -y; linarith) b (by show 0 < -1 * b; linarith) q.last hqI q'.last
      ⟨hq'.1.trans hq'.2.1.le, hq'.2.2.1⟩ hq.last eb).1 (hl.trans_lt hl')
    rw [abs_neg, abs_of_pos hy0, abs_of_neg (by linarith)] at h5
    rw [hB]; exact ⟨-y, ⟨by show -a < - -y; rwa [neg_neg], by show - -y < -b; rwa [neg_neg]⟩, rfl⟩

/-! ## The list of the pieces of the left sector -/

/-- One bead with the chord `c`. -/
abbrev one (k : HField) (c : Curve) : RawChain (Dec hWin 1) := RawChain.single (k, fun _ : Fin 1 => c)

theorem cut_piece (hd : d.Of γ half (walls 0) (one k c)) {m : ℕ} (hm : (d.out m).isSome) :
    d.idx m = 0 ∧ IsPiece half (lw c) (d.piece m) ∧ ∃ l, d.out m = some (l, chg γ hWin (localCoord (d.piece m).F) k) := by
  obtain ⟨⟨l, g⟩, e⟩ := Option.isSome_iff_exists.1 hm
  obtain ⟨l', k', c', h1, h2, h3⟩ := hd.1 m l g e
  obtain ⟨h4, h5⟩ := single_eq h1
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h5
  exact ⟨h4, h2, l, by rw [e, h3]⟩

theorem cut_order (hc : Good c) (hd : d.Of γ half (walls 0) (one k c)) {m m' : ℕ} (hm : (d.out m).isSome) (hm' : (d.out m').isSome) :
    lab d.out m < lab d.out m' ↔ pos (d.piece m) < pos (d.piece m') := by
  obtain ⟨e, h1, -⟩ := cut_piece hd hm
  obtain ⟨e', h1', -⟩ := cut_piece hd hm'
  rw [hd.2.2.2 m m' hm hm', e, e', ← left_order hc h1 h1']
  simp

/-- **The beads which are read are the pieces at the stub.** -/
theorem same_raw (hc : Good c) (hr : 0 < r) (hr' : r ≤ 1) (hd : d.Of γ half (walls 0) (one (shift h b) c)) :
    SameChain ((raw γ r (b, near r h, c.stub r)).map (Bead.of γ)) (part (fun m => InS c r (d.piece m)) (d.out.map (Bead.of γ))) := by
  set D : Dat r := (b, near r h, c.stub r)
  have hS : ∀ {m : ℕ}, (part (fun m => InS c r (d.piece m)) (d.out.map (Bead.of γ)) m).isSome → InS c r (d.piece m) ∧ (d.out m).isSome :=
    fun hm => ⟨(part_some.1 hm).1, map_isSome.1 (part_some.1 hm).2⟩
  have hR : ∀ {n : ℕ}, (((raw γ r D).map (Bead.of γ)) n).isSome → GapOk r (c.stub r) (ts n) ∧
      raw γ r D n = some (lo (c.stub r) (ts n), kfield γ r D (ts n)) ∧ lab ((raw γ r D).map (Bead.of γ)) n = lo (c.stub r) (ts n) := fun {n} hn => by
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (map_isSome.1 hn)
    obtain ⟨h1, rfl⟩ := raw_some hv
    refine ⟨h1, hv, ?_⟩
    rw [lab_map, lab, hv]; rfl
  refine same_of_key (fun m => pos (d.piece m)) (fun n hn => ?_) (fun m hm => ?_) (fun n m v v' hv hv' e => ?_) (fun m m' hm hm' => ?_)
    (fun n n' hn hn' e => ?_) (fun m m' hm hm' e => ?_)
  · obtain ⟨h1, -, h3⟩ := hR hn
    obtain ⟨q, x, y, hq, -, hl, -⟩ := gap_data hc hr hr' h1.1 h1.2.1
    obtain ⟨p, hp, hU, -⟩ := pocket_piece_chart hc hq.chord hq.side
    obtain ⟨m, hm, -, hUm⟩ := hd.2.2.1 0 0 _ _ rfl p hp
    obtain ⟨h4, h5⟩ := of_pocket hc hq (cut_piece hd hm).2.1 (hUm.trans hU)
    exact ⟨m, part_some.2 ⟨h4, map_isSome.2 hm⟩, by show pos _ = _; rw [h5, h3, hl]⟩
  · obtain ⟨h1, h2⟩ := hS hm
    obtain ⟨q, x, y, hq, -, hx⟩ := inS_data hc hr hr' (cut_piece hd h2).2.1 h1
    have hk := stub_sub hc hr hr'
    obtain ⟨n, hn⟩ : ∃ n, ts n ∈ Ioo x y := (TopologicalSpace.denseRange_denseSeq ℝ).exists_mem_open isOpen_Ioo (nonempty_Ioo.2 hq.lt)
    obtain ⟨-, -, -, -, -, -, -, h3, -⟩ := gap_data hc hr hr' (hq.nonneg.trans_lt hn.1) (hq.gap hr' hk hn)
    have h4 : list γ r D n = some (lo (c.stub r) (ts n), kfield γ r D (ts n)) := dite_eq_left h3
    obtain ⟨n', h5, h6⟩ := canon_exists (g := list γ r D) (n := n) (by rw [h4]; rfl)
    refine ⟨n', map_isSome.2 h5, ?_⟩
    rw [lab_map]
    show pos _ = lab (canon (list γ r D)) n'
    rw [h6, lab, h4, hx]
    exact (hq.lo_eq hk (con_zero hc hr hr') hn).symm
  · have hn : (((raw γ r D).map (Bead.of γ)) n).isSome := by rw [hv]; rfl
    have hm : (part (fun m => InS c r (d.piece m)) (d.out.map (Bead.of γ)) m).isSome := by rw [hv']; rfl
    obtain ⟨h1, h2, h3⟩ := hR hn
    obtain ⟨h4, h5⟩ := hS hm
    obtain ⟨-, hp, l, h6⟩ := cut_piece hd h5
    obtain ⟨q, x, y, hq, -, hl, -, -, α, hα, h7⟩ := gap_data hc hr hr' h1.1 h1.2.1
    obtain ⟨q', x', y', hq', hU, hx⟩ := inS_data hc hr hr' hp h4
    obtain rfl : x' = x := by rw [← hx, ← hl, ← h3]; exact e
    have hdom := dom_unique hc hr hr' hq hq'
    have h8 := kfield_bead (γ := γ) (b := b) (h := h) hc hp hq.chord hq.side (hU.trans (congrArg onSphere hdom.symm)) h1 hα h7
    have e1 : v = (lo (c.stub r) (ts n), Bead.of γ (kfield γ r D (ts n))) := by
      have : (raw γ r D n).map (fun p => (p.1, Bead.of γ p.2)) = some v := hv
      rw [h2] at this; exact (Option.some.inj this).symm
    have e2 : v' = (l, Bead.of γ (chg γ hWin (localCoord (d.piece m).F) (shift h b))) := by
      rw [part_eq h4] at hv'
      have : (d.out m).map (fun p => (p.1, Bead.of γ p.2)) = some v' := hv'
      rw [h6] at this; exact (Option.some.inj this).symm
    rw [e1, e2]; exact h8
  · obtain ⟨h1, h2⟩ := hS hm
    obtain ⟨h1', h2'⟩ := hS hm'
    have e : ∀ {m}, InS c r (d.piece m) → lab (part (fun m => InS c r (d.piece m)) (d.out.map (Bead.of γ))) m = lab d.out m := fun {m} hm => by
      rw [← lab_map (γ := γ), lab, part_eq hm]; rfl
    rw [e h1, e h1']; exact cut_order hc hd h2 h2'
  · rw [lab_map, lab_map] at e
    exact canon_inj (map_isSome.1 hn) (map_isSome.1 hn') e
  · obtain ⟨h1, h2⟩ := hS hm
    obtain ⟨h1', h2'⟩ := hS hm'
    obtain ⟨i1, hp, -⟩ := cut_piece hd h2
    obtain ⟨i2, hp', -⟩ := cut_piece hd h2'
    obtain ⟨q, x, y, hq, hU, hx⟩ := inS_data hc hr hr' hp h1
    obtain ⟨q', x', y', hq', hU', hx'⟩ := inS_data hc hr hr' hp' h1'
    obtain rfl : x' = x := by rw [← hx, ← hx']; exact e.symm
    exact hd.2.1 m m' h2 h2' (i1.trans i2.symm) (by rw [hU, hU', dom_unique hc hr hr' hq hq'])

/-- **On success the rule gives the record.** -/
theorem rule_eq (hc : Good c) (hr : 0 < r) (hr' : r ≤ 1) (hS : (b, near r h, c.stub r) ∈ test γ L r) :
    record γ L (sector γ 0 (one (shift h b) c)) = rule γ L r (b, near r h, c.stub r) := by
  obtain ⟨⟨d, hd⟩, h1⟩ := sector_chain (γ := γ) (r := one (shift h b) c) (labelled_single _) 0 fun j l h' c' e => by
    obtain ⟨-, e'⟩ := single_eq e
    obtain ⟨-, rfl⟩ := Prod.mk.inj e'
    exact lw_good hc
  rw [h1 d hd]
  refine trunc_mk_eq (fun m m' hm hm' h2 h3 => ?_) (same_raw hc hr hr' hd) hS
  rw [lab_map, lab_map, cut_order hc hd (map_isSome.1 hm) (map_isSome.1 hm')]
  exact in_before hc hr hr' (cut_piece hd (map_isSome.1 hm)).2.1 (cut_piece hd (map_isSome.1 hm')).2.1 h2 h3

end MoT.S15A4
