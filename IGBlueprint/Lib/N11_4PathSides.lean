import IGBlueprint.Lib.N11_4PathGeo
import IGBlueprint.Lib.N11_4PathFlank

/-! # Node 11.4: the two labelled flanks of the shape `redraw` do not meet each other

Everything here is in the coordinates of the labels of the two sides, which sit at the same height.  `cset` is
what the closing of a side is there: the part of the fixed flank from the level `10 L` to the gate, the ray from
it to the end point, and the piece of the gate to the point of the new flank.  The new flank from its cut to
where it leaves its label (the arc `k`) and the two `cset` of different sides are disjoint. -/

set_option autoImplicit false
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real

noncomputable section

namespace IGBlueprint.Lib.N11_4Path

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4.Choice IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Rdm2

/-! ### Depth -/

theorem dil_one' (p : Sph) : dilation 1 p = p := by
  induction p using OnePoint.rec with
  | infty => rfl
  | coe q =>
    change pt (((1 : ℝ) : ℂ) * q) = pt q
    rw [Complex.ofReal_one, one_mul]

theorem dil_at_zero (e : End) (X : Set Sph) : dilation (Real.exp (e.sign * 0)) '' X = X := by
  rw [mul_zero, Real.exp_zero]
  refine (image_congr fun p _ => dil_one' p).trans (image_id' X)

theorem near_bot_coe (d : ℝ) {u : ℂ} (hu : u ≠ 0) : pt u ∈ (End.bottom).near d ↔ Real.log ‖u‖ < -d := by
  change ((u : Sph)) ∈ (End.bottom).near d ↔ _
  rw [near_coe .bottom d hu]
  show d < (-1) * Real.log ‖u‖ ↔ _
  constructor <;> intro h <;> linarith

/-- The depth of a point is read after the turn. -/
theorem mem_near_turn (e : End) (d : ℝ) {z : Sph} {u : ℂ} (hu : u ≠ 0) (h : e.turn z = pt u) :
    z ∈ e.near d ↔ Real.log ‖u‖ < -d := by
  rw [near_eq_turn]
  show e.turn z ∈ (End.bottom).near d ↔ _
  rw [h, near_bot_coe d hu]

theorem turn_level (e : End) (d : ℝ) {p : Sph} (hp : p ∈ extendedLevel e d) :
    ∃ u : ℂ, u ≠ 0 ∧ e.turn p = pt u ∧ Real.log ‖u‖ = -d := by
  obtain ⟨p0, p1, lv⟩ := (atLevel_iff _ _).1 hp
  induction p using OnePoint.rec with
  | infty => exact absurd rfl p1
  | coe w =>
    have w0 : w ≠ 0 := fun h => p0 (by rw [h]; rfl)
    have lv' : Real.log ‖w‖ = e.sign * d := lv
    cases e
    · refine ⟨w, w0, ?_, ?_⟩
      · show (End.bottom).turn (pt w) = pt w
        unfold End.turn
        rw [if_pos rfl]
        rfl
      · rw [lv']
        show (-1 : ℝ) * d = -d
        ring
    · refine ⟨-w⁻¹, neg_ne_zero.2 (inv_ne_zero w0), ?_, ?_⟩
      · show (End.top).turn (pt w) = pt (-w⁻¹)
        unfold End.turn
        rw [if_neg (by decide)]
        exact N35_3.exchange_pt w0
      · rw [norm_neg, norm_inv, Real.log_inv, lv']
        show -((1 : ℝ) * d) = -d
        ring

/-- A point of the ray from `p` to the end point is the end point, or `p`, or deeper than `p`. -/
theorem endRay_cases (e : End) {d : ℝ} {p z : Sph} (hp : p ∈ extendedLevel e d) (hz : z ∈ endRay e p) :
    z = e.turn (pt 0) ∨ ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∃ u : ℂ, u ≠ 0 ∧ e.turn p = pt u ∧ Real.log ‖u‖ = -d ∧
      e.turn z = pt ((r : ℂ) * u) := by
  obtain ⟨u, u0, hu, lu⟩ := turn_level e d hp
  obtain ⟨r, rfl⟩ := hz
  have key : e.turn (e.turn (dilation (r : ℝ) (e.turn p))) = pt (((r : ℝ) : ℂ) * u) := by
    rw [turn_turn_end, hu]
    rfl
  rcases r.2.1.eq_or_lt with h | h
  · refine Or.inl ?_
    have : dilation (r : ℝ) (e.turn p) = pt 0 := by
      rw [hu, ← h]
      change pt (((0 : ℝ) : ℂ) * u) = pt 0
      rw [Complex.ofReal_zero, zero_mul]
    show e.turn (dilation (r : ℝ) (e.turn p)) = e.turn (pt 0)
    rw [this]
  · exact Or.inr ⟨r, h, r.2.2, u, u0, hu, lu, key⟩

theorem endRay_near (e : End) {d d' : ℝ} (h : d' < d) {p z : Sph} (hp : p ∈ extendedLevel e d)
    (hz : z ∈ endRay e p) : z ∈ e.near d' := by
  rcases endRay_cases e hp hz with rfl | ⟨r, r0, r1, u, u0, -, lu, hz'⟩
  · exact end_near e d'
  · have r0' : ((r : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 r0.ne'
    rw [mem_near_turn e d' (mul_ne_zero r0' u0) hz', norm_mul, Complex.norm_real, Real.norm_of_nonneg r0.le,
      Real.log_mul r0.ne' (norm_ne_zero_iff.2 u0), lu]
    have := Real.log_nonpos r0.le r1
    linarith

/-- A point of the ray which is not deeper than `p` is `p`. -/
theorem endRay_shallow (e : End) {d : ℝ} {p z : Sph} (hp : p ∈ extendedLevel e d) (hz : z ∈ endRay e p)
    (h : z ∉ e.near d) : z = p := by
  rcases endRay_cases e hp hz with rfl | ⟨r, r0, r1, u, u0, hu, lu, hz'⟩
  · exact absurd (end_near e d) h
  · have r0' : ((r : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 r0.ne'
    rw [mem_near_turn e d (mul_ne_zero r0' u0) hz', norm_mul, Complex.norm_real, Real.norm_of_nonneg r0.le,
      Real.log_mul r0.ne' (norm_ne_zero_iff.2 u0), lu] at h
    have l0 := Real.log_nonpos r0.le r1
    have l1 : Real.log r = 0 := le_antisymm l0 (by linarith [not_lt.1 h])
    have r1' : r = 1 := Real.eq_one_of_pos_of_log_eq_zero r0 l1
    rw [r1', Complex.ofReal_one, one_mul, ← hu] at hz'
    calc z = e.turn (e.turn z) := (turn_turn_end e z).symm
      _ = e.turn (e.turn p) := by rw [hz']
      _ = p := turn_turn_end e p

/-- Two rays from points of one level meet only at the end point, unless the points are equal. -/
theorem endRay_endRay (e : End) {d : ℝ} {p q z : Sph} (hp : p ∈ extendedLevel e d) (hq : q ∈ extendedLevel e d)
    (h1 : z ∈ endRay e p) (h2 : z ∈ endRay e q) (hz : z ≠ e.turn (pt 0)) : p = q := by
  obtain ⟨r, r0, -, u, u0, hu, lu, hz1⟩ := (endRay_cases e hp h1).resolve_left hz
  obtain ⟨r', r0', -, v, v0, hv, lv, hz2⟩ := (endRay_cases e hq h2).resolve_left hz
  have eq : (r : ℂ) * u = (r' : ℂ) * v := OnePoint.coe_injective (hz1.symm.trans hz2)
  have nuv : ‖u‖ = ‖v‖ :=
    Real.log_injOn_pos (norm_pos_iff.2 u0) (norm_pos_iff.2 v0) (lu.trans lv.symm)
  have rr : r = r' := by
    have h := congrArg norm eq
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg r0.le,
      Real.norm_of_nonneg r0'.le, ← nuv] at h
    exact mul_right_cancel₀ (norm_ne_zero_iff.2 u0) h
  rw [← rr] at eq
  have uv : u = v := mul_left_cancel₀ (Complex.ofReal_ne_zero.2 r0.ne') eq
  calc p = e.turn (e.turn p) := (turn_turn_end e p).symm
    _ = e.turn (e.turn q) := by rw [hu, hv, uv]
    _ = q := turn_turn_end e q

/-! ### The closing of one side, in the coordinates of its label -/

/-- `b` the new flank with its cut at `σ`; `b₀` the fixed flank, from the level `10 L` at `τ₀` to its cut at
`σ₀`. -/
def cset (J : Junction) (t : Side) (b b₀ : Curve) (σ τ₀ σ₀ : ℝ) : Set Sph :=
  b₀.run '' Icc τ₀ σ₀ ∪ endRay J.e (b₀.run τ₀) ∪
    vSeg (J.edgePiece t).X.B (vHeight (J.edgePiece t).X.B (b₀.run σ₀)) (vHeight (J.edgePiece t).X.B (b.run σ))

/-- The two flanks of one side, new and fixed. -/
structure Cuts (J : Junction) (t : Side) where
  D : ℝ
  D₀ : ℝ
  c : Curve
  c₀ : Curve
  h : ℝ
  h₀ : ℝ
  τ : ℝ
  τ₀ : ℝ
  σ : ℝ
  σ₀ : ℝ
  s₁ : ℝ
  s₁₀ : ℝ
  b : Curve
  b₀ : Curve
  k : Curve
  k₀ : Curve
  new : FlankCut J t D c h τ σ s₁ b k
  fixed : FlankCut J t D₀ c₀ h₀ τ₀ σ₀ s₁₀ b₀ k₀

namespace Cuts

variable {J : Junction} {t : Side} (C : Cuts J t)

def box (_C : Cuts J t) : EndBox := (J.edgePiece t).X.B

/-- What the closing of the side is, in the coordinates of its label. -/
def set : Set Sph := cset J t C.b C.b₀ C.σ C.τ₀ C.σ₀

/-- The new flank from its cut to where it leaves its label. -/
def arm : Set Sph := C.b.run '' Icc C.σ C.s₁

/-- The fixed flank from the level `10 L` to its cut. -/
def tail : Set Sph := C.b₀.run '' Icc C.τ₀ C.σ₀

def gate : Set Sph := vSeg C.box (vHeight C.box (C.b₀.run C.σ₀)) (vHeight C.box (C.b.run C.σ))

theorem set_eq : C.set = C.tail ∪ endRay J.e (C.b₀.run C.τ₀) ∪ C.gate := rfl

theorem arm_eq : C.arm = C.k.trace := C.new.arc.symm

variable (hJ : J.OK) (hw : Gated J t)
include hJ hw

theorem valid : C.box.valid := (flank_facts hJ (flank_gated hw)).2.1

theorem area_band : C.box.area ⊆ band 0 (J.L / 2) := (flank_facts hJ (flank_gated hw)).2.2.1

theorem gate_area : C.gate ⊆ C.box.area := by
  intro z hz
  obtain ⟨a, ⟨fa, -, -⟩, rfl⟩ :=
    vSeg_mid (C.valid hJ hw) C.fixed.gate C.new.gate hz
  exact ⟨a, fa, rfl⟩

theorem gate_near_area {z : Sph} (a : z ∈ C.box.area) : z ∈ J.e.near (-J.L) ∧ z ∉ J.e.near J.L := by
  have hzh : z ∈ half := (C.valid hJ hw).2.2 a
  have d := depth_box J.e (C.valid hJ hw) (C.area_band hJ hw) a
  have L := hJ.pos
  constructor
  · rw [N11_4F.mem_near_iff J.e _ hzh]
    linarith
  · rw [N11_4F.mem_near_iff J.e _ hzh]
    linarith

theorem gate_near {z : Sph} (hz : z ∈ C.gate) : z ∈ J.e.near (-J.L) ∧ z ∉ J.e.near J.L :=
  C.gate_near_area hJ hw (C.gate_area hJ hw hz)

theorem gate_mid : C.gate ⊆ vMid C.box := vSeg_mid (C.valid hJ hw) C.fixed.gate C.new.gate

omit hw in
theorem tail_mem {z : Sph} (hz : z ∈ C.tail) : ∃ s ∈ Icc C.τ₀ C.σ₀, C.b₀.run s = z ∧ s ∈ Icc (0 : ℝ) C.σ₀ := by
  obtain ⟨s, hs, rfl⟩ := hz
  exact ⟨s, hs, rfl, C.fixed.τpos.le.trans hs.1, hs.2⟩

omit hw in
theorem tail_shallow {z : Sph} (hz : z ∈ C.tail) : z ∉ J.e.near (10 * J.L) := by
  obtain ⟨s, hs, rfl⟩ := hz
  exact C.fixed.shallow s hs

omit hw in
theorem tail_closed {z : Sph} (hz : z ∈ C.tail) : z ∈ closure half := by
  obtain ⟨s, hs, rfl⟩ := hz
  exact C.fixed.closed ⟨s, ⟨C.fixed.τpos.le.trans hs.1, hs.2.trans C.fixed.σ1.le⟩, rfl⟩

/-- The tail lies in the patches of the broad tube, not in the last one. -/
theorem tail_patch {z : Sph} (hz : z ∈ C.tail) :
    ∃ i, i + 1 < (J.edgePiece t).X.broad.n ∧ z ∈ (J.edgePiece t).X.broad.patch i := by
  obtain ⟨s, -, rfl, hs⟩ := C.tail_mem hJ hz
  obtain ⟨i, hi, hp⟩ := C.fixed.patch s hs
  refine ⟨i, ?_, hp⟩
  have th : Through (J.edgePiece t).X.broad J.e J.L 12 := hJ.models.edgeThrough J.h t hw
  refine lt_of_le_of_ne (Nat.succ_le_of_lt hi) fun e => ?_
  have last : i = (J.edgePiece t).X.broad.n - 1 := by omega
  have deep := th.ends.2.2.1
  have cl : C.b₀.run s ∈ closure half := C.tail_closed hJ hz
  have : C.b₀.run s ∈ J.e.near ((12 - 1) * J.L) := deep ⟨last ▸ hp, cl⟩
  exact C.tail_shallow hJ hz (near_mono J.e (by linarith [hJ.pos]) this)

theorem tail_bank {z : Sph} (hz : z ∈ C.tail) : z ∈ J.e.near (-(4 * J.L)) := by
  obtain ⟨i, hi, hp⟩ := C.tail_patch hJ hw hz
  have th : Through (J.edgePiece t).X.broad J.e J.L 12 := hJ.models.edgeThrough J.h t hw
  exact th.banks i (by omega) ⟨hp, C.tail_closed hJ hz⟩

omit hw in
theorem foot_level : C.b₀.run C.τ₀ ∈ extendedLevel J.e (10 * J.L) := C.fixed.level

omit hw in
theorem foot_tail : C.b₀.run C.τ₀ ∈ C.tail :=
  ⟨C.τ₀, ⟨le_rfl, C.fixed.τσ.le⟩, rfl⟩

omit hw in
theorem arm_shallow {z : Sph} (hz : z ∈ C.arm) : z ∉ closure (J.e.near (5 * J.L)) := by
  obtain ⟨s, hs, rfl⟩ := hz
  exact C.new.near5 s hs

omit hw in
theorem arm_closed {z : Sph} (hz : z ∈ C.arm) : z ∈ closure half := by
  obtain ⟨s, hs, rfl⟩ := hz
  have σ0 : 0 ≤ C.σ := (C.new.τpos.trans C.new.τσ).le
  exact C.new.closed ⟨s, ⟨σ0.trans hs.1, hs.2.trans C.new.s1⟩, rfl⟩

omit hw in
theorem arm_mem : C.k ∈ (J.edgePiece t).K := C.new.mem

end Cuts

/-! ### The same sets in the coordinates of the past -/

private theorem dil_dil' (a b : ℝ) (p : Sph) : dilation a (dilation b p) = dilation (a * b) p := by
  induction p using OnePoint.rec with
  | infty => rfl
  | coe q =>
    change pt ((a : ℂ) * ((b : ℂ) * q)) = pt (((a * b : ℝ) : ℂ) * q)
    rw [Complex.ofReal_mul, mul_assoc]

/-- The height `d` at the end `e`. -/
def lift (e : End) (d : ℝ) : Sph → Sph := dilation (Real.exp (e.sign * d))

theorem lift_lift (e : End) (a b : ℝ) (p : Sph) : lift e a (lift e b p) = lift e (a + b) p := by
  unfold lift
  rw [dil_dil', ← Real.exp_add, ← mul_add]

theorem lift_zero (e : End) (p : Sph) : lift e 0 p = p := by
  unfold lift
  rw [mul_zero, Real.exp_zero, dil_one']

theorem continuous_lift (e : End) (d : ℝ) : Continuous (lift e d) :=
  N17_2Rev.continuous_dilation (Real.exp_pos _)

def liftHomeo (e : End) (d : ℝ) : Sph ≃ₜ Sph where
  toFun := lift e d
  invFun := lift e (-d)
  left_inv p := by rw [lift_lift, neg_add_cancel, lift_zero]
  right_inv p := by rw [lift_lift, add_neg_cancel, lift_zero]
  continuous_toFun := continuous_lift e d
  continuous_invFun := continuous_lift e (-d)

theorem image_lift_lift (e : End) (a b : ℝ) (X : Set Sph) : lift e a '' (lift e b '' X) = lift e (a + b) '' X := by
  rw [image_image]
  exact image_congr fun p _ => lift_lift e a b p

theorem turn_dil (e : End) {r : ℝ} (hr : 0 < r) (z : Sph) :
    e.turn (dilation r z) = dilation (if e = .bottom then r else r⁻¹) (e.turn z) := by
  cases e with
  | bottom =>
    have h : ∀ p, (End.bottom).turn p = p := fun p => by
      unfold End.turn
      rw [if_pos rfl]
      rfl
    rw [h, h, if_pos rfl]
  | top =>
    have h : ∀ p, (End.top).turn p = exchange p := fun p => by
      unfold End.turn
      rw [if_neg (by decide)]
    rw [h, h, if_neg (by decide)]
    induction z using OnePoint.rec with
    | infty =>
      have a : dilation r pole = pole := rfl
      have b : dilation r⁻¹ (pt 0) = pt 0 := dil_zero _
      change exchange (dilation r pole) = dilation r⁻¹ (exchange pole)
      rw [a, N35_3.exchange_pole, b]
    | coe w =>
      change exchange (dilation r (pt w)) = dilation r⁻¹ (exchange (pt w))
      rcases eq_or_ne w 0 with rfl | w0
      · rw [dil_zero, N35_3.exchange_zero]
        rfl
      · have r0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
        change exchange (pt ((r : ℂ) * w)) = _
        rw [N35_3.exchange_pt (mul_ne_zero r0 w0), N35_3.exchange_pt w0]
        change _ = pt ((r⁻¹ : ℝ) * -w⁻¹)
        rw [Complex.ofReal_inv, mul_inv]
        ring_nf

theorem endRay_lift (e : End) (d : ℝ) (p : Sph) : endRay e (lift e d p) = lift e d '' endRay e p := by
  have comm : ∀ (a b : ℝ) (z : Sph), dilation a (dilation b z) = dilation b (dilation a z) := fun a b z => by
    rw [dil_dil', dil_dil', mul_comm]
  have key : ∀ t : ℝ, e.turn (dilation t (e.turn (lift e d p))) = lift e d (e.turn (dilation t (e.turn p))) := by
    intro t
    have E := Real.exp_pos (e.sign * d)
    have E' : 0 < (if e = .bottom then Real.exp (e.sign * d) else (Real.exp (e.sign * d))⁻¹) := by
      split
      exacts [E, inv_pos.2 E]
    unfold lift
    rw [turn_dil e E, comm, turn_dil e E']
    congr 1
    split <;> simp
  unfold endRay
  rw [← range_comp]
  exact congrArg range (funext fun t => key _)

namespace Cuts

variable {J : Junction} {t : Side} (C : Cuts J t) (hJ : J.OK) (hw : Gated J t)

/-- The height of the label above the height of the side. -/
def overH (J : Junction) : ℝ := ((max J.a J.b : ℕ) : ℝ) * J.L

theorem h_eq : C.h = C.D + overH J := C.new.height

theorem h₀_eq : C.h₀ = C.D₀ + overH J := C.fixed.height

include hJ hw in
/-- The closing of the side is its `cset`, moved to the height of the label. -/
theorem closing_eq (c : Curve) (hcp : cutPoint J.e c = (C.c.cutTo J.e (cutOf J .redraw t C.D)).finish) :
    closing J .redraw C.c₀ C.D₀ C.D t c = lift J.e (C.D + overH J) '' C.set := by
  have fl : J.flank .redraw t = some (J.edgePiece t) := flank_gated hw
  unfold closing
  rw [fl]
  dsimp only
  change lift J.e (C.D - C.D₀) '' tailSet J .redraw C.c₀ C.D₀ t (J.edgePiece t) ∪
    link (J.edgePiece t).X.B J.e (C.D + overH J)
      (lift J.e (C.D - C.D₀) (C.c₀.cutTo J.e (cutOf J .redraw t C.D₀)).finish) (cutPoint J.e c) = _
  have sum : C.D - C.D₀ + C.h₀ = C.D + overH J := by
    rw [C.h₀_eq]
    ring
  have m0 : ∀ p, lift J.e (C.D - C.D₀) (lift J.e C.h₀ p) = lift J.e (C.D + overH J) p := fun p => by
    rw [lift_lift, sum]
  have e1 : (farTail J .redraw C.c₀ C.D₀ t (J.edgePiece t)).trace = lift J.e C.h₀ '' C.tail := C.fixed.tail
  have e2 : (farTail J .redraw C.c₀ C.D₀ t (J.edgePiece t)).finish = lift J.e C.h₀ (C.b₀.run C.τ₀) :=
    C.fixed.tailEnd
  have e3 : (C.c₀.cutTo J.e (cutOf J .redraw t C.D₀)).finish = lift J.e C.h₀ (C.b₀.run C.σ₀) := C.fixed.cutEnd
  have e4 : cutPoint J.e c = lift J.e (C.D + overH J) (C.b.run C.σ) := by
    rw [hcp, ← C.h_eq]
    exact C.new.cutEnd
  have e5 : lift J.e (C.D - C.D₀) '' tailSet J .redraw C.c₀ C.D₀ t (J.edgePiece t)
      = lift J.e (C.D + overH J) '' (C.tail ∪ endRay J.e (C.b₀.run C.τ₀)) := by
    unfold tailSet
    rw [e1, e2, endRay_lift, ← image_union, image_lift_lift, sum]
  have gh : ∀ p, gateHeight C.box J.e (C.D + overH J) (lift J.e (C.D + overH J) p) = vHeight C.box p := by
    intro p
    unfold gateHeight
    have : dilation (Real.exp (-(J.e.sign * (C.D + overH J)))) (lift J.e (C.D + overH J) p)
        = lift J.e (-(C.D + overH J)) (lift J.e (C.D + overH J) p) := by
      unfold lift
      rw [mul_neg]
    rw [this, lift_lift, neg_add_cancel, lift_zero]
  have e6 : link C.box J.e (C.D + overH J) (lift J.e (C.D + overH J) (C.b₀.run C.σ₀))
      (lift J.e (C.D + overH J) (C.b.run C.σ)) = lift J.e (C.D + overH J) '' C.gate := by
    unfold link Cuts.gate vSeg
    rw [image_image]
    refine image_congr fun u _ => ?_
    unfold linkPoint
    rw [gh, gh]
    rfl
  rw [e5, e3, m0, e4]
  change _ ∪ link C.box J.e _ _ _ = _
  rw [e6, ← image_union]
  rfl

/-- The part of the new flank beyond its cut is what is left of `b` after `σ`. -/
theorem beyond_eq (hc : C.c.Simple) :
    closure (C.c.trace \ (C.c.cutTo J.e (cutOf J .redraw t C.D)).trace)
      = lift J.e (C.D + overH J) '' (C.b.run '' Icc C.σ 1) := by
  have σ0 : 0 ≤ C.σ := (C.new.τpos.trans C.new.τσ).le
  have σ1 : C.σ < 1 := C.new.σ1
  have inj : InjOn C.b.run (Icc 0 1) := C.new.simple
  have tr : C.c.trace = lift J.e C.h '' (C.b.run '' Icc 0 1) := C.new.trace.symm
  have cu : (C.c.cutTo J.e (cutOf J .redraw t C.D)).trace = lift J.e C.h '' (C.b.run '' Icc 0 C.σ) := C.new.cut
  have diff : C.b.run '' Icc 0 1 \ C.b.run '' Icc 0 C.σ = C.b.run '' Ioc C.σ 1 := by
    rw [← inj.image_diff_subset (Icc_subset_Icc le_rfl σ1.le)]
    congr 1
    ext s
    constructor
    · rintro ⟨⟨s0, s1⟩, n⟩
      exact ⟨not_le.1 fun h => n ⟨s0, h⟩, s1⟩
    · rintro ⟨a, b⟩
      exact ⟨⟨σ0.trans a.le, b⟩, fun h => not_le.2 a h.2⟩
  have cl : closure (C.b.run '' Ioc C.σ 1) = C.b.run '' Icc C.σ 1 := by
    have cont : ContinuousOn C.b.run (Icc C.σ 1) :=
      (run_cont' C.b).mono (Icc_subset_Icc σ0 le_rfl)
    refine Subset.antisymm ?_ ?_
    · exact closure_minimal (image_mono Ioc_subset_Icc_self) (isCompact_Icc.image_of_continuousOn cont).isClosed
    · have : ContinuousOn C.b.run (closure (Ioc C.σ 1)) := by rwa [closure_Ioc σ1.ne]
      have h := this.image_closure
      rwa [closure_Ioc σ1.ne] at h
  have im : lift J.e C.h '' (C.b.run '' Icc 0 1) \ lift J.e C.h '' (C.b.run '' Icc 0 C.σ)
      = lift J.e C.h '' (C.b.run '' Ioc C.σ 1) := by
    rw [← diff]
    exact (image_sdiff (liftHomeo J.e C.h).injective _ _).symm
  rw [tr, cu, im, ← C.h_eq]
  have hcl := (liftHomeo J.e C.h).image_closure (C.b.run '' Ioc C.σ 1)
  change lift J.e C.h '' closure _ = closure (lift J.e C.h '' _) at hcl
  rw [← hcl, cl]

end Cuts

/-! ### Two different sides -/

section Two

variable {J : Junction} (hJ : J.OK) {t s : Side} (hts : t ≠ s) (ht : Gated J t) (hs : Gated J s)
  (C : Cuts J t) (E : Cuts J s)
include hJ hts ht hs

private theorem shield_facts :
    separation (inBand (20 * J.L) C.k) (inBand (20 * J.L) E.k) J.σ ∧
      OffTube J.e 0 (J.edgePiece s).X.broad 0 C.k ∧ Disjoint C.k.trace (boxAt J.e 0 (J.edgePiece s).X.B) :=
  hJ.central.shields J.i J.h J.j J.a J.b hJ.fits t s hts ht hs C.k C.new.mem E.k E.new.mem

private theorem apart_facts :
    Apart J.e (((max J.a J.b : ℕ) : ℝ) * J.L) (((max J.a J.b : ℕ) : ℝ) * J.L) (J.edgePiece t).X (J.edgePiece s).X :=
  (hJ.models.apart J.i J.h J.j J.a J.b hJ.fits t ht).2.2 s hts.symm hs

private theorem clear_facts :
    Clear J.e (((max J.a J.b : ℕ) : ℝ) * J.L) (((max J.a J.b : ℕ) : ℝ) * J.L)
      (((max J.a J.b : ℕ) : ℝ) * J.L + 11 * J.L) (J.edgePiece t).X.broad (J.edgePiece s).X.broad :=
  (hJ.models.clear J.i J.h J.j J.a J.b hJ.fits t ht).2.2 s hts.symm hs

/-- The two new arcs do not meet within `20 L` of the box. -/
theorem arm_arm {z : Sph} (h1 : z ∈ C.arm) (h2 : z ∈ E.arm) (hz : z ∈ J.e.near (-(20 * J.L))) : False := by
  have L := hJ.pos
  have h5 : z ∉ J.e.near (5 * J.L) := fun h => C.arm_shallow hJ h1 (subset_closure h)
  have cl := C.arm_closed hJ h1
  have z0 : z ≠ pt 0 ∧ z ≠ pole := by
    have no : ∀ p : Sph, p = J.e.turn (pt 0) → z ≠ p := fun p hp h => h5 (h ▸ hp ▸ end_near J.e _)
    have no' : ∀ p : Sph, p = J.e.turn pole → z ≠ p := by
      intro p hp h
      have : J.e.turn z = pole := by rw [h, hp, turn_turn_end]
      rw [near_eq_turn] at hz
      have k : J.e.turn z ∈ (End.bottom).near (-(20 * J.L)) := hz
      rw [this] at k
      exact End.noConfusion ((near_pole _ _).1 k)
    cases hb : J.e with
    | bottom =>
      have a : (End.bottom).turn (pt 0) = pt 0 := by
        unfold End.turn
        rw [if_pos rfl]
        rfl
      have b : (End.bottom).turn pole = pole := by
        unfold End.turn
        rw [if_pos rfl]
        rfl
      exact ⟨no _ (by rw [hb, a]), no' _ (by rw [hb, b])⟩
    | top =>
      have a : (End.top).turn (pt 0) = pole := by
        unfold End.turn
        rw [if_neg (by decide)]
        exact N35_3.exchange_zero
      have b : (End.top).turn pole = pt 0 := by
        unfold End.turn
        rw [if_neg (by decide)]
        exact N35_3.exchange_pole
      exact ⟨no' _ (by rw [hb, b]), no _ (by rw [hb, a])⟩
  obtain ⟨w, wim, rfl⟩ : ∃ w : ℂ, 0 ≤ w.im ∧ pt w = z := by
    rcases closure_half_subset_upper cl with ⟨w, hw, e⟩ | e
    · exact ⟨w, hw, e⟩
    · exact absurd e z0.2
  have w0 : w ≠ 0 := fun h => z0.1 (by rw [h])
  have d1 : -(20 * J.L) < J.e.sign * Real.log ‖w‖ := (near_coe J.e _ w0).1 hz
  have d2 : J.e.sign * Real.log ‖w‖ ≤ 5 * J.L := not_lt.1 fun h => h5 ((near_coe J.e _ w0).2 h)
  have bd : |Real.log ‖w‖| ≤ 20 * J.L := by
    rw [abs_le]
    cases hb : J.e with
    | bottom =>
      rw [hb] at d1 d2
      change -(20 * J.L) < (-1) * Real.log ‖w‖ at d1
      change (-1) * Real.log ‖w‖ ≤ 5 * J.L at d2
      constructor <;> linarith
    | top =>
      rw [hb] at d1 d2
      change -(20 * J.L) < 1 * Real.log ‖w‖ at d1
      change 1 * Real.log ‖w‖ ≤ 5 * J.L at d2
      constructor <;> linarith
  set ζ := Complex.log w with hζ
  have re : ζ.re = Real.log ‖w‖ := Complex.log_re w
  have im : ζ.im = w.arg := Complex.log_im w
  have lp : logPoint ζ = pt w := by
    unfold logPoint
    rw [hζ, Complex.exp_log w0]
  have mem : ∀ c : Curve, pt w ∈ c.trace → ζ ∈ inBand (20 * J.L) c := by
    intro c hc
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · rw [im]
      exact Complex.arg_nonneg_iff.2 wim
    · rw [im]
      exact Complex.arg_le_pi w
    · show logPoint ζ ∈ c.trace
      rw [lp]
      exact hc
    · show |ζ.re| ≤ 20 * J.L
      rw [re]
      exact bd
  have sep := (shield_facts hJ hts ht hs C E).1 ζ (mem _ (C.arm_eq ▸ h1)) ζ (mem _ (E.arm_eq ▸ h2))
  rw [sub_self, norm_zero] at sep
  exact absurd hJ.central.pos (not_lt.2 sep)

/-- The new arc of one side misses the closing of the other. -/
theorem arm_set {z : Sph} (h1 : z ∈ C.arm) (h2 : z ∈ E.set) : False := by
  have L := hJ.pos
  have sh := shield_facts hJ hts ht hs C E
  have k1 : z ∈ C.k.trace := C.arm_eq ▸ h1
  rw [E.set_eq] at h2
  rcases h2 with (h2 | h2) | h2
  · obtain ⟨i, hi, hp⟩ := E.tail_patch hJ hs h2
    have d := sh.2.1 i (Nat.zero_le _) hi
    unfold patchAt at d
    rw [dil_at_zero] at d
    exact Set.disjoint_left.1 d (subset_closure hp) k1
  · have : z ∈ J.e.near (5 * J.L) := endRay_near J.e (by linarith) (E.foot_level hJ) h2
    exact C.arm_shallow hJ h1 (subset_closure this)
  · have d := sh.2.2
    unfold boxAt at d
    rw [dil_at_zero] at d
    exact Set.disjoint_left.1 d k1 (E.gate_area hJ hs h2)

/-- The two fixed tails do not meet. -/
theorem tail_tail {z : Sph} (h1 : z ∈ C.tail) (h2 : z ∈ E.tail) : False := by
  have L := hJ.pos
  obtain ⟨i, hi, hp⟩ := C.tail_patch hJ ht h1
  obtain ⟨j, hj, hq⟩ := E.tail_patch hJ hs h2
  set O := ((max J.a J.b : ℕ) : ℝ) * J.L with hO
  have d := clear_facts hJ hts ht hs i j hi hj
  have out : dilation (Real.exp (J.e.sign * O)) z ∉ J.e.near (O + 11 * J.L) := by
    rw [near_up, add_sub_cancel_left]
    exact fun h => C.tail_shallow hJ h1 (near_mono J.e (by linarith) h)
  exact Set.disjoint_left.1 d ⟨subset_closure (mem_image_of_mem _ hp), out⟩
    (subset_closure (mem_image_of_mem _ hq))

private theorem tail_ray {z : Sph} (h1 : z ∈ C.tail) (h2 : z ∈ endRay J.e (E.b₀.run E.τ₀)) : False := by
  have := endRay_shallow J.e (E.foot_level hJ) h2 (C.tail_shallow hJ h1)
  exact tail_tail hJ hts ht hs C E h1 (this ▸ E.foot_tail hJ)

private theorem tail_gate {z : Sph} (h1 : z ∈ C.tail) (h2 : z ∈ E.gate) : False := by
  obtain ⟨i, hi, hp⟩ := C.tail_patch hJ ht h1
  have d := (apart_facts hJ hts ht hs).left
  refine Set.disjoint_left.1 d (subset_closure ?_) (mem_image_of_mem _ (E.gate_area hJ hs h2))
  exact mem_iUnion₂.2 ⟨i, show i < _ by omega, mem_image_of_mem _ hp⟩

private theorem gate_ray {z : Sph} (h1 : z ∈ C.gate) (h2 : z ∈ endRay J.e (E.b₀.run E.τ₀)) : False := by
  have L := hJ.pos
  exact (C.gate_near hJ ht h1).2 (endRay_near J.e (by linarith) (E.foot_level hJ) h2)

/-- The two closings meet only at the end point. -/
theorem set_set {z : Sph} (h1 : z ∈ C.set) (h2 : z ∈ E.set) (hz : z ≠ J.e.turn (pt 0)) : False := by
  rw [C.set_eq] at h1
  rw [E.set_eq] at h2
  rcases h1 with (h1 | h1) | h1 <;> rcases h2 with (h2 | h2) | h2
  · exact tail_tail hJ hts ht hs C E h1 h2
  · exact tail_ray hJ hts ht hs C E h1 h2
  · exact tail_gate hJ hts ht hs C E h1 h2
  · exact tail_ray hJ hts.symm hs ht E C h2 h1
  · have := endRay_endRay J.e (C.foot_level hJ) (E.foot_level hJ) h1 h2 hz
    exact tail_tail hJ hts ht hs C E (C.foot_tail hJ) (this ▸ E.foot_tail hJ)
  · exact gate_ray hJ hts.symm hs ht E C h2 h1
  · exact tail_gate hJ hts.symm hs ht E C h2 h1
  · exact gate_ray hJ hts ht hs C E h1 h2
  · refine Set.disjoint_left.1 (apart_facts hJ hts ht hs).boxes
      (mem_image_of_mem _ (C.gate_area hJ ht h1)) (mem_image_of_mem _ (E.gate_area hJ hs h2))

end Two

/-! ### The crossed box and its broad tube miss the flanks

A point `p` in the coordinates of the crossed box is `lift J.e (shift J) p` in those of a flank label. -/

/-- The height of the label of the box above that of the flank labels. -/
def shift (J : Junction) : ℝ := (J.a : ℝ) * J.L - Cuts.overH J

theorem shift_bounds {J : Junction} (hJ : J.OK) : -J.L ≤ shift J ∧ shift J ≤ 0 := by
  have L := hJ.pos
  have le : (J.a : ℝ) ≤ ((max J.a J.b : ℕ) : ℝ) := by exact_mod_cast le_max_left _ _
  have le1 : ((max J.a J.b : ℕ) : ℝ) ≤ 1 := by exact_mod_cast max_le hJ.small.1 hJ.small.2.1
  have a0 : (0 : ℝ) ≤ (J.a : ℝ) := Nat.cast_nonneg _
  unfold shift Cuts.overH
  constructor <;> nlinarith

theorem lift_near (e : End) (h d : ℝ) (w : Sph) : lift e h w ∈ e.near d ↔ w ∈ e.near (d - h) :=
  near_up e h d w

namespace Cuts

variable {J : Junction} {t : Side} (C : Cuts J t)

/-- The new flank in its label and the closing of the side. -/
def all : Set Sph := C.arm ∪ C.set

end Cuts

section Mid

variable {J : Junction} (hJ : J.OK) {t : Side} (ht : Gated J t) (C : Cuts J t) (hK : (J.midK J.i).Nonempty)
include hJ ht

omit ht in
theorem mid_area_depth {p : Sph} (hp : p ∈ (J.A.mid J.i).B.area) : p ∉ J.e.near (J.L) := by
  have L := hJ.pos
  have hB : (J.A.mid J.i).B.valid := (hJ.valid.1 J.i).1
  have hA : (J.A.mid J.i).B.area ⊆ band 0 (J.L / 2) := (box_facts hJ (κ := .redraw) trivial).2.2.2.2.1
  have d := (depth_box J.e hB hA hp).2
  rw [N11_4F.mem_near_iff J.e _ (hB.2.2 hp)]
  linarith

include hK

/-- The broad tube of the box misses the new flank. -/
theorem tube_arm {p : Sph} {n : ℕ} (hn : n < (J.A.mid J.i).broad.n) (hp : p ∈ (J.A.mid J.i).broad.patch n)
    (hc : p ∈ closure half) (h : lift J.e (shift J) p ∈ C.arm) : False := by
  have L := hJ.pos
  have th : Through (J.A.mid J.i).broad J.e J.L 8 := (hJ.models.midThrough J.i).1
  have k1 : lift J.e (shift J) p ∈ C.k.trace := C.arm_eq ▸ h
  obtain ⟨x, hx⟩ := hK
  rcases lt_or_eq_of_le (Nat.succ_le_of_lt hn) with lt | last
  · have m := hJ.central.mixed J.i J.h J.j J.a J.b hJ.fits t ht x hx C.k C.new.mem
    have d := m.2.2.1 n (Nat.zero_le _) lt
    exact Set.disjoint_left.1 d (subset_closure (mem_image_of_mem _ hp)) k1
  · have e : n = (J.A.mid J.i).broad.n - 1 := by omega
    have deep : p ∈ J.e.near ((8 - 1) * J.L) := th.ends.2.2.1 ⟨e ▸ hp, hc⟩
    have s := (shift_bounds hJ).1
    have : lift J.e (shift J) p ∈ J.e.near (5 * J.L) := by
      rw [lift_near]
      exact near_mono J.e (by linarith) deep
    exact C.arm_shallow hJ h (subset_closure this)

/-- The part of the broad tube not far beyond the box misses the closing. -/
theorem tube_set {p : Sph} {n : ℕ} (hn : n < (J.A.mid J.i).broad.n) (hp : p ∈ (J.A.mid J.i).broad.patch n)
    (hc : p ∈ closure half) (hd : p ∉ J.e.near (7 * J.L - (J.a : ℝ) * J.L))
    (h : lift J.e (shift J) p ∈ C.set) : False := by
  have L := hJ.pos
  have a0 : 0 ≤ (J.a : ℝ) * J.L := mul_nonneg (Nat.cast_nonneg _) L.le
  have th : Through (J.A.mid J.i).broad J.e J.L 8 := (hJ.models.midThrough J.i).1
  have d7 : p ∉ J.e.near (7 * J.L) := fun h => hd (near_mono J.e (by linarith) h)
  have lt : n + 1 < (J.A.mid J.i).broad.n := by
    refine lt_of_le_of_ne (Nat.succ_le_of_lt hn) fun last => ?_
    have e : n = (J.A.mid J.i).broad.n - 1 := by omega
    have deep : p ∈ J.e.near ((8 - 1) * J.L) := th.ends.2.2.1 ⟨e ▸ hp, hc⟩
    exact d7 (near_mono J.e (by linarith) deep)
  have up : lift J.e (Cuts.overH J) (lift J.e (shift J) p) = lift J.e ((J.a : ℝ) * J.L) p := by
    rw [lift_lift, shift, add_sub_cancel]
  have ap := (hJ.models.apart J.i J.h J.j J.a J.b hJ.fits t ht).1
  rw [C.set_eq] at h
  rcases h with (h | h) | h
  · obtain ⟨l, hl, hq⟩ := C.tail_patch hJ ht h
    have cl := (hJ.models.clear J.i J.h J.j J.a J.b hJ.fits t ht).1 n l lt hl
    have out : lift J.e ((J.a : ℝ) * J.L) p ∉ J.e.near ((J.a : ℝ) * J.L + 7 * J.L) := by
      rw [lift_near, add_sub_cancel_left]
      exact d7
    refine Set.disjoint_left.1 cl ⟨subset_closure (mem_image_of_mem _ hp), out⟩ (subset_closure ?_)
    change lift J.e ((J.a : ℝ) * J.L) p ∈ _
    rw [← up]
    exact mem_image_of_mem _ hq
  · have deep : lift J.e (shift J) p ∈ J.e.near (9 * J.L) :=
      endRay_near J.e (by linarith) (C.foot_level hJ) h
    rw [lift_near] at deep
    have s := (shift_bounds hJ).2
    exact d7 (near_mono J.e (by linarith) deep)
  · refine Set.disjoint_left.1 ap.left (subset_closure (mem_iUnion₂.2 ⟨n, hn, mem_image_of_mem _ hp⟩)) ?_
    change lift J.e ((J.a : ℝ) * J.L) p ∈ lift J.e (Cuts.overH J) '' (J.edgePiece t).X.B.area
    rw [← up]
    exact mem_image_of_mem _ (C.gate_area hJ ht h)

omit hK ht in
/-- The broad tube of the box misses the boxes of the flank labels. -/
theorem tube_box (ht : Gated J t) {p : Sph} {n : ℕ} (hn : n < (J.A.mid J.i).broad.n)
    (hp : p ∈ (J.A.mid J.i).broad.patch n) (h : lift J.e (shift J) p ∈ (J.edgePiece t).X.B.area) : False := by
  have ap := (hJ.models.apart J.i J.h J.j J.a J.b hJ.fits t ht).1
  have up : lift J.e (Cuts.overH J) (lift J.e (shift J) p) = lift J.e ((J.a : ℝ) * J.L) p := by
    rw [lift_lift, shift, add_sub_cancel]
  refine Set.disjoint_left.1 ap.left (subset_closure (mem_iUnion₂.2 ⟨n, hn, mem_image_of_mem _ hp⟩)) ?_
  change lift J.e ((J.a : ℝ) * J.L) p ∈ lift J.e (Cuts.overH J) '' (J.edgePiece t).X.B.area
  rw [← up]
  exact mem_image_of_mem _ h

/-- The crossed box misses the new flank and the closing. -/
theorem box_all {p : Sph} (hp : p ∈ (J.A.mid J.i).B.area) (h : lift J.e (shift J) p ∈ C.all) : False := by
  have L := hJ.pos
  have ap := (hJ.models.apart J.i J.h J.j J.a J.b hJ.fits t ht).1
  have up : lift J.e (Cuts.overH J) (lift J.e (shift J) p) = lift J.e ((J.a : ℝ) * J.L) p := by
    rw [lift_lift, shift, add_sub_cancel]
  have mb : lift J.e ((J.a : ℝ) * J.L) p ∈ boxAt J.e ((J.a : ℝ) * J.L) (J.A.mid J.i).B := mem_image_of_mem _ hp
  rcases h with h | h
  · obtain ⟨x, hx⟩ := hK
    have m := hJ.central.mixed J.i J.h J.j J.a J.b hJ.fits t ht x hx C.k C.new.mem
    exact Set.disjoint_left.1 m.2.2.2.2.2 (C.arm_eq ▸ h) (mem_image_of_mem _ hp)
  rw [C.set_eq] at h
  rcases h with (h | h) | h
  · obtain ⟨l, hl, hq⟩ := C.tail_patch hJ ht h
    refine Set.disjoint_left.1 ap.right mb (subset_closure (mem_iUnion₂.2 ⟨l, Nat.lt_of_succ_lt hl, ?_⟩))
    change _ ∈ lift J.e (Cuts.overH J) '' _
    rw [← up]
    exact mem_image_of_mem _ hq
  · have deep : lift J.e (shift J) p ∈ J.e.near (9 * J.L) :=
      endRay_near J.e (by linarith) (C.foot_level hJ) h
    rw [lift_near] at deep
    have s := (shift_bounds hJ).2
    exact mid_area_depth hJ hp (near_mono J.e (by linarith) deep)
  · refine Set.disjoint_left.1 ap.boxes mb ?_
    change _ ∈ lift J.e (Cuts.overH J) '' (J.edgePiece t).X.B.area
    rw [← up]
    exact mem_image_of_mem _ (C.gate_area hJ ht h)

end Mid

/-! ### The box of one flank misses the flanks of the other side -/

theorem sidebox_all {J : Junction} (hJ : J.OK) {t s : Side} (hts : t ≠ s) (ht : Gated J t) (hs : Gated J s)
    (C : Cuts J t) (E : Cuts J s) {p : Sph} (hp : p ∈ E.box.area) (h : p ∈ C.all) : False := by
  have L := hJ.pos
  have sh := hJ.central.shields J.i J.h J.j J.a J.b hJ.fits t s hts ht hs C.k C.new.mem E.k E.new.mem
  have ap := (hJ.models.apart J.i J.h J.j J.a J.b hJ.fits t ht).2.2 s hts.symm hs
  have eb : lift J.e (Cuts.overH J) p ∈ boxAt J.e (Cuts.overH J) (J.edgePiece s).X.B := mem_image_of_mem _ hp
  rcases h with h | h
  · have d := sh.2.2
    unfold boxAt at d
    rw [dil_at_zero] at d
    exact Set.disjoint_left.1 d (C.arm_eq ▸ h) hp
  rw [C.set_eq] at h
  rcases h with (h | h) | h
  · obtain ⟨l, hl, hq⟩ := C.tail_patch hJ ht h
    refine Set.disjoint_left.1 ap.left (subset_closure (mem_iUnion₂.2 ⟨l, Nat.lt_of_succ_lt hl, ?_⟩)) eb
    exact mem_image_of_mem _ hq
  · have deep : p ∈ J.e.near (9 * J.L) := endRay_near J.e (by linarith) (C.foot_level hJ) h
    have d := (E.gate_near_area hJ hs hp).2
    exact d (near_mono J.e (by linarith) deep)
  · exact Set.disjoint_left.1 ap.boxes (mem_image_of_mem _ (C.gate_area hJ ht h)) eb

/-! ### The curve of the label room misses the flanks -/

theorem room_all {J : Junction} (hJ : J.OK) {t : Side} (ht : Gated J t) (C : Cuts J t) {s : Side} {z : Sph}
    (hz : z ∉ J.roomBlock .redraw s) (hd : z ∉ J.e.near (8 * J.L))
    (h : lift J.e (-(Cuts.overH J)) z ∈ C.all) : False := by
  have L := hJ.pos
  have fl : J.flank .redraw t = some (J.edgePiece t) := flank_gated ht
  have back : lift J.e (Cuts.overH J) (lift J.e (-(Cuts.overH J)) z) = z := by
    rw [lift_lift, add_neg_cancel, lift_zero]
  have str : z ∈ J.strand (J.edgePiece t) → False := fun m =>
    hz (Or.inl (Or.inr (mem_iUnion.2 ⟨t, mem_iUnion₂.2 ⟨_, fl, m⟩⟩)))
  have off : (J.edgePiece t).off = Cuts.overH J := rfl
  rcases h with h | h
  · refine str (Or.inl (Or.inr (mem_iUnion₂.2 ⟨C.k, C.new.mem, ?_⟩)))
    rw [off]
    change z ∈ (C.k.map (dilation _)).trace
    rw [N6_5.trace_map_dilation _ (Real.exp_pos _), ← back]
    exact mem_image_of_mem _ (C.arm_eq ▸ h)
  rw [C.set_eq] at h
  rcases h with (h | h) | h
  · obtain ⟨l, hl, hq⟩ := C.tail_patch hJ ht h
    refine str (Or.inl (Or.inl (Or.inl (mem_iUnion₂.2 ⟨l, Nat.lt_of_succ_lt hl, subset_closure ?_⟩))))
    rw [off, ← back]
    exact mem_image_of_mem _ hq
  · have deep : lift J.e (-(Cuts.overH J)) z ∈ J.e.near (9 * J.L) :=
      endRay_near J.e (by linarith) (C.foot_level hJ) h
    rw [lift_near, sub_neg_eq_add] at deep
    have o0 : 0 ≤ Cuts.overH J := mul_nonneg (Nat.cast_nonneg _) L.le
    exact hd (near_mono J.e (by linarith) deep)
  · refine str (Or.inl (Or.inl (Or.inr ?_)))
    rw [off, ← back]
    exact mem_image_of_mem _ (C.gate_mid hJ ht h)

end IGBlueprint.Lib.N11_4Path
