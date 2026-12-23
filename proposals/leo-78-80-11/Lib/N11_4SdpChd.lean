import IGBlueprint.Lib.N11_4SdpFnd
import IGBlueprint.Lib.S2_N11_4FirstChord
import IGBlueprint.Lib.S2_N11_4ProtectedPieces
import IGBlueprint.Lib.N8_4FinDie
import IGBlueprint.Lib.N14_1FinTrcTrfLow
import IGBlueprint.Lib.N9_4Conjugate

/-!
# Node 11.4, the departure of a walk at a boxed end: the chord

`chdD`: the first chord of the pass, with its flanks. `chd_ok`: it is a chord of `DepChord.OK` at the shape `walk s`, with constants which
do not depend on the copy, if its domain meets the box.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N11_4Sdp

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rdn IGBlueprint.Lib.N11_4Sdj
open IGBlueprint.Lib.N11_4Sde

variable {A : Scheme} {Φ : Strand A} {x y : Curve} {n : ℕ} {B : ℝ} {μ : Measure Curve} {w : Wall} {φ : SphereMap} {V : Region}

/-- The two flanks. -/
def flkD (Φ : Strand A) (x y : Curve) (t : Side) : Curve := if t = Φ.s then eta Φ.i Φ.s y else x

/-- The first chord of the pass. -/
def datD (Φ : Strand A) (w : Wall) (φ : SphereMap) : ChordData := ⟨passWord Φ.k (chartSide Φ.i Φ.s) w, φ⟩

def chdD (Φ : Strand A) (x y : Curve) (w : Wall) (φ : SphereMap) : DepChord := ⟨Φ.D₀, datD Φ w φ, flkD Φ x y⟩

/-- The two readings near the end. -/
def rdg (k : ℝ) (i : Bool) (s : Side) (u : Wall) (t : Side) : ℝ := if t = chartSide i s then -2 + wv i (endA i) u else avoid k

theorem wv_pos (hb : N11_4Sde.Boxed Φ.i Φ.a Φ.u) : 0 < wv Φ.i Φ.a Φ.u := by
  unfold N11_4Sde.Boxed at hb; unfold wv
  split_ifs at hb ⊢
  · exact hb
  · exact lt_max_of_lt_right (by linarith)

theorem rdg_gt (hk : ordinary Φ.k) (hb : N11_4Sde.Boxed Φ.i Φ.a Φ.u) (t : Side) : -2 < rdg Φ.k Φ.i Φ.s Φ.u t := by
  unfold rdg
  split_ifs
  · have : 0 < wv Φ.i (endA Φ.i) Φ.u := wv_pos hb
    linarith
  · exact N9_4.conj_avoid_gt hk

theorem side_ne {s t : Side} (h : t ≠ s) : t = s.opp := by cases s <;> cases t <;> first | rfl | exact absurd rfl h

theorem cum_dat (hw : w.valid) (t : Side) {r : ℝ} (hr : 0 ≤ r) :
    (datD Φ w φ).w.cum t r = if t = chartSide Φ.i Φ.s then -2 + w.val r else avoid Φ.k := by
  by_cases h : t = chartSide Φ.i Φ.s
  · rw [ite_eq_left h, h]; exact N7_4.passWord_cum_side hw hr
  · rw [ite_eq_right h, side_ne h]; exact N7_4.passWord_cum_opp _ _ _ hr

/-- The marks of the word are those of the wall. -/
theorem marks_dat {r : ℝ} (h : r ∈ (datD Φ w φ).w.marks) (h0 : r ≠ 0) : ∃ j, r = (chartSide Φ.i Φ.s).sign * w.pos j := by
  obtain ⟨t, m, hm, e⟩ := (N14_1FinTrcFwd.mem_marks h).resolve_left h0
  have key : ∀ m ∈ (w.change fun x => -2 + x).marks (chartSide Φ.i Φ.s), m.1 ≠ 0 → ∃ j, m.1 = (chartSide Φ.i Φ.s).sign * w.pos j := by
    intro m hm h0
    unfold Wall.marks Wall.change at hm
    simp only [List.map_map, List.mem_cons, List.mem_map, Function.comp_apply] at hm
    rcases hm with rfl | ⟨q, hq, rfl⟩
    · exact absurd rfl h0
    · obtain ⟨j, hj⟩ := List.mem_iff_get.1 hq
      exact ⟨j, by show _ * _ = _ * (w.steps.get j).1; rw [hj]⟩
  have opp : ∀ m ∈ [((0 : ℝ), avoid Φ.k)], m.1 = 0 := fun m hm => by rw [List.mem_singleton.1 hm]
  rw [← e] at h0 ⊢
  unfold datD passWord at hm
  revert hm key
  cases chartSide Φ.i Φ.s <;> cases t <;> intro hm key
  · exact key m hm h0
  · exact absurd (opp m hm) h0
  · exact absurd (opp m hm) h0
  · exact key m hm h0

/-- Near a boxed end the curve on the side of the walk lies on the wall. -/
theorem eta_flat (hb : N11_4Sde.Boxed Φ.i Φ.a Φ.u) (hy : Before Φ y) {ρ : ℝ} (hρ : Φ.h Φ.a - 40 * Φ.L ≤ ρ) :
    (eta Φ.i Φ.s y).trace ∩ Φ.a.near ρ ⊆ closure Φ.s.physicalRay := by
  rcases Bool.eq_false_or_eq_true Φ.i with hi | hi
  · unfold eta; rw [ite_eq_left hi]
    exact inter_subset_left.trans (ray_closure Φ.s)
  · unfold eta; rw [hi, ite_eq_right Bool.false_ne_true]
    have h0 : Φ.a.wallValue (Φ.p.wall Φ.s) ≤ 0 := by
      unfold N11_4Sde.Boxed at hb; rw [hi, ite_eq_right Bool.false_ne_true] at hb; exact hb.le
    have h1 := ((hy hi).2.2.1 Φ.a h0).1
    have e1 : (Φ.a.outward y).trace = y.trace := by
      cases Φ.a
      · rfl
      · exact N14_1.trace_rev_eq y
    rw [e1] at h1
    exact (inter_subset_inter_right _ (near_mono hρ)).trans h1

theorem region_dat (K : Lane Φ.a Φ.s (eta Φ.i Φ.s y) x (chartSide Φ.i Φ.s) φ V) : φ '' half = V := K.chart.1.2.2.1.image_eq

theorem dat_good (hk : ordinary Φ.k) (hb : N11_4Sde.Boxed Φ.i Φ.a Φ.u) (K : Carry Φ n B μ x y w φ V) : (datD Φ w φ).good := by
  refine ⟨(N8_4Fin.pw_ready hk _ K.valid).2 (by rw [K.start]; exact wv_pos hb), ?_, ?_⟩
  · show Extended φ half (φ '' half)
    rw [region_dat K.lane]; exact K.lane.chart
  · show φ '' half ⊆ half
    rw [region_dat K.lane]; exact K.lane.sub

theorem dil_turn (e : End) (r : ℝ) : dilation r (e.turn (pt 0)) = e.turn (pt 0) ∧ dilation r (e.turn pole) = e.turn pole := by
  have h0 : dilation r (pt 0) = pt 0 := by show pt (_ * 0) = pt 0; rw [mul_zero]
  cases e
  · exact ⟨h0, rfl⟩
  · have e1 : End.top.turn (pt 0) = pole := N17_2Ends.exchange_pt_zero
    have e2 : End.top.turn pole = pt 0 := by
      show exchange pole = pt 0
      rw [← N17_2Ends.exchange_pt_zero, N3_2.exchange_exchange]
    rw [e1, e2]; exact ⟨rfl, h0⟩

section
variable {Dm : ℝ} (B₀ : Strand.Based Φ.p Φ.L A Φ.a Φ.J₀) (ok : Φ.OK Dm)
include B₀ ok

omit B₀ in
/-- The height of the box is that of the shields. -/
theorem height_eq (w : Wall) (φ : SphereMap) : (chdD Φ x y w φ).height Φ.J₀ (.walk Φ.s) = Φ.h Φ.a := ok.tied₀.deep.symm

/-- The middle as a flank. -/
theorem mid_flank (hx : x ∈ Φ.mids false) (h : ℝ) (t : Side) : Φ.J₀.flankOK (some Φ.J₀.midPiece) t Φ.D₀ h x := by
  have hf := hx.2 Φ.a
  rw [ok.tied₀.label, ok.tied₀.height, ← B₀.at_] at hf
  have hU : Uses (Φ.J₀.A.mid Φ.J₀.i) Φ.J₀.e (zoomEnd Φ.J₀.e (Φ.D₀ + Φ.J₀.a * Φ.J₀.L) x) :=
    ⟨N11_4.half_zoom hx.1.1 _ _, N11_4.simple_zoom hx.1.1 hx.1.2.1 _ _, hf⟩
  exact ⟨hU, B₀.ok.central.midArc _ _ hU⟩

omit ok in
theorem eta_flank (H : Geo Φ) (hb : N11_4Sde.Boxed Φ.i Φ.a Φ.u) (hy : Before Φ y) : Φ.J₀.flankOK none Φ.s Φ.D₀ (Φ.h Φ.a) (eta Φ.i Φ.s y) := by
  show _ ∩ Φ.J₀.e.near (Φ.h Φ.a - 20 * Φ.J₀.L) ⊆ _
  rw [B₀.at_, B₀.len]
  exact eta_flat hb hy (by linarith [H.pos])

/-- **The first chord of the pass at a boxed end.** -/
theorem chd_ok (hk : ordinary Φ.k) (H : Geo Φ) (hb : N11_4Sde.Boxed Φ.i Φ.a Φ.u) (hx : x ∈ Φ.mids false) (K : Carry Φ n B μ x y w φ V)
    (hm : (((chdD Φ x y w φ).zoomed Φ.J₀ (.walk Φ.s)).region ∩ (Φ.J₀.box (.walk Φ.s)).F.box.area).Nonempty) :
    (chdD Φ x y w φ).OK Φ.J₀ (.walk Φ.s) (rdg Φ.k Φ.i Φ.s Φ.u) (n + 1) (2 + |B| + |avoid Φ.k|) := by
  have hy : Before Φ y := K.test
  have L0 := H.pos
  have hh := height_eq (x := x) (y := y) ok w φ
  have cl : Φ.p.clearEnds (Φ.h Φ.a - 20 * Φ.L) := clear_mono ok.clear (by linarith [deep_le H Φ.a])
  obtain ⟨v1, v2⟩ := K.val _ cl fun _ => eta_flat hb hy (by linarith)
  have hz : ∀ v : ℝ, ((chdD Φ x y w φ).zoomed Φ.J₀ (.walk Φ.s)).f (realPt v) ∈ Φ.J₀.e.near (-(20 * Φ.J₀.L)) →
      φ (realPt v) ∈ Φ.a.near (Φ.h Φ.a - 20 * Φ.L) := fun v h => by
    have h1 : dilation (Real.exp (-(Φ.J₀.e.sign * (chdD Φ x y w φ).height Φ.J₀ (.walk Φ.s)))) (φ (realPt v)) ∈ Φ.J₀.e.near (-(20 * Φ.J₀.L)) := h
    rw [zoom_mem_near, hh, B₀.at_, B₀.len] at h1
    exact h1
  refine ⟨N11_4ProtectedStroke.good_zoom (dat_good hk hb K) _ _, fun t => ⟨?_, fun r hr => ?_⟩, ?_, ?_, fun t => ?_, ?_, fun t => ?_, hm, fun t v hv h => ?_,
    fun v hv h0 h => ?_⟩
  · show ((datD Φ w φ).w.atSide t).length ≤ _
    have h1 : ((w.change fun x => -2 + x).marks (chartSide Φ.i Φ.s)).length ≤ n + 1 := by
      simp only [Wall.marks, Wall.change, List.length_cons, List.length_map]
      exact Nat.succ_le_succ K.bdd.1
    unfold datD passWord
    revert h1
    cases chartSide Φ.i Φ.s <;> cases t <;> intro h1
    · exact h1
    · exact Nat.succ_le_succ (Nat.zero_le _)
    · exact Nat.succ_le_succ (Nat.zero_le _)
    · exact h1
  · show |(datD Φ w φ).w.cum t r| ≤ _
    rw [cum_dat K.valid t hr]
    have a1 := K.bdd.2 r hr
    have a2 := abs_nonneg (avoid Φ.k); have a3 := abs_nonneg B; have a4 := le_abs_self B
    split_ifs
    · rw [abs_le] at a1 ⊢; constructor <;> linarith [a1.1, a1.2]
    · linarith
  · show dilation _ (φ (pt 0)) = _
    rw [K.lane.launch, ← B₀.at_]; exact (dil_turn _ _).1
  · show dilation _ (φ pole) = _
    rw [K.lane.goal, ← B₀.at_]; exact (dil_turn _ _).2
  · rw [hh]
    by_cases ht : t = Φ.s
    · have e1 : Φ.J₀.flank (.walk Φ.s) t = none := ite_eq_left ht
      have e2 : (chdD Φ x y w φ).c t = eta Φ.i Φ.s y := ite_eq_left ht
      rw [e1, e2, ht]; exact eta_flank B₀ H hb hy
    · have e1 : Φ.J₀.flank (.walk Φ.s) t = some Φ.J₀.midPiece := ite_eq_right ht
      have e2 : (chdD Φ x y w φ).c t = x := ite_eq_right ht
      rw [e1, e2]; exact mid_flank B₀ ok hx _ _
  · show IsComp (half \ ⋃ t, (flkD Φ x y t).trace) (φ '' half)
    have e1 : (⋃ t, (flkD Φ x y t).trace) = (eta Φ.i Φ.s y).trace ∪ x.trace := by
      ext q
      simp only [mem_iUnion, mem_union]
      constructor
      · rintro ⟨t, ht⟩
        unfold flkD at ht
        split_ifs at ht
        exacts [Or.inl ht, Or.inr ht]
      · rintro (h | h)
        · exact ⟨Φ.s, by unfold flkD; rw [ite_eq_left rfl]; exact h⟩
        · exact ⟨Φ.s.opp, by unfold flkD; rw [ite_eq_right (by cases Φ.s <;> decide)]; exact h⟩
    rw [e1, region_dat K.lane]; exact K.lane.comp
  · show bank φ t ⊆ (flkD Φ x y (departSide Φ.J₀.e t)).trace
    rw [B₀.at_]
    have ot : ∀ c : Curve, c.openTrace ⊆ c.trace := fun c => image_mono Ioo_subset_Icc_self
    have hs := K.lane.side
    have opp : ∀ r : Side, departSide Φ.a r.opp = (departSide Φ.a r).opp := fun r => by unfold departSide; split_ifs <;> rfl
    by_cases ht : t = chartSide Φ.i Φ.s
    · rw [ht, hs, K.lane.bank_wall]
      unfold flkD; rw [ite_eq_left rfl]; exact ot _
    · rw [side_ne ht, opp, hs, K.lane.bank_mid]
      unfold flkD; rw [ite_eq_right (by cases Φ.s <;> decide)]; exact ot _
  · have hv0 : 0 < t.sign * v := hv
    have habs : |v| = t.sign * v := by
      cases t
      · have : 0 < -1 * v := hv0
        show |v| = -1 * v
        rw [abs_of_neg (by linarith)]; ring
      · have : 0 < 1 * v := hv0
        show |v| = 1 * v
        rw [abs_of_pos (by linarith)]; ring
    show (datD Φ w φ).w.cum t |v| = _
    rw [cum_dat K.valid t (abs_nonneg v)]
    unfold rdg
    by_cases ht : t = chartSide Φ.i Φ.s
    · rw [ite_eq_left ht, ite_eq_left ht, v1 |v| (habs ▸ hv0) ?_]
      · rfl
      · have : (chartSide Φ.i Φ.s).sign * |v| = v := by
          rw [← ht, habs, ← mul_assoc, show t.sign * t.sign = 1 by cases t <;> norm_num [Side.sign, Side.select], one_mul]
        rw [this]; exact hz v h
    · rw [ite_eq_right ht, ite_eq_right ht]
  · obtain ⟨j, hj⟩ := marks_dat hv h0
    have := hz v h
    rw [hj] at this
    exact v2 j this

end

end IGBlueprint.Lib.N11_4Sdp
