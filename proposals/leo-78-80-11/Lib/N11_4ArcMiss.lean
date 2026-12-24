import IGBlueprint.Lib.N11_4ArcEnd
import IGBlueprint.Lib.N10_9MsFin
import IGBlueprint.Lib.N7_3Pocket
import IGBlueprint.Lib.N10_9CtFinFlat
import IGBlueprint.Lib.N62_6FinGlu
import IGBlueprint.Lib.N11_3FinSeg
import IGBlueprint.Lib.N14_1RecordLimit
import IGBlueprint.Lib.S2_N11_4CutGeom
import IGBlueprint.Lib.N17_2Raw

/-!
# Node 11.4: an arc of a middle chord misses every path with the same record

Given one arc `m` of `x`, the tip is off the flanks, and `m` misses the path of every chord `y`
with the same record.  The path of `y` before the first `v` follows the broad tube.  Its first
patch is kept away by `center₀`, its last one by `Staged`, the others by `OffTube`.
-/

set_option autoImplicit false
set_option linter.style.header false
set_option linter.style.longLine false

noncomputable section

open MeasureTheory Set Filter Topology Complex

namespace IGBlueprint
namespace Lib.N11_4F

open IGBlueprint.Lib.N11_4

/-! ### Levels, measured towards an end -/

theorem dil_half_pt {z : Sph} (hz : z ∈ half) (s : ℝ) :
    ∃ w : ℂ, 0 < w.im ∧ z = pt w ∧ dilation (Real.exp s) z = pt ((Real.exp s : ℂ) * w) ∧
      dilation (Real.exp s) z ∈ half := by
  obtain ⟨w, hw, rfl⟩ := hz
  have e : dilation (Real.exp s) (pt w) = pt ((Real.exp s : ℂ) * w) := N6_5.dilation_pt _ _
  refine ⟨w, hw, rfl, e, ?_⟩
  rw [e]
  refine ⟨_, ?_, rfl⟩
  show 0 < ((Real.exp s : ℂ) * w).im
  rw [Complex.im_ofReal_mul]
  exact mul_pos (Real.exp_pos _) hw

theorem dil_comp {z : Sph} (hz : z ∈ half) (s t : ℝ) :
    dilation (Real.exp s) (dilation (Real.exp t) z) = dilation (Real.exp (s + t)) z := by
  obtain ⟨w, -, rfl⟩ := hz
  have d : ∀ r : ℝ, ∀ u : ℂ, dilation r (pt u) = pt ((r : ℂ) * u) := fun r u => N6_5.dilation_pt r u
  rw [d, d, d, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]

theorem dil_zero {z : Sph} (hz : z ∈ half) : dilation (Real.exp 0) z = z := by
  obtain ⟨w, -, rfl⟩ := hz
  rw [Real.exp_zero]
  have e : dilation 1 (pt w) = pt (((1 : ℝ) : ℂ) * w) := N6_5.dilation_pt _ _
  rw [e, Complex.ofReal_one, one_mul]

theorem mem_near_iff (e : End) (d : ℝ) {z : Sph} (hz : z ∈ half) : z ∈ e.near d ↔ d < e.sign * level z := by
  obtain ⟨w, hw, rfl⟩ := hz
  have hw0 : w ≠ 0 := by
    rintro rfl
    exact lt_irrefl (0 : ℝ) hw
  have lw : ∀ u : ℂ, level (pt u) = Real.log ‖u‖ := fun _ => rfl
  have low_iff : ∀ u : ℂ, u ≠ 0 → ∀ h : ℝ, low h (pt u) ↔ Real.log ‖u‖ < h := by
    intro u hu h
    constructor
    · rintro (k | ⟨-, k⟩)
      · exact absurd (OnePoint.coe_injective k) hu
      · exact k
    · exact fun k => Or.inr ⟨pt_ne_pole u, k⟩
  cases e
  · have t : End.turn .bottom (pt w) = pt w := by
      unfold End.turn
      rw [if_pos rfl]
      rfl
    show low (-d) (End.turn .bottom (pt w)) ↔ d < (-1) * level (pt w)
    rw [t, low_iff w hw0, lw]
    constructor <;> intro k <;> linarith
  · have t : End.turn .top (pt w) = pt (-w⁻¹) := by
      unfold End.turn
      rw [if_neg (by decide)]
      rw [N17_2Raw.exchange_pt hw0]
      congr 1
      push_cast
      ring
    show low (-d) (End.turn .top (pt w)) ↔ d < 1 * level (pt w)
    rw [t, low_iff _ (neg_ne_zero.2 (inv_ne_zero hw0)), lw, norm_neg, norm_inv, Real.log_inv]
    constructor <;> intro k <;> linarith

/-- A move towards the end adds the offset to the level. -/
theorem depth_dil (e : End) (m : ℝ) {z : Sph} (hz : z ∈ half) :
    e.sign * level (dilation (Real.exp (e.sign * m)) z) = e.sign * level z + m := by
  obtain ⟨w, hw, hzw, hd, -⟩ := dil_half_pt hz (e.sign * m)
  have hw0 : w ≠ 0 := by
    rintro rfl
    exact lt_irrefl (0 : ℝ) hw
  have h : level (dilation (Real.exp (e.sign * m)) z) = e.sign * m + level z := by
    rw [hd, hzw]
    show Real.log ‖(Real.exp (e.sign * m) : ℂ) * w‖ = e.sign * m + Real.log ‖w‖
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.log_mul (Real.exp_ne_zero _) (norm_ne_zero_iff.2 hw0), Real.log_exp]
  have s2 : e.sign * e.sign = 1 := by
    cases e <;> simp [End.sign]
  rw [h, mul_add, ← mul_assoc, s2, one_mul, add_comm]

theorem depth_box (e : End) {B : EndBox} (hB : B.valid) {L : ℝ} (hA : B.area ⊆ band 0 (L / 2)) {z : Sph}
    (hz : z ∈ B.area) : -(L / 2) ≤ e.sign * level z ∧ e.sign * level z ≤ L / 2 := by
  have hzh : z ∈ half := hB.2.2 hz
  obtain ⟨w, hw, rfl⟩ := hzh
  have hw0 : w ≠ 0 := by
    rintro rfl
    exact lt_irrefl (0 : ℝ) hw
  have h := hA hz
  have h0 : pt w ≠ pt 0 := fun k => hw0 (OnePoint.coe_injective k)
  have h1 : level (pt w) ≤ L / 2 := by
    refine not_lt.1 fun k => h.1 (Or.inr ⟨h0, ?_⟩)
    rwa [zero_add]
  have h2 : -(L / 2) ≤ level (pt w) := by
    refine not_lt.1 fun k => h.2 (Or.inr ⟨pt_ne_pole w, ?_⟩)
    rwa [zero_sub]
  cases e
  · show -(L / 2) ≤ (-1) * level (pt w) ∧ (-1) * level (pt w) ≤ L / 2
    constructor <;> linarith
  · show -(L / 2) ≤ 1 * level (pt w) ∧ 1 * level (pt w) ≤ L / 2
    constructor <;> linarith

/-! ### Curves, tubes and boxes -/

theorem part_trace_eq (c : Curve) {a b : ℝ} (ha : a ∈ unitInterval) (hb : b ∈ unitInterval) (hab : a ≤ b) :
    (c.part a b).trace = c.run '' Icc a b := by
  have e : c.part a b = N11_3Fin.seg c.run a b := rfl
  rw [e, N11_3Fin.seg_trace (N11_3Fin.run_cont c) ha hb, uIcc_of_le hab]

theorem mem_patch {T : Tube} (hv : T.valid) {c : Curve} (h : T.follows c) {q : Sph} (hq : q ∈ c.trace) :
    ∃ i < T.n, q ∈ T.patch i := by
  classical
  obtain ⟨a, ⟨h0, h1, hm⟩, hp⟩ := h
  have mono : ∀ j, j ≤ T.n → ∀ i, i ≤ j → a i ≤ a j := by
    intro j
    induction j with
    | zero =>
      intro _ i hi
      rw [Nat.le_zero.1 hi]
    | succ j ih =>
      intro hj i hi
      rcases Nat.lt_or_ge i (j + 1) with k | k
      · exact (ih (by omega) i (by omega)).trans (hm j (by omega))
      · rw [le_antisymm hi k]
  have mem : ∀ i, i ≤ T.n → a i ∈ unitInterval := by
    intro i hi
    refine ⟨?_, ?_⟩
    · rw [← h0]; exact mono i hi 0 (Nat.zero_le _)
    · rw [← h1]; exact mono T.n le_rfl i hi
  obtain ⟨u, hu, rfl⟩ := hq
  have ex : ∃ k, u ≤ a k := ⟨T.n, by rw [h1]; exact hu.2⟩
  set k := Nat.find ex with hk
  have hku : u ≤ a k := Nat.find_spec ex
  have hkn : k ≤ T.n := Nat.find_min' ex (by rw [h1]; exact hu.2)
  have key : ∀ i < T.n, a i ≤ u → u ≤ a (i + 1) → c.run u ∈ T.patch i := by
    intro i hi l r
    refine hp i hi ?_
    rw [part_trace_eq c (mem i hi.le) (mem (i + 1) hi) (hm i hi)]
    exact ⟨u, ⟨l, r⟩, rfl⟩
  rcases Nat.eq_zero_or_pos k with k0 | kp
  · refine ⟨0, hv.1, key 0 hv.1 (by rw [h0]; exact hu.1) ?_⟩
    have : u ≤ a 0 := k0 ▸ hku
    exact this.trans (hm 0 hv.1)
  · have hlt : a (k - 1) < u := not_le.1 (Nat.find_min ex (by omega))
    have e : k - 1 + 1 = k := by omega
    refine ⟨k - 1, by omega, key (k - 1) (by omega) hlt.le ?_⟩
    rw [e]
    exact hku

theorem toW_split {E : EndBox} (hE : E.valid) (z : Curve) :
    (E.toW z).trace = (E.toV z).trace ∪ (E.crossing z).trace := by
  obtain ⟨T, σ, c, -, -⟩ := N11_3Fin.exists_cut hE z
  have hz := N11_3Fin.run_cont z
  have hσ : σ ∈ unitInterval := ⟨c.σ_mem.1, c.σ_mem.2.trans c.T_mem.2⟩
  rw [c.toV, c.cross, c.toW, N11_3Fin.seg_trace hz N11_3Fin.I0 c.T_mem, N11_3Fin.seg_trace hz N11_3Fin.I0 hσ,
    N11_3Fin.seg_trace hz hσ c.T_mem, uIcc_of_le c.T_mem.1, uIcc_of_le c.σ_mem.1, uIcc_of_le c.σ_mem.2,
    ← image_union, Icc_union_Icc_eq_Icc c.σ_mem.1 c.σ_mem.2]

theorem toV_fromV_cover {E : EndBox} (hE : E.valid) (z : Curve) :
    z.trace ⊆ (E.toV z).trace ∪ (E.fromV z).trace := by
  obtain ⟨T, σ, c, -, -⟩ := N11_3Fin.exists_cut hE z
  have hz := N11_3Fin.run_cont z
  have hσ : σ ∈ unitInterval := ⟨c.σ_mem.1, c.σ_mem.2.trans c.T_mem.2⟩
  have hf : E.fromV z = N11_3Fin.seg z.run σ 1 := by
    unfold EndBox.fromV
    rw [c.toV]
    have h := N11_3Fin.seg_after (F := z.run) hz N11_3Fin.I0 N11_3Fin.I1 hσ
    rw [← N11_3Fin.seg_run z, show (0 : ℝ) + (1 - 0) * σ = σ by ring] at h
    exact h
  rw [hf, c.toV, N11_3Fin.seg_trace hz N11_3Fin.I0 hσ, N11_3Fin.seg_trace hz hσ N11_3Fin.I1,
    uIcc_of_le c.σ_mem.1, uIcc_of_le hσ.2, ← image_union, Icc_union_Icc_eq_Icc hσ.1 hσ.2]
  exact Subset.rfl

/-- Off the exterior side of the box, an open set within `|im| ≤ 2` is interior to the middle. -/
theorem mem_core {E : EndBox} (hE : E.valid) {W : Set Sph} (hW : IsOpen W)
    (hsub : W ⊆ E.F '' {z ∈ EndBox.frame | |z.im| ≤ 2}) {q : Sph} (hq : q ∈ W)
    (hqx : q ∉ E.F '' {z ∈ EndBox.frame | 1/2 ≤ z.re ∧ |z.im| ≤ 2}) :
    q ∈ interior (E.F '' {z ∈ EndBox.frame | z.re ≤ 3/2 ∧ |z.im| ≤ 2}) := by
  set C : Set ℂ := {z ∈ EndBox.frame | 3/2 ≤ z.re ∧ |z.im| ≤ 2} with hC
  have cC : IsCompact C := by
    have e : C = EndBox.frame ∩ ({z : ℂ | 3/2 ≤ z.re} ∩ {z : ℂ | |z.im| ≤ 2}) := rfl
    rw [e]
    exact N11_4Cut.isCompact_frame.inter_right ((isClosed_le continuous_const Complex.continuous_re).inter
      (isClosed_le (continuous_abs.comp Complex.continuous_im) continuous_const))
  have cl : IsClosed (E.F '' C) := (cC.image_of_continuousOn (hE.1.mono fun z hz => hz.1)).isClosed
  refine interior_maximal (t := W ∩ (E.F '' C)ᶜ) ?_ (hW.inter cl.isOpen_compl) ⟨hq, fun k => hqx ?_⟩
  · rintro w ⟨hw, hwC⟩
    obtain ⟨z, ⟨hzf, hzi⟩, rfl⟩ := hsub hw
    refine ⟨z, ⟨hzf, le_of_not_ge fun k => hwC ⟨z, ⟨hzf, k, hzi⟩, rfl⟩, hzi⟩, rfl⟩
  · obtain ⟨z, ⟨hzf, hzr, hzi⟩, e⟩ := k
    exact ⟨z, ⟨hzf, by linarith, hzi⟩, e⟩

/-- A point of a curve which starts in `K`, not too far on the near side, lies on the initial part. -/
theorem mem_start {K : Set Curve} {e : End} {L : ℝ} {g : Curve}
    (h : startIn K e (20 * L) (15 * L) g) {p : Sph} (hp : p ∈ g.trace) (hph : p ∈ half)
    (hl : -(15 * L) < e.sign * level p) :
    ∃ c ∈ K, p ∈ c.trace := by
  obtain ⟨t, ht, hK, -, haft⟩ := h
  obtain ⟨u, hu, rfl⟩ := hp
  refine ⟨_, hK, ?_⟩
  rw [part_trace_eq g N11_3Fin.I0 ht ht.1]
  refine ⟨u, ⟨hu.1, le_of_not_ge fun k => haft u ⟨k, hu.2⟩ ?_⟩, rfl⟩
  exact (mem_near_iff e _ hph).2 hl

/-! ### The box of a junction -/

theorem box_facts {J : Junction} (hJ : J.OK) {κ : Shape} (hκ : J.allows κ) :
    (∃ n : ℝ, 8 ≤ n ∧ Through (J.box κ).X.broad J.e J.L n) ∧ Inner (J.box κ).F ∧
      (J.box κ).F.box = (J.box κ).X.B ∧ (J.box κ).F.outer = (J.box κ).X.broad ∧
      (J.box κ).X.B.area ⊆ band 0 (J.L / 2) ∧ N11_4R.boxValid (J.box κ).F J.N J.H ∧
      (J.box κ).X.broad.valid ∧
      ∀ c ∈ (J.box κ).K, OffTube J.e 0 (J.box κ).X.broad 1 c ∧ Staged J.e J.L c := by
  have mid : (∃ n : ℝ, 8 ≤ n ∧ Through J.midPiece.X.broad J.e J.L n) ∧ Inner J.midPiece.F ∧
      J.midPiece.F.box = J.midPiece.X.B ∧ J.midPiece.F.outer = J.midPiece.X.broad ∧
      J.midPiece.X.B.area ⊆ band 0 (J.L / 2) ∧ N11_4R.boxValid J.midPiece.F J.N J.H ∧
      J.midPiece.X.broad.valid ∧
      ∀ c ∈ J.midPiece.K, OffTube J.e 0 J.midPiece.X.broad 1 c ∧ Staged J.e J.L c := by
    have lb := hJ.models.midBox J.i
    have v := hJ.valid.1 J.i
    refine ⟨⟨8, le_rfl, (hJ.models.midThrough J.i).1⟩, hJ.models.midInner J.i, lb.box, lb.outer, v.2.1,
      lb.valid, v.2.2.2.1, fun c hc => ?_⟩
    have h := (hJ.central.midCompact J.i).2 c hc
    exact ⟨h.2.2.1, h.2.2.2.2.1⟩
  cases κ with
  | redraw => exact mid
  | free => exact mid
  | walk s =>
    have hs : J.e.wallValue (J.p.wall s) ≠ 0 := hκ
    have lb := hJ.models.edgeBox J.h s hs
    have v := hJ.valid.2.1 J.h s hs
    refine ⟨⟨12, by norm_num, hJ.models.edgeThrough J.h s hs⟩, hJ.models.edgeInner J.h s hs, lb.box, lb.outer,
      v.2.1, lb.valid, v.2.2.2.1, fun c hc => ?_⟩
    have h := (hJ.central.edgeCompact J.h s hs).2 c hc
    exact ⟨h.2.2.1, h.2.2.2.1⟩

/-! ### The tip -/

variable {J₀ J₁ : Junction} {κ : Shape} {x y : MidChord}
  {r₀ r₁ : Side → ℝ} {ρ : Side → Sph → ℝ} {N₀ : ℕ} {B₀ : ℝ}

theorem cross_crosses (hJ : J₀.OK) (hκ : J₀.allows κ) (hx : x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀) :
    N11_4R.Crosses (J₀.box κ).F.box (x.cross J₀ κ) := by
  obtain ⟨-, -, -, -, -, hv, -, -⟩ := box_facts hJ hκ
  obtain ⟨-, -, -, -, -, -, -, hK, -⟩ := hv
  exact hK _ hx.front.2.2.1

/-- The tip in the coordinates of the box. -/
theorem tip_facts (hJ : J₀.OK) (hκ : J₀.allows κ) (hx : x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀) :
    (x.cross J₀ κ).finish ∈ (J₀.box κ).F.box.area ∧ (J₀.box κ).F.box.area ⊆ half ∧
      x.P.finish = dilation (Real.exp (J₀.e.sign * x.height₀ J₀ κ)) (x.cross J₀ κ).finish ∧
      x.P.finish ∈ half ∧ -(J₀.L / 2) ≤ J₀.e.sign * level (x.cross J₀ κ).finish ∧
      J₀.e.sign * level (x.cross J₀ κ).finish ≤ J₀.L / 2 := by
  obtain ⟨-, -, hbox, -, hA, hv, -, -⟩ := box_facts hJ hκ
  have hE : (J₀.box κ).F.box.valid := hv.1
  have hc := cross_crosses hJ hκ hx
  have hz : (x.cross J₀ κ).finish ∈ (J₀.box κ).F.box.area := by
    obtain ⟨z, hz, e⟩ := hc.2.2.1
    exact ⟨z, hz.1, e⟩
  have hzh := hE.2.2 hz
  set D := Real.exp (J₀.e.sign * x.height₀ J₀ κ) with hD
  have hback : x.P.finish = dilation D (x.cross J₀ κ).finish := by
    have e : dilation (Real.exp (-(J₀.e.sign * x.height₀ J₀ κ))) x.P.finish = (x.cross J₀ κ).finish :=
      (cross_finish hx).symm
    have k : ∀ p : Sph, dilation D (dilation (Real.exp (-(J₀.e.sign * x.height₀ J₀ κ))) p) = p := by
      intro p
      rw [Real.exp_neg]
      exact N5_3Fin.dil_dil (Real.exp_pos _).ne' p
    rw [← e, k]
  have hPh : x.P.finish ∈ half := by
    rw [hback]
    obtain ⟨-, -, -, -, h⟩ := dil_half_pt hzh (J₀.e.sign * x.height₀ J₀ κ)
    exact h
  have d := depth_box J₀.e (B := (J₀.box κ).F.box) hE (L := J₀.L) (hbox ▸ hA) hz
  exact ⟨hz, hE.2.2, hback, hPh, d.1, d.2⟩

/-- An arc puts the tip on a member of the compact family of the box. -/
theorem tip_member (hJ : J₀.OK) (hκ : J₀.allows κ) (hx : x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀) {m : Curve}
    (hm : x.Arc J₀ J₁ κ m) : ∃ c ∈ (J₀.box κ).K, (x.cross J₀ κ).finish ∈ c.trace := by
  obtain ⟨-, -, hbox, -, hA, hv, -, -⟩ := box_facts hJ hκ
  have hE : (J₀.box κ).F.box.valid := hv.1
  have hc := cross_crosses hJ hκ hx
  set C := x.cross J₀ κ with hC
  set mu := zoomEnd J₀.e (x.height₀ J₀ κ) m with hmu
  have hjoin : C.finish = mu.start := by
    have e : mu.start = dilation (Real.exp (-(J₀.e.sign * x.height₀ J₀ κ))) m.start :=
      N62_6Fin.start_map' (N17_2Rev.continuous_dilation (Real.exp_pos _)).continuousOn
    rw [e, hm.start, hx.tip]
    exact cross_finish hx
  obtain ⟨s, hs, hpre⟩ := N10_9Fin.prefix_join hjoin
  set g := C.join mu with hg
  obtain ⟨t, ht, hK, hfar, -⟩ := hm.central₀
  change g.part 0 t ∈ (J₀.box κ).K at hK
  change g.run t ∉ J₀.e.near (-(20 * J₀.L)) at hfar
  have hst : s ≤ t := by
    refine le_of_not_gt fun k => hfar ?_
    have h1 : g.run t ∈ C.trace := by
      rw [← hpre, part_trace_eq g N11_3Fin.I0 hs hs.1]
      exact ⟨t, ⟨ht.1, k.le⟩, rfl⟩
    have h2 : g.run t ∈ (J₀.box κ).F.box.area := by
      obtain ⟨z, hz, e⟩ := hc.2.2.2 h1
      exact ⟨z, hz.1.1, e⟩
    have d := depth_box J₀.e (B := (J₀.box κ).F.box) hE (L := J₀.L) (hbox ▸ hA) h2
    refine (mem_near_iff _ _ (hE.2.2 h2)).2 ?_
    have := hJ.pos
    linarith [d.1]
  refine ⟨_, hK, ?_⟩
  have e : C.finish = g.run s := by
    rw [← hpre]
    exact N31_6.finish_part _ _ _
  rw [part_trace_eq g N11_3Fin.I0 ht ht.1, e]
  exact ⟨s, ⟨hs.1, hst⟩, rfl⟩

/-- **The flanks stay off the tip**, as soon as there is an arc. -/
theorem tip_off_of_arc (hJ : J₀.OK) (hκ : J₀.allows κ) (hx : x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀) {m : Curve}
    (hm : x.Arc J₀ J₁ κ m) : x.P.finish ∉ ⋃ t, (x.c t).trace := by
  intro hmem
  obtain ⟨t, ht⟩ := mem_iUnion.1 hmem
  obtain ⟨hz0, hAh, hback, hPh, d1, d2⟩ := tip_facts hJ hκ hx
  obtain ⟨c', hc'K, hzc⟩ := tip_member hJ hκ hx hm
  obtain ⟨-, -, hbox, -, -, -, -, -⟩ := box_facts hJ hκ
  have hL := hJ.pos
  set z0 := (x.cross J₀ κ).finish with hz0d
  have hz0h : z0 ∈ half := hAh hz0
  have hz0B : z0 ∈ (J₀.box κ).X.B.area := hbox ▸ hz0
  have hfl := hx.flanks₀ t
  cases hfk : J₀.flank κ t with
  | none =>
    rw [hfk] at hfl
    have hnear : x.P.finish ∈ J₀.e.near (x.height₀ J₀ κ - 20 * J₀.L) := by
      refine (mem_near_iff _ _ hPh).2 ?_
      have e : J₀.e.sign * level x.P.finish = J₀.e.sign * level z0 + x.height₀ J₀ κ := by
        rw [hback]
        exact depth_dil _ _ hz0h
      rw [e]
      linarith
    exact N10_9Fin.ray_not_half (hfl ⟨ht, hnear⟩) hPh
  | some P =>
    rw [hfk] at hfl
    obtain ⟨hU, hS⟩ := hfl
    set f := zoomEnd J₀.e (x.D₀ + P.off) (x.c t) with hf
    set z1 := dilation (Real.exp (-(J₀.e.sign * (x.D₀ + P.off)))) x.P.finish with hz1
    set μ : ℝ := (J₀.box κ).off - P.off with hμ
    have hz1z0 : z1 = dilation (Real.exp (J₀.e.sign * μ)) z0 := by
      rw [hz1, hback, dil_comp hz0h]
      congr 2
      rw [hμ, MidChord.height₀]
      ring
    have hz1h : z1 ∈ half := by
      rw [hz1z0]
      obtain ⟨-, -, -, -, h⟩ := dil_half_pt hz0h (J₀.e.sign * μ)
      exact h
    have hz1d : J₀.e.sign * level z1 = J₀.e.sign * level z0 + μ := by
      rw [hz1z0]
      exact depth_dil _ _ hz0h
    have ha1 : (J₀.a : ℝ) ≤ 1 := by exact_mod_cast hJ.small.1
    have hb1 : (J₀.b : ℝ) ≤ 1 := by exact_mod_cast hJ.small.2.1
    have ha0 : (0 : ℝ) ≤ J₀.a := Nat.cast_nonneg _
    have hmax : ((max J₀.a J₀.b : ℕ) : ℝ) ≤ 1 := by exact_mod_cast max_le hJ.small.1 hJ.small.2.1
    have ham : (J₀.a : ℝ) ≤ ((max J₀.a J₀.b : ℕ) : ℝ) := by exact_mod_cast le_max_left _ _
    have hz1f : z1 ∈ (J₀.e.outward f).trace := by
      have h1 : z1 ∈ f.trace := by
        have e : f.trace = dilation (Real.exp (-(J₀.e.sign * (x.D₀ + P.off)))) '' (x.c t).trace :=
          N62_6Fin.trace_map' (N17_2Rev.continuous_dilation (Real.exp_pos _)).continuousOn
        rw [e]
        exact ⟨_, ht, rfl⟩
      unfold End.outward
      split
      · exact h1
      · rw [N14_1.trace_rev_eq]; exact h1
    -- the box of the flank
    have flankbox : ∀ A : ArcLabel, A.B.valid → ∀ (K : Set Curve),
        startIn K J₀.e (20 * J₀.L) (15 * J₀.L) (centralPart A J₀.e f) → A.uses J₀.e false f →
        -(3 * J₀.L / 2) ≤ J₀.e.sign * level z1 → J₀.e.sign * level z1 ≤ 3 * J₀.L / 2 →
        A.broad.valid → ∀ n : ℝ, 8 ≤ n → Through A.broad J₀.e J₀.L n →
        ∀ y' ∈ K, (∀ c ∈ K, z1 ∈ c.trace → False) →
          (∀ i, i + 1 < A.broad.n → z1 ∈ A.broad.patch i → False) → False := by
      intro A hAB K hSt hUs l1 l2 hbv n hn hT y' hy' hcen hpat
      rcases toV_fromV_cover hAB (J₀.e.outward f) hz1f with h | h
      · have hfol : A.broad.follows (A.B.toV (J₀.e.outward f)).rev := hUs.2.2
        obtain ⟨i, hi, hp⟩ := mem_patch hbv hfol (q := z1) (by rw [N14_1.trace_rev_eq]; exact h)
        rcases Nat.lt_or_ge (i + 1) A.broad.n with k | k
        · exact hpat i k hp
        have e : A.broad.n - 1 = i := by omega
        have h7 := hT.ends.2.2.1 (show z1 ∈ A.broad.patch (A.broad.n - 1) ∩ closure half from
          ⟨e.symm ▸ hp, subset_closure hz1h⟩)
        have := (mem_near_iff _ _ hz1h).1 h7
        nlinarith
      · obtain ⟨c, hc, hcz⟩ := mem_start (g := A.B.fromV (J₀.e.outward f)) hSt h hz1h (by linarith)
        exact hcen c hc hcz
    cases κ with
    | free => cases hfk
    | redraw =>
      change (if J₀.e.wallValue (J₀.p.wall t) ≠ 0 then some (J₀.edgePiece t) else none) = some P at hfk
      split_ifs at hfk with hs
      obtain rfl := Option.some.inj hfk
      have eμ : μ = (J₀.a : ℝ) * J₀.L - ((max J₀.a J₀.b : ℕ) : ℝ) * J₀.L := rfl
      have μ1 : -J₀.L ≤ μ := by rw [eμ]; nlinarith
      have μ2 : μ ≤ 0 := by rw [eμ]; nlinarith
      have v := hJ.valid.2.1 J₀.h t hs
      have hS' := hS
      obtain ⟨ty, -, hy', -⟩ := hS'
      have mix := hJ.central.mixed J₀.i J₀.h J₀.j J₀.a J₀.b hJ.fits t hs c' hc'K
      refine flankbox (J₀.A.edge J₀.h t) v.1 (J₀.edgeK J₀.h t) hS hU.2.2
        (by rw [hz1d]; linarith) (by rw [hz1d]; linarith) v.2.2.2.1 12 (by norm_num)
        (hJ.models.edgeThrough J₀.h t hs) _ hy' (fun c hc hcz => ?_) (fun i hi hp => ?_)
      · have h := (mix c hc).2.2.2.2.2
        refine Set.disjoint_left.1 h hcz ?_
        rw [hz1z0, eμ]
        exact ⟨z0, hz0B, rfl⟩
      · have h := (mix _ hy').2.1 i (Nat.zero_le _) hi
        refine Set.disjoint_left.1 h (subset_closure (?_ : z1 ∈ _)) ?_
        · refine ⟨z1, hp, ?_⟩
          rw [mul_zero]
          exact dil_zero hz1h
        · have e : (movedTo J₀.e μ c').trace = dilation (Real.exp (J₀.e.sign * μ)) '' c'.trace :=
            N62_6Fin.trace_map' (N17_2Rev.continuous_dilation (Real.exp_pos _)).continuousOn
          rw [← eμ, e, hz1z0]
          exact ⟨z0, hzc, rfl⟩
    | walk s =>
      change (if t = s then none else some J₀.midPiece) = some P at hfk
      split_ifs at hfk with hts
      obtain rfl := Option.some.inj hfk
      have hs : J₀.e.wallValue (J₀.p.wall s) ≠ 0 := hκ
      set ν : ℝ := (J₀.a : ℝ) * J₀.L - ((max J₀.a J₀.b : ℕ) : ℝ) * J₀.L with hν
      have eμ : μ = -ν := by
        show ((max J₀.a J₀.b : ℕ) : ℝ) * J₀.L - (J₀.a : ℝ) * J₀.L = -ν
        rw [hν]; ring
      have ν1 : -J₀.L ≤ ν := by rw [hν]; nlinarith
      have ν2 : ν ≤ 0 := by rw [hν]; nlinarith
      have hz01 : dilation (Real.exp (J₀.e.sign * ν)) z1 = z0 := by
        rw [hz1z0, dil_comp hz0h, eμ, show J₀.e.sign * ν + J₀.e.sign * -ν = 0 by ring]
        exact dil_zero hz0h
      have v := hJ.valid.1 J₀.i
      have hS' := hS
      obtain ⟨tx, -, hx', -⟩ := hS'
      have mix := hJ.central.mixed J₀.i J₀.h J₀.j J₀.a J₀.b hJ.fits s hs
      refine flankbox (J₀.A.mid J₀.i) v.1 (J₀.midK J₀.i) hS hU.2.2
        (by rw [hz1d]; linarith) (by rw [hz1d]; linarith) v.2.2.2.1 8 le_rfl
        (hJ.models.midThrough J₀.i).1 _ hx' (fun c hc hcz => ?_) (fun i hi hp => ?_)
      · have h := (mix c hc c' hc'K).2.2.2.2.1
        have e : (movedTo J₀.e ν c).trace = dilation (Real.exp (J₀.e.sign * ν)) '' c.trace :=
          N62_6Fin.trace_map' (N17_2Rev.continuous_dilation (Real.exp_pos _)).continuousOn
        refine Set.disjoint_left.1 h (?_ : z0 ∈ _) ?_
        · rw [← hν, e, ← hz01]
          exact ⟨z1, hcz, rfl⟩
        · refine ⟨z0, ?_, ?_⟩
          · exact hz0B
          · rw [mul_zero]
            exact dil_zero hz0h
      · have h := (mix _ hx' c' hc'K).2.2.1 i (Nat.zero_le _) hi
        refine Set.disjoint_left.1 h (subset_closure ?_) hzc
        exact ⟨z1, hp, by rw [← hν]; exact hz01⟩

/-! ### The arc misses the other path -/

theorem past_trace (c : Curve) (e : End) (h : ℝ) :
    (zoomEnd e h c).trace = dilation (Real.exp (-(e.sign * h))) '' c.trace :=
  N62_6Fin.trace_map' (N17_2Rev.continuous_dilation (Real.exp_pos _)).continuousOn

/-- The path in the coordinates of the box: the part before the first `v`, then the crossing. -/
theorem past_split (hJ : J₀.OK) (hκ : J₀.allows κ) (hx : x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀) :
    (x.past J₀ κ).trace = ((J₀.box κ).F.box.toV (x.past J₀ κ)).trace ∪ (x.cross J₀ κ).trace := by
  obtain ⟨-, -, -, -, -, hv, -, -⟩ := box_facts hJ hκ
  have h := toW_split (E := (J₀.box κ).F.box) hv.1 (x.past J₀ κ)
  rw [← hx.front.1] at h
  exact h

/-- **An arc of `x` misses the path of every chord with the same record.** -/
theorem miss_of_record (hJ : J₀.OK) (hκ : J₀.allows κ) (hx : x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀)
    (hy : y.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀) (h : x.record J₀ κ = y.record J₀ κ) {m : Curve}
    (hm : x.Arc J₀ J₁ κ m) : Disjoint m.openTrace y.P.trace := by
  refine Set.disjoint_left.2 fun p hp hpy => ?_
  obtain ⟨h0, -, -, hC⟩ := heights_of_record (J₁ := J₁) h
  obtain ⟨⟨n, hn, hT⟩, hI, hbox, hout, -, hv, hbv, hK⟩ := box_facts hJ hκ
  have hE : (J₀.box κ).F.box.valid := hv.1
  have hL := hJ.pos
  have hreg := hm.inside hp
  obtain ⟨zx, -, ex⟩ := hx.region
  rw [ex] at hreg
  obtain ⟨hph, hpoff⟩ := connectedComponentIn_subset _ _ hreg
  set D := Real.exp (-(J₀.e.sign * x.height₀ J₀ κ)) with hD
  have Dinj : Function.Injective (dilation D) := (Lib.N14_2.dilationHomeo (Real.exp_pos _)).injective
  set q := dilation D p with hq
  have hqh : q ∈ half := by
    obtain ⟨-, -, -, -, h⟩ := dil_half_pt hph (-(J₀.e.sign * x.height₀ J₀ κ))
    exact h
  have hqy : q ∈ (y.past J₀ κ).trace := by
    unfold MidChord.past
    rw [past_trace, ← h0]
    exact ⟨p, hpy, rfl⟩
  have hqT : q ∈ ((J₀.box κ).F.box.toV (y.past J₀ κ)).trace := by
    rw [past_split hJ hκ hy, ← hC] at hqy
    rcases hqy with k | k
    · exact k
    exfalso
    have hqx : q ∈ (x.past J₀ κ).trace := by
      rw [past_split hJ hκ hx]
      exact Or.inr k
    unfold MidChord.past at hqx
    rw [past_trace] at hqx
    obtain ⟨p', hp', e⟩ := hqx
    exact hpoff (Or.inr (Dinj e ▸ hp'))
  have hfol : (J₀.box κ).X.broad.follows ((J₀.box κ).F.box.toV (y.past J₀ κ)).rev :=
    hout ▸ hy.front.2.2.2.1
  obtain ⟨i, hi, hpi⟩ := mem_patch hbv hfol (q := q) (by rw [N14_1.trace_rev_eq]; exact hqT)
  have hqmu : q ∈ (zoomEnd J₀.e (x.height₀ J₀ κ) m).trace := by
    rw [past_trace]
    refine ⟨p, ?_, rfl⟩
    obtain ⟨u, hu, rfl⟩ := hp
    exact ⟨u, ⟨hu.1.le, hu.2.le⟩, rfl⟩
  have hqg : q ∈ ((x.cross J₀ κ).join (zoomEnd J₀.e (x.height₀ J₀ κ) m)).trace := by
    have hjoin : (x.cross J₀ κ).finish = (zoomEnd J₀.e (x.height₀ J₀ κ) m).start := by
      have e : (zoomEnd J₀.e (x.height₀ J₀ κ) m).start = dilation D m.start :=
        N62_6Fin.start_map' (N17_2Rev.continuous_dilation (Real.exp_pos _)).continuousOn
      rw [e, hm.start, hx.tip]
      exact cross_finish hx
    rw [N7_3Pocket.trace_join hjoin]
    exact Or.inr hqmu
  have last : ∀ k : ℕ, k + 1 = (J₀.box κ).X.broad.n → q ∈ (J₀.box κ).X.broad.patch k →
      7 * J₀.L < J₀.e.sign * level q := by
    intro k hk hpk
    have e : (J₀.box κ).X.broad.n - 1 = k := by omega
    have h7 := hT.ends.2.2.1 (show q ∈ (J₀.box κ).X.broad.patch ((J₀.box κ).X.broad.n - 1) ∩ closure half from
      ⟨e.symm ▸ hpk, subset_closure hqh⟩)
    have := (mem_near_iff _ _ hqh).1 h7
    nlinarith
  rcases Nat.lt_or_ge (i + 1) (J₀.box κ).X.broad.n with k | k
  swap
  · have h7 := last i (le_antisymm hi k) hpi
    obtain ⟨c, hc, hcq⟩ := mem_start hm.central₀ hqg hqh (by linarith)
    refine Set.disjoint_left.1 (hK c hc).2.1 hcq (subset_closure ?_)
    exact (mem_near_iff _ _ hqh).2 (by linarith)
  rcases Nat.eq_zero_or_pos i with i0 | ip
  · rw [i0] at hpi hi
    have hsub : (J₀.box κ).X.broad.patch 0 ⊆ (J₀.box κ).F.box.F '' {z ∈ EndBox.frame | |z.im| ≤ 2} := by
      have h := hI.start
      rw [hout] at h
      exact subset_closure.trans h
    have hext := (hy.front.2.2.2.2).2
    have hcore := mem_core hE (hbv.2 0 hi) hsub hpi (Set.disjoint_left.1 hext hqT)
    exact Set.disjoint_left.1 hm.center₀ hqmu hcore
  · have h4 := hT.banks i hi (show q ∈ (J₀.box κ).X.broad.patch i ∩ closure half from ⟨hpi, subset_closure hqh⟩)
    have := (mem_near_iff _ _ hqh).1 h4
    obtain ⟨c, hc, hcq⟩ := mem_start hm.central₀ hqg hqh (by linarith)
    have h := (hK c hc).1 i ip k
    refine Set.disjoint_left.1 h (subset_closure ?_) hcq
    refine ⟨q, hpi, ?_⟩
    rw [mul_zero]
    exact dil_zero hqh

/-! ### The split of the two paths -/

/-- Two chords with one record have the paths `Tx ∪ γ` and `Ty ∪ γ`, with `γ` the crossing, and the
tip is on `γ` only. -/
theorem split_of_record (hJ : J₀.OK) (hκ : J₀.allows κ) (hx : x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀)
    (hy : y.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀) (h : x.record J₀ κ = y.record J₀ κ) :
    ∃ γ : ℝ → ℂ, ContinuousOn γ (Icc 0 1) ∧ InjOn γ (Icc 0 1) ∧ ∃ Tx Ty : Set Sph, IsClosed Tx ∧
      IsClosed Ty ∧ x.P.trace = Tx ∪ pt '' (γ '' Icc 0 1) ∧ y.P.trace = Ty ∪ pt '' (γ '' Icc 0 1) ∧
      x.P.finish = pt (γ 1) ∧ x.P.finish ∉ Tx ∧ x.P.finish ∉ Ty ∧ x.P.finish ∈ half := by
  obtain ⟨h0, -, -, hC⟩ := heights_of_record (J₁ := J₁) h
  obtain ⟨hz0, hAh, hback, hPh, -, -⟩ := tip_facts hJ hκ hx
  obtain ⟨-, -, -, -, -, hv, -, -⟩ := box_facts hJ hκ
  have hE : (J₀.box κ).F.box.valid := hv.1
  have hc := cross_crosses hJ hκ hx
  set C := x.cross J₀ κ with hCd
  set s := J₀.e.sign * x.height₀ J₀ κ with hs
  set F := dilation (Real.exp s) with hF
  set D := dilation (Real.exp (-s)) with hD
  have Fc : Continuous F := N17_2Rev.continuous_dilation (Real.exp_pos _)
  have Finj : Function.Injective F := (Lib.N14_2.dilationHomeo (Real.exp_pos _)).injective
  have FD : ∀ p : Sph, F (D p) = p := by
    intro p
    rw [hF, hD, Real.exp_neg]
    exact N5_3Fin.dil_dil (Real.exp_pos _).ne' p
  have Chalf : ∀ u ∈ unitInterval, F (C.run u) ∈ half := by
    intro u hu
    have h1 : C.run u ∈ half := by
      obtain ⟨z, hz, e⟩ := hc.2.2.2 ⟨u, hu, rfl⟩
      exact e ▸ hE.2.2 ⟨z, hz.1.1, rfl⟩
    obtain ⟨-, -, -, -, h2⟩ := dil_half_pt h1 s
    exact h2
  set γ : ℝ → ℂ := fun u => value (F (C.run u)) with hγ
  have ptγ : ∀ u ∈ unitInterval, pt (γ u) = F (C.run u) := by
    intro u hu
    obtain ⟨w, -, e⟩ := Chalf u hu
    show pt (value (F (C.run u))) = _
    rw [← e]
    rfl
  have img : pt '' (γ '' Icc 0 1) = F '' C.trace := by
    rw [image_image, show C.trace = C.run '' Icc 0 1 from rfl, image_image]
    exact image_congr fun u hu => ptγ u hu
  have gc : ContinuousOn γ (Icc 0 1) := by
    refine (OnePoint.isOpenEmbedding_coe.isInducing.continuousOn_iff).2 ?_
    refine ContinuousOn.congr (f := fun u => F (C.run u)) (Fc.comp_continuousOn (N11_3Fin.run_cont C)) ?_
    exact fun u hu => ptγ u hu
  have gi : InjOn γ (Icc 0 1) := by
    intro a ha b hb e
    have h1 := congrArg pt e
    rw [ptγ a ha, ptγ b hb] at h1
    exact hc.1 ha hb (Finj h1)
  have path : ∀ z : MidChord, z.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → z.height₀ J₀ κ = x.height₀ J₀ κ →
      z.cross J₀ κ = C →
      z.P.trace = F '' ((J₀.box κ).F.box.toV (z.past J₀ κ)).trace ∪ pt '' (γ '' Icc 0 1) ∧
        x.P.finish ∉ F '' ((J₀.box κ).F.box.toV (z.past J₀ κ)).trace := by
    intro z hz hh hzC
    have hpast : (z.past J₀ κ).trace = D '' z.P.trace := by
      unfold MidChord.past
      rw [past_trace, hh]
    constructor
    · rw [img, ← image_union, ← hzC, ← past_split hJ hκ hz, hpast, image_image]
      simp only [FD, image_id']
    · rintro ⟨q, hq, e⟩
      have hqz : q = C.finish := Finj (e.trans hback)
      have hext := (hz.front.2.2.2.2).2
      refine Set.disjoint_left.1 hext hq ?_
      obtain ⟨z2, ⟨h2f, h2r⟩, e2⟩ := hc.2.2.1
      obtain ⟨z3, ⟨h3s, -⟩, e3⟩ := hc.2.2.2 (show C.finish ∈ C.trace from ⟨1, N11_3Fin.I1, rfl⟩)
      have e23 : z2 = z3 := hE.2.1 h2f h3s.1 (e2.trans e3.symm)
      refine ⟨z2, ⟨h2f, by rw [h2r]; norm_num, ?_⟩, e2.trans hqz.symm⟩
      rw [e23]
      exact h3s.2.le.trans (by norm_num)
  have px := path x hx rfl rfl
  have py := path y hy h0.symm hC.symm
  refine ⟨γ, gc, gi, _, _, ?_, ?_, px.1, py.1, ?_, px.2, py.2, hPh⟩
  · exact ((N4_1.isCompact_trace _).image Fc).isClosed
  · exact ((N4_1.isCompact_trace _).image Fc).isClosed
  · rw [ptγ 1 N11_3Fin.I1]
    exact hback

/-! ### The arcs of two chords with one record -/

theorem openTrace_preconnected (m : Curve) : IsPreconnected m.openTrace :=
  isPreconnected_Ioo.image _ ((N11_3Fin.run_cont m).mono Ioo_subset_Icc_self)

theorem arc_move (hJ : J₀.OK) (hκ : J₀.allows κ) (hx : x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀)
    (hy : y.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀) (h : x.record J₀ κ = y.record J₀ κ) {m : Curve}
    (hm : x.Arc J₀ J₁ κ m) : y.Arc J₀ J₁ κ m := by
  obtain ⟨γ, hγ, hi, Tx, Ty, hTx, hTy, hPx, hPy, htip, hox, hoy, hh⟩ := split_of_record hJ hκ hx hy h
  have hmeet := meets_other hx hy h hm hγ hi hTx hTy hPx hPy htip (tip_off_of_arc hJ hκ hx hm) hox hoy hh
  have hin := inside_of_meets hx hy h hm (openTrace_preconnected m) (miss_of_record hJ hκ hx hy h hm) hmeet
  exact arc_of_record hx hy h hm hin

/-- **Two chords with one record have the same arcs.** -/
theorem arc_iff (hJ : J₀.OK) (hκ : J₀.allows κ) (hx : x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀)
    (hy : y.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀) (h : x.record J₀ κ = y.record J₀ κ) (m : Curve) :
    x.Arc J₀ J₁ κ m ↔ y.Arc J₀ J₁ κ m :=
  ⟨arc_move hJ hκ hx hy h, arc_move hJ hκ hy hx h.symm⟩

end Lib.N11_4F
end IGBlueprint
