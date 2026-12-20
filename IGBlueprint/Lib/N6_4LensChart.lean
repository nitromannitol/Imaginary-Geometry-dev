import IGBlueprint.Lib.N6_4LensArg
import IGBlueprint.Lib.N6_4Compare
import IGBlueprint.Lib.N7_1Heights
import IGBlueprint.Lib.N7_1Check
import IGBlueprint.Lib.N5_2Ready

/-! Node 6.4, the auxiliary chart as a matching chart. For a right normalized
pocket word `⟨[(0,b)], l⟩` the auxiliary word carries the left marks `0`, `-A²`,
`-1` with weights `b`, `-b`, `b`, and the right marks of `l` pulled back by the
inverse of the real chart. The chart matches the two words off `[-1, -A²]`, and
the generic comparison lemma gives the absolute continuity of the image of the
auxiliary chordal law. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex MeasureTheory
open scoped Real

namespace IGBlueprint.Lib.N6_4

open IGBlueprint IGBlueprint.Lib

variable {ρ γ : ℝ}

/-! ### The inverse of the real chart on the closed positive ray -/

def M2inv (ρ y : ℝ) : ℝ := (y + ρ) / (1 + ρ * y)

def Ginv (ρ γ v : ℝ) : ℝ := (lA ρ γ - v) / (v - lB ρ γ)

/-- The inverse of the real chart on `[0, ∞)`. -/
def lensInv (ρ γ y : ℝ) : ℝ := Ginv ρ γ (M2inv ρ y ^ (1 / γ))

theorem M2inv_pos (hL : LensOK ρ γ) {y : ℝ} (hy : 0 ≤ y) : 0 < M2inv ρ y :=
  div_pos (by linarith [hL.ρpos]) (by nlinarith [hL.ρpos])

theorem ρ_le_M2inv (hL : LensOK ρ γ) {y : ℝ} (hy : 0 ≤ y) : ρ ≤ M2inv ρ y := by
  unfold M2inv
  rw [le_div_iff₀ (by nlinarith [hL.ρpos])]
  nlinarith [mul_nonneg hy (show 0 ≤ 1 - ρ ^ 2 by nlinarith [hL.ρpos, hL.ρlt])]

theorem M2inv_lt (hL : LensOK ρ γ) {y : ℝ} (hy : 0 ≤ y) : M2inv ρ y < ρ⁻¹ := by
  unfold M2inv
  rw [div_lt_iff₀ (by nlinarith [hL.ρpos])]
  rw [mul_add, mul_one, ← mul_assoc, inv_mul_cancel₀ hL.ρpos.ne', one_mul]
  have := (one_lt_inv₀ hL.ρpos).2 hL.ρlt
  linarith [hL.ρlt]

theorem M2r_M2inv (hL : LensOK ρ γ) {y : ℝ} (hy : 0 ≤ y) : M2r ρ (M2inv ρ y) = y := by
  have hd : 0 < 1 + ρ * y := by nlinarith [hL.ρpos]
  have hv : M2inv ρ y * (1 + ρ * y) = y + ρ := div_mul_cancel₀ _ hd.ne'
  have hden : 1 - ρ * M2inv ρ y ≠ 0 := by
    have h := mul_lt_mul_of_pos_left (M2inv_lt hL hy) hL.ρpos
    rw [mul_inv_cancel₀ hL.ρpos.ne'] at h
    linarith
  unfold M2r
  rw [div_eq_iff hden]
  linear_combination hv

theorem lA_le_rpow (hL : LensOK ρ γ) {y : ℝ} (hy : 0 ≤ y) : lA ρ γ ≤ M2inv ρ y ^ (1 / γ) :=
  Real.rpow_le_rpow hL.ρpos.le (ρ_le_M2inv hL hy) (one_div_pos.2 hL.γpos).le

theorem rpow_lt_lB (hL : LensOK ρ γ) {y : ℝ} (hy : 0 ≤ y) : M2inv ρ y ^ (1 / γ) < lB ρ γ := by
  have h := Real.rpow_lt_rpow (M2inv_pos hL hy).le (M2inv_lt hL hy) (one_div_pos.2 hL.γpos)
  unfold lB lA
  rwa [← Real.inv_rpow hL.ρpos.le]

theorem Gr_Ginv (hL : LensOK ρ γ) {v : ℝ} (hv : v ≠ lB ρ γ) : Gr ρ γ (Ginv ρ γ v) = v := by
  have hvB : v - lB ρ γ ≠ 0 := sub_ne_zero.2 hv
  have ht : Ginv ρ γ v * (v - lB ρ γ) = lA ρ γ - v := div_mul_cancel₀ _ hvB
  have h1 : Ginv ρ γ v + 1 ≠ 0 := by
    intro h
    have e : Ginv ρ γ v = -1 := by linarith
    rw [e] at ht
    linarith [lA_lt_lB hL]
  unfold Gr
  rw [div_eq_iff h1]
  linear_combination -ht

theorem lensR_lensInv (hL : LensOK ρ γ) {y : ℝ} (hy : 0 ≤ y) : lensR ρ γ (lensInv ρ γ y) = y := by
  unfold lensR lensInv
  rw [Gr_Ginv hL (rpow_lt_lB hL hy).ne, ← Real.rpow_mul (M2inv_pos hL hy).le,
    one_div_mul_cancel hL.γpos.ne', Real.rpow_one, M2r_M2inv hL hy]

theorem lensInv_nonneg (hL : LensOK ρ γ) {y : ℝ} (hy : 0 ≤ y) : 0 ≤ lensInv ρ γ y :=
  div_nonneg_of_nonpos (by linarith [lA_le_rpow hL hy]) (by linarith [rpow_lt_lB hL hy])

theorem nonneg_mem_lensI (hL : LensOK ρ γ) {x : ℝ} (hx : 0 ≤ x) : x ∈ lensI ρ γ :=
  mem_lensI_iff.2 (Or.inr (lt_of_lt_of_le (neg_lt_zero.2 (pow_pos (lA_pos hL) 2)) hx))

theorem lensInv_mem (hL : LensOK ρ γ) {y : ℝ} (hy : 0 ≤ y) : lensInv ρ γ y ∈ lensI ρ γ :=
  nonneg_mem_lensI hL (lensInv_nonneg hL hy)

theorem lensR_nonneg (hL : LensOK ρ γ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ lensR ρ γ x := by
  rcases hx.lt_or_eq with h | h
  · exact (lensR_pos hL h).le
  · rw [← h, lensR_zero hL]

theorem lensInv_le_iff (hL : LensOK ρ γ) {x y : ℝ} (hy : 0 ≤ y) (hx : 0 ≤ x) :
    lensInv ρ γ y ≤ x ↔ y ≤ lensR ρ γ x := by
  have h := (lensR_strictMonoOn hL).le_iff_le (lensInv_mem hL hy) (nonneg_mem_lensI hL hx)
  rw [lensR_lensInv hL hy] at h
  exact h.symm

theorem lensInv_lensR (hL : LensOK ρ γ) {x : ℝ} (hx : 0 ≤ x) : lensInv ρ γ (lensR ρ γ x) = x :=
  (lensR_strictMonoOn hL).injOn (lensInv_mem hL (lensR_nonneg hL hx)) (nonneg_mem_lensI hL hx)
    (lensR_lensInv hL (lensR_nonneg hL hx))

theorem lensInv_mono (hL : LensOK ρ γ) {y y' : ℝ} (hy : 0 ≤ y) (hyy : y ≤ y') :
    lensInv ρ γ y ≤ lensInv ρ γ y' := by
  have hy' : 0 ≤ y' := hy.trans hyy
  rw [lensInv_le_iff hL hy (lensInv_nonneg hL hy'), lensR_lensInv hL hy']
  exact hyy

theorem eq_zero_of_lensR (hL : LensOK ρ γ) {x : ℝ} (hx : x ∈ lensI ρ γ) (h : lensR ρ γ x = 0) :
    x = 0 :=
  (lensR_strictMonoOn hL).injOn hx (nonneg_mem_lensI hL le_rfl) (h.trans (lensR_zero hL).symm)

/-! ### The words -/

/-- The right normalized pocket word. -/
def tgtWord (b : ℝ) (l : Marks) : Word := ⟨[(0, b)], l⟩

/-- The auxiliary word. -/
def auxWord (ρ γ b : ℝ) (l : Marks) : Word :=
  ⟨[(0, b), (-(lA ρ γ ^ 2), -b), (-1, b)], l.map (fun m => (lensInv ρ γ m.1, m.2))⟩

theorem cum_eq_sum (w : Word) (s : Side) (r : ℝ) :
    w.cum s r = ((w.atSide s).map (fun p : ℝ × ℝ => if |p.1| ≤ r then p.2 else 0)).sum := by
  unfold Word.cum
  simp only [List.get_eq_getElem]
  exact Fin.sum_univ_fun_getElem _ (fun p : ℝ × ℝ => if |p.1| ≤ r then p.2 else 0)

theorem tgt_cum_left {b : ℝ} {l : Marks} {r : ℝ} (hr : 0 ≤ r) : (tgtWord b l).cum .left r = b := by
  rw [cum_eq_sum]
  simp [tgtWord, Word.atSide, Side.select, hr]

theorem aux_cum_left {b : ℝ} {l : Marks} {r : ℝ} (hr : 0 ≤ r) :
    (auxWord ρ γ b l).cum .left r =
      b + ((if lA ρ γ ^ 2 ≤ r then -b else 0) + (if 1 ≤ r then b else 0)) := by
  have e1 : |(-(lA ρ γ ^ 2) : ℝ)| = lA ρ γ ^ 2 := by rw [abs_neg, abs_of_nonneg (sq_nonneg _)]
  have e2 : |(-1 : ℝ)| = 1 := by norm_num
  rw [cum_eq_sum]
  simp only [auxWord, Word.atSide, Side.select, ite_true, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, abs_zero, e1, e2, if_pos hr, add_zero]

theorem tgt_cum_right_eq {b : ℝ} {l : Marks} (r : ℝ) :
    (tgtWord b l).cum .right r = (l.map (fun p : ℝ × ℝ => if |p.1| ≤ r then p.2 else 0)).sum := by
  rw [cum_eq_sum]
  rfl

theorem aux_cum_right (hL : LensOK ρ γ) {b : ℝ} {l : Marks} (hl : ∀ m ∈ l, 0 ≤ m.1) {x : ℝ}
    (hx : 0 ≤ x) : (auxWord ρ γ b l).cum .right x = (tgtWord b l).cum .right (lensR ρ γ x) := by
  rw [cum_eq_sum, tgt_cum_right_eq]
  show ((l.map (fun m => (lensInv ρ γ m.1, m.2))).map _).sum = _
  rw [List.map_map]
  congr 1
  refine List.map_congr_left fun m hm => ?_
  have hm0 := hl m hm
  simp only [Function.comp_apply]
  rw [abs_of_nonneg (lensInv_nonneg hL hm0), abs_of_nonneg hm0]
  exact if_congr (lensInv_le_iff hL hm0 hx) rfl rfl

theorem aux_left_mem {b : ℝ} {l : Marks} {m : ℝ × ℝ} (hm : m ∈ (auxWord ρ γ b l).left) :
    m = (0, b) ∨ m = (-(lA ρ γ ^ 2), -b) ∨ m = (-1, b) := by
  simpa [auxWord] using hm

theorem auxWord_ordered (hL : LensOK ρ γ) {b : ℝ} {l : Marks} (hu : (tgtWord b l).ordered) :
    (auxWord ρ γ b l).ordered := by
  have hu' := (N7_1K.ordered_iff _).1 hu
  have hl : ∀ m ∈ l, 0 ≤ m.1 := hu'.2.2
  have hsq := lA_sq_lt_one hL
  have hsq0 := sq_nonneg (lA ρ γ)
  rw [N7_1K.ordered_iff]
  refine ⟨⟨?_, fun m hm => ?_⟩, ⟨?_, fun m hm => ?_⟩⟩
  · simp only [auxWord, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true]
    refine ⟨⟨by linarith, by linarith⟩, by linarith⟩
  · rcases aux_left_mem hm with rfl | rfl | rfl
    · exact le_rfl
    · exact neg_nonpos.2 hsq0
    · norm_num
  · show List.Pairwise _ (l.map _)
    rw [List.pairwise_map]
    exact hu'.2.1.imp_of_mem fun ha _ hab => lensInv_mono hL (hl _ ha) hab
  · obtain ⟨m', hm', rfl⟩ := List.mem_map.1 hm
    exact lensInv_nonneg hL (hl m' hm')

theorem auxWord_legal (hL : LensOK ρ γ) {b : ℝ} (hb : -2 < b) {l : Marks} (hu : (tgtWord b l).legal) :
    (auxWord ρ γ b l).legal := by
  have hl : ∀ m ∈ l, 0 ≤ m.1 := ((N7_1K.ordered_iff _).1 hu.1).2.2
  refine ⟨auxWord_ordered hL hu.1, fun s r hr => ?_⟩
  cases s
  · rw [aux_cum_left hr]
    have hsq := lA_sq_lt_one hL
    split_ifs with h1 h2 h2 <;> linarith
  · rw [aux_cum_right hL hl hr]
    exact hu.2 .right _ (lensR_nonneg hL hr)

/-! ### The matching chart -/

/-- The window of the whole half-plane. -/
def lensWin : Window := ⟨QuantumZipper.H, QuantumZipper.isOpen_H⟩

theorem isOpen_lensI : IsOpen (lensI ρ γ) := isClosed_Icc.isOpen_compl

theorem neg_of_mem_left {x : ℝ} (h : x ∈ Side.ray .left) : x < 0 := by
  have h' : 0 < (-1) * x := h
  linarith

theorem pos_of_mem_right {x : ℝ} (h : x ∈ Side.ray .right) : 0 < x := by
  have h' : 0 < 1 * x := h
  linarith

theorem pt_mem_closure_half {z : ℂ} (hz : z ∈ QuantumZipper.H ∪ Complex.ofReal '' lensI ρ γ) :
    pt z ∈ closure half := by
  rcases hz with hz | ⟨t, _, rfl⟩
  · exact N14_1.mem_closure_half_of_im (le_of_lt (show (0 : ℝ) < z.im from hz))
  · exact N14_1.mem_closure_half_of_im (by simp)

theorem lensSph_pt_dom (hL : LensOK ρ γ) {z : ℂ} (hz : z ∈ QuantumZipper.H ∪ Complex.ofReal '' lensI ρ γ) :
    lensSph ρ γ (pt z) = pt (lensF ρ γ z) := by
  rcases hz with hz | ⟨t, ht, rfl⟩
  · exact lensSph_pt_H hL hz
  · exact lensSph_pt_real hL ht

/-- **The auxiliary chart as a matching chart.** -/
def lensChart (hL : LensOK ρ γ) (b : ℝ) (l : Marks) (hl : ∀ m ∈ l, 0 ≤ m.1) :
    MatchChart (auxWord ρ γ b l) (tgtWord b l) where
  Φ := lensSph ρ γ
  f := lensF ρ γ
  a := lensA ρ γ
  W := lensWin
  I := lensI ρ γ
  W_sub := fun _ hz => hz
  I_open := isOpen_lensI
  collar := fun _ _ => ⟨1, one_pos, fun _ _ hz => hz⟩
  Φ_pt := fun _ hz => lensSph_pt_dom hL hz
  cont := continuousOn_lensF hL
  inj := fun z hz w hw he => OnePoint.coe_injective (injOn_lensSph hL (pt_mem_closure_half hz)
    (pt_mem_closure_half hw) ((lensSph_pt_dom hL hz).trans
      ((congrArg pt he).trans (lensSph_pt_dom hL hw).symm)))
  diff := differentiableOn_lensF hL
  maps := fun _ hz => lensF_mem_H hL hz
  real := fun x hx => by rw [lensF_ofReal hL hx]; simp
  mono := fun x hx y hy hxy => by
    show (lensF ρ γ x).re < (lensF ρ γ y).re
    rw [lensF_ofReal hL hx, lensF_ofReal hL hy, Complex.ofReal_re, Complex.ofReal_re]
    exact lensR_strictMonoOn hL hx hy hxy
  lift := lift_lensF hL
  arg_lim := fun _ hx => tendsto_lensA hL hx
  side := fun x hx s hs => by
    rw [lensF_ofReal hL hx, Complex.ofReal_re]
    cases s
    · have h := lensR_neg hL hx (neg_of_mem_left hs)
      show 0 < (-1) * lensR ρ γ x
      linarith
    · have h := lensR_pos hL (pos_of_mem_right hs)
      show 0 < 1 * lensR ρ γ x
      linarith
  marks := fun x hx hxv hm => by
    rw [lensF_ofReal hL hx, Complex.ofReal_re] at hm
    rcases (N7_1H.mem_marks _ _).1 hm with h0 | ⟨m, hm', he⟩ | ⟨m, hm', he⟩
    · exact hxv ((N7_1H.mem_marks _ _).2 (Or.inl (eq_zero_of_lensR hL hx h0)))
    · have e : m = (0, b) := List.mem_singleton.1 hm'
      rw [e] at he
      exact hxv ((N7_1H.mem_marks _ _).2 (Or.inl (eq_zero_of_lensR hL hx he.symm)))
    · have hm0 := hl m hm'
      have hx0 : 0 ≤ x := by
        by_contra hneg
        push Not at hneg
        have := lensR_neg hL hx hneg
        linarith
      have e : lensInv ρ γ m.1 = x := by rw [he]; exact lensInv_lensR hL hx0
      exact hxv ((N7_1H.mem_marks _ _).2
        (Or.inr (Or.inr ⟨(lensInv ρ γ m.1, m.2), List.mem_map.2 ⟨m, hm', rfl⟩, e⟩)))
  cum := fun x hx s hs => by
    rw [lensF_ofReal hL hx, Complex.ofReal_re]
    cases s
    · have h := neg_of_mem_left hs
      rw [tgt_cum_left (abs_nonneg _), aux_cum_left (abs_nonneg _), abs_of_neg h]
      have hsq := lA_sq_lt_one hL
      rcases mem_lensI_iff.1 hx with h1 | h1
      · rw [if_pos (by linarith), if_pos (by linarith)]
        ring
      · rw [if_neg (by linarith), if_neg (by linarith)]
        ring
    · have h := pos_of_mem_right hs
      rw [abs_of_pos h, abs_of_pos (lensR_pos hL h)]
      exact aux_cum_right hL hl h.le

/-- **The comparison for the auxiliary chart.** The image under the auxiliary
chart of the auxiliary chordal law is absolutely continuous with respect to the
chordal law of the right normalized pocket word. -/
theorem lens_ac {k : ℝ} (hk : ordinary k) (h41 : N4_6.Launch41 k) (hL : LensOK ρ γ) {b : ℝ}
    (hb : -2 < b) {l : Marks} (hu : (tgtWord b l).legal) :
    (chordal k (auxWord ρ γ b l)).map (fun c : Curve => c.map (lensSph ρ γ)) ≪
      chordal k (tgtWord b l) := by
  have hl : ∀ m ∈ l, 0 ≤ m.1 := ((N7_1K.ordered_iff _).1 hu.1).2.2
  have hv := auxWord_legal hL hb hu
  have hsq := lA_sq_lt_one hL
  have hsq0 := sq_nonneg (lA ρ γ)
  have hA2 : 0 < lA ρ γ ^ 2 := pow_pos (lA_pos hL) 2
  refine chordal_map_ac hk h41 hv hu (N5_2.ready_of_legal hv) (N5_2.ready_of_legal hu)
    (fun s => ?_) (lensChart hL b l hl) (lensF_zero hL) (lensSph_pole hL) (continuousOn_lensSph hL)
    (fun _ hz => hz) (a := -1) (b := -(lA ρ γ ^ 2)) (by linarith) (by linarith)
    ((N7_1H.mem_marks _ _).2 (Or.inr (Or.inl ⟨(-1, b), by simp [auxWord], rfl⟩)))
    ((N7_1H.mem_marks _ _).2 (Or.inr (Or.inl ⟨(-(lA ρ γ ^ 2), -b), by simp [auxWord], rfl⟩)))
    (fun x hx => ?_) (fun m hm => ?_) (fun x hx => hx) (R0 := 0) (B := 5 * π)
    (fun ζ _ _ => abs_lensA_le ζ hL.γpos hL.γlt) (fun K _ hK => lensF_far hL hK)
  · cases s
    · rw [aux_cum_left le_rfl, tgt_cum_left le_rfl, if_neg (by linarith), if_neg (by norm_num)]
      ring
    · rw [aux_cum_right hL hl le_rfl, lensR_zero hL]
  · have h0 : x < 0 := by linarith [hx.2]
    rw [aux_cum_left (abs_nonneg _), abs_of_neg h0, if_pos (by linarith [hx.2]),
      if_neg (by linarith [hx.1])]
    ring
  · rcases aux_left_mem hm with rfl | rfl | rfl
    · norm_num
    · show -1 ≤ -(lA ρ γ ^ 2)
      linarith
    · exact le_rfl

end IGBlueprint.Lib.N6_4
