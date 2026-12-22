import IGBlueprint.Targets
import IGBlueprint.Lib.N7_3Base
import IGBlueprint.Lib.N9_4Mirror
import IGBlueprint.Lib.N14_1Cum
import IGBlueprint.Lib.N7_4BayesRestrict

/-!
# Node 35.3: the field seen from a boundary target

* `heights_positive`, `heights_retarget`: off finitely many points the heights of the retargeted
  word at `y` are the heights of the word at `e y / (e + y)` plus the boundary value of the
  coordinate change term `2 χ (arg (z + e) - π 1_{e < 0})`.
* `mean_retarget`: the same identity for the bounded harmonic means on the half-plane.
* `poleField35`: `targetField K e` carries the field law of the word to that of the retargeted word.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N35_3

/-! ### Sums over the moved marks -/

theorem sum_near {e y : ℝ} (he : 0 < e) (hy : 0 < e + y) (l : Marks) :
    (((l.filter (fun x => x.1 < e)).map (fun x : ℝ × ℝ => (e*x.1/(e-x.1),x.2))).map
      (fun m => if m.1 ≤ y then m.2 else 0)).sum =
    (l.map fun m => if m.1 ≤ e*y/(e+y) then m.2 else 0).sum := by
  have hx : e*y/(e+y) < e := by rw [div_lt_iff₀ hy]; nlinarith [mul_pos he he]
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases ha : a.1 < e
    · rw [List.filter_cons_of_pos (by simpa using ha)]
      simp only [List.map_cons, List.sum_cons]
      rw [ih]
      congr 1
      have h : e*a.1/(e-a.1) ≤ y ↔ a.1 ≤ e*y/(e+y) := by
        rw [div_le_iff₀ (by linarith), le_div_iff₀ hy]
        constructor <;> intro h <;> nlinarith
      simp only [h]
    · rw [List.filter_cons_of_neg (by simpa using ha)]
      simp only [List.map_cons, List.sum_cons]
      rw [ih, if_neg (fun h => ha (lt_of_le_of_lt h hx)), zero_add]

theorem sum_opposite {e y : ℝ} (hy : 0 < e + y) (l : Marks)
    (hl : ∀ m ∈ l, m.1 < e) :
    ((l.map (fun x : ℝ × ℝ => (e*x.1/(e-x.1),x.2))).map
      (fun m => if y < m.1 then m.2 else 0)).sum =
    (l.map fun m => if e*y/(e+y) < m.1 then m.2 else 0).sum := by
  rw [List.map_map]
  congr 1
  refine List.map_congr_left fun a ha => ?_
  have h : y < e*a.1/(e-a.1) ↔ e*y/(e+y) < a.1 := by
    rw [lt_div_iff₀ (by linarith [hl a ha]), div_lt_iff₀ hy]
    constructor <;> intro h <;> nlinarith
  simp only [Function.comp_apply, h]

theorem sum_opposite_all {e y : ℝ} (he : 0 < e) (hy : y < -e) (l : Marks)
    (hl : ∀ m ∈ l, m.1 < e) :
    ((l.map (fun x : ℝ × ℝ => (e*x.1/(e-x.1),x.2))).map
      (fun m => if y < m.1 then m.2 else 0)).sum = (l.map Prod.snd).sum := by
  rw [List.map_map]
  congr 1
  refine List.map_congr_left fun a ha => ?_
  have h : y < e*a.1/(e-a.1) := by
    refine hy.trans ?_
    rw [lt_div_iff₀ (by linarith [hl a ha])]
    nlinarith [mul_pos he he]
  simp only [Function.comp_apply, h, ↓reduceIte]

theorem sum_tail_zero {e y : ℝ} (he : 0 < e) (hy : -e < y) (l : Marks) :
    (((l.filter (fun x => e < x.1)).reverse.map (fun x : ℝ × ℝ => (e*x.1/(e-x.1),x.2))).map
      (fun m => if y < m.1 then m.2 else 0)).sum = 0 := by
  refine List.sum_eq_zero fun t ht => ?_
  rw [List.map_map, List.mem_map] at ht
  obtain ⟨a, ha, rfl⟩ := ht
  have ha' : e < a.1 := by simpa using (List.mem_filter.1 (List.mem_reverse.1 ha)).2
  have h : e*a.1/(e-a.1) < -e := by
    rw [div_lt_iff_of_neg (by linarith)]
    nlinarith [mul_pos he he]
  simp only [Function.comp_apply, not_lt.2 (h.trans hy).le, ↓reduceIte]

theorem sum_tail_add {e y : ℝ} (he : 0 < e) (hy : y < -e) (l : Marks) :
    (((l.filter (fun x => e < x.1)).reverse.map (fun x : ℝ × ℝ => (e*x.1/(e-x.1),x.2))).map
      (fun m => if y < m.1 then m.2 else 0)).sum +
    (l.map fun m => if m.1 ≤ e*y/(e+y) then m.2 else 0).sum = (l.map Prod.snd).sum := by
  have hy' : e + y < 0 := by linarith
  have hx : e < e*y/(e+y) := by
    rw [lt_div_iff_of_neg hy']
    nlinarith [mul_pos he he]
  rw [List.map_map, List.map_reverse, List.sum_reverse]
  induction l with
  | nil => simp
  | cons a l ih =>
    by_cases ha : e < a.1
    · rw [List.filter_cons_of_pos (by simpa using ha)]
      simp only [List.map_cons, List.sum_cons, Function.comp_apply]
      have h : y < e*a.1/(e-a.1) ↔ ¬ a.1 ≤ e*y/(e+y) := by
        rw [not_le, lt_div_iff_of_neg (by linarith), div_lt_iff_of_neg hy']
        constructor <;> intro h <;> nlinarith
      by_cases h' : a.1 ≤ e*y/(e+y)
      · rw [if_neg (fun h0 => h.1 h0 h'), if_pos h']
        linarith
      · rw [if_pos (h.2 h'), if_neg h']
        linarith
    · rw [List.filter_cons_of_neg (by simpa using ha)]
      simp only [List.map_cons, List.sum_cons]
      rw [if_pos ((not_lt.1 ha).trans hx.le)]
      linarith

/-! ### Heights -/

theorem two_pi_chi {K : ℝ} (hK : 0 < K) :
    2*π*chi K = π/Real.sqrt K*(4-K) := by
  have hs : Real.sqrt K ≠ 0 := (Real.sqrt_pos.2 hK).ne'
  have h2 : Real.sqrt K * Real.sqrt K = K := Real.mul_self_sqrt hK.le
  unfold chi QuantumZipper.chiC
  field_simp
  nlinarith

theorem heights_positive {w : Word} (hw : w.ordered) {K : ℝ} (hK : 0 < K) {e y : ℝ}
    (he : 0 < e) (hy : y ≠ -e) :
    (w.positiveTarget K e).heights K y =
      w.heights K (e*y/(e+y)) + if y < -e then 2*π*chi K else 0 := by
  have hl : ∀ m ∈ w.left, m.1 < e := fun m hm =>
    lt_of_le_of_lt (N14_1.left_nonpos hw hm) he
  rw [N7_1H.heights_eq, N7_1H.heights_eq]
  have eL : (w.positiveTarget K e).left =
      w.left.map (fun x : ℝ × ℝ => (e*x.1/(e-x.1),x.2)) ++ [(-e,w.balance K)] ++
        (w.right.filter (fun x => e < x.1)).reverse.map
          (fun x : ℝ × ℝ => (e*x.1/(e-x.1),x.2)) := rfl
  have eR : (w.positiveTarget K e).right =
      (w.right.filter (fun x => x.1 < e)).map (fun x : ℝ × ℝ => (e*x.1/(e-x.1),x.2)) := rfl
  rw [eL, eR]
  rcases lt_or_gt_of_ne hy with h | h
  · have hy' : e + y < 0 := by linarith
    have hx : e < e*y/(e+y) := by
      rw [lt_div_iff_of_neg hy']
      nlinarith [mul_pos he he]
    rw [if_pos (by linarith : y < 0), if_neg (not_lt.2 (he.trans hx).le), if_pos h,
      List.map_append, List.sum_append, List.map_append, List.sum_append,
      sum_opposite_all he h _ hl, two_pi_chi hK]
    have h3 := sum_tail_add he h w.right
    have hTL : w.total .left = (w.left.map Prod.snd).sum := N7_1H.total_eq w .left
    have hTR : w.total .right = (w.right.map Prod.snd).sum := N7_1H.total_eq w .right
    have hb : (([(-e,w.balance K)] : Marks).map (fun m => if y < m.1 then m.2 else 0)).sum =
        K-6-w.total .left-w.total .right := by
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h, ↓reduceIte, add_zero]
      rfl
    rw [hb, hTL, hTR, ← h3]
    ring
  · have hy' : 0 < e + y := by linarith
    rw [if_neg (not_lt.2 h.le), add_zero]
    have hs : y < 0 ↔ e*y/(e+y) < 0 := by
      rw [div_lt_iff₀ hy', zero_mul]
      constructor <;> intro h <;> nlinarith
    by_cases h0 : y < 0
    · rw [if_pos h0, if_pos (hs.1 h0), List.map_append, List.sum_append, List.map_append,
        List.sum_append, sum_opposite hy' _ hl, sum_tail_zero he h]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, not_lt.2 h.le,
        ↓reduceIte, add_zero]
    · rw [if_neg h0, if_neg (fun h => h0 (hs.2 h)), sum_near he hy']

/-- The boundary value of the coordinate change term, without the factor `χ`. -/
def turnAt (e y : ℝ) : ℝ := 2*((if y + e < 0 then π else 0) - if e < 0 then π else 0)

theorem heights_retarget {w : Word} (hw : w.ordered) {K : ℝ} (hK : 0 < K) {e y : ℝ}
    (he : e ≠ 0) (hy : y ≠ -e)
    (h1 : -y ∉ N7_1H.marksF (w.swap.positiveTarget K (-e)))
    (h2 : e*y/(e+y) ∉ N7_1H.marksF w) :
    (w.retarget K e).heights K y = w.heights K (e*y/(e+y)) + chi K*turnAt e y := by
  unfold Word.retarget turnAt
  rcases lt_or_gt_of_ne he with h | h
  · rw [if_neg (not_lt.2 h.le), if_pos h, N9_4Mirror.heights_swap _ _ h1]
    have hx : -e * -y/(-e + -y) = -(e*y/(e+y)) := by
      rw [show -e + -y = -(e+y) by ring, div_neg]
      congr 2
      ring
    have hq := heights_positive (N15_3.ordered_swap hw) hK (neg_pos.2 h)
      (y := -y) (fun h0 => hy (by linarith))
    rw [hx, N9_4Mirror.heights_swap _ _ (by rwa [neg_neg])] at hq
    unfold InteractingSLE.Sec7.FlowReflect.reflData at hq ⊢
    rw [hq, neg_neg]
    by_cases h0 : y + e < 0
    · rw [if_pos h0, if_neg (by linarith)]
      ring
    · have h3 : 0 < y + e := lt_of_le_of_ne (not_lt.1 h0) (fun h4 => hy (by linarith))
      rw [if_neg h0, if_pos (by linarith)]
      ring
  · rw [if_pos h, if_neg (not_lt.2 h.le), heights_positive hw hK h hy]
    by_cases h0 : y < -e
    · rw [if_pos h0, if_pos (by linarith)]
      ring
    · rw [if_neg h0, if_neg (by linarith)]
      ring

/-! ### The chart on the half-plane -/

/-- `e z / (e + z)`, written so that the image in the half-plane is visible. -/
def outChart (e : ℝ) (z : ℂ) : ℂ := (e : ℂ) - ((e^2 : ℝ) : ℂ)*((e : ℂ)+z)⁻¹
/-- The inverse `e z / (e - z)`. -/
def backChart (e : ℝ) (z : ℂ) : ℂ := ((e^2 : ℝ) : ℂ)*((e : ℂ)-z)⁻¹ - e

theorem add_ne {e : ℝ} {z : ℂ} (hz : z ∈ H) : (e : ℂ) + z ≠ 0 := fun h => by
  have h1 := congrArg Complex.im h
  have h2 : 0 < z.im := hz
  simp at h1
  exact h2.ne' h1

theorem sub_ne {e : ℝ} {z : ℂ} (hz : z ∈ H) : (e : ℂ) - z ≠ 0 := fun h => by
  have h1 := congrArg Complex.im h
  have h2 : 0 < z.im := hz
  simp at h1
  exact h2.ne' h1

theorem outChart_mem {e : ℝ} (he : e ≠ 0) {z : ℂ} (hz : z ∈ H) : outChart e z ∈ H := by
  have h2 : 0 < z.im := hz
  have h3 : 0 < Complex.normSq ((e : ℂ)+z) := Complex.normSq_pos.2 (add_ne hz)
  change 0 < (outChart e z).im
  unfold outChart
  rw [Complex.sub_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.inv_im, Complex.add_im,
    Complex.ofReal_im, zero_add, zero_sub, neg_div, mul_neg, neg_neg]
  positivity

theorem backChart_mem {e : ℝ} (he : e ≠ 0) {z : ℂ} (hz : z ∈ H) : backChart e z ∈ H := by
  have h2 : 0 < z.im := hz
  have h3 : 0 < Complex.normSq ((e : ℂ)-z) := Complex.normSq_pos.2 (sub_ne hz)
  change 0 < (backChart e z).im
  unfold backChart
  rw [Complex.sub_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.inv_im, Complex.sub_im,
    Complex.ofReal_im, zero_sub, neg_neg, sub_zero]
  positivity

theorem back_out {e : ℝ} (he : e ≠ 0) {z : ℂ} (hz : z ∈ H) : backChart e (outChart e z) = z := by
  have h1 := add_ne (e := e) hz
  have h2 : ((e^2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (pow_ne_zero 2 he)
  unfold backChart outChart
  rw [sub_sub_cancel, mul_inv, inv_inv, ← mul_assoc, mul_inv_cancel₀ h2, one_mul, add_sub_cancel_left]

theorem out_back {e : ℝ} (he : e ≠ 0) {z : ℂ} (hz : z ∈ H) : outChart e (backChart e z) = z := by
  have h1 := sub_ne (e := e) hz
  have h2 : ((e^2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (pow_ne_zero 2 he)
  unfold backChart outChart
  rw [add_sub_cancel, mul_inv, inv_inv, ← mul_assoc, mul_inv_cancel₀ h2, one_mul, sub_sub_cancel]

theorem outChart_eq {e : ℝ} {z : ℂ} (h : (e : ℂ) + z ≠ 0) : outChart e z = e*z/(e+z) := by
  unfold outChart
  push_cast
  field_simp
  ring

theorem localCoord_target {e : ℝ} {z : ℂ} (hz : z ∈ H) :
    localCoord (targetMap e) z = outChart e z := by
  have h1 : z ≠ -(e : ℂ) := fun h => add_ne (e := e) hz (by rw [h]; ring)
  rw [outChart_eq (add_ne hz)]
  change value (if z = -(e : ℂ) then pole else pt (e*z/(e+z))) = _
  rw [if_neg h1]
  rfl

theorem hasDerivAt_out {e : ℝ} {z : ℂ} (hz : z ∈ H) :
    HasDerivAt (outChart e) (((e^2 : ℝ) : ℂ)/((e : ℂ)+z)^2) z := by
  have h1 : HasDerivAt (fun y : ℂ => (e : ℂ)+y) 1 z := (hasDerivAt_id z).const_add _
  have h2 := ((h1.inv (add_ne hz)).const_mul ((e^2 : ℝ) : ℂ)).const_sub (e : ℂ)
  refine h2.congr_deriv ?_
  ring

theorem differentiableAt_back {e : ℝ} {z : ℂ} (hz : z ∈ H) :
    DifferentiableAt ℂ (backChart e) z := by
  have h1 : DifferentiableAt ℂ (fun y : ℂ => (e : ℂ)-y) z :=
    (differentiableAt_const _).sub differentiableAt_id
  exact ((h1.inv (sub_ne hz)).const_mul _).sub_const _

theorem local_eventually {e : ℝ} {z : ℂ} (hz : z ∈ H) :
    localCoord (targetMap e) =ᶠ[𝓝 z] outChart e := by
  filter_upwards [QuantumZipper.isOpen_H.mem_nhds hz] with y hy
  exact localCoord_target hy

/-! ### The mean -/

theorem tendsto_argument {e y : ℝ} (hy : y ≠ -e) :
    Tendsto (fun z : ℂ => (z + e).arg) (𝓝[H] (y : ℂ)) (𝓝 (if y + e < 0 then π else 0)) := by
  have hc : Tendsto (fun z : ℂ => z + (e : ℂ)) (𝓝[H] (y : ℂ)) (𝓝 ((y + e : ℝ) : ℂ)) := by
    have : ContinuousAt (fun z : ℂ => z + (e : ℂ)) (y : ℂ) :=
      continuousAt_id.add continuousAt_const
    simpa using this.tendsto.mono_left nhdsWithin_le_nhds
  by_cases h : y + e < 0
  · rw [if_pos h]
    refine (Complex.tendsto_arg_nhdsWithin_im_nonneg_of_re_neg_of_im_zero
      (z := ((y + e : ℝ) : ℂ)) (by simpa using h) (by simp)).comp
      (tendsto_nhdsWithin_iff.2 ⟨hc, eventually_nhdsWithin_of_forall fun z hz => ?_⟩)
    have h2 : 0 < z.im := hz
    simpa using h2.le
  · have h3 : 0 < y + e := lt_of_le_of_ne (not_lt.1 h) (fun h4 => hy (by linarith))
    rw [if_neg h]
    have h4 : ContinuousAt Complex.arg ((y + e : ℝ) : ℂ) :=
      Complex.continuousAt_arg (Or.inl (by simpa using h3))
    have h5 : (((y + e : ℝ) : ℂ)).arg = 0 := Complex.arg_ofReal_of_nonneg h3.le
    have h6 := h4.tendsto.comp hc
    rwa [h5] at h6

theorem harmonic_argument (e : ℝ) :
    InnerProductSpace.HarmonicOnNhd (fun z : ℂ => (z + e).arg) H := by
  refine LQGMetric.harmonicOnNhd_comp_holo QuantumZipper.isOpen_H QuantumZipper.isOpen_H
    N7_4.harmonicOnNhd_arg_H (f := fun z : ℂ => z + e)
    (fun z _ => (differentiableAt_id.add (differentiableAt_const _)).differentiableWithinAt)
    fun z hz => ?_
  have h2 : 0 < z.im := hz
  change 0 < (z + (e : ℂ)).im
  simpa using h2

theorem mean_retarget {w : Word} (hw : w.ordered) {K : ℝ} (hK : 0 < K) {e : ℝ} (he : e ≠ 0) :
    ∀ z ∈ H, w.mean K (outChart e z) + -chi K*targetArgument e z = (w.retarget K e).mean K z := by
  have h1 := N7_3Base.word_mean_spec hK w
  have h2 := N7_3Base.word_mean_spec hK (w.retarget K e)
  have hout : InnerProductSpace.HarmonicOnNhd (fun z => w.mean K (outChart e z)) H :=
    LQGMetric.harmonicOnNhd_comp_holo QuantumZipper.isOpen_H QuantumZipper.isOpen_H h1.1
      (fun z hz => (hasDerivAt_out hz).differentiableAt.differentiableWithinAt)
      (fun z hz => outChart_mem he hz)
  have harg : InnerProductSpace.HarmonicOnNhd (fun z => -chi K*targetArgument e z) H := by
    intro z hz
    have h := ((harmonic_argument e z hz).sub
      (InnerProductSpace.harmonicAt_const (if e < 0 then π else 0))).const_smul (c := chi K*2)
    refine (InnerProductSpace.harmonicAt_congr_nhds (Eventually.of_forall fun y => ?_)).2 h
    simp only [targetArgument, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    ring
  obtain ⟨C₁, hC₁⟩ := h1.2.1
  obtain ⟨C₂, hC₂⟩ := h2.2.1
  have hb : ∀ z : ℂ, |-chi K*targetArgument e z| ≤ |chi K| * (4*π) := fun z => by
    rw [abs_mul, abs_neg]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    unfold targetArgument
    have h3 := Complex.neg_pi_lt_arg (z+e)
    have h4 := Complex.arg_le_pi (z+e)
    have h5 := Real.pi_pos
    rw [abs_le]
    split_ifs <;> constructor <;> linarith
  let E : Finset ℝ := N7_1H.marksF (w.retarget K e) ∪ {-e} ∪
    (N7_1H.marksF (w.swap.positiveTarget K (-e))).image (fun x => -x) ∪
    (N7_1H.marksF w).image (fun x => e*x/(e-x))
  refine InteractingSLE.eqOn_of_tendsto_sub_H E (fun z hz => (hout z hz).add (harg z hz)) h2.1
    (isBounded_iff_forall_norm_le.2 ⟨C₁ + |chi K| * (4*π), ?_⟩)
    (isBounded_iff_forall_norm_le.2 ⟨C₂, ?_⟩) fun y hy => ?_
  · rintro _ ⟨z, hz, rfl⟩
    exact (abs_add_le _ _).trans (add_le_add (hC₁ _ (outChart_mem he hz)) (hb z))
  · rintro _ ⟨z, hz, rfl⟩
    exact hC₂ z hz
  · have e1 : y ∉ N7_1H.marksF (w.retarget K e) := fun h => hy (by simp only [E, Finset.mem_union]; tauto)
    have e2 : y ≠ -e := fun h => hy (by
      simp only [E, Finset.mem_union, Finset.mem_singleton]; tauto)
    have e3 : -y ∉ N7_1H.marksF (w.swap.positiveTarget K (-e)) := fun h => hy (by
      refine Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨-y, h, ?_⟩))
      exact neg_neg y)
    have hey : e + y ≠ 0 := fun h => e2 (by linarith)
    have e4 : e*y/(e+y) ∉ N7_1H.marksF w := fun h => hy (by
      refine Finset.mem_union_right _ (Finset.mem_image.2 ⟨_, h, ?_⟩)
      have h6 : e - e*y/(e+y) = e^2/(e+y) := by field_simp; ring
      rw [h6]
      field_simp)
    have hm1 : e*y/(e+y) ∉ w.marks := by rw [← N7_1H.coe_marksF]; exact e4
    have hm2 : y ∉ (w.retarget K e).marks := by rw [← N7_1H.coe_marksF]; exact e1
    have hey' : (e : ℂ) + (y : ℂ) ≠ 0 := by
      rw [← Complex.ofReal_add]
      exact Complex.ofReal_ne_zero.2 hey
    have ht : Tendsto (outChart e) (𝓝[H] (y : ℂ)) (𝓝[H] ((e*y/(e+y) : ℝ) : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_,
        eventually_nhdsWithin_of_forall fun z hz => outChart_mem he hz⟩
      have hc : ContinuousAt (outChart e) (y : ℂ) :=
        continuousAt_const.sub (continuousAt_const.mul
          ((continuousAt_const.add continuousAt_id).inv₀ hey'))
      have hv : outChart e (y : ℂ) = ((e*y/(e+y) : ℝ) : ℂ) := by
        rw [outChart_eq hey']
        push_cast
        rfl
      rw [← hv]
      exact hc.tendsto.mono_left nhdsWithin_le_nhds
    have l1 := (h1.2.2 _ hm1).comp ht
    have l2 := h2.2.2 y hm2
    have l3 := (((tendsto_argument e2).sub_const (if e < 0 then π else 0)).const_mul 2).const_mul (chi K)
    have l4 := (l1.add l3).sub l2
    rw [heights_retarget hw hK he e2 e3 e4] at l4
    unfold turnAt at l4
    rw [sub_self] at l4
    refine l4.congr fun z => ?_
    simp only [Function.comp_apply, targetArgument]
    ring

/-! ### The law -/

theorem poleField35 (K : ℝ) (w : Word) (hK : 4 < K) (hw : w.branching K)
    (e : ℝ) (he : e ≠ 0) (hl : (w.retarget K e).legal) :
    HasLawOn (w.field K) (targetField K e) ((w.retarget K e).field K) := by
  have hK0 : 0 < K := by linarith
  have hord : w.ordered := hw.1.1
  have hdiff : ∀ z ∈ H, DifferentiableAt ℂ (localCoord (targetMap e)) z := fun z hz =>
    (hasDerivAt_out hz).differentiableAt.congr_of_eventuallyEq (local_eventually hz)
  have hmem : ∀ z ∈ H, localCoord (targetMap e) z ∈ H := fun z hz => by
    rw [localCoord_target hz]
    exact outChart_mem he hz
  have hbo : ∀ z ∈ H, backChart e (localCoord (targetMap e) z) = z := fun z hz => by
    rw [localCoord_target hz, back_out he hz]
  have hob : ∀ z ∈ H, localCoord (targetMap e) (backChart e z) = z := fun z hz => by
    rw [localCoord_target (backChart_mem he hz), out_back he hz]
  have hcrit : ∀ z ∈ points hWin, deriv (localCoord (targetMap e)) z ≠ 0 := fun z hz => by
    have hz' : z ∈ H := hz
    rw [(local_eventually hz').deriv_eq, (hasDerivAt_out hz').deriv]
    exact div_ne_zero (Complex.ofReal_ne_zero.2 (pow_ne_zero 2 he)) (pow_ne_zero 2 (add_ne hz'))
  have hg : ContinuousOn (fun z => -chi K*targetArgument e z) (points hWin) := by
    have h : ContinuousOn (fun z : ℂ => (z + e).arg) (points hWin) :=
      (harmonic_argument e).continuousOn
    exact continuousOn_const.mul (continuousOn_const.mul (h.sub continuousOn_const))
  have hlaw := N7_3Base.hasLawOn_pullAdd_H (f := localCoord (targetMap e)) (fInv := backChart e)
    (m := w.mean K) (g := fun z => -chi K*targetArgument e z)
    ⟨fun z hz => (hdiff z hz).differentiableWithinAt, hmem,
      fun a ha b hb h => by rw [← hbo a ha, ← hbo b hb, h],
      fun z hz => ⟨backChart e z, backChart_mem he hz, hob z hz⟩⟩
    hcrit (fun z hz => backChart_mem he hz) hbo hob hdiff (fun z hz => differentiableAt_back hz)
    (N7_3Base.continuousOn_word_mean hK0 w) hg
  have hmean : ∀ z ∈ points hWin, w.mean K (localCoord (targetMap e) z) +
      -chi K*targetArgument e z = (w.retarget K e).mean K z := fun z hz => by
    rw [localCoord_target hz]
    exact mean_retarget hord hK0 he z hz
  rw [N7_3Pocket.gffLaw_congr hmean] at hlaw
  exact hlaw

end IGBlueprint.Lib.N35_3
