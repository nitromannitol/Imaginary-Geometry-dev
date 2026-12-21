import IGBlueprint.Lib.N27_1CommonDecoder

/-! Node 27.1 (board draft, igc-c2): the opening word of a single-mark circle word is ready.

The real boundary of the opening chart is read off in closed form: with `α = arg z`,
`o.inv (cis (o.a.w + y)) = ‖z‖ · sin (y/2) / sin (α + y/2)` (`inv_cis`). The pivot is
`2π − 2α` (`pivot_eq`). So a mark of gap `t ∈ [0, 2π]` lands at a location `≥ 0` when
`t < pivot` and `≤ 0` when `pivot < t` (`location_nonneg`, `location_nonpos`): this is
exactly the side the word puts it on. For circle words with at most one entry, all of whose
weights exceed `−2`, the opening word is therefore ready (`word_ready`). The lifted words
`e.lifted ρ s` qualify when `−2 < ρ` (`word_ready_lifted`). -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Real

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

namespace OpeningWord

theorem star_exp_mul_I (t : ℝ) :
    star (Complex.exp (t * Complex.I)) = (Complex.exp (t * Complex.I))⁻¹ := by
  rw [← Complex.exp_neg, Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
    Complex.conj_I, mul_neg]

theorem ofReal_sin_eq (t : ℝ) :
    (Real.sin t : ℂ) = (Complex.exp (-(t : ℂ) * Complex.I) - Complex.exp ((t : ℂ) * Complex.I)) *
      Complex.I / 2 := by
  rw [Complex.ofReal_sin, eq_div_iff two_ne_zero, mul_comm, Complex.two_sin]

theorem arg_mem {z : ℂ} (hz : 0 < z.im) : Complex.arg z ∈ Ioo 0 π := by
  refine ⟨lt_of_le_of_ne (Complex.arg_nonneg_iff.2 hz.le) fun h => ?_,
    Complex.arg_lt_pi_iff.2 (Or.inr hz.ne')⟩
  have := (Complex.arg_eq_zero_iff.1 h.symm).2
  linarith

/-- The algebra behind `inv_cis`, in free variables. -/
theorem inv_formula (cw r c u : ℂ) (hcw : cw ≠ 0) (hr : r ≠ 0) (hc : c ≠ 0) (hu : u ≠ 0) :
    (cw * (u * u) * (r * c⁻¹) - cw * (r * c⁻¹) / (r * c) * (r * c)) /
        (cw * (u * u) - cw * (r * c⁻¹) / (r * c)) =
      r * ((u⁻¹ - u) * Complex.I / 2) / (((c * u)⁻¹ - c * u) * Complex.I / 2) := by
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  have hD1 : cw * (u * u) - cw * (r * c⁻¹) / (r * c) =
      cw * c⁻¹ * c⁻¹ * (c * u * (c * u) - 1) := by
    field_simp
    try ring
  have hD2 : ((c * u)⁻¹ - c * u) * Complex.I / 2 =
      (c * u)⁻¹ * Complex.I / 2 * (1 - c * u * (c * u)) := by
    field_simp
    try ring
  by_cases hd : c * u * (c * u) = 1
  · rw [hD1, hD2, hd, sub_self, mul_zero, mul_zero, div_zero, div_zero]
  · have hk1 : cw * c⁻¹ * c⁻¹ ≠ 0 := by simp [hcw, hc]
    have hk2 : (c * u)⁻¹ * Complex.I / 2 ≠ 0 := by simp [hc, hu, hI]
    have h1 : c * u * (c * u) - 1 ≠ 0 := sub_ne_zero.2 hd
    have h2 : 1 - c * u * (c * u) ≠ 0 := sub_ne_zero.2 (Ne.symm hd)
    have hden1 : cw * (u * u) - cw * (r * c⁻¹) / (r * c) ≠ 0 := by
      rw [hD1]; exact mul_ne_zero hk1 h1
    have hden2 : ((c * u)⁻¹ - c * u) * Complex.I / 2 ≠ 0 := by
      rw [hD2]; exact mul_ne_zero hk2 h2
    rw [div_eq_div_iff hden1 hden2]
    field_simp
    try ring

/-- **The opening chart's inverse on the unit circle, in closed form.** -/
theorem inv_cis (o : Opening) (hz : 0 < o.z.im) (y : ℝ) :
    o.inv (cis (o.a.w + y)) =
      ((‖o.z‖ * Real.sin (y / 2) / Real.sin (Complex.arg o.z + y / 2) : ℝ) : ℂ) := by
  have hz0 : o.z ≠ 0 := fun h => by rw [h, Complex.zero_im] at hz; exact lt_irrefl 0 hz
  obtain ⟨r, hr⟩ : ∃ r : ℂ, r = (‖o.z‖ : ℂ) := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℂ, c = Complex.exp ((Complex.arg o.z : ℂ) * Complex.I) := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : ℂ, u = Complex.exp (((y / 2 : ℝ) : ℂ) * Complex.I) := ⟨_, rfl⟩
  obtain ⟨cw, hcw⟩ : ∃ cw : ℂ, cw = cis o.a.w := ⟨_, rfl⟩
  have hr0 : r ≠ 0 := by rw [hr]; exact Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz0)
  have hc0 : c ≠ 0 := by rw [hc]; exact Complex.exp_ne_zero _
  have hu0 : u ≠ 0 := by rw [hu]; exact Complex.exp_ne_zero _
  have hcw0 : cw ≠ 0 := by rw [hcw]; exact Complex.exp_ne_zero _
  have hzrc : o.z = r * c := by rw [hr, hc]; exact (Complex.norm_mul_exp_arg_mul_I o.z).symm
  have hsz : star o.z = r * c⁻¹ := by
    rw [hr, hc]
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I o.z]
    rw [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.star_def, star_exp_mul_I]
  have hv : cis (o.a.w + y) = cw * (u * u) := by
    rw [hcw, hu]
    unfold cis
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hP : o.poleImage = cw * (r * c⁻¹) / (r * c) := by
    show cis o.a.w * star o.z / o.z = _
    rw [hsz, ← hcw]
    exact congrArg (fun t => cw * (r * c⁻¹) / t) hzrc
  have hPz : o.poleImage * o.z = cw * (r * c⁻¹) / (r * c) * (r * c) := by
    rw [hP]
    exact congrArg (fun t => cw * (r * c⁻¹) / (r * c) * t) hzrc
  have hs1 : ((Real.sin (y / 2) : ℝ) : ℂ) = (u⁻¹ - u) * Complex.I / 2 := by
    rw [ofReal_sin_eq, hu, ← Complex.exp_neg, neg_mul]
  have hs2 : ((Real.sin (Complex.arg o.z + y / 2) : ℝ) : ℂ) =
      ((c * u)⁻¹ - c * u) * Complex.I / 2 := by
    have e1 : ((Complex.arg o.z + y / 2 : ℝ) : ℂ) * Complex.I =
        (Complex.arg o.z : ℂ) * Complex.I + ((y / 2 : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [ofReal_sin_eq, neg_mul, e1, neg_add, Complex.exp_add, Complex.exp_add, Complex.exp_neg,
      Complex.exp_neg, ← hc, ← hu, mul_inv]
  show (cis (o.a.w + y) * star o.z - o.poleImage * o.z) / (cis (o.a.w + y) - o.poleImage) = _
  rw [Complex.ofReal_div, Complex.ofReal_mul, ← hr, hs1, hs2, hPz, hv, hsz, hP]
  exact inv_formula cw r c u hcw0 hr0 hc0 hu0

/-- `cis` sees the gap modulo full turns. -/
theorem cis_v (a : CircleWord) (i : a.Idx) : cis (a.v i) = cis (a.w + a.gap i) := by
  unfold cis
  refine Complex.exp_eq_exp_iff_exists_int.2 ⟨-(a.turns i), ?_⟩
  simp only [CircleWord.gap, CircleWord.offset]
  push_cast
  ring

theorem location_eq (o : Opening) (hz : 0 < o.z.im) (i : o.a.Idx) :
    o.location i = ‖o.z‖ * Real.sin (o.a.gap i / 2) /
      Real.sin (Complex.arg o.z + o.a.gap i / 2) := by
  show (o.inv (cis (o.a.v i))).re = _
  rw [cis_v, inv_cis o hz, Complex.ofReal_re]

/-- The pole image in polar form. -/
theorem poleImage_eq (o : Opening) (hz : 0 < o.z.im) :
    o.poleImage = cis o.a.w * ((Complex.exp ((Complex.arg o.z : ℂ) * Complex.I))⁻¹ *
      (Complex.exp ((Complex.arg o.z : ℂ) * Complex.I))⁻¹) := by
  have hz0 : o.z ≠ 0 := fun h => by rw [h, Complex.zero_im] at hz; exact lt_irrefl 0 hz
  obtain ⟨r, hr⟩ : ∃ r : ℂ, r = (‖o.z‖ : ℂ) := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℂ, c = Complex.exp ((Complex.arg o.z : ℂ) * Complex.I) := ⟨_, rfl⟩
  obtain ⟨cw, hcw⟩ : ∃ cw : ℂ, cw = cis o.a.w := ⟨_, rfl⟩
  have hr0 : r ≠ 0 := by rw [hr]; exact Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz0)
  have hc0 : c ≠ 0 := by rw [hc]; exact Complex.exp_ne_zero _
  have hzrc : o.z = r * c := by rw [hr, hc]; exact (Complex.norm_mul_exp_arg_mul_I o.z).symm
  have hsz : star o.z = r * c⁻¹ := by
    rw [hr, hc]
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I o.z]
    rw [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.star_def, star_exp_mul_I]
  show cis o.a.w * star o.z / o.z = _
  rw [← hc, ← hcw, hsz, hzrc]
  field_simp
  try ring

/-- **The pivot is `2π − 2 arg z`.** -/
theorem pivot_eq (o : Opening) (hz : 0 < o.z.im) : o.pivot = 2 * π - 2 * Complex.arg o.z := by
  have hα := arg_mem hz
  have hz0 : o.z ≠ 0 := fun h => by rw [h, Complex.zero_im] at hz; exact lt_irrefl 0 hz
  set y₀ := 2 * π - 2 * Complex.arg o.z with hy₀
  have hmem : y₀ ∈ Ioo 0 fullTurn := by
    unfold fullTurn
    constructor <;> linarith [hα.1, hα.2]
  have hcis : cis (o.a.w + y₀) = o.poleImage := by
    rw [poleImage_eq o hz]
    unfold cis
    rw [← Complex.exp_neg, ← Complex.exp_add, ← Complex.exp_add]
    refine Complex.exp_eq_exp_iff_exists_int.2 ⟨1, ?_⟩
    rw [hy₀]
    push_cast
    ring
  have hspec : o.pivot ∈ Ioo 0 fullTurn ∧ cis (o.a.w + o.pivot) = o.poleImage :=
    Classical.epsilon_spec (p := fun y => y ∈ Ioo 0 fullTurn ∧ cis (o.a.w + y) = o.poleImage)
      ⟨y₀, hmem, hcis⟩
  have heq : cis (o.a.w + o.pivot) = cis (o.a.w + y₀) := hspec.2.trans hcis.symm
  unfold cis at heq
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 heq
  have h3 : (((o.pivot - y₀ - n * (2 * π) : ℝ)) : ℂ) * Complex.I = 0 := by
    push_cast at hn ⊢
    linear_combination hn
  have h4 : o.pivot - y₀ - n * (2 * π) = 0 := by
    rcases mul_eq_zero.1 h3 with h | h
    · exact_mod_cast h
    · exact absurd h Complex.I_ne_zero
  have hp := hspec.1
  unfold fullTurn at hp hmem
  have h2π : (0 : ℝ) ≤ 2 * π := by positivity
  have hn1 : (n : ℝ) < 1 := by
    by_contra h
    push_neg at h
    have := mul_le_mul_of_nonneg_right h h2π
    linarith [hp.1, hp.2, hmem.1, hmem.2]
  have hn2 : (-1 : ℝ) < n := by
    by_contra h
    push_neg at h
    have := mul_le_mul_of_nonneg_right h h2π
    linarith [hp.1, hp.2, hmem.1, hmem.2]
  have hn0 : n = 0 := by
    have h1 : n < 1 := by exact_mod_cast hn1
    have h2 : -1 < n := by exact_mod_cast hn2
    omega
  rw [hn0, Int.cast_zero, zero_mul, sub_zero, sub_eq_zero] at h4
  exact h4

theorem location_nonneg (o : Opening) (hz : 0 < o.z.im) (i : o.a.Idx)
    (hg : o.a.gap i ∈ Icc 0 (2 * π)) (hlt : o.a.gap i < o.pivot) : 0 ≤ o.location i := by
  rw [location_eq o hz]
  rw [pivot_eq o hz] at hlt
  have hα := arg_mem hz
  have hs : 0 ≤ Real.sin (o.a.gap i / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hg.1]) (by linarith [hg.2])
  have hs' : 0 < Real.sin (Complex.arg o.z + o.a.gap i / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hg.1, hα.1]) (by linarith)
  exact div_nonneg (mul_nonneg (norm_nonneg _) hs) hs'.le

theorem location_nonpos (o : Opening) (hz : 0 < o.z.im) (i : o.a.Idx)
    (hg : o.a.gap i ∈ Icc 0 (2 * π)) (hlt : o.pivot < o.a.gap i) : o.location i ≤ 0 := by
  rw [location_eq o hz]
  rw [pivot_eq o hz] at hlt
  have hα := arg_mem hz
  have hs : 0 ≤ Real.sin (o.a.gap i / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hg.1]) (by linarith [hg.2])
  have hs' : Real.sin (Complex.arg o.z + o.a.gap i / 2) < 0 := by
    rw [← Real.sin_sub_two_pi]
    exact Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [hg.2, hα.2]) (by linarith)
  exact div_nonpos_of_nonneg_of_nonpos (mul_nonneg (norm_nonneg _) hs) hs'.le

theorem mem_left {o : Opening} {m : ℝ × ℝ} (h : m ∈ o.word.left) :
    ∃ j, o.pivot < o.a.gap j ∧ m = (o.location j, o.a.ρ j) := by
  simp only [Opening.word, List.mem_map, List.mem_filter, List.mem_reverse,
    decide_eq_true_eq] at h
  obtain ⟨j, ⟨-, hj⟩, rfl⟩ := h
  exact ⟨j, hj, rfl⟩

theorem mem_right {o : Opening} {m : ℝ × ℝ} (h : m ∈ o.word.right) :
    ∃ j, o.a.gap j < o.pivot ∧ m = (o.location j, o.a.ρ j) := by
  simp only [Opening.word, List.mem_map, List.mem_filter, decide_eq_true_eq] at h
  obtain ⟨j, ⟨-, hj⟩, rfl⟩ := h
  exact ⟨j, hj, rfl⟩

theorem length_left_le (o : Opening) : o.word.left.length ≤ o.a.data.length := by
  simp only [Opening.word, List.length_map]
  exact (List.length_filter_le _ _).trans (by simp)

theorem length_right_le (o : Opening) : o.word.right.length ≤ o.a.data.length := by
  simp only [Opening.word, List.length_map]
  exact (List.length_filter_le _ _).trans (by simp)

theorem sum_gt_of_subsingleton {n : ℕ} (hsub : ∀ a b : Fin n, a = b) (S : Finset (Fin n))
    (f : Fin n → ℝ) (hf : ∀ i, -2 < f i) : -2 < ∑ i ∈ S, f i := by
  by_cases hS : S = ∅
  · rw [hS, Finset.sum_empty]; norm_num
  · obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.2 hS
    rw [Finset.eq_singleton_iff_unique_mem.2 ⟨hi, fun j _ => hsub j i⟩, Finset.sum_singleton]
    exact hf i

/-- **The opening word of a circle word with at most one entry is ready**, when its weights
exceed `−2`. -/
theorem word_ready (o : Opening) (hz : 0 < o.z.im) (hord : o.a.ordered)
    (hlen : o.a.data.length ≤ 1) (hρ : ∀ j, -2 < o.a.ρ j) : o.word.ready := by
  have hsubL : ∀ a b : Fin o.word.left.length, a = b := fun a b => by
    have := length_left_le o; have := a.isLt; have := b.isLt
    exact Fin.ext (by omega)
  have hsubR : ∀ a b : Fin o.word.right.length, a = b := fun a b => by
    have := length_right_le o; have := a.isLt; have := b.isLt
    exact Fin.ext (by omega)
  have hL : ∀ i, (o.word.left.get i).1 ≤ 0 ∧ -2 < (o.word.left.get i).2 := fun i => by
    obtain ⟨j, hj, hm⟩ := mem_left (List.get_mem o.word.left i)
    rw [hm]
    exact ⟨location_nonpos o hz j (hord.2 j) hj, hρ j⟩
  have hR : ∀ i, 0 ≤ (o.word.right.get i).1 ∧ -2 < (o.word.right.get i).2 := fun i => by
    obtain ⟨j, hj, hm⟩ := mem_right (List.get_mem o.word.right i)
    rw [hm]
    exact ⟨location_nonneg o hz j (hord.2 j) hj, hρ j⟩
  refine ⟨⟨fun a b _ => le_of_eq (congrArg o.word.xL (hsubL b a)), fun i => (hL i).1,
    fun a b _ => le_of_eq (congrArg o.word.xR (hsubR a b)), fun i => (hR i).1⟩, ?_⟩
  unfold InteractingSLE.ForceWord.ThresholdCondition
  push_neg
  exact ⟨sum_gt_of_subsingleton hsubL _ _ fun i => (hL i).2,
    sum_gt_of_subsingleton hsubR _ _ fun i => (hR i).2⟩

theorem lifted_length (e : PlaneRay) (ρ s : ℝ) : (e.lifted ρ s).data.length ≤ 1 := le_refl 1

theorem lifted_ρ (e : PlaneRay) {ρ : ℝ} (hρ : -2 < ρ) (s : ℝ) :
    ∀ j, -2 < (e.lifted ρ s).ρ j := by
  intro j
  obtain ⟨k, hk⟩ := j
  have hk1 : k < 1 := hk
  obtain rfl : k = 0 := by omega
  exact hρ

/-- **The opening word of a lifted word is ready.** -/
theorem word_ready_lifted (o : Opening) (hv : o.valid) (hz : 0 < o.z.im) {e : PlaneRay}
    {ρ s : ℝ} (hρ : -2 < ρ) (ho : o.a = e.lifted ρ s) : o.word.ready := by
  have hord : o.a.ordered := hv.1.1
  obtain ⟨a, z, R, x⟩ := o
  change a = e.lifted ρ s at ho
  subst ho
  exact word_ready _ hz hord (lifted_length e ρ s) (lifted_ρ e hρ s)

/-- A mark strictly inside the circle arc and off the pole has a nonzero location. -/
theorem location_ne_zero (o : Opening) (hz : 0 < o.z.im) (i : o.a.Idx)
    (hg : o.a.gap i ∈ Ioo 0 (2 * π)) (hp : o.a.gap i ≠ o.pivot) : o.location i ≠ 0 := by
  rw [location_eq o hz]
  rw [pivot_eq o hz] at hp
  have hα := arg_mem hz
  have hz0 : o.z ≠ 0 := fun h => by rw [h, Complex.zero_im] at hz; exact lt_irrefl 0 hz
  have hs : 0 < Real.sin (o.a.gap i / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hg.1]) (by linarith [hg.2])
  have hs' : Real.sin (Complex.arg o.z + o.a.gap i / 2) ≠ 0 := by
    intro h0
    rcases lt_or_gt_of_ne (show Complex.arg o.z + o.a.gap i / 2 ≠ π from fun h =>
      hp (by linarith)) with hlt | hgt
    · exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [hg.1, hα.1]) hlt).ne' h0
    · have : Real.sin (Complex.arg o.z + o.a.gap i / 2) < 0 := by
        rw [← Real.sin_sub_two_pi]
        exact Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [hg.2, hα.2]) (by linarith)
      exact this.ne h0
  exact div_ne_zero (mul_ne_zero (norm_ne_zero_iff.2 hz0) hs.ne') hs'

/-- Word mark locations are opening locations: a flat that avoids every opening location
avoids every mark of the word. -/
theorem word_locations_outside {o : Opening} {l r : ℝ} (h : ∀ j, o.location j ∉ Ioo l r) :
    ∀ x ∈ Ioo l r, x ∉ Set.range o.word.xL ∪ Set.range o.word.xR := by
  intro x hx hmem
  rcases hmem with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · obtain ⟨j, -, hm⟩ := mem_left (List.get_mem o.word.left i)
    change (o.word.left.get i).1 ∈ Ioo l r at hx
    rw [hm] at hx
    exact h j hx
  · obtain ⟨j, -, hm⟩ := mem_right (List.get_mem o.word.right i)
    change (o.word.right.get i).1 ∈ Ioo l r at hx
    rw [hm] at hx
    exact h j hx

/-- **The uniform ray-step decoder for lifted openings.** The bare 4.6 opening graph of the
nest decodes every tested law of a valid lifted opening whose single mark lies off the outer
flat. -/
theorem ae_decode_ray_lifted {k : ℝ} (hk : 0 < k) (h41 : N4_6.Launch41 k) {o : Opening}
    (hv : o.valid) {e : PlaneRay} {ρ s : ℝ} (hρ : -2 < ρ) (ho : o.a = e.lifted ρ s)
    {N : Nest} (hN : N.valid) (hfar : ∀ j, o.location j ∉ Ioo N.outer.l N.outer.r)
    {J : Measure (Curve × Fld N.middle.inside)} (ht : o.tested N k J)
    {G : Fld N.middle.inside → Curve} (hG : atOpening N k .bare G) :
    ∀ᵐ y ∂J, G y.2 = y.1 := by
  have hz : 0 < o.z.im := by linarith [hv.2.1, hv.2.2.1]
  exact ae_decode_ray_step' hk h41 hN ht (word_ready_lifted o hv hz hρ ho)
    (word_locations_outside hfar) hG

/-! ### The edge case: the mark at the tip (location `0`) -/

theorem ofFn_eq_singleton (o : Opening) (hlen : o.a.data.length = 1) (i0 : o.a.Idx) :
    (List.ofFn fun i : o.a.Idx => i) = [i0] := by
  have h := List.eq_replicate_iff.2
    ⟨(by simp [hlen] : (List.ofFn fun i : o.a.Idx => i).length = 1), fun b _ =>
      Fin.ext (by have := b.isLt; have := i0.isLt; omega)⟩
  simpa using h

theorem word_of_lt_pivot (o : Opening) (hlen : o.a.data.length = 1) (i0 : o.a.Idx)
    (h : o.a.gap i0 < o.pivot) : o.word = ⟨[], [(o.location i0, o.a.ρ i0)]⟩ := by
  have hl := ofFn_eq_singleton o hlen i0
  have hn : ¬ o.pivot < o.a.gap i0 := not_lt.2 h.le
  simp [Opening.word, hl, hn, h]

theorem word_of_pivot_lt (o : Opening) (hlen : o.a.data.length = 1) (i0 : o.a.Idx)
    (h : o.pivot < o.a.gap i0) : o.word = ⟨[(o.location i0, o.a.ρ i0)], []⟩ := by
  have hl := ofFn_eq_singleton o hlen i0
  have hn : ¬ o.a.gap i0 < o.pivot := not_lt.2 h.le
  simp [Opening.word, hl, hn, h]

theorem location_zero_of_gap (o : Opening) (hz : 0 < o.z.im) (i : o.a.Idx)
    (hg : o.a.gap i = 0 ∨ o.a.gap i = 2 * π) : o.location i = 0 := by
  rcases hg with h | h
  · rw [location_eq o hz, h, zero_div, Real.sin_zero, mul_zero, zero_div]
  · rw [location_eq o hz, h, show 2 * π / 2 = π by ring, Real.sin_pi, mul_zero, zero_div]

theorem lifted_ρ_eq (o : Opening) {e : PlaneRay} {ρ s : ℝ} (ho : o.a = e.lifted ρ s) :
    ∀ j, o.a.ρ j = ρ := by
  obtain ⟨a, z, R, x⟩ := o
  change a = e.lifted ρ s at ho
  subst ho
  intro j
  obtain ⟨k, hk⟩ := j
  have hk1 : k < 1 := hk
  obtain rfl : k = 0 := by omega
  rfl

theorem lifted_length_eq (o : Opening) {e : PlaneRay} {ρ s : ℝ} (ho : o.a = e.lifted ρ s) :
    o.a.data.length = 1 := by
  rw [ho]; rfl

/-- **Ray decoder in the edge case `gap = 0`** (force point at the tip, `X(s) = 2π`): the
opening word is the fixed word with one mark `(0, ρ)` on the right, decoded by its own fixed
4.6 opening graph. -/
theorem ae_decode_ray_lifted_right0 {k : ℝ} (hk : 0 < k) (h41 : N4_6.Launch41 k)
    {o : Opening} (hv : o.valid) {e : PlaneRay} {ρ s : ℝ} (hρ : -2 < ρ)
    (ho : o.a = e.lifted ρ s) (hgap : ∀ j, o.a.gap j = 0) {N : Nest} (hN : N.valid)
    {J : Measure (Curve × Fld N.middle.inside)} (ht : o.tested N k J)
    {G : Fld N.middle.inside → Curve} (hG : atOpening N k ⟨[], [(0, ρ)]⟩ G) :
    ∀ᵐ y ∂J, G y.2 = y.1 := by
  have hz : 0 < o.z.im := by linarith [hv.2.1, hv.2.2.1]
  have hw := word_ready_lifted o hv hz hρ ho
  have hlen := lifted_length_eq o ho
  let i0 : o.a.Idx := ⟨0, by rw [hlen]; exact Nat.one_pos⟩
  have hlt : o.a.gap i0 < o.pivot := by
    rw [hgap i0, pivot_eq o hz]; linarith [(arg_mem hz).2]
  have hword : o.word = ⟨[], [(0, ρ)]⟩ := by
    rw [word_of_lt_pivot o hlen i0 hlt, location_zero_of_gap o hz i0 (Or.inl (hgap i0)),
      lifted_ρ_eq o ho i0]
  have hw0 : (⟨[], [(0, ρ)]⟩ : Word).ready := hword ▸ hw
  have hmatch : o.model.matchesOn N k (N4_6.idLaunch ⟨[], [(0, ρ)]⟩) := by
    show (N4_6.idLaunch o.word).matchesOn N k _
    rw [hword]
    exact N4_6.idLaunch_matches N k _
  exact ae_decode_ray_step_word hk h41 hN ht (model_valid hN hw) hw0 hmatch hG

/-- **Ray decoder in the edge case `gap = 2π`** (force point at the tip, `X(s) = 0`): one mark
`(0, ρ)` on the left. -/
theorem ae_decode_ray_lifted_left0 {k : ℝ} (hk : 0 < k) (h41 : N4_6.Launch41 k)
    {o : Opening} (hv : o.valid) {e : PlaneRay} {ρ s : ℝ} (hρ : -2 < ρ)
    (ho : o.a = e.lifted ρ s) (hgap : ∀ j, o.a.gap j = 2 * π) {N : Nest} (hN : N.valid)
    {J : Measure (Curve × Fld N.middle.inside)} (ht : o.tested N k J)
    {G : Fld N.middle.inside → Curve} (hG : atOpening N k ⟨[(0, ρ)], []⟩ G) :
    ∀ᵐ y ∂J, G y.2 = y.1 := by
  have hz : 0 < o.z.im := by linarith [hv.2.1, hv.2.2.1]
  have hw := word_ready_lifted o hv hz hρ ho
  have hlen := lifted_length_eq o ho
  let i0 : o.a.Idx := ⟨0, by rw [hlen]; exact Nat.one_pos⟩
  have hlt : o.pivot < o.a.gap i0 := by
    rw [hgap i0, pivot_eq o hz]; linarith [(arg_mem hz).1]
  have hword : o.word = ⟨[(0, ρ)], []⟩ := by
    rw [word_of_pivot_lt o hlen i0 hlt, location_zero_of_gap o hz i0 (Or.inr (hgap i0)),
      lifted_ρ_eq o ho i0]
  have hw0 : (⟨[(0, ρ)], []⟩ : Word).ready := hword ▸ hw
  have hmatch : o.model.matchesOn N k (N4_6.idLaunch ⟨[(0, ρ)], []⟩) := by
    show (N4_6.idLaunch o.word).matchesOn N k _
    rw [hword]
    exact N4_6.idLaunch_matches N k _
  exact ae_decode_ray_step_word hk h41 hN ht (model_valid hN hw) hw0 hmatch hG

end OpeningWord

end IGBlueprint.Lib.N27_1
