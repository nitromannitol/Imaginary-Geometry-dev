import IGBlueprint.Lib.N72_0FinJra
import IGBlueprint.Lib.N24_2Fin
import IGBlueprint.Lib.N25_1Fin

/-!
# Node 72.0, JoinStep: the first piece of the driver is read near the start, by one function for all words

`Fit U x R`: the word `U` starts at the angle `0`, its marks are at distance `10 R` from the start and avoid the pole of the opening `op U x R`.
`Pc δ R r`: the increments of the driver before `δ`, on the event that they are at most `R/8`. `read_piece`: one function reads `Pc` from the local field, for all
words `U` with `Fit U x R` and all constants.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_0Fin.Loj

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N24_1Fin IGBlueprint.Lib.N21_1Pair IGBlueprint.Lib.N22_1Fin
open IGBlueprint.Lib.N24_2Fin (Rg ae_rg stdAe_pair cut_inj)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

/-- The opening of the word `U` with the target `x + i` and the radius `R`. -/
def op (U : CircleWord) (x R : ℝ) : Opening := ⟨U, (x : ℂ) + Complex.I, R, 7 * R / 4⟩

structure Fit (U : CircleWord) (x R : ℝ) : Prop where
  legal : U.legal
  zero : U.w = 0
  pos : 0 < R
  small : 8 * R < 1
  gap : ∀ i, U.gap i ∈ Icc (10 * R) (2 * π - 10 * R)
  pole : ∀ i, cis (U.v i) ≠ (op U x R).poleImage

variable {U U' : CircleWord} {x R q b C C' : ℝ} {δ : ℝ≥0} {r r' : Radial}

theorem op_im (U : CircleWord) (x R : ℝ) : (op U x R).z.im = 1 := by simp [op]

theorem norm_op_z (U : CircleWord) (x R : ℝ) : 1 ≤ ‖(op U x R).z‖ := by
  have := Complex.abs_im_le_norm (op U x R).z
  rwa [op_im, abs_one] at this

theorem cis_v (U : CircleWord) (i : U.Idx) : cis (U.v i) = cis (U.w + U.gap i) := by
  unfold CircleWord.gap CircleWord.offset
  rw [show U.w + (U.v i + 2 * π * (U.turns i : ℝ) - U.w) = U.v i + 2 * π * (U.turns i : ℝ) by ring]
  unfold cis
  rw [Complex.exp_eq_exp_iff_exists_int]
  exact ⟨-U.turns i, by push_cast; ring⟩

theorem inv_real {o : Opening} (hz : 0 < o.z.im) {i : o.a.Idx} (hm : cis (o.a.v i) ≠ o.poleImage) : o.inv (cis (o.a.v i)) = ((o.location i : ℝ) : ℂ) := by
  have hs : Real.sin ((th0 o - o.a.v i) / 2) ≠ 0 := by
    intro h0
    apply hm
    rw [← (pivot_spec o hz).2]
    obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.1 h0
    have : th0 o = o.a.v i + k * (2 * Real.pi) := by linarith
    rw [this]
    unfold cis
    push_cast
    rw [add_mul, Complex.exp_add, show (k : ℂ) * (2 * Real.pi) * Complex.I = (k : ℂ) * (2 * Real.pi * Complex.I) by ring, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [Opening.location, inv_eq o hm, SW.mob_eq, ← (pivot_spec o hz).2, SW.cay_cis hs, ← Complex.ofReal_mul, ← Complex.ofReal_add, Complex.ofReal_re]

theorem nc (t : ℝ) : ‖cis t‖ = 1 := by unfold cis; exact Complex.norm_exp_ofReal_mul_I t

/-- The mark is far from the start in the half-plane. -/
theorem location_far (hz : ∀ i, cis (U.v i) ≠ (op U x R).poleImage) (hR : 0 < R) (hg : ∀ i, U.gap i ∈ Icc (10 * R) (2 * π - 10 * R)) (i : U.Idx) :
    3 * R ≤ |(op U x R).location i| := by
  set o := op U x R with ho
  have him : o.z.im = 1 := op_im U x R
  have hz0 : 0 < o.z.im := by rw [him]; exact one_pos
  set y := o.location i with hy
  have h1 : o.f y = cis (U.v i) := by
    have h2 := f_inv hz0 (hz i)
    rw [hy]
    exact (congrArg o.f (inv_real (o := o) hz0 (i := i) (hz i)).symm).trans h2
  have h0 : o.f 0 = cis U.w := f_zero hz0
  have hzc : (y : ℂ) - star o.z ≠ 0 := fun h => by
    have := congrArg Complex.im h
    simp at this; linarith
  have hzn : o.z ≠ 0 := z_ne hz0
  have h2 : cis (U.v i) - cis U.w = cis U.w * (y * (star o.z - o.z)) / (o.z * (y - star o.z)) := by
    rw [← h1, ← h0]
    have hs : star o.z ≠ 0 := star_ne_zero.2 hzn
    rw [h0]
    unfold Opening.f Opening.poleImage
    show cis U.w * star o.z / o.z * (y - o.z) / (y - star o.z) - cis U.w = _
    field_simp
    ring
  have h3 : ‖cis (U.v i) - cis U.w‖ ≤ 2 * |y| := by
    rw [h2, norm_div, norm_mul, norm_mul, norm_mul, nc, one_mul, Complex.norm_real, Real.norm_eq_abs]
    have h4 : ‖star o.z - o.z‖ = 2 := by
      have : star o.z - o.z = -(2 * Complex.I) := by
        apply Complex.ext
        · simp
        · simp [him]; norm_num
      rw [this, norm_neg, norm_mul, Complex.norm_I]; norm_num
    have h5 : 1 ≤ ‖(y : ℂ) - star o.z‖ := by
      have := Complex.abs_im_le_norm ((y : ℂ) - star o.z)
      have h6 : ((y : ℂ) - star o.z).im = 1 := by simp [him]
      rwa [h6, abs_one] at this
    have h6 : 1 ≤ ‖o.z‖ := norm_op_z U x R
    rw [h4]
    refine (div_le_self (by positivity) (one_le_mul_of_one_le_of_one_le h6 h5)).trans (by linarith)
  have h4 : 2 / π * (10 * R) ≤ ‖cis (U.v i) - cis U.w‖ := by
    rw [cis_v, show cis (U.w + U.gap i) - cis U.w = cis U.w * (cis (U.gap i) - 1) by rw [N25_1Fin.cis_add]; ring, norm_mul, nc, one_mul]
    have h5 : ‖cis (U.gap i) - 1‖ = 2 * |Real.sin (U.gap i / 2)| := by
      unfold cis
      rw [show ((U.gap i : ℝ) : ℂ) * Complex.I = Complex.I * ((U.gap i : ℝ) : ℂ) by ring, Complex.norm_exp_I_mul_ofReal_sub_one, norm_mul,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_two]
    rw [h5]
    have hp := Real.pi_pos
    obtain ⟨g1, g2⟩ := hg i
    have h6 : ∀ t ∈ Icc (10 * R / 2) (π / 2), 2 / π * (10 * R / 2) ≤ Real.sin t := fun t ht =>
      (mul_le_mul_of_nonneg_left ht.1 (by positivity)).trans (Real.mul_le_sin (by linarith [ht.1]) ht.2)
    have h7 : 2 / π * (10 * R / 2) ≤ Real.sin (U.gap i / 2) := by
      rcases le_total (U.gap i / 2) (π / 2) with h | h
      · exact h6 _ ⟨by linarith, h⟩
      · rw [← Real.sin_pi_sub]; exact h6 _ ⟨by linarith, by linarith⟩
    have h8 := h7.trans (le_abs_self _)
    linarith
  have h5 : (6 : ℝ) / 10 ≤ 2 / π := by
    rw [div_le_div_iff₀ (by norm_num) Real.pi_pos]; linarith [Real.pi_lt_d2]
  nlinarith

theorem word_marks (o : Opening) {y : ℝ} (hy : y ∈ range o.word.xL ∪ range o.word.xR) : ∃ i, y = o.location i := by
  have key : ∀ {l : List (ℝ × ℝ)} {k : List o.a.Idx} (j : Fin l.length), l = k.map (fun i => (o.location i, o.a.ρ i)) → ∃ i, (l.get j).1 = o.location i :=
    fun {l k} j h => by
    subst h
    obtain ⟨i, -, hi⟩ := List.mem_map.1 (List.get_mem (k.map fun i => (o.location i, o.a.ρ i)) j)
    exact ⟨i, (congrArg Prod.fst hi).symm⟩
  rcases hy with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · exact key j rfl
  · exact key j rfl

theorem Fit.far (h : Fit U x R) (i : U.Idx) : 3 * R ≤ |(op U x R).location i| := location_far h.pole h.pos h.gap i

theorem Fit.clear (h : Fit U x R) : Clear (op U x R).word R := by
  rintro y (h1 | h1) h0
  · exact absurd h1 h0
  · obtain ⟨i, rfl⟩ := word_marks _ h1
    exact h.far i

theorem Fit.off (h : Fit U x R) : Off (op U x R).word := by
  have key : ∀ y ∈ range (op U x R).word.xL ∪ range (op U x R).word.xR, y ≠ 0 := fun y hy h0 => by
    obtain ⟨i, hi⟩ := word_marks _ hy
    have := h.far i
    rw [← hi, h0, abs_zero] at this
    linarith [h.pos]
  exact ⟨fun i => key _ (Or.inl ⟨i, rfl⟩), fun i => key _ (Or.inr ⟨i, rfl⟩)⟩

theorem Fit.valid (h : Fit U x R) : (op U x R).valid := by
  have hR := h.pos
  have e : |(op U x R).x| = 7 * R / 4 := abs_of_pos (show 0 < 7 * R / 4 by positivity)
  refine ⟨h.legal, hR, ?_, h.pole, ?_, fun hm => ?_⟩
  · rw [op_im]; exact h.small
  · rw [e]; constructor <;> show _ < _ <;> simp only [op] <;> linarith
  · have h1 := h.clear _ hm fun h0 => by rw [h0, abs_zero] at e; linarith
    rw [e] at h1; linarith

/-- The chart is small near the base point. -/
theorem norm_inv_lt (hR : 0 < R) (hx : x ∈ Icc (0 : ℝ) 1) {v : ℂ} (hR1 : 8 * R < 1) (hv : dist v (cis U.w) < R / 2) : ‖(op U x R).inv v‖ < R := by
  set o := op U x R with ho
  have him : o.z.im = 1 := op_im U x R
  have hz0 : o.z ≠ 0 := z_ne (by rw [him]; exact one_pos)
  have hns : ‖star o.z‖ = ‖o.z‖ := by rw [norm_star]
  have hre : o.z.re = x := by simp [ho, op]
  have hz : ‖o.z‖ ≤ 3 / 2 := by
    have h1 : ‖o.z‖ ^ 2 = o.z.re ^ 2 + o.z.im ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [him, hre] at h1
    nlinarith [hx.1, hx.2, norm_nonneg o.z]
  have hPm : o.poleImage * o.z = cis U.w * star o.z := by unfold Opening.poleImage; exact div_mul_cancel₀ _ hz0
  have hd : 2 = ‖cis U.w - o.poleImage‖ * ‖o.z‖ := by
    rw [← norm_mul, sub_mul, hPm, ← mul_sub, norm_mul, nc, one_mul]
    have : o.z - star o.z = 2 * Complex.I := by
      apply Complex.ext
      · simp
      · simp [him]; norm_num
    rw [this, norm_mul, Complex.norm_I]; norm_num
  have hd' : 4 / 3 ≤ ‖cis U.w - o.poleImage‖ := by
    by_contra hc
    push Not at hc
    nlinarith [norm_nonneg o.z, norm_nonneg (cis U.w - o.poleImage)]
  rw [dist_eq_norm] at hv
  have hvP : 1 ≤ ‖v - o.poleImage‖ := by
    have h2 := norm_sub_le (v - o.poleImage) (v - cis U.w)
    rw [show v - o.poleImage - (v - cis U.w) = cis U.w - o.poleImage by ring] at h2
    linarith
  have hnum : v * star o.z - o.poleImage * o.z = (v - cis U.w) * star o.z := by rw [hPm]; ring
  unfold Opening.inv
  rw [hnum, norm_div, norm_mul, hns, div_lt_iff₀ (by linarith)]
  nlinarith [norm_nonneg (v - cis U.w), norm_nonneg o.z]

/-- **Uniform room inside the opening.** -/
theorem lt_time (hf : Fit U x R) (hx : x ∈ Icc (0 : ℝ) 1) (hr : Reg (op U x R) r) {t : ℝ≥0} (ht : (t : ℝ) < R ^ 2 / 256)
    (hw : ∀ u ≤ t, |r.W u - r.W 0| ≤ R / 8) : t < (op U x R).time r := by
  set o := op U x R with ho
  have hg := geo_of_valid hf.valid
  obtain ⟨-, -, h2, -⟩ := hr.exit_spec hg.z_big hg.R_pos
  by_contra hc
  push Not at hc
  have hR := hf.pos
  have key : dist (radialTip r.W (o.time r)) (cis (r.W 0)) < R / 2 := by
    refine N23_1.radialTip_small_cap (hr.gen _) (by positivity) ?_ fun u hu => ?_
    · have : ((o.time r : ℝ≥0) : ℝ) ≤ t := by exact_mod_cast hc
      nlinarith
    · have hu' : u.toNNReal ≤ t := le_trans (Real.toNNReal_le_iff_le_coe.2 hu.2) hc
      refine ((dist_eq_norm _ _).trans_le (N20_1T.norm_cis_sub_le _ _)).trans ((hw _ hu').trans (by linarith))
  rw [hr.zero] at key
  have h3 := norm_inv_lt (U := U) (x := x) hR hx hf.small key
  rw [h2] at h3
  exact lt_irrefl _ h3

/-! ### The first piece -/

/-- The driver oscillates by at most `c` before `δ`. -/
def OscS (δ : ℝ≥0) (c : ℝ) : Set Radial := {r | ∀ u : ℚ≥0, |r.W (min (u : ℝ≥0) δ) - r.W 0| ≤ c}

theorem meas_W (t : ℝ≥0) : Measurable fun r : Radial => r.W t := (measurable_pi_apply t).comp N20_1T.measurable_tuple.fst

theorem meas_OscS (δ : ℝ≥0) (c : ℝ) : MeasurableSet (OscS δ c) := by
  have e : OscS δ c = ⋂ u : ℚ≥0, {r : Radial | |r.W (min (u : ℝ≥0) δ) - r.W 0| ≤ c} := by ext r; simp [OscS]
  rw [e]
  exact MeasurableSet.iInter fun u => measurableSet_le (((meas_W _).sub (meas_W _)).norm) measurable_const

open Classical in
/-- The first piece of the driver. -/
def Pc (δ : ℝ≥0) (c : ℝ) (r : Radial) : ℚ≥0 → ℝ := fun u => if r ∈ OscS δ c then r.W (min (u : ℝ≥0) δ) - r.W 0 else 1

theorem meas_Pc (δ : ℝ≥0) (c : ℝ) : Measurable (Pc δ c) :=
  measurable_pi_iff.2 fun _ => Measurable.ite (meas_OscS δ c) ((meas_W _).sub (meas_W _)) measurable_const

theorem osc_iff (hc : Continuous r.W) (δ : ℝ≥0) (c : ℝ) : r ∈ OscS δ c ↔ ∀ u ≤ δ, |r.W u - r.W 0| ≤ c := by
  refine ⟨fun h u hu => ?_, fun h u => h _ (min_le_right _ _)⟩
  have hcl : IsClosed {s : ℝ≥0 | |r.W (min s δ) - r.W 0| ≤ c} :=
    isClosed_le ((hc.comp (continuous_id.min continuous_const)).sub continuous_const).abs continuous_const
  have := closure_minimal (range_subset_iff.2 fun s : ℚ≥0 => h s) hcl (N24_2Fin.dense_nnrat u)
  rwa [mem_ofPred_eq, min_eq_left hu] at this

end IGBlueprint.Lib.N72_0Fin.Loj
