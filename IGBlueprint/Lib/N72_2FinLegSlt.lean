import IGBlueprint.Lib.N5_2FinJ
import SmallGammaGeodesics.CC.Pullback

/-!
# Node 72.2, the input 42.2: the disc and the plane with two slits

Copy of the file `N42_2FinSlit.lean` of the finished proof of 42.2 on the shared main (their proofs, our names).

`exists_slit`: for `0 < a, b` a univalent map of the unit disc, real on the real diameter and fixing
`0`, onto the half planes together with the interval `(-a, b)`. It is
`c z / (1 - 2 s z + z ^ 2)` with `c = 4ab/(a+b)` and `s = (b-a)/(a+b)`.
`Sym.exists_radius`: a compact set covered by such a map is covered by a smaller disc.
-/

set_option autoImplicit false

noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N72_2Fin.Leg

open IGBlueprint IGBlueprint.Lib.N5_2Fin

/-- The denominator. -/
def slD (s : ℝ) (z : ℂ) : ℂ := 1 - 2 * s * z + z ^ 2

/-- The slit map. -/
def slM (c s : ℝ) (z : ℂ) : ℂ := c * z / slD s z

variable {c s : ℝ}

theorem norm_sq_lt {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : z.re ^ 2 + z.im ^ 2 < 1 := by
  have h1 := mem_ball_zero_iff.1 hz
  have h2 : ‖z‖ ^ 2 < 1 := by nlinarith [norm_nonneg z]
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at h2
  nlinarith

theorem slD_ne (hs : s ^ 2 < 1) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : slD s z ≠ 0 := by
  intro h
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  have h3 := norm_sq_lt hz
  simp only [slD, sq, Complex.add_re, Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.add_im,
    Complex.sub_im, Complex.one_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.re_ofNat, Complex.im_ofNat, Complex.zero_re, Complex.zero_im] at h1 h2
  ring_nf at h1 h2
  have h4 : z.im * (z.re - s) = 0 := by linarith
  rcases mul_eq_zero.1 h4 with h5 | h5
  · rw [h5] at h1 h3
    nlinarith [sq_nonneg (z.re - s)]
  · have : z.re = s := by linarith
    rw [this] at h1 h3
    nlinarith

theorem slM_im (z : ℂ) : (slM c s z).im =
    c / Complex.normSq (slD s z) * (1 - (z.re ^ 2 + z.im ^ 2)) * z.im := by
  unfold slM
  rw [Complex.div_im]
  simp only [slD, sq, Complex.add_re, Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.add_im,
    Complex.sub_im, Complex.one_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.re_ofNat, Complex.im_ofNat]
  ring

theorem slM_real (x : ℝ) : slM c s (x : ℂ) = ((c * x / (1 - 2 * s * x + x ^ 2) : ℝ) : ℂ) := by
  unfold slM slD
  push_cast
  ring

theorem sym_slM (hc : 0 < c) (hs : s ^ 2 < 1) : Sym 1 (slM c s) where
  pos := one_pos
  diff := by
    intro z hz
    refine DifferentiableAt.differentiableWithinAt ?_
    unfold slM
    refine DifferentiableAt.div (by fun_prop) ?_ (slD_ne hs hz)
    unfold slD
    fun_prop
  inj := by
    intro z hz z' hz' he
    unfold slM at he
    rw [div_eq_div_iff (slD_ne hs hz) (slD_ne hs hz')] at he
    have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc.ne'
    have h1 : (c : ℂ) * ((z - z') * (1 - z * z')) = 0 := by
      unfold slD at he
      linear_combination he
    rcases mul_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left hc') with h2 | h2
    · exact sub_eq_zero.1 h2
    · exfalso
      have h3 : ‖z * z'‖ = 1 := by rw [← sub_eq_zero.1 h2, norm_one]
      rw [norm_mul] at h3
      have h4 := mem_ball_zero_iff.1 hz
      have h5 := mem_ball_zero_iff.1 hz'
      nlinarith [norm_nonneg z, norm_nonneg z']
  real x _ := by rw [slM_real, Complex.ofReal_im]
  up z hz hi := by
    rw [slM_im]
    have h1 := Complex.normSq_pos.2 (slD_ne hs hz)
    have h2 := norm_sq_lt hz
    have h3 : 0 < 1 - (z.re ^ 2 + z.im ^ 2) := by linarith
    positivity
  zero := by simp [slM]

/-- **The slit map.** -/
theorem exists_slit {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : ∃ S : ℂ → ℂ, Sym 1 S ∧
    (∀ x : ℝ, |x| < 1 → -a < (S x).re ∧ (S x).re < b) ∧
    ∀ ζ : ℂ, (0 < ζ.im ∨ ζ.im = 0 ∧ -a < ζ.re ∧ ζ.re < b) → ∃ z ∈ ball (0 : ℂ) 1, S z = ζ := by
  have hab : 0 < a + b := add_pos ha hb
  set c : ℝ := 4 * a * b / (a + b) with hcd
  set s : ℝ := (b - a) / (a + b) with hsd
  have hc : 0 < c := by positivity
  have hs1 : 1 - s = 2 * a / (a + b) := by rw [hsd]; field_simp; ring
  have hs2 : 1 + s = 2 * b / (a + b) := by rw [hsd]; field_simp; ring
  have hs : s ^ 2 < 1 := by
    have h1 : 0 < 1 - s := by rw [hs1]; positivity
    have h2 : 0 < 1 + s := by rw [hs2]; positivity
    nlinarith
  have hcb : c = (2 - 2 * s) * b := by
    rw [show 2 - 2 * s = 2 * (1 - s) by ring, hs1, hcd]; ring
  have hca : c = (2 + 2 * s) * a := by
    rw [show 2 + 2 * s = 2 * (1 + s) by ring, hs2, hcd]; ring
  have h1s : 0 < 1 - s := by rw [hs1]; positivity
  have h2s : 0 < 1 + s := by rw [hs2]; positivity
  refine ⟨slM c s, sym_slM hc hs, fun x hx => ?_, fun ζ hζ => ?_⟩
  · have hx' := abs_lt.1 hx
    rw [slM_real, Complex.ofReal_re]
    have hD : 0 < 1 - 2 * s * x + x ^ 2 := by nlinarith [sq_nonneg (x - s)]
    constructor
    · rw [lt_div_iff₀ hD, hca]
      nlinarith [mul_pos ha (pow_pos (by linarith : 0 < 1 + x) 2)]
    · rw [div_lt_iff₀ hD, hcb]
      nlinarith [mul_pos hb (pow_pos (by linarith : 0 < 1 - x) 2)]
  · rcases eq_or_ne ζ 0 with h0 | h0
    · exact ⟨0, mem_ball_self one_pos, by rw [h0]; simp [slM]⟩
    set w : ℂ := 2 * s + c / ζ with hw
    -- a root of the quadratic equation of norm at most one
    obtain ⟨z, hz1, hzw⟩ : ∃ z : ℂ, ‖z‖ ≤ 1 ∧ z ^ 2 + 1 = w * z := by
      obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq (w ^ 2 - 4) two_pos
      set r : ℂ := (w + d) / 2
      set r' : ℂ := (w - d) / 2
      have e1 : r ^ 2 + 1 = w * r := by
        simp only [r]
        linear_combination (1 / 4 : ℂ) * hd
      have e2 : r' ^ 2 + 1 = w * r' := by
        simp only [r']
        linear_combination (1 / 4 : ℂ) * hd
      have e3 : r * r' = 1 := by
        simp only [r, r']
        linear_combination (-1 / 4 : ℂ) * hd
      by_cases hr : ‖r‖ ≤ 1
      · exact ⟨r, hr, e1⟩
      · refine ⟨r', ?_, e2⟩
        have h1 : ‖r‖ * ‖r'‖ = 1 := by rw [← norm_mul, e3, norm_one]
        nlinarith [norm_nonneg r', norm_nonneg r, not_le.1 hr]
    have hz0 : z ≠ 0 := by
      rintro rfl
      simp at hzw
    have hlt : ‖z‖ < 1 := by
      refine lt_of_le_of_ne hz1 fun hn => ?_
      have hnq : z.re * z.re + z.im * z.im = 1 := by
        rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hn, one_pow]
      have hinv : z⁻¹ = (starRingEnd ℂ) z := by
        rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hn]
        simp
      have hwz : w = z + (starRingEnd ℂ) z := by
        rw [← hinv]
        field_simp
        linear_combination -hzw
      have hwr : (c : ℂ) / ζ = ((2 * z.re - 2 * s : ℝ) : ℂ) := by
        have : (c : ℂ) / ζ = w - 2 * s := by rw [hw]; ring
        rw [this, hwz, Complex.add_conj]
        push_cast
        ring
      have hcζ : (c : ℂ) = ((2 * z.re - 2 * s : ℝ) : ℂ) * ζ := by
        rw [← hwr]
        field_simp
      have hre := congrArg Complex.re hcζ
      have him := congrArg Complex.im hcζ
      rw [Complex.ofReal_re, Complex.re_ofReal_mul] at hre
      rw [Complex.ofReal_im, Complex.im_ofReal_mul] at him
      have hne : 2 * z.re - 2 * s ≠ 0 := fun h => by
        rw [h, zero_mul] at hre
        exact hc.ne' hre
      have hi : ζ.im = 0 := by
        rcases mul_eq_zero.1 him.symm with h | h
        · exact absurd h hne
        · exact h
      rcases hζ with h | ⟨-, h1, h2⟩
      · exact h.ne' hi
      have hx1 : z.re ≤ 1 := by nlinarith [mul_self_nonneg z.im]
      have hx2 : -1 ≤ z.re := by nlinarith [mul_self_nonneg z.im]
      rcases lt_trichotomy ζ.re 0 with h3 | h3 | h3
      · nlinarith [mul_pos h2s (show 0 < ζ.re + a by linarith)]
      · rw [h3, mul_zero] at hre
        exact hc.ne' hre
      · nlinarith [mul_pos h1s (show 0 < b - ζ.re by linarith)]
    have hzb : z ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 hlt
    refine ⟨z, hzb, ?_⟩
    unfold slM
    rw [div_eq_iff (slD_ne hs hzb)]
    have h2 : ζ * (z ^ 2 + 1) = 2 * s * ζ * z + c * z := by
      rw [hzw, hw]
      field_simp
    unfold slD
    linear_combination -h2

/-- A compact set covered by a symmetric map of the unit disc is covered by a smaller disc. -/
theorem Sym.exists_radius {S : ℂ → ℂ} (hS : Sym 1 S) {C : Set ℂ} (hC : IsCompact C)
    (h : ∀ ζ ∈ C, ∃ z ∈ ball (0 : ℂ) 1, S z = ζ) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ ζ ∈ C, ∃ z ∈ ball (0 : ℂ) r, S z = ζ := by
  have hr : ∀ n : ℕ, 0 < 1 - 1 / ((n : ℝ) + 2) ∧ 1 - 1 / ((n : ℝ) + 2) < 1 := fun n => by
    have h1 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have h2 : 1 / ((n : ℝ) + 2) < 1 := by rw [div_lt_one h1]; linarith [Nat.cast_nonneg (α := ℝ) n]
    have h3 : 0 < 1 / ((n : ℝ) + 2) := by positivity
    constructor <;> linarith
  have hmono : Monotone fun n : ℕ => 1 - 1 / ((n : ℝ) + 2) := fun m n hmn => by
    have h1 : (0 : ℝ) < (m : ℝ) + 2 := by positivity
    have h2 : (m : ℝ) ≤ n := by exact_mod_cast hmn
    have := one_div_le_one_div_of_le h1 (by linarith : (m : ℝ) + 2 ≤ (n : ℝ) + 2)
    simp only
    linarith
  obtain ⟨n, hn⟩ := hC.elim_directed_cover
    (fun n : ℕ => S '' ball 0 (1 - 1 / ((n : ℝ) + 2)))
    (fun n => SmallGammaGeodesics.CC.isOpen_image_conf isOpen_ball
      (hS.diff.mono (ball_subset_ball (hr n).2.le)) (hS.inj.mono (ball_subset_ball (hr n).2.le)))
    (fun ζ hζ => by
      obtain ⟨z, hz, he⟩ := h ζ hζ
      have hz' := mem_ball_zero_iff.1 hz
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hz')
      refine mem_iUnion.2 ⟨n, z, mem_ball_zero_iff.2 ?_, he⟩
      have h1 : 1 / ((n : ℝ) + 2) ≤ 1 / ((n : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      linarith)
    (directed_of_isDirected_le fun m n hmn => image_mono (ball_subset_ball (hmono hmn)))
  exact ⟨_, (hr n).1, (hr n).2, fun ζ hζ => hn hζ⟩

end IGBlueprint.Lib.N72_2Fin.Leg
