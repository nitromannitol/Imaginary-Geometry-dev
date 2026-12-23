import IGBlueprint.Lib.N35_3FinRebMob
import IGBlueprint.Lib.N27_3MeanReflect

/-!
# Node 35.3: the two disk charts of the half-plane at time zero

For `a = (u-v)/(u-star v)` and `θ = 2 arg (1-a)` the automorphism `mob35 θ (cis (-θ) * a)` is the change between the disk
charts at `u` and at `v`, and `lift35` carries the circle word at `v` to the circle word at `u`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real Classical

namespace IGBlueprint.Lib.N35_3

open IGBlueprint.Lib

namespace Reb

/-- The point `u` in the disk at `v`. -/
def tgt (v u : ℂ) : ℂ := (u-v)/(u-star v)

def ang0 (v u : ℂ) : ℝ := 2*(1 - tgt v u).arg

def cen0 (v u : ℂ) : ℂ := cis (-ang0 v u) * tgt v u

variable {v u : ℂ}

theorem tgt_mem (hv : v ∈ H) (hu : u ∈ H) : tgt v u ∈ D := halfChart_mem hv hu

theorem cen0_mem (hv : v ∈ H) (hu : u ∈ H) : cen0 v u ∈ D := by
  rw [mem_D, cen0, ncis]
  exact mem_D.1 (tgt_mem hv hu)

theorem star_sub_ne (hv : v ∈ H) (hu : u ∈ H) : star u - v ≠ 0 := by
  have h := star_ne_zero.2 (sub_star_ne hv hu)
  rwa [star_sub, star_star] at h

theorem one_sub_tgt (hv : v ∈ H) (hu : u ∈ H) : 1 - tgt v u = (v - star v)/(u - star v) := by
  have h := sub_star_ne hv hu
  unfold tgt
  rw [eq_div_iff h, sub_mul, div_mul_cancel₀ _ h]
  ring

theorem one_sub_tgt_ne (hv : v ∈ H) (hu : u ∈ H) : 1 - tgt v u ≠ 0 := one_sub_ne (tgt_mem hv hu)

theorem cis_ang0 (hv : v ∈ H) (hu : u ∈ H) : cis (ang0 v u) = -(star u - v)/(u - star v) := by
  have h1 := sub_star_ne hv hu
  have h2 := star_sub_ne hv hu
  have h3 := sub_conj_ne hv
  have h4 : star v - v ≠ 0 := fun h => h3 (by rw [← neg_sub, h, neg_zero])
  unfold ang0
  rw [ctwo_arg (one_sub_tgt_ne hv hu), one_sub_tgt hv hu, star_div₀, star_sub, star_sub, star_star,
    div_div_div_eq, div_eq_div_iff (mul_ne_zero h1 h4) h1]
  ring

/-- The formula of the change of chart. -/
theorem mob0_eq (hv : v ∈ H) (hu : u ∈ H) (d : ℂ) :
    mob35 (ang0 v u) (cen0 v u) d = ((u-v) - d*(star u-v))/((u-star v) - d*(star u-star v)) := by
  have h1 := sub_star_ne hv hu
  have h2 := star_sub_ne hv hu
  have h3 := cne (ang0 v u)
  have e1 : mob35 (ang0 v u) (cen0 v u) d = (cis (ang0 v u)*d + tgt v u)/(1 + star (tgt v u)*(cis (ang0 v u)*d)) := by
    unfold mob35 cen0
    rw [star_mul, cstar, cneg, inv_inv, mul_div_assoc', mul_add, mul_inv_cancel_left₀ h3, ← mul_assoc]
  have e2 : star (tgt v u) = (star u-star v)/(star u-v) := by
    unfold tgt
    rw [star_div₀, star_sub, star_sub, star_star]
  have e3 : cis (ang0 v u)*d + tgt v u = ((u-v) - d*(star u-v))/(u-star v) := by
    rw [cis_ang0 hv hu]
    unfold tgt
    rw [div_mul_eq_mul_div, ← add_div]
    congr 1
    ring
  have e4 : 1 + star (tgt v u)*(cis (ang0 v u)*d) = ((u-star v) - d*(star u-star v))/(u-star v) := by
    rw [cis_ang0 hv hu, e2]
    field_simp
    ring
  rw [e1, e3, e4, div_div_div_cancel_right₀ h1]

/-- The change of chart on the closed disk. -/
theorem base_map (hv : v ∈ H) (hu : u ∈ H) {d : ℂ} (hd : ‖d‖ ≤ 1) :
    diskToHalf u (pt d) = diskToHalf v (pt (mob35 (ang0 v u) (cen0 v u) d)) := by
  have h1 := sub_star_ne hv hu
  have h2 := star_sub_ne hv hu
  have h3 := sub_conj_ne hv
  have h4 := sub_conj_ne hu
  have hc := cen0_mem hv hu
  have hden : (u-star v) - d*(star u-star v) ≠ 0 := by
    have h5 := add_ne hc hd
    intro h0
    refine h5 ?_
    have e2 : star (cen0 v u) = (star u-star v)/(star u-v)*cis (ang0 v u) := by
      unfold cen0 tgt
      rw [star_mul, cstar, cneg, inv_inv, star_div₀, star_sub, star_sub, star_star]
    rw [e2, cis_ang0 hv hu]
    field_simp
    linear_combination h0
  by_cases h : d = 1
  · subst h
    have e : mob35 (ang0 v u) (cen0 v u) 1 = 1 := by
      rw [mob0_eq hv hu, div_eq_one_iff_eq hden]
      ring
    rw [e]
    simp [diskToHalf]
  · have hne : 1 - d ≠ 0 := fun h0 => h (sub_eq_zero.1 h0).symm
    have hm : mob35 (ang0 v u) (cen0 v u) d ≠ 1 := by
      rw [mob0_eq hv hu, Ne, div_eq_one_iff_eq hden]
      intro h0
      refine mul_ne_zero h3 hne ?_
      linear_combination -h0
    rw [diskToHalf_coe35 _ _ h, diskToHalf_coe35 _ _ hm, mob0_eq hv hu]
    congr 1
    have h5 : 1 - ((u-v) - d*(star u-v))/((u-star v) - d*(star u-star v)) =
        (v - star v)*(1-d)/((u-star v) - d*(star u-star v)) := by
      rw [eq_div_iff hden, sub_mul, div_mul_cancel₀ _ hden]
      ring
    rw [h5, div_eq_div_iff hne (div_ne_zero (mul_ne_zero h3 hne) hden)]
    field_simp
    ring

/-- The unit direction of a nonzero number. -/
theorem cis_arg_eq {z : ℂ} (hz : z ≠ 0) : cis z.arg = z/(‖z‖:ℂ) := by
  rw [eq_div_iff (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz)), mul_comm]
  exact (polar z).symm

theorem arg_mem {z : ℂ} (hz : z ∈ H) : z.arg ∈ Ioo 0 π := by
  have hz' : 0 < z.im := hz
  have h1 : z.arg ≠ 0 := fun h0 => by
    have h4 := (Complex.arg_eq_zero_iff.1 h0).2
    exact hz'.ne' h4
  exact ⟨lt_of_le_of_ne (Complex.arg_nonneg_iff.2 hz'.le) h1.symm,
    Complex.arg_lt_pi_iff.2 (Or.inr hz'.ne')⟩

theorem arg_half {c d : ℂ} (hc : c ∈ D) (hd : ‖d‖ ≤ 1) : |(1 - star c * d).arg| < π/2 := by
  have h1 : ‖star c * d‖ < 1 := by
    rw [norm_mul, norm_star]
    have h2 := mem_D.1 hc
    nlinarith [norm_nonneg c, norm_nonneg d]
  refine Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl ?_)
  have h3 := (Complex.abs_re_le_norm (star c * d)).trans_lt h1
  rw [abs_lt] at h3
  rw [Complex.sub_re, Complex.one_re]
  linarith

theorem lift0_eq (x : ℝ) : lift35 (ang0 v u) (cen0 v u) x =
    x - ang0 v u - 2*(1 - star (tgt v u) * cis x).arg := by
  unfold lift35 cen0
  congr 4
  rw [star_mul, cstar, cneg, inv_inv, mul_assoc, ← cadd]
  congr 2
  ring

theorem lift0_loc (hv : v ∈ H) (hu : u ∈ H) (x : ℝ) :
    lift35 (ang0 v u) (cen0 v u) (2*(v-x).arg) = 2*(u-x).arg := by
  have hvx : v - x ∈ H := by
    show 0 < (v - x).im
    rw [Complex.sub_im, Complex.ofReal_im, sub_zero]
    exact hv
  have hux : u - x ∈ H := by
    show 0 < (u - x).im
    rw [Complex.sub_im, Complex.ofReal_im, sub_zero]
    exact hu
  have hne : ∀ {z : ℂ}, z ∈ H → z ≠ 0 := fun {z} hz h0 => by
    have : 0 < z.im := hz
    rw [h0] at this
    exact lt_irrefl _ this
  have ha := tgt_mem hv hu
  have hn : ‖cis (2*(v-x).arg)‖ ≤ 1 := (IGBlueprint.Lib.norm_cis _).le
  have h1 := one_sub_tgt_ne hv hu
  have h2 := sub_pos ha hn
  have h3 := sub_star_ne hv hu
  have h4 := star_sub_ne hv hu
  have h5 := sub_conj_ne hv
  have hsx : star (v - x) = star v - x := by rw [star_sub, show star (x:ℂ) = x from Complex.conj_ofReal x]
  have h6 : star v - x ≠ 0 := by rw [← hsx]; exact star_ne_zero.2 (hne hvx)
  have e2 : 1 - star (tgt v u) * cis (2*(v-x).arg) = (star u - x)*(star v - v)/((star u - v)*(star v - x)) := by
    rw [ctwo_arg (hne hvx), hsx]
    unfold tgt
    rw [star_div₀, star_sub, star_sub, star_star]
    field_simp
    ring
  -- the product of the three directions
  have key : (1 - tgt v u)*(1 - star (tgt v u) * cis (2*(v-x).arg))*(u - x) =
      (((2*v.im)^2*‖u-x‖^2/(‖u-star v‖^2*‖v-x‖^2) : ℝ) : ℂ)*(v-x) := by
    rw [one_sub_tgt hv hu, e2]
    have n1 : ((‖u-x‖^2 : ℝ) : ℂ) = (star u - x)*(u-x) := by
      rw [← star_mul_self, star_sub, show star (x:ℂ) = x from Complex.conj_ofReal x]
    have n2 : ((‖u-star v‖^2 : ℝ) : ℂ) = (star u - v)*(u-star v) := by
      rw [← star_mul_self, star_sub, star_star]
    have n3 : ((‖v-x‖^2 : ℝ) : ℂ) = (star v - x)*(v-x) := by
      rw [← star_mul_self, hsx]
    have n4 : (((2*v.im)^2 : ℝ) : ℂ) = (v - star v)*(star v - v) := by
      have h7 : v - star v = (2*v.im : ℝ)*Complex.I := by rw [Complex.star_def, Complex.sub_conj]
      rw [← neg_sub v (star v), h7]
      push_cast
      linear_combination (2*(v.im:ℂ))^2*Complex.I_sq
    rw [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_mul, n1, n2, n3, n4]
    have h8 := hne hvx
    field_simp
  have hpos : 0 < (2*v.im)^2*‖u-x‖^2/(‖u-star v‖^2*‖v-x‖^2) := by
    have hv' : 0 < v.im := hv
    have := norm_pos_iff.2 (hne hvx)
    have := norm_pos_iff.2 (hne hux)
    have := norm_pos_iff.2 h3
    positivity
  set ρ := (2*v.im)^2*‖u-x‖^2/(‖u-star v‖^2*‖v-x‖^2) with hρ
  have hc : cis ((1 - tgt v u).arg + (1 - star (tgt v u) * cis (2*(v-x).arg)).arg + (u-x).arg) = cis (v-x).arg := by
    have hN := congrArg norm key
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hpos.le] at hN
    rw [cadd, cadd, cis_arg_eq h1, cis_arg_eq h2, cis_arg_eq (hne hux), cis_arg_eq (hne hvx),
      div_mul_div_comm, div_mul_div_comm, key, ← Complex.ofReal_mul, ← Complex.ofReal_mul, hN, Complex.ofReal_mul]
    exact mul_div_mul_left _ _ (Complex.ofReal_ne_zero.2 hpos.ne')
  have b1 := arg_half (c := star (tgt v u)) (d := 1) (by rw [mem_D, norm_star]; exact mem_D.1 ha) norm_one.le
  rw [star_star, mul_one] at b1
  have b2 := arg_half ha hn
  have b3 := arg_mem hvx
  have b4 := arg_mem hux
  rw [abs_lt] at b1 b2
  have h7 := (N27_3.cis_eq_cis).1 hc
  obtain ⟨n, hn'⟩ := h7
  have hn0 : n = 0 := by
    have hpi := Real.pi_pos
    have h8 : (n:ℝ) < 1 := by
      by_contra h9
      push Not at h9
      nlinarith [b3.1, b3.2, b4.1, b4.2, b1.1, b1.2, b2.1, b2.2]
    have h9 : (-1:ℝ) < n := by
      by_contra h9
      push Not at h9
      nlinarith [b3.1, b3.2, b4.1, b4.2, b1.1, b1.2, b2.1, b2.2]
    have h10 : n < 1 := by exact_mod_cast h8
    have h11 : -1 < n := by exact_mod_cast h9
    omega
  rw [hn0, Int.cast_zero, zero_mul, add_zero] at hn'
  rw [lift0_eq, ang0]
  linarith

theorem lift0_zero (hv : v ∈ H) (hu : u ∈ H) : lift35 (ang0 v u) (cen0 v u) 0 = 0 := by
  have b1 := arg_half (c := star (tgt v u)) (d := 1) (by rw [mem_D, norm_star]; exact mem_D.1 (tgt_mem hv hu))
    norm_one.le
  rw [star_star, mul_one, abs_lt] at b1
  have h1 : (1 - star (tgt v u)).arg = -(1 - tgt v u).arg := by
    have h2 : 1 - star (tgt v u) = (starRingEnd ℂ) (1 - tgt v u) := by
      rw [map_sub, map_one, Complex.star_def]
    rw [h2, Complex.arg_conj, ite_eq_right]
    linarith [Real.pi_pos, b1.2]
  rw [lift0_eq, czero, mul_one, h1, ang0]
  ring

/-- The circle word at `u` is the circle word at `v`, pulled through the change of chart. -/
theorem circ_pull (hv : v ∈ H) (hu : u ∈ H) (w : Word) (K : ℝ) :
    w.circular K u = pull35 (ang0 v u) (cen0 v u) (w.circular K v) := by
  have h1 := lift0_loc hv hu
  have h2 : ∀ x : ℝ, lift35 (ang0 v u) (cen0 v u) (2*(v-x).arg + fullTurn) = 2*(u-x).arg + fullTurn := fun x => by
    rw [show fullTurn = 2*π from rfl, lift_turn, h1]
  have h3 : lift35 (ang0 v u) (cen0 v u) fullTurn = fullTurn := by
    have := lift_turn (ang0 v u) (cen0 v u) 0
    rw [zero_add, lift0_zero hv hu, zero_add] at this
    exact this
  unfold Word.circular pull35
  simp only [List.map_append, List.map_map, List.map_cons, List.map_nil, List.map_reverse, Function.comp_def, h1, h2, h3]

end Reb

end IGBlueprint.Lib.N35_3
