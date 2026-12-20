import IGBlueprint.Lib.N29_1LineArg

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N29_1

open IGBlueprint

/-- Argument comparison on a connected interval where the two poles are closer than
one pole is to any point of the path. -/
theorem arg_ratio_difference {f : ℝ → ℂ} (hf : Continuous f) {z w : ℂ} {a b : ℝ → ℝ}
    (ha : Continuous a) (hb : Continuous b) (hA : ∀ t, ArgOf (a t) (z-f t))
    (hB : ∀ t, ArgOf (b t) (w-f t)) {J : Set ℝ} (hJ : IsPreconnected J)
    (hnear : ∀ t ∈ J, ‖w-z‖ < ‖z-f t‖)
    (hbase : ∃ t ∈ J, |b t-a t-((w-f t)/(z-f t)).arg| < fullTurn) {u : ℝ} (hu : u ∈ J) :
    b u-a u = ((w-f u)/(z-f u)).arg := by
  let R := fun t => (w-f t)/(z-f t)
  have hR (t : ℝ) (ht : t ∈ J) : 0 < (R t).re := by
    have he : R t = 1 + (w-z)/(z-f t) := by dsimp [R]; field_simp [(hA t).1]; ring
    have hn : ‖(w-z)/(z-f t)‖ < 1 := by rw [norm_div,div_lt_one (norm_pos_iff.2 (hA t).1)]; exact hnear t ht
    rw [he,Complex.add_re, Complex.one_re]
    linarith [Complex.abs_re_le_norm ((w-z)/(z-f t)), neg_abs_le ((w-z)/(z-f t)).re]
  have hRc : Continuous R := (continuous_const.sub hf).div (continuous_const.sub hf) fun t => (hA t).1
  let c := fun t => a t + (R t).arg
  have hc : ContinuousOn c J := ha.continuousOn.add (Complex.continuousOn_arg.comp hRc.continuousOn
    (fun t ht => Complex.mem_slitPlane_iff.2 (Or.inl (hR t ht))))
  have hC (t : ℝ) (ht : t ∈ J) : ArgOf (c t) (w-f t) := by
    have he : w-f t = (z-f t)*R t := by dsimp [R]; field_simp [(hA t).1]
    rw [he]
    refine argOf_product (hA t) ⟨?_,(Complex.norm_mul_exp_arg_mul_I _).symm⟩
    exact fun he => by simpa [he] using hR t ht
  obtain ⟨t,ht,hbase⟩ := hbase
  have hbc : b t = c t := arg_close_eq (hB t) (hC t ht) (by dsimp [c,R]; rwa [← sub_sub])
  have he := arg_lifts_sub_const hJ hb.continuousOn hc (fun t ht => ⟨hB t,hC t ht⟩) hu ht
  rw [hbc,sub_self] at he
  dsimp [c,R] at he
  linarith

/-- For normalized arguments from nearby poles, their difference at a cut before the
contact is the principal argument of the quotient. At a cut after the contact the
same comparison holds after subtracting the two right-end full turns. -/
theorem lineArg_compare_cuts {f : ℝ → ℂ} (hf : ProperLine f) {z w : ℂ} {a b : ℝ → ℝ}
    (ha : Continuous a) (hb : Continuous b) (hA : ∀ t, ArgOf (a t) (z-f t))
    (hB : ∀ t, ArgOf (b t) (w-f t))
    (hal : ∀ᶠ t in atBot, a t = (z-f t).arg) (hbl : ∀ᶠ t in atBot, b t = (w-f t).arg)
    {m n : ℤ} (har : ∀ᶠ t in atTop, a t = π+(f t-z).arg + m*fullTurn)
    (hbr : ∀ᶠ t in atTop, b t = π+(f t-w).arg + n*fullTurn) {l r : ℝ}
    (hl : ∀ t ≤ l, ‖w-z‖ < ‖z-f t‖) (hr : ∀ t ≥ r, ‖w-z‖ < ‖z-f t‖) :
    b r-b l-(a r-a l) = ((n-m : ℤ) : ℝ)*fullTurn +
      ((w-f r)/(z-f r)).arg - ((w-f l)/(z-f l)).arg := by
  have hpos (t : ℝ) (ht : ‖w-z‖ < ‖z-f t‖) : 0 < ((w-f t)/(z-f t)).re := by
    have he : (w-f t)/(z-f t) = 1+(w-z)/(z-f t) := by field_simp [(hA t).1]; ring
    have hn : ‖(w-z)/(z-f t)‖ < 1 := by rw [norm_div,div_lt_one (norm_pos_iff.2 (hA t).1)]; exact ht
    rw [he,Complex.add_re,Complex.one_re]
    linarith [Complex.abs_re_le_norm ((w-z)/(z-f t)), neg_abs_le ((w-z)/(z-f t)).re]
  have H (q : ℂ) (hq : 0 < q.re) : |q.arg| < π/2 := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hq)
  have hleft_base : ∃ t ∈ Iic l, |b t-a t-((w-f t)/(z-f t)).arg| < fullTurn := by
    obtain ⟨t,hat,hbt,hzt,hwt,ht⟩ := (hal.and (hbl.and ((hf.lo.eventually (eventually_lt_atBot z.re)).and
      ((hf.lo.eventually (eventually_lt_atBot w.re)).and (eventually_le_atBot l))))).exists
    refine ⟨t,ht,?_⟩
    have h1 := H (z-f t) (by rw [Complex.sub_re]; exact sub_pos.2 hzt)
    have h2 := H (w-f t) (by rw [Complex.sub_re]; exact sub_pos.2 hwt)
    have h3 := H _ (hpos t (hl t ht))
    rw [abs_lt] at h1 h2 h3
    rw [hat,hbt,fullTurn,abs_lt]
    constructor <;> linarith
  -- Normalize the right endpoint by its full turns before using the same argument.
  let A := fun t => a t-m*fullTurn
  let B := fun t => b t-n*fullTurn
  have hAc : Continuous A := ha.sub continuous_const
  have hBc : Continuous B := hb.sub continuous_const
  have hAA (t : ℝ) : ArgOf (A t) (z-f t) := by
    simpa [A,sub_eq_add_neg] using (argOf_add_int_mul (-m)).2 (hA t)
  have hBB (t : ℝ) : ArgOf (B t) (w-f t) := by
    simpa [B,sub_eq_add_neg] using (argOf_add_int_mul (-n)).2 (hB t)
  have hright_base : ∃ t ∈ Ici r, |B t-A t-((w-f t)/(z-f t)).arg| < fullTurn := by
    obtain ⟨t,hat,hbt,hzt,hwt,ht⟩ := (har.and (hbr.and ((hf.hi.eventually (eventually_gt_atTop z.re)).and
      ((hf.hi.eventually (eventually_gt_atTop w.re)).and (eventually_ge_atTop r))))).exists
    refine ⟨t,ht,?_⟩
    have h1 := H (f t-z) (by rw [Complex.sub_re]; exact sub_pos.2 hzt)
    have h2 := H (f t-w) (by rw [Complex.sub_re]; exact sub_pos.2 hwt)
    have h3 := H _ (hpos t (hr t ht))
    rw [abs_lt] at h1 h2 h3
    dsimp [A,B]
    rw [hat,hbt,fullTurn,abs_lt]
    constructor <;> linarith
  have hleft' := arg_ratio_difference hf.cont ha hb hA hB isPreconnected_Iic hl hleft_base (u := l) (mem_Iic.2 le_rfl)
  have hright := arg_ratio_difference hf.cont hAc hBc hAA hBB isPreconnected_Ici hr hright_base (mem_Ici.2 le_rfl)
  dsimp [A,B] at hright
  push_cast
  linarith

end IGBlueprint.Lib.N29_1
