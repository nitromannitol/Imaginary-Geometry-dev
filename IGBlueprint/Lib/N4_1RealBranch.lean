import IGBlueprint.Lib.N4_1JumpBound

/-! Choose the real branch for a shared mark by the orientation
of the real boundary. The mark need not be in the observation disk. -/
set_option autoImplicit false
noncomputable section
open Set Complex
namespace IGBlueprint.Lib.N4_1

theorem positive_wall_slope {J : Set ℝ} {f : ℂ → ℂ} {g : ℝ → ℝ}
    (hfg : ∀ x ∈ J, f x = g x) (hm : StrictMonoOn g J)
    {v x : ℝ} (hv : v ∈ J) (hx : x ∈ J)
    (hd : ∃ a : ℝ, 0 < a ∧ deriv f v = a) :
    ∃ a : ℝ, 0 < a ∧ dslope f (v : ℂ) x = a := by
  rcases eq_or_ne x v with h|h
  · subst x
    rwa [dslope_same]
  refine ⟨(g x - g v)/(x-v), ?_, ?_⟩
  · rcases h.lt_or_gt with h|h
    · exact div_pos_of_neg_of_neg (sub_neg.mpr (hm hx hv h)) (sub_neg.mpr h)
    · exact div_pos (sub_pos.mpr (hm hv hx h)) (sub_pos.mpr h)
  · rw [dslope_of_ne _ (show (x : ℂ) ≠ (v : ℂ) from fun e => h (Complex.ofReal_injective e)),slope_def_field,
      hfg x hx,hfg v hv,ofReal_div,ofReal_sub,ofReal_sub]

theorem slit_wall_slope {J : Set ℝ} {f : ℂ → ℂ} {g : ℝ → ℝ}
    (hfg : ∀ x ∈ J, f x = g x) (hm : StrictMonoOn g J)
    {v : ℝ} (hv : v ∈ J) (hd : ∃ a : ℝ, 0 < a ∧ deriv f v = a)
    {z : ℂ} (hz : 0 ≤ z.im) (hbase : z.im = 0 → z.re ∈ J)
    (hup : 0 < z.im → 0 < (f z).im) :
    dslope f (v : ℂ) z ∈ slitPlane := by
  rcases hz.eq_or_lt with h|h
  · have e : (z.re : ℂ) = z := Complex.ext rfl h
    obtain ⟨a,ha,he⟩ := positive_wall_slope hfg hm hv (hbase h.symm) hd
    rw [e] at he
    rwa [he, ofReal_mem_slitPlane]
  · exact (shared_jump (v := (v : ℂ)) (z := z) (f := f) h
      (by rw [hfg v hv, ofReal_im]; exact hup h)).1

theorem jump_bound_on_collar {O S : Set ℂ} {J : Set ℝ} {f : ℂ → ℂ} {g : ℝ → ℝ}
    {z : ℂ} {v C : ℝ} (ho : IsOpen O) (hc : Convex ℝ S) (hs : S ⊆ O)
    (hf : DifferentiableOn ℂ f O) (hi : InjOn f O)
    (hfg : ∀ x ∈ J, f x = g x) (hm : StrictMonoOn g J)
    (hv : v ∈ J) (hvO : (v : ℂ) ∈ O) (hd : ∃ a : ℝ, 0 < a ∧ deriv f v = a)
    (hbase : ∀ w ∈ S, w.im = 0 → w.re ∈ J)
    (hclosed : ∀ w ∈ S, 0 ≤ w.im) (hup : ∀ w ∈ S, 0 < w.im → 0 < (f w).im)
    (hx : (z.re : ℂ) ∈ S) (hz : z ∈ S) (hpos : 0 < z.im)
    (hC : ∀ w ∈ S, ‖driverCorrection f w (v : ℂ)‖ ≤ C) :
    |arg (f z - g v) - arg (z-v)| ≤ C * z.im := by
  have hxJ : z.re ∈ J := hbase (z.re : ℂ) hx rfl
  obtain ⟨a,ha,he⟩ := positive_wall_slope hfg hm hv hxJ hd
  have hslit := fun w hw => slit_wall_slope hfg hm hv hd
    (hclosed w hw) (hbase w hw) (hup w hw)
  have h1 : (f v).im < (f z).im := by rw [hfg v hv,ofReal_im]; exact hup _ hz hpos
  have h2 := shared_jump_bound ho hc hs hf hi hvO hx hz hpos h1
    (by rw [he,arg_ofReal_of_nonneg ha.le]) hslit hC
  rwa [hfg v hv,abs_of_pos hpos] at h2

end IGBlueprint.Lib.N4_1
