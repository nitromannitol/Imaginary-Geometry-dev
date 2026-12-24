import IGBlueprint.Lib.N11_4FrGCore
import IGBlueprint.Lib.N11_4Transfer

/-!
# Node 11.4, the gate step: sectors of the disc and their images

The half annulus between two radii is connected and its closure is the closed half annulus. Its image under
`gmap` reaches the end of the interval and the pole when the outer radius is `1`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex Metric SupercriticalConformalCovariance

namespace IGBlueprint
namespace Lib.N11_4FrG

variable {α β ρ r s : ℝ}

/-- The open half annulus. -/
def sec (r s : ℝ) : Set ℂ := {w | 0 < w.im ∧ r < ‖w‖ ∧ ‖w‖ < s}

def pol (p : ℝ × ℝ) : ℂ := (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * I)

theorem continuous_pol : Continuous pol := by
  unfold pol
  fun_prop

theorem pol_im (p : ℝ × ℝ) : (pol p).im = p.1 * Real.sin p.2 := by
  rw [pol, im_ofReal_mul, exp_ofReal_mul_I_im]

theorem norm_pol {p : ℝ × ℝ} (h : 0 ≤ p.1) : ‖pol p‖ = p.1 := by
  rw [pol, norm_mul, norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg h]

theorem sec_eq (hr : 0 ≤ r) : sec r s = pol '' (Ioo r s ×ˢ Ioo 0 Real.pi) := by
  refine Subset.antisymm ?_ ?_
  · intro w hw
    have h1 : w.im = ‖w‖ * Real.sin (arg w) := (norm_mul_sin_arg w).symm
    have h2 : 0 ≤ arg w := arg_nonneg_iff.2 hw.1.le
    have h3 := hw.1
    refine ⟨(‖w‖, arg w), ⟨hw.2, lt_of_le_of_ne h2 fun h => ?_, lt_of_le_of_ne (arg_le_pi _) fun h => ?_⟩,
      norm_mul_exp_arg_mul_I w⟩
    · have h : 0 = arg w := h
      rw [h1, ← h, Real.sin_zero, mul_zero] at h3
      exact lt_irrefl _ h3
    · have h : arg w = Real.pi := h
      rw [h1, h, Real.sin_pi, mul_zero] at h3
      exact lt_irrefl _ h3
  · rintro _ ⟨p, ⟨h1, h2⟩, rfl⟩
    have h0 : 0 < p.1 := hr.trans_lt h1.1
    refine ⟨?_, ?_⟩
    · rw [pol_im]
      exact mul_pos h0 (Real.sin_pos_of_pos_of_lt_pi h2.1 h2.2)
    · rw [norm_pol h0.le]
      exact h1

theorem sec_preconnected (hr : 0 ≤ r) : IsPreconnected (sec r s) := by
  rw [sec_eq hr]
  exact (isPreconnected_Ioo.prod isPreconnected_Ioo).image _ continuous_pol.continuousOn

theorem mem_closure_sec (hr : 0 ≤ r) (hrs : r < s) {w : ℂ} (hi : 0 ≤ w.im) (h : ‖w‖ ∈ Icc r s) :
    w ∈ closure (sec r s) := by
  rw [sec_eq hr]
  refine image_closure_subset_closure_image continuous_pol ?_
  rw [closure_prod_eq, closure_Ioo hrs.ne, closure_Ioo Real.pi_pos.ne]
  exact ⟨(‖w‖, arg w), ⟨h, arg_nonneg_iff.2 hi, arg_le_pi _⟩, norm_mul_exp_arg_mul_I w⟩

theorem sec_sub_upd : sec r s ⊆ upd s := fun _ h => ⟨h.1, h.2.2⟩

theorem gsph_mem_closure (hβ : |β| < 2) {A : Set ℂ} {w : ℂ} (hw : ‖w‖ < 1) (h : w ∈ closure A) :
    gsph α β w ∈ closure (gsph α β '' A) :=
  ((continuousOn_gsph hβ).continuousAt (isOpen_ball.mem_nhds
    (mem_ball_zero_iff.2 hw))).continuousWithinAt.mem_closure_image h

/-- The closure of the common part. -/
theorem closure_common (hβ : |β| < 2) (h1 : ρ < 1) :
    closure (gsph α β '' upd ρ) ⊆ gsph α β '' {w | 0 ≤ w.im ∧ ‖w‖ ≤ ρ} := by
  have hc : IsCompact {w : ℂ | 0 ≤ w.im ∧ ‖w‖ ≤ ρ} := by
    have : {w : ℂ | 0 ≤ w.im ∧ ‖w‖ ≤ ρ} = closedBall 0 ρ ∩ {w | 0 ≤ w.im} := by
      ext w
      simp [and_comm]
    rw [this]
    exact (isCompact_closedBall 0 ρ).inter_right (isClosed_le continuous_const continuous_im)
  refine closure_minimal (image_mono fun w hw => ⟨hw.1.le, hw.2.le⟩) (hc.image_of_continuousOn
    ((continuousOn_gsph hβ).mono fun w hw => mem_ball_zero_iff.2 (hw.2.trans_lt h1))).isClosed

theorem gsph_mem (hα : 0 < α) (hβ : |β| < 2) {w : ℂ} (hw : ‖w‖ < 1) (hi : 0 ≤ w.im) :
    gsph α β w ∈ half ∪ realPt '' Ioo (-(α / (2 + β))) (α / (2 - β)) := by
  rcases hi.eq_or_lt with h | h
  · obtain ⟨h2, h3⟩ := gmap_real hα hβ hw h.symm
    exact Or.inr ⟨_, h3, congrArg pt (Complex.ext (ofReal_re _) (by rw [h2, ofReal_im]))⟩
  · exact Or.inl ((gsph_mem_half hα hβ hw).2 h)

theorem exists_gsph (hα : 0 < α) (hβ : |β| < 2) {q : Sph}
    (hq : q ∈ half ∪ realPt '' Ioo (-(α / (2 + β))) (α / (2 - β))) :
    ∃ w : ℂ, ‖w‖ < 1 ∧ 0 ≤ w.im ∧ gsph α β w = q := by
  rcases hq with ⟨z, hz, rfl⟩ | ⟨x, hx, rfl⟩
  · obtain ⟨w, hw, e⟩ := gmap_surj hα hβ (Or.inl hz)
    have hz' : 0 < z.im := hz
    exact ⟨w, hw, (gmap_im_nonneg hα hβ hw).1 (e ▸ hz'.le), congrArg pt e⟩
  · obtain ⟨w, hw, e⟩ := gmap_surj hα hβ (z := (x : ℂ)) (Or.inr ⟨ofReal_im x, by rwa [ofReal_re]⟩)
    exact ⟨w, hw, (gmap_im_nonneg hα hβ hw).1 (by rw [e, ofReal_im]), congrArg pt e⟩

/-- A compact part of the half plane with the interval is inside a smaller disc. -/
theorem exists_radius (hα : 0 < α) (hβ : |β| < 2) {T : Set Sph} (hT : IsCompact T)
    (hs : T ⊆ half ∪ realPt '' Ioo (-(α / (2 + β))) (α / (2 - β))) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ q ∈ T, ∃ w : ℂ, ‖w‖ < r ∧ 0 ≤ w.im ∧ gsph α β w = q := by
  let r : ℕ → ℝ := fun n => 1 - 1 / ((n : ℝ) + 2)
  have hr1 : ∀ n, r n < 1 := fun n => by
    have : 0 < 1 / ((n : ℝ) + 2) := by positivity
    show 1 - 1 / ((n : ℝ) + 2) < 1
    linarith
  have hr0 : ∀ n, 0 < r n := fun n => by
    have : 1 / ((n : ℝ) + 2) ≤ 1 / 2 :=
      one_div_le_one_div_of_le two_pos (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
    show 0 < 1 - 1 / ((n : ℝ) + 2)
    linarith
  have hmono : Monotone r := fun m n h => by
    have : 1 / ((n : ℝ) + 2) ≤ 1 / ((m : ℝ) + 2) :=
      one_div_le_one_div_of_le (by positivity) (by linarith [(Nat.cast_le (α := ℝ)).2 h])
    show 1 - 1 / ((m : ℝ) + 2) ≤ 1 - 1 / ((n : ℝ) + 2)
    linarith
  have hcov : T ⊆ ⋃ n, gsph α β '' ball 0 (r n) := by
    intro q hq
    obtain ⟨w, hw, -, e⟩ := exists_gsph hα hβ (hs hq)
    have h1 : Tendsto r atTop (𝓝 1) := by
      have h2 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
      have h3 := h2.const_sub 1
      rw [sub_zero] at h3
      exact h3
    obtain ⟨n, hn⟩ := (h1.eventually (lt_mem_nhds hw)).exists
    exact mem_iUnion.2 ⟨n, w, mem_ball_zero_iff.2 hn, e⟩
  obtain ⟨n, hn⟩ := hT.elim_directed_cover (fun n => gsph α β '' ball 0 (r n))
    (fun n => gsph_open hα hβ isOpen_ball (ball_subset_ball (hr1 n).le)) hcov
    (Monotone.directed_le fun m n h => image_mono (ball_subset_ball (hmono h)))
  refine ⟨r n, hr0 n, hr1 n, fun q hq => ?_⟩
  obtain ⟨w, hw, e⟩ := hn hq
  obtain ⟨v, hv, hi, e'⟩ := exists_gsph hα hβ (hs hq)
  have hw' := mem_ball_zero_iff.1 hw
  have := gsph_inj hα hβ hv (hw'.trans (hr1 n)) (e'.trans e.symm)
  exact ⟨w, hw', this ▸ hi, e⟩

theorem end_mem (hβ : |β| < 2) (h0 : 0 ≤ ρ) (h1 : ρ < 1) :
    realPt (α / (2 - β)) ∈ closure (gsph α β '' sec ρ 1) := by
  have h2 : (1 : ℂ) ∈ closure (sec ρ 1) :=
    mem_closure_sec h0 h1 (by simp) (by rw [norm_one]; exact ⟨h1.le, le_rfl⟩)
  have := mem_closure_iff_nhdsWithin_neBot.1 h2
  have h3 : Tendsto (gsph α β) (𝓝[sec ρ 1] 1) (𝓝 (realPt (α / (2 - β)))) :=
    (OnePoint.continuous_coe.tendsto _).comp ((tendsto_gmap_one hβ).mono_left nhdsWithin_le_nhds)
  exact mem_closure_of_tendsto h3 (eventually_mem_nhdsWithin.mono fun w hw => mem_image_of_mem _ hw)

theorem pole_mem (hα : 0 < α) (hβ : |β| < 2) (h0 : 0 ≤ ρ) (h1 : ρ < 1) :
    pole ∈ closure (gsph α β '' sec ρ 1) := by
  obtain ⟨u, hu, hi, hR⟩ := exists_gpole hα hβ
  have h2 : u ∈ closure (sec ρ 1) :=
    mem_closure_sec h0 h1 hi.le (by rw [hu]; exact ⟨h1.le, le_rfl⟩)
  have := mem_closure_iff_nhdsWithin_neBot.1 h2
  have h4 : Tendsto (fun w => ‖gmap α β w‖) (𝓝[sec ρ 1] u) atTop := by
    refine tendsto_atTop.2 fun R => ?_
    filter_upwards [(hR R).filter_mono nhdsWithin_le_nhds, eventually_mem_nhdsWithin] with w hw hw2
    exact (hw (gden_ne hβ hw2.2.2)).le
  have h5 : Tendsto (gmap α β) (𝓝[sec ρ 1] u) (coclosedCompact ℂ) := by
    rw [coclosedCompact_eq_cocompact, ← cobounded_eq_cocompact]
    exact tendsto_norm_atTop_iff_cobounded.1 h4
  have h3 : Tendsto (gsph α β) (𝓝[sec ρ 1] u) (𝓝 pole) := OnePoint.tendsto_coe_infty.comp h5
  exact mem_closure_of_tendsto h3 (eventually_mem_nhdsWithin.mono fun w hw => mem_image_of_mem _ hw)

end Lib.N11_4FrG
end IGBlueprint
