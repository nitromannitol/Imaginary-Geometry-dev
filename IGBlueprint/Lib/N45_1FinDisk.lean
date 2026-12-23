import IGBlueprint.Lib.N45_1FinSmall
import IGBlueprint.Lib.ArcNonconstancy
import IGBlueprint.Lib.N30_1FinKoebeBoundaryLimit

/-! # Node 45.1: the transition maps are continuous up to the circle

The cluster set of a transition map at a point of the circle is connected and the earlier chart is constant on it. A connected set of
the circle with two points contains an arc, and a chart is not constant on an arc, so the cluster set is one point. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N45_1Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N34_5Fin

theorem cis_re (t : ℝ) : (cis t).re = Real.cos t := by
  rw [← cis_eq, mul_comm]; exact Complex.exp_ofReal_mul_I_re t

theorem cis_im (t : ℝ) : (cis t).im = Real.sin t := by
  rw [← cis_eq, mul_comm]; exact Complex.exp_ofReal_mul_I_im t

theorem eq_cis_arg {z : ℂ} (hz : ‖z‖ = 1) : z = cis z.arg := by
  have := Complex.norm_mul_exp_arg_mul_I z
  rw [hz, Complex.ofReal_one, one_mul, mul_comm] at this
  rw [← cis_eq]; exact this.symm

/-- The linear function which vanishes at two points of the circle. -/
def cut (x y : ℝ) (z : ℂ) : ℝ := (Real.cos y - Real.cos x) * z.im - (Real.sin y - Real.sin x) * z.re + Real.sin (y - x)

theorem cut_cis (x y t : ℝ) : cut x y (cis t) = 4 * Real.sin ((t - y) / 2) * Real.sin ((x - t) / 2) * Real.sin ((x - y) / 2) := by
  have h1 : cut x y (cis t) = Real.sin (t - y) + Real.sin (x - t) - Real.sin (x - y) := by
    rw [cut, cis_re, cis_im, Real.sin_sub, Real.sin_sub, Real.sin_sub, Real.sin_sub]; ring
  have key : ∀ u v : ℝ, Real.sin (2 * u) + Real.sin (2 * v) - Real.sin (2 * (u + v)) = 4 * Real.sin u * Real.sin v * Real.sin (u + v) := by
    intro u v
    rw [Real.sin_two_mul, Real.sin_two_mul, Real.sin_two_mul, Real.sin_add, Real.cos_add]
    have a := Real.sin_sq_add_cos_sq u
    have b := Real.sin_sq_add_cos_sq v
    linear_combination (-2 * Real.sin v * Real.cos v) * a + (-2 * Real.sin u * Real.cos u) * b
  rw [h1, show t - y = 2 * ((t - y) / 2) by ring, show x - t = 2 * ((x - t) / 2) by ring,
    show x - y = 2 * ((t - y) / 2 + (x - t) / 2) by ring, key]
  congr 2 <;> ring_nf

theorem cis_of_sin {t x : ℝ} (h : Real.sin ((t - x) / 2) = 0) : cis t = cis x := by
  obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 h
  rw [← cis_turn x n]; congr 1; rw [fullTurn]; linarith

/-- A connected set of the circle with two points contains an arc. -/
theorem arc_of_conn {C : Set ℂ} (hC : IsPreconnected C) (hs : ∀ z ∈ C, ‖z‖ = 1) {y y' : ℂ} (hy : y ∈ C) (hy' : y' ∈ C) (hne : y ≠ y') :
    ∃ a b, a < b ∧ ∀ t ∈ Ioo a b, cis t ∈ C := by
  wlog hlt : y.arg < y'.arg generalizing y y'
  · refine this hy' hy hne.symm (lt_of_le_of_ne (not_lt.1 hlt) fun h => hne ?_)
    rw [eq_cis_arg (hs y hy), eq_cis_arg (hs y' hy'), h]
  by_contra hn
  push Not at hn
  have h1 := Complex.neg_pi_lt_arg y
  have h2 := Complex.arg_le_pi y'
  obtain ⟨x, hx, hxC⟩ := hn _ _ hlt
  obtain ⟨z, hz, hzC⟩ := hn y'.arg (y.arg + 2 * π) (by linarith)
  have hpos : ∀ {a : ℝ}, 0 < a → a < 2 * π → 0 < Real.sin (a / 2) := fun h h' => Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hneg : ∀ {a : ℝ}, a < 0 → -(2 * π) < a → Real.sin (a / 2) < 0 := fun h h' =>
    Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)
  have hxz : Real.sin ((x - z) / 2) < 0 := hneg (by linarith [hx.2, hz.1]) (by linarith [hx.1, hz.2])
  have e1 : 0 ≤ cut x z y := by
    rw [eq_cis_arg (hs y hy), cut_cis]
    have a1 : Real.sin ((y.arg - z) / 2) < 0 := hneg (by linarith [hz.1]) (by linarith [hz.2])
    have a2 : 0 < Real.sin ((x - y.arg) / 2) := hpos (by linarith [hx.1]) (by linarith [hx.2])
    have := mul_pos (mul_pos_of_neg_of_neg a1 hxz) a2
    linarith
  have e2 : cut x z y' ≤ 0 := by
    rw [eq_cis_arg (hs y' hy'), cut_cis]
    have a1 : Real.sin ((y'.arg - z) / 2) < 0 := hneg (by linarith [hz.1]) (by linarith [hz.2])
    have a2 : Real.sin ((x - y'.arg) / 2) < 0 := hneg (by linarith [hx.2]) (by linarith [hx.1])
    have := mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg a1 hxz) a2
    linarith
  obtain ⟨p, hp, h0⟩ := hC.intermediate_value hy' hy (f := cut x z) (by unfold cut; fun_prop) ⟨e2, e1⟩
  rw [eq_cis_arg (hs p hp), cut_cis] at h0
  have hpp := eq_cis_arg (hs p hp)
  rcases mul_eq_zero.1 h0 with h0 | h0
  · rcases mul_eq_zero.1 h0 with h0 | h0
    · refine hzC ?_
      rw [← cis_of_sin ((mul_eq_zero.1 h0).resolve_left (by norm_num)), ← hpp]; exact hp
    · exact hxC (by rw [cis_of_sin h0, ← hpp]; exact hp)
  · exact hxz.ne h0

variable {U V : Window} {s t : ℝ} {F G : SphereMap} {φ : ℂ → ℂ}

/-- **The limit of a transition map** at a point of the closed disk. -/
theorem trans_limit (hF : Chart U s F) (hG : Chart V t G) (hφ : ContinuousOn φ D) (hm : MapsTo φ D D)
    (he : ∀ z ∈ D, localCoord G z = localCoord F (φ z)) {ζ : ℂ} (hζ : ζ ∈ closure D) :
    ∃ y ∈ closure D, Tendsto φ (𝓝[D] ζ) (𝓝 y) ∧ G (pt ζ) = F (pt y) := by
  have hr : ∀ n : ℕ, (0 : ℝ) < 1 / (n + 1) := fun n => by positivity
  set K : ℕ → Set ℂ := fun n => closure (φ '' (D ∩ ball ζ (1 / (n + 1)))) with hK
  have hKD : ∀ n, K n ⊆ closure D := fun n => closure_mono ((image_mono inter_subset_left).trans hm.image_subset)
  have hDc : IsCompact (closure D) := isBounded_ball.isCompact_closure
  have hKc : ∀ n, IsCompact (K n) := fun n => hDc.of_isClosed_subset isClosed_closure (hKD n)
  have hKa : Antitone K := fun m n hmn => closure_mono (image_mono (inter_subset_inter_right _
    (ball_subset_ball (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hmn)))))
  have hKp : ∀ n, IsPreconnected (K n) := fun n =>
    ((((convex_ball _ _).inter (convex_ball _ _)).isPreconnected).image φ (hφ.mono inter_subset_left)).closure
  have hKn : ∀ n, (K n).Nonempty := fun n => by
    obtain ⟨x, hx, hxD⟩ := mem_closure_iff_nhds.1 hζ _ (ball_mem_nhds ζ (hr n))
    exact ⟨φ x, subset_closure (mem_image_of_mem φ ⟨hxD, hx⟩)⟩
  have hval : ∀ y ∈ ⋂ n, K n, F (pt y) = G (pt ζ) := fun y hy => by
    have h1 : ∀ n : ℕ, ∃ z ∈ D ∩ ball ζ (1 / (n + 1)), dist y (φ z) < 1 / ((n : ℝ) + 1) := fun n => by
      obtain ⟨_, ⟨z, hz, rfl⟩, h⟩ := Metric.mem_closure_iff.1 (mem_iInter.1 hy n) _ (hr n)
      exact ⟨z, hz, h⟩
    choose z hz hzy using h1
    have h0 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have t1 : Tendsto z atTop (𝓝[closure D] ζ) := tendsto_nhdsWithin_iff.2 ⟨tendsto_iff_dist_tendsto_zero.2
      (squeeze_zero (fun _ => dist_nonneg) (fun n => le_of_lt (hz n).2) h0), Eventually.of_forall fun n => subset_closure (hz n).1⟩
    have t2 : Tendsto (fun n => φ (z n)) atTop (𝓝[closure D] y) := tendsto_nhdsWithin_iff.2 ⟨tendsto_iff_dist_tendsto_zero.2
      (squeeze_zero (fun _ => dist_nonneg) (fun n => by rw [dist_comm]; exact (hzy n).le) h0),
        Eventually.of_forall fun n => subset_closure (hm (hz n).1)⟩
    have t3 := (hG.cont_pt ζ hζ).tendsto.comp t1
    have t4 := (hF.cont_pt y (hKD 0 (mem_iInter.1 hy 0))).tendsto.comp t2
    refine tendsto_nhds_unique t4 (t3.congr fun n => ?_)
    show G (pt (z n)) = F (pt (φ (z n)))
    rw [(chart_val hG.norm (hz n).1).2, (chart_val hF.norm (hm (hz n).1)).2, he _ (hz n).1]
  have hCc : IsPreconnected (⋂ n, K n) := N30_1FinKoebe.bdry_nested hKa hKc hKp
  obtain ⟨y, hy⟩ : (⋂ n, K n).Nonempty := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed K
    (fun n => hKa n.le_succ) hKn (hKc 0) fun n => (hKc n).isClosed
  have huniq : ∀ x ∈ ⋂ n, K n, ∀ x' ∈ ⋂ n, K n, x ∈ D → x' = x := fun x hx x' hx' hxD => by
    have h1 := (chart_val hF.norm hxD)
    have h2 : F (pt x') = pt (localCoord F x) := (hval x' hx').trans ((hval x hx).symm.trans h1.2)
    have h3 : x' ∈ D := (hF.in_iff (hKD 0 (mem_iInter.1 hx' 0)) h2).1 h1.1
    exact chart_inj hF.norm h3 hxD (show value (F (pt x')) = value (F (pt x)) from congrArg value (h2.trans h1.2.symm))
  have hsing : ∀ x ∈ ⋂ n, K n, x = y := fun x hx => by
    by_contra hne
    have hnD : ∀ z ∈ ⋂ n, K n, ‖z‖ = 1 := fun z hz => by
      refine le_antisymm (mem_cl_D.1 (hKD 0 (mem_iInter.1 hz 0))) (not_lt.1 fun h => hne ?_)
      have hzD : z ∈ D := mem_ball_zero_iff.2 h
      exact (huniq z hz x hx hzD).trans (huniq z hz y hy hzD).symm
    obtain ⟨a, b, hab, h1⟩ := arc_of_conn hCc hnD hx hy hne
    exact ArcNonconstancy.not_const_on_arc hF.ext hab (G (pt ζ)) fun t ht => hval _ (h1 t ht)
  refine ⟨y, hKD 0 (mem_iInter.1 hy 0), ?_, (hval y hy).symm⟩
  intro O hO
  obtain ⟨n, hn⟩ := exists_subset_nhds_of_isCompact (directed_of_isDirected_le hKa) hKc
    (mem_nhdsSet_iff_forall.2 fun x hx => by rw [hsing x hx]; exact hO)
  rw [mem_map]
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds ζ (hr n))] with x hx hx'
  exact hn (subset_closure (mem_image_of_mem φ ⟨hx, hx'⟩))

end IGBlueprint.Lib.N45_1Fin
