import IGBlueprint.Lib.N65_2FinDefs
import IGBlueprint.Lib.N64_1FinCov

/-!
# Node 65.2: a simple arc turns less than once (`ArcStep`)

`arc_value`: a path in the closed disc off `0`; `0` is joined off the path to a point `cis x` of the circle. Then the logarithm along the path has the
same change between two points of the circle as the angle in `(x, x + 2π)`. `exists_free`: such a point exists if the path does not separate `0` from `2`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N65_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N49_3Fin (exists_cis)
open IGBlueprint.Lib.N60_2Fin (norm_cis)
open IGBlueprint.Lib.N64_1Fin (logStep cis_I cis_ne_of norm_exp_im)

theorem arc_value {P : ℝ → ℂ} {a b x : ℝ} {U : Set ℂ} (hab : a ≤ b) (hP : ContinuousOn P (Icc a b)) (him : ∀ t ∈ Icc a b, 0 ≤ (P t).im)
    (hU : IsPreconnected U) (hUA : U ⊆ D \ (fun t => Complex.exp (Complex.I * P t)) '' Icc a b) (h0 : (0 : ℂ) ∈ U)
    (hx : cis x ∉ (fun t => Complex.exp (Complex.I * P t)) '' Icc a b) (hxU : cis x ∈ closure U) {θ θ' : ℝ}
    (hθ : θ ∈ Ioo x (x + 2 * π)) (hθ' : θ' ∈ Ioo x (x + 2 * π)) (e : Complex.exp (Complex.I * P a) = cis θ)
    (e' : Complex.exp (Complex.I * P b) = cis θ') : P b - P a = θ' - θ := by
  have hm : MapsTo (fun s => a + s) (Icc 0 (b - a)) (Icc a b) := fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have himg : (fun s : ℝ => Complex.exp (Complex.I * P (a + s))) '' Icc 0 (b - a) = (fun t => Complex.exp (Complex.I * P t)) '' Icc a b := by
    apply Subset.antisymm
    · rintro _ ⟨s, hs, rfl⟩; exact ⟨a + s, hm hs, rfl⟩
    · rintro _ ⟨t, ht, rfl⟩; exact ⟨t - a, ⟨by linarith [ht.1], by linarith [ht.2]⟩, by simp⟩
  have ec : (fun y : ℝ => Complex.exp (Complex.I * (y : ℂ))) = cis := funext fun y => cis_I y
  have key := logStep (fun s : ℝ => Complex.I * P (a + s)) (fun y : ℝ => Complex.I * (y : ℂ)) (b - a) (min θ θ') (max θ θ') x U
    (sub_nonneg.2 hab) min_le_max (continuousOn_const.mul (hP.comp (by fun_prop) hm)) (by fun_prop)
  rw [himg, ec] at key
  have h4 := key (by
      rintro z (⟨s, hs, rfl⟩ | ⟨y, -, rfl⟩)
      · exact norm_exp_im (him s hs)
      · exact (norm_cis y).le) hU (fun z hz => ⟨(hUA hz).1, by
        rintro (h | ⟨y, -, rfl⟩)
        · exact (hUA hz).2 h
        · have := mem_ball_zero_iff.1 (hUA hz).1
          rw [norm_cis] at this; exact lt_irrefl _ this⟩) h0 (by
        rintro (h | ⟨y, hy, h⟩)
        · exact hx h
        · have h5 : x < y := (lt_min hθ.1 hθ'.1).trans_le hy.1
          have h6 : y < x + 2 * π := hy.2.trans_lt (max_lt hθ.2 hθ'.2)
          exact cis_ne_of 0 (by push_cast; linarith) (by push_cast; linarith) h) hxU 0 ⟨le_rfl, sub_nonneg.2 hab⟩ (b - a)
      ⟨sub_nonneg.2 hab, le_rfl⟩ θ ⟨min_le_left _ _, le_max_left _ _⟩ θ' ⟨min_le_right _ _, le_max_right _ _⟩
      (by simp only [add_zero]; rw [e, cis_I]) (by simp only [add_sub_cancel]; rw [e', cis_I])
  simp only [add_zero, add_sub_cancel] at h4
  exact mul_left_cancel₀ Complex.I_ne_zero (by linear_combination h4)

theorem exists_free {A : Set ℂ} (hA : IsClosed A) (h : (2 : ℂ) ∈ connectedComponentIn Aᶜ 0) (h0A : (0 : ℂ) ∉ A) :
    ∃ x, cis x ∉ A ∧ cis x ∈ closure (connectedComponentIn (D \ A) 0) := by
  by_contra hcon
  push Not at hcon
  have h0 : (0 : ℂ) ∈ D \ A := ⟨mem_ball_self one_pos, h0A⟩
  have hO : IsOpen (D \ A) := isOpen_ball.sdiff hA
  set U := connectedComponentIn (D \ A) 0 with hU
  have hUo : IsOpen U := hO.connectedComponentIn
  have hsub : connectedComponentIn Aᶜ 0 ⊆ U := by
    refine isPreconnected_connectedComponentIn.subset_of_closure_inter_subset hUo
      ⟨0, mem_connectedComponentIn h0A, mem_connectedComponentIn h0⟩ ?_
    rintro z ⟨hz, hzA⟩
    have hzA' : z ∉ A := connectedComponentIn_subset _ _ hzA
    have hzn : ‖z‖ ≤ 1 := by
      have := closure_mono ((connectedComponentIn_subset _ _).trans (sdiff_subset : D \ A ⊆ D)) hz
      exact mem_closedBall_zero_iff.1 (closure_ball_subset_closedBall this)
    rcases hzn.lt_or_eq with h1 | h1
    · have hzO : z ∈ D \ A := ⟨mem_ball_zero_iff.2 h1, hzA'⟩
      obtain ⟨ρ, hρ, hb⟩ := Metric.isOpen_iff.1 hO z hzO
      obtain ⟨z', hz', hd⟩ := Metric.mem_closure_iff.1 hz ρ hρ
      have h2 : ball z ρ ⊆ connectedComponentIn (D \ A) z' :=
        (convex_ball z ρ).isPreconnected.subset_connectedComponentIn (by rw [mem_ball, dist_comm]; exact hd) hb
      have h3 := h2 (mem_ball_self hρ)
      rwa [← connectedComponentIn_eq hz'] at h3
    · obtain ⟨x, hx⟩ := exists_cis h1
      exact absurd (hx ▸ hz) (hcon x (hx ▸ hzA'))
  have := mem_ball_zero_iff.1 (connectedComponentIn_subset _ _ (hsub h)).1
  norm_num at this

theorem arcStep : ArcStep := by
  intro P a b hab hP him hinj ha hb
  rcases hab.eq_or_lt with h | hlt
  · rw [h]; simp; positivity
  set A := (fun t => Complex.exp (Complex.I * P t)) '' Icc a b with hA
  have hc : ContinuousOn (fun t => Complex.exp (Complex.I * P t)) (Icc a b) := Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul hP)
  have hcA : IsCompact A := isCompact_Icc.image_of_continuousOn hc
  have h0A : (0 : ℂ) ∉ A := by rintro ⟨t, -, h⟩; exact Complex.exp_ne_zero _ h
  have h2A : (2 : ℂ) ∉ A := by
    rintro ⟨t, ht, h⟩
    have h1 := norm_exp_im (him t ht)
    rw [show Complex.exp (Complex.I * P t) = 2 from h] at h1
    norm_num at h1
  have hconn : IsConnected Aᶜ := InteractingSLE.YuanCharacterisation.isConnected_compl_image_Icc hlt hc hinj
  obtain ⟨x, hx, hxU⟩ := exists_free hcA.isClosed (hconn.isPreconnected.subset_connectedComponentIn h0A subset_rfl h2A) h0A
  have hrep : ∀ t ∈ Icc a b, (P t).im = 0 → ∃ θ ∈ Ioo x (x + 2 * π), Complex.exp (Complex.I * P t) = cis θ := fun t ht h => by
    have h1 : Complex.exp (Complex.I * P t) = cis (P t).re := by
      rw [← cis_I]; congr 2; exact Complex.ext (by simp) (by simp [h])
    have h2 := toIocMod_mem_Ioc Real.two_pi_pos x (P t).re
    have h3 : cis (toIocMod Real.two_pi_pos x (P t).re) = cis (P t).re := by
      unfold cis
      rw [Complex.exp_eq_exp_iff_exists_int]
      refine ⟨-toIocDiv Real.two_pi_pos x (P t).re, ?_⟩
      have := toIocMod_add_toIocDiv_zsmul Real.two_pi_pos x (P t).re
      rw [zsmul_eq_mul] at this
      rw [show (((P t).re : ℝ) : ℂ) = ((toIocMod Real.two_pi_pos x (P t).re + toIocDiv Real.two_pi_pos x (P t).re * (2 * π) : ℝ) : ℂ) by rw [this]]
      push_cast; ring
    refine ⟨_, ⟨h2.1, lt_of_le_of_ne h2.2 fun h4 => hx ⟨t, ht, ?_⟩⟩, h1.trans h3.symm⟩
    show Complex.exp (Complex.I * P t) = _
    rw [h1, ← h3, h4]
    exact N61_2Fin.cis_two_pi x
  obtain ⟨θ, hθ, e⟩ := hrep a ⟨le_rfl, hab⟩ ha
  obtain ⟨θ', hθ', e'⟩ := hrep b ⟨hab, le_rfl⟩ hb
  have h5 := arc_value hab hP him isPreconnected_connectedComponentIn (connectedComponentIn_subset _ _)
    (mem_connectedComponentIn ⟨mem_ball_self one_pos, h0A⟩) hx hxU hθ hθ' e e'
  have h6 := congrArg Complex.re h5
  simp only [Complex.sub_re, Complex.ofReal_re] at h6
  rw [h6, abs_lt]
  exact ⟨by linarith [hθ.2, hθ'.1], by linarith [hθ.1, hθ'.2]⟩

end IGBlueprint.Lib.N65_2Fin
