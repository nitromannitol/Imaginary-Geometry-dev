import IGBlueprint.Lib.N79_1FedChaFld

/-!
# `follows_edge` of node 79.1: the chart between a cap and a half disc of the edge

`chartStep`: the part `ChartStep`. The chart is `Υ z = i J (G (capT z))`, continued by reflection.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N79_1Fed.Cha

open IGBlueprint IGBlueprint.Lib IGBlueprint.QLines
open IGBlueprint.Lib.N23_1 (radialCoverInv radialCoverInv_spec)
open IGBlueprint.Lib.N23_1Fin (AllGen)

theorem exists_link {I : AnnularCut} (hI : I.marked) (ht : TipRead I) {W : Angle} {s : ℝ≥0} {o : Opening} (hA : AllGen W) (hv : o.valid) {x₁ : ℝ}
    (hx : |x₁| < o.R) (hr : ∀ᶠ x : ℝ in 𝓝 x₁, (radialCoverInv W s (capT o x)).im = 0) :
    ∃ (J : ℂ → ℂ) (N : Set ℂ) (α : ℝ → ℝ) (d : ℝ) (Υ : ℂ → ℂ) (δ : ℝ), Lk I J N α d o W s Υ x₁ δ := by
  obtain ⟨J, N, α, d, E⟩ := exists_edge hI ht
  have hR := hv.2.1
  obtain ⟨c1, c2, c3, c4, c5, c6, -⟩ := radialCoverInv_spec hA.cont (hA.gen0 s)
  have hx3 : (x₁ : ℂ) ∈ ball (0 : ℂ) (3 * o.R) := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; linarith
  have h0 : (radialCoverInv W s (capT o x₁)).im = 0 := hr.self_of_nhds
  set t : ℝ := (capT o x₁).re with htd
  have hte : (t : ℂ) = capT o x₁ := Complex.ext rfl (by simp [cap_real hv hx3])
  have hcls : ∀ z : ℂ, z.im = 0 → z = ((z.re : ℝ) : ℂ) := fun z hz => Complex.ext rfl (by simp [hz])
  -- the logarithms at the real arc
  obtain ⟨ρ, hρ, hb⟩ := Metric.eventually_nhds_iff_ball.1 (cap_near_real hv hx3 (P := fun u => (radialCoverInv W s u).im = 0) hr)
  obtain ⟨G, g1, g2⟩ := exists_ext (ψ := radialCoverInv W s) (x := t) hρ (c2.mono inter_subset_left) (c5.mono inter_subset_left)
    (c1.mono inter_subset_left) (fun z hz hz0 => by
      have e := hcls z hz0
      rw [e] at hz ⊢
      exact hb _ (by rw [mem_ball, Real.dist_eq]; exact real_mem.1 hz)) fun z hz => c4 hz.1
  have hlog := log_edge hA (T := s) hρ g1.cht.diff g2 (by rw [hte]; exact h0) (g1.der t (by simpa using hρ)).1 (g1.der t (by simpa using hρ)).2
  rw [hte] at hlog
  -- the radius
  let P : Set ℂ := {z | 0 ≤ z.im}
  have hcomp : ContinuousOn (fun z => radialCoverInv W s (capT o z)) (P ∩ ball (0 : ℂ) (3 * o.R)) :=
    c1.comp ((cap_diff hv).continuousOn.mono inter_subset_right) fun z hz => cap_im_nonneg hv hz.2 hz.1
  have hlow : ∀ᶠ z in 𝓝[P ∩ ball (0 : ℂ) (3 * o.R)] (x₁ : ℂ), (radialCoverInv W s (capT o z)).im < d := by
    refine (Complex.continuous_im.continuousAt.comp_continuousWithinAt (hcomp _ ⟨by show 0 ≤ (x₁ : ℂ).im; simp, hx3⟩)).eventually_lt_const ?_
    show (radialCoverInv W s (capT o x₁)).im < d
    rw [h0]; exact E.pos
  obtain ⟨δ₁, hδ₁, hb1⟩ := Metric.mem_nhdsWithin_iff.1 hlow
  obtain ⟨δ₂, hδ₂, hb2⟩ := Metric.eventually_nhds_iff_ball.1 hr
  set δ := min (min δ₁ δ₂) (o.R - |x₁|) with hδd
  have hδ : 0 < δ := lt_min (lt_min hδ₁ hδ₂) (by linarith)
  have hsub : ∀ z ∈ ball (x₁ : ℂ) δ, ‖z‖ < o.R := fun z hz => by
    have h1 : ‖z - x₁‖ < o.R - |x₁| := (mem_ball_iff_norm.1 hz).trans_le (min_le_right _ _)
    have h2 := norm_add_le (z - x₁) (x₁ : ℂ)
    rw [sub_add_cancel, Complex.norm_real, Real.norm_eq_abs] at h2
    linarith
  have h3 : ∀ z ∈ ball (x₁ : ℂ) δ, z ∈ ball (0 : ℂ) (3 * o.R) := fun z hz => by
    rw [mem_ball_zero_iff]; linarith [hsub z hz]
  have hd : ∀ z ∈ ball (x₁ : ℂ) δ, 0 ≤ z.im → (radialCoverInv W s (capT o z)).im < d := fun z hz h =>
    hb1 ⟨ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hz, h, h3 z hz⟩
  have hnn : ∀ z ∈ ball (x₁ : ℂ) δ, 0 ≤ z.im → 0 ≤ (radialCoverInv W s (capT o z)).im := fun z hz h => c3 (cap_im_nonneg hv (h3 z hz) h)
  have hp : ∀ z ∈ ball (x₁ : ℂ) δ, 0 < z.im → 0 < (radialCoverInv W s (capT o z)).im := fun z hz h =>
    c4 (show capT o z ∈ H from cap_up hv (h3 z hz) h)
  have hN : ∀ z ∈ ball (x₁ : ℂ) δ, 0 ≤ z.im → radialCoverInv W s (capT o z) ∈ N := fun z hz h => E.sub _ (hnn z hz h) (hd z hz h)
  have him : ∀ w : ℂ, (Complex.I * w).im = w.re := fun w => by simp
  -- the chart
  obtain ⟨Υ, u1, u2⟩ := exists_ext (ψ := fun z => Complex.I * J (radialCoverInv W s (capT o z))) (x := x₁) hδ
    (fun z hz => by
      have hz1 : 0 < z.im := hz.1
      have k1 := (cap_diff hv).differentiableAt (isOpen_ball.mem_nhds (h3 z hz.2))
      have k2 := c2.differentiableAt (N47_2FinLaw.isOpen_H.mem_nhds (show capT o z ∈ H from cap_up hv (h3 z hz.2) hz1))
      have k3 := E.diff (hp z hz.2 hz1) (hd z hz.2 hz1.le)
      exact ((DifferentiableAt.comp z (g := J) k3 (DifferentiableAt.comp z (g := radialCoverInv W s) k2 k1)).const_mul Complex.I).differentiableWithinAt)
    (fun a ha b hb e => by
      have ha1 : 0 < a.im := ha.1
      have hb1 : 0 < b.im := hb.1
      have k1 := E.inj (hN a ha.2 ha1.le) (hN b hb.2 hb1.le) (mul_left_cancel₀ Complex.I_ne_zero e)
      have k2 := c5 (show capT o a ∈ H from cap_up hv (h3 a ha.2) ha1) (show capT o b ∈ H from cap_up hv (h3 b hb.2) hb1) k1
      exact cap_inj hv ⟨ha.1, h3 a ha.2⟩ ⟨hb.1, h3 b hb.2⟩ k2)
    (continuousOn_const.mul (E.cont.comp (hcomp.mono fun z hz => ⟨hz.1, h3 z hz.2⟩) fun z hz => hN z hz.2 hz.1))
    (fun z hz hz0 => by
      show (Complex.I * J _).im = 0
      rw [him]
      refine (E.re _ (hN z hz hz0.ge)).2.2 ?_
      have e := hcls z hz0
      rw [e] at hz ⊢
      exact hb2 _ (by
        rw [mem_ball, Real.dist_eq]
        exact (real_mem.1 hz).trans_le ((min_le_left _ _).trans (min_le_right _ _))))
    (fun z hz => by
      have hz1 : 0 < z.im := hz.1
      show 0 < (Complex.I * J _).im
      rw [him]
      obtain ⟨k1, k2⟩ := E.re _ (hN z hz.2 hz1.le)
      exact lt_of_le_of_ne k1 fun e => (hp z hz.2 hz1).ne' (k2.1 e.symm))
  exact ⟨J, N, α, d, Υ, δ, E, hA, hv, u1, hsub, hd, u2, h0, hlog⟩

end IGBlueprint.Lib.N79_1Fed.Cha

namespace IGBlueprint.Lib.N79_1Fed

open Cha

/-- **The chart between a cap and a half disc of the edge.** -/
theorem chartStep : ChartStep := by
  intro p I _ hI _ ht r s o hA hv _ hs hcal x₁ hx hr
  obtain ⟨J, N, α, d, Υ, δ, L⟩ := exists_link hI ht hA hv hx hr
  obtain ⟨A, a1, a2, a3⟩ := exists_turn L.good
  exact ⟨Υ, δ, L.good.cht, L.sub, fun z hz h => (L.read hz h).2, fun c ε hε _ hc =>
    ⟨_, _, exists_back L.good a1 a2 a3 hε hc, L.field hs hcal a1 a2 a3 hε hc⟩⟩

end IGBlueprint.Lib.N79_1Fed
