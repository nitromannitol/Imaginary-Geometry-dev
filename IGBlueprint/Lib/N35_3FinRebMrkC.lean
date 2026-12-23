import IGBlueprint.Lib.N35_3FinRebMrkB

/-!
# Node 35.3: the marks of the two branches correspond at all times

`Chain.mark_eq`: a mark of the first branch, moved by the lift of the moving automorphism, solves the gap equation of
the second branch in its own clock; the solution is unique.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped NNReal Real Classical

namespace IGBlueprint.Lib.N35_3

open IGBlueprint.Lib IGBlueprint.Lib.N21_1Pair ChartPath

namespace Reb

variable {W W' : Angle} {a : ℂ} {θ : ℝ} {p : ℝ≥0}

theorem Chain.mark_eq (h : Chain W W' a θ p) {g g' : ℝ → ℝ}
    (hg : GapOn (fun s => W s.toNNReal) g p) (hg' : GapOn (fun s => W' s.toNNReal) g' (clk W a p))
    (h0 : W' 0 + g' 0 = lift35 θ (cis (-θ) * a) (W 0 + g 0)) :
    ∀ u ∈ Icc 0 (p:ℝ), W' (clk W a u).toNNReal + g' (clk W a u) =
      lift35 (ang W a θ u) (cen W a θ u) (W u.toNNReal + g u) := by
  have hp0 : (0:ℝ) ≤ p := p.2
  have h0p : (0:ℝ) ∈ Icc 0 (p:ℝ) := left_mem_Icc.2 hp0
  set V : ℝ → ℝ := fun x => W 0 + g 0 + ∫ v in (0:ℝ)..x, kg g v with hV
  have hVe : ∀ x ∈ Icc 0 (p:ℝ), V x = W x.toNNReal + g x := fun x hx => by
    have h1 := hg.eq x hx
    simp only [Real.toNNReal_zero] at h1
    rw [h1]
    simp only [hV]
    ring
  have hVA : AbsolutelyContinuousOnInterval V 0 p :=
    ((LipschitzWith.const (W 0 + g 0)).lipschitzOnWith.absolutelyContinuousOnInterval).add
      (hg.kint.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)
  have hVd : ∀ u ∈ Ioo 0 (p:ℝ), g u ∈ Ioo 0 (2*π) → HasDerivAt V (Real.cot ((V u - W u.toNNReal)/2)) u := by
    intro u hu hgu
    have hk : ContinuousAt (kg g) u := ContinuousAt.comp (g := Real.cot) (f := fun v => g v/2)
      (continuousAt_cot (sin_g_ne hgu)) ((hg.cont.div_const 2).continuousAt)
    have h1 := (hasDerivAt_integral_of_mem hp0 hg.kint hu hk).const_add (W 0 + g 0)
    have h2 : V u - W u.toNNReal = g u := by rw [hVe u (Ioo_subset_Icc_self hu)]; ring
    rw [h2]
    exact h1
  set U : ℝ → ℝ := fun x => lift35 (ang W a θ x) (cen W a θ x) (V x) with hU
  have hUA : AbsolutelyContinuousOnInterval U 0 p := ac_liftmark h hVA
  have hinj : InjOn (clk W a) (Icc 0 (p:ℝ)) := h.clk_strict.injOn
  set S := clk W a p with hS
  have hS0 : 0 ≤ S := h.clk_nonneg (right_mem_Icc.2 hp0)
  set G : ℝ → ℝ := fun s => U (Function.invFunOn (clk W a) (Icc 0 (p:ℝ)) s) - W' s.toNNReal with hG
  have hGe : ∀ t ∈ Icc 0 (p:ℝ), G (clk W a t) = U t - lift35 (ang W a θ t) (cen W a θ t) (W t.toNNReal) := by
    intro t ht
    simp only [hG]
    rw [hinj.leftInvOn_invFunOn ht, h.driver_eq t ht]
  have hae : ∀ᵐ t : ℝ, t ∈ Ioo 0 (p:ℝ) → g t ∈ Ioo 0 (2*π) :=
    hg.ae.mono fun t ht hu => ht (Ioo_subset_Icc_self hu)
  have hGr : ∀ t ∈ Ioo 0 (p:ℝ), g t ∈ Ioo 0 (2*π) → G (clk W a t) ∈ Ioo 0 (2*π) := by
    intro t ht hgt
    rw [hGe t (Ioo_subset_Icc_self ht)]
    refine lift_gap (cen_mem h.ha θ ht.2.le) ?_
    rw [hVe t (Ioo_subset_Icc_self ht)]
    rwa [add_sub_cancel_left]
  have hd : ∀ᵐ t : ℝ, t ∈ Ioo 0 (p:ℝ) →
      HasDerivAt U (rate (radialImageFactor W t a)^2 * Real.cot (G (clk W a t)/2)) t := by
    filter_upwards [hae] with t ht hu
    have h1 := ht hu
    have h2 : V t - W t.toNNReal ∈ Ioo 0 (2*π) := by
      rw [hVe t (Ioo_subset_Icc_self hu)]
      rwa [add_sub_cancel_left]
    have h3 := hasDerivAt_liftmark h hu h2 (hVd t hu h1)
    rw [hGe t (Ioo_subset_Icc_self hu)]
    exact h3
  obtain ⟨hi, hint⟩ := N4_1.transfer_velocity (s := clk W a) (a := fun t => rate (radialImageFactor W t a))
    (g := fun s => Real.cot (G s/2)) hp0 (contOn_clk h.cW h.ha) (clk_zero h.ha)
    (fun t ht => hasDerivAt_clk h.cW h.ha ht) hUA hd
  have haeG := N4_1.clock_ae_transfer (s := clk W a) (P := fun r => G r ∈ Ioo 0 (2*π)) hp0
    (contOn_clk h.cW h.ha) (clk_zero h.ha)
    (fun t ht => (hasDerivAt_clk h.cW h.ha ht).differentiableAt.differentiableWithinAt)
    (hae.mono fun t ht hu => hGr t hu (ht hu))
  have hU0 : U 0 = W' 0 + g' 0 := by
    simp only [hU]
    rw [hVe 0 h0p, ang_zero, cen, ang_zero, pos_zero h.ha, Real.toNNReal_zero, h0]
  have hD : ∀ s ∈ Icc 0 S, G s - g' s =
      (∫ v in (0:ℝ)..s, Real.cot (G v/2)) - ∫ v in (0:ℝ)..s, Real.cot (g' v/2) := by
    intro s hs
    have hs' : s ∈ Icc (clk W a 0) (clk W a p) := by rwa [clk_zero h.ha]
    obtain ⟨t, ht, rfl⟩ := intermediate_value_Icc hp0 (contOn_clk h.cW h.ha) hs'
    have h1 := hint t ht
    have h2 := hg'.eq (clk W a t) hs
    simp only [Real.toNNReal_zero, kg] at h2
    rw [hGe t ht, ← h.driver_eq t ht, h1, h2, hU0]
    ring
  have hfin := gap_unique hS0 hi hg'.kint haeG hg'.ae hD
  intro u hu
  have hcu : clk W a u ∈ Icc 0 S := ⟨h.clk_nonneg hu, h.clk_mono hu (right_mem_Icc.2 hp0) hu.2⟩
  rw [← hfin _ hcu, hGe u hu, h.driver_eq u hu, ← hVe u hu]
  simp only [hU]
  ring

end Reb

end IGBlueprint.Lib.N35_3
