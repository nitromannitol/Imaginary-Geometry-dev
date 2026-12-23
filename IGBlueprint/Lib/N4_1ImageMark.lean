import IGBlueprint.Lib.N4_1ImageChart
import IGBlueprint.Lib.N4_1TransportForce
import InteractingSLE.WangWu.SeedClock
import InteractingSLE.WangWu.SideValues
import Mathlib.Analysis.Calculus.FDeriv.Partial

/-!
# Node 4.1, the law of the image: transport of the marks along a real chart

`RChart.global`: a real chart is, away from the ends, the restriction of a jet on the whole line.

`RChart.mark`: the image of a solution of the force equation solves the force equation in the
image clock. The mark may touch the driver.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory

namespace IGBlueprint.Lib.N4_1Image
open IGBlueprint IGBlueprint.Lib.N4_1

variable {T K M : ℝ} {w W s Lo Up : ℝ → ℝ} {g d h j v : ℝ → ℝ → ℝ}

theorem RChart.global {ε : ℝ} (hε : 0 < ε) (hK : 1 ≤ K) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {T : ℝ} {w W s Lo Up : ℝ → ℝ} {g d h j v : ℝ → ℝ → ℝ},
      RChart T K M w W s Lo Up g d h j v →
      ∃ g' d' h' j' v' : ℝ → ℝ → ℝ, Jet T univ C g' d' h' j' v' ∧
        ∀ t x, Lo t + ε ≤ x → x ≤ Up t - ε →
          g' t x = g t x ∧ d' t x = d t x ∧ h' t x = h t x ∧ v' t x = v t x := by
  obtain ⟨C, hC, hext⟩ := exists_ext hε (show (1 : ℝ) ≤ 2 * K by linarith) hM
  refine ⟨C, hC, fun {T w W s Lo Up g d h j v} R => ?_⟩
  have hK0 : 0 < K := by linarith
  have hKi : 0 < K⁻¹ := inv_pos.2 hK0
  have e : 2 / K⁻¹ = 2 * K := by rw [div_inv_eq_mul]
  refine hext R.cL R.cU (L' := fun t => 2 / (Lo t - w t)) (R' := fun t => 2 / (Up t - w t))
    (continuousOn_const.div (R.cL.sub R.cw).continuousOn fun t ht => ?_)
    (continuousOn_const.div (R.cU.sub R.cw).continuousOn fun t ht => ?_) R.dL R.dU
    (fun t ht => ⟨?_, ?_⟩) R.jet
  · have := R.gL t ht; exact (by linarith : Lo t - w t < 0).ne
  · have := R.gU t ht; exact (by linarith : 0 < Up t - w t).ne'
  · have := R.gL t ht
    rw [abs_div, abs_two, abs_sub_comm, abs_of_pos (by linarith), ← e]
    exact div_le_div_of_nonneg_left zero_le_two hKi this
  · have := R.gU t ht
    rw [abs_div, abs_two, abs_of_pos (by linarith), ← e]
    exact div_le_div_of_nonneg_left zero_le_two hKi this

/-- The chain rule along a moving point for a jet on the whole line. -/
theorem Jet.along {C : ℝ} (J : Jet T univ C g d h j v) {x : ℝ → ℝ} {t c : ℝ} (ht : t ∈ Ioo 0 T)
    (hx : HasDerivAt x c t) : HasDerivAt (fun u => g u (x u)) (v t (x t) + d t (x t) * c) t := by
  have hmem : Icc 0 T ×ˢ (univ : Set ℝ) ∩ univ ∈ 𝓝 (t, x t) := by
    rw [inter_univ]
    exact prod_mem_nhds (Icc_mem_nhds ht.1 ht.2) univ_mem
  have hcv : ContinuousAt (fun p : ℝ × ℝ => v p.1 p.2) (t, x t) := J.cv.continuousAt hmem
  have hcd : ContinuousAt (fun p : ℝ × ℝ => d p.1 p.2) (t, x t) := J.cd.continuousAt hmem
  have hT : ∀ᶠ p : ℝ × ℝ in 𝓝 (t, x t), p.1 ∈ Ioo 0 T :=
    continuous_fst.continuousAt.eventually (Ioo_mem_nhds ht.1 ht.2)
  have key := hasStrictFDerivAt_uncurry_coprod (𝕜 := ℝ) (u := (t, x t)) (f := g)
    (f₁ := fun a b => ContinuousLinearMap.toSpanSingleton ℝ (v a b))
    (f₂ := fun a b => ContinuousLinearMap.toSpanSingleton ℝ (d a b))
    (hT.mono fun p hp => (J.dt p.1 hp p.2 (mem_univ _)).hasFDerivAt)
    (hT.mono fun p hp => (J.dx p.1 (Ioo_subset_Icc_self hp) p.2 (mem_univ _)).hasFDerivAt)
    ((ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ)).continuous.continuousAt.comp hcv)
    ((ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ)).continuous.continuousAt.comp hcd)
  have h2 := key.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id' t).prodMk hx)
  refine h2.congr_deriv ?_
  simp [Function.HasUncurry.uncurry, mul_comm]

theorem RChart.strictMono (R : RChart T K M w W s Lo Up g d h j v) : StrictMonoOn s (Icc 0 T) := by
  have hK0 : 0 < K := by linarith [R.one]
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) R.cs.continuousOn fun t ht => ?_
  rw [interior_Icc] at ht
  have ht' := Ioo_subset_Icc_self ht
  rw [(R.ds t ht).deriv]
  have hKi : 0 < K⁻¹ := inv_pos.2 hK0
  have hw : w t ∈ Icc (Lo t) (Up t) :=
    ⟨by linarith [R.gL t ht'], by linarith [R.gU t ht']⟩
  exact pow_pos (hKi.trans_le (R.bd t ht' _ hw).1) 2

theorem RChart.driver_mem (R : RChart T K M w W s Lo Up g d h j v) {t : ℝ} (ht : t ∈ Icc 0 T) :
    w t ∈ Icc (Lo t) (Up t) := by
  have hKi : 0 < K⁻¹ := inv_pos.2 (by linarith [R.one])
  exact ⟨by linarith [R.gL t ht], by linarith [R.gU t ht]⟩

theorem RChart.inj (R : RChart T K M w W s Lo Up g d h j v) {t x y : ℝ} (ht : t ∈ Icc 0 T)
    (hx : x ∈ Icc (Lo t) (Up t)) (hy : y ∈ Icc (Lo t) (Up t)) (he : g t x = g t y) : x = y := by
  have hKi : 0 < K⁻¹ := inv_pos.2 (by linarith [R.one])
  rcases le_total x y with hxy | hxy
  · have := (R.slope t ht x hx y hy hxy).1
    rw [he, sub_self] at this
    nlinarith
  · have := (R.slope t ht y hy x hx hxy).1
    rw [he, sub_self] at this
    nlinarith

/-- A path that stays strictly inside the moving interval stays away from its ends. -/
theorem exists_margin {x : ℝ → ℝ} (hT : 0 ≤ T) (hL : Continuous Lo) (hU : Continuous Up)
    (hx : ContinuousOn x (Icc 0 T)) (hin : ∀ t ∈ Icc 0 T, Lo t < x t ∧ x t < Up t) :
    ∃ ε > 0, ∀ t ∈ Icc 0 T, Lo t + ε ≤ x t ∧ x t ≤ Up t - ε := by
  obtain ⟨t₀, ht₀, h0⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hT)
    ((hx.sub hL.continuousOn).inf' (hU.continuousOn.sub hx))
  refine ⟨min (x t₀ - Lo t₀) (Up t₀ - x t₀),
    lt_min (by linarith [(hin t₀ ht₀).1]) (by linarith [(hin t₀ ht₀).2]), fun t ht => ?_⟩
  have h1 : min (x t₀ - Lo t₀) (Up t₀ - x t₀) ≤ min (x t - Lo t) (Up t - x t) := h0 ht
  have h2 := h1.trans (min_le_left _ _)
  have h3 := h1.trans (min_le_right _ _)
  constructor <;> linarith

/-- **The image of a mark solves the force equation in the image clock.** -/
theorem RChart.mark (R : RChart T K M w W s Lo Up g d h j v) {x V : ℝ → ℝ} {x₀ : ℝ}
    (hx : ContinuousOn x (Icc 0 T)) (hin : ∀ t ∈ Icc 0 T, Lo t < x t ∧ x t < Up t)
    (hint : IntervalIntegrable (fun u => 2 / (x u - w u)) volume 0 T)
    (heq : ∀ t ∈ Icc 0 T, x t = x₀ + ∫ u in (0 : ℝ)..t, 2 / (x u - w u))
    (hne : ∀ᵐ t : ℝ, t ∈ Icc 0 T → w t ≠ x t) (hV : ∀ t ∈ Icc 0 T, V (s t) = g t (x t)) :
    IntervalIntegrable (fun u => 2 / (V u - W u)) volume 0 (s T) ∧
      (∀ u ∈ Icc 0 (s T), V u = V 0 + ∫ y in (0 : ℝ)..u, 2 / (V y - W y)) ∧
      ∀ᵐ u : ℝ, u ∈ Icc 0 (s T) → W u ≠ V u := by
  have hT := R.T0
  obtain ⟨ε, hε, hmar⟩ := exists_margin hT R.cL R.cU hx hin
  obtain ⟨C, hC, hglob⟩ := RChart.global (K := K) (M := M) hε R.one R.M0
  obtain ⟨g', d', h', j', v', J, hag⟩ := hglob R
  have hag' : ∀ t ∈ Icc 0 T, g' t (x t) = g t (x t) ∧ d' t (x t) = d t (x t) ∧
      h' t (x t) = h t (x t) ∧ v' t (x t) = v t (x t) := fun t ht =>
    hag t (x t) (hmar t ht).1 (hmar t ht).2
  have hxac : AbsolutelyContinuousOnInterval x 0 T :=
    InteractingSLE.WangWu.Span.absolutelyContinuousOnInterval_of_eq_add_integral hT hint heq
  have hxd := InteractingSLE.WangWu.Span.ae_hasDerivAt_of_eq_add_integral hT hint heq
  obtain ⟨m, hm⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn hx
  have hbox : Icc 0 T ×ˢ Icc (-m) m ⊆ Icc 0 T ×ˢ (univ : Set ℝ) ∩ univ := fun p hp =>
    ⟨⟨hp.1, mem_univ _⟩, mem_univ _⟩
  -- the image path is absolutely continuous
  have hac' : AbsolutelyContinuousOnInterval (fun t => g' t (x t)) 0 T := by
    refine ac_rectangle (a := -m) (b := m) hT hxac (fun t ht => abs_le.1 (hm t ht)) ?_
      (fun y _ t ht => J.dt t ht y (mem_univ _)) (fun t ht y _ => J.dx t ht y (mem_univ _))
      (J.cv.mono hbox) (J.cd.mono hbox)
    intro y _
    exact J.cg.comp ((continuous_id.prodMk continuous_const).continuousOn)
      fun t ht => ⟨⟨ht, mem_univ _⟩, mem_univ _⟩
  have hac : AbsolutelyContinuousOnInterval (fun t => g t (x t)) 0 T :=
    hac'.congr fun t ht => by
      rw [uIcc_of_le hT] at ht
      exact (hag' t ht).1
  -- its derivative
  have hin' : ∀ t ∈ Icc 0 T, x t ∈ Icc (Lo t) (Up t) := fun t ht =>
    ⟨(hin t ht).1.le, (hin t ht).2.le⟩
  have hne' : ∀ t ∈ Icc 0 T, w t ≠ x t → W (s t) ≠ V (s t) := fun t ht h e => by
    rw [hV t ht, ← R.drv t ht] at e
    exact h (R.inj ht (R.driver_mem ht) (hin' t ht) e)
  have hder : ∀ᵐ t : ℝ, t ∈ Ioo 0 T → HasDerivAt (fun t => g t (x t))
      (d t (w t) ^ 2 * (2 / (V (s t) - W (s t)))) t := by
    filter_upwards [hxd, hne] with t h1 h2 ht
    have ht' := Ioo_subset_Icc_self ht
    have h3 := J.along ht (h1 ht)
    have h4 : HasDerivAt (fun t => g t (x t))
        (v' t (x t) + d' t (x t) * (2 / (x t - w t))) t := by
      refine h3.congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
      exact (hag' u (Ioo_subset_Icc_self hu)).1.symm
    refine h4.congr_deriv ?_
    rw [(hag' t ht').2.2.2, (hag' t ht').2.1, R.voff t ht' _ (hin' t ht') (h2 ht').symm,
      hV t ht', ← R.drv t ht']
    ring
  obtain ⟨h1, h2⟩ := transfer_velocity (g := fun u => 2 / (V u - W u)) hT R.cs.continuousOn R.s0
    R.ds hac hder
  refine ⟨h1, fun u hu => ?_, ?_⟩
  · have hu' : u ∈ Icc (s 0) (s T) := by rwa [R.s0]
    obtain ⟨t, ht, rfl⟩ := intermediate_value_Icc hT R.cs.continuousOn hu'
    have h0 := hV 0 ⟨le_rfl, hT⟩
    rw [R.s0] at h0
    rw [hV t ht, h2 t ht, h0]
  · refine clock_ae_transfer hT R.cs.continuousOn R.s0
      (fun t ht => (R.ds t ht).differentiableAt.differentiableWithinAt) ?_
    filter_upwards [hne] with t h1 ht
    exact hne' t (Ioo_subset_Icc_self ht) (h1 (Ioo_subset_Icc_self ht))

end IGBlueprint.Lib.N4_1Image
