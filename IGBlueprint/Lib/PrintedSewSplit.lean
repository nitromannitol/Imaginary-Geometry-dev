import Mathlib
import IGBlueprint.Lib.PrintedSewTopo

/-! # Sewing a sphere: the two charts

The equation `f - K f = id` on the unit circle is solved by the Fredholm alternative. Cauchy
integrals split the solution into the outer chart and the inner chart; uniqueness is by the
maximum modulus principle on the two sides of the curve. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex MeasureTheory Asymptotics Bornology
open scoped Real Interval

namespace IGBlueprint.PrintedIV.Sew

/-- The normalized Cauchy transform of `m` along the circle of radius `s`, seen through `q`. -/
def cau (q m : ℂ → ℂ) (s : ℝ) (u : ℂ) : ℂ :=
  (2 * π * I)⁻¹ * ∮ w in C(0, s), m w / (q w - u)

/-- A parametric interval integral of holomorphic functions is holomorphic. -/
theorem differentiableOn_param {k : ℂ → ℝ → ℂ} {W : Set ℂ} (hW : IsOpen W)
    (hk : ContinuousOn (fun p : ℂ × ℝ => k p.1 p.2) (W ×ˢ univ))
    (hd : ∀ θ, DifferentiableOn ℂ (fun z => k z θ) W) :
    DifferentiableOn ℂ (fun z => ∫ θ in (0:ℝ)..2 * π, k z θ) W := by
  intro z0 hz0
  obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 hW z0 hz0
  set ε := δ / 3 with hε
  have hε0 : 0 < ε := by positivity
  have hcl : closedBall z0 (2 * ε) ⊆ W :=
    (closedBall_subset_ball (by rw [hε]; linarith)).trans hb
  have hcont : ∀ z ∈ W, Continuous fun θ => k z θ := fun z hz =>
    hk.comp_continuous (continuous_const.prodMk continuous_id) fun θ => ⟨hz, mem_univ θ⟩
  obtain ⟨M, hM⟩ := ((isCompact_closedBall z0 (2 * ε)).prod
    (isCompact_uIcc (a := (0:ℝ)) (b := 2 * π))).exists_bound_of_continuousOn
    (hk.mono (prod_mono hcl (subset_univ _)))
  have hz0W : closedBall z0 ε ⊆ W := (closedBall_subset_closedBall (by linarith)).trans hcl
  have hdAt : ∀ θ, ∀ z ∈ ball z0 ε, HasDerivAt (fun z => k z θ) (deriv (fun z => k z θ) z) z :=
    fun θ z hz => ((hd θ).differentiableAt
      (hW.mem_nhds (hz0W (ball_subset_closedBall hz)))).hasDerivAt
  have hbound : ∀ θ ∈ [[(0:ℝ), 2 * π]], ∀ z ∈ ball z0 ε,
      ‖deriv (fun z => k z θ) z‖ ≤ M / ε := by
    intro θ hθ z hz
    have hsub : closedBall z ε ⊆ closedBall z0 (2 * ε) := by
      refine closedBall_subset_closedBall' ?_
      have := mem_ball.1 hz
      linarith
    refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hε0 ?_ fun w hw => ?_
    · exact DifferentiableOn.diffContOnCl
        (((hd θ).mono (hsub.trans hcl)).mono closure_ball_subset_closedBall)
    · exact hM (w, θ) ⟨hsub (sphere_subset_closedBall hw), hθ⟩
  have hseq : Tendsto (fun n : ℕ => z0 + (((1:ℝ) / (n + 1) : ℝ) : ℂ)) atTop (𝓝[≠] z0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
    · have h := (continuous_ofReal.tendsto 0).comp
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      simpa only [Function.comp_def, ofReal_zero, add_zero] using h.const_add z0
    · have h : (((1:ℝ) / (n + 1) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (by positivity)
      exact fun he => h (add_left_cancel (a := z0) (by rw [add_zero]; exact he))
  have hmeas : AEStronglyMeasurable (fun θ => deriv (fun z => k z θ) z0)
      (volume.restrict (Ι 0 (2 * π))) := by
    have hev : ∀ᶠ n : ℕ in atTop, z0 + (((1:ℝ) / (n + 1) : ℝ) : ℂ) ∈ W :=
      (hseq.mono_right nhdsWithin_le_nhds).eventually_mem (hW.mem_nhds hz0)
    obtain ⟨N, hN⟩ := eventually_atTop.1 hev
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun (n : ℕ) θ => slope (fun z => k z θ) z0
        (z0 + (((1:ℝ) / ((n + N : ℕ) + 1) : ℝ) : ℂ))) (fun n => ?_)
      (Eventually.of_forall fun θ => ?_)
    · have h1 := hcont _ (hN (n + N) (Nat.le_add_left _ _))
      have h2 := hcont z0 hz0
      simp only [slope_def_field]
      exact ((h1.sub h2).div_const _).aestronglyMeasurable
    · have h := (hdAt θ z0 (mem_ball_self hε0)).tendsto_slope
      exact (h.comp hseq).comp (tendsto_add_atTop_nat N)
  have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (𝕜 := ℂ) (μ := volume) (a := 0) (b := 2 * π) (x₀ := z0) (s := ball z0 ε)
    (F := k) (F' := fun z θ => deriv (fun z => k z θ) z) (bound := fun _ => M / ε)
    (ball_mem_nhds z0 hε0)
    (by
      filter_upwards [hW.mem_nhds hz0] with z hz
      exact (hcont z hz).aestronglyMeasurable)
    ((hcont z0 hz0).intervalIntegrable _ _)
    hmeas
    (Eventually.of_forall fun θ hθ z hz => hbound θ (uIoc_subset_uIcc hθ) z hz)
    intervalIntegrable_const
    (Eventually.of_forall fun θ _ z hz => hdAt θ z hz)
  exact key.2.differentiableAt.differentiableWithinAt

namespace Annular

variable {phi : ℂ → ℂ} {a b : ℝ} (A : Annular phi a b)
include A

/-! ## The kernel as a holomorphic function -/

theorem differentiableOn_kernel_right {z : ℂ} (hz : z ∈ ann a b) :
    DifferentiableOn ℂ (fun w => kernel phi z w) (ann a b) := by
  have hker := continuousOn_kernel (phi := phi) (isOpen_ann a b) A.hd A.hi
  have hc : ContinuousOn (fun w => kernel phi z w) (ann a b) :=
    hker.comp (continuousOn_const.prodMk continuousOn_id) fun w hw => ⟨hz, hw⟩
  refine ((Complex.differentiableOn_compl_singleton_and_continuousAt_iff
    ((isOpen_ann a b).mem_nhds hz)).1 ⟨?_, hc.continuousAt ((isOpen_ann a b).mem_nhds hz)⟩)
  intro w hw
  have hwz : w ≠ z := hw.2
  have h1 : phi w - phi z ≠ 0 := fun h => hwz (A.hi hw.1 hz (sub_eq_zero.1 h))
  have hdw : DifferentiableAt ℂ phi w := A.hd.differentiableAt ((isOpen_ann a b).mem_nhds hw.1)
  have hddw : DifferentiableAt ℂ (deriv phi) w :=
    ((A.hd.analyticOnNhd (isOpen_ann a b)).deriv w hw.1).differentiableAt
  have h2 : DifferentiableAt ℂ (fun w => deriv phi w / (phi w - phi z) - 1 / (w - z)) w :=
    (hddw.div (hdw.sub_const _) h1).sub
      ((differentiableAt_const _).div (differentiableAt_id.sub_const z) (sub_ne_zero.2 hwz))
  refine (h2.congr_of_eventuallyEq ?_).differentiableWithinAt
  filter_upwards [isOpen_ne.mem_nhds hwz] with v hv
  simp only [kernel, if_neg (show v ≠ z from hv)]

theorem differentiableOn_kernel_left {w : ℂ} (hw : w ∈ ann a b) :
    DifferentiableOn ℂ (fun z => kernel phi z w) (ann a b) := by
  have hker := continuousOn_kernel (phi := phi) (isOpen_ann a b) A.hd A.hi
  have hc : ContinuousOn (fun z => kernel phi z w) (ann a b) :=
    hker.comp (continuousOn_id.prodMk continuousOn_const) fun z hz => ⟨hz, hw⟩
  refine ((Complex.differentiableOn_compl_singleton_and_continuousAt_iff
    ((isOpen_ann a b).mem_nhds hw)).1 ⟨?_, hc.continuousAt ((isOpen_ann a b).mem_nhds hw)⟩)
  intro z hz
  have hzw : w ≠ z := fun h => hz.2 h.symm
  have h1 : phi w - phi z ≠ 0 := fun h => hzw (A.hi hw hz.1 (sub_eq_zero.1 h))
  have hdz : DifferentiableAt ℂ phi z := A.hd.differentiableAt ((isOpen_ann a b).mem_nhds hz.1)
  have h2 : DifferentiableAt ℂ (fun z => deriv phi w / (phi w - phi z) - 1 / (w - z)) z :=
    ((differentiableAt_const _).div (hdz.const_sub _) h1).sub
      ((differentiableAt_const _).div (differentiableAt_id.const_sub w) (sub_ne_zero.2 hzw))
  refine (h2.congr_of_eventuallyEq ?_).differentiableWithinAt
  filter_upwards [isOpen_ne.mem_nhds hzw.symm] with v hv
  simp only [kernel, if_neg (Ne.symm (show v ≠ w from hv))]

/-- The integral operator applied to continuous data on the circle is holomorphic near it. -/
theorem differentiableOn_sewIntegral {f0 : ℂ → ℂ} (hf : ContinuousOn f0 (sphere 0 1)) :
    DifferentiableOn ℂ (fun z => (2 * π * I)⁻¹ * ∮ w in C(0, 1), f0 w * kernel phi z w)
      (ann a b) := by
  have hS := A.sphere_subset A.ha A.hb
  have hmem : ∀ θ, circleMap 0 1 θ ∈ sphere (0:ℂ) 1 := fun θ =>
    circleMap_mem_sphere 0 zero_le_one θ
  have hfc : Continuous fun θ => f0 (circleMap 0 1 θ) :=
    hf.comp_continuous (continuous_circleMap 0 1) hmem
  have hdc : Continuous fun θ => deriv (circleMap 0 1) θ := by
    simp only [deriv_circleMap]
    exact (continuous_circleMap 0 1).mul continuous_const
  have h := differentiableOn_param (W := ann a b) (isOpen_ann a b)
    (k := fun z θ => deriv (circleMap 0 1) θ *
      (f0 (circleMap 0 1 θ) * kernel phi z (circleMap 0 1 θ)))
    (by
      refine ((hdc.comp continuous_snd).continuousOn).mul
        (((hfc.comp continuous_snd).continuousOn).mul ?_)
      refine (continuousOn_kernel (phi := phi) (isOpen_ann a b) A.hd A.hi).comp
        (continuousOn_fst.prodMk
          ((continuous_circleMap 0 1).comp continuous_snd).continuousOn) fun p hp => ?_
      exact ⟨hp.1, hS (hmem p.2)⟩)
    (fun θ => ((A.differentiableOn_kernel_left (hS (hmem θ))).const_mul _).const_mul _)
  exact (h.const_mul (2 * π * I)⁻¹).congr fun z _ => by
    simp only [circleIntegral, smul_eq_mul]

/-! ## Splitting by Cauchy integrals -/

section Split

variable {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ann a b))
  {r1 r2 : ℝ} (h0 : 0 < r1) (ha1 : a < r1) (h1 : r1 < 1) (h2 : 1 < r2) (hb2 : r2 < b)
include h0 ha1 h1 h2 hb2

theorem circle_annulus_eq {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ann a b)) {s t : ℝ}
    (hs : r1 ≤ s) (hst : s ≤ t) (ht : t ≤ r2) :
    (∮ w in C(0, t), g w) = ∮ w in C(0, s), g w := by
  have hsub : closedBall (0:ℂ) t \ ball 0 s ⊆ ann a b := by
    rintro w ⟨hw1, hw2⟩
    rw [mem_closedBall_zero_iff] at hw1
    rw [mem_ball_zero_iff, not_lt] at hw2
    exact ⟨ha1.trans_le (hs.trans hw2), hw1.trans_lt (ht.trans_lt hb2)⟩
  refine Complex.circleIntegral_eq_of_differentiable_on_annulus_off_countable
    (h0.trans_le hs) hst countable_empty (hg.continuousOn.mono hsub) fun w hw => ?_
  refine hg.differentiableAt ((isOpen_ann a b).mem_nhds (hsub ⟨?_, ?_⟩))
  · exact ball_subset_closedBall hw.1.1
  · exact fun h => hw.1.2 (ball_subset_closedBall h)

include hf

theorem split_disk {z : ℂ} (hz : z ∈ ann r1 r2) :
    f z = cau id f r2 z - cau id f r1 z := by
  have hzU : z ∈ ann a b := ⟨ha1.trans hz.1, hz.2.trans hb2⟩
  have hg : DifferentiableOn ℂ (dslope f z) (ann a b) :=
    (Complex.differentiableOn_dslope ((isOpen_ann a b).mem_nhds hzU)).2 hf
  have heq := A.circle_annulus_eq h0 ha1 h1 h2 hb2 hg le_rfl (h1.trans h2).le le_rfl
  have hsplit : ∀ s : ℝ, r1 ≤ s → s ≤ r2 → ‖z‖ ≠ s →
      (∮ w in C(0, s), dslope f z w)
        = (∮ w in C(0, s), f w / (w - z)) - f z * ∮ w in C(0, s), (w - z)⁻¹ := by
    intro s hs1 hs2 hzs
    have hs0 : 0 ≤ s := h0.le.trans hs1
    have hsU : sphere (0:ℂ) s ⊆ ann a b := by
      intro w hw
      have : ‖w‖ = s := mem_sphere_zero_iff_norm.1 hw
      exact ⟨this ▸ ha1.trans_le hs1, this ▸ hs2.trans_lt hb2⟩
    have hne : ∀ w ∈ sphere (0:ℂ) s, w ≠ z := fun w hw h =>
      hzs (h ▸ mem_sphere_zero_iff_norm.1 hw)
    have i1 : CircleIntegrable (fun w => f w / (w - z)) 0 s :=
      ((hf.continuousOn.mono hsU).div (continuousOn_id.sub continuousOn_const) fun w hw =>
        sub_ne_zero.2 (hne w hw)).circleIntegrable hs0
    have i2 : CircleIntegrable (fun w => f z * (w - z)⁻¹) 0 s :=
      (continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).inv₀ fun w hw =>
        sub_ne_zero.2 (hne w hw))).circleIntegrable hs0
    rw [← circleIntegral.integral_const_mul, ← circleIntegral.integral_sub i1 i2]
    refine circleIntegral.integral_congr hs0 fun w hw => ?_
    simp only [dslope_of_ne _ (hne w hw), slope_def_field]
    rw [sub_div, div_eq_mul_inv (f z)]
  rw [hsplit r2 (h1.trans h2).le le_rfl hz.2.ne, hsplit r1 le_rfl (h1.trans h2).le hz.1.ne']
    at heq
  have i2 : (∮ w in C(0, r2), (w - z)⁻¹) = 2 * π * I :=
    circleIntegral.integral_sub_inv_of_mem_ball (mem_ball_zero_iff.2 hz.2)
  have i1 : (∮ w in C(0, r1), (w - z)⁻¹) = 0 := by
    refine DiffContOnCl.circleIntegral_eq_zero h0.le (DifferentiableOn.diffContOnCl ?_)
    refine (differentiableOn_id.sub_const z).inv fun w hw => sub_ne_zero.2 fun h => ?_
    have h3 : w ∈ closedBall (0:ℂ) r1 := closure_ball_subset_closedBall hw
    rw [mem_closedBall_zero_iff] at h3
    have h4 : w = z := h
    exact absurd hz.1 (not_lt.2 (h4 ▸ h3))
  rw [i1, i2, mul_zero, sub_zero] at heq
  have h2pi : (2 * π * I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
  simp only [cau, id_eq]
  rw [← heq]
  field_simp
  ring

theorem split_curve {z : ℂ} (hz : z ∈ ann r1 r2) {s : ℝ} (hs1 : r1 ≤ s) (hs2 : s ≤ r2)
    (hzs : ‖z‖ ≠ s) :
    cau phi (fun w => f w * deriv phi w) s (phi z)
      = (2 * π * I)⁻¹ * (∮ w in C(0, 1), f w * kernel phi z w) + cau id f s z := by
  have hzU : z ∈ ann a b := ⟨ha1.trans hz.1, hz.2.trans hb2⟩
  have hs0 : 0 ≤ s := h0.le.trans hs1
  have hsU : sphere (0:ℂ) s ⊆ ann a b := by
    intro w hw
    have : ‖w‖ = s := mem_sphere_zero_iff_norm.1 hw
    exact ⟨this ▸ ha1.trans_le hs1, this ▸ hs2.trans_lt hb2⟩
  have hne : ∀ w ∈ sphere (0:ℂ) s, w ≠ z := fun w hw h =>
    hzs (h ▸ mem_sphere_zero_iff_norm.1 hw)
  have hg : DifferentiableOn ℂ (fun w => f w * kernel phi z w) (ann a b) :=
    hf.mul (A.differentiableOn_kernel_right hzU)
  have h1s : (∮ w in C(0, 1), f w * kernel phi z w) = ∮ w in C(0, s), f w * kernel phi z w := by
    rcases le_total s 1 with h | h
    · exact A.circle_annulus_eq h0 ha1 h1 h2 hb2 hg hs1 h h2.le
    · exact (A.circle_annulus_eq h0 ha1 h1 h2 hb2 hg h1.le h hs2).symm
  have i1 : CircleIntegrable (fun w => f w * kernel phi z w) 0 s :=
    (hg.continuousOn.mono hsU).circleIntegrable hs0
  have i2 : CircleIntegrable (fun w => f w / (w - z)) 0 s :=
    ((hf.continuousOn.mono hsU).div (continuousOn_id.sub continuousOn_const) fun w hw =>
      sub_ne_zero.2 (hne w hw)).circleIntegrable hs0
  simp only [cau, id_eq]
  rw [h1s, ← mul_add, ← circleIntegral.integral_add i1 i2]
  congr 1
  refine circleIntegral.integral_congr hs0 fun w hw => ?_
  simp only [kernel, if_neg (hne w hw)]
  ring

end Split

/-! ## The two sides -/

theorem isOpen_side (k : ℂ) : IsOpen {u | u ∉ curve phi ∧ wind phi u = k} := by
  refine isOpen_iff_mem_nhds.2 fun u hu => ?_
  have hO : IsOpen (curve phi)ᶜ := A.isCompact_curve.isClosed.isOpen_compl
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hO u hu.1
  refine mem_of_superset (ball_mem_nhds u hε) fun v hv => ⟨hb hv, ?_⟩
  rw [A.wind_const isOpen_ball (convex_ball u ε).isPreconnected hb hv (mem_ball_self hε)]
  exact hu.2

theorem closure_side (k : ℂ) : closure {u | u ∉ curve phi ∧ wind phi u = k}
    ⊆ {u | u ∉ curve phi ∧ wind phi u = k} ∪ curve phi := by
  intro p hp
  by_cases hc : p ∈ curve phi
  · exact Or.inr hc
  refine Or.inl ⟨hc, ?_⟩
  have h1 := (A.hasDerivAt_wind hc).continuousAt
  have h2 : (𝓝[{u | u ∉ curve phi ∧ wind phi u = k}] p).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.1 hp
  haveI := h2
  have h3 : Tendsto (wind phi) (𝓝[{u | u ∉ curve phi ∧ wind phi u = k}] p) (𝓝 k) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with v hv
    exact hv.2.symm
  exact tendsto_nhds_unique (h1.mono_left nhdsWithin_le_nhds) h3

theorem frontier_side (k : ℂ) :
    frontier {u | u ∉ curve phi ∧ wind phi u = k} ⊆ curve phi := by
  intro p hp
  rw [(A.isOpen_side k).frontier_eq] at hp
  rcases A.closure_side k hp.1 with h | h
  · exact absurd h hp.2
  · exact h

/-- Each side is connected. -/
theorem isPreconnected_side (hor : (inside phi).Nonempty) {r1 r2 : ℝ} (h0 : 0 ≤ r1)
    (ha1 : a ≤ r1) (h1 : r1 < 1) (h2 : 1 < r2) (hb2 : r2 ≤ b) :
    IsPreconnected {u | u ∉ curve phi ∧ wind phi u = 1} ∧
      IsPreconnected {u | u ∉ curve phi ∧ wind phi u = 0} := by
  obtain ⟨hin, hout, -⟩ := A.sides hor
  have hsub1 : ann r1 1 ⊆ ann a b := fun w hw => ⟨ha1.trans_lt hw.1, hw.2.trans A.hb⟩
  have hsub2 : ann 1 r2 ⊆ ann a b := fun w hw => ⟨A.ha.trans hw.1, hw.2.trans_le hb2⟩
  have hin' : ∀ w ∈ ann r1 1, phi w ∉ curve phi ∧ wind phi (phi w) = 1 := fun w hw =>
    (mem_inside_iff phi _).1 (hin w (ha1.trans_lt hw.1) (norm_nonneg w) hw.2)
  have hout' : ∀ w ∈ ann 1 r2, phi w ∉ curve phi ∧ wind phi (phi w) = 0 := fun w hw =>
    hout w hw.1 (hw.2.trans_le hb2)
  have hA1 : IsPreconnected (phi '' ann r1 1) :=
    (isPreconnected_ann h0).image _ (A.continuousOn.mono hsub1)
  have hA2 : IsPreconnected (phi '' ann 1 r2) :=
    (isPreconnected_ann zero_le_one).image _ (A.continuousOn.mono hsub2)
  have hO : IsOpen (curve phi)ᶜ := A.isCompact_curve.isClosed.isOpen_compl
  have main : ∀ (k : ℂ) (S : Set ℂ) (s0 : ℂ), IsPreconnected S → s0 ∈ S →
      (∀ u, u ∉ curve phi → wind phi u = k → S ⊆ connectedComponentIn (curve phi)ᶜ u) →
      IsPreconnected {u | u ∉ curve phi ∧ wind phi u = k} := by
    intro k S s0 hS hs0 h
    refine isPreconnected_of_forall_pair fun x hx y hy => ?_
    have hcomp : ∀ u, u ∉ curve phi → wind phi u = k →
        connectedComponentIn (curve phi)ᶜ u ⊆ {u | u ∉ curve phi ∧ wind phi u = k} := by
      intro u hu huk v hv
      refine ⟨connectedComponentIn_subset _ _ hv, ?_⟩
      rw [A.wind_const (hO.connectedComponentIn) isPreconnected_connectedComponentIn
        (connectedComponentIn_subset _ _) hv (mem_connectedComponentIn hu)]
      exact huk
    refine ⟨connectedComponentIn (curve phi)ᶜ x ∪ connectedComponentIn (curve phi)ᶜ y,
      union_subset (hcomp x hx.1 hx.2) (hcomp y hy.1 hy.2),
      Or.inl (mem_connectedComponentIn hx.1), Or.inr (mem_connectedComponentIn hy.1), ?_⟩
    exact IsPreconnected.union s0 (h x hx.1 hx.2 hs0) (h y hy.1 hy.2 hs0)
      isPreconnected_connectedComponentIn isPreconnected_connectedComponentIn
  have hm1 : ((((r1 + 1) / 2 : ℝ)) : ℂ) ∈ ann r1 1 := by
    have h : ‖((((r1 + 1) / 2 : ℝ)) : ℂ)‖ = (r1 + 1) / 2 := by
      rw [norm_real, Real.norm_of_nonneg (by linarith)]
    exact ⟨h.symm ▸ (by linarith), h.symm ▸ (by linarith)⟩
  have hm2 : ((((1 + r2) / 2 : ℝ)) : ℂ) ∈ ann 1 r2 := by
    have h : ‖((((1 + r2) / 2 : ℝ)) : ℂ)‖ = (1 + r2) / 2 := by
      rw [norm_real, Real.norm_of_nonneg (by linarith)]
    exact ⟨h.symm ▸ (by linarith), h.symm ▸ (by linarith)⟩
  refine ⟨main 1 _ _ hA1 (mem_image_of_mem phi hm1) fun u hu hw => ?_,
    main 0 _ _ hA2 (mem_image_of_mem phi hm2) fun u hu hw => ?_⟩
  · rcases A.two_sides h0 ha1 h1 h2 hb2 hu with h | h
    · exact h
    · have h3 := A.wind_const (hO.connectedComponentIn) isPreconnected_connectedComponentIn
        (connectedComponentIn_subset _ _) (h (mem_image_of_mem phi hm2))
        (mem_connectedComponentIn hu)
      rw [(hout' _ hm2).2, hw] at h3
      exact absurd h3.symm one_ne_zero
  · rcases A.two_sides h0 ha1 h1 h2 hb2 hu with h | h
    · have h3 := A.wind_const (hO.connectedComponentIn) isPreconnected_connectedComponentIn
        (connectedComponentIn_subset _ _) (h (mem_image_of_mem phi hm1))
        (mem_connectedComponentIn hu)
      rw [(hin' _ hm1).2, hw] at h3
      exact absurd h3 one_ne_zero
    · exact h

end Annular

end IGBlueprint.PrintedIV.Sew
