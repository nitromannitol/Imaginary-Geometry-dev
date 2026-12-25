import QuantumZipper.Proofs.Thm12.CharFun
import MoT.LevBasic

/-!
# 1.A5: distinct minima

Almost surely the minima of a Brownian motion over two disjoint closed intervals are different. Route: with
`b < c` the ends of the intervals that face each other, the increment from `b` to `c` is independent of
both "first minimum minus value at `b`" and "second minimum minus value at `c`", and it has no atoms.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace MoT.Pf.S01_A5

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The minimum of a continuous function on an interval is the infimum along a dense sequence of it. -/
lemma sInf_image_Icc_eq_iInf {α β : ℝ≥0} [Nonempty (Icc α β)] {f : ℝ≥0 → ℝ} (hf : Continuous f) :
    sInf (f '' Icc α β) = ⨅ n, f (TopologicalSpace.denseSeq (Icc α β) n).1 := by
  have hmem : ∀ n, f (TopologicalSpace.denseSeq (Icc α β) n).1 ∈ f '' Icc α β := fun n =>
    mem_image_of_mem f (TopologicalSpace.denseSeq (Icc α β) n).2
  have hbdd : BddBelow (f '' Icc α β) := (isCompact_Icc.image hf).bddBelow
  have hne : (f '' Icc α β).Nonempty := ⟨_, hmem 0⟩
  have hb : BddBelow (range fun n => f (TopologicalSpace.denseSeq (Icc α β) n).1) :=
    hbdd.mono (range_subset_iff.2 hmem)
  refine le_antisymm (le_ciInf fun n => csInf_le hbdd (hmem n)) (le_csInf hne ?_)
  rintro _ ⟨x, hx, rfl⟩
  exact (TopologicalSpace.denseRange_denseSeq (Icc α β)).induction_on
    (p := fun y : Icc α β => (⨅ n, f (TopologicalSpace.denseSeq (Icc α β) n).1) ≤ f y.1) ⟨x, hx⟩
    (isClosed_le continuous_const (hf.comp continuous_subtype_val)) (fun n => ciInf_le hb n)

/-- The core: a pre-Brownian process with continuous paths. -/
lemma ae_ne_min {w : ℝ≥0 → Ω → ℝ} (hw : IsPreBrownianReal w P) (hwm : ∀ t, Measurable (w t))
    (hwc : ∀ ω, Continuous (w · ω)) {α β γ δ : ℝ≥0} (hαβ : α ≤ β) (hβγ : β < γ) (hγδ : γ ≤ δ) :
    ∀ᵐ ω ∂P, sInf ((fun t => w t ω) '' Icc α β) ≠ sInf ((fun t => w t ω) '' Icc γ δ) := by
  have : IsProbabilityMeasure P := hw.isGaussianProcess.isProbabilityMeasure
  obtain ⟨g, hg⟩ : ∃ g, γ = β + g := ⟨γ - β, (add_tsub_cancel_of_le hβγ.le).symm⟩
  obtain ⟨h, hh⟩ : ∃ h, δ = γ + h := ⟨δ - γ, (add_tsub_cancel_of_le hγδ).symm⟩
  have hg0 : g ≠ 0 := by
    rintro rfl
    rw [add_zero] at hg
    exact hβγ.ne' hg
  have : Nonempty (Icc α β) := ⟨⟨α, le_rfl, hαβ⟩⟩
  have : Nonempty (Icc (0 : ℝ≥0) h) := ⟨⟨0, le_rfl, zero_le⟩⟩
  -- the motion after `β`, and after `γ`
  set W : ℝ≥0 → Ω → ℝ := fun t ω => w (β + t) ω - w β ω with hW
  have hWm : ∀ t, Measurable (W t) := fun t => (hwm _).sub (hwm _)
  have hWb : IsPreBrownianReal W P := hw.shift β
  set D := TopologicalSpace.denseSeq (Icc α β) with hD
  set E := TopologicalSpace.denseSeq (Icc (0 : ℝ≥0) h) with hE
  obtain ⟨F, hF⟩ : ∃ F : (Iic β → ℝ) → ℝ, F = fun p => (⨅ n, p ⟨(D n).1, (mem_Iic.2 (D n).2.2)⟩) - p ⟨β, self_mem_Iic⟩ := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : (ℝ≥0 → ℝ) → ℝ, G = fun v => ⨅ n, v (E n).1 := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H : (ℝ≥0 → ℝ) → ℝ, H = fun v => ⨅ n, (v (g + (E n).1) - v g) := ⟨_, rfl⟩
  have hFm : Measurable F := by
    rw [hF]
    have h1 : Measurable fun p : Iic β → ℝ => ⨅ n, p ⟨(D n).1, mem_Iic.2 (D n).2.2⟩ :=
      Measurable.iInf fun n => measurable_pi_apply (⟨(D n).1, mem_Iic.2 (D n).2.2⟩ : Iic β)
    exact h1.sub (measurable_pi_apply (⟨β, self_mem_Iic⟩ : Iic β))
  have hGm : Measurable G := by
    rw [hG]
    exact Measurable.iInf fun n => measurable_pi_apply (E n).1
  have hHm : Measurable H := by
    rw [hH]
    exact Measurable.iInf fun n => (measurable_pi_apply (g + (E n).1)).sub (measurable_pi_apply g)
  set X : Ω → ℝ := fun ω => F (fun t : Iic β => w t ω) with hX
  set Δ : Ω → ℝ := W g with hΔ
  set N : Ω → ℝ := fun ω => H (fun t => W t ω) with hN
  have hXm : Measurable X := hFm.comp (measurable_pi_iff.2 fun t => hwm _)
  have hΔm : Measurable Δ := hWm g
  have hNm : Measurable N := hHm.comp (measurable_pi_iff.2 fun t => hWm t)
  have hind1 : IndepFun X (fun ω => (Δ ω, N ω)) P :=
    ((hw.indepFun_shift β).comp ((measurable_pi_apply g).prodMk hHm) hFm).symm
  have hind2 : IndepFun Δ N P := by
    have h1 := (hWb.indepFun_shift g).comp hGm (measurable_pi_apply (⟨g, self_mem_Iic⟩ : Iic g))
    have e : N = G ∘ fun ω t => W (g + t) ω - W g ω := by
      funext ω
      simp only [hN, hG, hH, Function.comp]
    rw [e]
    exact h1.symm
  have hmap : P.map (fun ω => (X ω, (Δ ω, N ω))) = (P.map X).prod ((P.map Δ).prod (P.map N)) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hXm.aemeasurable
        (hΔm.prodMk hNm).aemeasurable).1 hind1,
      (indepFun_iff_map_prod_eq_prod_map_map hΔm.aemeasurable hNm.aemeasurable).1 hind2]
  have : IsProbabilityMeasure (P.map N) := (Measure.isProbabilityMeasure_map_iff hNm.aemeasurable).2 ‹IsProbabilityMeasure P›
  have hΔlaw : P.map Δ = gaussianReal 0 g := (hWb.hasLaw_eval g).map_eq
  have : NullSingletonClass (gaussianReal 0 g) := nullSingletonClass_gaussianReal hg0
  have h0 : ∀ x : ℝ, ((P.map Δ).prod (P.map N)) {q | q.1 + q.2 = x} = 0 := by
    intro x
    have hm : MeasurableSet {q : ℝ × ℝ | q.1 + q.2 = x} := measurableSet_eq_fun (by fun_prop) measurable_const
    rw [Measure.prod_apply_symm hm]
    refine lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun n => ?_)
    show (P.map Δ) ((fun d => (d, n)) ⁻¹' {q : ℝ × ℝ | q.1 + q.2 = x}) = 0
    have : (fun d => (d, n)) ⁻¹' {q : ℝ × ℝ | q.1 + q.2 = x} = {x - n} := by
      ext d
      simp [eq_sub_iff_add_eq]
    rw [this, hΔlaw, measure_singleton]
  have hS : MeasurableSet {p : ℝ × ℝ × ℝ | p.2.1 + p.2.2 = p.1} :=
    measurableSet_eq_fun (measurable_snd.fst.add measurable_snd.snd) measurable_fst
  have hz : P.map (fun ω => (X ω, (Δ ω, N ω))) {p | p.2.1 + p.2.2 = p.1} = 0 := by
    rw [hmap, Measure.prod_apply hS]
    refine lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun x => ?_)
    exact h0 x
  rw [Measure.map_apply (hXm.prodMk (hΔm.prodMk hNm)) hS] at hz
  refine ae_iff.2 (measure_mono_null (fun ω hω => ?_) hz)
  have heq : sInf ((fun t => w t ω) '' Icc α β) = sInf ((fun t => w t ω) '' Icc γ δ) := not_not.1 hω
  have h1 : sInf ((fun t => w t ω) '' Icc α β) = X ω + w β ω := by
    simp only [hX, hF, sub_add_cancel]
    exact sInf_image_Icc_eq_iInf (hwc ω)
  have h2 : sInf ((fun t => w t ω) '' Icc γ δ) = w β ω + (Δ ω + N ω) := by
    have himg : (fun t => w t ω) '' Icc γ δ = (fun s => w (γ + s) ω) '' Icc 0 h := by
      rw [hh, show Icc γ (γ + h) = (γ + ·) '' Icc 0 h by rw [image_const_add_Icc, add_zero], image_image]
    have hc : Continuous fun s => w (γ + s) ω := (hwc ω).comp (continuous_const.add continuous_id)
    have hbdd : BddBelow (range fun n => w (γ + (E n).1) ω) :=
      ((isCompact_Icc.image hc).bddBelow (α := ℝ)).mono
        (range_subset_iff.2 fun n => mem_image_of_mem _ (E n).2)
    rw [himg, sInf_image_Icc_eq_iInf hc]
    have : N ω = (⨅ n, w (γ + (E n).1) ω) - w γ ω := by
      have e : ∀ n, W (g + (E n).1) ω - W g ω = w (γ + (E n).1) ω + -w γ ω := by
        intro n
        simp only [hW, hg, add_assoc]
        ring
      simp only [hN, hH]
      simp only [e, sub_eq_add_neg]
      exact (ciInf_add hbdd (-w γ ω)).symm
    rw [this]
    simp only [hΔ, hW, ← hg]
    ring
  show Δ ω + N ω = X ω
  linarith

/-- 1.A5 for one real Brownian motion. -/
theorem min_ne_of_disjoint_real {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) {a b c d : ℝ≥0} (hab : a ≤ b) (hbc : b < c) (hcd : c ≤ d) :
    ∀ᵐ ω ∂P, sInf ((fun t => B t ω) '' Icc a b) ≠ sInf ((fun t => B t ω) '' Icc c d) := by
  obtain ⟨w, hwm, hwc, hwe⟩ := QuantumZipper.CharFun.exists_good_version hB
  have hw : IsPreBrownianReal w P :=
    hB.toIsPreBrownianReal.congr fun t => hwe.mono fun ω h => (h t).symm
  filter_upwards [hwe, ae_ne_min hw hwm hwc hab hbc hcd] with ω h1 h2
  have h : (fun t => w t ω) = fun t => B t ω := funext h1
  rwa [h] at h2

/-! ### The two-sided planar motion -/

/-- A real process indexed by the line with the covariance of two-sided Brownian motion of variance rate `σ²`. -/
lemma ae_ne_min_twoSided {σ : ℝ} (hσ : 0 < σ) {X : ℝ → Ω → ℝ} (hg : IsGaussianProcess X P)
    (hm : ∀ t, ∫ ω, X t ω ∂P = 0)
    (hcov : ∀ s t, cov[X s, X t; P] = σ ^ 2 * MoT.Lev.bmCov s t)
    (hcont : ∀ᵐ ω ∂P, Continuous fun t => X t ω)
    {a b c d : ℝ} (hab : a ≤ b) (hbc : b < c) (hcd : c ≤ d) :
    ∀ᵐ ω ∂P, sInf ((fun t => X t ω) '' Icc a b) ≠ sInf ((fun t => X t ω) '' Icc c d) := by
  have : IsProbabilityMeasure P := hg.isProbabilityMeasure
  have hL2 : ∀ t, MemLp (X t) 2 P := fun t => (hg.hasGaussianLaw_eval t).memLp_two
  have hint : ∀ t, Integrable (X t) P := fun t => (hL2 t).integrable one_le_two
  -- the standard motion after `a`
  set W : ℝ≥0 → Ω → ℝ := fun t ω => σ⁻¹ * (X (a + t) ω - X a ω) with hW
  have hWg : IsGaussianProcess W P := by
    refine hg.of_isGaussianProcess fun t => ?_
    classical
    refine ⟨{a + (t : ℝ), a}, σ⁻¹ • (ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : ({a + (t : ℝ), a} : Finset ℝ) => ℝ) ⟨a + (t : ℝ), by simp⟩ -
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ({a + (t : ℝ), a} : Finset ℝ) => ℝ) ⟨a, by simp⟩), fun ω => ?_⟩
    simp [hW]
  have hWm : ∀ t, ∫ ω, W t ω ∂P = 0 := fun t => by
    simp only [hW]
    rw [integral_const_mul, integral_sub (hint _) (hint _), hm, hm, sub_zero, mul_zero]
  have hWc : ∀ s t : ℝ≥0, s ≤ t → cov[W s, W t; P] = s := by
    intro s t hst
    have e : ∀ r : ℝ≥0, W r = fun ω => σ⁻¹ * (X (a + r) - X a) ω := fun r => rfl
    rw [e, e, covariance_const_mul_left, covariance_const_mul_right,
      covariance_sub_left (hL2 _) (hL2 _) ((hL2 _).sub (hL2 _)),
      covariance_sub_right (hL2 _) (hL2 _) (hL2 _), covariance_sub_right (hL2 _) (hL2 _) (hL2 _),
      hcov, hcov, hcov, hcov]
    have key : MoT.Lev.bmCov (a + s) (a + t) - MoT.Lev.bmCov (a + s) a -
        (MoT.Lev.bmCov a (a + t) - MoT.Lev.bmCov a a) = s := by
      have h1 : (s : ℝ) ≤ t := hst
      have e1 : a + (t : ℝ) - (a + s) = t - s := by ring
      have e2 : a - (a + (s : ℝ)) = -s := by ring
      have e3 : a + (t : ℝ) - a = t := by ring
      simp only [MoT.Lev.bmCov, e1, e2, e3, sub_self, abs_zero, abs_neg,
        abs_of_nonneg (sub_nonneg.2 h1), NNReal.abs_eq]
      ring
    have hσ0 : σ ≠ 0 := hσ.ne'
    field_simp
    linear_combination key
  have hWB : IsBrownianReal W P :=
    { toIsPreBrownianReal := hWg.isPreBrownianReal_of_covariance hWm hWc
      cont := hcont.mono fun ω h => by
        simp only [hW]
        exact continuous_const.mul ((h.comp (continuous_const.add NNReal.continuous_coe)).sub continuous_const) }
  have htn : ∀ x y : ℝ, x ≤ y → (x - a).toNNReal ≤ (y - a).toNNReal := fun x y h =>
    Real.toNNReal_le_toNNReal (by linarith)
  have hbc' : (b - a).toNNReal < (c - a).toNNReal :=
    (Real.toNNReal_lt_toNNReal_iff (by linarith)).2 (by linarith)
  filter_upwards [hcont, min_ne_of_disjoint_real hWB (htn a b hab) hbc' (htn c d hcd)] with ω hc h
  -- the minima of `X` are the same affine image of the minima of `W`
  have key : ∀ x y : ℝ, a ≤ x → x ≤ y → sInf ((fun t => X t ω) '' Icc x y) =
      X a ω + σ * sInf ((fun t => W t ω) '' Icc (x - a).toNNReal (y - a).toNNReal) := by
    intro x y hax hxy
    set e : ℝ ≃o ℝ := (OrderIso.mulLeft₀ σ hσ).trans (OrderIso.addLeft (X a ω)) with he
    have hWω : Continuous fun t => W t ω := by
      simp only [hW]
      exact continuous_const.mul ((hc.comp (continuous_const.add NNReal.continuous_coe)).sub continuous_const)
    have hne : ((fun t => W t ω) '' Icc (x - a).toNNReal (y - a).toNNReal).Nonempty :=
      (nonempty_Icc.2 (htn x y hxy)).image _
    have hbdd := (isCompact_Icc (a := (x - a).toNNReal) (b := (y - a).toNNReal)).image hWω
    have himg : (fun t => X t ω) '' Icc x y =
        e '' ((fun t => W t ω) '' Icc (x - a).toNNReal (y - a).toNNReal) := by
      have hev : ∀ t : ℝ≥0, e (W t ω) = X (a + t) ω := fun t => by
        simp only [he, hW, OrderIso.trans_apply, OrderIso.mulLeft₀_apply, OrderIso.addLeft_apply]
        rw [mul_inv_cancel_left₀ hσ.ne']
        ring
      rw [image_image]
      simp only [hev]
      ext v
      constructor
      · rintro ⟨t, ht, rfl⟩
        have h0 : 0 ≤ t - a := by linarith [ht.1]
        refine ⟨(t - a).toNNReal, ⟨htn x t ht.1, htn t y ht.2⟩, ?_⟩
        simp only [Real.coe_toNNReal _ h0, add_sub_cancel]
      · rintro ⟨r, hr, rfl⟩
        have h1 := NNReal.coe_le_coe.2 hr.1
        have h2 := NNReal.coe_le_coe.2 hr.2
        rw [Real.coe_toNNReal _ (by linarith)] at h1 h2
        exact ⟨a + r, ⟨by linarith, by linarith⟩, rfl⟩
    rw [himg, ← e.map_csInf' hne hbdd.bddBelow]
    rfl
  rw [key a b le_rfl hab, key c d (hab.trans hbc.le) hcd]
  intro heq
  exact h (mul_left_cancel₀ hσ.ne' (add_left_cancel heq))

/-- **1.A5.** Almost surely the minima of a coordinate over any two disjoint closed rational intervals of the line are
different (`b < c` orders the two intervals). -/
theorem min_ne_of_disjoint {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {σ ρ : ℝ} (hσ : 0 < σ)
    {Z : ℝ → Ω → ℝ × ℝ} (hZ : MoT.Lev.IsPlanarBM2 σ ρ Z P) :
    ∀ᵐ ω ∂P, ∀ a b c d : ℚ, a ≤ b → b < c → c ≤ d →
      sInf ((fun t => (Z t ω).1) '' Icc (a : ℝ) b) ≠ sInf ((fun t => (Z t ω).1) '' Icc (c : ℝ) d) ∧
      sInf ((fun t => (Z t ω).2) '' Icc (a : ℝ) b) ≠ sInf ((fun t => (Z t ω).2) '' Icc (c : ℝ) d) := by
  have h1 : IsGaussianProcess (fun t ω => (Z t ω).1) P := by
    refine hZ.gauss.of_isGaussianProcess fun t => ⟨{t},
      (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.proj (R := ℝ) ⟨t, by simp⟩), fun ω => rfl⟩
  have h2 : IsGaussianProcess (fun t ω => (Z t ω).2) P := by
    refine hZ.gauss.of_isGaussianProcess fun t => ⟨{t},
      (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.proj (R := ℝ) ⟨t, by simp⟩), fun ω => rfl⟩
  have c1 : ∀ᵐ ω ∂P, Continuous fun t => (Z t ω).1 := hZ.cont.mono fun ω h => continuous_fst.comp h
  have c2 : ∀ᵐ ω ∂P, Continuous fun t => (Z t ω).2 := hZ.cont.mono fun ω h => continuous_snd.comp h
  simp only [ae_all_iff, eventually_imp_distrib_left]
  intro a b c d hab hbc hcd
  have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
  have hbc' : (b : ℝ) < c := by exact_mod_cast hbc
  have hcd' : (c : ℝ) ≤ d := by exact_mod_cast hcd
  exact (ae_ne_min_twoSided hσ h1 hZ.mean₁ hZ.cov₁₁ c1 hab' hbc' hcd').and
    (ae_ne_min_twoSided hσ h2 hZ.mean₂ hZ.cov₂₂ c2 hab' hbc' hcd')

/-- Two local minima with different times, one left of the other, have rational intervals around them on which they are
the minima. -/
lemma exists_interval_of_isLocalMin {f : ℝ → ℝ} {s : ℝ} (hs : IsLocalMin f s) {l r : ℝ} (hl : l < s) (hr : s < r) :
    ∃ a b : ℚ, l < a ∧ (a : ℝ) < s ∧ s < b ∧ (b : ℝ) < r ∧ sInf (f '' Icc (a : ℝ) b) = f s := by
  obtain ⟨l', r', ⟨hl', hr'⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1 hs
  obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (max_lt hl hl')
  obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (lt_min hr hr')
  refine ⟨a, b, (le_max_left _ _).trans_lt ha1, ha2, hb1, hb2.trans_le (min_le_left _ _), ?_⟩
  refine IsLeast.csInf_eq ⟨mem_image_of_mem f ⟨ha2.le, hb1.le⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact hsub ⟨((le_max_right _ _).trans_lt ha1).trans_le hx.1, hx.2.trans_lt (hb2.trans_le (min_le_right _ _))⟩

lemma localMin_ne_of_intervals {f : ℝ → ℝ}
    (h : ∀ a b c d : ℚ, a ≤ b → b < c → c ≤ d → sInf (f '' Icc (a : ℝ) b) ≠ sInf (f '' Icc (c : ℝ) d))
    {s t : ℝ} (hst : s ≠ t) (hs : IsLocalMin f s) (ht : IsLocalMin f t) : f s ≠ f t := by
  wlog hlt : s < t generalizing s t
  · exact (this hst.symm ht hs (lt_of_le_of_ne (not_lt.1 hlt) hst.symm)).symm
  obtain ⟨m, hm1, hm2⟩ := exists_between hlt
  obtain ⟨a, b, -, ha, hb, hbm, e1⟩ := exists_interval_of_isLocalMin hs (sub_one_lt s) hm1
  obtain ⟨c, d, hmc, hc, hd, -, e2⟩ := exists_interval_of_isLocalMin ht hm2 (lt_add_one t)
  rw [← e1, ← e2]
  exact h a b c d (by exact_mod_cast (ha.trans hb).le) (by exact_mod_cast hbm.trans hmc)
    (by exact_mod_cast (hc.trans hd).le)

/-- Almost surely two different local minimum times of a coordinate have different values. -/
theorem localMin_values_ne {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {σ ρ : ℝ} (hσ : 0 < σ)
    {Z : ℝ → Ω → ℝ × ℝ} (hZ : MoT.Lev.IsPlanarBM2 σ ρ Z P) :
    ∀ᵐ ω ∂P, ∀ s t : ℝ, s ≠ t →
      (IsLocalMin (fun u => (Z u ω).1) s → IsLocalMin (fun u => (Z u ω).1) t → (Z s ω).1 ≠ (Z t ω).1) ∧
      (IsLocalMin (fun u => (Z u ω).2) s → IsLocalMin (fun u => (Z u ω).2) t → (Z s ω).2 ≠ (Z t ω).2) := by
  filter_upwards [min_ne_of_disjoint hσ hZ] with ω h s t hst
  exact ⟨localMin_ne_of_intervals (fun a b c d h1 h2 h3 => (h a b c d h1 h2 h3).1) hst,
    localMin_ne_of_intervals (fun a b c d h1 h2 h3 => (h a b c d h1 h2 h3).2) hst⟩

end MoT.Pf.S01_A5
