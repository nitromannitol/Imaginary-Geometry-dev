import IGBlueprint.Lib.PrintedRayNamed
import IGBlueprint.Lib.PrintedRayNamedAux
import IGBlueprint.Lib.N29_1V
/-!
# IG IV: two rays with a common arc, with the integer named

The difference of the means of two rays near a common arc is `period` times the difference of the two lifted
logarithms of the arc point minus the start of the arc, divided by `2π`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped Real NNReal

namespace IGBlueprint.PrintedP5
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N24_3Fin IGBlueprint.Lib.N29_1
open IGBlueprint.Lib.N21_3 (puncDisc)

/-- The exponential of the logarithm at the tip is the tip. -/
theorem exp_tipLog_to {e : PlaneRay} {T s : ℝ} (hg : e.geometricTo T) (hs : s ≤ T) (hne : e.η s ≠ 0) :
    Complex.exp (e.tipLog s) = e.η s := by
  have hat : e.atTip s := (hg.2.2.2 s hs).2.1
  have hcis : cis (e.w s) = cis (-e.U s) := by
    have h := cis_inward_W e s 0
    rw [NNReal.coe_zero, add_zero] at h
    have h0 : (e.inward s).W 0 = e.w s := by
      show e.w s - (e.U (s + ((0 : ℝ≥0) : ℝ)) - e.U s) = e.w s
      rw [NNReal.coe_zero, add_zero, sub_self, sub_zero]
    rwa [h0] at h
  have hfp : e.inv s (pt (cis (-e.U s))) = pt (e.η s) := by
    rw [← hcis]
    exact hat.2
  have hp : cis (-e.U s) ∈ closure D := IGBlueprint.Lib.RadSew.mem_closure_D_cis _
  have h := (bdLog_props hat.1 (mem_insert _ _) hp hne hfp).2.1
  have hb : Complex.exp (drvLog e s) = (Real.exp (-s) : ℂ) * cis (-e.U s) * e.η s := by
    show Complex.exp (bdLog s (e.inv s) (cis (-e.U s))) = _
    rw [h]
    show (Real.exp (-s) : ℂ) * cis (-e.U s) * value (e.inv s (pt (cis (-e.U s)))) = _
    rw [hfp]
    rfl
  have h1 : Complex.exp (s : ℂ) * (Real.exp (-s) : ℂ) = 1 := by
    rw [← Complex.ofReal_exp, ← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
      Complex.ofReal_one]
  have h2 : cis (-e.U s) * Complex.exp ((e.U s : ℂ) * I) = 1 := by
    unfold cis
    rw [← Complex.exp_add, Complex.ofReal_neg, neg_mul, neg_add_cancel, Complex.exp_zero]
  rw [tipLog_eq_drvLog, Complex.exp_add, Complex.exp_add, hb]
  linear_combination (cis (-e.U s) * Complex.exp ((e.U s : ℂ) * I) * e.η s) * h1 + e.η s * h2

/-- **S6a with the integer named.** -/
theorem two_rays_named (hN : RaySidesNamedStmt) (k : ℝ) (hk : 0 < k)
    (arc : ℝ → ℂ) (hc : ContinuousOn arc (Icc 0 1)) (hi : InjOn arc (Icc 0 1))
    (τ₀ : ℝ) (hτ : τ₀ ∈ Ioo (0 : ℝ) 1) (ρ : ℝ) (hρ : 0 < ρ)
    (h0 : arc 0 ∉ Metric.closedBall (arc τ₀) ρ) (h1 : arc 1 ∉ Metric.closedBall (arc τ₀) ρ)
    (e₁ e₂ : PlaneRay) (T₁ T₂ : ℝ) (q₁ q₂ : ℂ)
    (he₁ : ArcRay e₁ T₁ q₁ arc (arc τ₀) ρ) (he₂ : ArcRay e₂ T₂ q₂ arc (arc τ₀) ρ)
    (u₁ t₁ s₁ : ℝ) (hus₁ : u₁ < s₁) (hst₁ : s₁ < t₁) (htT₁ : t₁ ≤ T₁) (hinj₁ : InjOn e₁.η (Icc u₁ T₁))
    (hfr₁ : Disjoint (e₁.η '' Ioc u₁ T₁) (e₁.trace u₁)) (hne₁ : ∀ s ≤ T₁, e₁.η s ≠ 0)
    (hl₁ : ContinuousOn e₁.tipLog (Iic T₁)) (hg₁ : e₁.geometricTo T₁)
    (hηu₁ : e₁.η u₁ + q₁ = arc 0) (hηt₁ : e₁.η t₁ + q₁ = arc 1)
    (himg₁ : (fun s => e₁.η s + q₁) '' Icc u₁ t₁ = arc '' Icc 0 1) (hηs₁ : e₁.η s₁ + q₁ = arc τ₀)
    (hx₁ : e₁.η s₁ ∈ e₁.exterior u₁)
    (u₂ t₂ s₂ : ℝ) (hus₂ : u₂ < s₂) (hst₂ : s₂ < t₂) (htT₂ : t₂ ≤ T₂) (hinj₂ : InjOn e₂.η (Icc u₂ T₂))
    (hfr₂ : Disjoint (e₂.η '' Ioc u₂ T₂) (e₂.trace u₂)) (hne₂ : ∀ s ≤ T₂, e₂.η s ≠ 0)
    (hl₂ : ContinuousOn e₂.tipLog (Iic T₂)) (hg₂ : e₂.geometricTo T₂)
    (hηu₂ : e₂.η u₂ + q₂ = arc 0) (hηt₂ : e₂.η t₂ + q₂ = arc 1)
    (himg₂ : (fun s => e₂.η s + q₂) '' Icc u₂ t₂ = arc '' Icc 0 1) (hηs₂ : e₂.η s₂ + q₂ = arc τ₀)
    (hx₂ : e₂.η s₂ ∈ e₂.exterior u₂) :
    ∃ n : ℤ, (e₁.tipLog s₁).im + (lineLog (e₁.trace u₁) (e₁.η u₁) (e₁.η s₁)).im -
        ((e₂.tipLog s₂).im + (lineLog (e₂.trace u₂) (e₂.η u₂) (e₂.η s₂)).im) = 2 * π * n ∧
      ∃ δ ∈ Ioc 0 ρ, ∀ y ∈ arc '' Icc 0 1 ∩ Metric.ball (arc τ₀) δ,
      Tendsto (fun z => e₁.mean (Seed.flow k 0 0) T₁ (z - q₁) -
          e₂.mean (Seed.flow k 0 0) T₂ (z - q₂))
        (𝓝[Metric.ball (arc τ₀) δ \ arc '' Icc 0 1] y) (𝓝 (n * period k)) := by
  have h : ArcData arc := ⟨hc, hi⟩
  obtain ⟨P⟩ := exists_sidePts h hτ
  obtain ⟨θ, hθ, hθa⟩ := exists_arg_ball hρ h0
  have key : ∀ {e : PlaneRay} {T : ℝ} {q : ℂ} {u s : ℝ}, e.geometricTo T → u < s → s ≤ T → u ≤ T →
      (∀ t ≤ T, e.η t ≠ 0) → e.η u + q = arc 0 → e.η s + q = arc τ₀ → e.η s ∈ e.exterior u →
      ∃ j : ℤ, θ (arc τ₀) = (e.tipLog s).im + (lineLog (e.trace u) (e.η u) (e.η s)).im + 2 * π * j := by
    intro e T q u s hg hus hsT huT hne hηu hηs hx
    have hb : e.η u ∈ e.trace u := mem_insert_of_mem _ (mem_image_of_mem _ (mem_Iic.2 le_rfl))
    obtain ⟨-, -, hle⟩ := lineLog_spec hg huT (b := e.η u) hb
    set X : ℂ := e.tipLog s + lineLog (e.trace u) (e.η u) (e.η s) with hX
    have hz : arc τ₀ - arc 0 = e.η s - e.η u := by rw [← hηs, ← hηu]; ring
    have hexp : Complex.exp X = arc τ₀ - arc 0 := by
      rw [hX, Complex.exp_add, exp_tipLog_to hg hsT (hne s hsT), hle _ hx, hz]
      have := hne s hsT
      field_simp
    obtain ⟨hz0, hzθ⟩ := hθa (arc τ₀) (mem_ball_self hρ)
    have h3 : Complex.exp ((Real.log ‖arc τ₀ - arc 0‖ : ℂ) + (θ (arc τ₀) : ℂ) * I) =
        Complex.exp X := by
      rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (norm_pos_iff.2 hz0), hexp]
      exact hzθ.symm
    obtain ⟨j, hj⟩ := Complex.exp_eq_exp_iff_exists_int.1 h3
    refine ⟨j, ?_⟩
    have h4 := congrArg Complex.im hj
    simp [hX] at h4
    linear_combination h4
  obtain ⟨j₁, hj₁⟩ := key hg₁ hus₁ (hst₁.le.trans htT₁) (by linarith) hne₁ hηu₁ hηs₁ hx₁
  obtain ⟨j₂, hj₂⟩ := key hg₂ hus₂ (hst₂.le.trans htT₂) (by linarith) hne₂ hηu₂ hηs₂ hx₂
  refine ⟨j₂ - j₁, by push_cast; linear_combination hj₂ - hj₁, ?_⟩
  obtain ⟨r₁, hr₁, hray₁⟩ := hN k hk h hτ P hρ h0 h1 hθ hθa he₁ u₁ t₁ s₁ hus₁ hst₁ htT₁ hinj₁ hfr₁
    hne₁ hl₁ hηu₁ hηt₁ himg₁ hηs₁ j₁ hj₁
  obtain ⟨r₂, hr₂, hray₂⟩ := hN k hk h hτ P hρ h0 h1 hθ hθa he₂ u₂ t₂ s₂ hus₂ hst₂ htT₂ hinj₂ hfr₂
    hne₂ hl₂ hηu₂ hηt₂ himg₂ hηs₂ j₂ hj₂
  obtain ⟨δ, hδ, hnear⟩ := SidePts.nearby h hτ P (lt_min hr₁ hr₂) hρ
  refine ⟨δ, hδ, fun y hy => ?_⟩
  obtain ⟨⟨τ, hτI, rfl⟩, hyb⟩ := hy
  obtain ⟨hτo, ⟨wL, hwL, hφL, hIL⟩, ⟨wR, hwR, hφR, hIR⟩⟩ := hnear _ hτI hyb
  have hsub : ∀ {w : ℝ}, w ∈ Ioo (-min r₁ r₂) (min r₁ r₂) →
      w ∈ Ioo (-r₁) r₁ ∧ w ∈ Ioo (-r₂) r₂ := by
    intro w hw
    have e1 := min_le_left r₁ r₂
    have e2 := min_le_right r₁ r₂
    exact ⟨⟨by linarith [hw.1], by linarith [hw.2]⟩, ⟨by linarith [hw.1], by linarith [hw.2]⟩⟩
  set l := 𝓝[ball (arc τ₀) δ \ arc '' Icc 0 1] (arc τ) with hl
  set v : ℂ → ℂ := fun z => J (baseArc arc) (z - arc 0) with hv
  have hmem : ∀ᶠ z in l, z ∈ ball (arc τ₀) δ \ arc '' Icc 0 1 := self_mem_nhdsWithin
  have hgm : ∀ᶠ z in l, id z ∈ ball (arc τ₀) ρ \ arc '' Icc 0 1 :=
    hmem.mono fun z hz => ⟨ball_subset_ball hδ.2 hz.1, hz.2⟩
  -- near `y` the chart of the arc comes to one of the two points over `y`
  have hsup : Tendsto v l (𝓝 (cis (P.θL + wL)) ⊔ 𝓝 (cis (P.θR + wR))) := by
    rw [tendsto_iff_ultrafilter]
    intro U hU
    have hvp : ∀ᶠ z in (U : Filter ℂ), v z ∈ (puncDisc : Set ℂ) ∧
        F (baseArc arc) (v z) = z - arc 0 := by
      filter_upwards [hU hmem] with z hz
      have h3 : z - arc 0 ∈ ext (baseArc arc) := h.mem_ext hz.2
      exact ⟨h.hull.J_mem h3, h.hull.F_J h3⟩
    obtain ⟨a, ha, hUa⟩ := (isCompact_closedBall (0 : ℂ) 1).ultrafilter_le_nhds (U.map v) (by
      rw [Ultrafilter.coe_map, le_principal_iff, Filter.mem_map]
      filter_upwards [hvp] with z hz
      exact mem_closedBall_zero_iff.2 (mem_punc.1 hz.1).1.le)
    have hUa' : Tendsto v U (𝓝 a) := by rwa [Ultrafilter.coe_map] at hUa
    have hzy : Tendsto (fun z => z - arc 0) U (𝓝 (arc τ - arc 0)) := by
      have h3 : (U : Filter ℂ) ≤ 𝓝 (arc τ) := hU.trans nhdsWithin_le_nhds
      exact Tendsto.sub_const (tendsto_id'.2 h3) _
    have ha0 : a ≠ 0 := by
      intro h3
      have h4 : Tendsto v U (𝓝[(puncDisc : Set ℂ)] 0) :=
        tendsto_nhdsWithin_iff.2 ⟨h3 ▸ hUa', hvp.mono fun z hz => hz.1⟩
      have h5 : Tendsto (fun z => ‖z - arc 0‖) U atTop := by
        refine (tendsto_norm_cocompact_atTop.comp ((tendsto_F_zero h.hull).comp h4)).congr' ?_
        filter_upwards [hvp] with z hz
        simp only [Function.comp_apply, hz.2]
      exact not_tendsto_atTop_of_tendsto_nhds hzy.norm h5
    have h4 : Tendsto v U (𝓝[closedBall 0 1 \ {0}] a) :=
      tendsto_nhdsWithin_iff.2 ⟨hUa', hvp.mono fun z hz =>
        ⟨mem_closedBall_zero_iff.2 (mem_punc.1 hz.1).1.le, (mem_punc.1 hz.1).2⟩⟩
    have h5 : F (baseArc arc) a = arc τ - arc 0 := by
      have h6 := (h.hull.F_cont a ⟨ha, ha0⟩).tendsto.comp h4
      have h7 : Tendsto (fun z => F (baseArc arc) (v z)) U (𝓝 (arc τ - arc 0)) := by
        refine hzy.congr' ?_
        filter_upwards [hvp] with z hz
        exact hz.2.symm
      exact tendsto_nhds_unique h6 h7
    have ha1 : ‖a‖ = 1 := by
      refine le_antisymm (mem_closedBall_zero_iff.1 ha) (not_lt.1 fun h6 => ?_)
      have h7 := h.hull.F_mem (mem_punc.2 ⟨h6, ha0⟩)
      rw [h5] at h7
      exact Hull.ext_disjoint h7 (ArcData.sub_mem_base.2 (mem_image_of_mem _ hτI))
    have h8 : P.φ a.arg = τ := by
      have h9 := P.F_eq a.arg
      rw [cis_arg_of_norm ha1, h5] at h9
      exact h.inj (P.mem _) hτI (sub_left_inj.1 h9.symm)
    have h10 := P.preimage (u := a.arg) (Ioo_subset_Icc_self hIL) (Ioo_subset_Icc_self hIR) hφL hφR h8
    rw [cis_arg_of_norm ha1] at h10
    rcases h10 with h10 | h10
    · exact (h10 ▸ hUa').mono_right le_sup_left
    · exact (h10 ▸ hUa').mono_right le_sup_right
  set lL := l ⊓ comap v (𝓝 (cis (P.θL + wL))) with hlL
  set lR := l ⊓ comap v (𝓝 (cis (P.θR + wR))) with hlR
  have hle : l ≤ lL ⊔ lR := by
    have h3 := tendsto_iff_comap.1 hsup
    rw [comap_sup] at h3
    rw [hlL, hlR, ← inf_sup_left]
    exact le_inf le_rfl h3
  have hfin : ∀ (l' : Filter ℂ) (c₁ c₂ : ℝ), c₁ - c₂ = ((j₂ - j₁ : ℤ) : ℝ) * period k →
      Tendsto (fun z => e₁.mean (Seed.flow k 0 0) T₁ (z - q₁) -
        arcField k (arc '' Icc 0 1) (arc 0) θ z) l' (𝓝 c₁) →
      Tendsto (fun z => e₂.mean (Seed.flow k 0 0) T₂ (z - q₂) -
        arcField k (arc '' Icc 0 1) (arc 0) θ z) l' (𝓝 c₂) →
      Tendsto (fun z => e₁.mean (Seed.flow k 0 0) T₁ (z - q₁) -
        e₂.mean (Seed.flow k 0 0) T₂ (z - q₂)) l' (𝓝 (((j₂ - j₁ : ℤ) : ℝ) * period k)) := by
    intro l' c₁ c₂ hcc t1 t2
    rw [← hcc]
    exact (t1.sub t2).congr fun z => sub_sub_sub_cancel_right _ _ _
  refine Tendsto.mono_left (Tendsto.sup ?_ ?_) hle
  · have hg : ∀ᶠ z in lL, id z ∈ ball (arc τ₀) ρ \ arc '' Icc 0 1 :=
      hgm.filter_mono inf_le_left
    have hvt : Tendsto (fun z => J (baseArc arc) (id z - arc 0)) lL (𝓝 (cis (P.θL + wL))) :=
      tendsto_comap.mono_left inf_le_right
    refine hfin lL _ _ ?_ ((hray₁ wL (hsub hwL).1 lL id hg).1 hvt)
      ((hray₂ wL (hsub hwL).2 lL id hg).1 hvt)
    push_cast
    ring
  · have hg : ∀ᶠ z in lR, id z ∈ ball (arc τ₀) ρ \ arc '' Icc 0 1 :=
      hgm.filter_mono inf_le_left
    have hvt : Tendsto (fun z => J (baseArc arc) (id z - arc 0)) lR (𝓝 (cis (P.θR + wR))) :=
      tendsto_comap.mono_left inf_le_right
    refine hfin lR _ _ ?_ ((hray₁ wR (hsub hwR).1 lR id hg).2 hvt)
      ((hray₂ wR (hsub hwR).2 lR id hg).2 hvt)
    push_cast
    ring

end IGBlueprint.PrintedP5
