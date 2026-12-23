import IGBlueprint.Lib.N53_1FinSClk
import InteractingSLE.Spec.Sec5.Aux61NjCrosscut

/-!
# Node 53.1, `SideStep`: the slit chart runs along each bank of an arc

**`clock_mono`**: the clock of a slit chart is strictly increasing on the positive half line and strictly decreasing on the negative half line.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology
open scoped Real

namespace IGBlueprint.Lib.N53_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N46_2Fin (slit_spec slit_real pt_val contAt_value pt_mem_closure)

/-- **The clock runs along each bank.** -/
theorem clock_mono {e : Curve} {u : ℝ → ℂ} {t₁ t₂ : ℝ} (A : Arc e u t₁ t₂) {k : ℝ → ℝ} (hk : Continuous k)
    (hv : ∀ x : ℝ, k x ∈ Icc t₁ t₂ ∧ e.slitChart (pt x) = pt (u (k x))) (h0 : k 0 = t₁) :
    StrictMonoOn k (Ici 0) ∧ StrictAntiOn k (Iic 0) := by
  obtain ⟨hE, f0, f1, -⟩ := slit_spec A.simple A.off
  set f := e.slitChart with hf
  have hE' : ∀ t ∈ Icc t₁ t₂, pt (u t) ∈ e.trace := fun t ht => by rw [A.tr]; exact mem_image_of_mem _ (mem_image_of_mem _ ht)
  have hui : ∀ s ∈ Icc t₁ t₂, ∀ t ∈ Icc t₁ t₂, pt (u s) = pt (u t) → s = t := fun s hs t ht h => A.inj hs ht (OnePoint.coe_injective h)
  -- the value is not constant on an interval
  have hncst : ∀ x₁ x₂ : ℝ, x₁ < x₂ → ∃ m ∈ Ioo x₁ x₂, k m ≠ k x₁ := fun x₁ x₂ hx => by
    by_contra hcon
    push Not at hcon
    set m := (x₁ + x₂) / 2 with hm
    have hN : ∀ᶠ z in 𝓝[closure half] (pt (m : ℂ)), f z ≠ pole :=
      (hE.2 _ (pt_mem_closure (by simp))).eventually_ne (by rw [(hv m).2]; exact OnePoint.coe_ne_infty _)
    obtain ⟨V, hV, hxV, hVs⟩ := mem_nhdsWithin.1 hN
    obtain ⟨r₀, hr₀, hr₀V⟩ := Metric.isOpen_iff.1 (hV.preimage OnePoint.continuous_coe) (m : ℂ) hxV
    set r := min r₀ ((x₂ - x₁) / 2) with hr
    have hr0 : 0 < r := lt_min hr₀ (by linarith)
    have hne : ∀ z : ℂ, 0 ≤ z.im → z ∈ ball (m : ℂ) r → f (pt z) ≠ pole := fun z hz hzr =>
      hVs ⟨hr₀V (ball_subset_ball (min_le_left _ _) hzr), pt_mem_closure hz⟩
    obtain ⟨a, ha, hac⟩ := InteractingSLE.Sec5.Aux61Nj.exists_ne_of_injOn (Φ := localCoord f) (φ := fun x => u (k x)) (m := m) hr0
      (fun z hz => (hE.1.2.2.2.2 z ⟨z, hz.1, rfl⟩ (hne z (le_of_lt hz.1) hz.2)).differentiableWithinAt)
      (fun z hz w hw h => by
        have h1 : pt (localCoord f z) = pt (localCoord f w) := congrArg pt h
        have h2 : ∀ z, f (pt z) ≠ pole → pt (localCoord f z) = f (pt z) := fun z h => pt_val h
        rw [h2 z (hne z (le_of_lt hz.1) hz.2), h2 w (hne w (le_of_lt hw.1) hw.2)] at h1
        exact OnePoint.coe_injective (hE.1.2.2.1.injOn ⟨z, hz.1, rfl⟩ ⟨w, hw.1, rfl⟩ h1))
      (fun a ha => by
        have h1 := (hE.2 (pt (a : ℂ)) (pt_mem_closure (by simp)))
        have h2 : Tendsto (fun z : ℂ => f (pt z)) (𝓝[H] (a : ℂ)) (𝓝 (f (pt a))) :=
          h1.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨(OnePoint.continuous_coe.tendsto _).mono_left nhdsWithin_le_nhds, by
            filter_upwards [self_mem_nhdsWithin] with z hz using subset_closure ⟨z, hz, rfl⟩⟩)
        have h3 : f (pt a) ≠ pole := by rw [(hv a).2]; exact OnePoint.coe_ne_infty _
        have h4 := (contAt_value h3).tendsto.comp h2
        rw [(hv a).2] at h4; exact h4) (u (k x₁))
    have h2 : r ≤ (x₂ - x₁) / 2 := min_le_right _ _
    exact hac (congrArg u (hcon a ⟨by linarith [ha.1], by linarith [ha.2]⟩))
  -- no value is taken twice on one side
  have key : ∀ x₁ x₂ : ℝ, x₁ < x₂ → (0 ≤ x₁ ∨ x₂ ≤ 0) → k x₁ ≠ k x₂ := fun x₁ x₂ hx hs h => by
    obtain ⟨m, hm, hne⟩ := hncst x₁ x₂ hx
    have hff : f (pt x₁) = f (pt x₂) := by rw [(hv x₁).2, (hv x₂).2, h]
    have hc : ∀ S ⊆ Icc t₁ t₂, k x₁ ∉ S → f (pt x₁) ∉ pt '' (u '' S) := by
      rintro S hS h1 ⟨_, ⟨t, ht, rfl⟩, h2⟩
      rw [(hv x₁).2] at h2
      exact h1 (hui t (hS ht) _ (hv x₁).1 h2 ▸ ht)
    have hpre : ∀ S ⊆ Icc t₁ t₂, IsPreconnected S → IsPreconnected (pt '' (u '' S)) := fun S hS h1 =>
      (h1.image _ (A.cont.mono hS)).image _ OnePoint.continuous_coe.continuousOn
    have hsub : ∀ S ⊆ Icc t₁ t₂, pt '' (u '' S) ⊆ e.trace := fun S hS => by rw [A.tr]; exact image_mono (image_mono hS)
    have hin : ∀ S : Set ℝ, ∀ t ∈ S, pt (u t) ∈ pt '' (u '' S) := fun S t ht => mem_image_of_mem _ (mem_image_of_mem _ ht)
    have hfE : f (pt x₁) ∈ e.trace := by rw [(hv x₁).2]; exact hE' _ (hv x₁).1
    rcases lt_or_gt_of_ne hne with h1 | h1
    · have s1 : Ico t₁ (k x₁) ⊆ Icc t₁ t₂ := fun t ht => ⟨ht.1, ht.2.le.trans (hv x₁).1.2⟩
      refine cross hE hx hff hfE (hpre _ s1 isPreconnected_Ico) (hsub _ s1) (hc _ s1 fun h => lt_irrefl _ h.2) hm
        (by rw [(hv m).2]; exact hin _ _ ⟨(hv m).1.1, h1⟩) (q := pt ((0 : ℝ) : ℂ)) (.inr ⟨0, rfl, fun h2 => ?_⟩)
        (by rw [(hv 0).2, h0]; exact hin _ _ ⟨le_rfl, (hv m).1.1.trans_lt h1⟩)
      have h3 : k x₁ = t₁ := by
        rcases hs with h4 | h4
        · rw [le_antisymm h2.1 h4, h0]
        · rw [h, le_antisymm h4 h2.2, h0]
      have := (hv m).1.1; linarith
    · have s1 : Ioc (k x₁) t₂ ⊆ Icc t₁ t₂ := fun t ht => ⟨(hv x₁).1.1.trans ht.1.le, ht.2⟩
      exact cross hE hx hff hfE (hpre _ s1 isPreconnected_Ioc) (hsub _ s1) (hc _ s1 fun h => lt_irrefl _ h.1) hm
        (by rw [(hv m).2]; exact hin _ _ ⟨h1, (hv m).1.2⟩) (q := pole) (.inl rfl)
        (by rw [f1, A.fi]; exact hin _ _ ⟨h1.trans_le (hv m).1.2, le_rfl⟩)
  have i1 : InjOn k (Ici 0) := fun x hx y hy h => by
    rcases lt_trichotomy x y with h1 | h1 | h1
    · exact absurd h (key x y h1 (.inl hx))
    · exact h1
    · exact absurd h.symm (key y x h1 (.inl hy))
  have i2 : InjOn k (Iic 0) := fun x hx y hy h => by
    rcases lt_trichotomy x y with h1 | h1 | h1
    · exact absurd h (key x y h1 (.inr hy))
    · exact h1
    · exact absurd h.symm (key y x h1 (.inr hx))
  have gen : ∀ g : ℝ → ℝ, Continuous g → InjOn g (Ici 0) → (∀ x, g 0 ≤ g x) → StrictMonoOn g (Ici 0) := fun g hg hi h1 x hx y hy hxy => by
    have h2 : (0 : ℝ) ≤ y := hy
    exact ContinuousOn.strictMonoOn_of_injOn_Icc h2 (h1 y) hg.continuousOn (hi.mono Icc_subset_Ici_self) ⟨hx, hxy.le⟩ ⟨h2, le_rfl⟩ hxy
  refine ⟨gen k hk i1 fun x => by rw [h0]; exact (hv x).1.1, fun x hx y hy h => ?_⟩
  have h3 := gen (fun x => k (-x)) (hk.comp continuous_neg)
    (fun x hx y hy h => neg_injective (i2 (show -x ≤ 0 from neg_nonpos.2 hx) (show -y ≤ 0 from neg_nonpos.2 hy) h))
    (fun x => by rw [neg_zero, h0]; exact (hv _).1.1)
  have := h3 (mem_Ici.2 (neg_nonneg.2 (mem_Iic.1 hy))) (mem_Ici.2 (neg_nonneg.2 (mem_Iic.1 hx))) (neg_lt_neg h)
  simpa using this

end IGBlueprint.Lib.N53_1Fin
