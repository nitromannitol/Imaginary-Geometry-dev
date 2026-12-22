import IGBlueprint.Lib.N27_1FinFlatB
import IGBlueprint.Lib.N27_2Chart
import IGBlueprint.Lib.N5_4FinArc

/-!
# Node 27.6: the side of a chart along an arc which ends at the wall

`up_side`: a chart which takes a real interval increasingly to a real interval takes the upper side to the upper side.
`no_cross`: near `x` no simple path in the half-plane from the wall on one side of `x` to the wall on the other side avoids a
connected set which reaches `x` from afar.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real ComplexConjugate

namespace IGBlueprint.Lib.N27_6Fin

open IGBlueprint IGBlueprint.Lib.N27_1Fin
open InteractingSLE.Foundations.ThetaCurve (subset_jordanOut_of_not_isBounded)
open InteractingSLE.WangWu (jordanOut jordanIn disjoint_jordanIn_jordanOut)

/-- **The upper side.** -/
theorem up_side {φ : ℂ → ℂ} {f : ℝ → ℝ} {y₀ ρ : ℝ} (hρ : 0 < ρ)
    (hc : ContinuousOn φ ({z | 0 ≤ z.im} ∩ ball (y₀ : ℂ) ρ)) (hd : DifferentiableOn ℂ φ (H ∩ ball (y₀ : ℂ) ρ))
    (hi : InjOn φ (H ∩ ball (y₀ : ℂ) ρ)) (h0 : ∀ z ∈ H ∩ ball (y₀ : ℂ) ρ, (φ z).im ≠ 0)
    (hr : ∀ t : ℝ, (t : ℂ) ∈ ball (y₀ : ℂ) ρ → φ t = f t)
    (hm : StrictMonoOn f {t : ℝ | (t : ℂ) ∈ ball (y₀ : ℂ) ρ}) : ∀ z ∈ H ∩ ball (y₀ : ℂ) ρ, 0 < (φ z).im := by
  have hS : IsPreconnected (H ∩ ball (y₀ : ℂ) ρ) := (convex_H.inter (convex_ball _ _)).isPreconnected
  have hsub : H ∩ ball (y₀ : ℂ) ρ ⊆ {z | 0 ≤ z.im} ∩ ball (y₀ : ℂ) ρ := fun z hz => ⟨le_of_lt (show 0 < z.im from hz.1), hz.2⟩
  have hci : ContinuousOn (fun z => (φ z).im) (H ∩ ball (y₀ : ℂ) ρ) :=
    Complex.continuous_im.comp_continuousOn (hc.mono hsub)
  by_contra hcon
  push Not at hcon
  obtain ⟨z₁, hz₁, h1⟩ := hcon
  have hneg : ∀ z ∈ H ∩ ball (y₀ : ℂ) ρ, (φ z).im < 0 := fun z hz => by
    by_contra h2
    obtain ⟨w, hw, h3⟩ := (hS.image _ hci).ordConnected.out ⟨z₁, hz₁, rfl⟩ ⟨z, hz, rfl⟩ ⟨h1, not_lt.1 h2⟩
    exact h0 w hw h3
  have hlim : ∀ t : ℝ, (t : ℂ) ∈ ball (y₀ : ℂ) ρ → Tendsto φ (𝓝[ball (y₀ : ℂ) ρ ∩ H] (t : ℂ)) (𝓝 (f t)) := fun t ht => by
    have h2 := (hc t ⟨by simp, ht⟩).tendsto
    rw [hr t ht] at h2
    exact h2.mono_left (nhdsWithin_mono _ fun z hz => hsub ⟨hz.2, hz.1⟩)
  obtain ⟨G, hG, hGe⟩ := exists_flat_ext (φ := fun z => -φ z) hρ hd.neg (fun z hz w hw h => hi hz hw (neg_injective h))
    (fun z hz => by show 0 < (-φ z).im; rw [Complex.neg_im]; linarith [hneg z hz]) fun t ht => by
      have h2 : Tendsto (fun z => (-φ z).im) (𝓝[ball (y₀ : ℂ) ρ ∩ H] (t : ℂ)) (𝓝 (-(f t : ℂ)).im) :=
        (Complex.continuous_im.tendsto _).comp (hlim t ht).neg
      simpa using h2
  have hball : ∀ {t : ℝ}, (t : ℂ) ∈ ball (y₀ : ℂ) ρ ↔ |t - y₀| < ρ := fun {t} => by
    rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have hGr : ∀ t : ℝ, (t : ℂ) ∈ ball (y₀ : ℂ) ρ → G t = -(f t : ℂ) := fun t ht => by
    have hne : (𝓝[ball (y₀ : ℂ) ρ ∩ H] (t : ℂ)).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot]
      refine isOpen_ball.inter_closure ⟨ht, ?_⟩
      have h1 : closure H = {z : ℂ | 0 ≤ z.im} := Complex.closure_setOfPred_lt_im 0
      rw [h1]; simp
    have h2 : Tendsto G (𝓝[ball (y₀ : ℂ) ρ ∩ H] (t : ℂ)) (𝓝 (G t)) :=
      (hG.diff.continuousOn.continuousAt (isOpen_ball.mem_nhds ht)).tendsto.mono_left nhdsWithin_le_nhds
    refine tendsto_nhds_unique h2 ((hlim t ht).neg.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with z hz using (hGe ⟨hz.2, hz.1⟩).symm
  -- the boundary values increase
  have hy : (y₀ : ℂ) ∈ ball (y₀ : ℂ) ρ := mem_ball_self hρ
  have hder : HasDerivAt (fun t : ℝ => (G t).re) (deriv G y₀).re y₀ :=
    (hG.diff.differentiableAt (isOpen_ball.mem_nhds hy)).hasDerivAt.real_of_complex
  have hsl := hder.tendsto_slope.eventually (lt_mem_nhds (hG.pos y₀ hy).2)
  have hev : ∀ᶠ t in 𝓝[>] y₀, (0 : ℝ) < slope (fun t : ℝ => (G t).re) y₀ t :=
    hsl.filter_mono (nhdsWithin_mono _ fun t ht => ne_of_gt ht)
  obtain ⟨t, h2, h3⟩ := (hev.and (Ioo_mem_nhdsGT (show y₀ < y₀ + ρ by linarith))).exists
  have ht : (t : ℂ) ∈ ball (y₀ : ℂ) ρ := hball.2 (by rw [abs_lt]; constructor <;> linarith [h3.1, h3.2])
  have h4 := hm hy ht h3.1
  rw [slope_def_field, hGr t ht, hGr y₀ hy] at h2
  have h5 : 0 < t - y₀ := by linarith [h3.1]
  have h6 := (div_pos_iff_of_pos_right h5).1 h2
  simp at h6
  linarith

/-- **Separation.** -/
theorem no_cross {σ : ℝ → ℂ} {a b x ρ : ℝ} (hc : ContinuousOn σ (Icc 0 1)) (hi : InjOn σ (Icc 0 1))
    (h0 : σ 0 = a) (h1 : σ 1 = b) (hH : MapsTo σ (Ioo 0 1) H) (hb : MapsTo σ (Icc 0 1) (ball (x : ℂ) ρ))
    (hab : a < x ∧ x < b ∨ b < x ∧ x < a) {T : Set ℂ} (hT : IsPreconnected T) (hTH : T ⊆ H)
    (hx : (x : ℂ) ∈ closure T) {c : ℂ} (hcT : c ∈ T) (hcρ : ρ ≤ ‖c - x‖) (hd : Disjoint T (σ '' Icc 0 1)) : False := by
  wlog hw : a < x ∧ x < b generalizing σ a b with key
  · have hr : MapsTo (fun t : ℝ => 1 - t) (Icc 0 1) (Icc 0 1) := fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩
    refine key (σ := fun t => σ (1 - t)) (hc.comp (by fun_prop) hr) (fun t ht u hu h => ?_) (by simpa using h1) (by simpa using h0)
      (fun t ht => hH ⟨by linarith [ht.2], by linarith [ht.1]⟩) (fun t ht => hb (hr ht)) (hab.symm) ?_ ?_
    · have := hi (hr ht) (hr hu) h; linarith
    · exact hd.mono_right (by rintro _ ⟨t, ht, rfl⟩; exact ⟨_, hr ht, rfl⟩)
    · exact hab.resolve_left hw
  obtain ⟨hax, hxb⟩ := hw
  let γ : ℝ → ℂ := fun t => σ t - a
  have hA : N5_4Fin.Arc γ (b - a) := by
    refine ⟨hc.sub continuousOn_const, fun t ht u hu h => hi ht hu (sub_left_injective h), ?_, ?_, by linarith, ?_⟩
    · show σ 0 - a = 0; rw [h0, sub_self]
    · show σ 1 - a = _; rw [h1]; push_cast; rfl
    · intro t ht
      show 0 < (σ t - a).im
      have h2 : 0 < (σ t).im := hH ht
      simpa using h2
  let R : Set ℂ := (fun s : ℝ => (x : ℂ) + (s : ℂ) * (c - x)) '' Ici 1
  have hcH : 0 < c.im := hTH hcT
  have hcx : 0 < ‖c - x‖ := norm_pos_iff.2 fun h => by
    rw [sub_eq_zero.1 h] at hcH; simp at hcH
  have hRp : IsPreconnected R := isPreconnected_Ici.image _ (by fun_prop)
  have hcR : c ∈ R := ⟨1, self_mem_Ici, by push_cast; ring⟩
  have hTR : IsPreconnected (T ∪ R) := hT.union c hcT hcR hRp
  have hRH : R ⊆ H := by
    rintro _ ⟨s, hs, rfl⟩
    have h2 : (0 : ℝ) < s := lt_of_lt_of_le one_pos hs
    show 0 < ((x : ℂ) + (s : ℂ) * (c - x)).im
    simp; exact mul_pos h2 hcH
  have hoff : ∀ w ∈ T ∪ R, w ∉ σ '' Icc 0 1 := by
    rintro w (hw | ⟨s, hs, rfl⟩) h
    · exact Set.disjoint_left.1 hd hw h
    · obtain ⟨t, ht, h2⟩ := h
      have h3 := mem_ball_iff_norm.1 (hb ht)
      have hs1 : (1 : ℝ) ≤ s := hs
      rw [h2, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)] at h3
      nlinarith
  let W : Set ℂ := (fun w => w - (a : ℂ)) '' (T ∪ R)
  have hWo : W ⊆ jordanOut (N5_4Fin.dbl γ) := by
    refine subset_jordanOut_of_not_isBounded (hTR.image _ (by fun_prop)) ?_ ?_
    · rintro _ ⟨w, hw, rfl⟩ h
      have h2 : 0 < (w - (a : ℂ)).im := by
        have : 0 < w.im := hw.elim (fun h => hTH h) fun h => hRH h
        simpa using this
      obtain ⟨t, ht, h3⟩ := (hA.mem_dbl_of_im_pos h2).1 h
      exact hoff w hw ⟨t, ht, sub_left_injective h3⟩
    · intro hbd
      obtain ⟨M, hM⟩ := hbd.subset_closedBall 0
      obtain ⟨n, hn⟩ := exists_nat_gt ((M + ‖(x : ℂ) - a‖) / ‖c - x‖)
      have h2 : (x : ℂ) + ((n + 1 : ℝ) : ℂ) * (c - x) - a ∈ closedBall (0 : ℂ) M :=
        hM ⟨_, Or.inr ⟨(n + 1 : ℝ), by simp, rfl⟩, rfl⟩
      rw [mem_closedBall_zero_iff] at h2
      have h3 : ‖((n + 1 : ℝ) : ℂ) * (c - x)‖ ≤ M + ‖(x : ℂ) - a‖ := by
        have h4 := norm_sub_le ((x : ℂ) + ((n + 1 : ℝ) : ℂ) * (c - x) - a) ((x : ℂ) - a)
        rw [show (x : ℂ) + ((n + 1 : ℝ) : ℂ) * (c - x) - a - (x - a) = ((n + 1 : ℝ) : ℂ) * (c - x) by ring] at h4
        linarith
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h3
      rw [div_lt_iff₀ hcx] at hn
      nlinarith
  have hp : ((x - a : ℝ) : ℂ) ∈ N5_4Fin.pocket γ := hA.real_mem_pocket.2 ⟨by linarith, by linarith⟩
  have h2 : ((x - a : ℝ) : ℂ) ∈ closure W := by
    have h3 : Continuous fun w : ℂ => w - (a : ℂ) := by fun_prop
    refine image_closure_subset_closure_image h3 ⟨x, closure_mono subset_union_left hx, ?_⟩
    push_cast; rfl
  obtain ⟨w, hw1, hw2⟩ := mem_closure_iff.1 h2 _ hA.isOpen_pocket hp
  exact Set.disjoint_left.1 (disjoint_jordanIn_jordanOut _) hw1 (hWo hw2)

end IGBlueprint.Lib.N27_6Fin
