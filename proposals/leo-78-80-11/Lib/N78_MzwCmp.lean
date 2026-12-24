import IGBlueprint.Lib.N78_MzwSec

/-!
# Node 78.1, `PathFarStep`, 4: two univalent maps with the same values near a boundary point

`f ∘ e = f' ∘ e'` near the real point `x`, where `e`, `e'` are real near `x`. `local_int`: the secants of `f` and of `f'` at the image of `x` differ by the limit of the difference
of the arguments of the derivatives.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped Real

namespace IGBlueprint.Lib.N78_Mzw

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_7Fin
open IGBlueprint.Lib.N29_8Fin (Edge exists_edge)
local notation "QH" => QuantumZipper.H

variable {f e : ℂ → ℂ} {V : Set ℂ} {A : ℂ → ℝ} {Λ : ℂ × ℂ → ℝ}

/-- The secants of a composition. -/
theorem ds_comp (hf : DifferentiableOn ℂ f QH) (hd : DifferentiableOn ℂ e QH) (hm : MapsTo e QH QH) (hi : InjOn e QH) {p : ℂ × ℂ} (hp : p ∈ QH ×ˢ QH) :
    dslope (f ∘ e) p.1 p.2 = dslope f (e p.1) (e p.2) * dslope e p.1 p.2 := by
  obtain ⟨y, y'⟩ := p
  obtain ⟨hy, hy'⟩ := hp
  by_cases h0 : y' = y
  · subst h0
    simp only [dslope_same]
    exact deriv_comp _ (hf.differentiableAt (H_open.mem_nhds (hm hy))) (hd.differentiableAt (H_open.mem_nhds hy))
  · have h6 : e y' ≠ e y := fun h => h0 (hi hy' hy h)
    simp only [dslope_of_ne _ h0, dslope_of_ne _ h6, slope_def_field, Function.comp_apply]
    have := sub_ne_zero.2 h6
    have := sub_ne_zero.2 h0
    field_simp

/-- What is known of the secants of `f ∘ e` near `x`. -/
theorem near_pair (h : Un f V) (hL : Sv f V A Λ) (hd : DifferentiableOn ℂ e QH) (hm : MapsTo e QH QH) (hi : InjOn e QH) {u w x : ℝ} {ze : ℝ → ℝ} (hE : Edge e u w ze)
    (hx : x ∈ Ioo u w) (hV : ((ze x : ℝ) : ℂ) ∈ V) (hoff : ∀ v ∈ QH, f v ≠ f (ze x : ℝ)) :
    ∃ ε > 0, ∃ M : ℂ × ℂ → ℝ, ContinuousOn M ((QH ∩ ball (x : ℂ) ε) ×ˢ (QH ∩ ball (x : ℂ) ε)) ∧
      (∀ p ∈ (QH ∩ ball (x : ℂ) ε) ×ˢ (QH ∩ ball (x : ℂ) ε), ArgOf (M p) (dslope (f ∘ e) p.1 p.2)) ∧
      Tendsto (fun v => M (v, v) - A (e v)) (𝓝[QH] (x : ℂ)) (𝓝 0) ∧
      ∀ v ∈ QH ∩ ball (x : ℂ) ε, Tendsto (fun y => M (y, v)) (𝓝[QH] (x : ℂ)) (𝓝 (Λ (((ze x : ℝ) : ℂ), e v) + (e v - (ze x : ℝ)).arg - (v - x).arg)) := by
  obtain ⟨c, hc, hsl⟩ := hE.slope x hx
  obtain ⟨ε, hε, h1⟩ := Metric.mem_nhdsWithin_iff.1 (((Complex.continuous_re.tendsto _).comp hsl).eventually
    (lt_mem_nhds (show c / 2 < ((c : ℝ) : ℂ).re by simp [hc])))
  set B : Set ℂ := QH ∩ ball (x : ℂ) ε with hB
  have hBH : B ⊆ QH := inter_subset_left
  have hre : ∀ p ∈ B ×ˢ B, c / 2 < (dslope e p.1 p.2).re := fun p hp => h1 ⟨by
    rw [mem_ball, Prod.dist_eq]; exact max_lt hp.1.2 hp.2.2, hp.1.1, hp.2.1⟩
  have hsub : B ×ˢ B ⊆ QH ×ˢ QH := prod_mono hBH hBH
  have hdc : ContinuousOn (fun p : ℂ × ℂ => dslope e p.1 p.2) (B ×ˢ B) := (N29_5Fin.continuousOn_dslope H_open hd).mono hsub
  have hac : ContinuousOn (fun p : ℂ × ℂ => (dslope e p.1 p.2).arg) (B ×ˢ B) := fun p hp =>
    ContinuousAt.comp_continuousWithinAt (f := fun p : ℂ × ℂ => dslope e p.1 p.2) (x := p) (Complex.continuousAt_arg (Or.inl ((half_pos hc).trans (hre p hp)))) (hdc p hp)
  have hec := hd.continuousOn
  have hee : ContinuousOn (fun p : ℂ × ℂ => (e p.1, e p.2)) (B ×ˢ B) :=
    (hec.comp continuousOn_fst fun p hp => hBH hp.1).prodMk (hec.comp continuousOn_snd fun p hp => hBH hp.2)
  have hne : ∀ p ∈ B ×ˢ B, dslope e p.1 p.2 ≠ 0 := fun p hp h0 => by
    have := hre p hp
    rw [h0, Complex.zero_re] at this; linarith
  have hmm : ∀ p ∈ B ×ˢ B, (e p.1, e p.2) ∈ QH ×ˢ QH := fun p hp => ⟨hm (hBH hp.1), hm (hBH hp.2)⟩
  have hnb : (𝓝[QH] (x : ℂ)).NeBot := nhds_H_neBot (by simp)
  refine ⟨ε, hε, fun p => Λ (e p.1, e p.2) + (dslope e p.1 p.2).arg, ((hL.cont.mono HH_sub).comp hee hmm).add hac, fun p hp => ?_, ?_, fun v hv => ?_⟩
  · rw [ds_comp h.diff hd hm hi (hsub hp)]
    exact N27_3Fin.argOf_mul (hL.arg _ (HH_sub (hmm p hp))) (argOf_principal (hne p hp))
  · have h2 : Tendsto (fun y : ℂ => (y, y)) (𝓝[QH] (x : ℂ)) (𝓝[QH ×ˢ QH] ((x : ℂ), (x : ℂ))) :=
      tendsto_nhdsWithin_iff.2 ⟨((by fun_prop : Continuous fun y : ℂ => (y, y)).tendsto _).mono_left nhdsWithin_le_nhds, by
        filter_upwards [self_mem_nhdsWithin] with y hy using ⟨hy, hy⟩⟩
    have h3 := (Complex.continuousAt_arg (x := (c : ℂ)) (Or.inl (by simpa using hc))).tendsto.comp (hsl.comp h2)
    rw [Complex.arg_ofReal_of_nonneg hc.le] at h3
    refine h3.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    show _ = Λ (e y, e y) + (dslope e y y).arg - A (e y)
    rw [hL.diag _ (hm hy)]; simp
  · have hvi : 0 < v.im := hv.1
    have hei : 0 < (e v).im := hm hv.1
    have n1 : e v - (ze x : ℝ) ≠ 0 := fun h2 => by rw [sub_eq_zero.1 h2] at hei; simp at hei
    have n2 : v - x ≠ 0 := fun h2 => by rw [sub_eq_zero.1 h2] at hvi; simp at hvi
    have hD : (((ze x : ℝ) : ℂ), e v) ∈ Dv f V := .inr ⟨hV, h.sub (hm hv.1), (hoff _ (hm hv.1)).symm⟩
    have hBn : ∀ᶠ y in 𝓝[QH] (x : ℂ), y ∈ B := inter_mem_nhdsWithin _ (ball_mem_nhds _ hε)
    have hlx := hE.lim x hx
    have l1 : Tendsto (fun y => Λ (e y, e v)) (𝓝[QH] (x : ℂ)) (𝓝 (Λ (((ze x : ℝ) : ℂ), e v))) :=
      (hL.cont _ hD).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hlx.prodMk_nhds tendsto_const_nhds, by
        filter_upwards [self_mem_nhdsWithin] with y hy using .inl ⟨hm hy, hm hv.1⟩⟩)
    have l2 : Tendsto (fun y => dslope e y v) (𝓝[QH] (x : ℂ)) (𝓝 ((e v - (ze x : ℝ)) / (v - x))) := by
      have l3 : Tendsto (fun y : ℂ => (e v - e y) / (v - y)) (𝓝[QH] (x : ℂ)) (𝓝 ((e v - (ze x : ℝ)) / (v - x))) :=
        (tendsto_const_nhds.sub hlx).div (tendsto_const_nhds.sub (tendsto_id.mono_left nhdsWithin_le_nhds)) n2
      refine l3.congr' ?_
      have : ∀ᶠ y in 𝓝[QH] (x : ℂ), v ≠ y := 
        (show ∀ᶠ y in 𝓝[QH] (x : ℂ), y ≠ v from nhdsWithin_le_nhds (isOpen_ne.mem_nhds (sub_ne_zero.1 n2).symm)).mono fun y hy => (Ne.symm hy)
      filter_upwards [this] with y hy
      rw [dslope_of_ne _ hy, slope_def_field]
    have hpos : 0 < ((e v - (ze x : ℝ)) / (v - x)).re :=
      (half_pos hc).trans_le (ge_of_tendsto ((Complex.continuous_re.tendsto _).comp l2) (by filter_upwards [hBn] with y hy using (hre (y, v) ⟨hy, hv⟩).le))
    have l4 := l1.add ((Complex.continuousAt_arg (Or.inl hpos)).tendsto.comp l2)
    rw [arg_quot (by simpa using hei.le) n1 (by simpa using hvi.le) n2 hpos, ← add_sub_assoc] at l4
    exact l4

/-- **The secants of two maps at a common boundary point.** -/
theorem local_int {f' e' : ℂ → ℂ} {V' : Set ℂ} {A' : ℂ → ℝ} {Λ' : ℂ × ℂ → ℝ} (h : Un f V) (hL : Sv f V A Λ) (hd : DifferentiableOn ℂ e QH) (hm : MapsTo e QH QH) (hi : InjOn e QH)
    (h' : Un f' V') (hL' : Sv f' V' A' Λ') (hd' : DifferentiableOn ℂ e' QH) (hm' : MapsTo e' QH QH) (hi' : InjOn e' QH) {u w u' w' x : ℝ} {ze ze' : ℝ → ℝ} (hE : Edge e u w ze)
    (hE' : Edge e' u' w' ze') (hx : x ∈ Ioo u w) (hx' : x ∈ Ioo u' w') (hV : ((ze x : ℝ) : ℂ) ∈ V) (hV' : ((ze' x : ℝ) : ℂ) ∈ V') (hoff : ∀ v ∈ QH, f v ≠ f (ze x : ℝ))
    (hoff' : ∀ v ∈ QH, f' v ≠ f' (ze' x : ℝ)) (he : ∀ v ∈ QH, f (e v) = f' (e' v)) {n : ℝ} (hn : Tendsto (fun v => A (e v) - A' (e' v)) (𝓝[QH] (x : ℂ)) (𝓝 (2 * π * n))) :
    ∀ᶠ v in 𝓝[QH] (x : ℂ), Λ (((ze x : ℝ) : ℂ), e v) + (e v - (ze x : ℝ)).arg = Λ' (((ze' x : ℝ) : ℂ), e' v) + (e' v - (ze' x : ℝ)).arg + 2 * π * n := by
  obtain ⟨ε, hε, M, m1, m2, m3, m4⟩ := near_pair h hL hd hm hi hE hx hV hoff
  obtain ⟨ε', hε', M', m1', m2', m3', m4'⟩ := near_pair h' hL' hd' hm' hi' hE' hx' hV' hoff'
  set B : Set ℂ := QH ∩ ball (x : ℂ) (min ε ε') with hB
  have b1 : B ⊆ QH ∩ ball (x : ℂ) ε := inter_subset_inter_right _ (ball_subset_ball (min_le_left _ _))
  have b2 : B ⊆ QH ∩ ball (x : ℂ) ε' := inter_subset_inter_right _ (ball_subset_ball (min_le_right _ _))
  have hds : ∀ p ∈ QH ×ˢ QH, dslope (f ∘ e) p.1 p.2 = dslope (f' ∘ e') p.1 p.2 := fun p hp => by
    by_cases h0 : p.2 = p.1
    · rw [h0, dslope_same, dslope_same]
      exact Filter.EventuallyEq.deriv_eq (by filter_upwards [H_open.mem_nhds hp.1] with v hv using he v hv)
    · rw [dslope_of_ne _ h0, dslope_of_ne _ h0, slope_def_field, slope_def_field]
      simp only [Function.comp_apply, he _ hp.1, he _ hp.2]
  obtain ⟨j, hj⟩ := arg_const (S := B ×ˢ B) ((N29_7Fin.convex_H.inter (convex_ball _ _)).prod (N29_7Fin.convex_H.inter (convex_ball _ _))).isPreconnected
    (m1.mono (prod_mono b1 b1)) (m1'.mono (prod_mono b2 b2)) (fun p hp => m2 p (prod_mono b1 b1 hp)) fun p hp => by
      rw [hds p ⟨hp.1.1, hp.2.1⟩]; exact m2' p (prod_mono b2 b2 hp)
  have hnb : (𝓝[QH] (x : ℂ)).NeBot := nhds_H_neBot (by simp)
  have hBn : ∀ᶠ y in 𝓝[QH] (x : ℂ), y ∈ B := inter_mem_nhdsWithin _ (ball_mem_nhds _ (lt_min hε hε'))
  have hjn : (j : ℝ) * (2 * π) = 2 * π * n := by
    have h1 := (hn.add m3).sub m3'
    rw [add_zero, sub_zero] at h1
    refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) h1
    filter_upwards [hBn] with v hv
    have := hj (v, v) ⟨hv, hv⟩
    linarith
  filter_upwards [hBn] with v hv
  have h2 := tendsto_nhds_unique (m4 v (b1 hv)) (((m4' v (b2 hv)).add_const (j * (2 * π))).congr' (by
    filter_upwards [hBn] with y hy using (hj (y, v) ⟨hy, hv⟩).symm))
  linarith

end IGBlueprint.Lib.N78_Mzw
