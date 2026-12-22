import IGBlueprint.Lib.N29_8FinZeta
import IGBlueprint.Lib.N29_8FinHyd
import IGBlueprint.Lib.N29_5FinLog

/-!
# Node 29.8: the argument of the derivative at an edge

`arg_edge`: a continuous argument of the secants of a univalent map which extends to a real interval, with
the principal value between one point of the interval and one interior point, vanishes on the diagonal at
the interval.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped NNReal Real

namespace IGBlueprint.Lib.N29_8Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin IGBlueprint.Lib.N29_7Fin

/-- The half plane with an open interval of its boundary. -/
def Hi (a b : ℝ) : Set ℂ := H ∪ (fun x : ℝ => (x : ℂ)) '' Ioo a b

theorem hi_im {a b : ℝ} {q : ℂ} (hq : q ∈ Hi a b) : 0 ≤ q.im := by
  rcases hq with h | ⟨x, -, rfl⟩
  · exact le_of_lt h
  · simp

theorem convex_hi (a b : ℝ) : Convex ℝ (Hi a b) := by
  have key : ∀ q ∈ Hi a b, ∀ q' ∈ Hi a b, ∀ s t : ℝ, 0 < s → 0 < t → s + t = 1 → s • q + t • q' ∈ Hi a b := by
    intro q hq q' hq' s t hs ht hst
    have him : (s • q + t • q').im = s * q.im + t * q'.im := by simp
    by_cases h : 0 < q.im ∨ 0 < q'.im
    · left
      show 0 < (s • q + t • q').im
      rw [him]
      have h1 := hi_im hq
      have h2 := hi_im hq'
      rcases h with h | h
      · have := mul_pos hs h; have := mul_nonneg ht.le h2; linarith
      · have := mul_pos ht h; have := mul_nonneg hs.le h1; linarith
    · push Not at h
      rcases hq with hq | ⟨x, hx, rfl⟩
      · exact absurd hq (not_lt.2 h.1)
      rcases hq' with hq' | ⟨x', hx', rfl⟩
      · exact absurd hq' (not_lt.2 h.2)
      right
      exact ⟨s • x + t • x', convex_Ioo a b hx hx' hs.le ht.le hst, by simp⟩
  exact convex_iff_forall_pos.2 fun q hq q' hq' s t hs ht hst => key q hq q' hq' s t hs ht hst

theorem hi_closure (a b : ℝ) : Hi a b ⊆ closure H := fun _ hq => H_mem_closure (hi_im hq)

theorem hh_closure (a b : ℝ) : Hi a b ×ˢ Hi a b ⊆ closure (H ×ˢ H) := by
  rw [closure_prod_eq]; exact prod_mono (hi_closure a b) (hi_closure a b)

variable {ζ : ℂ → ℂ} {a b : ℝ} {z : ℝ → ℝ}

/-- The value of the map on the interval. -/
theorem Edge.value (hE : Edge ζ a b z) (hd : DifferentiableOn ℂ ζ H) :
    ∃ Z : ℂ → ℂ, ContinuousOn Z (Hi a b) ∧ EqOn Z ζ H ∧ (∀ x ∈ Ioo a b, Z (x : ℂ) = z x) ∧
      ∀ q ∈ Hi a b, Tendsto ζ (𝓝[H] q) (𝓝 (Z q)) := by
  have hl : ∀ q ∈ Hi a b, ∃ y, Tendsto ζ (𝓝[H] q) (𝓝 y) := by
    rintro q (hq | ⟨x, hx, rfl⟩)
    · exact ⟨_, hd.continuousOn q hq⟩
    · exact ⟨_, hE.lim x hx⟩
  refine ⟨extendFrom H ζ, continuousOn_extendFrom (hi_closure a b) hl, fun q hq => ?_, fun x hx => ?_,
    fun q hq => tendsto_extendFrom (hl q hq)⟩
  · exact extendFrom_eq (subset_closure hq) (hd.continuousOn q hq)
  · exact extendFrom_eq (hi_closure a b (Or.inr ⟨x, hx, rfl⟩)) (hE.lim x hx)

/-- The secants extend without zeros. -/
theorem Edge.secants (hE : Edge ζ a b z) (hd : DifferentiableOn ℂ ζ H) (hm : MapsTo ζ H H) (hi : InjOn ζ H)
    {Z : ℂ → ℂ} (hZe : EqOn Z ζ H) (hZz : ∀ x ∈ Ioo a b, Z (x : ℂ) = z x)
    (hZl : ∀ q ∈ Hi a b, Tendsto ζ (𝓝[H] q) (𝓝 (Z q))) :
    ∃ Q : ℂ × ℂ → ℂ, ContinuousOn Q (Hi a b ×ˢ Hi a b) ∧ (∀ p ∈ H ×ˢ H, Q p = dslope ζ p.1 p.2) ∧
      (∀ p ∈ Hi a b ×ˢ Hi a b, Q p ≠ 0) ∧
      (∀ p ∈ Hi a b ×ˢ Hi a b, p.1 ≠ p.2 → Q p = (Z p.2 - Z p.1) / (p.2 - p.1)) ∧
      ∀ x ∈ Ioo a b, ∃ c : ℝ, 0 < c ∧ Q ((x : ℂ), (x : ℂ)) = c := by
  have hZi : ∀ q ∈ Hi a b, ∀ q' ∈ Hi a b, q ≠ q' → Z q ≠ Z q' := by
    rintro q (hq | ⟨x, hx, rfl⟩) q' (hq' | ⟨x', hx', rfl⟩) hne
    · rw [hZe hq, hZe hq']; exact fun h => hne (hi hq hq' h)
    · rw [hZe hq, hZz x' hx']
      intro h; have h1 : 0 < (ζ q).im := hm hq
      rw [h] at h1; simp at h1
    · rw [hZz x hx, hZe hq']
      intro h; have h1 : 0 < (ζ q').im := hm hq'
      rw [← h] at h1; simp at h1
    · rw [hZz x hx, hZz x' hx']
      intro h
      exact hne (by rw [hE.mono.injOn hx hx' (Complex.ofReal_injective h)])
  have hds : ∀ q ∈ Hi a b, ∀ q' ∈ Hi a b, q ≠ q' →
      Tendsto (fun p : ℂ × ℂ => dslope ζ p.1 p.2) (𝓝[H ×ˢ H] (q, q')) (𝓝 ((Z q' - Z q) / (q' - q))) := by
    intro q hq q' hq' hne
    have h1 : Tendsto (fun p : ℂ × ℂ => ζ p.1) (𝓝[H ×ˢ H] (q, q')) (𝓝 (Z q)) := by
      rw [nhdsWithin_prod_eq]; exact (hZl q hq).comp tendsto_fst
    have h2 : Tendsto (fun p : ℂ × ℂ => ζ p.2) (𝓝[H ×ˢ H] (q, q')) (𝓝 (Z q')) := by
      rw [nhdsWithin_prod_eq]; exact (hZl q' hq').comp tendsto_snd
    have h3 : Tendsto (fun p : ℂ × ℂ => p.2 - p.1) (𝓝[H ×ˢ H] (q, q')) (𝓝 (q' - q)) :=
      ((continuous_snd.sub continuous_fst).tendsto _).mono_left nhdsWithin_le_nhds
    refine ((h2.sub h1).div h3 (sub_ne_zero.2 hne.symm)).congr' ?_
    have h4 : ∀ᶠ p : ℂ × ℂ in 𝓝 (q, q'), p.1 ≠ p.2 :=
      (isOpen_ne_fun continuous_fst continuous_snd).mem_nhds hne
    filter_upwards [mem_nhdsWithin_of_mem_nhds h4] with p hp
    rw [dslope_of_ne _ hp.symm, slope_def_field]; rfl
  have hdd : ∀ q ∈ H, Tendsto (fun p : ℂ × ℂ => dslope ζ p.1 p.2) (𝓝[H ×ˢ H] (q, q)) (𝓝 (dslope ζ q q)) :=
    fun q hq => N29_5Fin.continuousOn_dslope H_open hd (q, q) ⟨hq, hq⟩
  have hlim : ∀ p ∈ Hi a b ×ˢ Hi a b, ∃ y, Tendsto (fun p : ℂ × ℂ => dslope ζ p.1 p.2) (𝓝[H ×ˢ H] p) (𝓝 y) := by
    rintro ⟨q, q'⟩ ⟨hq, hq'⟩
    by_cases hne : q = q'
    · subst hne
      rcases hq with hq | ⟨x, hx, rfl⟩
      · exact ⟨_, hdd q hq⟩
      · obtain ⟨c, -, hc⟩ := hE.slope x hx; exact ⟨_, hc⟩
    · exact ⟨_, hds q hq q' hq' hne⟩
  set Q : ℂ × ℂ → ℂ := extendFrom (H ×ˢ H) (fun p : ℂ × ℂ => dslope ζ p.1 p.2) with hQ
  have hQv : ∀ p ∈ Hi a b ×ˢ Hi a b, ∀ y, Tendsto (fun p : ℂ × ℂ => dslope ζ p.1 p.2) (𝓝[H ×ˢ H] p) (𝓝 y) →
      Q p = y := fun p hp y hy => extendFrom_eq (hh_closure a b hp) hy
  have hQs : ∀ x ∈ Ioo a b, ∃ c : ℝ, 0 < c ∧ Q ((x : ℂ), (x : ℂ)) = c := fun x hx => by
    obtain ⟨c, hc, h⟩ := hE.slope x hx
    exact ⟨c, hc, hQv _ ⟨Or.inr ⟨x, hx, rfl⟩, Or.inr ⟨x, hx, rfl⟩⟩ _ h⟩
  have hQd : ∀ p ∈ Hi a b ×ˢ Hi a b, p.1 ≠ p.2 → Q p = (Z p.2 - Z p.1) / (p.2 - p.1) := fun p hp hne =>
    hQv p hp _ (hds p.1 hp.1 p.2 hp.2 hne)
  have hQH : ∀ p ∈ H ×ˢ H, Q p = dslope ζ p.1 p.2 := fun p hp =>
    hQv p ⟨Or.inl hp.1, Or.inl hp.2⟩ _ (N29_5Fin.continuousOn_dslope H_open hd p hp)
  refine ⟨Q, continuousOn_extendFrom (hh_closure a b) hlim, hQH, ?_, hQd, hQs⟩
  rintro ⟨q, q'⟩ ⟨hq, hq'⟩
  by_cases hne : q = q'
  · subst hne
    rcases hq with hq | ⟨x, hx, rfl⟩
    · rw [hQH _ ⟨hq, hq⟩]; exact N29_5Fin.dslope_ne_zero H_open hd hi hq hq
    · obtain ⟨c, hc, h⟩ := hQs x hx
      rw [h]; exact Complex.ofReal_ne_zero.2 hc.ne'
  · rw [hQd _ ⟨hq, hq'⟩ hne]
    exact div_ne_zero (sub_ne_zero.2 (hZi q' hq' q hq (Ne.symm hne))) (sub_ne_zero.2 (Ne.symm hne))

theorem argOf_pos {r : ℝ} (hr : 0 < r) : ArgOf 0 (r : ℂ) := by
  have := argOf_principal (Complex.ofReal_ne_zero.2 hr.ne')
  rwa [Complex.arg_ofReal_of_nonneg hr.le] at this

/-- **The argument on the diagonal vanishes at the edge.** -/
theorem arg_edge (hE : Edge ζ a b z) (hd : DifferentiableOn ℂ ζ H) (hm : MapsTo ζ H H) (hi : InjOn ζ H)
    {Λ : ℂ × ℂ → ℝ} (hΛ : ContinuousOn Λ (H ×ˢ H)) (hΛa : ∀ p ∈ H ×ˢ H, ArgOf (Λ p) (dslope ζ p.1 p.2))
    {W : ℝ} (hW : W ∈ Ioo a b) {w : ℂ} (hw : w ∈ H)
    (h1 : Tendsto (fun y => Λ (y, w)) (𝓝[H] (W : ℂ)) (𝓝 ((ζ w - z W).arg - (w - W).arg))) {x : ℝ}
    (hx : x ∈ Ioo a b) : Tendsto (fun y => Λ (y, y)) (𝓝[H] (x : ℂ)) (𝓝 0) := by
  obtain ⟨Z, hZc, hZe, hZz, hZl⟩ := hE.value hd
  obtain ⟨Q, hQc, hQH, hQ0, hQd, hQs⟩ := hE.secants hd hm hi hZe hZz hZl
  -- the logarithm extends
  obtain ⟨m, hmc, hme, hmΛ⟩ := extend_log (S := H ×ˢ H) (T := Hi a b ×ˢ Hi a b)
    (q := Q) (ℓ := fun p => (Real.log ‖Q p‖ : ℂ) + Λ p * I)
    (prod_mono subset_union_left subset_union_left) (hh_closure a b) hQc hQ0
    (by
      refine ContinuousOn.add ?_ ((Complex.continuous_ofReal.comp_continuousOn hΛ).mul continuousOn_const)
      refine Complex.continuous_ofReal.comp_continuousOn (ContinuousOn.log (hQc.mono
        (prod_mono subset_union_left subset_union_left)).norm fun p hp => ?_)
      exact norm_ne_zero_iff.2 (hQ0 p ⟨Or.inl hp.1, Or.inl hp.2⟩))
    (fun p hp => by
      have h2 := hΛa p hp
      rw [← hQH p hp] at h2
      rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (norm_pos_iff.2 h2.1)]
      exact h2.2.symm)
    (fun p hp U hU => by
      obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.1 hU
      exact ⟨ball p r, ball_mem_nhds p hr, hsub, ((convex_ball p r).inter (convex_H.prod convex_H)).isPreconnected⟩)
  have harg : ∀ p ∈ Hi a b ×ˢ Hi a b, ArgOf (m p).im (Q p) := fun p hp => by
    refine ⟨hQ0 p hp, ?_⟩
    rw [← hme p hp, Complex.norm_exp]
    conv_lhs => rw [← Complex.re_add_im (m p), Complex.exp_add]
    rw [Complex.ofReal_exp]; rfl
  have hmc' : ContinuousOn (fun p => (m p).im) (Hi a b ×ˢ Hi a b) := Complex.continuous_im.comp_continuousOn hmc
  have hmH : ∀ p ∈ H ×ˢ H, (m p).im = Λ p := fun p hp => by rw [hmΛ hp]; simp
  have hWi : (W : ℂ) ∈ Hi a b := Or.inr ⟨W, hW, rfl⟩
  have hsub : Hi W b ⊆ Hi a b := by
    rintro q (hq | ⟨y, hy, rfl⟩)
    · exact Or.inl hq
    · exact Or.inr ⟨y, ⟨hW.1.trans hy.1, hy.2⟩, rfl⟩
  have hneW : ∀ v ∈ Hi W b, v ≠ (W : ℂ) := by
    rintro v (hv | ⟨y, hy, rfl⟩) h
    · rw [h] at hv; exact absurd (show 0 < (W : ℂ).im from hv) (by simp)
    · exact hy.1.ne' (Complex.ofReal_injective h)
  -- from the point `W`
  have hAW : ∀ v ∈ Hi W b, Q ((W : ℂ), v) = (Z v - z W) / (v - W) := fun v hv => by
    rw [hQd _ ⟨hWi, hsub hv⟩ (hneW v hv).symm, hZz W hW]
  have hZim : ∀ v ∈ Hi W b, 0 ≤ (Z v - z W).im ∧ Z v - z W ≠ 0 := fun v hv => by
    refine ⟨?_, fun h => hQ0 _ ⟨hWi, hsub hv⟩ (by rw [hAW v hv, h, zero_div])⟩
    rw [Complex.sub_im, Complex.ofReal_im, sub_zero]
    rcases hv with hv | ⟨y, hy, rfl⟩
    · rw [hZe hv]; exact le_of_lt (hm hv)
    · rw [hZz y ⟨hW.1.trans hy.1, hy.2⟩]; simp
  have hvim : ∀ v ∈ Hi W b, 0 ≤ (v - (W : ℂ)).im ∧ v - (W : ℂ) ≠ 0 := fun v hv =>
    ⟨by rw [Complex.sub_im, Complex.ofReal_im, sub_zero]; exact hi_im hv, sub_ne_zero.2 (hneW v hv)⟩
  obtain ⟨j, hj⟩ := arg_const (S := Hi W b) (convex_hi W b).isPreconnected
    (x := fun v => (m ((W : ℂ), v)).im) (y := fun v => (Z v - z W).arg - (v - (W : ℂ)).arg)
    (hmc'.comp (by fun_prop) fun v hv => ⟨hWi, hsub hv⟩)
    ((contOn_arg.comp ((hZc.mono hsub).sub continuousOn_const) hZim).sub
      (contOn_arg.comp (by fun_prop) hvim)) (z := fun v => Q ((W : ℂ), v))
    (fun v hv => harg _ ⟨hWi, hsub hv⟩) (fun v hv => by
      rw [hAW v hv]
      exact argOf_div (argOf_principal (hZim v hv).2) (argOf_principal (hvim v hv).2))
  have h2 : (m ((W : ℂ), w)).im = (ζ w - z W).arg - (w - W).arg := by
    have hne : (𝓝[H] (W : ℂ)).NeBot := nhds_H_neBot (by simp)
    refine tendsto_nhds_unique (f := fun y => Λ (y, w)) (l := 𝓝[H] (W : ℂ)) ?_ h1
    have h3 : Tendsto (fun y : ℂ => (m (y, w)).im) (𝓝[H] (W : ℂ)) (𝓝 (m ((W : ℂ), w)).im) := by
      refine (hmc' ((W : ℂ), w) ⟨hWi, Or.inl hw⟩).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
      · exact ((Continuous.prodMk continuous_id continuous_const).tendsto _).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with y hy using ⟨Or.inl hy, Or.inl hw⟩
    refine h3.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy using hmH _ ⟨hy, hw⟩
  have hj0 : (j : ℝ) * (2 * π) = 0 := by
    have h3 := hj w (Or.inl hw)
    rw [h2, hZe hw] at h3
    linarith
  -- on the interval
  obtain ⟨x₁, hx₁⟩ : (Ioo W b).Nonempty := nonempty_Ioo.2 hW.2
  have hx₁i : x₁ ∈ Ioo a b := ⟨hW.1.trans hx₁.1, hx₁.2⟩
  have h4 : (m ((W : ℂ), (x₁ : ℂ))).im = 0 := by
    have h3 := hj x₁ (Or.inr ⟨x₁, hx₁, rfl⟩)
    rw [hj0, add_zero, hZz x₁ hx₁i, ← Complex.ofReal_sub, ← Complex.ofReal_sub,
      Complex.arg_ofReal_of_nonneg (sub_nonneg.2 (hE.mono hW hx₁i hx₁.1).le),
      Complex.arg_ofReal_of_nonneg (sub_nonneg.2 hx₁.1.le), sub_zero] at h3
    exact h3
  have hreal : ∀ p ∈ Ioo a b ×ˢ Ioo a b, ArgOf 0 (Q ((p.1 : ℂ), (p.2 : ℂ))) := by
    rintro ⟨y, y'⟩ ⟨hy, hy'⟩
    by_cases h : y = y'
    · subst h
      obtain ⟨c, hc, he⟩ := hQs y hy
      rw [he]; exact argOf_pos hc
    · rw [hQd _ ⟨Or.inr ⟨y, hy, rfl⟩, Or.inr ⟨y', hy', rfl⟩⟩ (fun h' => h (Complex.ofReal_injective h'))]
      simp only
      rw [hZz y hy, hZz y' hy', ← Complex.ofReal_sub, ← Complex.ofReal_sub, ← Complex.ofReal_div]
      refine argOf_pos ?_
      rcases lt_or_gt_of_ne h with h | h
      · exact div_pos (sub_pos.2 (hE.mono hy hy' h)) (sub_pos.2 h)
      · exact div_pos_of_neg_of_neg (sub_neg.2 (hE.mono hy' hy h)) (sub_neg.2 h)
  obtain ⟨i, hi'⟩ := arg_const (S := Ioo a b ×ˢ Ioo a b) ((convex_Ioo a b).prod (convex_Ioo a b)).isPreconnected
    (x := fun p : ℝ × ℝ => (m ((p.1 : ℂ), (p.2 : ℂ))).im) (y := fun _ => 0)
    (hmc'.comp (by fun_prop) fun p hp => ⟨Or.inr ⟨p.1, hp.1, rfl⟩, Or.inr ⟨p.2, hp.2, rfl⟩⟩)
    continuousOn_const (z := fun p : ℝ × ℝ => Q ((p.1 : ℂ), (p.2 : ℂ)))
    (fun p hp => harg _ ⟨Or.inr ⟨p.1, hp.1, rfl⟩, Or.inr ⟨p.2, hp.2, rfl⟩⟩) hreal
  have h5 : (m ((x : ℂ), (x : ℂ))).im = 0 := by
    have h6 := hi' (W, x₁) ⟨hW, hx₁i⟩
    simp only at h6
    rw [h4] at h6
    have h7 := hi' (x, x) ⟨hx, hx⟩
    simp only at h7
    rw [h7]; exact h6.symm
  have h8 : Tendsto (fun y : ℂ => (m (y, y)).im) (𝓝[H] (x : ℂ)) (𝓝 (m ((x : ℂ), (x : ℂ))).im) := by
    have hxi : (x : ℂ) ∈ Hi a b := Or.inr ⟨x, hx, rfl⟩
    refine (hmc' ((x : ℂ), (x : ℂ)) ⟨hxi, hxi⟩).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · exact ((Continuous.prodMk continuous_id continuous_id).tendsto _).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with y hy using ⟨Or.inl hy, Or.inl hy⟩
  rw [h5] at h8
  refine h8.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy using hmH _ ⟨hy, hy⟩

end IGBlueprint.Lib.N29_8Fin
