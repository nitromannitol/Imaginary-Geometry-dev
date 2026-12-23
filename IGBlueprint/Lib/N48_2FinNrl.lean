import IGBlueprint.Lib.N48_2FinRid

/-!
# Node 48.2: the new sides have no arc in the real line

`co_inc`, `co_dec`: two paths with a common arc. `Cut.real_ivl`: on an interval on which the chart of the piece is real it is an increasing function.
`Tw.no_real`: there is no such interval between the two last points.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Function
open scoped Real Classical

namespace IGBlueprint.Lib.N48_2Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin
open IGBlueprint.Lib.N32_1Fin hiding CodeStep
open IGBlueprint.Lib.N34_5Fin (Geo Sites wls)

section Co
variable {x y : ℝ → ℂ} {f g : ℝ → ℝ} {a b : ℝ}

theorem co_inc (hab : a < b) (hf : ContinuousOn f (Icc a b)) (hfm : StrictMonoOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hgm : StrictMonoOn g (Icc a b)) (h : ∀ t ∈ Icc a b, x (f t) = y (g t)) : Co x y (f a) (g a) := by
  have ma : a ∈ Icc a b := left_mem_Icc.2 hab.le
  have mb : b ∈ Icc a b := right_mem_Icc.2 hab.le
  have him : f '' Icc a b = Icc (f a) (f b) := by
    refine Subset.antisymm ?_ (intermediate_value_Icc hab.le hf)
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨hfm.monotoneOn ma ht ht.1, hfm.monotoneOn ht mb ht.2⟩
  have : OrdConnected (f '' Icc a b) := by rw [him]; exact ordConnected_Icc
  let e := hfm.orderIso f (Icc a b)
  let R : ℝ → ℝ := fun r => if hr : r ∈ f '' Icc a b then g (e.symm ⟨r, hr⟩) else 0
  have hR : ∀ t (ht : t ∈ Icc a b), R (f t) = g t := fun t ht => by
    have h1 : e.symm ⟨f t, mem_image_of_mem f ht⟩ = ⟨t, ht⟩ := e.symm_apply_eq.2 rfl
    show (if hr : f t ∈ f '' Icc a b then g (e.symm ⟨f t, hr⟩) else 0) = _
    rw [dite_eq_left (mem_image_of_mem f ht), h1]
  refine ⟨f b, hfm ma mb hab, R, hR a ma, ?_, ?_, ?_⟩
  · rw [← him, continuousOn_iff_continuous_domRestrict]
    have h1 : (f '' Icc a b).domRestrict R = fun r => g (e.symm r) := by
      funext r
      show (if hr : (r : ℝ) ∈ f '' Icc a b then g (e.symm ⟨r, hr⟩) else 0) = _
      rw [dite_eq_left r.2]
    rw [h1]
    exact (continuousOn_iff_continuous_domRestrict.1 hg).comp e.symm.continuous
  · rw [← him]
    rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩ hst
    rw [hR s hs, hR t ht]
    exact hgm hs ht ((hfm.lt_iff_lt hs ht).1 hst)
  · rw [← him]
    rintro _ ⟨s, hs, rfl⟩
    rw [hR s hs, h s hs]

theorem co_dec (hab : a < b) (hf : ContinuousOn f (Icc a b)) (hfm : StrictAntiOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hgm : StrictAntiOn g (Icc a b)) (h : ∀ t ∈ Icc a b, x (f t) = y (g t)) : Co x y (f b) (g b) := by
  have hn : ∀ t ∈ Icc (-b) (-a), -t ∈ Icc a b := fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have h1 := co_inc (x := x) (y := y) (f := fun t => f (-t)) (g := fun t => g (-t)) (neg_lt_neg hab) (hf.comp continuousOn_neg hn)
    (fun s hs t ht hst => hfm (hn t ht) (hn s hs) (neg_lt_neg hst)) (hg.comp continuousOn_neg hn)
    (fun s hs t ht hst => hgm (hn t ht) (hn s hs) (neg_lt_neg hst)) fun t ht => h _ (hn t ht)
  simpa only [neg_neg] using h1

/-- The same arc in the two directions. -/
theorem co_rev (hab : a < b) (hf : ContinuousOn f (Icc a b)) (hfm : StrictMonoOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hgm : StrictAntiOn g (Icc a b)) (h : ∀ t ∈ Icc a b, x (f t) = y (g t)) : Co x (neg y) (f a) (-g a) :=
  co_inc (g := fun t => -g t) hab hf hfm hg.neg (fun s hs t ht hst => neg_lt_neg (hgm hs ht hst)) fun t ht => by
    rw [h t ht]; show _ = y (- -g t); rw [neg_neg]

end Co

/-- **Where the chart of the piece is real, it is increasing.** -/
theorem Cut.real_ivl {A : Curve} (hc : Cut A) {a b : ℝ} (h : ∀ x ∈ Ioo a b, (Fc A x).im = 0) :
    ∃ r : ℝ → ℝ, ContinuousOn r (Ioo a b) ∧ StrictMonoOn r (Ioo a b) ∧ ∀ x ∈ Ioo a b, Fc A x = r x := by
  have hconf := hc.conf
  have hlim : ∀ x ∈ Ioo a b, Tendsto (Fc A) (𝓝[H] (x : ℂ)) (𝓝 ((Fc A x).re : ℂ)) := fun x hx => by
    have h1 := hc.lim x
    rwa [show Fc A x = ((Fc A x).re : ℂ) from Complex.ext rfl (by rw [Complex.ofReal_im, h x hx])] at h1
  have hal : Along (Fc A) (Ioo a b) := by
    refine ⟨hconf.1, hconf.2.injOn, fun w hw => Fc_mem hc hw, fun x hx => ?_, fun x hx h1 => ?_⟩
    · obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 isOpen_Ioo x hx
      have hsh : ∀ {w : ℂ}, w ∈ halfDisk r → w + (x : ℂ) ∈ H := fun hw => N43_5Fin.shift_mem hw.1 x
      refine ⟨r, hr, hr, hconf.1.comp (differentiableOn_id.add_const _) fun w hw => hsh hw,
        fun w hw v hv e => add_right_cancel (hconf.2.injOn (hsh hw) (hsh hv) e), fun w hw => Fc_mem hc (hsh hw), fun y hy C hC hCc => ?_⟩
      have hy' : y + x ∈ Ioo a b := hball (by rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_right, abs_lt]; exact hy)
      have h1 : Tendsto (fun w : ℂ => w + (x : ℂ)) (𝓝[halfDisk r] (y : ℂ)) (𝓝[H] ((y + x : ℝ) : ℂ)) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, by filter_upwards [self_mem_nhdsWithin] with w hw using hsh hw⟩
        have h2 : Continuous fun w : ℂ => w + (x : ℂ) := by fun_prop
        rw [Complex.ofReal_add]
        exact (h2.tendsto _).mono_left nhdsWithin_le_nhds
      refine ((hlim _ hy').comp h1).eventually (hCc.isClosed.isOpen_compl.mem_nhds fun h3 => ?_)
      have h4 : (0 : ℝ) < ((Fc A ((y + x : ℝ) : ℂ)).re : ℂ).im := hC h3
      rw [Complex.ofReal_im] at h4; exact lt_irrefl _ h4
    · have := N43_5Fin.Two.neBot x
      exact not_tendsto_nhds_of_tendsto_atTop h1 _ (hlim x hx).norm
  obtain ⟨p, α, -, hpc, hpm, hp⟩ := exists_ivl hal
  refine ⟨p, hpc, hpm, fun x hx => ?_⟩
  have := N43_5Fin.Two.neBot x
  exact tendsto_nhds_unique (hc.lim x) ((hp x hx).1.mono_right nhdsWithin_le_nhds)

/-- An increasing function has a constant sign on a part of the interval. -/
theorem sign_part {r : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hm : StrictMonoOn r (Ioo a b)) :
    ∃ a' b', a' < b' ∧ Ioo a' b' ⊆ Ioo a b ∧ ((∀ x ∈ Ioo a' b', r x < 0) ∨ ∀ x ∈ Ioo a' b', 0 < r x) := by
  have hc : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
  rcases le_or_gt (r ((a + b) / 2)) 0 with h | h
  · have hs : Ioo a ((a + b) / 2) ⊆ Ioo a b := Ioo_subset_Ioo_right hc.2.le
    exact ⟨a, (a + b) / 2, hc.1, hs, .inl fun x hx => (hm (hs hx) hc hx.2).trans_le h⟩
  · have hs : Ioo ((a + b) / 2) b ⊆ Ioo a b := Ioo_subset_Ioo_left hc.1.le
    exact ⟨(a + b) / 2, b, hc.2, hs, .inr fun x hx => h.trans (hm hc (hs hx) hx.1)⟩

variable {k : ℝ} {u : ℂ} {q : ℕ → ℂ} {L R L' R' : ℕ → Ray} {c c' : Contour} {i m : ℕ} {l l' : Lens} {B : Curve} {ℓ : ℂ}

/-- **The chart of the piece is not real on an interval of a new side.** Here `e`, `e'` are the rays of the contour `c`. -/
theorem Tw.no_real (S : Tw k q u L R L' R' c c' i m l l' B ℓ) {e e' : ℂ → PlaneRay} (Wd : World k e e' (range q))
    (hi : ∃ n : ℤ, wls (L i) (R i) = ((e (q i)).sequence, ((e' (q i)).addIndex n).sequence))
    (hm : ∃ n : ℤ, wls (L' m) (R' m) = ((e' (q m)).sequence, ((e (q m)).addIndex n).sequence))
    {α : ℂ → ℝ} {xl xr W : ℝ} {i₀ n₀ : ℤ} (hl : (B.byLabel ℓ).endImage .left = xl)
    (hr : (B.byLabel ℓ).endImage .right = xr) (hR : Rsp (Bb l l' (q i) (q m) (B.byLabel ℓ)) α xl xr i₀ W n₀) {a b : ℝ} (hab : a < b)
    (hs : Ioo a b ⊆ Ioo xl W ∨ Ioo a b ⊆ Ioo W xr) : ¬ ∀ x ∈ Ioo a b, (Fc (B.byLabel ℓ) x).im = 0 := by
  intro h0
  obtain ⟨n, hi⟩ := hi
  obtain ⟨n', hm⟩ := hm
  have mi := mem_range_self (f := q) i
  have mm := mem_range_self (f := q) m
  obtain ⟨⟨κl, l1, l2, l3⟩, κr, r1, r2, r3⟩ := S.ride (Wd.nR _ mm) (Wd.nL _ mm) hm hl hr hR
  obtain ⟨r, s1, s2, s3⟩ := S.cut.real_ivl h0
  obtain ⟨a', b', hab', hsub, hsg⟩ := sign_part hab s2
  have hat := S.walls
  rw [hi] at hat
  obtain ⟨hok, τ, σ, w⟩ := N34_5Fin.Pin.walls_of (Wd.nL _ mi) (Wd.nR _ mi) hat
  obtain ⟨a₁, b₁, h1, hsub'⟩ : ∃ a₁ b₁, a₁ < b₁ ∧ Icc a₁ b₁ ⊆ Ioo a' b' :=
    ⟨a' + (b' - a') / 3, b' - (b' - a') / 3, by linarith, fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩⟩
  have hsa := hsub'.trans hsub
  -- the boundary values in the first disk
  have key : ∀ x ∈ Icc a₁ b₁, r x ≠ 0 → l.chartAt (q i) (exchange (pt (Fc (B.byLabel ℓ) x))) = pt (Complex.exp (l.liftMap ((-(r x)⁻¹ : ℝ) : ℂ)) + q i) := by
    intro x hx hrx
    have h2 : (r x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hrx
    rw [s3 x (hsa hx), exch_pt h2, show -((r x : ℂ))⁻¹ = ((-(r x)⁻¹ : ℝ) : ℂ) by push_cast; ring]
    refine N34_5Fin.chart_lift hok (q i) ⟨N29_7Fin.ofReal_clH _, fun h => ?_⟩
    exact neg_ne_zero.2 (inv_ne_zero hrx) (Complex.ofReal_eq_zero.1 h)
  have hrc : ContinuousOn r (Icc a₁ b₁) := s1.mono hsa
  have hrm : StrictMonoOn r (Icc a₁ b₁) := s2.mono hsa
  rcases hsg with hneg | hpos
  · -- the right wall of the first disk, outwards
    have hn : ∀ x ∈ Icc a₁ b₁, r x < 0 := fun x hx => hneg x (hsub' hx)
    have hy : ∀ x ∈ Icc a₁ b₁, (0 : ℝ) < -(r x)⁻¹ := fun x hx => neg_pos.2 (inv_lt_zero.2 (hn x hx))
    have c1 : ContinuousOn (fun x => τ (-(r x)⁻¹)) (Icc a₁ b₁) := w.rc.comp (hrc.inv₀ fun x hx => (hn x hx).ne).neg hy
    have c2 : StrictMonoOn (fun x => τ (-(r x)⁻¹)) (Icc a₁ b₁) := fun x hx y hy' hxy =>
      w.rm (hy x hx) (hy y hy') (neg_lt_neg ((inv_lt_inv_of_neg (hn y hy') (hn x hx)).2 (hrm hx hy' hxy)))
    have c3 : ∀ x ∈ Icc a₁ b₁, l.chartAt (q i) (exchange (pt (Fc (B.byLabel ℓ) x))) = pt (pth e' (q i) (τ (-(r x)⁻¹))) := fun x hx => by
      rw [key x hx (hn x hx).ne, w.right _ (hy x hx)]
      exact congrArg pt (N31_6Fin.exp_line (Wd.nR _ mi) n _)
    rcases hs with hs | hs
    · have hs' := hsa.trans hs
      have h2 : ∀ x ∈ Icc a₁ b₁, pth e' (q i) (τ (-(r x)⁻¹)) = pth e' (q m) (κl x) := fun x hx =>
        OnePoint.coe_injective ((c3 x hx).symm.trans (l3 x (hs' hx)))
      exact (Wd.cR _ mi _ mm _ _ (h2 a₁ (left_mem_Icc.2 h1.le))).norev (co_rev h1 c1 c2 (l1.mono hs') (l2.mono hs') h2)
    · have hs' := hsa.trans hs
      have h2 : ∀ x ∈ Icc a₁ b₁, pth e' (q i) (τ (-(r x)⁻¹)) = pth e (q m) (κr x) := fun x hx =>
        OnePoint.coe_injective ((c3 x hx).symm.trans (r3 x (hs' hx)))
      exact (Wd.oR _ mi _ mm _ _ (h2 a₁ (left_mem_Icc.2 h1.le))).out (co_inc h1 c1 c2 (r1.mono hs') (r2.mono hs') h2)
  · -- the left wall of the first disk, inwards
    have hn : ∀ x ∈ Icc a₁ b₁, 0 < r x := fun x hx => hpos x (hsub' hx)
    have hy : ∀ x ∈ Icc a₁ b₁, -(r x)⁻¹ < (0 : ℝ) := fun x hx => neg_neg_of_pos (inv_pos.2 (hn x hx))
    have c1 : ContinuousOn (fun x => σ (-(r x)⁻¹)) (Icc a₁ b₁) := w.lc.comp (hrc.inv₀ fun x hx => (hn x hx).ne').neg hy
    have c2 : StrictAntiOn (fun x => σ (-(r x)⁻¹)) (Icc a₁ b₁) := fun x hx y hy' hxy =>
      w.la (hy x hx) (hy y hy') (neg_lt_neg ((inv_lt_inv₀ (hn y hy') (hn x hx)).2 (hrm hx hy' hxy)))
    have c3 : ∀ x ∈ Icc a₁ b₁, l.chartAt (q i) (exchange (pt (Fc (B.byLabel ℓ) x))) = pt (pth e (q i) (σ (-(r x)⁻¹))) := fun x hx => by
      rw [key x hx (hn x hx).ne', w.left _ (hy x hx)]
      exact congrArg pt (N31_6Fin.exp_line (Wd.nL _ mi) 0 _)
    rcases hs with hs | hs
    · have hs' := hsa.trans hs
      have h2 : ∀ x ∈ Icc a₁ b₁, pth e (q i) (σ (-(r x)⁻¹)) = pth e' (q m) (κl x) := fun x hx =>
        OnePoint.coe_injective ((c3 x hx).symm.trans (l3 x (hs' hx)))
      exact (Wd.oL _ mi _ mm _ _ (h2 b₁ (right_mem_Icc.2 h1.le))).out (co_dec h1 c1 c2 (l1.mono hs') (l2.mono hs') h2)
    · have hs' := hsa.trans hs
      have h2 : ∀ x ∈ Icc a₁ b₁, pth e (q m) (κr x) = pth e (q i) (σ (-(r x)⁻¹)) := fun x hx =>
        OnePoint.coe_injective ((r3 x (hs' hx)).symm.trans (c3 x hx))
      exact (Wd.cL _ mm _ mi _ _ (h2 a₁ (left_mem_Icc.2 h1.le))).norev (co_rev h1 (r1.mono hs') (r2.mono hs') c1 c2 h2)

end IGBlueprint.Lib.N48_2Fin
