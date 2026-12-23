import IGBlueprint.Lib.N79_1FedPsdPts

/-!
# `DoorList` of node 79.1: closed half discs and the enclosing lemma

`enclose`: let `f` and `g` be two charts at the same wall. If the image under `g` of a closed half disc `N` does not meet the image under `f` of the round side of
a closed half disc `N'`, and one inner point of `N` goes into the image of `N'`, then the image of `N` is contained in the image of `N'`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N79_1FedDrl

/-- The closed half disc of radius `r` about the real point `x`. -/
def hn (x r : ℝ) : Set ℂ := {ζ | 0 ≤ ζ.im ∧ ‖ζ - (x : ℂ)‖ ≤ r}

/-- The open half disc of radius `r` about the real point `x`. -/
def ho (x r : ℝ) : Set ℂ := {ζ | 0 < ζ.im ∧ ‖ζ - (x : ℂ)‖ < r}

variable {x r s : ℝ}

theorem hn_closed : IsClosed (hn x r) :=
  (isClosed_le continuous_const Complex.continuous_im).inter (isClosed_le (continuous_id.sub continuous_const).norm continuous_const)

theorem hn_compact : IsCompact (hn x r) :=
  (isCompact_closedBall (x : ℂ) r).of_isClosed_subset hn_closed fun _ h => mem_closedBall_iff_norm.2 h.2

theorem ho_open : IsOpen (ho x r) :=
  (isOpen_lt continuous_const Complex.continuous_im).inter (isOpen_lt (continuous_id.sub continuous_const).norm continuous_const)

theorem ho_sub : ho x r ⊆ hn x r := fun _ h => ⟨h.1.le, h.2.le⟩

theorem hn_mono (h : r ≤ s) : hn x r ⊆ hn x s := fun _ hz => ⟨hz.1, hz.2.trans h⟩

/-- The open half disc with its round side. -/
def hr (x r : ℝ) : Set ℂ := {ζ | 0 < ζ.im ∧ ‖ζ - (x : ℂ)‖ ≤ r}

theorem hr_convex : Convex ℝ (hr x r) := by
  have h1 : Convex ℝ {ζ : ℂ | 0 < ζ.im} := convex_halfSpace_im_gt 0
  have h2 : hr x r = {ζ : ℂ | 0 < ζ.im} ∩ closedBall (x : ℂ) r := by
    ext ζ; simp only [hr, mem_ofPred_eq, mem_inter_iff, mem_closedBall_iff_norm]
  rw [h2]; exact h1.inter (convex_closedBall _ _)

theorem mid_mem (h : 0 < s) (hsr : s < r) : (x : ℂ) + s * Complex.I ∈ ho x r := by
  refine ⟨by simpa using h, ?_⟩
  rw [add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h]; exact hsr

theorem hn_closure (hr0 : 0 < r) : hn x r ⊆ closure (hr x r) := by
  intro ζ hζ
  set p : ℂ := (x : ℂ) + (r / 2 : ℝ) * Complex.I with hp
  have hpm : p ∈ ho x r := mid_mem (by linarith) (by linarith)
  have h1 : Tendsto (fun t : ℝ => ζ + t * (p - ζ)) (𝓝[>] 0) (𝓝 ζ) := by
    have : Continuous fun t : ℝ => ζ + t * (p - ζ) := by fun_prop
    have h := this.tendsto 0
    simp only [Complex.ofReal_zero, zero_mul, add_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto h1 ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with t ht
  have e1 : (ζ + t * (p - ζ)).im = (1 - t) * ζ.im + t * p.im := by simp; ring
  have e2 : ζ + t * (p - ζ) - x = ((1 - t : ℝ) : ℂ) * (ζ - x) + (t : ℂ) * (p - x) := by push_cast; ring
  refine ⟨?_, ?_⟩
  · rw [e1]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith [ht.2]) hζ.1) (mul_pos ht.1 hpm.1)
  · rw [e2]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos ht.1, abs_of_pos (by linarith [ht.2])]
    nlinarith [hζ.2, hpm.2.le, ht.1, ht.2]

/-- **The enclosing lemma.** -/
theorem enclose {f g : ℂ → ℂ} {K : Set ℂ} (hs : 0 < s) (hf : ContinuousOn f (hn x r)) (hfo : IsOpen (f '' ho x r))
    (hfw : ∀ ζ ∈ hn x r, ζ.im = 0 → f ζ ∈ K) (hg : ContinuousOn g (hn x s)) (hgr : ∀ ζ ∈ hn x s, 0 < ζ.im → g ζ ∉ K)
    (hne : ∀ ζ ∈ hn x s, ∀ w ∈ hn x r, ‖w - (x : ℂ)‖ = r → f w ≠ g ζ) {ζ₀ : ℂ} (h0 : ζ₀ ∈ ho x s) (h1 : g ζ₀ ∈ f '' ho x r) :
    g '' hn x s ⊆ f '' hn x r := by
  have hsub : hr x s ⊆ hn x s := fun _ h => ⟨h.1.le, h.2⟩
  have hcl : IsClosed (f '' hn x r) := (hn_compact.image_of_continuousOn hf).isClosed
  have h2 : g '' hr x s ⊆ f '' ho x r := by
    refine (hr_convex.isPreconnected.image g (hg.mono hsub)).subset_of_closure_inter_subset hfo ⟨g ζ₀, ⟨ζ₀, ⟨h0.1, h0.2.le⟩, rfl⟩, h1⟩ ?_
    rintro _ ⟨hy, ζ, hζ, rfl⟩
    obtain ⟨w, hw, e⟩ := closure_minimal (image_mono ho_sub) hcl hy
    have hw1 : 0 < w.im := lt_of_le_of_ne hw.1 fun h => hgr ζ (hsub hζ) hζ.1 (e ▸ hfw w hw h.symm)
    have hw2 : ‖w - (x : ℂ)‖ < r := lt_of_le_of_ne hw.2 fun h => hne ζ (hsub hζ) w hw h e
    exact ⟨w, ⟨hw1, hw2⟩, e⟩
  have h3 : closure (hr x s) = hn x s := (closure_minimal hsub hn_closed).antisymm (hn_closure hs)
  calc g '' hn x s = g '' closure (hr x s) := by rw [h3]
    _ ⊆ closure (g '' hr x s) := ContinuousOn.image_closure (by rw [h3]; exact hg)
    _ ⊆ f '' hn x r := closure_minimal (h2.trans (image_mono ho_sub)) hcl

/-- The image of a round side has a positive distance from the image of a smaller half disc. -/
theorem gap {f : ℂ → ℂ} {a b R : ℝ} (ha : 0 ≤ a) (hab : a < b) (hbR : b ≤ R) (hf : ContinuousOn f (hn x R)) (hi : InjOn f (hn x R)) :
    ∃ η > 0, ∀ ζ ∈ hn x a, ∀ w ∈ hn x b, ‖w - (x : ℂ)‖ = b → η ≤ ‖f w - f ζ‖ := by
  set S : Set ℂ := hn x b ∩ {w | ‖w - (x : ℂ)‖ = b} with hS
  have hSc : IsCompact S := hn_compact.inter_right (isClosed_eq (continuous_id.sub continuous_const).norm continuous_const)
  have hSR : S ⊆ hn x R := inter_subset_left.trans (hn_mono hbR)
  have haR : hn x a ⊆ hn x R := hn_mono (hab.le.trans hbR)
  have hne : (hn x a ×ˢ S).Nonempty := by
    have h0b : ‖((x + b : ℝ) : ℂ) - x‖ = b := by
      rw [← Complex.ofReal_sub, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (ha.trans hab.le)]
    exact ⟨((x : ℂ), ((x + b : ℝ) : ℂ)), ⟨by simp, by simpa using ha⟩, ⟨by simp, h0b.le⟩, h0b⟩
  have hc : ContinuousOn (fun p : ℂ × ℂ => ‖f p.2 - f p.1‖) (hn x a ×ˢ S) :=
    ((hf.comp continuousOn_snd fun p hp => hSR hp.2).sub (hf.comp continuousOn_fst fun p hp => haR hp.1)).norm
  obtain ⟨⟨ζ, w⟩, ⟨h1, h2⟩, hmin⟩ := (hn_compact.prod hSc).exists_isMinOn hne hc
  refine ⟨‖f w - f ζ‖, norm_pos_iff.2 (sub_ne_zero.2 fun e => ?_), fun ζ' h1' w' h2' e' => hmin (show (ζ', w') ∈ hn x a ×ˢ S from ⟨h1', h2', e'⟩)⟩
  have : w = ζ := hi (hSR h2) (haR h1) e
  have h3 := h1.2; have h4 : ‖w - (x : ℂ)‖ = b := h2.2
  rw [← this, h4] at h3
  linarith

end IGBlueprint.Lib.N79_1FedDrl
