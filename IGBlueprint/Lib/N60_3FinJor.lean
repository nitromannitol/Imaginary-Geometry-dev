import IGBlueprint.Lib.N60_2FinDefs
import InteractingSLE.Foundations.Topology.ThetaCurve
import InteractingSLE.Foundations.OrientationCrosscut

/-!
# Node 60.3: two accesses of one boundary point and a path with one turn

`F` is an embedding of the open half-plane into the plane, continuous up to the boundary and at infinity, and `p` its value at infinity and
at the real point `x₀`. The image of the vertical line through `x₀` and `p` form a Jordan curve; the images of the two quadrants are on
different sides of it (`sides`). `two_access`: a path off the image of `F` which ends at `p` with one turn ends outside this curve; so on one
half-line the boundary values of `F` are inside or equal to `p`, off the last piece of the path.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology
open scoped Real

namespace IGBlueprint.Lib.N60_3Fin

open InteractingSLE.WangWu (jordanIn jordanOut)
open InteractingSLE.Foundations.ThetaCurve
open InteractingSLE.Orientation
open LQGMetric.JordanMap (IsJordanCurve)
open IGBlueprint.Lib.N60_2Fin (Turn)

/-- The line through `x₀`. -/
def ver (x₀ y : ℝ) : ℂ := x₀ + y * Complex.I

theorem ver_im (x₀ y : ℝ) : (ver x₀ y).im = y := by simp [ver]
theorem ver_re (x₀ y : ℝ) : (ver x₀ y).re = x₀ := by simp [ver]
theorem ver_cont (x₀ : ℝ) : Continuous (ver x₀) := by unfold ver; fun_prop
theorem ver_mem {x₀ y : ℝ} (hy : 0 < y) : ver x₀ y ∈ H := by show 0 < (ver x₀ y).im; rw [ver_im]; exact hy
theorem mem_clH {z : ℂ} (hz : 0 ≤ z.im) : z ∈ closure H := by
  rw [show closure H = QuantumZipper.Hbar from InteractingSLE.closure_H]; exact hz
theorem ver_inj {x₀ y y' : ℝ} (h : ver x₀ y = ver x₀ y') : y = y' := by rw [← ver_im x₀ y, h, ver_im]

variable {F : ℂ → ℂ} {p : ℂ} {x₀ : ℝ}

/-- The curve through `p`. -/
def loopJ (F : ℂ → ℂ) (p : ℂ) (x₀ : ℝ) : Set ℂ := insert p ((fun y => F (ver x₀ y)) '' Ioi 0)

theorem loop_jordan (hc : ContinuousOn F (closure H)) (hi : InjOn F H) (hp : p ∉ F '' H)
    (hlim : Tendsto F (cocompact ℂ ⊓ 𝓟 (closure H)) (𝓝 p)) (hx : F x₀ = p) : IsJordanCurve (loopJ F p x₀) := by
  have hFv : ContinuousOn (fun y => F (ver x₀ y)) (Ici 0) :=
    hc.comp (ver_cont x₀).continuousOn fun y hy => mem_clH (by rw [ver_im]; exact hy)
  have hv0 : ver x₀ 0 = x₀ := by simp [ver]
  have hne : ∀ y : ℝ, 0 < y → F (ver x₀ y) ≠ p := fun y hy e => hp ⟨_, ver_mem hy, e⟩
  have hinj : ∀ y y' : ℝ, 0 < y → 0 < y' → F (ver x₀ y) = F (ver x₀ y') → y = y' := fun y y' h h' e =>
    ver_inj (hi (ver_mem h) (ver_mem h') e)
  set a : ℝ → ℂ := fun s => F (ver x₀ s) with ha
  set b : ℝ → ℂ := fun s => if s = 0 then p else F (ver x₀ s⁻¹) with hb
  have ha0 : a 0 = p := by rw [ha]; simp only [hv0]; exact hx
  have hbs : ∀ s : ℝ, s ≠ 0 → b s = F (ver x₀ s⁻¹) := fun s hs => by simp [hb, hs]
  have hA : IsArcFrom a p (F (ver x₀ 1)) := by
    refine ⟨hFv.mono Icc_subset_Ici_self, fun s hs s' hs' e => ?_, ha0, rfl⟩
    rcases hs.1.eq_or_lt with h | h <;> rcases hs'.1.eq_or_lt with h' | h'
    · rw [← h, ← h']
    · subst h; exact absurd (e.symm.trans ha0) (hne s' h')
    · subst h'; exact absurd (e.trans ha0) (hne s h)
    · exact hinj s s' h h' e
  have hB : IsArcFrom b p (F (ver x₀ 1)) := by
    refine ⟨fun s hs => ?_, fun s hs s' hs' e => ?_, by simp [hb], by simp [hb]⟩
    · rcases hs.1.eq_or_lt with h | h
      · subst h
        have h1 : Tendsto (fun s : ℝ => F (ver x₀ s⁻¹)) (𝓝[>] 0) (𝓝 p) := by
          refine hlim.comp (tendsto_inf.2 ⟨?_, tendsto_principal.2 ?_⟩)
          · have h2 : Tendsto (fun y : ℝ => ver x₀ y) atTop (cocompact ℂ) := by
              rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
              refine tendsto_atTop_mono (fun y => ?_) tendsto_id
              have := (le_abs_self _).trans (Complex.abs_im_le_norm (ver x₀ y))
              rwa [ver_im] at this
            exact h2.comp tendsto_inv_nhdsGT_zero
          · filter_upwards [self_mem_nhdsWithin] with s hs
            exact subset_closure (ver_mem (inv_pos.2 hs))
        have h3 : ContinuousWithinAt b (Ioi 0) 0 := by
          show Tendsto b (𝓝[>] 0) (𝓝 (b 0))
          rw [show b 0 = p by simp [hb]]
          exact h1.congr' (by filter_upwards [self_mem_nhdsWithin] with s hs; exact (hbs s (ne_of_gt hs)).symm)
        exact (continuousWithinAt_Ioi_iff_Ici.1 h3).mono Icc_subset_Ici_self
      · have h1 : ContinuousAt (fun s : ℝ => F (ver x₀ s⁻¹)) s := by
          have h2 : ContinuousAt F (ver x₀ s⁻¹) := hc.continuousAt
            (mem_of_superset (QuantumZipper.isOpen_H.mem_nhds (ver_mem (inv_pos.2 h))) subset_closure)
          exact ContinuousAt.comp (f := fun s : ℝ => ver x₀ s⁻¹) h2 ((ver_cont x₀).continuousAt.comp (continuousAt_inv₀ h.ne'))
        refine (h1.congr ?_).continuousWithinAt
        filter_upwards [isOpen_ne.mem_nhds h.ne'] with s hs
        exact (hbs s hs).symm
    · rcases hs.1.eq_or_lt with h | h <;> rcases hs'.1.eq_or_lt with h' | h'
      · rw [← h, ← h']
      · subst h; rw [hbs s' h'.ne', show b 0 = p by simp [hb]] at e; exact absurd e.symm (hne _ (inv_pos.2 h'))
      · subst h'; rw [hbs s h.ne', show b 0 = p by simp [hb]] at e; exact absurd e (hne _ (inv_pos.2 h))
      · rw [hbs s h.ne', hbs s' h'.ne'] at e
        exact inv_injective (hinj _ _ (inv_pos.2 h) (inv_pos.2 h') e)
  have hJ : loopJ F p x₀ = arc a ∪ arc b := by
    apply Subset.antisymm
    · rintro _ (rfl | ⟨y, hy, rfl⟩)
      · exact Or.inl hA.left_mem
      · rcases le_total y 1 with h | h
        · exact Or.inl ⟨y, ⟨le_of_lt hy, h⟩, rfl⟩
        · refine Or.inr ⟨y⁻¹, ⟨(inv_pos.2 hy).le, inv_le_one_of_one_le₀ h⟩, ?_⟩
          rw [hbs _ (inv_pos.2 hy).ne', inv_inv]
    · rintro _ (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩)
      · rcases hs.1.eq_or_lt with h | h
        · subst h; exact Or.inl ha0
        · exact Or.inr ⟨s, h, rfl⟩
      · rcases hs.1.eq_or_lt with h | h
        · subst h; exact Or.inl (by simp [hb])
        · exact Or.inr ⟨s⁻¹, inv_pos.2 h, (hbs s h.ne').symm⟩
  rw [hJ]
  refine isJordanCurve_arc_union hA hB ?_
  rintro _ ⟨⟨s, hs, rfl⟩, s', hs', e⟩
  rcases hs.1.eq_or_lt with h | h
  · subst h; exact Or.inl ha0
  rcases hs'.1.eq_or_lt with h' | h'
  · subst h'; exact Or.inl (by rw [← e]; simp [hb])
  rw [hbs s' h'.ne'] at e
  have h1 := hinj _ _ (inv_pos.2 h') h e
  have h2 : 1 ≤ s := h1 ▸ (one_le_inv₀ h').2 hs'.2
  exact Or.inr (by rw [show s = 1 from le_antisymm hs.2 h2]; rfl)

/-- A quadrant beside the line. -/
def quad (σ x₀ : ℝ) : Set ℂ := {z | 0 < σ * (z.re - x₀)} ∩ H

theorem quad_conn (σ x₀ : ℝ) : IsPreconnected (quad σ x₀) := by
  refine (Convex.inter ?_ (convex_halfSpace_im_gt 0)).isPreconnected
  have h : IsLinearMap ℝ fun z : ℂ => σ * z.re := ⟨fun a b => by simp; ring, fun c a => by simp; ring⟩
  have := convex_halfSpace_gt h (σ * x₀)
  have e : {z : ℂ | 0 < σ * (z.re - x₀)} = {w : ℂ | σ * x₀ < σ * w.re} := by
    ext z; show 0 < σ * (z.re - x₀) ↔ σ * x₀ < σ * z.re; rw [mul_sub, sub_pos]
  rw [e]; exact this

theorem quad_off (hi : InjOn F H) (hp : p ∉ F '' H) (σ : ℝ) : F '' quad σ x₀ ⊆ (loopJ F p x₀)ᶜ := by
  rintro _ ⟨z, hz, rfl⟩ (h | ⟨y, hy, h⟩)
  · exact hp ⟨z, hz.2, h⟩
  · have h1 := hi (ver_mem hy) hz.2 h
    have h2 : 0 < σ * (z.re - x₀) := hz.1
    rw [← h1, ver_re, sub_self, mul_zero] at h2
    exact lt_irrefl _ h2

/-- **The two quadrants are on different sides.** -/
theorem sides (hc : ContinuousOn F (closure H)) (hi : InjOn F H) (hV : IsOpen (F '' H)) (hp : p ∉ F '' H)
    (hlim : Tendsto F (cocompact ℂ ⊓ 𝓟 (closure H)) (𝓝 p)) (hx : F x₀ = p) : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      F '' quad σ x₀ ⊆ jordanIn (loopJ F p x₀) ∧ F '' quad (-σ) x₀ ⊆ jordanOut (loopJ F p x₀) := by
  have hJ := loop_jordan hc hi hp hlim hx
  have hq : ∀ σ : ℝ, F '' quad σ x₀ ⊆ jordanIn (loopJ F p x₀) ∨ F '' quad σ x₀ ⊆ jordanOut (loopJ F p x₀) := fun σ =>
    subset_jordanIn_or_subset_jordanOut hJ ((quad_conn σ x₀).image _ (hc.mono fun z hz => subset_closure hz.2)) (quad_off hi hp σ)
  have hmem : F (ver x₀ 1) ∈ loopJ F p x₀ := Or.inr ⟨1, one_pos (α := ℝ), rfl⟩
  have hcov : ∀ w ∈ F '' H, w ∉ loopJ F p x₀ → w ∈ F '' quad 1 x₀ ∪ F '' quad (-1) x₀ := by
    rintro _ ⟨z, hz, rfl⟩ hn
    rcases lt_trichotomy z.re x₀ with h | h | h
    · exact Or.inr ⟨z, ⟨by show 0 < -1 * (z.re - x₀); linarith, hz⟩, rfl⟩
    · refine absurd (Or.inr ⟨z.im, hz, ?_⟩) hn
      show F (ver x₀ z.im) = F z
      rw [← h]; congr 1; exact Complex.ext (by simp [ver]) (by simp [ver])
    · exact Or.inl ⟨z, ⟨by show 0 < 1 * (z.re - x₀); linarith, hz⟩, rfl⟩
  have hin := InteractingSLE.WangWu.mem_closure_jordanIn hJ hmem
  have hout := InteractingSLE.WangWu.mem_closure_jordanOut hJ hmem
  have hVm := hV.mem_nhds (mem_image_of_mem F (ver_mem (x₀ := x₀) one_pos))
  obtain ⟨w, hw, hwi⟩ := mem_closure_iff_nhds.1 hin _ hVm
  obtain ⟨w', hw', hwo⟩ := mem_closure_iff_nhds.1 hout _ hVm
  have hd := InteractingSLE.WangWu.disjoint_jordanIn_jordanOut (loopJ F p x₀)
  rcases hq 1 with h1 | h1 <;> rcases hq (-1) with h2 | h2
  · rcases hcov w' hw' hwo.1 with h | h
    exacts [(disjoint_left.1 hd (h1 h) hwo).elim, (disjoint_left.1 hd (h2 h) hwo).elim]
  · exact ⟨1, Or.inl rfl, h1, h2⟩
  · exact ⟨-1, Or.inr rfl, h2, by rw [neg_neg]; exact h1⟩
  · rcases hcov w hw hwi.1 with h | h
    exacts [(disjoint_left.1 hd hwi (h1 h)).elim, (disjoint_left.1 hd hwi (h2 h)).elim]

/-- **Two accesses and one turn.** -/
theorem two_access (hc : ContinuousOn F (closure H)) (hi : InjOn F H) (hV : IsOpen (F '' H)) (hp : p ∉ F '' H)
    (hlim : Tendsto F (cocompact ℂ ⊓ 𝓟 (closure H)) (𝓝 p)) (hx : F x₀ = p) (hreal : ∀ y : ℝ, F y ∉ F '' H) (h0 : (0 : ℂ) ∈ F '' H)
    {γ θ : ℝ → ℂ} (hγ : ContinuousOn γ (Icc 0 1)) (hγV : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∉ F '' H) (hγ1 : γ 1 = p)
    (hθ : ContinuousOn θ (Icc 0 1)) (hexp : ∀ t ∈ Icc (0 : ℝ) 1, Complex.exp (θ t) = γ t) (hT : Turn γ θ) :
    ∃ s₁ ∈ Ico (0 : ℝ) 1, ∃ K : Set ℂ, p ∉ K ∧ (∀ s ∈ Ioo s₁ 1, γ s ∉ K) ∧
      ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ y : ℝ, 0 < σ * (y - x₀) → F y = p ∨ F y ∈ K := by
  have hJ := loop_jordan hc hi hp hlim hx
  obtain ⟨σ, hσ, hin, hout⟩ := sides hc hi hV hp hlim hx
  set J := loopJ F p x₀ with hJd
  have hpJ : p ∈ J := Or.inl rfl
  have hd := InteractingSLE.WangWu.disjoint_jordanIn_jordanOut J
  -- the last visit before the end
  obtain ⟨s₀, hs₀, hsp, hst⟩ := hT.ends
  have hturn : θ 1 ≠ θ s₀ := fun e => by
    have h2 := Complex.two_pi_I_ne_zero
    rcases hst with h | h
    · exact h2 (by linear_combination e - h)
    · exact h2 (by linear_combination h - e)
  have hSc : IsCompact {s ∈ Icc (0 : ℝ) 1 | θ s = θ s₀} := by
    have := hθ.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_singleton (x := θ s₀))
    exact isCompact_Icc.of_isClosed_subset this fun s hs => hs.1
  obtain ⟨s₁, ⟨hs₁, hθ₁⟩, hmax⟩ := hSc.exists_isGreatest ⟨s₀, ⟨hs₀.1, hs₀.2.le⟩, rfl⟩
  have hs₁1 : s₁ < 1 := lt_of_le_of_ne hs₁.2 fun e => hturn (e ▸ hθ₁)
  have hγs₁ : γ s₁ = p := by rw [← hexp s₁ hs₁, hθ₁, hexp s₀ ⟨hs₀.1, hs₀.2.le⟩, hsp, hγ1]
  have hoff : ∀ s ∈ Ioo s₁ 1, γ s ≠ p := fun s hs e => by
    have h1 := hT.same s ⟨hs₁.1.trans hs.1.le, hs.2⟩ s₀ hs₀ (e.trans (hsp.trans hγ1).symm)
    exact absurd (hmax ⟨⟨hs₁.1.trans hs.1.le, hs.2.le⟩, h1⟩) (not_le.2 hs.1)
  have hsubI : Ioo s₁ 1 ⊆ Icc (0 : ℝ) 1 := fun s hs => ⟨hs₁.1.trans hs.1.le, hs.2.le⟩
  have hpiece : γ '' Ioo s₁ 1 ⊆ Jᶜ := by
    rintro _ ⟨s, hs, rfl⟩ (h | ⟨y, hy, h⟩)
    · exact hoff s hs h
    · exact hγV s (hsubI hs) ⟨_, ver_mem hy, h⟩
  have hquad : ∀ y : ℝ, 0 < σ * (y - x₀) → F y = p ∨ F y ∈ jordanIn J := fun y hy => by
    have h1 : F y ∈ closure (F '' quad σ x₀) := by
      have h2 : (y : ℂ) ∈ closure (quad σ x₀) := by
        have h3 : Tendsto (fun s : ℝ => ver y s) (𝓝[>] 0) (𝓝 (y : ℂ)) := by
          have := (ver_cont y).tendsto 0
          rw [show ver y 0 = (y : ℂ) by simp [ver]] at this
          exact this.mono_left nhdsWithin_le_nhds
        refine mem_closure_of_tendsto h3 ?_
        filter_upwards [self_mem_nhdsWithin] with s hs
        exact ⟨by show 0 < σ * ((ver y s).re - x₀); rw [ver_re]; exact hy, ver_mem hs⟩
      exact ((hc y (mem_clH (by simp))).mono fun z hz => subset_closure hz.2).mem_closure_image h2
    have h4 := closure_mono hin h1
    rw [InteractingSLE.WangWu.closure_jordanIn hJ] at h4
    rcases h4 with h | h
    · exact Or.inr h
    · rcases h with h | ⟨v, hv, h⟩
      · exact Or.inl h
      · exact absurd ⟨_, ver_mem hv, h⟩ (hreal y)
  rcases subset_jordanIn_or_subset_jordanOut hJ (isPreconnected_Ioo.image _ (hγ.mono hsubI)) hpiece with h | h
  · -- the last loop is inside: no turn
    exfalso
    set α : ℝ → ℝ := fun t => s₁ + (1 - s₁) * t with hα
    have hαI : ∀ t ∈ Icc (0 : ℝ) 1, α t ∈ Icc (0 : ℝ) 1 := fun t ht =>
      ⟨by have := hs₁.1; have := mul_nonneg (sub_nonneg.2 hs₁.2) ht.1; simp only [hα]; linarith,
        by have := mul_le_mul_of_nonneg_left ht.2 (sub_nonneg.2 hs₁.2); simp only [hα]; linarith⟩
    have hαc : ContinuousOn α (Icc 0 1) := by rw [hα]; fun_prop
    have ho0 : α 0 = s₁ := by simp [hα]
    have ho1 : α 1 = 1 := by simp [hα]
    have hlc : ContinuousOn (γ ∘ α) (Icc 0 1) := hγ.comp hαc hαI
    have hl : (γ ∘ α) 0 = (γ ∘ α) 1 := by simp only [Function.comp, ho0, ho1, hγs₁, hγ1]
    have himg : (γ ∘ α) '' Icc 0 1 ⊆ J ∪ jordanIn J := by
      rintro _ ⟨t, ht, rfl⟩
      rcases ht.1.eq_or_lt with h1 | h1
      · subst h1; exact Or.inl (by simp only [Function.comp, ho0, hγs₁]; exact hpJ)
      rcases ht.2.eq_or_lt with h2 | h2
      · subst h2; exact Or.inl (by simp only [Function.comp, ho1, hγ1]; exact hpJ)
      · refine Or.inr (h ⟨α t, ⟨?_, ?_⟩, rfl⟩)
        · have := mul_pos (sub_pos.2 hs₁1) h1; simp only [hα]; linarith
        · have := mul_lt_mul_of_pos_left h2 (sub_pos.2 hs₁1); simp only [hα]; linarith
    have hv : (ver (x₀ - σ) 1) ∈ quad (-σ) x₀ := by
      refine ⟨?_, ver_mem one_pos⟩
      show 0 < -σ * ((ver (x₀ - σ) 1).re - x₀)
      rw [ver_re]; rcases hσ with rfl | rfl <;> norm_num
    have h1 := windNum_eq_zero_of_mem_jordanOut hlc hl himg (hout (mem_image_of_mem F hv))
    have hdis : Disjoint (F '' H) ((γ ∘ α) '' Icc 0 1) := disjoint_right.2 (by
      rintro _ ⟨t, ht, rfl⟩; exact hγV _ (hαI t ht))
    have h2 := windNum_eq_of_isPreconnected hlc hl
      (((convex_halfSpace_im_gt 0).isPreconnected).image _ (hc.mono subset_closure)) hdis h0 (mem_image_of_mem F hv.2)
    have h3 := windNum_spec hlc (w := 0) (fun t ht e => disjoint_right.1 hdis (mem_image_of_mem _ ht) (by rw [e]; exact h0)) hl
      (L := θ ∘ α) (hθ.comp hαc hαI) fun t ht => by rw [sub_zero]; exact hexp _ (hαI t ht)
    rw [h2, h1] at h3
    simp only [Function.comp, ho0, ho1, hθ₁, Int.cast_zero, zero_mul] at h3
    exact hturn (sub_eq_zero.1 h3)
  · exact ⟨s₁, ⟨hs₁.1, hs₁1⟩, jordanIn J, fun h1 => h1.1 hpJ, fun s hs h1 => disjoint_left.1 hd h1 (h (mem_image_of_mem _ hs)), σ, hσ, hquad⟩

end IGBlueprint.Lib.N60_3Fin
