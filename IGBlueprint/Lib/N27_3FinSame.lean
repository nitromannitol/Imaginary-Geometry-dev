import IGBlueprint.Lib.N27_3FinArg

/-!
# Node 27.3: the sides of an arc do not depend on the flattening

`same_side`: let `F` be a plane homeomorphism and `g` a local map, both with a pair lift, which carry
the same arc to increasing real arcs through zero. Then near the base point `F z` and `g z` lie in the
same open half-plane. With `g = f ∘ φ` this compares two flattenings, and it transports sides through
a conformal chart `φ`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N27_3Fin

open IGBlueprint

/-- Increasing real image of an arc through zero. -/
structure Straight (g : ℂ → ℂ) (α : ℝ → ℂ) (s d : ℝ) : Prop where
  pos : 0 < d
  zero : g (α s) = 0
  mono : StrictMonoOn (fun u => (g (α u)).re) (Icc (s - d) (s + d))
  real : ∀ u ∈ Icc (s - d) (s + d), (g (α u)).im = 0

namespace Straight

variable {g : ℂ → ℂ} {α : ℝ → ℂ} {s d : ℝ}

theorem shrink (h : Straight g α s d) {d' : ℝ} (h0 : 0 < d') (h1 : d' ≤ d) : Straight g α s d' :=
  have hs : Icc (s - d') (s + d') ⊆ Icc (s - d) (s + d) := Icc_subset_Icc (by linarith) (by linarith)
  ⟨h0, h.zero, h.mono.mono hs, fun u hu => h.real u (hs hu)⟩

theorem mid (h : Straight g α s d) : s ∈ Icc (s - d) (s + d) :=
  ⟨by linarith [h.pos], by linarith [h.pos]⟩

theorem diff_pos (h : Straight g α s d) {u w : ℝ} (hu : u ∈ Icc (s - d) (s + d))
    (hw : w ∈ Icc (s - d) (s + d)) (huw : u < w) :
    ∃ r : ℝ, 0 < r ∧ g (α w) - g (α u) = (r : ℂ) := by
  refine ⟨(g (α w)).re - (g (α u)).re, sub_pos.2 (h.mono hu hw huw), Complex.ext (by simp) ?_⟩
  simp [h.real u hu, h.real w hw]

theorem forward (h : Straight g α s d) {w : ℝ} (hw : w ∈ Icc (s - d) (s + d)) (h1 : s < w) :
    ∃ r : ℝ, 0 < r ∧ g (α w) = (r : ℂ) := by
  obtain ⟨r, hr, he⟩ := h.diff_pos h.mid hw h1
  exact ⟨r, hr, by rw [← he, h.zero, sub_zero]⟩

theorem backward (h : Straight g α s d) {w : ℝ} (hw : w ∈ Icc (s - d) (s + d)) (h1 : w < s) :
    ∃ r : ℝ, 0 < r ∧ g (α w) = -(r : ℂ) := by
  obtain ⟨r, hr, he⟩ := h.diff_pos hw h.mid h1
  exact ⟨r, hr, by rw [← he, h.zero, zero_sub, neg_neg]⟩

/-- A global homeomorphism that straightens the arc is real, near the base point, only on the arc. -/
theorem on_arc {F : ℂ ≃ₜ ℂ} (h : Straight F α s d) (hα : ContinuousOn α (Icc (s - d) (s + d))) :
    ∀ᶠ z in 𝓝 (α s), (F z).im = 0 → z ∈ α '' Icc (s - d) (s + d) := by
  have hd := h.pos
  have hl : (s - d) ∈ Icc (s - d) (s + d) := ⟨le_rfl, by linarith⟩
  have hr : (s + d) ∈ Icc (s - d) (s + d) := ⟨by linarith, le_rfl⟩
  have h0 : (F (α s)).re = 0 := by rw [h.zero]; rfl
  have h1 : (F (α (s - d))).re < 0 := h0 ▸ h.mono hl h.mid (by linarith)
  have h2 : 0 < (F (α (s + d))).re := h0 ▸ h.mono h.mid hr (by linarith)
  have hc : ContinuousAt (fun z => (F z).re) (α s) :=
    (Complex.continuous_re.comp F.continuous).continuousAt
  have h3 : ∀ᶠ z in 𝓝 (α s), (F z).re ∈ Ioo (F (α (s - d))).re (F (α (s + d))).re :=
    hc.eventually_mem (Ioo_mem_nhds (by show _ < (F (α s)).re; rw [h0]; exact h1)
      (by show (F (α s)).re < _; rw [h0]; exact h2))
  filter_upwards [h3] with z hz him
  have hc' : ContinuousOn (fun u => (F (α u)).re) (Icc (s - d) (s + d)) :=
    (Complex.continuous_re.comp F.continuous).comp_continuousOn hα
  obtain ⟨u, hu, hue⟩ := intermediate_value_Icc (by linarith : s - d ≤ s + d) hc'
    ⟨hz.1.le, hz.2.le⟩
  exact ⟨u, hu, F.injective (Complex.ext hue (by rw [h.real u hu, him]))⟩

end Straight

variable {F : ℂ ≃ₜ ℂ} {L₁ L₂ : ℂ → ℂ → ℝ} {g : ℂ → ℂ} {U : Set ℂ} {α : ℝ → ℂ} {s d : ℝ}

theorem shift_arg (h₁ : PairLift univ F L₁) (h₂ : PairLift U g L₂) {z w : ℂ} (hz : z ∈ U)
    (hw : w ∈ U) {A : ℝ} (hA : ArgOf A (F w - F z)) :
    ArgOf (A + (L₂ z w - L₁ z w)) (g w - g z) := by
  have hzw : z ≠ w := fun e => hA.1 (by rw [e, sub_self])
  have hx := argOf_arg (sub_ne_zero.2 hzw.symm)
  obtain ⟨j, hj⟩ := argOf_diff hA (pairLift_add h₁ (mem_univ z) (mem_univ w) hx)
  have h := argOf_add_turn (pairLift_add h₂ hz hw hx) j
  convert h using 1
  linarith

/-- On the arc the two lifts differ by one constant number of turns. -/
theorem arc_turn (h₁ : PairLift univ F L₁) (h₂ : PairLift U g L₂) (hF : Straight F α s d)
    (hG : Straight g α s d) (hα : ContinuousOn α (Icc (s - d) (s + d)))
    (hαU : MapsTo α (Icc (s - d) (s + d)) U) :
    ∃ m : ℤ, ∀ w ∈ Icc (s - d) (s + d), w ≠ s → L₂ (α s) (α w) - L₁ (α s) (α w) = m * fullTurn := by
  have hd := hF.pos
  set K := Icc (s - d) (s + d)
  have hinj : ∀ u ∈ K, ∀ w ∈ K, u < w → α u ≠ α w := fun u hu w hw h e => by
    obtain ⟨r, hr, he⟩ := hF.diff_pos hu hw h
    rw [e, sub_self] at he
    exact hr.ne (by exact_mod_cast he)
  have hT : IsPreconnected (secantDomain K) := by
    have : Convex ℝ (secantDomain K) := by
      intro p hp q hq a b ha hb hab
      refine ⟨convex_Icc _ _ hp.1 hq.1 ha hb hab, convex_Icc _ _ hp.2.1 hq.2.1 ha hb hab, ?_⟩
      have h1 := hp.2.2
      have h2 := hq.2.2
      show a * p.1 + b * q.1 < a * p.2 + b * q.2
      rcases ha.eq_or_lt with rfl | ha'
      · have : b = 1 := by linarith
        subst this; linarith
      · nlinarith [mul_le_mul_of_nonneg_left h2.le hb]
    exact this.isPreconnected
  let D : ℝ × ℝ → ℝ := fun q => L₂ (α q.1) (α q.2) - L₁ (α q.1) (α q.2)
  have hpair : ContinuousOn (fun q : ℝ × ℝ => (α q.1, α q.2)) (secantDomain K) :=
    (hα.comp continuousOn_fst fun q hq => hq.1).prodMk
      (hα.comp continuousOn_snd fun q hq => hq.2.1)
  have hD : ContinuousOn D (secantDomain K) :=
    (h₂.1.comp hpair fun q hq => ⟨hαU hq.1, hαU hq.2.1, hinj _ hq.1 _ hq.2.1 hq.2.2⟩).sub
      (h₁.1.comp hpair fun q hq => ⟨mem_univ _, mem_univ _, hinj _ hq.1 _ hq.2.1 hq.2.2⟩)
  have hint : ∀ q ∈ secantDomain K, ∃ j : ℤ, D q = j * fullTurn := by
    intro q hq
    obtain ⟨r, hr, he⟩ := hF.diff_pos hq.1 hq.2.1 hq.2.2
    obtain ⟨r', hr', he'⟩ := hG.diff_pos hq.1 hq.2.1 hq.2.2
    have h3 := shift_arg h₁ h₂ (hαU hq.1) (hαU hq.2.1) (he ▸ argOf_of_pos hr)
    rw [he', zero_add] at h3
    obtain ⟨j, hj⟩ := argOf_diff h3 (argOf_of_pos hr')
    exact ⟨j, by rw [← hj, sub_zero]⟩
  have hs1 : ((s, s + d) : ℝ × ℝ) ∈ secantDomain K :=
    ⟨hF.mid, ⟨by linarith, le_rfl⟩, by simp [hd]⟩
  obtain ⟨m, hm⟩ := hint _ hs1
  refine ⟨m, fun w hw hws => ?_⟩
  rcases lt_or_gt_of_ne hws with h | h
  · have h1 : ((w, s) : ℝ × ℝ) ∈ secantDomain K := ⟨hw, hF.mid, h⟩
    have h2 := N29_1.connected_turn_constant hT hD hint h1 hs1
    have hne := hinj w hw s hF.mid h
    rw [(h₂.2 _ (hαU hF.mid) _ (hαU hw) hne.symm).2, (h₁.2 _ (mem_univ _) _ (mem_univ _) hne.symm).2,
      ← hm]
    exact h2
  · have h1 : ((s, w) : ℝ × ℝ) ∈ secantDomain K := ⟨hF.mid, hw, h⟩
    rw [← hm]
    exact N29_1.connected_turn_constant hT hD hint h1 hs1

theorem upper_side (h₁ : PairLift univ F L₁) (h₂ : PairLift U g L₂) (hU : U ∈ 𝓝 (α s))
    (hg : ContinuousOn g U) (hF : Straight F α s d) (hG : Straight g α s d)
    (hα : ContinuousOn α (Icc (s - d) (s + d)))
    (hreal : ∀ᶠ z in 𝓝 (α s), (g z).im = 0 → (F z).im = 0) :
    ∀ᶠ z in 𝓝 (α s), 0 < (F z).im → 0 < (g z).im := by
  have hd := hF.pos
  have hαs : ContinuousAt α s := hα.continuousAt (Icc_mem_nhds (by linarith) (by linarith))
  -- a smaller arc inside `U`
  obtain ⟨d', hd', hdU⟩ : ∃ d' > 0, d' ≤ d ∧ MapsTo α (Icc (s - d') (s + d')) U := by
    obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.1 (hαs hU)
    refine ⟨min d (ε / 2), lt_min hd (by linarith), min_le_left _ _, fun u hu => hεU ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hu.1, hu.2, min_le_right d (ε / 2)]
  have hsub : Icc (s - d') (s + d') ⊆ Icc (s - d) (s + d) :=
    Icc_subset_Icc (by linarith [hdU.1]) (by linarith [hdU.1])
  obtain ⟨m, hm⟩ := arc_turn h₁ h₂ (hF.shrink hd' hdU.1) (hG.shrink hd' hdU.1) (hα.mono hsub) hdU.2
  -- a disc in the flattened plane
  have hgood : F.symm ⁻¹' (U ∩ {z | (g z).im = 0 → (F z).im = 0}) ∈ 𝓝 (0 : ℂ) := by
    refine F.symm.continuous.continuousAt ?_
    rw [show F.symm 0 = α s by rw [← hF.zero, F.symm_apply_apply]]
    exact inter_mem hU hreal
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1 hgood
  have hzU : ∀ w ∈ ball (0 : ℂ) ρ, F.symm w ∈ U := fun w hw => (hball hw).1
  have hgc : ∀ w ∈ ball (0 : ℂ) ρ, ContinuousAt (fun w => (g (F.symm w)).im) w := by
    intro w hw
    have h1 : U ∈ 𝓝 (F.symm w) := by
      refine mem_of_superset ((F.symm.isOpenMap _
        (Metric.isOpen_ball (x := (0 : ℂ)) (ε := ρ))).mem_nhds ⟨w, hw, rfl⟩) ?_
      rintro _ ⟨v, hv, rfl⟩
      exact hzU v hv
    exact Complex.continuous_im.continuousAt.comp ((hg.continuousAt h1).comp F.symm.continuous.continuousAt)
  have key : ∀ w ∈ ball (0 : ℂ) ρ, 0 < w.im → 0 < (g (F.symm w)).im := by
    by_contra! hcon
    obtain ⟨w₀, hw₀, hw₀i, hneg⟩ := hcon
    have hne : ∀ w ∈ ball (0 : ℂ) ρ, 0 < w.im → (g (F.symm w)).im ≠ 0 := by
      intro w hw hwi h0
      have := (hball hw).2 h0
      rw [F.apply_symm_apply] at this
      exact hwi.ne' this
    have hopen : IsPreconnected (ball (0 : ℂ) ρ ∩ {w : ℂ | 0 < w.im}) :=
      ((convex_ball _ _).inter (convex_halfSpace_im_gt 0)).isPreconnected
    have hlow : ∀ w ∈ ball (0 : ℂ) ρ, 0 < w.im → (g (F.symm w)).im < 0 := by
      intro w hw hwi
      by_contra! h
      obtain ⟨v, hv, hv0⟩ := hopen.intermediate_value (f := fun w => (g (F.symm w)).im)
        ⟨hw₀, hw₀i⟩ ⟨hw, hwi⟩ (fun v hv => (hgc v hv.1).continuousWithinAt)
        (show (0 : ℝ) ∈ Icc _ _ from ⟨hneg, h⟩)
      exact hne v hv.1 hv.2 hv0
    have hlow' : ∀ w ∈ ball (0 : ℂ) ρ, 0 ≤ w.im → (g (F.symm w)).im ≤ 0 := by
      intro w hw hwi
      have hl : Tendsto (fun ε : ℝ => w + ε * Complex.I) (𝓝[>] 0) (𝓝 w) := by
        have : Continuous fun ε : ℝ => w + ε * Complex.I := by fun_prop
        have h2 := this.tendsto 0
        simp only [Complex.ofReal_zero, zero_mul, add_zero] at h2
        exact h2.mono_left nhdsWithin_le_nhds
      refine le_of_tendsto ((hgc w hw).tendsto.comp hl) ?_
      filter_upwards [hl (isOpen_ball.mem_nhds hw), self_mem_nhdsWithin] with ε h1 h2
      refine (hlow _ h1 ?_).le
      have : (0 : ℝ) < ε := h2
      simp; linarith
    let C := {w : ℂ | w ∈ ball (0 : ℂ) ρ ∧ 0 ≤ w.im ∧ w ≠ 0}
    let Y : ℂ → ℝ := fun w => w.arg + (L₂ (α s) (F.symm w) - L₁ (α s) (F.symm w))
    have hne0 : ∀ w ∈ C, α s ≠ F.symm w := fun w hw e => hw.2.2 (by
      rw [← F.apply_symm_apply w, ← e, hF.zero])
    have hYc : ContinuousOn Y C := by
      have hp : ContinuousOn (fun w : ℂ => (α s, F.symm w)) C := by fun_prop
      have ha : ContinuousOn Complex.arg C := by
        intro w hw
        rcases hw.2.1.lt_or_eq with h | h
        · exact (Complex.continuousAt_arg (Or.inr h.ne')).continuousWithinAt
        · rcases lt_trichotomy w.re 0 with h1 | h1 | h1
          · exact (Complex.continuousWithinAt_arg_of_re_neg_of_im_zero h1 h.symm).mono
              fun v hv => hv.2.1
          · exact absurd (Complex.ext h1 h.symm) hw.2.2
          · exact (Complex.continuousAt_arg (Or.inl h1)).continuousWithinAt
      exact ha.add ((h₂.1.comp hp fun w hw => ⟨mem_of_mem_nhds hU, hzU w hw.1, hne0 w hw⟩).sub
        (h₁.1.comp hp fun w hw => ⟨mem_univ _, mem_univ _, hne0 w hw⟩))
    have hYa : ∀ w ∈ C, ArgOf (Y w) (g (F.symm w)) := by
      intro w hw
      have h1 : ArgOf w.arg (F (F.symm w) - F (α s)) := by
        rw [F.apply_symm_apply, hF.zero, sub_zero]; exact argOf_arg hw.2.2
      have h2 := shift_arg h₁ h₂ (mem_of_mem_nhds hU) (hzU w hw.1) h1
      rwa [hG.zero, sub_zero] at h2
    have hYw : ∀ w ∈ C, ∃ j : ℤ, Y w - j * fullTurn ∈ Icc (-π) (-π + π) := fun w hw =>
      winN (hYa w hw) (hlow' w hw.1 hw.2.1)
    -- the two ends of the arc
    have hsm : ∀ᶠ u in 𝓝 s, F (α u) ∈ ball (0 : ℂ) ρ ∧ u ∈ Icc (s - d') (s + d') := by
      have h1 : ContinuousAt (fun u => F (α u)) s := F.continuous.continuousAt.comp hαs
      refine (h1.eventually_mem (s := ball (0 : ℂ) ρ) ?_).and
        (Icc_mem_nhds (by linarith) (by linarith))
      show ball (0 : ℂ) ρ ∈ 𝓝 (F (α s))
      rw [hF.zero]; exact isOpen_ball.mem_nhds (mem_ball_self hρ)
    obtain ⟨w₁, ⟨hw₁, hw₁d⟩, hw₁s⟩ := ((hsm.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : Ioi s ∈ 𝓝[>] s)).exists
    obtain ⟨w₂, ⟨hw₂, hw₂d⟩, hw₂s⟩ := ((hsm.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : Iio s ∈ 𝓝[<] s)).exists
    obtain ⟨r₁, hr₁, he₁⟩ := hF.forward (hsub hw₁d) hw₁s
    obtain ⟨r₂, hr₂, he₂⟩ := hF.backward (hsub hw₂d) hw₂s
    have hC₁ : F (α w₁) ∈ C := ⟨hw₁, by rw [he₁]; simp, by rw [he₁]; exact_mod_cast hr₁.ne'⟩
    have hC₂ : F (α w₂) ∈ C := ⟨hw₂, by rw [he₂]; simp, by
      rw [he₂]; exact neg_ne_zero.2 (by exact_mod_cast hr₂.ne')⟩
    have hY₁ : Y (F (α w₁)) = m * fullTurn := by
      show (F (α w₁)).arg + _ = _
      rw [F.symm_apply_apply, hm w₁ hw₁d hw₁s.ne', he₁, Complex.arg_ofReal_of_nonneg hr₁.le, zero_add]
    have hY₂ : Y (F (α w₂)) = π + m * fullTurn := by
      show (F (α w₂)).arg + _ = _
      rw [F.symm_apply_apply, hm w₂ hw₂d hw₂s.ne, he₂, ← Complex.ofReal_neg,
        Complex.arg_ofReal_of_neg (by linarith)]
    have h5 := window_const (closedHalf_preconnected ρ) hYc hYw hC₁ (j₀ := m) (by
      rw [hY₁, sub_self]; exact ⟨by linarith [Real.pi_pos], by linarith⟩) _ hC₂
    rw [hY₂] at h5
    linarith [h5.2, Real.pi_pos]
  have h6 : ∀ᶠ z in 𝓝 (α s), F z ∈ ball (0 : ℂ) ρ :=
    F.continuous.continuousAt (by rw [hF.zero]; exact isOpen_ball.mem_nhds (mem_ball_self hρ))
  filter_upwards [h6] with z hz hzi
  have := key (F z) hz hzi
  rwa [F.symm_apply_apply] at this

/-- Conjugated homeomorphism. -/
def conjH (F : ℂ ≃ₜ ℂ) : ℂ ≃ₜ ℂ :=
  (Complex.conjCLE.toHomeomorph.trans F).trans Complex.conjCLE.toHomeomorph

theorem conjH_apply (F : ℂ ≃ₜ ℂ) (z : ℂ) : conjH F z = star (F (star z)) := rfl

theorem Straight.conj {g : ℂ → ℂ} (h : Straight g α s d) :
    Straight (star ∘ g ∘ star) (star ∘ α) s d :=
  ⟨h.pos, by simp [h.zero], fun u hu w hw huw => by simpa using h.mono hu hw huw,
    fun u hu => by simpa using h.real u hu⟩

/-- **The sides of an arc agree for two local straightenings with pair lifts.** -/
theorem same_side (h₁ : PairLift univ F L₁) (h₂ : PairLift U g L₂) (hU : U ∈ 𝓝 (α s))
    (hg : ContinuousOn g U) (hF : Straight F α s d) (hG : Straight g α s d)
    (hα : ContinuousOn α (Icc (s - d) (s + d)))
    (hreal : ∀ᶠ z in 𝓝 (α s), (g z).im = 0 → (F z).im = 0) :
    ∀ᶠ z in 𝓝 (α s), (0 < (F z).im ↔ 0 < (g z).im) ∧ ((F z).im < 0 ↔ (g z).im < 0) := by
  have hup := upper_side h₁ h₂ hU hg hF hG hα hreal
  have hst : Tendsto (star : ℂ → ℂ) (𝓝 (star (α s))) (𝓝 (α s)) := by
    have := (continuous_star (R := ℂ)).tendsto (star (α s))
    rwa [star_star] at this
  have hst' : Tendsto (star : ℂ → ℂ) (𝓝 (α s)) (𝓝 (star (α s))) :=
    (continuous_star (R := ℂ)).tendsto (α s)
  have himg : star '' U = star ⁻¹' U := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩; simpa using hw
    · intro hz; exact ⟨star z, hz, star_star z⟩
  have hdown := upper_side (F := conjH F) (g := star ∘ g ∘ star) (U := star '' U) (α := star ∘ α)
    (s := s) (d := d)
    (by have := pairLift_star h₁
        rwa [show star '' (univ : Set ℂ) = univ from
          image_univ_of_surjective star_involutive.surjective] at this)
    (pairLift_star h₂) (by rw [himg]; exact hst hU)
    (by
      refine continuous_star.comp_continuousOn (hg.comp continuous_star.continuousOn ?_)
      rw [himg]; exact fun z hz => hz)
    hF.conj hG.conj (continuous_star.comp_continuousOn hα)
    (by
      filter_upwards [hst hreal] with z hz h0
      have h1 : (g (star z)).im = 0 := by simpa using h0
      simpa [conjH_apply] using hz h1)
  have harc := hF.on_arc hα
  filter_upwards [hup, hst' hdown, harc] with z h1 h2 h3
  have h2' : (F z).im < 0 → (g z).im < 0 := by simpa [conjH_apply] using h2
  have h0 : (F z).im = 0 → (g z).im = 0 := by
    intro h
    obtain ⟨u, hu, rfl⟩ := h3 h
    exact hG.real u hu
  rcases lt_trichotomy (F z).im 0 with h | h | h
  · have := h2' h
    exact ⟨⟨fun h4 => by linarith, fun h4 => by linarith⟩, ⟨fun _ => this, fun _ => h⟩⟩
  · have := h0 h
    rw [h, this]; simp
  · have := h1 h
    exact ⟨⟨fun _ => this, fun _ => h⟩, ⟨fun h4 => by linarith, fun h4 => by linarith⟩⟩

end IGBlueprint.Lib.N27_3Fin
