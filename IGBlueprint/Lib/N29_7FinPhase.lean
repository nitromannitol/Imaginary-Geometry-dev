import IGBlueprint.Lib.N29_7FinChart
import InteractingSLE.Spec.Supplement.R6RefPhase

/-! The continuous argument of the secants of a map near the boundary, compared with the
argument of the secants of the cover map. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped NNReal Real

namespace IGBlueprint.Lib.N29_7Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin
open QuantumZipper.CA (schwarzReflect)

variable {e : PlaneRay} {s : ℝ} {F g : ℂ → ℂ} {W : Set ℝ}

theorem ofReal_step (z : ℂ) (ε : ℝ) : (z + ε * I).im = z.im + ε := by simp

/-- The turn of an injective map extends continuously to the diagonal. -/
theorem turn_diag {T : ℂ → ℂ → ℝ} (hd : DifferentiableOn ℂ F H) (hi : InjOn F H) (hT : PairLift H F T) :
    ∃ Θ : ℂ × ℂ → ℝ, ContinuousOn Θ (H ×ˢ H) ∧ (∀ p ∈ H ×ˢ H, ArgOf (Θ p) (dslope F p.1 p.2)) ∧
      ∀ p ∈ H ×ˢ H, p.1 ≠ p.2 → T p.1 p.2 = Θ p := by
  have hcH : Convex ℝ (H ×ˢ H) := convex_H.prod convex_H
  have hds := N29_5Fin.continuousOn_dslope H_open hd
  have hds0 : ∀ p ∈ H ×ˢ H, dslope F p.1 p.2 ≠ 0 := fun p hp => dslope_ne_zero H_open hd hi hp.1 hp.2
  obtain ⟨ℓ, hℓ, hℓe⟩ := exists_log_convex hcH (H_open.prod H_open) (H_nonempty.prod H_nonempty) hds hds0
  have hlift : ∀ p ∈ H ×ˢ H, ArgOf (ℓ p).im (dslope F p.1 p.2) := by
    intro p hp
    refine ⟨hds0 p hp, ?_⟩
    rw [← hℓe p hp, Complex.norm_exp]
    unfold cis
    rw [Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im]
  have hΘ0 : ContinuousOn (fun p => (ℓ p).im) (H ×ˢ H) := Complex.continuous_im.comp_continuousOn hℓ
  set off : Set (ℂ × ℂ) := {p | p ∈ H ×ˢ H ∧ p.1 ≠ p.2} with hoff
  have hTc : ContinuousOn (fun p : ℂ × ℂ => T p.1 p.2) off :=
    hT.1.mono fun p hp => ⟨hp.1.1, hp.1.2, hp.2⟩
  have hTa : ∀ p ∈ off, ArgOf (T p.1 p.2) (dslope F p.1 p.2) := by
    intro p hp
    rw [dslope_of_ne _ (Ne.symm hp.2), slope_def_field]
    exact (hT.2 p.1 hp.1.1 p.2 hp.1.2 hp.2).1
  set P : Set (ℂ × ℂ) := {p | p ∈ H ×ˢ H ∧ p.1.im < p.2.im} with hP
  have hPoff : P ⊆ off := fun p hp => ⟨hp.1, fun h => by have := hp.2; rw [h] at this; exact lt_irrefl _ this⟩
  have hPc : Convex ℝ P := by
    refine hcH.inter fun p hp q hq a b ha hb hab => ?_
    have h1 : p.1.im < p.2.im := hp
    have h2 : q.1.im < q.2.im := hq
    change (a • p.1 + b • q.1).im < (a • p.2 + b • q.2).im
    simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      add_zero]
    rcases ha.eq_or_lt with h | h
    · subst h; rw [zero_add] at hab; subst hab; simpa using h2
    · nlinarith [mul_lt_mul_of_pos_left h1 h, mul_le_mul_of_nonneg_left h2.le hb]
  obtain ⟨k, hk⟩ := arg_const hPc.isPreconnected (hTc.mono hPoff) (hΘ0.mono fun p hp => hp.1)
    (fun p hp => hTa p (hPoff hp)) (fun p hp => hlift p hp.1)
  -- symmetry of the logarithm
  have hswap : ∀ p ∈ H ×ˢ H, (ℓ p.swap).im = (ℓ p).im := by
    obtain ⟨m, hm⟩ := arg_const hcH.isPreconnected
      (hΘ0.comp continuous_swap.continuousOn fun p hp => ⟨hp.2, hp.1⟩) hΘ0
      (fun p hp => by
        have := hlift p.swap ⟨hp.2, hp.1⟩
        rwa [Prod.fst_swap, Prod.snd_swap, dslope_symm] at this) hlift
    have hII : ((I, I) : ℂ × ℂ) ∈ H ×ˢ H := ⟨show 0 < I.im by simp, show 0 < I.im by simp⟩
    have h1 := hm (I, I) hII
    have h2 : (m : ℝ) * (2 * π) = 0 := by
      have h3 : (ℓ (I, I)).im = (ℓ (I, I)).im + m * (2 * π) := h1
      linarith
    intro p hp
    have h4 : (ℓ p.swap).im = (ℓ p).im + m * (2 * π) := hm p hp
    rw [h4, h2, add_zero]
  refine ⟨fun p => (ℓ p).im + k * (2 * π), hΘ0.add continuousOn_const, fun p hp =>
    N27_3Fin.argOf_add_turn (hlift p hp) k, ?_⟩
  have hne1 : ∀ p : ℂ × ℂ, p ∈ off → p.1.im ≠ p.2.im → T p.1 p.2 = (ℓ p).im + k * (2 * π) := by
    intro p hp hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact hk p ⟨hp.1, h⟩
    · have h1 := hk p.swap ⟨⟨hp.1.2, hp.1.1⟩, h⟩
      rw [hswap p hp.1] at h1
      rw [(hT.2 p.1 hp.1.1 p.2 hp.1.2 hp.2).2]
      exact h1
  have hE : EqOn (fun p : ℂ × ℂ => T p.1 p.2) (fun p => (ℓ p).im + k * (2 * π)) off := by
    refine EqOn.of_subset_closure (s := {p | p ∈ off ∧ p.1.im ≠ p.2.im}) (fun p hp => hne1 p hp.1 hp.2) hTc
      ((hΘ0.add continuousOn_const).mono fun p hp => hp.1) (fun p hp => hp.1) ?_
    intro p hp
    by_cases h : p.1.im = p.2.im
    · have h1 : Tendsto (fun ε : ℝ => ((p.1, p.2 + ε * I) : ℂ × ℂ)) (𝓝[>] 0) (𝓝 p) := by
        have : Continuous fun ε : ℝ => ((p.1, p.2 + ε * I) : ℂ × ℂ) := by fun_prop
        have h2 := this.tendsto 0
        simp only [Complex.ofReal_zero, zero_mul, add_zero, Prod.mk.eta] at h2
        exact h2.mono_left nhdsWithin_le_nhds
      refine mem_closure_of_tendsto h1 (eventually_mem_nhdsWithin.mono fun ε hε => ?_)
      have h3 : (p.2 + ε * I).im = p.2.im + ε := ofReal_step _ _
      have hε' : (0 : ℝ) < ε := hε
      have h4 : 0 < p.2.im := hp.1.2
      refine ⟨⟨⟨hp.1.1, ?_⟩, fun he => ?_⟩, ?_⟩
      · change 0 < (p.2 + ε * I).im; rw [h3]; linarith
      · have := congrArg Complex.im he
        change p.1.im = (p.2 + ε * I).im at this
        rw [h3] at this; linarith
      · change p.1.im ≠ (p.2 + ε * I).im
        rw [h3]; intro; linarith
    · exact subset_closure ⟨hp, h⟩
  exact fun p hp hne => hE ⟨hp, hne⟩

/-- The limit of the turn at the diagonal. -/
theorem turn_lim {T : ℂ → ℂ → ℝ} {Θ : ℂ × ℂ → ℝ} (hc : ContinuousOn Θ (H ×ˢ H))
    (hE : ∀ p ∈ H ×ˢ H, p.1 ≠ p.2 → T p.1 p.2 = Θ p) {z : ℂ} (hz : z ∈ H) :
    limUnder (𝓝[≠] z) (T z) = Θ (z, z) := by
  refine Tendsto.limUnder_eq ?_
  have h1 : ContinuousAt Θ (z, z) := hc.continuousAt ((H_open.prod H_open).mem_nhds ⟨hz, hz⟩)
  have h2 : Tendsto (fun w => Θ (z, w)) (𝓝[≠] z) (𝓝 (Θ (z, z))) :=
    (h1.tendsto.comp ((by fun_prop : Continuous fun w : ℂ => (z, w)).tendsto z)).mono_left nhdsWithin_le_nhds
  refine h2.congr' ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (H_open.mem_nhds hz)] with w hw hw'
  exact (hE (z, w) ⟨hz, hw'⟩ (Ne.symm hw)).symm

/-! ### Symmetries of the lift for the cover map -/

theorem Tp_prod (e : PlaneRay) (s : ℝ) : H ×ˢ H ⊆ Tp e s := fun _ hp => Or.inl hp

theorem lam_unique (hg : e.generated) {Λ : ℂ × ℂ → ℝ} (hΛ : IsLam e s Λ) {p : ℂ × ℂ} (hp : p ∈ Tp e s) :
    Λ p = Lam e s p := by
  have hL := Lam_spec hg s
  obtain ⟨j, hj⟩ := arg_const (convex_H.prod convex_H).isPreconnected (hΛ.cont.mono (Tp_prod e s))
    (hL.cont.mono (Tp_prod e s)) (fun p hp => hΛ.arg p (Or.inl hp)) (fun p hp => hL.arg p (Or.inl hp))
  have hI : I ∈ H := show 0 < I.im by simp
  obtain ⟨R₁, hR₁⟩ := hΛ.norm I (vis_of_pos hg s hI)
  obtain ⟨R₂, hR₂⟩ := hL.norm I (vis_of_pos hg s hI)
  set v : ℂ := ((max 1 (max R₁ R₂) : ℝ) : ℂ) * I with hv
  have hvi : v.im = max 1 (max R₁ R₂) := by simp [hv]
  have hvH : v ∈ H := by
    change 0 < v.im; rw [hvi]; exact one_pos.trans_le (le_max_left _ _)
  have h1 := hR₁ v (by rw [hvi]; exact (le_max_left _ _).trans (le_max_right _ _))
  have h2 := hR₂ v (by rw [hvi]; exact (le_max_right _ _).trans (le_max_right _ _))
  have h3 := hj (I, v) ⟨hI, hvH⟩
  have h4 : Λ (I, v) = Lam e s (I, v) := by
    refine eq_of_near_turn h3 ?_
    have := abs_sub_abs_le_abs_sub (Λ (I, v)) (Lam e s (I, v))
    rw [abs_lt] at h1 h2 ⊢
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, Real.pi_pos]
  have h5 : (j : ℝ) * (2 * π) = 0 := by linarith
  exact EqOn.of_subset_closure (s := H ×ˢ H) (t := Tp e s) (fun p hp => by rw [hj p hp, h5, add_zero])
    hΛ.cont hL.cont (Tp_prod e s) (Tp_closure e s) hp

theorem tp_swap {p : ℂ × ℂ} (hp : p ∈ Tp e s) : p.swap ∈ Tp e s := by
  rcases hp with h | h
  · exact Or.inl ⟨h.2, h.1⟩
  · exact Or.inr ⟨h.2.1, h.1, Ne.symm h.2.2⟩

theorem lam_symm (hg : e.generated) {p : ℂ × ℂ} (hp : p ∈ Tp e s) : Lam e s p.swap = Lam e s p := by
  have hL := Lam_spec hg s
  have hc : ContinuousOn (fun p : ℂ × ℂ => Lam e s p.swap) (Tp e s) :=
    hL.cont.comp continuous_swap.continuousOn fun p hp => tp_swap hp
  obtain ⟨j, hj⟩ := arg_const (convex_H.prod convex_H).isPreconnected (hc.mono (Tp_prod e s))
    (hL.cont.mono (Tp_prod e s)) (fun p hp => by
      have := hL.arg p.swap (Or.inl ⟨hp.2, hp.1⟩)
      rwa [Prod.fst_swap, Prod.snd_swap, dslope_symm] at this) (fun p hp => hL.arg p (Or.inl hp))
  have hI : I ∈ H := show 0 < I.im by simp
  have h1 : Lam e s (I, I) = Lam e s (I, I) + j * (2 * π) := hj (I, I) ⟨hI, hI⟩
  have h5 : (j : ℝ) * (2 * π) = 0 := by linarith
  exact EqOn.of_subset_closure (s := H ×ˢ H) (t := Tp e s) (fun p hp => by
    rw [hj p hp, h5, add_zero]) hc hL.cont (Tp_prod e s) (Tp_closure e s) hp

theorem im_shift (y : ℂ) (k : ℤ) : (y + 2 * π * k).im = y.im := by
  rw [show y + 2 * (π : ℂ) * k = y + ((2 * π * k : ℝ) : ℂ) by push_cast; ring, Complex.add_im, Complex.ofReal_im,
    add_zero]

theorem tp_shift {p : ℂ × ℂ} (hp : p ∈ Tp e s) (k : ℤ) :
    ((p.1 + 2 * π * k, p.2 + 2 * π * k) : ℂ × ℂ) ∈ Tp e s := by
  rcases hp with h | h
  · refine Or.inl ⟨?_, ?_⟩
    · change 0 < (p.1 + 2 * π * k).im; rw [im_shift]; exact h.1
    · change 0 < (p.2 + 2 * π * k).im; rw [im_shift]; exact h.2
  · refine Or.inr ⟨vis_period h.1 k, vis_period h.2.1 k, fun he => h.2.2 ?_⟩
    simp only [Psi_period] at he
    exact sub_left_injective he

theorem dslope_shift (e : PlaneRay) (s : ℝ) (k : ℤ) (p : ℂ × ℂ) :
    dslope (Psi e s) (p.1 + 2 * π * k) (p.2 + 2 * π * k) = dslope (Psi e s) p.1 p.2 := by
  by_cases h : p.1 = p.2
  · rw [h, dslope_same, dslope_same]
    have h1 : (fun y => Psi e s (y + 2 * π * k)) = fun y => Psi e s y - 2 * π * k * I :=
      funext fun y => Psi_period e s y k
    have h2 : deriv (fun y => Psi e s (y + 2 * π * k)) p.2 = deriv (Psi e s) (p.2 + 2 * π * k) :=
      deriv_comp_add_const _ _ _
    rw [← h2, h1, deriv_sub_const]
  · have h' : p.2 + 2 * π * k ≠ p.1 + 2 * π * k := fun he => h (add_right_cancel he).symm
    rw [dslope_of_ne _ h', dslope_of_ne _ (Ne.symm h), slope_def_field, slope_def_field, Psi_period, Psi_period]
    congr 1 <;> ring

theorem lam_shift (hg : e.generated) (k : ℤ) {p : ℂ × ℂ} (hp : p ∈ Tp e s) :
    Lam e s (p.1 + 2 * π * k, p.2 + 2 * π * k) = Lam e s p := by
  have hL := Lam_spec hg s
  refine lam_unique hg (Λ := fun p => Lam e s (p.1 + 2 * π * k, p.2 + 2 * π * k)) ⟨?_, ?_, ?_⟩ hp
  · exact hL.cont.comp (by fun_prop) fun p hp => tp_shift hp k
  · intro p hp
    have := hL.arg _ (tp_shift hp k)
    rwa [dslope_shift e s k p] at this
  · intro u hu
    obtain ⟨R, hR⟩ := hL.norm _ (vis_period hu k)
    exact ⟨R, fun v hv => hR _ (by rw [im_shift]; exact hv)⟩

end IGBlueprint.Lib.N29_7Fin
