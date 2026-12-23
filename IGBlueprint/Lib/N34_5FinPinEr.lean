import IGBlueprint.Lib.N34_5FinPinPh

/-!
# Node 34.5, step `PinStep`: the integers of two marks with close levels

`corePiece`. The difference of the two arguments of the difference quotient of `F₂ = F₁ ∘ g`, on the segment from the centre to a
boundary arc, is a constant multiple of the full turn. At the centre it is given by the integers of the two marks, on the arc by the
indices of the two rays.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N34_5Fin.Pin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N25_1Fin (norm_cis cis_add cis_neg cis_zero norm_cis_sub_le)
open IGBlueprint.Lib.N27_3Fin (argOf_mul argOf_diff argOf_arg)
open IGBlueprint.Lib.N29_7Fin (argOf_div)

variable {l₁ l₂ : Lens} {z₁ z₂ u : ℂ} {F₁ F₂ g : ℂ → ℂ} {w₀ v₀ w₁ v₁ w₂ v₂ t : ℝ} {g₁ g₂ G₁ G₂ : ℤ} {ζ₁ ζ₂ : ℂ}

/-- The points of the closed disk at distance more than `c` from the two ends. -/
def Kw (c w₀ v₀ : ℝ) : Set ℂ := {ω | ‖ω‖ ≤ 1 ∧ c < ‖ω - cis w₀‖ ∧ c < ‖ω - cis v₀‖}

def Kc (w₀ v₀ : ℝ) : Set ℂ := {ω | ‖ω‖ ≤ 1 ∧ 1/2 ≤ ‖ω - cis w₀‖ ∧ 1/2 ≤ ‖ω - cis v₀‖}

theorem kc_compact : IsCompact (Kc w₀ v₀) := by
  refine (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset ?_ fun ω h => mem_closedBall_zero_iff.2 h.1
  have h1 : IsClosed {ω : ℂ | ‖ω‖ ≤ 1} := isClosed_le (by fun_prop) continuous_const
  have h2 : ∀ c : ℂ, IsClosed {ω : ℂ | 1/2 ≤ ‖ω - c‖} := fun c => isClosed_le continuous_const (by fun_prop)
  exact h1.inter ((h2 _).inter (h2 _))

theorem kc_sub : Kc w₀ v₀ ⊆ Kw (1/4) w₀ v₀ := fun _ h =>
  ⟨h.1, lt_of_lt_of_le (by norm_num) h.2.1, lt_of_lt_of_le (by norm_num) h.2.2⟩

theorem kw_kd {c w v : ℝ} (hc : 1/50 ≤ c) (hw : |w - w₀| ≤ 1/100) (hv : |v - v₀| ≤ 1/100) : Kw c w₀ v₀ ⊆ Kd v w := by
  rintro ω ⟨h1, h2, h3⟩
  refine ⟨h1, ?_, ?_⟩ <;> rintro rfl
  · have := (norm_cis_sub_le v v₀).trans hv; linarith
  · have := (norm_cis_sub_le w w₀).trans hw; linarith

section

variable (hg : Near g (cis w₀) (1/4) (1/100))
include hg

theorem g_maps : MapsTo g (Kw (1/4) w₀ v₀) (Kw (1/5) w₀ v₀) := by
  rintro ω ⟨h1, h2, h3⟩
  have h4 := hg.close ω h1 h2
  have h5 : ∀ c : ℂ, 1/4 < ‖ω - c‖ → 1/5 < ‖g ω - c‖ := fun c hc => by
    have := norm_sub_le_norm_sub_add_norm_sub ω (g ω) c
    rw [norm_sub_rev ω (g ω)] at this
    linarith
  refine ⟨?_, h5 _ h2, h5 _ h3⟩
  rcases h1.lt_or_eq with h | h
  · exact (mem_ball_zero_iff.1 (hg.maps ω (mem_ball_zero_iff.2 h))).le
  · exact (hg.circ ω h h2).le

theorem g_cont : ContinuousOn g (Kw (1/4) w₀ v₀) := (near_cont hg).mono fun _ h => ⟨h.1, h.2.1⟩

theorem q_near {ω ω' : ℂ} (h : ω ∈ Kw (1/4) w₀ v₀) (h' : ω' ∈ Kw (1/4) w₀ v₀) (hne : ω ≠ ω') :
    0 < ((g ω' - g ω) / (ω' - ω)).re := by
  have h1 := hg.lip ω' ω h'.1 h.1 h'.2.1 h.2.1
  have h2 : 0 < ‖ω' - ω‖ := norm_pos_iff.2 (sub_ne_zero.2 hne.symm)
  have h3 : ‖(g ω' - g ω) / (ω' - ω) - 1‖ ≤ 1/100 := by
    rw [div_sub_one (norm_pos_iff.1 h2), norm_div, div_le_iff₀ h2]; exact h1
  have h4 := (Complex.abs_re_le_norm _).trans h3
  rw [Complex.sub_re, Complex.one_re] at h4
  linarith [(abs_le.1 h4).1]

theorem g_ne {ω ω' : ℂ} (h : ω ∈ Kw (1/4) w₀ v₀) (h' : ω' ∈ Kw (1/4) w₀ v₀) (hne : ω ≠ ω') : g ω ≠ g ω' := fun he => by
  have := q_near hg h h' hne
  rw [he, sub_self, zero_div, Complex.zero_re] at this
  exact lt_irrefl _ this

variable (d₁ : Dsk l₁ z₁ u F₁ w₁ v₁ g₁ ζ₁) (d₂ : Dsk l₂ z₂ u F₂ w₂ v₂ g₂ ζ₂) (hw₁ : |w₁ - w₀| ≤ 1/100) (hv₁ : |v₁ - v₀| ≤ 1/100)
  (hw₂ : |w₂ - w₀| ≤ 1/100) (hv₂ : |v₂ - v₀| ≤ 1/100) (hF : ∀ ω ∈ D, F₂ ω = F₁ (g ω))
include d₁ hw₁ hv₁

theorem f1_cont : ContinuousOn (fun ω => fm l₁ v₁ ζ₁ (g ω)) (Kw (1/4) w₀ v₀) :=
  (fm_cont d₁).comp (g_cont hg) fun _ h => kw_kd (by norm_num) hw₁ hv₁ (g_maps hg h)

include d₂ hw₂ hv₂

/-- The two charts of the normalized maps agree up to the boundary. -/
theorem glue (hF : ∀ ω ∈ D, F₂ ω = F₁ (g ω)) {ω : ℂ} (h : ω ∈ Kw (1/4) w₀ v₀) :
    Complex.exp (fm l₁ v₁ ζ₁ (g ω)) + z₁ = Complex.exp (fm l₂ v₂ ζ₂ ω) + z₂ := by
  set O : Set ℂ := {ω | 1/4 < ‖ω - cis w₀‖ ∧ 1/4 < ‖ω - cis v₀‖} with hO
  have h0 : ∀ c : ℂ, IsOpen {ω : ℂ | 1/4 < ‖ω - c‖} := fun c => isOpen_lt continuous_const (by fun_prop)
  have hOo : IsOpen O := (h0 _).inter (h0 _)
  have h1 : EqOn (fun ω => Complex.exp (fm l₁ v₁ ζ₁ (g ω)) + z₁) (fun ω => Complex.exp (fm l₂ v₂ ζ₂ ω) + z₂) (O ∩ D) := by
    intro ω hω
    show Complex.exp (l₁.liftMap (mob v₁ ζ₁ (g ω))) + z₁ = Complex.exp (l₂.liftMap (mob v₂ ζ₂ ω)) + z₂
    rw [d₁.val _ (hg.maps ω hω.2), d₂.val _ hω.2, hF ω hω.2]
  refine h1.of_subset_closure (t := Kw (1/4) w₀ v₀) ?_ ?_ (fun ω hω => ⟨(mem_ball_zero_iff.1 hω.2).le, hω.1.1, hω.1.2⟩)
    (fun ω hω => ?_) h
  · exact (Complex.continuous_exp.comp_continuousOn (f1_cont hg d₁ hw₁ hv₁)).add continuousOn_const
  · exact (Complex.continuous_exp.comp_continuousOn ((fm_cont d₂).mono (kw_kd (by norm_num) hw₂ hv₂))).add continuousOn_const
  · refine hOo.inter_closure ⟨⟨hω.2.1, hω.2.2⟩, ?_⟩
    rw [show D = ball (0 : ℂ) 1 from rfl, closure_ball 0 one_ne_zero]
    exact mem_closedBall_zero_iff.2 hω.1

/-- The difference of the two arguments. -/
def Er (l₁ l₂ : Lens) (v₁ v₂ : ℝ) (ζ₁ ζ₂ : ℂ) (g : ℂ → ℂ) (ω ω' : ℂ) : ℝ :=
  Pha l₂ v₂ ζ₂ ω ω' - Pha l₁ v₁ ζ₁ (g ω) (g ω') - ((g ω' - g ω) / (ω' - ω)).arg

/-- Two close points of the disk. -/
theorem er_const (hF : ∀ ω ∈ D, F₂ ω = F₁ (g ω)) : ∃ ρ > 0, ∀ a b : ℝ → ℂ, ContinuousOn a (Icc 0 1) → ContinuousOn b (Icc 0 1) →
    (∀ r ∈ Icc (0:ℝ) 1, a r ∈ Kc w₀ v₀ ∧ b r ∈ Kc w₀ v₀ ∧ a r ≠ b r ∧ ‖b r - a r‖ < ρ) →
    Er l₁ l₂ v₁ v₂ ζ₁ ζ₂ g (a 0) (b 0) = Er l₁ l₂ v₁ v₂ ζ₁ ζ₂ g (a 1) (b 1) := by
  have u1 := kc_compact.uniformContinuousOn_of_continuous ((f1_cont hg d₁ hw₁ hv₁).mono (kc_sub (w₀ := w₀) (v₀ := v₀)))
  have u2 := kc_compact.uniformContinuousOn_of_continuous
    ((fm_cont d₂).mono (kc_sub.trans (kw_kd (w₀ := w₀) (v₀ := v₀) (by norm_num) hw₂ hv₂)))
  obtain ⟨ρ₁, hρ₁, k1⟩ := Metric.uniformContinuousOn_iff.1 u1 π Real.pi_pos
  obtain ⟨ρ₂, hρ₂, k2⟩ := Metric.uniformContinuousOn_iff.1 u2 π Real.pi_pos
  refine ⟨min ρ₁ ρ₂, lt_min hρ₁ hρ₂, fun a b ha hb h => ?_⟩
  have m1 : ∀ r ∈ Icc (0:ℝ) 1, a r ∈ Kw (1/4) w₀ v₀ := fun r hr => kc_sub (h r hr).1
  have m2 : ∀ r ∈ Icc (0:ℝ) 1, b r ∈ Kw (1/4) w₀ v₀ := fun r hr => kc_sub (h r hr).2.1
  have s1 : ∀ r ∈ Icc (0:ℝ) 1, |(fm l₁ v₁ ζ₁ (g (b r)) - fm l₁ v₁ ζ₁ (g (a r))).im| < π := fun r hr => by
    have := k1 _ (h r hr).2.1 _ (h r hr).1 (by rw [dist_eq_norm]; exact (h r hr).2.2.2.trans_le (min_le_left _ _))
    rw [dist_eq_norm] at this
    exact (Complex.abs_im_le_norm _).trans_lt this
  have s2 : ∀ r ∈ Icc (0:ℝ) 1, |(fm l₂ v₂ ζ₂ (b r) - fm l₂ v₂ ζ₂ (a r)).im| < π := fun r hr => by
    have := k2 _ (h r hr).2.1 _ (h r hr).1 (by rw [dist_eq_norm]; exact (h r hr).2.2.2.trans_le (min_le_right _ _))
    rw [dist_eq_norm] at this
    exact (Complex.abs_im_le_norm _).trans_lt this
  have g1 : ∀ {c : ℝ → ℂ}, (∀ r ∈ Icc (0:ℝ) 1, c r ∈ Kw (1/4) w₀ v₀) → ∀ r ∈ Icc (0:ℝ) 1, g (c r) ∈ Kd v₁ w₁ := fun hc r hr =>
    kw_kd (by norm_num) hw₁ hv₁ (g_maps hg (hc r hr))
  have ga : ContinuousOn (fun r => g (a r)) (Icc 0 1) := (g_cont hg).comp ha m1
  have gb : ContinuousOn (fun r => g (b r)) (Icc 0 1) := (g_cont hg).comp hb m2
  have hc : ContinuousOn (fun r => Er l₁ l₂ v₁ v₂ ζ₁ ζ₂ g (a r) (b r)) (Icc 0 1) := by
    refine ((pha_cont d₂ ha hb (fun r hr => kw_kd (by norm_num) hw₂ hv₂ (m1 r hr)) (fun r hr => kw_kd (by norm_num) hw₂ hv₂ (m2 r hr))
      (fun r hr => (h r hr).2.2.1) s2).sub (pha_cont d₁ ga gb (g1 m1) (g1 m2)
      (fun r hr => g_ne hg (m1 r hr) (m2 r hr) (h r hr).2.2.1) s1)).sub fun r hr => ?_
    have h6 : ContinuousWithinAt (fun r => (g (b r) - g (a r)) / (b r - a r)) (Icc 0 1) r :=
      ((gb.sub ga).div (hb.sub ha) fun r hr => sub_ne_zero.2 (h r hr).2.2.1.symm) r hr
    exact ContinuousAt.comp_continuousWithinAt (f := fun r => (g (b r) - g (a r)) / (b r - a r))
      (Complex.continuousAt_arg (Or.inl (q_near hg (m1 r hr) (m2 r hr) (h r hr).2.2.1))) h6
  refine N29_1.connected_turn_constant isPreconnected_Icc hc (fun r hr => ?_) (left_mem_Icc.2 zero_le_one)
    (right_mem_Icc.2 zero_le_one)
  have hne := (h r hr).2.2.1
  have e1 := pha_arg d₂ (kw_kd (by norm_num) hw₂ hv₂ (m1 r hr)) (kw_kd (by norm_num) hw₂ hv₂ (m2 r hr)) hne (s2 r hr)
  have gne := g_ne hg (m1 r hr) (m2 r hr) hne
  have e2 := pha_arg d₁ (g1 m1 r hr) (g1 m2 r hr) gne (s1 r hr)
  have q0 : (g (b r) - g (a r)) / (b r - a r) ≠ 0 := div_ne_zero (sub_ne_zero.2 gne.symm) (sub_ne_zero.2 hne.symm)
  have e3 := argOf_mul e2 (argOf_arg q0)
  rw [div_mul_div_cancel₀ (sub_ne_zero.2 gne.symm)] at e3
  have e4 : Complex.exp (fm l₁ v₁ ζ₁ (g (b r))) - Complex.exp (fm l₁ v₁ ζ₁ (g (a r))) =
      Complex.exp (fm l₂ v₂ ζ₂ (b r)) - Complex.exp (fm l₂ v₂ ζ₂ (a r)) := by
    linear_combination glue hg d₁ d₂ hw₁ hv₁ hw₂ hv₂ hF (m2 r hr) - glue hg d₁ d₂ hw₁ hv₁ hw₂ hv₂ hF (m1 r hr)
  rw [e4] at e3
  obtain ⟨j, hj⟩ := argOf_diff e1 e3
  exact ⟨j, by unfold Er; linarith⟩

end

end IGBlueprint.Lib.N34_5Fin.Pin
