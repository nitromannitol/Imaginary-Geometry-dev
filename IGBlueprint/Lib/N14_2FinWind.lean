import IGBlueprint.Lib.N5_3LiftDivide
import IGBlueprint.Lib.N4_5X

/-! Loops with no net turn. `Flat f` says that the nonvanishing loop `f` on `[0,1]` has a
continuous argument with equal end values. This is stable under small changes, under homotopy
and under moving the base point inside a connected set missing the loop. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex Metric
open scoped Real

namespace IGBlueprint.Lib.N14_2Fin

open IGBlueprint IGBlueprint.Lib.N4_2 IGBlueprint.Lib.N5_3LiftBase IGBlueprint.Lib.N5_3LiftDivide

theorem mem0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
theorem mem1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩

/-- Two continuous arguments of one function have the same increment. -/
theorem turn_eq {f : ℝ → ℂ} {a b : ℝ → ℝ} (ha : ContinuousOn a (Icc 0 1))
    (hb : ContinuousOn b (Icc 0 1)) (ha' : ∀ t ∈ Icc (0 : ℝ) 1, ArgOf (a t) (f t))
    (hb' : ∀ t ∈ Icc (0 : ℝ) 1, ArgOf (b t) (f t)) : a 1 - a 0 = b 1 - b 0 := by
  have h (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ArgOf (a t - b t) 1 := by
    have h := argOf_quotient (ha' t ht) (hb' t ht)
    rwa [div_self (ha' t ht).1] at h
  have he := arg_lifts_eqOn isPreconnected_Icc (ha.sub hb) (continuousOn_const (c := a 0 - b 0))
    h (fun t _ => h 0 mem0) mem0 rfl
  have h1 : a 1 - b 1 = a 0 - b 0 := he mem1
  linarith

/-- A loop without net turn about zero. -/
def Flat (f : ℝ → ℂ) : Prop :=
  ∃ θ : ℝ → ℝ, ContinuousOn θ (Icc 0 1) ∧ (∀ t ∈ Icc (0 : ℝ) 1, ArgOf (θ t) (f t)) ∧ θ 0 = θ 1

theorem flat_const {z : ℂ} (hz : z ≠ 0) : Flat fun _ => z :=
  ⟨fun _ => arg z, continuousOn_const, fun _ _ => argOf_arg hz, rfl⟩

theorem flat_congr {f g : ℝ → ℂ} (h : ∀ t ∈ Icc (0 : ℝ) 1, f t = g t) (hf : Flat f) : Flat g := by
  obtain ⟨θ, h1, h2, h3⟩ := hf
  exact ⟨θ, h1, fun t ht => h t ht ▸ h2 t ht, h3⟩

theorem flat_of_ratio {f g : ℝ → ℂ} (h : Flat f) (hf : ContinuousOn f (Icc 0 1))
    (hg : ContinuousOn g (Icc 0 1)) (hf01 : f 0 = f 1) (hg01 : g 0 = g 1)
    (hr : ∀ t ∈ Icc (0 : ℝ) 1, 0 < (g t / f t).re) : Flat g := by
  obtain ⟨θ, h1, h2, h3⟩ := h
  refine ⟨fun t => θ t + arg (g t / f t), h1.add ?_, fun t ht => ?_, by
    simp only [h3, hf01, hg01]⟩
  · exact continuousOn_arg.comp (hg.div hf fun t ht => (h2 t ht).1)
      fun t ht => mem_slitPlane_iff.2 (Or.inl (hr t ht))
  · have hne : g t / f t ≠ 0 := fun h0 => by
      have := hr t ht
      rw [h0] at this
      simp at this
    have h := N4_5X.argOf_mul (h2 t ht) (argOf_arg hne)
    rwa [mul_div_cancel₀ _ (h2 t ht).1] at h

theorem re_pos_of_near {z w : ℂ} (h : ‖z - w‖ < ‖w‖) : 0 < (z / w).re := by
  have hw : w ≠ 0 := by
    rintro rfl
    rw [norm_zero] at h
    exact absurd h (not_lt.2 (norm_nonneg _))
  have h1 : ‖(z - w) / w‖ < 1 := by
    rw [norm_div]
    exact (div_lt_one (norm_pos_iff.2 hw)).2 h
  have h2 : z / w = 1 + (z - w) / w := by field_simp; ring
  have h3 := (abs_lt.1 ((Complex.abs_re_le_norm _).trans_lt h1)).1
  rw [h2, add_re, one_re]
  linarith

theorem flat_near {f g : ℝ → ℂ} (h : Flat f) (hf : ContinuousOn f (Icc 0 1))
    (hg : ContinuousOn g (Icc 0 1)) (hf01 : f 0 = f 1) (hg01 : g 0 = g 1)
    (hr : ∀ t ∈ Icc (0 : ℝ) 1, ‖g t - f t‖ < ‖f t‖) : Flat g :=
  flat_of_ratio h hf hg hf01 hg01 fun t ht => re_pos_of_near (hr t ht)

/-- No net turn about a far point. -/
theorem flat_far {c : ℝ → ℂ} (hc : ContinuousOn c (Icc 0 1)) (h01 : c 0 = c 1) {p : ℂ}
    (hp : ∀ t ∈ Icc (0 : ℝ) 1, ‖c t‖ < ‖p‖) : Flat fun t => c t - p := by
  have hp0 : p ≠ 0 := by
    rintro rfl
    have := hp 0 mem0
    rw [norm_zero] at this
    exact absurd this (not_lt.2 (norm_nonneg _))
  refine flat_near (flat_const (neg_ne_zero.2 hp0)) continuousOn_const (hc.sub continuousOn_const)
    rfl (by simp only [h01]) fun t ht => ?_
  rw [norm_neg, sub_neg_eq_add, sub_add_cancel]
  exact hp t ht

/-- Moving the point a little. -/
theorem flat_move {c : ℝ → ℂ} (hc : ContinuousOn c (Icc 0 1)) (h01 : c 0 = c 1) {p q : ℂ}
    (h : Flat fun t => c t - p) (hpq : ∀ t ∈ Icc (0 : ℝ) 1, ‖p - q‖ < ‖c t - p‖) :
    Flat fun t => c t - q :=
  flat_near h (hc.sub continuousOn_const) (hc.sub continuousOn_const) (by simp only [h01])
    (by simp only [h01]) fun t ht => by
      rw [show c t - q - (c t - p) = p - q by ring]
      exact hpq t ht

/-- **Moving the point through a connected set missing the loop.** -/
theorem flat_connected {c : ℝ → ℂ} (hc : ContinuousOn c (Icc 0 1)) (h01 : c 0 = c 1) {V : Set ℂ}
    (hV : IsPreconnected V) (hcV : ∀ t ∈ Icc (0 : ℝ) 1, c t ∉ V) {p q : ℂ} (hp : p ∈ V)
    (hq : q ∈ V) (h : Flat fun t => c t - p) : Flat fun t => c t - q := by
  refine hV.induction₂' (fun x y => (Flat fun t => c t - x) → Flat fun t => c t - y)
    (fun x hx => ?_) (fun _ _ _ _ _ _ h1 h2 h => h2 (h1 h)) hp hq h
  have hK : IsCompact (c '' Icc 0 1) := isCompact_Icc.image_of_continuousOn hc
  have hxK : x ∈ (c '' Icc 0 1)ᶜ := by
    rintro ⟨t, ht, rfl⟩
    exact hcV t ht hx
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hK.isClosed.isOpen_compl x hxK
  have hfar (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : δ ≤ ‖c t - x‖ := by
    by_contra! hlt
    exact hball (show c t ∈ ball x δ by rwa [mem_ball, dist_eq_norm]) ⟨t, ht, rfl⟩
  filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds x (half_pos hδ))] with y hy
  rw [mem_ball, dist_eq_norm] at hy
  constructor
  · intro h
    refine flat_move hc h01 h fun t ht => ?_
    rw [norm_sub_rev]
    linarith [hfar t ht]
  · intro h
    refine flat_move hc h01 h fun t ht => ?_
    have h1 := hfar t ht
    have h2 := norm_add_le (c t - y) (y - x)
    rw [sub_add_sub_cancel] at h2
    linarith

/-- **Homotopy through nonvanishing loops.** -/
theorem flat_homotopy {h : ℝ × ℝ → ℂ} (hc : ContinuousOn h (Icc 0 1 ×ˢ Icc 0 1))
    (hn : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, h p ≠ 0)
    (h01 : ∀ s ∈ Icc (0 : ℝ) 1, h (s, 0) = h (s, 1)) (h0 : Flat fun t => h (0, t)) :
    Flat fun t => h (1, t) := by
  obtain ⟨Λ, hΛ, -, hΛ'⟩ := exists_arg_lift_convex ((convex_Icc (0 : ℝ) 1).prod (convex_Icc 0 1))
    hc hn (show ((0 : ℝ), (0 : ℝ)) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 from ⟨mem0, mem0⟩)
    (argOf_arg (hn _ ⟨mem0, mem0⟩))
  have hrow (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : ContinuousOn (fun t => Λ (s, t)) (Icc 0 1) :=
    hΛ.comp (continuous_const.prodMk continuous_id).continuousOn fun t ht => ⟨hs, ht⟩
  have hcol (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ContinuousOn (fun s => Λ (s, t)) (Icc 0 1) :=
    hΛ.comp (continuous_id.prodMk continuous_const).continuousOn fun s hs => ⟨hs, ht⟩
  obtain ⟨θ, h1, h2, h3⟩ := h0
  have e0 := turn_eq (hrow 0 mem0) h1 (fun t ht => hΛ' _ ⟨mem0, ht⟩) h2
  have e1 := turn_eq (hcol 1 mem1) (hcol 0 mem0) (fun s hs => hΛ' _ ⟨hs, mem1⟩)
    (fun s hs => h01 s hs ▸ hΛ' _ ⟨hs, mem0⟩)
  refine ⟨fun t => Λ (1, t), hrow 1 mem1, fun t ht => hΛ' _ ⟨mem1, ht⟩, ?_⟩
  dsimp only at e0 e1 ⊢
  linarith

end IGBlueprint.Lib.N14_2Fin
