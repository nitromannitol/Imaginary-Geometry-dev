import IGBlueprint.Lib.N79_1PosFtmArg

/-! # `TubeMeanStep`: a bound of the argument inside a narrower parallelogram -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N79_1Pos.Ftm

open IGBlueprint IGBlueprint.Lib.N4_5

variable {s a m b b' : ℝ} {f : SphereMap} {A : ℂ → ℝ} {x₁ x₂ y₁ y₂ : ℝ}

theorem Fine.real_cont (h : Fine s a m b f A x₁ x₂ y₁ y₂) : Continuous fun x : ℝ => localCoord f x :=
  (Fine.reg h).cont.comp_continuous Complex.continuous_ofReal fun x => by simp

/-- Between the ends of the vertical edges the boundary point is on a side. -/
theorem Fine.side (h : Fine s a m b f A x₁ x₂ y₁ y₂) {x : ℝ} (hx : x ∈ Icc x₁ x₂ ∨ x ∈ Icc (-y₂) (-y₁)) : |hgt a m (localCoord f x)| = b := by
  have hcl : IsClosed {x : ℝ | |hgt a m (localCoord f x)| = b} := isClosed_eq (continuous_hgt.comp (Fine.real_cont h)).abs continuous_const
  have key : ∀ x : ℝ, (localCoord f x).re ∈ Ioo 0 s → |hgt a m (localCoord f x)| = b := fun x hx => by
    rcases (h.real x).2.2.2 with h1 | h1 | h1
    · exact absurd h1 hx.1.ne'
    · exact absurd h1 hx.2.ne
    · exact h1
  rcases hx with hx | hx
  · rw [← closure_Ioo h.hx.2.ne] at hx
    exact closure_minimal (fun x hx => key x (h.low₂ x hx.1 hx.2)) hcl hx
  · rw [← closure_Ioo (neg_lt_neg h.hy.2).ne] at hx
    exact closure_minimal (fun x hx => key x (h.high₂ x hx.2 hx.1)) hcl hx

theorem ev_abs {l : Filter ℂ} {L : ℝ} (h : Tendsto A l (𝓝 L)) : ∃ C, ∀ᶠ z in l, |A z| ≤ C := by
  refine ⟨|L| + 1, ?_⟩
  filter_upwards [h (Metric.ball_mem_nhds L one_pos)] with z hz
  have h1 : |A z - L| < 1 := by simpa [Real.dist_eq] using hz
  have h2 := abs_add_le (A z - L) L
  rw [sub_add_cancel] at h2; linarith

/-- **The bound of the argument.** -/
theorem Fine.arg_bound (h : Fine s a m b f A x₁ x₂ y₁ y₂) (hb : b' < b) : ∃ C, ∀ z ∈ H, localCoord f z ∈ par s a m b' → |A z| ≤ C := by
  have R := Fine.reg h
  set P : Set Sph → Prop := fun S => ∃ C, ∀ z ∈ H, pt z ∈ S → localCoord f z ∈ par s a m b' → |A z| ≤ C with hP
  have hloc : ∀ x : ℂ, (∃ C, ∀ᶠ z in 𝓝[H] x, localCoord f z ∈ par s a m b' → |A z| ≤ C) → ∃ t ∈ 𝓝[closure half] (pt x), P t := by
    rintro x ⟨C, hC⟩
    rw [eventually_nhdsWithin_iff] at hC
    refine ⟨pt '' {z | z ∈ H → localCoord f z ∈ par s a m b' → |A z| ≤ C}, mem_nhdsWithin_of_mem_nhds
      (OnePoint.isOpenEmbedding_coe.image_mem_nhds.2 hC), C, ?_⟩
    rintro z hz ⟨w, hw, e⟩ h1
    obtain rfl : w = z := OnePoint.coe_injective e
    exact hw hz h1
  have hlim : ∀ (x : ℂ) (L : ℝ), Tendsto A (𝓝[H] x) (𝓝 L) → ∃ t ∈ 𝓝[closure half] (pt x), P t := fun x L hL => by
    obtain ⟨C, hC⟩ := ev_abs hL
    exact hloc x ⟨C, hC.mono fun z hz _ => hz⟩
  have hside : ∀ x : ℝ, |hgt a m (localCoord f x)| = b → ∃ t ∈ 𝓝[closure half] (pt x), P t := fun x hx => by
    refine hloc x ⟨0, ?_⟩
    have h1 : ContinuousWithinAt (fun z => |hgt a m (localCoord f z)|) Hb (x : ℂ) :=
      (continuous_hgt.abs.continuousAt).comp_continuousWithinAt (R.cont x (by simp))
    have h2 := h1.eventually (lt_mem_nhds (show b' < |hgt a m (localCoord f x)| by rw [hx]; exact hb))
    filter_upwards [h2.filter_mono (nhdsWithin_mono _ H_sub)] with z hz h3
    exact absurd h3.2 (not_lt.2 hz.le)
  have hK : P (closure half) := by
    refine IsCompact.induction_on (p := P) isClosed_closure.isCompact ⟨0, fun z _ hz => absurd hz (notMem_empty _)⟩
      (fun S T hST ⟨C, hC⟩ => ⟨C, fun z hz h1 => hC z hz (hST h1)⟩) (fun S T ⟨C, hC⟩ ⟨D, hD⟩ => ⟨max C D, fun z hz h1 h2 => ?_⟩) fun p hp => ?_
    · rcases h1 with h1 | h1
      · exact (hC z hz h1 h2).trans (le_max_left _ _)
      · exact (hD z hz h1 h2).trans (le_max_right _ _)
    · induction p using OnePoint.rec with
      | infty =>
        obtain ⟨r, C, hC⟩ := Fine.inf_bound h
        refine ⟨(pt '' closedBall 0 r)ᶜ, mem_nhdsWithin_of_mem_nhds ?_, C, fun z hz h1 _ => hC z hz ?_⟩
        · refine (((isCompact_closedBall (0 : ℂ) r).image OnePoint.continuous_coe).isClosed.isOpen_compl).mem_nhds ?_
          rintro ⟨w, -, e⟩; exact OnePoint.coe_ne_infty _ e
        · by_contra hn
          exact h1 ⟨z, by rw [mem_closedBall_zero_iff]; exact not_lt.1 hn, rfl⟩
      | coe x =>
        have hx0 : 0 ≤ x.im := by
          have h1 : IsClosed ((pt '' {z : ℂ | z.im < 0})ᶜ) :=
            (OnePoint.isOpenEmbedding_coe.isOpenMap _ (isOpen_lt Complex.continuous_im continuous_const)).isClosed_compl
          have h2 : half ⊆ (pt '' {z : ℂ | z.im < 0})ᶜ := by
            rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, e⟩
            obtain rfl : w = z := OnePoint.coe_injective e
            exact lt_asymm (show 0 < w.im from hz) hw
          by_contra hn
          exact closure_minimal h2 h1 hp ⟨x, not_le.1 hn, rfl⟩
        rcases hx0.eq_or_lt with h1 | h1
        · obtain ⟨t, rfl⟩ : ∃ t : ℝ, (t : ℂ) = x := ⟨x.re, Complex.ext (by simp) (by simpa using h1)⟩
          rcases lt_or_ge t (-y₂) with a1 | a1
          · exact hlim _ _ ((Fine.right_lim h).2 t a1)
          rcases le_or_gt t (-y₁) with a2 | a2
          · exact hside t (Fine.side h (Or.inr ⟨a1, a2⟩))
          rcases lt_or_ge t x₁ with a3 | a3
          · exact hlim _ _ (Fine.left_lim h ⟨a2, a3⟩)
          rcases le_or_gt t x₂ with a4 | a4
          · exact hside t (Fine.side h (Or.inl ⟨a3, a4⟩))
          · exact hlim _ _ ((Fine.right_lim h).1 t a4)
        · exact hlim x (A x) ((h.lift.1 x h1))
  obtain ⟨C, hC⟩ := hK
  exact ⟨C, fun z hz h1 => hC z hz (subset_closure ⟨z, hz, rfl⟩) h1⟩

/-- The ends of the vertical edges on the real line. -/
def ends (x₁ x₂ y₁ y₂ : ℝ) : Set ℝ := {x₁, x₂, -y₁, -y₂}

theorem ends_finite : (ends x₁ x₂ y₁ y₂).Finite := by unfold ends; exact Set.toFinite _

/-- The parameter of a point of the left edge. -/
theorem Fine.of_left (h : Fine s a m b f A x₁ x₂ y₁ y₂) (hs : 0 < s) {x : ℝ} (hx : x ∉ ends x₁ x₂ y₁ y₂) (h0 : (localCoord f x).re = 0) :
    x ∈ Ioo (-y₁) x₁ := by
  simp only [ends, mem_insert_iff, mem_singleton_iff, not_or] at hx
  obtain ⟨n1, n2, n3, n4⟩ := hx
  constructor
  · by_contra hn
    have h1 := lt_of_le_of_ne (not_lt.1 hn) n3
    rcases lt_or_gt_of_ne n4 with h2 | h2
    · have := h.high₃ x h2; linarith
    · have := (h.high₂ x h1 h2).1; linarith
  · by_contra hn
    have h1 := lt_of_le_of_ne (not_lt.1 hn) (Ne.symm n1)
    rcases lt_or_gt_of_ne n2 with h2 | h2
    · have := (h.low₂ x h1 h2).1; linarith
    · have := h.low₃ x h2; linarith

/-- The parameter of a point of the right edge. -/
theorem Fine.of_right (h : Fine s a m b f A x₁ x₂ y₁ y₂) (hs : 0 < s) {x : ℝ} (hx : x ∉ ends x₁ x₂ y₁ y₂) (h0 : (localCoord f x).re = s) :
    x₂ < x ∨ x < -y₂ := by
  simp only [ends, mem_insert_iff, mem_singleton_iff, not_or] at hx
  obtain ⟨n1, n2, n3, n4⟩ := hx
  by_contra hn
  push Not at hn
  have a1 := lt_of_le_of_ne hn.1 n2
  have a2 := lt_of_le_of_ne hn.2 (Ne.symm n4)
  rcases lt_or_gt_of_ne n1 with b1 | b1
  · rcases lt_or_gt_of_ne n3 with b2 | b2
    · have := (h.high₂ x b2 a2).2; linarith
    · rcases lt_trichotomy x 0 with h1 | rfl | h1
      · have := h.high₁ x h1 b2; linarith
      · rw [Complex.ofReal_zero, (Fine.reg h).zero, mid_re] at h0; linarith
      · have := h.low₁ x h1 b1; linarith
  · have := (h.low₂ x b1 a1).2; linarith

/-- The limit of the argument at the right edge, as in the word. -/
theorem Fine.right_arg (h : Fine s a m b f A x₁ x₂ y₁ y₂) (hs : 0 < s) {x : ℝ} (hx : x ∉ ends x₁ x₂ y₁ y₂) (h0 : (localCoord f x).re = s) :
    Tendsto A (𝓝[H] (x : ℂ)) (𝓝 (if 0 < x then π / 2 else -(3 * π / 2))) := by
  have hx2 : 0 < x₂ := h.hx.1.trans h.hx.2
  have hy2 : 0 < y₂ := h.hy.1.trans h.hy.2
  rcases Fine.of_right h hs hx h0 with h1 | h1
  · rw [ite_eq_left (hx2.trans h1)]; exact (Fine.right_lim h).1 x h1
  · rw [ite_eq_right (by linarith)]; exact (Fine.right_lim h).2 x h1

end IGBlueprint.Lib.N79_1Pos.Ftm
