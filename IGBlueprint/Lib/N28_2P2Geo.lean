import IGBlueprint.Lib.N27_4FinScene

/-!
# Node 28.2, piece P2: the plane geometry of two lines which may touch the segment between their roots

Node 27.4 assumes that the two lines stay in the open half-plane up to the first contact. The lines of a gate may
touch the real line strictly between the two roots. `Btw` is this weaker condition. The lemmas of node 27.4 on the
boundary line behind the first contact and behind a landing hold for it with the same proofs.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N28_2P2

open IGBlueprint IGBlueprint.Lib.N27_4Fin InteractingSLE InteractingSLE.Restart
open QuantumZipper (Hbar)

/-- `z` is not on the real ray from `x` in the direction `c`. -/
def Off (c x : ℝ) (z : ℂ) : Prop := ∀ u ≥ (0 : ℝ), z ≠ ((x + c * u : ℝ) : ℂ)

/-- `z` is in the closed half-plane, and if it is real, then it is strictly between the roots. -/
def Btw (e : Side) (xa xb : ℝ) (z : ℂ) : Prop :=
  0 ≤ z.im ∧ (z.im = 0 → 0 < e.sign * (z.re - xa) ∧ 0 < e.sign * (xb - z.re))

theorem Btw.off_b {e : Side} {xa xb : ℝ} {z : ℂ} (h : Btw e xa xb z) : Off e.sign xb z := by
  intro u hu hz
  have h1 := (h.2 (by rw [hz, Complex.ofReal_im])).2
  rw [hz, Complex.ofReal_re] at h1
  have h2 := side_sq e
  nlinarith

theorem Btw.off_a {e : Side} {xa xb : ℝ} {z : ℂ} (h : Btw e xa xb z) : Off (-e.sign) xa z := by
  intro u hu hz
  have h1 := (h.2 (by rw [hz, Complex.ofReal_im])).1
  rw [hz, Complex.ofReal_re] at h1
  have h2 := side_sq e
  nlinarith

theorem btw_of_pos {e : Side} {xa xb : ℝ} {z : ℂ} (h : 0 < z.im) : Btw e xa xb z :=
  ⟨h.le, fun h1 => absurd h1 h.ne'⟩

theorem ray_back' {Δ : ℝ≥0 → ℂ} {T : ℝ≥0} {x c : ℝ} (hc : c ≠ 0) (h0 : Δ 0 = x)
    (hd : ContinuousOn Δ (Icc 0 T)) (hi : InjOn Δ (Icc 0 T)) (hoff : ∀ t ∈ Ioc 0 T, Off c x (Δ t)) :
    N27_4Fin.Ray (back Δ T x c) := by
  have hmem : ∀ {u : ℝ}, 0 ≤ u → (T - u).toNNReal ∈ Icc 0 T := fun h =>
    ⟨bot_le, by rw [Real.toNNReal_le_iff_le_coe]; linarith⟩
  refine ⟨?_, ?_, ?_⟩
  · have e : Ici (0 : ℝ) = Icc 0 (T : ℝ) ∪ Ici (T : ℝ) := (Icc_union_Ici_eq_Ici T.2).symm
    rw [e]
    refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Ici
    · refine ContinuousOn.congr (f := fun u : ℝ => Δ ((T : ℝ) - u).toNNReal) ?_ fun u hu => back_le hu.2
      exact hd.comp (by fun_prop) fun u hu => hmem hu.1
    · refine ContinuousOn.congr (f := fun u : ℝ => ((x + c * (u - T) : ℝ) : ℂ)) (by fun_prop)
        fun u hu => back_ge h0 hu
  · intro u hu v hv he
    rcases le_or_gt u T with h1 | h1 <;> rcases le_or_gt v T with h2 | h2
    · rw [back_le h1, back_le h2] at he
      have h3 := hi (hmem hu) (hmem hv) he
      rw [Real.toNNReal_eq_toNNReal_iff (by linarith) (by linarith)] at h3
      linarith
    · rcases h1.eq_or_lt with h5 | h5
      · rw [back_le h1, back_ge h0 h2.le, ← h5, sub_self, Real.toNNReal_zero, h0] at he
        have h6 := Complex.ofReal_injective he
        have : c * (v - T) = 0 := by rw [← h5]; linarith
        rcases mul_eq_zero.1 this with h7 | h7
        · exact absurd h7 hc
        · linarith
      · rw [back_le h1, back_ge h0 h2.le] at he
        exact absurd he (hoff _ ⟨Real.toNNReal_pos.2 (by linarith), (hmem hu).2⟩ _ (by linarith))
    · rcases h2.eq_or_lt with h5 | h5
      · rw [back_le h2, back_ge h0 h1.le, ← h5, sub_self, Real.toNNReal_zero, h0] at he
        have h6 := Complex.ofReal_injective he
        have : c * (u - T) = 0 := by rw [← h5]; linarith
        rcases mul_eq_zero.1 this with h7 | h7
        · exact absurd h7 hc
        · linarith
      · rw [back_le h2, back_ge h0 h1.le] at he
        exact absurd he.symm (hoff _ ⟨Real.toNNReal_pos.2 (by linarith), (hmem hv).2⟩ _ (by linarith))
    · rw [back_ge h0 h1.le, back_ge h0 h2.le] at he
      have h6 := Complex.ofReal_injective he
      have := mul_left_cancel₀ hc (add_left_cancel h6)
      linarith
  · have h1 : Tendsto (fun u : ℝ => |c| * u - (|x| + |c| * T)) atTop atTop :=
      tendsto_atTop_add_const_right _ _ (tendsto_id.const_mul_atTop (abs_pos.2 hc))
    refine tendsto_atTop_mono' _ ?_ h1
    filter_upwards [eventually_ge_atTop (T : ℝ)] with u hu
    rw [back_ge h0 hu, Complex.norm_real, Real.norm_eq_abs]
    have h2 : |c * (u - T)| = |c| * (u - T) := by rw [abs_mul, abs_of_nonneg (sub_nonneg.2 hu)]
    have h3 := abs_sub_abs_le_abs_sub (c * (u - T)) (-x)
    rw [h2, abs_neg, sub_neg_eq_add, add_comm (c * (u - T))] at h3
    linarith

/-- The boundary line of the outer domain. -/
theorem outer_banked' {ψ : ℂ → ℂ} {e : Side} {Γ Δ : ℝ≥0 → ℂ} {s₀ t₀ : ℝ≥0} {xa xb : ℝ}
    (h : Outer ψ (Γ '' Icc 0 s₀ ∪ Δ '' Icc 0 t₀)) (hx : 0 < e.sign * (xb - xa)) (hΓ0 : Γ 0 = xa)
    (hΔ0 : Δ 0 = xb) (hΓc : ContinuousOn Γ (Icc 0 s₀)) (hΔc : ContinuousOn Δ (Icc 0 t₀))
    (hΓi : InjOn Γ (Icc 0 s₀)) (hΔi : InjOn Δ (Icc 0 t₀)) (hΓu : ∀ s ∈ Ioc 0 s₀, Btw e xa xb (Γ s))
    (hΔu : ∀ t ∈ Ioc 0 t₀, Btw e xa xb (Δ t)) (hm : Γ s₀ = Δ t₀)
    (hf : ∀ s ≤ s₀, ∀ t ≤ t₀, Γ s = Δ t → s = s₀ ∧ t = t₀) :
    Banked ψ (glue (back Δ t₀ xb e.sign) (back Γ s₀ xa (-e.sign))) := by
  have he : e.sign ≠ 0 := by cases e <;> simp [Side.sign]
  have hee : e.sign * e.sign = 1 := by cases e <;> simp [Side.sign]
  have hR := ray_back' he hΔ0 hΔc hΔi fun t ht => (hΔu t ht).off_b
  have hL := ray_back' (neg_ne_zero.2 he) hΓ0 hΓc hΓi fun s hs => (hΓu s hs).off_a
  have h0 : back Δ t₀ xb e.sign 0 = back Γ s₀ xa (-e.sign) 0 := by rw [back_zero, back_zero, hm]
  have hΓb : ∀ s ∈ Icc 0 s₀, 0 ≤ (Γ s).im := fun s hs => by
    rcases eq_or_lt_of_le hs.1 with h1 | h1
    · rw [← h1, hΓ0]; simp
    · exact (hΓu s ⟨h1, hs.2⟩).1
  have hΔb : ∀ s ∈ Icc 0 t₀, 0 ≤ (Δ s).im := fun s hs => by
    rcases eq_or_lt_of_le hs.1 with h1 | h1
    · rw [← h1, hΔ0]; simp
    · exact (hΔu s ⟨h1, hs.2⟩).1
  have hreal : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → back Δ t₀ xb e.sign s = back Γ s₀ xa (-e.sign) t →
      s = 0 ∧ t = 0 := by
    intro s t hs ht hst
    rcases le_or_gt s t₀ with h1 | h1 <;> rcases le_or_gt t s₀ with h2 | h2
    · rw [back_le h1, back_le h2] at hst
      have h3 := hf _ (by rw [Real.toNNReal_le_iff_le_coe]; linarith) _
        (by rw [Real.toNNReal_le_iff_le_coe]; linarith) hst.symm
      have h4 : (s₀ : ℝ) - t = s₀ := by
        have := congrArg NNReal.toReal h3.1
        rwa [Real.coe_toNNReal _ (by linarith)] at this
      have h5 : (t₀ : ℝ) - s = t₀ := by
        have := congrArg NNReal.toReal h3.2
        rwa [Real.coe_toNNReal _ (by linarith)] at this
      constructor <;> linarith
    · rw [back_ge hΓ0 h2.le, back_le h1] at hst
      rcases h1.eq_or_lt with h4 | h4
      · rw [h4, sub_self, Real.toNNReal_zero, hΔ0] at hst
        have h5 := Complex.ofReal_injective hst
        have h6 : e.sign * (xb - xa) = -(e.sign * e.sign) * (t - s₀) := by rw [h5]; ring
        rw [h6, hee] at hx
        linarith
      · exact absurd hst ((hΔu _ ⟨Real.toNNReal_pos.2 (by linarith), by
          rw [Real.toNNReal_le_iff_le_coe]; linarith⟩).off_a _ (by linarith))
    · rw [back_ge hΔ0 h1.le, back_le h2] at hst
      rcases h2.eq_or_lt with h4 | h4
      · rw [h4, sub_self, Real.toNNReal_zero, hΓ0] at hst
        have h5 := Complex.ofReal_injective hst
        have h6 : e.sign * (xb - xa) = -(e.sign * e.sign) * (s - t₀) := by rw [← h5]; ring
        rw [h6, hee] at hx
        linarith
      · exact absurd hst.symm ((hΓu _ ⟨Real.toNNReal_pos.2 (by linarith), by
          rw [Real.toNNReal_le_iff_le_coe]; linarith⟩).off_b _ (by linarith))
    · rw [back_ge hΔ0 h1.le, back_ge hΓ0 h2.le] at hst
      have h5 := Complex.ofReal_injective hst
      have h6 : e.sign * (xb - xa) = -(e.sign * e.sign) * (s - t₀ + (t - s₀)) := by
        have : xb - xa = -e.sign * (t - s₀) - e.sign * (s - t₀) := by linarith
        rw [this]; ring
      rw [h6, hee] at hx
      linarith
  obtain ⟨g1, g2, g3⟩ := glue_line hR hL h0 hreal
  set K := Γ '' Icc 0 s₀ ∪ Δ '' Icc 0 t₀ with hKdef
  have hKc : IsClosed K := (isCompact_Icc.image_of_continuousOn hΓc).isClosed.union
    (isCompact_Icc.image_of_continuousOn hΔc).isClosed
  have hKH : ∀ z ∈ K, z ∉ QuantumZipper.H \ fillH K := fun z hz hn =>
    hn.2 ⟨hn.1, Or.inl (subset_closure hz)⟩
  have hΓr : ∀ s ∈ Icc 0 s₀, Γ s ∈ range (glue (back Δ t₀ xb e.sign) (back Γ s₀ xa (-e.sign))) :=
    fun s hs => ⟨-(s₀ - s), by
      rw [glue_neg (by have : (s : ℝ) ≤ s₀ := hs.2; linarith), neg_neg, back_time]⟩
  have hΔr : ∀ s ∈ Icc 0 t₀, Δ s ∈ range (glue (back Δ t₀ xb e.sign) (back Γ s₀ xa (-e.sign))) :=
    fun s hs => ⟨t₀ - s, by
      rw [glue_nonneg h0 (by have : (s : ℝ) ≤ t₀ := hs.2; linarith), back_time]⟩
  refine ⟨h.cont, h.hol, h.bij.injOn, h.far, g1, g2, g3, ?_, ?_⟩
  · rintro z hz ⟨t, ht⟩
    have hD := h.bij.mapsTo hz
    have hreal' : ∀ {r : ℝ}, ψ z = (r : ℂ) → False := fun hr => by
      have : (0 : ℝ) < (ψ z).im := hD.1
      rw [hr, Complex.ofReal_im] at this
      exact lt_irrefl _ this
    rcases le_or_gt t 0 with h1 | h1
    · rw [glue_neg h1] at ht
      rcases le_or_gt (-t) s₀ with h2 | h2
      · rw [back_le h2] at ht
        exact hKH _ (Or.inl ⟨_, ⟨bot_le, by rw [Real.toNNReal_le_iff_le_coe]; linarith⟩, ht⟩) hD
      · rw [back_ge hΓ0 h2.le] at ht; exact hreal' ht.symm
    · rw [glue_pos h1] at ht
      rcases le_or_gt t t₀ with h2 | h2
      · rw [back_le h2] at ht
        exact hKH _ (Or.inr ⟨_, ⟨bot_le, by rw [Real.toNNReal_le_iff_le_coe]; linarith⟩, ht⟩) hD
      · rw [back_ge hΔ0 h2.le] at ht; exact hreal' ht.symm
  · intro x
    have hxn : (x : ℂ) ∉ QuantumZipper.H := fun hh => by
      have : (0 : ℝ) < ((x : ℂ)).im := hh
      simp at this
    have hcl : ψ x ∈ closure (QuantumZipper.H \ fillH K) := by
      have h1 := h.bij.mapsTo.closure_of_continuousOn (by rw [closure_upper]; exact h.cont)
      exact h1 (by rw [closure_upper]; exact real_mem_Hbar x)
    have hsum : (0 : ℝ) ≤ (s₀ : ℝ) + t₀ := add_nonneg s₀.2 t₀.2
    have hj := boundary_cases hKc hsum (ζ := joinPath Γ s₀ Δ t₀) (continuousOn_joinPath hΓc hΔc hm)
      (mapsTo_joinPath (fun s hs => hΓb s hs) (fun s hs => hΔb s hs)) (image_joinPath hm)
      (x := xa) (y := xb) (by rw [joinPath_zero, hΓ0])
      (by rw [joinPath_end hm, hΔ0]) hcl (h.off _ hxn)
    rcases hj with (⟨s, hs, hs'⟩ | ⟨s, hs, hs'⟩) | ⟨h1, h2⟩
    · rw [← hs']; exact hΓr s hs
    · rw [← hs']; exact hΔr s hs
    · have hz : ψ x = ((ψ x).re : ℂ) := Complex.ext rfl (by simp [h1])
      set r := (ψ x).re with hr
      rw [hz]
      by_cases h3 : 0 < e.sign * (r - xb)
      · refine ⟨t₀ + e.sign * (r - xb), ?_⟩
        rw [glue_pos (by linarith [t₀.2]), back_ge hΔ0 (by linarith), add_sub_cancel_left,
          ← mul_assoc, hee, one_mul, add_sub_cancel]
      · have h4 : 0 < -e.sign * (r - xa) := by
          rw [mem_uIcc, not_or, not_and_or, not_and_or] at h2
          cases e <;> simp [Side.sign] at hx h3 h2 ⊢
          · rcases h2.2 with h5 | h5 <;> linarith
          · rcases h2.1 with h5 | h5 <;> linarith
        refine ⟨-(s₀ + -e.sign * (r - xa)), ?_⟩
        rw [glue_neg (by linarith [s₀.2]), neg_neg, back_ge hΓ0 (by linarith), add_sub_cancel_left,
          ← mul_assoc, neg_mul_neg, hee, one_mul, add_sub_cancel]

end IGBlueprint.Lib.N28_2P2
