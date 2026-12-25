import IGBlueprint.Lib.PrintedHeightJumpAccess

/-! The comparison of the two arms of a contact when the incoming arm only misses the closed ray
of the straightened receiving line, and two small facts on charts. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.PrintedHeightJump
open IGBlueprint IGBlueprint.Lib.N27_2

/-- The comparison of the two arms of a contact, when the incoming arm only misses the closed ray
of the straightened receiving line. -/
lemma compare_slit {K : Set ℂ} {f : ℂ → ℂ} {L : ℂ → ℂ → ℝ} {F : Flattening}
    (hK : IsCompact K) (hc : ContinuousOn f K) (h : PairLift K f L) (hi : InjOn f K)
    (hF : PairLift univ F.F F.L) (e : Side) (a b : Passage) {s u v t : ℝ}
    (hu : s < u) (hv : v < t) (ca : ContinuousOn a.pos (Icc s u))
    (cb : ContinuousOn b.pos (Icc v t)) (x y : ℝ → ℝ)
    (hx : ∀ i ∈ Icc s u, (x i : ℂ) ∈ K ∧ f (x i) = a.pos i ∧
      (F.F (a.pos i)).im = 0 ∧ (s < i → e.sign * x i < 0 ∧ 0 < (F.F (a.pos i)).re))
    (hy : ∀ j ∈ Icc v t, (y j : ℂ) ∈ K ∧ f (y j) = b.pos j ∧
      (j < t → 0 < e.sign * y j ∧ -F.F (b.pos j) ∈ Complex.slitPlane))
    (hx0 : x s = 0) (hy0 : y t = 0) (ha : F.F (a.pos s) = 0) (hb : F.F (b.pos t) = 0) :
    L (y v) 0 + F.L (b.pos v) (b.pos t) - (L 0 (x u) + F.L (a.pos s) (a.pos u)) =
      Flattening.halfArg e (-F.F (b.pos v)) := by
  let i : unitInterval → ℝ := fun r => u - r.val * (u-s)
  let j : unitInterval → ℝ := fun r => t - r.val * (t-v)
  have ci : Continuous i := by unfold i; fun_prop
  have cj : Continuous j := by unfold j; fun_prop
  have imem (r : unitInterval) : i r ∈ Icc s u := by
    unfold i; constructor <;> nlinarith [r.property.1, r.property.2]
  have jmem (r : unitInterval) : j r ∈ Icc v t := by
    unfold j; constructor <;> nlinarith [r.property.1, r.property.2]
  have hor (r : unitInterval) : s < i r ∨ j r < t := by
    rcases r.property.1.eq_or_lt with h0|hr
    · left; simpa [i, ← h0] using hu
    · right; exact sub_lt_self _ (mul_pos hr (sub_pos.mpr hv))
  let p : unitInterval → ℂ := fun r => x (i r)
  let q : unitInterval → ℂ := fun r => y (j r)
  have pk (r) : p r ∈ K := (hx _ (imem r)).1
  have qk (r) : q r ∈ K := (hy _ (jmem r)).1
  have fp (r) : f (p r) = a.pos (i r) := (hx _ (imem r)).2.1
  have fq (r) : f (q r) = b.pos (j r) := (hy _ (jmem r)).2.1
  have cp := coord_continuous hK hc hi pk
    ((ca.comp_continuous ci imem).congr (fun r => (fp r).symm))
  have cq := coord_continuous hK hc hi qk
    ((cb.comp_continuous cj jmem).congr (fun r => (fq r).symm))
  have gap (r) : p r ≠ q r ∧ (p r - q r).arg = e.select 0 π := by
    apply ray_gap
    rcases (imem r).1.eq_or_lt with he|hli
    · rw [← he, hx0, mul_zero]
      exact ((hy _ (jmem r)).2.2 ((hor r).resolve_left (not_lt_of_ge he.ge))).1
    have hi' := ((hx _ (imem r)).2.2.2 hli).1
    rcases (jmem r).2.eq_or_lt with he|hlj
    · rwa [he, hy0, mul_zero]
    exact hi'.trans ((hy _ (jmem r)).2.2 hlj).1
  have slit (r) : F.F (f (p r)) - F.F (f (q r)) ∈ Complex.slitPlane := by
    rw [fp, fq]
    rcases (jmem r).2.eq_or_lt with he|hlj
    · rw [Complex.mem_slitPlane_iff]
      left
      rw [he, hb, sub_zero]
      exact ((hx _ (imem r)).2.2.2 ((hor r).resolve_right (not_lt_of_ge he.ge))).2
    have hz := ((hy _ (jmem r)).2.2 hlj).2
    rcases (imem r).1.eq_or_lt with he|hli
    · rwa [← he, ha, zero_sub]
    have hp := ((hx _ (imem r)).2.2.2 hli).2
    have h0 := (hx _ (imem r)).2.2.1
    rw [Complex.mem_slitPlane_iff] at hz ⊢
    rcases hz with hz|hz
    · left
      rw [Complex.neg_re] at hz
      rw [Complex.sub_re]
      linarith
    · right
      rw [Complex.neg_im] at hz
      rwa [Complex.sub_im, h0, zero_sub]
  have key := increment hc h hi hF cp cq pk qk (fun r => (gap r).1) (fun r => (gap r).2) slit
  simp only [fp, fq] at key
  simp only [p, q, i, j, show (0 : unitInterval).val = 0 by rfl, show (1 : unitInterval).val = 1 by rfl, zero_mul,
    sub_zero, one_mul, sub_sub_cancel, hx0, hy0, Complex.ofReal_zero] at key
  have h0 : (F.F (a.pos u)).arg = 0 := by
    have harg := (hx u (right_mem_Icc.mpr hu.le)).2.2
    exact Complex.arg_eq_zero_iff.mpr ⟨(harg.2 hu).2.le,harg.1⟩
  have hpos := ((hy v (left_mem_Icc.mpr hv.le)).2.2 hv).2
  have half : Flattening.halfArg e (-F.F (b.pos v)) = (-F.F (b.pos v)).arg := by
    rcases eq_or_ne (-F.F (b.pos v)).im 0 with h1|h1
    · have h2 := (Complex.mem_slitPlane_iff.mp hpos).resolve_right (not_not.mpr h1)
      have h3 : (-F.F (b.pos v)).arg = 0 := Complex.arg_eq_zero_iff.mpr ⟨h2.le, h1⟩
      have h4 : (star (-F.F (b.pos v))).arg = 0 :=
        Complex.arg_eq_zero_iff.mpr ⟨by simpa using h2.le, by simpa using h1⟩
      cases e
      · change -(star (-F.F (b.pos v))).arg = _
        rw [h3, h4, neg_zero]
      · rfl
    · exact halfArg_eq e h1
  have heq : b.pos t = a.pos s := F.F.injective (hb.trans ha.symm)
  rw [ha, hb, zero_sub, sub_zero, h0, sub_zero, ← half] at key
  rw [heq] at key ⊢
  exact key

lemma side_sq (e : Side) (x : ℝ) : e.sign * (e.sign * x) = x := by
  cases e <;> simp [Side.sign]

/-- An interval of the coordinate read on the side `e`, as an interval of the real line. -/
lemma side_interval (e : Side) {p q : ℝ} (h : p < q) :
    min (e.sign*p) (e.sign*q) < max (e.sign*p) (e.sign*q) ∧
    (∀ z ∈ Icc (min (e.sign*p) (e.sign*q)) (max (e.sign*p) (e.sign*q)), e.sign*z ∈ Icc p q) ∧
    (∀ z, e.sign*z ∈ Ioo p q → z ∈ Ioo (min (e.sign*p) (e.sign*q)) (max (e.sign*p) (e.sign*q))) := by
  cases e
  · have h' : -q < -p := neg_lt_neg h
    simp only [Side.sign, neg_one_mul, min_eq_right h'.le, max_eq_left h'.le]
    refine ⟨h', fun z hz => ⟨?_, ?_⟩, fun z hz => ⟨?_, ?_⟩⟩ <;>
      linarith [hz.1, hz.2]
  · simp only [Side.sign, one_mul, min_eq_left h.le, max_eq_right h.le]
    exact ⟨h, fun z hz => hz, fun z hz => hz⟩

lemma chart_restrict {C : Set ℂ} {ψ : ℂ → ℂ} {c : Passage} {σ : Side} {X₀ X₁ x₀ x₁ : ℝ}
    {τ : ℝ → ℝ} (h : ChartAlong C ψ c σ X₀ X₁ τ) (hlt : x₀ < x₁) (hs : Icc x₀ x₁ ⊆ Icc X₀ X₁) :
    ChartAlong C ψ c σ x₀ x₁ τ := by
  obtain ⟨_, hd, him, hc, hi, hτ, hm, hmap, hv⟩ := h
  have hs' : H ∪ ((↑) : ℝ → ℂ) '' Icc x₀ x₁ ⊆ H ∪ ((↑) : ℝ → ℂ) '' Icc X₀ X₁ :=
    union_subset_union_right _ (image_mono hs)
  exact ⟨hlt, hd, him, hc.mono hs', hi.mono hs', hτ.mono hs, hm.mono hs, hmap.mono_left hs,
    fun x hx => hv x (hs hx)⟩

lemma range_receiving (e : Side) {ρ : ℝ} (hρ : 0 < ρ) : ∀ ξ ∈ Icc 0 ρ,
    -(e.sign*ξ) ∈ Icc (min 0 (-(e.sign*ρ))) (max 0 (-(e.sign*ρ))) := by
  intro ξ hξ
  cases e
  · simp only [Side.sign, neg_one_mul, neg_neg, min_eq_left hρ.le, max_eq_right hρ.le]
    exact hξ
  · simp only [Side.sign, one_mul, min_eq_right (neg_nonpos.mpr hρ.le),
      max_eq_left (neg_nonpos.mpr hρ.le)]
    exact ⟨neg_le_neg hξ.2, neg_nonpos.mpr hξ.1⟩

lemma range_incoming (e : Side) : ∀ ξ ∈ Icc (0:ℝ) 1,
    e.sign*ξ ∈ Icc (min 0 e.sign) (max 0 e.sign) := by
  intro ξ hξ
  cases e
  · simp only [Side.sign, neg_one_mul, min_eq_right (show (-1:ℝ) ≤ 0 by norm_num),
      max_eq_left (show (-1:ℝ) ≤ 0 by norm_num)]
    exact ⟨neg_le_neg hξ.2, neg_nonpos.mpr hξ.1⟩
  · simp only [Side.sign, one_mul, min_eq_left (zero_le_one' ℝ), max_eq_right (zero_le_one' ℝ)]
    exact hξ

end IGBlueprint.PrintedHeightJump
