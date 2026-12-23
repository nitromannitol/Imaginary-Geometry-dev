import IGBlueprint.Lib.N67_2FinTal
import IGBlueprint.Lib.N67_2FinBas
import IGBlueprint.Lib.N51_1FinKrnSid

/-!
# Node 67.2: the step `TailStep`

`Sit.cho`: the chord and the radial path of a situation. The stop of the bank `s` is a real point of the lap next to the root. By `Cho.base` the outer part
of its ray is on the lifted path, so on the rim, and the bank ends along it. A visited point of the shore beyond the stop would give an earlier candidate.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N67_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N49_3Fin (toH)
open IGBlueprint.Lib.N51_1Fin.Tre (Cut trace_past)
open IGBlueprint.Lib.N57_2Fin (liftC lc wp)
open IGBlueprint.Lib.N47_2Fin (mem0 mem1 run_mem)

local notation "I" => unitInterval

variable {u : ℂ}

/-- What the steps use of the chord, the radial path and the banks. -/
structure Core (u : ℂ) (r : Radial) (T : ℝ≥0) (c : Curve) (t : ℝ) (Z : BankPair) : Prop where
  cho : Cho u r T c t
  inner : (c.part 0 t).finish ∈ half
  occ : Z.occupiedAt u (liftC r)
  start : (liftC r).start = pole
  finish : (liftC r).finish = pt 0

variable {r : Radial} {T : ℝ≥0} {c : Curve} {t : ℝ} {Z : BankPair}

namespace Core

variable (h : Core u r T c t Z)
include h

theorem rim_cl : Z.rim ⊆ closure half := subset_union_right.trans h.occ.1.2.2.1
theorem rim_trace : Z.rim ⊆ (liftC r).trace := union_subset (h.occ.1.1.2.2.2.2.2.2.1 .left).1 (h.occ.1.1.2.2.2.2.2.2.1 .right).1
theorem mem0' : ∀ s, (Z s).run 0 = pt 0 := fun s => (h.occ.1.1.1 s).2.1.trans h.finish
theorem mem1' : ∀ s, (Z s).run 1 = pole := fun s => (h.occ.1.1.1 s).2.2.trans h.start
theorem F_cont : ContinuousOn (coverIn u) Z.closed := (N59_2Fin.continuous_diskToHalf u h.cho.mem).comp_continuousOn h.occ.2.1
omit h in
theorem bank_rim (s : Side) : (Z s).trace ⊆ Z.rim := by cases s; exacts [subset_union_left, subset_union_right]

/-- Real points of the lifted path are on the rim. -/
theorem real_rim {y : ℝ} (hy : realPt y ∈ (liftC r).trace) : realPt y ∈ Z.rim := by
  have h1 : realPt y ∈ Z.closed := by
    rw [h.occ.1.2.1]
    exact fun h' => connectedComponentIn_subset _ _ h' hy
  have h2 : IsClosed Z.closed := h.occ.1.1.2.2.2.2.2.2.2.2.2.2.1
  rw [← h.occ.1.1.2.2.2.2.2.2.2.2.2.2.2.2, h2.frontier_eq]
  refine ⟨h1, fun h' => ?_⟩
  have h3 : pt ⁻¹' interior Z.closed ∈ 𝓝 (y : ℂ) := (isOpen_interior.preimage OnePoint.continuous_coe).mem_nhds h'
  have h4 : Tendsto (fun ε : ℝ => (y : ℂ) - ε * Complex.I) (𝓝[>] 0) (𝓝 (y : ℂ)) := by
    have : Continuous fun ε : ℝ => (y : ℂ) - ε * Complex.I := by fun_prop
    have h5 := this.tendsto 0
    simp only [Complex.ofReal_zero, zero_mul, sub_zero] at h5
    exact h5.mono_left nhdsWithin_le_nhds
  obtain ⟨ε, h5, h6⟩ := ((h4.eventually h3).and self_mem_nhdsWithin).exists
  have h7 : 0 ≤ ((y : ℂ) - ε * Complex.I).im := N1_1.mem_closure_half (h.occ.1.2.2.1 (interior_subset h5))
  rw [Complex.sub_im, Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re] at h7
  have h8 : (0 : ℝ) < ε := h6
  linarith

theorem half_in {x : Sph} (hx : x ∈ half) : coverIn u x ∈ half := by
  obtain ⟨p, hp, e⟩ := N57_2Fin.cov_disc u hx
  show diskToHalf u (coverDisk u x) ∈ half
  rw [← e]; exact N49_3Fin.toH_mem_half h.cho.mem hp

/-- A point of the closed half-plane whose image is real and not `0` is `wp α` with real `α`. -/
theorem real_of {v : Sph} (hv : v ∈ closure half) {x : ℝ} (hx : x ≠ 0) (e : coverIn u v = realPt x) : ∃ α : ℝ, α ≠ 0 ∧ v = wp α := by
  have h1 : v ∉ half := fun h' => N7_3Fin.realPt_not_half x (e ▸ h.half_in h')
  induction v using OnePoint.rec with
  | infty =>
    exfalso
    have h2 : coverIn u pole = realPt x := e
    rw [N56_9Fin.coverIn_pole h.cho.mem, ← N7_3Fin.realPt_zero] at h2
    exact hx (Complex.ofReal_injective (OnePoint.coe_injective h2)).symm
  | coe q =>
    have h2 : 0 ≤ q.im := N1_1.mem_closure_half hv
    have h3 : q.im = 0 := le_antisymm (not_lt.1 fun h' => h1 ⟨q, h', rfl⟩) h2
    have h4 : q = (q.re : ℂ) := Complex.ext rfl (by simpa using h3)
    have h5 : q.re ≠ 0 := fun h' => by
      have h6 : coverIn u (pt q) = realPt x := e
      rw [h4, h', Complex.ofReal_zero, N56_9Fin.coverIn_zero] at h6
      exact N7_3Fin.realPt_not_half x (h6 ▸ ⟨u, h.cho.mem, rfl⟩)
    refine ⟨-(q.re)⁻¹, neg_ne_zero.2 (inv_ne_zero h5), ?_⟩
    show pt q = exchange (pt _)
    rw [N59_2Fin.exchange_of_ne (Complex.ofReal_ne_zero.2 (neg_ne_zero.2 (inv_ne_zero h5)))]
    refine congrArg pt ?_
    conv_lhs => rw [h4]
    push_cast; rw [inv_neg, inv_inv, neg_neg]

omit h in
/-- The point `wp α` on the ray of the bank. -/
theorem wp_ray (s : Side) {q : ℝ} (hq : 0 < q) : realPt (s.sign * q) = wp ((s.opp.sign / q : ℝ) : ℂ) := by
  have h1 : (s.opp.sign / q : ℝ) ≠ 0 := div_ne_zero (by cases s <;> simp [Side.opp, Side.sign]) hq.ne'
  show pt _ = exchange (pt _)
  rw [N59_2Fin.exchange_of_ne (Complex.ofReal_ne_zero.2 h1), ← Complex.ofReal_inv, ← Complex.ofReal_neg]
  refine congrArg (fun y : ℝ => pt (y : ℂ)) ?_
  cases s <;> simp [Side.opp, Side.sign, div_neg]

/-- **The ray over a visited part of the shore is on the rim.** -/
theorem ray_rim (s : Side) {θ : ℝ} (hθ : θ ∈ Ioo 0 (2 * π)) (hσ : 0 < s.opp.sign * sh u θ) (hv : realPt (sh u θ) ∈ coverIn u '' (liftC r).trace)
    {q : ℝ} (hq : 0 < q) (hq' : s.opp.sign / q ∈ uIcc 0 (θ - 2 * u.arg)) : realPt (s.sign * q) ∈ Z.rim ∧ 2 * u.arg + s.opp.sign / q ∈ Ioo 0 (2 * π) ∧
      coverIn u (realPt (s.sign * q)) = realPt (sh u (2 * u.arg + s.opp.sign / q)) ∧ 0 < s.opp.sign * sh u (2 * u.arg + s.opp.sign / q) := by
  have h1 := two_arg h.cho.mem
  have hm := sh_mono h.cho.mem
  have h0 := sh_zero h.cho.mem
  have key : 2 * u.arg + s.opp.sign / q ∈ Ioo 0 (2 * π) ∧ 0 < s.opp.sign * sh u (2 * u.arg + s.opp.sign / q) ∧
      s.opp.sign * sh u (2 * u.arg + s.opp.sign / q) ≤ s.opp.sign * sh u θ := by
    generalize hσe : s.opp = σ at *
    cases σ
    · simp only [Side.sign] at hσ hq' ⊢
      have h2 : θ < 2 * u.arg := by
        by_contra! h3
        have := hm.monotoneOn h1 hθ h3
        rw [h0] at this; linarith
      rw [uIcc_of_ge (by linarith)] at hq'
      have h3 : (-1 : ℝ) / q < 0 := div_neg_of_neg_of_pos (by norm_num) hq
      have h4 : 2 * u.arg + -1 / q ∈ Ioo 0 (2 * π) := ⟨by linarith [hθ.1, hq'.1], by linarith [h1.2]⟩
      have h5 := hm h4 h1 (by linarith)
      have h6 := hm.monotoneOn hθ h4 (by linarith [hq'.1])
      rw [h0] at h5
      exact ⟨h4, by linarith, by linarith⟩
    · simp only [Side.sign] at hσ hq' ⊢
      have h2 : 2 * u.arg < θ := by
        by_contra! h3
        have := hm.monotoneOn hθ h1 h3
        rw [h0] at this; linarith
      rw [uIcc_of_le (by linarith)] at hq'
      have h3 : (0 : ℝ) < 1 / q := by positivity
      have h4 : 2 * u.arg + 1 / q ∈ Ioo 0 (2 * π) := ⟨by linarith [h1.1], by linarith [hθ.2, hq'.2]⟩
      have h5 := hm h1 h4 (by linarith)
      have h6 := hm.monotoneOn h4 hθ (by linarith [hq'.2])
      rw [h0] at h5
      exact ⟨h4, by linarith, by linarith⟩
  have h2 := h.cho.base (σ := s.opp) h.inner hv key.1 key.2.1 key.2.2
  rw [show 2 * u.arg + s.opp.sign / q - 2 * u.arg = s.opp.sign / q by ring, ← wp_ray s hq] at h2
  refine ⟨h.real_rim h2, key.1, ?_, key.2.1⟩
  rw [wp_ray s hq, cover_real, toH_cis key.1]

/-- **The bank after its stop.** `tail`: it runs along the shore. `more`: a visited point of the shore beyond the stop gives earlier real points of the bank. -/
theorem tail (s : Side) {τ α x : ℝ} (hτ : τ ∈ I) (hα : s.opp.sign * α ∈ Ioo 0 (2 * π)) (hx : 0 < s.opp.sign * x) (e : (Z s).run τ = wp α)
    (e' : coverIn u (wp α) = realPt x) :
    coverIn u '' ((Z s).run '' Icc τ 1) ⊆ closure s.opp.physicalRay \ {pole} ∧
    (∀ y, 0 < s.opp.sign * y → s.opp.sign * y ≤ s.opp.sign * x → realPt y ∈ coverIn u '' ((Z s).run '' Icc τ 1)) ∧
    ∀ y, s.opp.sign * x < s.opp.sign * y → realPt y ∈ coverIn u '' (liftC r).trace → ∀ B : Finset ℝ, ∃ t₁ ∈ Ioo 0 τ, ∃ x₁ α₁ : ℝ, x₁ ∉ B ∧ x₁ ≠ x ∧
      0 < s.opp.sign * x₁ ∧ s.opp.sign * α₁ ∈ Ioo 0 (2 * π) ∧ (Z s).run t₁ = wp α₁ ∧ coverIn u (wp α₁) = realPt x₁ := by
  have hu := h.cho.mem
  have h1 := two_arg hu
  have hm := sh_mono hu
  have h0 := sh_zero hu
  have hσσ : s.opp.sign * s.opp.sign = 1 := by cases s <;> simp [Side.opp, Side.sign]
  rw [cover_real] at e'
  obtain ⟨hθ, hsx⟩ := sh_in hu hα hx e'
  -- the point of the stop on the ray
  set q₀ : ℝ := 1 / (s.opp.sign * α) with hq₀
  have hq0 : 0 < q₀ := one_div_pos.2 hα.1
  have hqα : s.opp.sign / q₀ = α := by
    rw [hq₀, one_div, div_inv_eq_mul, ← mul_assoc, hσσ, one_mul]
  have e1 : (Z s).run τ = realPt (s.sign * q₀) := by rw [e, wp_ray s hq0, hqα]
  have hocc := h.occ.1
  have hvis : realPt (sh u (2 * u.arg + α)) ∈ coverIn u '' (liftC r).trace :=
    ⟨wp α, h.rim_trace (bank_rim s (e ▸ run_mem _ hτ)), by rw [cover_real, toH_cis hθ]⟩
  have hin : ∀ q ≥ q₀, s.opp.sign / q ∈ uIcc 0 α := fun q hq => by
    have hq' : 0 < q := hq0.trans_le hq
    have h2 : 1 / q ≤ s.opp.sign * α := by
      rw [show s.opp.sign * α = 1 / q₀ by rw [hq₀, one_div_one_div]]; exact one_div_le_one_div_of_le hq0 hq
    have h3 : 0 < 1 / q := one_div_pos.2 hq'
    rw [mem_uIcc]
    cases s <;> simp only [Side.opp, Side.sign] at h2 ⊢
    · left; exact ⟨h3.le, by linarith⟩
    · right; rw [neg_div]; exact ⟨by linarith, by linarith⟩
  have hrim := fun q (hq : q ≥ q₀) => h.ray_rim s hθ (by rw [hsx]; exact hx) hvis (hq0.trans_le hq)
    (by rw [show 2 * u.arg + α - 2 * u.arg = α by ring]; exact hin q hq)
  obtain ⟨t1, t2⟩ := ray_tail hocc.1 h.start h.finish h.rim_cl hocc.2.2.2 hq0 (fun q hq => (hrim q hq).1) hτ e1
  have hσ0 : ∀ {a b : ℝ}, s.opp.sign * a < s.opp.sign * b → a ≠ b := fun h2 h3 => by rw [h3] at h2; exact lt_irrefl _ h2
  -- the value of `sh` on the two sides of `2 arg u`
  have hsm : ∀ θ ∈ Ioo 0 (2 * π), 0 < s.opp.sign * sh u θ → 0 < s.opp.sign * (θ - 2 * u.arg) := fun θ hθ' h2 => by
    by_contra! h3
    cases s <;> simp only [Side.opp, Side.sign] at h2 h3
    · have := hm.monotoneOn hθ' h1 (by linarith); rw [h0] at this; linarith
    · have := hm.monotoneOn h1 hθ' (by linarith); rw [h0] at this; linarith
  refine ⟨?_, fun y hy hyx => ?_, fun y hy hv B => ?_⟩
  · rw [t1]
    rintro _ ⟨_, (rfl | ⟨q, hq, rfl⟩), rfl⟩
    · rw [N56_9Fin.coverIn_pole hu, ← N7_3Fin.realPt_zero]
      exact ⟨N14_1.zero_mem_closure_ray _, fun h2 => real_pole _ h2⟩
    · obtain ⟨-, -, h2, h3⟩ := hrim q hq
      show coverIn u (realPt (s.sign * q)) ∈ _
      rw [h2]
      refine ⟨subset_closure ⟨_, ?_, rfl⟩, fun h2 => real_pole _ h2⟩
      show (0 : ℝ) < s.opp.sign * _
      exact h3
  · obtain ⟨θ, hθ', rfl⟩ := sh_surj hu y
    have h2 := hsm θ hθ' hy
    have h3 : s.opp.sign * (θ - 2 * u.arg) ≤ s.opp.sign * α := by
      by_contra! h3
      cases s <;> simp only [Side.opp, Side.sign] at h3 hyx
      · have := hm hθ hθ' (by linarith); rw [hsx] at this; linarith
      · have := hm hθ' hθ (by linarith); rw [hsx] at this; linarith
    have hq : q₀ ≤ 1 / (s.opp.sign * (θ - 2 * u.arg)) := one_div_le_one_div_of_le h2 h3
    have h4 := (hrim _ hq).2.2.1
    rw [one_div, div_inv_eq_mul, ← mul_assoc, hσσ, one_mul, show 2 * u.arg + (θ - 2 * u.arg) = θ by ring] at h4
    rw [t1]
    exact ⟨_, Or.inr ⟨_, hq, rfl⟩, by rw [← h4, one_div]⟩
  · obtain ⟨θ, hθ', rfl⟩ := sh_surj hu y
    have hy0 := hx.trans hy
    have h2 := hsm θ hθ' hy0
    have h3 : s.opp.sign * α < s.opp.sign * (θ - 2 * u.arg) := by
      by_contra! h3
      cases s <;> simp only [Side.opp, Side.sign] at h3 hy
      · have := hm.monotoneOn hθ' hθ (by linarith); rw [hsx] at this; linarith
      · have := hm.monotoneOn hθ hθ' (by linarith); rw [hsx] at this; linarith
    -- an angle between the two, which is not over the finite set
    have hinf : (Ioo (s.opp.sign * α) (s.opp.sign * (θ - 2 * u.arg)) \ {a | sh u (2 * u.arg + s.opp.sign * a) ∈ B}).Nonempty := by
      have h4 : {a | a ∈ Ioo (s.opp.sign * α) (s.opp.sign * (θ - 2 * u.arg)) ∧ sh u (2 * u.arg + s.opp.sign * a) ∈ B}.Finite := by
        refine Set.Finite.of_finite_image (f := fun a => sh u (2 * u.arg + s.opp.sign * a)) (B.finite_toSet.subset (by rintro _ ⟨a, ha, rfl⟩; exact ha.2)) ?_
        intro a ha b hb hab
        have hr : ∀ a ∈ Ioo (s.opp.sign * α) (s.opp.sign * (θ - 2 * u.arg)), 2 * u.arg + s.opp.sign * a ∈ Ioo 0 (2 * π) := fun a ha => by
          cases s <;> simp only [Side.opp, Side.sign] at ha ⊢
          · exact ⟨by linarith [ha.1, hθ.1], by linarith [ha.2, hθ'.2]⟩
          · exact ⟨by linarith [ha.2, hθ'.1], by linarith [ha.1, hθ.2]⟩
        have h5 := hm.injOn (hr a ha.1) (hr b hb.1) hab
        cases s <;> simp only [Side.opp, Side.sign] at h5 <;> linarith
      obtain ⟨a, ha, ha'⟩ := ((Ioo_infinite h3).sdiff h4).nonempty
      exact ⟨a, ha, fun h5 => ha' ⟨ha, h5⟩⟩
    obtain ⟨a, ha, haB⟩ := hinf
    have ha0 : 0 < a := hα.1.trans ha.1
    set q₁ : ℝ := 1 / a with hq₁
    have hq1 : 0 < q₁ := one_div_pos.2 ha0
    have hqa : s.opp.sign / q₁ = s.opp.sign * a := by rw [hq₁, one_div, div_inv_eq_mul]
    set q₂ : ℝ := 1 / (s.opp.sign * (θ - 2 * u.arg)) with hq₂
    have hq2 : 0 < q₂ := one_div_pos.2 h2
    have hq21 : q₂ < q₁ := one_div_lt_one_div_of_lt ha0 ha.2
    have hq10 : q₁ < q₀ := one_div_lt_one_div_of_lt hα.1 ha.1
    have hin' : ∀ q ≥ q₂, s.opp.sign / q ∈ uIcc 0 (θ - 2 * u.arg) := fun q hq => by
      have hq' : 0 < q := hq2.trans_le hq
      have h4 : 1 / q ≤ s.opp.sign * (θ - 2 * u.arg) := by
        rw [show s.opp.sign * (θ - 2 * u.arg) = 1 / q₂ by rw [hq₂, one_div_one_div]]; exact one_div_le_one_div_of_le hq2 hq
      have h5 : 0 < 1 / q := one_div_pos.2 hq'
      rw [mem_uIcc]
      cases s <;> simp only [Side.opp, Side.sign] at h4 ⊢
      · left; exact ⟨h5.le, by linarith⟩
      · right; rw [neg_div]; exact ⟨by linarith, by linarith⟩
    have hrim' := fun q (hq : q ≥ q₂) => h.ray_rim s hθ' hy0 hv (hq2.trans_le hq) (hin' q hq)
    obtain ⟨t₁, ht₁, e2⟩ := side_real (s := s) hocc.1 h.start h.finish h.rim_cl hocc.2.2.2 hq1
      (by filter_upwards [Ioi_mem_nhds hq21] with q hq; exact (hrim' q (le_of_lt hq)).1)
    obtain ⟨-, h5, h6, h7⟩ := hrim' q₁ hq21.le
    rw [hqa] at h5 h6 h7
    have hss : s.sign * s.sign = 1 := by cases s <;> simp [Side.sign]
    have h8 : t₁ < τ := dir (s := s) (hocc.1.1 s).1 (h.mem0' s) (h.mem1' s) ((bank_rim s).trans h.rim_cl) (by rw [← mul_assoc, hss, one_mul]; exact hq1)
      (by rw [← mul_assoc, ← mul_assoc, hss, one_mul, one_mul]; exact hq10) ht₁ hτ e2 e1
    have h9 : 0 < t₁ := ht₁.1.lt_of_ne fun h' => by
      rw [← h', h.mem0' s, ← N7_3Fin.realPt_zero] at e2
      have := Complex.ofReal_injective (OnePoint.coe_injective e2)
      cases s <;> simp [Side.sign] at this <;> linarith
    refine ⟨t₁, ⟨h9, h8⟩, sh u (2 * u.arg + s.opp.sign * a), s.opp.sign * a, haB, fun h' => ?_, h7, ?_, ?_, ?_⟩
    · rw [← hsx] at h'
      have := hm.injOn h5 hθ h'
      have h10 : s.opp.sign * a = α := by linarith
      have h11 : a = s.opp.sign * α := by rw [← h10, ← mul_assoc, hσσ, one_mul]
      linarith [ha.1]
    · rw [← mul_assoc, hσσ, one_mul]
      refine ⟨ha0, ha.2.trans ?_⟩
      cases s <;> simp only [Side.opp, Side.sign] <;> linarith [hθ'.1, hθ'.2, h1.1, h1.2]
    · rw [e2, wp_ray s hq1, hqa]
    · rw [cover_real, toH_cis h5]

end Core

end IGBlueprint.Lib.N67_2Fin
