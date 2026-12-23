import IGBlueprint.Lib.N34_4SideLocal
import IGBlueprint.Geometry

/-!
# The room is one side of its wall near a contact

A room is the image under `u ↦ exp u + z` of a component `dom` of the part of the log plane between two lines. At a
point of one wall which is not on the other one, `dom` is locally one side of that wall. So for any flattening of the
image of the wall there is a half disc in the room, and the closed room read through the logarithm stays on that side
(node 34.4, piece D2 of `bandReading`). The image room itself may touch the point from both sides (by another
translate), so the second statement is made in the log plane.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N34_4

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet SidePair)

/-- A proper line meets a small ball about one of its points only at times near that of the point. -/
theorem ProperLine.near_times {w : ℝ → ℂ} (hw : ProperLine w) (s : ℝ) {N : Set ℝ} (hN : N ∈ 𝓝 s) :
    ∃ ρ > 0, ∀ t, w t ∈ ball (w s) ρ → t ∈ N := by
  obtain ⟨B, hB⟩ := eventually_atTop.1 (hw.hi.eventually_gt_atTop ((w s).re + 1))
  obtain ⟨A, hA⟩ := eventually_atBot.1 (hw.lo.eventually_lt_atBot ((w s).re - 1))
  obtain ⟨U, hUN, hUo, hsU⟩ := _root_.mem_nhds_iff.1 hN
  have hK : IsCompact (w '' (Icc A B \ U)) := (isCompact_Icc.diff hUo).image hw.cont
  have hs : w s ∉ w '' (Icc A B \ U) := fun ⟨t, ht, h⟩ => ht.2 (by rw [hw.inj h]; exact hsU)
  obtain ⟨ρ, hρ, hsub⟩ := Metric.isOpen_iff.1 hK.isClosed.isOpen_compl _ hs
  refine ⟨min ρ 1, lt_min hρ one_pos, fun t ht => hUN ?_⟩
  have h1 : |(w t).re - (w s).re| < 1 := by
    have := (mem_ball.1 ht).trans_le (min_le_right ρ 1)
    rw [Complex.dist_eq] at this
    have h := Complex.abs_re_le_norm (w t - w s)
    rw [Complex.sub_re] at h
    exact h.trans_lt this
  rw [abs_lt] at h1
  have htI : t ∈ Icc A B := by
    constructor
    · by_contra h
      have := hA t (not_le.1 h).le
      simp only [Function.comp] at this
      linarith [h1.1]
    · by_contra h
      have := hB t (not_le.1 h).le
      simp only [Function.comp] at this
      linarith [h1.2]
  by_contra htU
  exact hsub (ball_subset_ball (min_le_left _ _) ht) ⟨t, ⟨htI, htU⟩, rfl⟩

/-- The exponential is injective on a ball of radius one. -/
private lemma exp_add_inj_ball {c y y' z : ℂ} (hy : y ∈ ball c 1) (hy' : y' ∈ ball c 1)
    (h : Complex.exp y + z = Complex.exp y' + z) : y = y' := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (add_right_cancel h)
  have h2 : ‖y - y'‖ < 2 := by
    have := dist_triangle_right y y' c
    rw [Complex.dist_eq] at this
    linarith [mem_ball.1 hy, mem_ball.1 hy']
  have h3 : y - y' = (n : ℂ) * (2 * Real.pi * Complex.I) := by rw [hn]; ring
  have h4 : ‖y - y'‖ = |(n : ℝ)| * (2 * Real.pi) := by
    rw [h3, norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_intCast,
      Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_two]
  have h5 : n = 0 := by
    by_contra h0
    have : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs h0
    nlinarith [Real.pi_gt_three]
  rw [hn, h5]; simp

theorem wall_side {w o : ℝ → ℂ} {S S' O dom : Set ℂ} {z u₀ : ℂ} (hw : ProperLine w)
    (hS : SidePair w S S') (hO : IsOpen O) (hOc : closure O ⊆ O ∪ range o)
    (hdom : dom = connectedComponentIn (O ∩ S) u₀) {s : ℝ} (hu : w s ∈ closure dom) (hno : w s ∉ range o)
    (F : ℂ ≃ₜ ℂ)
    (hF0 : F (Complex.exp (w s) + z) = 0) {N : Set ℝ} (hN : N ∈ 𝓝 s)
    (hmono : StrictMonoOn (fun t => (F (Complex.exp (w t) + z)).re) N)
    (hreal : ∀ t ∈ N, (F (Complex.exp (w t) + z)).im = 0) :
    ∃ d : Side,
      (∀ᶠ p in 𝓝 (Complex.exp (w s) + z), 0 < d.sign * (F p).im →
        p ∈ (fun v => Complex.exp v + z) '' dom) ∧
      ∀ᶠ q in 𝓝 (w s), q ∈ closure dom → 0 ≤ d.sign * (F (Complex.exp q + z)).im := by
  set T : ℂ → ℂ := fun v => Complex.exp v + z with hT
  change ∃ d : Side, (∀ᶠ p in 𝓝 (T (w s)), 0 < d.sign * (F p).im → p ∈ T '' dom) ∧
      ∀ᶠ q in 𝓝 (w s), q ∈ closure dom → 0 ≤ d.sign * (F (T q)).im
  change F (T (w s)) = 0 at hF0
  change StrictMonoOn (fun t => (F (T (w t))).re) N at hmono
  change ∀ t ∈ N, (F (T (w t))).im = 0 at hreal
  have hTc : Continuous T := Complex.continuous_exp.add continuous_const
  have hTo : IsOpenMap T := (Homeomorph.addRight z).isOpenMap.comp Complex.isOpenMap_exp
  obtain ⟨hSo, hSo', hdisj, hcov⟩ := hS.props hw
  have hsub : dom ⊆ O ∩ S := hdom ▸ connectedComponentIn_subset _ _
  have hFTc : Continuous fun q => (F (T q)).im := Complex.continuous_im.comp (F.continuous.comp hTc)
  -- times near `s` at which the wall stays near the point
  set N' := N ∩ w ⁻¹' ball (w s) 1 with hN'
  have hN'n : N' ∈ 𝓝 s := inter_mem hN (hw.cont.continuousAt.preimage_mem_nhds (ball_mem_nhds _ one_pos))
  obtain ⟨δ, hδ, hδN⟩ := Metric.mem_nhds_iff.1 hN'n
  have hφc : Continuous fun t => (F (T (w t))).re :=
    Complex.continuous_re.comp (F.continuous.comp (hTc.comp hw.cont))
  have m1 : s - δ / 2 ∈ N' := hδN (by
    rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
  have m2 : s + δ / 2 ∈ N' := hδN (by
    rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
  have msN : s ∈ N := mem_of_mem_nhds hN
  have l1 : (F (T (w (s - δ / 2)))).re < 0 := by
    have := hmono m1.1 msN (by linarith)
    simpa only [hF0, Complex.zero_re] using this
  have l2 : 0 < (F (T (w (s + δ / 2)))).re := by
    have := hmono msN m2.1 (by linarith)
    simpa only [hF0, Complex.zero_re] using this
  set ε := min (-(F (T (w (s - δ / 2)))).re) (F (T (w (s + δ / 2)))).re with hε
  have hε0 : 0 < ε := lt_min (by linarith) l2
  have hline : ∀ q ∈ ball (0 : ℂ) ε, q.im = 0 → ∃ t ∈ N', F (T (w t)) = q := by
    intro q hq hqim
    have hqre : |q.re| < ε := (Complex.abs_re_le_norm q).trans_lt (by simpa using hq)
    rw [abs_lt] at hqre
    have hq' : q.re ∈ Icc (F (T (w (s - δ / 2)))).re (F (T (w (s + δ / 2)))).re := by
      constructor
      · have := min_le_left (-(F (T (w (s - δ / 2)))).re) (F (T (w (s + δ / 2)))).re
        linarith [hqre.1]
      · exact hqre.2.le.trans (min_le_right _ _)
    obtain ⟨t, ht, htq⟩ := intermediate_value_Icc (by linarith : s - δ / 2 ≤ s + δ / 2)
      hφc.continuousOn hq'
    have htN : t ∈ N' := hδN (by
      rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2])
    exact ⟨t, htN, Complex.ext htq (by rw [hreal t htN.1, hqim])⟩
  -- a small ball about the point of the wall in the log plane
  have huO : w s ∈ O := (hOc (closure_mono (fun y hy => (hsub hy).1) hu)).resolve_right hno
  set D := F ⁻¹' ball (0 : ℂ) ε with hD
  have hDo : IsOpen D := isOpen_ball.preimage F.continuous
  have hpD : T (w s) ∈ D := by
    show F (T (w s)) ∈ ball (0 : ℂ) ε
    rw [hF0]; exact mem_ball_self hε0
  have hB : O ∩ T ⁻¹' D ∩ ball (w s) 1 ∈ 𝓝 (w s) :=
    inter_mem ((hO.inter (hDo.preimage hTc)).mem_nhds ⟨huO, hpD⟩) (ball_mem_nhds _ one_pos)
  obtain ⟨ρ₁, hρ₁, hnear⟩ := ProperLine.near_times hw s hN
  obtain ⟨M, hM, T₁, hT₁c, hMT₁, hT₁B⟩ := side_locally hw hS s hB
  have hS' : SidePair w S' S := by
    rcases hS with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr ⟨h2, h1⟩
    · exact Or.inl ⟨h2, h1⟩
  obtain ⟨M', hM', T₂, hT₂c, hMT₂, hT₂B⟩ := side_locally hw hS' s hB
  obtain ⟨ρ, hρ, hρsub⟩ := Metric.mem_nhds_iff.1 (inter_mem hM hM')
  set r := min ρ ρ₁ with hr
  have hr0 : 0 < r := lt_min hρ hρ₁
  have hrM : ball (w s) r ⊆ M ∩ M' := (ball_subset_ball (min_le_left _ _)).trans hρsub
  -- the local side of `S` lies in the room
  have hne : (dom ∩ ball (w s) r).Nonempty := by
    obtain ⟨y, hy1, hy2⟩ := mem_closure_iff.1 hu _ isOpen_ball (mem_ball_self hr0)
    exact ⟨y, hy2, hy1⟩
  have hdomT : dom ∩ ball (w s) r ⊆ T₁ := fun y hy => hMT₁ ⟨(hsub hy.1).2, (hrM hy.2).1⟩
  have hT₁O : T₁ ⊆ O ∩ S := fun y hy => ⟨(hT₁B hy).2.1.1, (hT₁B hy).1⟩
  have hT₁dom : T₁ ⊆ dom := by
    obtain ⟨y, hy⟩ := hne
    have hyT := hdomT hy
    have h := hT₁c.subset_connectedComponentIn hyT hT₁O
    have hy1 := hy.1
    rw [hdom] at hy1 ⊢
    rwa [connectedComponentIn_eq hy1]
  -- each local side lies on one side of the flattened wall
  have hone : ∀ (V : Set ℂ) (U : Set ℂ), IsPreconnected U → U ⊆ V ∩ (O ∩ T ⁻¹' D ∩ ball (w s) 1) →
      Disjoint V (range w) → (∀ y ∈ U, 0 < (F (T y)).im) ∨ (∀ y ∈ U, (F (T y)).im < 0) := by
    intro V U hU hUB hV
    have hsplit : U ⊆ {q | 0 < (F (T q)).im} ∪ {q | (F (T q)).im < 0} := by
      intro y hy
      rcases lt_trichotomy (F (T y)).im 0 with h | h | h
      · exact Or.inr h
      · obtain ⟨t, ht, hq⟩ := hline (F (T y)) (hUB hy).2.1.2 h
        have : y = w t := exp_add_inj_ball (hUB hy).2.2 ht.2 (F.injective hq).symm
        exact absurd (this ▸ mem_range_self t) (disjoint_left.1 hV (hUB hy).1)
      · exact Or.inl h
    exact hU.subset_or_subset (isOpen_lt continuous_const hFTc) (isOpen_lt hFTc continuous_const)
      (disjoint_left.2 fun q (h1 : 0 < (F (T q)).im) (h2 : (F (T q)).im < 0) => lt_asymm h1 h2) hsplit
  have hSw : Disjoint S (range w) := disjoint_left.2 fun y hy h => by
    have : y ∈ S ∪ S' := Or.inl hy
    rw [hcov] at this
    exact this h
  have hS'w : Disjoint S' (range w) := disjoint_left.2 fun y hy h => by
    have : y ∈ S ∪ S' := Or.inr hy
    rw [hcov] at this
    exact this h
  obtain ⟨d, hd⟩ : ∃ d : Side, ∀ y ∈ T₁, 0 < d.sign * (F (T y)).im := by
    rcases hone S T₁ hT₁c hT₁B hSw with h | h
    · exact ⟨.right, fun y hy => by simpa [Side.sign] using h y hy⟩
    · exact ⟨.left, fun y hy => by simpa [Side.sign] using h y hy⟩
  have hd0 : d.sign ≠ 0 := by cases d <;> norm_num [Side.sign]
  -- the images of the small ball fill a neighbourhood of the point
  have himg : T '' ball (w s) r ∈ 𝓝 (T (w s)) :=
    (hTo _ isOpen_ball).mem_nhds (mem_image_of_mem T (mem_ball_self hr0))
  have htri : ∀ q ∈ ball (w s) r, q ∈ S ∨ q ∈ S' ∨ (F (T q)).im = 0 := by
    intro q hq
    by_cases h : q ∈ range w
    · obtain ⟨t, rfl⟩ := h
      exact Or.inr (Or.inr (hreal t (hnear t (ball_subset_ball (min_le_right _ _) hq))))
    · have : q ∈ S ∪ S' := by rw [hcov]; exact h
      exact this.imp_right Or.inl
  -- the other side goes to the other side
  have hother : ∀ y ∈ T₂, d.sign * (F (T y)).im < 0 := by
    have hFc : Continuous fun a : ℝ => F.symm (⟨0, -(d.sign * a)⟩ : ℂ) := by
      refine F.symm.continuous.comp ?_
      have : (fun a : ℝ => (⟨0, -(d.sign * a)⟩ : ℂ)) = fun a : ℝ => -((d.sign * a : ℝ) : ℂ) * Complex.I := by
        funext a
        apply Complex.ext <;> simp
      rw [this]
      fun_prop
    have h0 : F.symm (⟨0, -(d.sign * 0)⟩ : ℂ) = T (w s) := by
      have : (⟨0, -(d.sign * 0)⟩ : ℂ) = 0 := by apply Complex.ext <;> simp
      rw [this, ← hF0, F.symm_apply_apply]
    have hev : ∀ᶠ a : ℝ in 𝓝[>] 0, F.symm (⟨0, -(d.sign * a)⟩ : ℂ) ∈ T '' ball (w s) r :=
      (hFc.tendsto' 0 _ h0 |>.mono_left nhdsWithin_le_nhds).eventually himg
    obtain ⟨a, ⟨q, hq, hqa⟩, ha⟩ := (hev.and self_mem_nhdsWithin).exists
    have ha0 : 0 < a := ha
    have him : (F (T q)).im = -(d.sign * a) := by rw [hqa, F.apply_symm_apply]
    have hd2 : d.sign * d.sign = 1 := by cases d <;> norm_num [Side.sign]
    have hneg : d.sign * (F (T q)).im < 0 := by
      rw [him]
      have : d.sign * -(d.sign * a) = -a := by rw [mul_neg, ← mul_assoc, hd2, one_mul]
      rw [this]; linarith
    have hqS' : q ∈ S' := by
      rcases htri q hq with h | h | h
      · exact absurd (hd q (hMT₁ ⟨h, (hrM hq).1⟩)) (not_lt.2 hneg.le)
      · exact h
      · rw [h, mul_zero] at hneg
        exact absurd hneg (lt_irrefl 0)
    have hqT : q ∈ T₂ := hMT₂ ⟨hqS', (hrM hq).2⟩
    intro y hy
    rcases hone S' T₂ hT₂c hT₂B hS'w with h | h
    · rcases d with _ | _
      all_goals
        have h1 := h q hqT
        have h2 := h y hy
        simp only [Side.sign] at hneg ⊢
        linarith
    · rcases d with _ | _
      all_goals
        have h1 := h q hqT
        have h2 := h y hy
        simp only [Side.sign] at hneg ⊢
        linarith
  refine ⟨d, ?_, ?_⟩
  · filter_upwards [himg] with p hp hpd
    obtain ⟨q, hq, rfl⟩ := hp
    rcases htri q hq with h | h | h
    · exact mem_image_of_mem T (hT₁dom (hMT₁ ⟨h, (hrM hq).1⟩))
    · exact absurd (hother q (hMT₂ ⟨h, (hrM hq).2⟩)) (not_lt.2 hpd.le)
    · rw [h, mul_zero] at hpd
      exact absurd hpd (lt_irrefl 0)
  · filter_upwards [ball_mem_nhds (w s) hr0] with q hq hqc
    have hcl : closure {y | 0 ≤ d.sign * (F (T y)).im} = {y | 0 ≤ d.sign * (F (T y)).im} :=
      (isClosed_le continuous_const (continuous_const.mul hFTc)).closure_eq
    have hq' : q ∈ closure (dom ∩ ball (w s) r) := by
      rw [Set.inter_comm]
      exact isOpen_ball.inter_closure ⟨hq, hqc⟩
    have := closure_mono (t := {y | 0 ≤ d.sign * (F (T y)).im})
      (fun y hy => (hd y (hdomT hy)).le) hq'
    rwa [hcl] at this

end IGBlueprint.Lib.N34_4
