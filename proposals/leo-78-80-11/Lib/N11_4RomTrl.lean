import IGBlueprint.Lib.N11_4RomPth
import IGBlueprint.Lib.N11_4RomArc

/-!
# Node 11.4, the room lemma: room from a lane and what lies beyond

`Lane₀`, `Lane`: the tube `S` is followed in the chart, through all its patches but the last, by a simple path `γ` from `0`, with
buffers in proportion to `‖γ 1‖`. `after`: after each visit to the ray from `γ 1` the path is well inside the last patch.
`Beyond`: all points far away, and the ray from `γ 1`, are well inside the last patch.
`room_of_lane`: then the tube has room, with one `δ` for the same three constants.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped Real

namespace IGBlueprint.R11w.Rom

open IGBlueprint.Lib

structure Lane₀ (S : Tube) (d : ChordData) (η K : ℝ) (γ : ℝ → ℂ) (al : ℕ → ℝ) : Prop where
  two : 2 ≤ S.n
  cont : ContinuousOn γ (Icc 0 1)
  inj : InjOn γ (Icc 0 1)
  zero : γ 0 = 0
  up : ∀ u ∈ Ioc (0:ℝ) 1, 0 < (γ u).im
  first : al 0 = 0
  last : al (S.n - 1) = 1
  mono : ∀ i < S.n - 1, al i ≤ al (i + 1)
  patch : ∀ i < S.n - 1, ∀ u ∈ Icc (al i) (al (i + 1)), ∀ w : ℂ, 0 ≤ w.im → ‖w - γ u‖ ≤ η * ‖γ 1‖ → d.f (pt w) ∈ S.patch i
  bound : ∀ u ∈ Icc (0:ℝ) 1, ‖γ u‖ ≤ K * ‖γ 1‖
  cone : η * ‖γ 1‖ ≤ (γ 1).im
  near : ∀ s x, 0 ≤ x → x < η * ‖γ 1‖ → d.w.cum s x = 0

structure Lane (S : Tube) (d : ChordData) (η K : ℝ) (γ : ℝ → ℂ) (al : ℕ → ℝ) : Prop extends Lane₀ S d η K γ al where
  after : ∀ u ∈ Icc (0:ℝ) 1, ∀ t : ℝ, 1 ≤ t → γ u = t * γ 1 → ∀ v ∈ Icc u 1, ∀ w : ℂ, 0 ≤ w.im →
    ‖w - γ v‖ ≤ η * ‖γ 1‖ → d.f (pt w) ∈ S.patch (S.n - 1)

structure Beyond (S : Tube) (d : ChordData) (r : Side → ℝ) (η C : ℝ) (ζ : ℂ) : Prop where
  goal : d.f pole ∈ S.patch (S.n - 1)
  far : ∀ w : ℂ, 0 ≤ w.im → C * ‖ζ‖ ≤ ‖w‖ → d.f (pt w) ∈ S.patch (S.n - 1)
  ray : ∀ t : ℝ, 1 ≤ t → ∀ w : ℂ, 0 ≤ w.im → ‖w - t * ζ‖ ≤ η * ‖ζ‖ → d.f (pt w) ∈ S.patch (S.n - 1)
  marks : ∀ s x, C * ‖ζ‖ ≤ x → d.w.cum s x = r s

theorem room_of_lane {η K C : ℝ} (hη : 0 < η) (hK : 0 < K) (hC : 0 < C) : ∃ δ > 0, ∀ (S : Tube) (d : ChordData)
    (r : Side → ℝ) (γ : ℝ → ℂ) (al : ℕ → ℝ), Lane S d η K γ al → Beyond S d r η C (γ 1) → S.room d r δ := by
  set C₁ := max C 1 with hC₁
  have hC1 : 1 ≤ C₁ := le_max_right _ _
  have hC0 : 0 < C₁ := by linarith
  set M := K + η + 2 * C₁ with hM
  obtain ⟨δa, hδa, hball⟩ := N14_1FinTrcRom.exists_ball (C := M) (half_pos hη)
  obtain ⟨δb, hδb, hfar⟩ := far_ball hC0
  set δ := min (min δa δb) (min η C₁⁻¹) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ δa := (min_le_left _ _).trans (min_le_left _ _)
  have hδ2 : δ ≤ δb := (min_le_left _ _).trans (min_le_right _ _)
  have hδ3 : δ ≤ η := (min_le_right _ _).trans (min_le_left _ _)
  have hδ4 : δ ≤ C₁⁻¹ := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨δ, hδ0, fun S d r γ al h hB => ?_⟩
  set ζ := γ 1 with hζ
  have hζim : 0 < ζ.im := h.up 1 ⟨one_pos, le_rfl⟩
  have hζ0 : ζ ≠ 0 := fun e => by rw [e] at hζim; simp at hζim
  set b := ‖ζ‖ with hb
  have hb0 : 0 < b := norm_pos_iff.2 hζ0
  have hbc : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hb0.ne'
  set ε := η * b / 2 with hε
  have hε0 : 0 < ε := by positivity
  set P := S.patch (S.n - 1) with hP
  -- the buffers in the chart become spherical buffers
  have buf : ∀ (Q : Region) (w : ℂ), (∀ w' : ℂ, 0 ≤ w'.im → ‖w' - w‖ ≤ ε → d.f (pt w') ∈ Q) →
      (‖w‖ ≤ M * b ∨ Q = P) → MapsTo (d.f ∘ dilation b) (sBall (pt ((b⁻¹ : ℝ) * w)) δ ∩ closure half) Q := by
    rintro Q w hw hc q ⟨hq, hqh⟩
    have hnw : ‖((b⁻¹ : ℝ) * w : ℂ)‖ = b⁻¹ * ‖w‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hb0.le)]
    by_cases hs : ‖w‖ ≤ M * b
    · obtain ⟨z, rfl, hz⟩ := hball _ (by rw [hnw, inv_mul_le_iff₀ hb0, mul_comm]; exact hs) q (lt_of_lt_of_le hq hδ1)
      have hzim : 0 ≤ z.im := N11_4.mem_closure_pt.1 hqh
      refine hw ((b : ℂ) * z) (by rw [im_ofReal_mul]; positivity) ?_
      have e : (b : ℂ) * z - w = (b : ℂ) * (z - (b⁻¹ : ℝ) * w) := by
        push_cast; field_simp
      rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg hb0.le]
      calc b * _ ≤ b * (η / 2) := mul_le_mul_of_nonneg_left hz.le hb0.le
        _ = ε := by rw [hε]; ring
    · have hQ := hc.resolve_left hs
      subst hQ
      have h2 := hfar (pt ((b⁻¹ : ℝ) * w)) (fun z hz => by
        have := OnePoint.coe_injective hz
        rw [← this, hnw, inv_mul_eq_div, le_div_iff₀ hb0]
        refine le_trans ?_ (not_le.1 hs).le
        exact mul_le_mul_of_nonneg_right (by linarith) hb0.le) q (lt_of_lt_of_le hq hδ2)
      rcases N11_4.closure_half_cases hqh with rfl | ⟨z, hz, rfl⟩
      · exact hB.goal
      · refine hB.far ((b : ℂ) * z) (by rw [im_ofReal_mul]; positivity) ?_
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hb0.le, mul_comm]
        exact mul_le_mul_of_nonneg_left ((le_max_left _ _).trans (h2 z rfl)) hb0.le
  have bufp : MapsTo (d.f ∘ dilation b) (sBall pole δ ∩ closure half) P := by
    rintro q ⟨hq, hqh⟩
    have h2 := hfar pole (fun z hz => (OnePoint.coe_ne_infty z hz.symm).elim) q (lt_of_lt_of_le hq hδ2)
    rcases N11_4.closure_half_cases hqh with rfl | ⟨z, hz, rfl⟩
    · exact hB.goal
    · refine hB.far ((b : ℂ) * z) (by rw [im_ofReal_mul]; positivity) ?_
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hb0.le, mul_comm]
      exact mul_le_mul_of_nonneg_left ((le_max_left _ _).trans (h2 z rfl)) hb0.le
  -- a straight end after all the times of the division before `1`
  have h2n := h.two
  have hdiv : Tube.division ⟨S.n - 1, S.patch⟩ al := ⟨h.first, h.last, h.mono⟩
  have halI := N11_4FrW.div_mem hdiv
  obtain ⟨v, hv0, hv1, hv⟩ : ∃ v : ℝ, 0 ≤ v ∧ v < 1 ∧ ∀ i ≤ S.n - 1, al i < 1 → al i ≤ v := by
    obtain ⟨j, hj, hm⟩ := ((Finset.range S.n).filter fun i => al i < 1).exists_max_image al
      ⟨0, by simp only [Finset.mem_filter, Finset.mem_range]; exact ⟨by omega, by rw [h.first]; exact zero_lt_one⟩⟩
    rw [Finset.mem_filter, Finset.mem_range] at hj
    refine ⟨al j, (halI j (by show j ≤ S.n - 1; omega)).1, hj.2, fun i hi h1 => hm i ?_⟩
    rw [Finset.mem_filter, Finset.mem_range]; exact ⟨by omega, h1⟩
  obtain ⟨β, u₃, ρ, e, hβc, hβi, hvu, hu31, hρ, he, hβ1, b1, b2, b3, b4⟩ := straighten h.cont h.inj hv0 hv1 hε0
  rw [← hζ] at hβ1 b2 b3 b4
  have hε2 : ε < η * b := by rw [hε]; linarith [mul_pos hη hb0]
  have hu30 : 0 ≤ u₃ := hv0.trans hvu
  have imnear : ∀ w : ℂ, ‖w - ζ‖ < ε → 0 < w.im := fun w hw => by
    have h1 := (abs_im_le_norm (w - ζ)).trans_lt hw
    rw [sub_im, abs_lt] at h1
    have := h.cone
    linarith
  have hβim : ∀ u ∈ Ioc (0:ℝ) 1, 0 < (β u).im := fun u hu => by
    rcases le_total u u₃ with h1 | h1
    · rw [b1 u ⟨hu.1.le, h1⟩]; exact h.up u hu
    · exact imnear _ (b3 u ⟨h1, hu.2⟩)
  have hβ0 : β 0 = 0 := by rw [b1 0 ⟨le_rfl, hu30⟩, h.zero]
  -- the open set for the way out
  set G : Set ℂ := {w | 0 < w.im} ∩ ((⋃ t ∈ Ici (1:ℝ), ball (t * ζ : ℂ) ε) ∪
    ⋃ v ∈ {v : ℝ | ∃ u ∈ Icc (0:ℝ) 1, ∃ t : ℝ, 1 ≤ t ∧ γ u = t * ζ ∧ v ∈ Icc u 1}, ball (γ v) ε) with hG
  have hGo : IsOpen G := (isOpen_lt continuous_const Complex.continuous_im).inter
    ((isOpen_biUnion fun _ _ => isOpen_ball).union (isOpen_biUnion fun _ _ => isOpen_ball))
  have hGP : ∀ w ∈ G, ∀ w' : ℂ, 0 ≤ w'.im → ‖w' - w‖ ≤ ε → d.f (pt w') ∈ P := by
    rintro w ⟨-, hw⟩ w' hw' hd
    have tri : ∀ c : ℂ, w ∈ ball c ε → ‖w' - c‖ ≤ η * b := fun c hc => by
      rw [mem_ball, dist_eq_norm] at hc
      calc ‖w' - c‖ = ‖(w' - w) + (w - c)‖ := by congr 1; ring
        _ ≤ _ := norm_add_le _ _
        _ ≤ η * b := by rw [hε] at hd hc; linarith
    rcases hw with hw | hw
    · obtain ⟨t, ht, hc⟩ := mem_iUnion₂.1 hw
      exact hB.ray t ht w' hw' (tri _ hc)
    · obtain ⟨v, ⟨u, hu, t, ht, e, hvu⟩, hc⟩ := mem_iUnion₂.1 hw
      exact h.after u hu t ht e v hvu w' hw' (tri _ hc)
  have hray : ∀ t : ℝ, 1 ≤ t → (t * ζ : ℂ) ∈ G := fun t ht =>
    ⟨by show 0 < (t * ζ : ℂ).im; rw [im_ofReal_mul]; exact mul_pos (by linarith) hζim,
      Or.inl (mem_iUnion₂.2 ⟨t, ht, mem_ball_self hε0⟩)⟩
  have hnearG : ∀ u ∈ Icc u₃ 1, β u ∈ G := fun u hu =>
    ⟨imnear _ (b3 u hu), Or.inl (mem_iUnion₂.2 ⟨1, mem_Ici.2 le_rfl, by
      rw [mem_ball, dist_eq_norm, Complex.ofReal_one, one_mul]; exact b3 u hu⟩)⟩
  have hstay : ∀ u ∈ Icc (0:ℝ) 1, ∀ t : ℝ, 1 ≤ t → β u = t * ζ → ∀ v ∈ Icc u 1, β v ∈ G := by
    intro u hu t ht e1 v hv
    rcases le_total u₃ v with h1 | h1
    · exact hnearG v ⟨h1, hv.2⟩
    · have h2 : γ u = t * ζ := by rw [← b1 u ⟨hu.1, hv.1.trans h1⟩]; exact e1
      have hu0 : 0 < u := lt_of_le_of_ne hu.1 fun h0 => by
        rw [← h0, h.zero] at h2
        rcases mul_eq_zero.1 h2.symm with h | h
        · have := Complex.ofReal_eq_zero.1 h; linarith
        · exact hζ0 h
      refine ⟨hβim v ⟨hu0.trans_le hv.1, hv.2⟩, Or.inr (mem_iUnion₂.2 ⟨v, ⟨u, hu, t, ht, h2, hv⟩, ?_⟩)⟩
      rw [b1 v ⟨hu.1.trans hv.1, h1⟩]; exact mem_ball_self hε0
  obtain ⟨T, A, hT, hJ, hAG, hAβ, hAr, hrβ⟩ := tail hβc hβi hGo hβ1 hζ0 hβ0 hray hstay he hρ b2 b4
  have hinj : ∀ t t' : ℝ, (t * ζ : ℂ) = t' * ζ → t = t' := fun t t' h =>
    Complex.ofReal_injective (mul_right_cancel₀ hζ0 h)
  rcases hJ with ⟨h1, -⟩ | ⟨α, hαc, hαi, hα0, hα1, hαA⟩
  · have := hinj 1 T (by simpa using h1); linarith
  obtain ⟨κ, hκc, hκi, k1, k2⟩ := N14_1FinTrcCor.cat hβc hαc hβi hαi (by rw [hβ1, hα0]) (by
    rw [hαA, hβ1]; exact fun x hx => hAβ ⟨hx.2, hx.1⟩)
  have hκ1 : κ 1 = T * ζ := by rw [k2 1 ⟨by norm_num, le_rfl⟩]; norm_num; exact hα1
  have hκA : ∀ s ∈ Icc (1 / 2 : ℝ) 1, κ s ∈ A := fun s hs => by
    rw [k2 s hs, ← hαA]; exact ⟨_, ⟨by linarith [hs.1], by linarith [hs.2]⟩, rfl⟩
  -- the whole path
  set c : ℂ := ((T / 2 * b⁻¹ : ℝ) : ℂ) * ζ with hc
  have hc0 : c ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.2 (by positivity)) hζ0
  set F : ℝ → Sph := fun u => if u ≤ 1 / 2 then pt ((b⁻¹ : ℝ) * κ (2 * u)) else rayF c u with hF
  have F1 : ∀ u ∈ Icc (0:ℝ) (1 / 2), F u = pt ((b⁻¹ : ℝ) * κ (2 * u)) := fun u hu => ite_eq_left hu.2
  have hbi : ((b⁻¹ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (inv_ne_zero hb0.ne')
  have F2 : ∀ u ∈ Icc (1 / 2 : ℝ) 1, F u = rayF c u := fun u hu => by
    rcases hu.1.eq_or_lt with h1 | h1
    · rw [← h1, F1 _ ⟨by norm_num, le_rfl⟩, rayF_lt c (by norm_num) hc0]
      congr 1
      norm_num
      rw [hκ1, hc]; push_cast; ring
    · exact ite_eq_right (not_le.2 h1)
  have F3 : ∀ u ∈ Ico (1 / 2 : ℝ) 1, F u = pt ((b⁻¹ : ℝ) * (((T / 2 * (1 - u)⁻¹ : ℝ) : ℂ) * ζ)) := fun u hu => by
    rw [F2 u ⟨hu.1, hu.2.le⟩, rayF_lt c hu.2 hc0, hc]; congr 1; push_cast; ring
  have F4 : F 1 = pole := by rw [F2 1 ⟨by norm_num, le_rfl⟩, rayF_one]
  have hTu : ∀ u ∈ Ico (1 / 2 : ℝ) 1, T ≤ T / 2 * (1 - u)⁻¹ := fun u hu => by
    have h1 : 0 < 1 - u := by linarith [hu.2]
    rw [← div_eq_mul_inv, le_div_iff₀ h1]; nlinarith [hu.1]
  have hU : unitInterval = Icc 0 (1 / 2) ∪ Icc (1 / 2) 1 := (Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)).symm
  have m2 : MapsTo (fun s : ℝ => 2 * s) (Icc 0 (1 / 2)) (Icc 0 1) := fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hFc : ContinuousOn F unitInterval := by
    rw [hU]
    refine ContinuousOn.union_of_isClosed (ContinuousOn.congr ?_ F1) ((rayF_cont c).continuousOn.congr F2) isClosed_Icc isClosed_Icc
    exact OnePoint.continuous_coe.comp_continuousOn (continuousOn_const.mul (hκc.comp (by fun_prop) m2))
  have cancel : ∀ x y : ℂ, pt ((b⁻¹ : ℝ) * x) = pt ((b⁻¹ : ℝ) * y) → x = y := fun x y h1 =>
    mul_left_cancel₀ hbi (OnePoint.coe_injective h1)
  have hFi : InjOn F unitInterval := by
    have cross : ∀ u ∈ Icc (0:ℝ) (1 / 2), ∀ w ∈ Icc (1 / 2 : ℝ) 1, F u = F w → u = w := fun u hu w hw h1 => by
      rcases hw.2.eq_or_lt with rfl | hw1
      · rw [F4, F1 u hu] at h1; exact (OnePoint.coe_ne_infty _ h1).elim
      rw [F1 u hu, F3 w ⟨hw.1, hw1⟩] at h1
      have h2 := cancel _ _ h1
      have h3 := hTu w ⟨hw.1, hw1⟩
      rcases le_total (2 * u) (1 / 2) with h4 | h4
      · rw [k1 _ ⟨(m2 hu).1, h4⟩] at h2
        exact (hrβ _ h3 (h2 ▸ ⟨_, ⟨by linarith [hu.1], by linarith⟩, rfl⟩)).elim
      · have h5 := hAr _ h3 (h2 ▸ hκA _ ⟨h4, (m2 hu).2⟩)
        have h6 : 2 * u = 1 := hκi (m2 hu) ⟨zero_le_one, le_rfl⟩ (by rw [h2, h5, hκ1])
        have h7 : 0 < 1 - w := by linarith
        rw [← div_eq_mul_inv, div_eq_iff h7.ne'] at h5
        have : T * (1 / 2 - (1 - w)) = 0 := by linarith
        rcases mul_eq_zero.1 this with h | h <;> linarith
    intro u hu w hw h1
    rw [hU] at hu hw
    rcases hu with hu | hu <;> rcases hw with hw | hw
    · rw [F1 u hu, F1 w hw] at h1
      have := hκi (m2 hu) (m2 hw) (cancel _ _ h1); linarith
    · exact cross u hu w hw h1
    · exact (cross w hw u hu h1.symm).symm
    · rcases hu.2.eq_or_lt with rfl | hu1 <;> rcases hw.2.eq_or_lt with rfl | hw1
      · rfl
      · rw [F4, F3 w ⟨hw.1, hw1⟩] at h1; exact (OnePoint.coe_ne_infty _ h1.symm).elim
      · rw [F4, F3 u ⟨hu.1, hu1⟩] at h1; exact (OnePoint.coe_ne_infty _ h1).elim
      · rw [F3 u ⟨hu.1, hu1⟩, F3 w ⟨hw.1, hw1⟩] at h1
        have h2 := hinj _ _ (cancel _ _ h1)
        have h3 := inv_injective (mul_left_cancel₀ (by linarith : T / 2 ≠ 0) h2)
        linarith
  have hhalf : ∀ x : ℂ, 0 < x.im → pt ((b⁻¹ : ℝ) * x) ∈ half := fun x hx =>
    ⟨_, by show 0 < ((b⁻¹ : ℝ) * x : ℂ).im; rw [im_ofReal_mul]; positivity, rfl⟩
  have hFh : ∀ u ∈ Ioo (0:ℝ) 1, F u ∈ half := fun u hu => by
    rcases le_total u (1 / 2) with h1 | h1
    · rw [F1 u ⟨hu.1.le, h1⟩]
      refine hhalf _ ?_
      rcases le_total (2 * u) (1 / 2) with h4 | h4
      · rw [k1 _ ⟨by linarith [hu.1], h4⟩]; exact hβim _ ⟨by linarith [hu.1], by linarith⟩
      · exact (hAG (hκA _ ⟨h4, by linarith⟩)).1
    · rw [F3 u ⟨h1, hu.2⟩]
      exact hhalf _ (hray _ (hT.le.trans (hTu u ⟨h1, hu.2⟩))).1
  have hF0 : F 0 = pt 0 := by
    rw [F1 0 ⟨le_rfl, by norm_num⟩, mul_zero, k1 0 ⟨le_rfl, by norm_num⟩, mul_zero, hβ0, mul_zero]
  have hsn : ¬ S.n ≤ S.n - 1 := by omega
  refine room_of_path (F := F) (al := fun i => if i ≤ S.n - 1 then al i / 4 else 1) hb0 (fun s x hx => ⟨fun h1 => ?_, fun h1 => ?_⟩)
    hFc hFi hF0 F4 hFh ⟨?_, ?_, ?_⟩ ?_
  · exact h.near s x hx (h1.trans_le (mul_le_mul_of_nonneg_right hδ3 hb0.le))
  · refine hB.marks s x ?_
    have h2 : b < C₁⁻¹ * x := h1.trans_le (mul_le_mul_of_nonneg_right hδ4 hx)
    rw [inv_mul_eq_div, lt_div_iff₀ hC0] at h2
    nlinarith [le_max_left C 1]
  · simp [h.first]
  · simp only [hsn, ite_false]
  · intro i hi
    dsimp only
    by_cases h1 : i + 1 ≤ S.n - 1
    · rw [ite_eq_left (by omega), ite_eq_left h1]
      have := h.mono i (by omega); linarith
    · rw [ite_eq_left (by omega), ite_eq_right h1]
      have := (halI i (by show i ≤ S.n - 1; omega)).2; linarith
  · intro i hi u hu
    by_cases h1 : i + 1 ≤ S.n - 1
    · rw [ite_eq_left (by omega), ite_eq_left h1] at hu
      have hi' : i < S.n - 1 := by omega
      have a0 := halI i (by show i ≤ S.n - 1; omega)
      have a1 := halI (i + 1) h1
      have hu4 : 4 * u ∈ Icc (al i) (al (i + 1)) := ⟨by linarith [hu.1], by linarith [hu.2]⟩
      have hu40 : 0 ≤ 4 * u := a0.1.trans hu4.1
      have hu41 : 4 * u ≤ 1 := hu4.2.trans a1.2
      rw [F1 u ⟨by linarith, by linarith⟩, k1 _ ⟨by linarith, by linarith⟩, show 2 * (2 * u) = 4 * u by ring]
      rcases le_or_gt (4 * u) u₃ with h2 | h2
      · rw [b1 _ ⟨hu40, h2⟩]
        refine buf _ _ (fun w' hw' hd => h.patch i hi' _ hu4 w' hw' (hd.trans hε2.le)) (Or.inl ?_)
        exact (h.bound _ ⟨hu40, hu41⟩).trans (mul_le_mul_of_nonneg_right (by rw [hM]; linarith) hb0.le)
      · have h3 : al (i + 1) = 1 := by
          by_contra hne
          have := hv (i + 1) h1 (lt_of_le_of_ne a1.2 hne)
          linarith [hu4.2]
        have h4 := b3 (4 * u) ⟨h2.le, hu41⟩
        refine buf _ _ (fun w' hw' hd => h.patch i hi' 1 ⟨a0.2, h3.ge⟩ w' hw' ?_) (Or.inl ?_)
        · calc ‖w' - ζ‖ = ‖(w' - β (4 * u)) + (β (4 * u) - ζ)‖ := by congr 1; ring
            _ ≤ _ := norm_add_le _ _
            _ ≤ η * b := by rw [hε] at hd h4; linarith
        · calc ‖β (4 * u)‖ = ‖(β (4 * u) - ζ) + ζ‖ := by congr 1; ring
            _ ≤ _ := norm_add_le _ _
            _ ≤ M * b := by
              rw [hM, ← hb]; rw [hε] at h4; nlinarith [mul_pos hK hb0, mul_pos hη hb0]
    · have hi' : i = S.n - 1 := by omega
      subst hi'
      rw [ite_eq_left le_rfl, ite_eq_right h1, h.last] at hu
      rcases le_total u (1 / 2) with h2 | h2
      · rw [F1 u ⟨by linarith [hu.1], h2⟩]
        exact buf _ _ (hGP _ (hAG (hκA _ ⟨by linarith [hu.1], by linarith⟩))) (Or.inr rfl)
      · rcases hu.2.eq_or_lt with rfl | h3
        · rw [F4]; exact bufp
        · rw [F3 u ⟨h2, h3⟩]
          exact buf _ _ (hGP _ (hray _ (hT.le.trans (hTu u ⟨h2, h3⟩)))) (Or.inr rfl)

end IGBlueprint.R11w.Rom
