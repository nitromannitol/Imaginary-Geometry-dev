import IGBlueprint.Lib.N28_2P8cLoop
import IGBlueprint.Lib.N28_2P7Land
import IGBlueprint.Lib.N28_2FinPerScene

/-!
# Node 28.2, piece P8c: the arc ahead of a return

`Seat.side_loop`: the side of the base of a landing chart which is not the own past is, near the origin, on the loop.
`Seat.own`: near the origin the other side is the own past. `ahead_of`: if the passage touches its past again at once
after a return, then the side `e` of the base is the arc of the loop right after the contact point.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N28_2P8c

open IGBlueprint IGBlueprint.Lib.N27_3Fin IGBlueprint.Lib.N28_2FinPer
open IGBlueprint.Lib.N28_2Fin (IsPath)
open IGBlueprint.Lib.N28_2P7 (Kd Seat lands_seat cont_lift cell_off isCompact_Kd zero_mem_Kd Kd_subset_closure)

variable {a : Passage} {u t S τ r : ℝ} {D : Set ℂ} {u₀ : ℂ} {e : Side} {χ : ℂ → ℂ}

theorem sign_abs (e : Side) (x : ℝ) : |e.sign * x| = |x| := by cases e <;> simp [Side.sign]

theorem sign_sign (e : Side) (x : ℝ) : e.sign * (e.sign * x) = x := by cases e <;> simp [Side.sign]

theorem opp_sign (e : Side) : e.opp.sign = -e.sign := by cases e <;> simp [Side.sign, Side.opp]

/-- **The cell of a landing is outside the loop.** -/
theorem cell_outer (pa : IsPath a) (hP : PastLoop a u t S) (hτ : τ ∈ Ico t S)
    (hent : ∃ᶠ v in 𝓝[>] τ, a.pos v ∈ cellOf D (a.earlier τ) u₀) :
    cellOf D (a.earlier τ) u₀ ⊆ outer (a.pos '' Icc u t) := by
  obtain ⟨v, h1, h2⟩ := (hent.and_eventually (Ioc_mem_nhdsGT hτ.2)).exists
  have hoff : cellOf D (a.earlier τ) u₀ ⊆ (a.pos '' Icc u t)ᶜ := fun z hz h => cell_off hz (loop_sub hP hτ.1 h)
  have htv : t < v := hτ.1.trans_lt h2.1
  exact sub_outer isPreconnected_connectedComponentIn hoff h1 (mem_outer (loop_closed pa hP)
    (hP.loop.future v (loop_memI pa hP ⟨hP.loop.lt.le.trans htv.le, h2.2⟩) htv) (hoff h1))

/-- **The base of the chart is on the loop or on the passage after it.** -/
theorem seat_base (pa : IsPath a) (hP : PastLoop a u t S) (hτ : τ ∈ Ico t S)
    (hent : ∃ᶠ v in 𝓝[>] τ, a.pos v ∈ cellOf D (a.earlier τ) u₀) (h : Seat D (a.earlier τ) u₀ e a.pos τ χ r) {x : ℝ}
    (hx : |x| ≤ r) : χ x ∈ a.pos '' Icc u t ∨ χ x ∈ a.pos '' Icc t τ := by
  refine loop_visit pa hP hτ (h.wall x hx) (closure_mono (cell_outer pa hP hτ hent) ?_)
  have h1 : ball (0 : ℂ) r ∩ {z : ℂ | 0 < z.im} ⊆ Kd r := fun z hz => ⟨(mem_ball_zero_iff.1 hz.1).le, hz.2.le⟩
  have h2 : (x : ℂ) ∈ Kd r := Seat.real_mem hx
  have h3 : ContinuousWithinAt χ (ball (0 : ℂ) r ∩ {z : ℂ | 0 < z.im}) x := (h.cont x h2).mono h1
  refine closure_mono ?_ (h3.mem_closure_image (Kd_subset_closure h.pos h2))
  rintro _ ⟨z, hz, rfl⟩
  exact h.cell z (h1 hz) hz.2

/-- **The other side of the base is the own past.** From a time `m₀` on the passage is read on this side, and every point
of this side near the origin is read at a time after `m₀`. -/
theorem seat_own (pa : IsPath a) (hP : PastLoop a u t S) (hτ : τ ∈ Ico t S) (h : Seat D (a.earlier τ) u₀ e a.pos τ χ r)
    {m : ℝ} (hum : u ≤ m) (hm : m < τ) : ∃ m₀ ∈ Ico m τ,
      (∀ s ∈ Ioo m₀ τ, ∃ x : ℝ, |x| ≤ r ∧ 0 < e.opp.sign * x ∧ χ x = a.pos s) ∧
      ∃ δ > 0, ∀ x : ℝ, |x| ≤ δ → 0 < e.opp.sign * x → ∃ s ∈ Icc m τ, χ x = a.pos s := by
  obtain ⟨x, hx⟩ := h.past
  obtain ⟨m₁, h1, h2⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 hx
  have h1' : m₁ < τ := h1
  set m₀ := max m m₁ with hm₀
  have h3 : m₀ < τ := max_lt hm h1'
  have h4 : ∀ s ∈ Ioo m₀ τ, |x s| ≤ r ∧ 0 < e.opp.sign * x s ∧ χ (x s) = a.pos s := fun s hs =>
    h2 ⟨(le_max_right _ _).trans_lt hs.1, hs.2⟩
  refine ⟨m₀, ⟨le_max_left _ _, h3⟩, fun s hs => ⟨x s, h4 s hs⟩, ?_⟩
  obtain ⟨m₂, h5, h6⟩ := exists_between h3
  -- the reading, closed at `τ`
  let X : ℝ → ℝ := fun s => if s < τ then x s else 0
  have hX1 : ∀ s ∈ Icc m₂ τ, |X s| ≤ r ∧ χ (X s) = a.pos s := fun s hs => by
    by_cases h7 : s < τ
    · simp only [X, ite_eq_left h7]
      have := h4 s ⟨h5.trans_le hs.1, h7⟩
      exact ⟨this.1, this.2.2⟩
    · have h8 : s = τ := le_antisymm hs.2 (not_lt.1 h7)
      have h9 : X s = 0 := ite_eq_right h7
      rw [h9, abs_zero, Complex.ofReal_zero, h8]
      exact ⟨h.pos.le, h.zero⟩
  have hXc : ContinuousOn (fun s => (X s : ℂ)) (Icc m₂ τ) := by
    refine cont_lift (isCompact_Kd r) h.cont h.inj (fun s hs => Seat.real_mem (hX1 s hs).1) ?_
    refine ((loop_cont pa hP).mono (Icc_subset_Icc (hum.trans ((le_max_left _ _).trans h5.le)) hτ.2.le)).congr fun s hs => ?_
    exact (hX1 s hs).2
  have hXr : ContinuousOn (fun s => e.opp.sign * X s) (Icc m₂ τ) := by
    have := Complex.continuous_re.comp_continuousOn hXc
    exact continuousOn_const.mul (this.congr fun s _ => by simp)
  have h7 : 0 < e.opp.sign * X m₂ := by simp only [X, ite_eq_left h6]; exact (h4 m₂ ⟨h5, h6⟩).2.1
  refine ⟨e.opp.sign * X m₂, h7, fun x' h8 h9 => ?_⟩
  have h10 : e.opp.sign * x' ∈ Icc (e.opp.sign * X τ) (e.opp.sign * X m₂) := by
    have h11 : X τ = 0 := by simp [X]
    rw [h11, mul_zero]
    refine ⟨h9.le, (le_abs_self _).trans ?_⟩
    rw [sign_abs]; exact h8
  obtain ⟨s, hs, h11⟩ := intermediate_value_Icc' h6.le hXr h10
  have h12 : X s = x' := by
    have := congrArg (fun q => e.opp.sign * q) h11
    simpa only [sign_sign] using this
  refine ⟨s, ⟨((le_max_left m m₁).trans h5.le).trans hs.1, hs.2⟩, ?_⟩
  rw [← h12]; exact (hX1 s hs).2

end IGBlueprint.Lib.N28_2P8c

namespace IGBlueprint.Lib.N28_2P8

open IGBlueprint IGBlueprint.Lib.N27_3Fin IGBlueprint.Lib.N28_2FinPer IGBlueprint.Lib.N28_2P8c
open IGBlueprint.Lib.N28_2Fin (IsPath)
open IGBlueprint.Lib.N28_2P7 (Kd Seat lands_seat cont_lift cell_off isCompact_Kd zero_mem_Kd)

/-- **The arc ahead of a return.** -/
theorem ahead_of {a : Passage} {u t S τ : ℝ} (pa : IsPath a) (hP : PastLoop a u t S) (hτ : τ ∈ Ico t S)
    (hr : ∃ᶠ v in 𝓝[>] τ, a.pos v ∈ a.earlier τ) {D : Set ℂ} (hD : IsOpen D) {u₀ : ℂ} {N : Nest} (hN : N.valid) {e : Side}
    {χ : ℂ → ℂ} (hL : Lands D (a.earlier τ) u₀ N e a.pos τ χ) :
    ∃ y ∈ Ico u t, a.pos y = a.pos τ ∧ Ahead D (a.earlier τ) u₀ N e a.pos τ χ a.pos y := by
  have _ := hD
  obtain ⟨y, hy, hyτ, hlater⟩ := loop_root pa hP hτ hr
  refine ⟨y, hy, hyτ, hL.holo, hL.bij, hL.base, hL.cont, hL.inj, hL.maps, hL.wall, hL.back, ?_⟩
  obtain ⟨m, hum, hmτ, hown⟩ := loop_off_own pa hP hτ hr
  obtain ⟨R, hR, hseat⟩ := lands_seat hN hL (loop_contAt pa hP hτ)
  have hs := hseat R hR le_rfl
  obtain ⟨m₀, hm₀, hread, δ, hδ, hopp⟩ := seat_own pa hP hτ hs hum hmτ
  obtain ⟨d, hyd, hdt⟩ := exists_between hy.2
  -- a small half-disc, on which the base is near the contact
  have hnear := loop_near pa hP hτ hy hyτ hyd hm₀.2
  have hcont : Tendsto χ (𝓝[Kd R] 0) (𝓝 (a.pos τ)) := by
    have := hs.cont 0 (zero_mem_Kd hR)
    rw [ContinuousWithinAt, hs.zero] at this; exact this
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhdsWithin_iff.1 (hcont.eventually hnear)
  set r := min (min R δ) (ρ / 2) with hr'
  have r0 : 0 < r := lt_min (lt_min hR hδ) (by positivity)
  have rR : r ≤ R := (min_le_left _ _).trans (min_le_left _ _)
  have rδ : r ≤ δ := (min_le_left _ _).trans (min_le_right _ _)
  have rρ : r < ρ := (min_le_right _ _).trans_lt (by linarith)
  -- the side `e` of the base is on the loop, at times up to `d`
  have hside : ∀ x ∈ Icc (0 : ℝ) r, χ ((e.sign * x : ℝ) : ℂ) ∈ a.pos '' Icc u d := fun x hx => by
    rcases hx.1.eq_or_lt with h0 | h0
    · rw [← h0, mul_zero, Complex.ofReal_zero, hs.zero, ← hyτ]
      exact ⟨y, ⟨hy.1, hyd.le⟩, rfl⟩
    have h1 : |e.sign * x| ≤ r := by rw [sign_abs, abs_of_pos h0]; exact hx.2
    have h2 : ((e.sign * x : ℝ) : ℂ) ∈ Kd R := Seat.real_mem (h1.trans rR)
    have h3 : ((e.sign * x : ℝ) : ℂ) ∈ ball (0 : ℂ) ρ := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; exact h1.trans_lt rρ
    rcases hball ⟨h3, h2⟩ (seat_base pa hP hτ hL.enters hs (h1.trans rR)) with h4 | ⟨s, hs1, h4⟩
    · exact h4
    · exfalso
      have h5 : ∃ x' : ℝ, |x'| ≤ R ∧ 0 ≤ e.opp.sign * x' ∧ χ x' = a.pos s := by
        rcases hs1.2.eq_or_lt with h6 | h6
        · exact ⟨0, by rw [abs_zero]; exact hR.le, by rw [mul_zero], by rw [h6, Complex.ofReal_zero, hs.zero]⟩
        · obtain ⟨x', h7, h8, h9⟩ := hread s ⟨hs1.1, h6⟩
          exact ⟨x', h7, h8.le, h9⟩
      obtain ⟨x', h6, h7, h8⟩ := h5
      have h9 := Complex.ofReal_injective (hs.inj (Seat.real_mem h6) h2 (h8.trans h4))
      rw [h9, opp_sign, neg_mul, sign_sign] at h7
      linarith
  -- a contact, read on the side `e`
  obtain ⟨z, hz⟩ := (hseat r r0 rR).next
  obtain ⟨v, hv1, ⟨hz1, hz2⟩, hv2, hv3⟩ := (hr.and_eventually (hz.and (hown.and (Ioc_mem_nhdsGT hτ.2)))).exists
  obtain ⟨y', hy', he'⟩ := loop_contact pa hP hτ hv3 hv1
  have hyy : y < y' := hlater v hv3 y' hy' he'
  have h1 : (z v).im = 0 := by
    refine le_antisymm (not_lt.1 fun h => ?_) hz1.2
    have := (hseat r r0 rR).cell _ hz1 h
    rw [hz2] at this; exact cell_off this hv1
  obtain ⟨w, hw⟩ : ∃ w : ℝ, z v = w := ⟨(z v).re, Complex.ext (by simp) (by simp [h1])⟩
  rw [hw] at hz1 hz2
  have hwr : |w| ≤ r := by have := hz1.1; rwa [Complex.norm_real, Real.norm_eq_abs] at this
  set x₁ := e.sign * w with hx₁
  have hxw : e.sign * x₁ = w := sign_sign e w
  have hx1 : x₁ ∈ Ioc (0 : ℝ) r := by
    refine ⟨not_le.1 fun h => ?_, (le_abs_self _).trans (by rw [hx₁, sign_abs]; exact hwr)⟩
    rcases h.eq_or_lt with h2 | h2
    · refine hv2 τ ⟨hmτ.le, le_rfl⟩ ?_
      rw [← hz2, ← hxw, h2, mul_zero, Complex.ofReal_zero, hs.zero]
    · obtain ⟨s, hs1, hs2⟩ := hopp w (hwr.trans rδ) (by rw [opp_sign, neg_mul]; linarith)
      exact hv2 s hs1 (hz2.symm.trans hs2)
  -- the loop time along the side `e`
  have hid : InjOn a.pos (Icc u d) := hP.loop.inj.mono (Icc_subset_Ico_right hdt)
  have hcd : ContinuousOn a.pos (Icc u d) :=
    (loop_cont pa hP).mono (Icc_subset_Icc_right (hdt.le.trans hP.lt.le))
  have hsub : Icc (0 : ℝ) x₁ ⊆ Icc 0 r := Icc_subset_Icc_right hx1.2
  choose! T hT hTe using hside
  have hTc : ContinuousOn T (Icc 0 x₁) := by
    refine read_cont isCompact_Icc hcd hid (fun x hx => hT x (hsub hx)) ?_
    have h2 : ContinuousOn (fun x : ℝ => χ ((e.sign * x : ℝ) : ℂ)) (Icc 0 x₁) :=
      hs.cont.comp (by fun_prop) fun x hx => Seat.real_mem (by
        rw [sign_abs, abs_of_nonneg hx.1]; exact (hsub hx).2.trans rR)
    exact h2.congr fun x hx => hTe x (hsub hx)
  have hT0 : T 0 = y := by
    refine hid (hT 0 ⟨le_rfl, r0.le⟩) ⟨hy.1, hyd.le⟩ ?_
    rw [hTe 0 ⟨le_rfl, r0.le⟩, mul_zero, Complex.ofReal_zero, hs.zero, hyτ]
  have hx1' : x₁ ∈ Icc (0 : ℝ) r := ⟨hx1.1.le, hx1.2⟩
  have hT1 : T x₁ = y' := by
    have h2 : a.pos (T x₁) = a.pos v := by rw [hTe x₁ hx1', hxw, hz2]
    have h3 := (hP.order v ⟨hτ.1.trans_lt hv3.1, hv3.2⟩ v ⟨hτ.1.trans_lt hv3.1, hv3.2⟩ y' hy' y' hy' he' he').2.1
    exact hP.loop.inj ⟨(hT x₁ hx1').1, (hT x₁ hx1').2.trans_lt hdt⟩ ⟨hy'.1, h3⟩ (h2.trans he')
  -- the inverse
  have hinv : ∀ q ∈ Icc y y', ∃ x ∈ Icc (0 : ℝ) x₁, T x = q := fun q hq =>
    intermediate_value_Icc hx1.1.le hTc (by rw [hT0, hT1]; exact hq)
  choose! g hg hgT using hinv
  have hval : ∀ q ∈ Icc y y', χ ((e.sign * g q : ℝ) : ℂ) = a.pos q := fun q hq => by
    rw [← hTe _ (hsub (hg q hq)), hgT q hq]
  have hmem : ∀ q ∈ Icc y y', ((e.sign * g q : ℝ) : ℂ) ∈ Kd R := fun q hq => Seat.real_mem (by
    rw [sign_abs, abs_of_nonneg (hg q hq).1]; exact (hsub (hg q hq)).2.trans rR)
  have hgc : ContinuousOn (fun q => ((e.sign * g q : ℝ) : ℂ)) (Icc y y') := by
    refine cont_lift (isCompact_Kd R) hs.cont hs.inj hmem ?_
    refine ((loop_cont pa hP).mono (Icc_subset_Icc hy.1 (hy'.2.trans hP.lt.le))).congr fun q hq => hval q hq
  have hyI : y ∈ Icc y y' := ⟨le_rfl, hyy.le⟩
  have hg0 : ((e.sign * g y : ℝ) : ℂ) = 0 := by
    refine hs.inj (hmem y hyI) (zero_mem_Kd hR) ?_
    rw [hval y hyI, hyτ, hs.zero]
  refine ⟨fun q => e.sign * g q, ?_, ?_⟩
  · have h2 : Tendsto (fun q => ((e.sign * g q : ℝ) : ℂ)) (𝓝[>] y) (𝓝 0) := by
      have := (hgc y hyI).tendsto.mono_left (nhdsWithin_le_of_mem (Icc_mem_nhdsGT hyy))
      rwa [hg0] at this
    have h3 := (Complex.continuous_re.tendsto 0).comp h2
    simpa [Function.comp_def] using h3
  · filter_upwards [Ioo_mem_nhdsGT (lt_min hyy hy.2)] with q hq
    have hq' : q ∈ Icc y y' := ⟨hq.1.le, hq.2.le.trans (min_le_left _ _)⟩
    refine ⟨?_, hval q hq'⟩
    show 0 < e.sign * (e.sign * g q)
    rw [sign_sign]
    refine (hg q hq').1.lt_of_ne fun h2 => ?_
    have h3 := hval q hq'
    rw [← h2, mul_zero, Complex.ofReal_zero, hs.zero, ← hyτ] at h3
    have := hP.loop.inj hy ⟨hy.1.trans hq.1.le, hq.2.trans_le (min_le_right _ _)⟩ h3
    exact absurd this hq.1.ne

end IGBlueprint.Lib.N28_2P8
