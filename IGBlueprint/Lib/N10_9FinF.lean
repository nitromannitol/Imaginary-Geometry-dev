import IGBlueprint.Lib.N10_9FinFla

/-!
# Node 10.9: the chart in logarithmic coordinates, up to the edges

`F Φ ζ`: the chart read in the logarithmic coordinate on both sides, on the closed strip. `Clr`: a physical
point away from one bank, and near the other only at points of the wall line. `chart_near`, `phys_near`: the
two closeness statements for points of the closed strip.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Real ENNReal

namespace IGBlueprint.Lib.N10_9Fin

open IGBlueprint IGBlueprint.Lib.N10_7Fin IGBlueprint.Lib.N5_3Fin
open IGBlueprint.Lib.N9_3Fin (lg lg_spec lg_logPoint continuousOn_lg logPoint_mem logPoint_half
  continuous_logPoint isClosed_Sclosed)

variable {Φ : SphereMap}

/-- The chart in logarithmic coordinates. -/
def F (Φ : SphereMap) (ζ : ℂ) : ℂ := lg (Φ (logPoint ζ))

/-- The value is not an end of the strip. -/
def Fi (Φ : SphereMap) (ζ : ℂ) : Prop := Φ (logPoint ζ) ≠ pt 0 ∧ Φ (logPoint ζ) ≠ pole

theorem F_spec (hΦ : Zp Φ) {ζ : ℂ} (hζ : ζ ∈ Sclosed) (h : Fi Φ ζ) :
    F Φ ζ ∈ Sclosed ∧ logPoint (F Φ ζ) = Φ (logPoint ζ) :=
  lg_spec (hΦ.maps (logPoint_mem hζ)) h.1 h.2

theorem F_eq {ζ z : ℂ} (hz : z ∈ Sclosed) (h : Φ (logPoint ζ) = logPoint z) : Fi Φ ζ ∧ F Φ ζ = z := by
  refine ⟨?_, ?_⟩
  · unfold Fi; rw [h]; exact logPoint_ne
  · unfold F; rw [h]; exact lg_logPoint hz

theorem Fi_open (hΦ : Zp Φ) {ζ : ℂ} (hζ : ζ ∈ Sopen) : Fi Φ ζ :=
  half_ne (hΦ.up ⟨_, logPoint_half hζ, rfl⟩)

theorem F_open {ζ : ℂ} : F Φ ζ = G Φ (Complex.exp ζ) := rfl

theorem closure_Sopen : closure Sopen = Sclosed := by
  have e1 : Sopen = Complex.im ⁻¹' Ioo 0 π := rfl
  have e2 : Sclosed = Complex.im ⁻¹' Icc 0 π := rfl
  rw [e1, e2, Complex.closure_preimage_im, closure_Ioo Real.pi_pos.ne]

theorem neBot_open {ζ : ℂ} (hζ : ζ ∈ Sclosed) : (𝓝[Sopen] ζ).NeBot :=
  mem_closure_iff_nhdsWithin_neBot.1 (by rw [closure_Sopen]; exact hζ)

theorem cont_val (hΦ : Zp Φ) : ContinuousOn (fun ζ => Φ (logPoint ζ)) Sclosed :=
  hΦ.cont.comp continuous_logPoint.continuousOn fun _ h => logPoint_mem h

theorem F_cont (hΦ : Zp Φ) : ContinuousOn (F Φ) {ζ | ζ ∈ Sclosed ∧ Fi Φ ζ} :=
  continuousOn_lg.comp ((cont_val hΦ).mono fun _ h => h.1) fun ζ h =>
    ⟨hΦ.maps (logPoint_mem h.1), by rintro (e | e); exacts [h.2.1 e, h.2.2 e]⟩

theorem F_tend (hΦ : Zp Φ) {ζ : ℂ} (hζ : ζ ∈ Sclosed) (h : Fi Φ ζ) :
    Tendsto (F Φ) (𝓝[Sopen] ζ) (𝓝 (F Φ ζ)) :=
  (F_cont hΦ ζ ⟨hζ, h⟩).mono_left (nhdsWithin_mono _ fun _ h => ⟨Sopen_sub h, Fi_open hΦ h⟩)

theorem lg_exp {ζ : ℂ} (hζ : ζ ∈ Sclosed) : lg (pt (Complex.exp ζ)) = ζ := lg_logPoint hζ

/-- Away from one bank, and near the other only at the wall line. -/
def Clr (Φ : SphereMap) (d : ℝ) (z : ℂ) : Prop :=
  ∃ s : Side, (∀ y ∈ bankLog Φ s.opp, d ≤ ‖z - y‖) ∧ ∀ y ∈ bankLog Φ s, ‖z - y‖ < d → y.im = bankCoord s

theorem Clr.near {d : ℝ} {z w : ℂ} (h : Clr Φ d z) (hw : ‖w - z‖ ≤ d / 2) : Clr Φ (d / 2) w := by
  obtain ⟨s, h1, h2⟩ := h
  have key : ∀ y : ℂ, ‖z - y‖ ≤ ‖w - z‖ + ‖w - y‖ := fun y => by
    calc ‖z - y‖ = ‖(w - y) - (w - z)‖ := by congr 1; ring
      _ ≤ _ := by rw [add_comm]; exact norm_sub_le _ _
  exact ⟨s, fun y hy => by linarith [h1 y hy, key y], fun y hy hd => h2 y hy (by linarith [key y])⟩

/-- **Physically close points are close in the chart.** -/
theorem chart_near {η : ℝ} (hη : 0 < η) : ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧
    ∀ {Φ : SphereMap} {d : ℝ} {ζ ζ' : ℂ}, Zp Φ → 0 < d → ζ ∈ Sclosed → ζ' ∈ Sclosed → Fi Φ ζ → Fi Φ ζ' →
      Clr Φ d (F Φ ζ) → ‖F Φ ζ - F Φ ζ'‖ < ρ * d → ‖ζ' - ζ‖ ≤ η := by
  obtain ⟨ρ, h0, h1, H⟩ := chart_close hη
  refine ⟨ρ / 2, by positivity, by linarith, fun {Φ d ζ ζ'} hΦ hd hζ hζ' hf hf' hc hlt => ?_⟩
  have := neBot_open hζ
  have := neBot_open hζ'
  set l := 𝓝[Sopen] ζ ×ˢ 𝓝[Sopen] ζ' with hl
  have t1 : Tendsto (fun p : ℂ × ℂ => F Φ p.1) l (𝓝 (F Φ ζ)) := (F_tend hΦ hζ hf).comp tendsto_fst
  have t2 : Tendsto (fun p : ℂ × ℂ => F Φ p.2) l (𝓝 (F Φ ζ')) := (F_tend hΦ hζ' hf').comp tendsto_snd
  have t3 : Tendsto (fun p : ℂ × ℂ => ‖p.2 - p.1‖) l (𝓝 ‖ζ' - ζ‖) :=
    ((tendsto_snd.mono_right nhdsWithin_le_nhds).sub (tendsto_fst.mono_right nhdsWithin_le_nhds)).norm
  have o1 : ∀ᶠ p : ℂ × ℂ in l, p.1 ∈ Sopen := tendsto_fst.eventually self_mem_nhdsWithin
  have o2 : ∀ᶠ p : ℂ × ℂ in l, p.2 ∈ Sopen := tendsto_snd.eventually self_mem_nhdsWithin
  have e1 : ∀ᶠ p : ℂ × ℂ in l, ‖F Φ p.1 - F Φ p.2‖ < ρ * (d / 2) :=
    (t1.sub t2).norm.eventually (gt_mem_nhds (by linarith))
  have e2 : ∀ᶠ p : ℂ × ℂ in l, ‖F Φ p.1 - F Φ ζ‖ < d / 2 := by
    have h2 := (t1.sub_const (F Φ ζ)).norm
    rw [sub_self, norm_zero] at h2
    exact h2.eventually (gt_mem_nhds (half_pos hd))
  refine le_of_tendsto t3 ?_
  filter_upwards [o1, o2, e1, e2] with p p1 p2 p3 p4
  obtain ⟨s, c1, c2⟩ := hc.near p4.le
  have h5 := H hΦ (half_pos hd) (logPoint_half p1) (logPoint_half p2) c1 c2 p3
  rwa [lg_exp (Sopen_sub p1), lg_exp (Sopen_sub p2)] at h5

/-- A point of the closed strip close to the edge `s`, seen from its foot. -/
theorem edge_near {s : Side} {ζ : ℂ} {t : ℝ} (hd : ‖ζ - ⟨t, bankCoord s⟩‖ ≤ 1) :
    ‖Complex.exp ζ - ((s.sign * Real.exp t : ℝ) : ℂ)‖ ≤ 2 * ‖ζ - ⟨t, bankCoord s⟩‖ * |s.sign * Real.exp t| := by
  set c : ℂ := ⟨t, bankCoord s⟩ with hc
  have e1 : Complex.exp c = ((s.sign * Real.exp t : ℝ) : ℂ) := by
    have e : c = (t : ℂ) + (bankCoord s : ℂ) * Complex.I := by apply Complex.ext <;> simp [hc]
    rw [e, Complex.exp_add]
    cases s
    · show _ * Complex.exp ((π : ℝ) * Complex.I) = ((-1 * Real.exp t : ℝ) : ℂ)
      rw [Complex.exp_pi_mul_I]; push_cast; ring
    · show _ * Complex.exp (((0 : ℝ) : ℂ) * Complex.I) = ((1 * Real.exp t : ℝ) : ℂ)
      simp
  have e2 : |s.sign * Real.exp t| = ‖Complex.exp c‖ := by rw [e1, Complex.norm_real, Real.norm_eq_abs]
  rw [e2, ← e1]
  have e3 : Complex.exp ζ - Complex.exp c = Complex.exp c * (Complex.exp (ζ - c) - 1) := by
    rw [mul_sub, ← Complex.exp_add, mul_one]; congr 2; ring
  rw [e3, norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (Complex.norm_exp_sub_one_le hd) (norm_nonneg _)

theorem sign_ray (s : Side) (t : ℝ) : s.sign * Real.exp t ∈ s.ray := by
  show 0 < s.sign * (s.sign * Real.exp t)
  have h : s.sign * s.sign = 1 := by cases s <;> simp [Side.sign]
  rw [← mul_assoc, h, one_mul]
  exact Real.exp_pos t

/-- **Points close in the chart are physically close**, away from the edges, or near an edge sent into the
wall line. -/
theorem phys_near (A : ℝ) {ω : ℝ} (hω : 0 < ω) : ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ₁ : ℝ, 0 < δ₁ → ∃ δ : ℝ, 0 < δ ∧
    ∀ {Φ : SphereMap} {ζ ζ' : ℂ}, Zp Φ → ζ ∈ Sclosed → ζ' ∈ Sclosed → Fi Φ ζ → |(F Φ ζ).re| ≤ A →
      ((∀ s : Side, δ₁ ≤ |ζ.im - bankCoord s|) ∨
        ∃ s : Side, Flat Φ s (A + 3) ∧ |ζ.im - bankCoord s| ≤ δ₀) →
      ‖ζ - ζ'‖ ≤ δ → Fi Φ ζ' ∧ ‖F Φ ζ - F Φ ζ'‖ ≤ ω := by
  obtain ⟨ρ, hρ, hρ1, H1⟩ := flat_close (A + 1) hω
  refine ⟨ρ / 8, by positivity, fun δ₁ hδ₁ => ?_⟩
  obtain ⟨δ, hδ, H2⟩ := far_close (A + 1) (half_pos hδ₁) hω
  refine ⟨min (δ / 2) (ρ / 8), by positivity, fun {Φ ζ ζ'} hΦ hζ hζ' hf hA hcase hd => ?_⟩
  have := neBot_open hζ
  have := neBot_open hζ'
  set l := 𝓝[Sopen] ζ ×ˢ 𝓝[Sopen] ζ' with hl
  have q1 : Tendsto (fun p : ℂ × ℂ => p.1) l (𝓝 ζ) := tendsto_fst.mono_right nhdsWithin_le_nhds
  have q2 : Tendsto (fun p : ℂ × ℂ => p.2) l (𝓝 ζ') := tendsto_snd.mono_right nhdsWithin_le_nhds
  have t1 : Tendsto (fun p : ℂ × ℂ => F Φ p.1) l (𝓝 (F Φ ζ)) := (F_tend hΦ hζ hf).comp tendsto_fst
  have o1 : ∀ᶠ p : ℂ × ℂ in l, p.1 ∈ Sopen := tendsto_fst.eventually self_mem_nhdsWithin
  have o2 : ∀ᶠ p : ℂ × ℂ in l, p.2 ∈ Sopen := tendsto_snd.eventually self_mem_nhdsWithin
  have e1 : ∀ᶠ p : ℂ × ℂ in l, |(F Φ p.1).re| < A + 1 :=
    ((Complex.continuous_re.tendsto _).comp t1).abs.eventually (gt_mem_nhds (by linarith))
  -- the statement in the open strip
  have key : ∀ᶠ p : ℂ × ℂ in l, ‖F Φ p.1 - F Φ p.2‖ ≤ ω := by
    rcases hcase with hc | ⟨s, hfl, hs⟩
    · have hpi : ∀ x : ℂ, x ∈ Sclosed → (∀ s : Side, δ₁ / 2 ≤ |x.im - bankCoord s|) →
          δ₁ / 2 ≤ x.im ∧ x.im ≤ π - δ₁ / 2 := fun x hx h => by
        have h1 := h .right
        have h2 := h .left
        have e1 : bankCoord .right = 0 := rfl
        have e2 : bankCoord .left = π := rfl
        rw [e1, sub_zero, abs_of_nonneg hx.1] at h1
        rw [e2, abs_of_nonpos (by linarith [hx.2])] at h2
        exact ⟨h1, by linarith⟩
      have e2 : ∀ᶠ p : ℂ × ℂ in l, ∀ s : Side, δ₁ / 2 ≤ |p.1.im - bankCoord s| := by
        have h3 : ∀ s : Side, ∀ᶠ p : ℂ × ℂ in l, δ₁ / 2 < |p.1.im - bankCoord s| := fun s =>
          (((Complex.continuous_im.tendsto _).comp q1).sub_const _).abs.eventually
            (lt_mem_nhds (by linarith [hc s]))
        filter_upwards [h3 .left, h3 .right] with p h4 h5
        rintro (_ | _); exacts [h4.le, h5.le]
      have e3 : ∀ᶠ p : ℂ × ℂ in l, ‖p.2 - p.1‖ < δ := (q2.sub q1).norm.eventually (gt_mem_nhds (by
        rw [norm_sub_rev]; exact (hd.trans (min_le_left _ _)).trans_lt (by linarith)))
      filter_upwards [o1, o2, e1, e2, e3] with p p1 p2 p3 p4 p5
      obtain ⟨p6, p7⟩ := hpi _ (Sopen_sub p1) p4
      refine H2 hΦ (logPoint_half p1) (logPoint_half p2) ?_ ?_ p3.le ?_
      · rw [lg_exp (Sopen_sub p1)]; exact p6
      · rw [lg_exp (Sopen_sub p1)]; exact p7
      · rw [lg_exp (Sopen_sub p1), lg_exp (Sopen_sub p2)]; exact p5.le
    · set c : ℂ := ⟨ζ.re, bankCoord s⟩ with hc
      have hc1 : ‖ζ - c‖ ≤ ρ / 8 := by
        have := norm_foot s ζ
        rw [show foot s ζ = c from rfl] at this
        rw [this]; exact hs
      have hc2 : ‖ζ' - c‖ ≤ ρ / 4 := by
        calc ‖ζ' - c‖ = ‖(ζ - c) - (ζ - ζ')‖ := by congr 1; ring
          _ ≤ ρ / 8 + ρ / 8 := (norm_sub_le _ _).trans (add_le_add hc1 (hd.trans (min_le_right _ _)))
          _ = ρ / 4 := by ring
      have e2 : ∀ᶠ p : ℂ × ℂ in l, ‖p.1 - c‖ < ρ / 2 :=
        (q1.sub_const c).norm.eventually (gt_mem_nhds (by linarith))
      have e3 : ∀ᶠ p : ℂ × ℂ in l, ‖p.2 - c‖ < ρ / 2 :=
        (q2.sub_const c).norm.eventually (gt_mem_nhds (by linarith))
      filter_upwards [o1, o2, e1, e2, e3] with p p1 p2 p3 p4 p5
      have b1 : ∀ x : ℂ, ‖x - c‖ < ρ / 2 → ‖Complex.exp x - ((s.sign * Real.exp ζ.re : ℝ) : ℂ)‖ ≤
          ρ * |s.sign * Real.exp ζ.re| := fun x hx =>
        (edge_near (by rw [← hc]; linarith)).trans
          (mul_le_mul_of_nonneg_right (by rw [← hc]; linarith) (abs_nonneg _))
      exact H1 hΦ (sign_ray s ζ.re) (by rw [show A + 1 + 2 = A + 3 by ring]; exact hfl) (logPoint_half p1)
        (logPoint_half p2) (b1 _ p4) (b1 _ p5) p3.le
  -- the limit
  have hfi : Fi Φ ζ' := by
    have h1 : ∀ᶠ p : ℂ × ℂ in l, Φ (logPoint p.2) ∈ logPoint '' win0 (A + 1 + ω) := by
      filter_upwards [o2, e1, key] with p p2 p3 p4
      obtain ⟨g1, g2⟩ := F_spec hΦ (Sopen_sub p2) (Fi_open hΦ p2)
      refine ⟨F Φ p.2, ⟨g1, ?_⟩, g2⟩
      have h2 := (Complex.abs_re_le_norm (F Φ p.1 - F Φ p.2)).trans p4
      rw [Complex.sub_re, abs_sub_comm] at h2
      linarith [abs_sub_abs_le_abs_sub (F Φ p.2).re (F Φ p.1).re]
    have h2 : Tendsto (fun p : ℂ × ℂ => Φ (logPoint p.2)) l (𝓝 (Φ (logPoint ζ'))) :=
      ((cont_val hΦ ζ' hζ').mono_left (nhdsWithin_mono _ fun _ h => Sopen_sub h)).comp tendsto_snd
    obtain ⟨x, -, hx⟩ := ((isCompact_win0 _).image continuous_logPoint).isClosed.mem_of_tendsto h2 h1
    unfold Fi; rw [← hx]; exact logPoint_ne
  refine ⟨hfi, ?_⟩
  have t2 : Tendsto (fun p : ℂ × ℂ => F Φ p.2) l (𝓝 (F Φ ζ')) := (F_tend hΦ hζ' hfi).comp tendsto_snd
  exact le_of_tendsto (t1.sub t2).norm key

end IGBlueprint.Lib.N10_9Fin
