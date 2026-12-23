import IGBlueprint.Lib.N79_1FogeoNbh

/-!
# `GeoStep` of 79.1, part 6: the start of the second line in the disc

`no_sheet`: the second line read in the disc does not come close to a boundary point over the closing point at which it enters, except the last closing point.
`start_lim`: so it starts at the last closing point of the stub.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped Real

namespace IGBlueprint.Lib.N79_1Fogeo

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin IGBlueprint.Lib.N29_7Fin
open IGBlueprint.Lib.N79_1RulOrd (Straight exists_global)

variable {e : PlaneRay} {b : ℝ → ℂ} {F : Flattening}

theorem cov_spec (he : Fine e) (h : Mid e.tipLog b) (hF : Straight F b) {r : ℝ} (hr : r ∈ After e b) :
    Vis e 1 (cov e F b r) ∧ Psi e 1 (cov e F b r) = b r := by
  obtain ⟨_, _, _, _, h1, _⟩ := lift he h hF (S := ∅) (β := r) isClosed_empty hr (fun _ h => h.elim)
  exact (h1 r ⟨le_rfl, le_rfl⟩).2

theorem cov_cont (he : Fine e) (h : Mid e.tipLog b) (hF : Straight F b) {α : ℝ} (hα : α ∈ After e b) (β : ℝ) :
    ContinuousOn (cov e F b) (Icc α β) := by
  obtain ⟨Γ, η₀, h0, hc, h1, -⟩ := lift he h hF (S := ∅) (β := β) isClosed_empty hα (fun _ h => h.elim)
  exact (hc.comp (continuous_id.prodMk continuous_const).continuousOn fun r hr => ⟨hr, le_rfl, h0.le⟩).congr fun r hr => (h1 r hr).1.symm

theorem no_sheet (he : Fine e) (h : Mid e.tipLog b) (hF : Straight F b) {θ δ : ℝ} {j : ℤ} (hδ : 0 < δ)
    (hb : ∀ x ∈ Ioo (θ - δ) (θ + δ), Vis e 1 (x : ℂ) ∧ Psi e 1 (x : ℂ) ∈ Sheet e j) {x : ℝ} (hx : Closing e.tipLog b x)
    (hθ : Psi e 1 (θ : ℂ) = b x) (hfr : ∀ ε > 0, ∃ r ∈ After e b, dist (cov e F b r) (θ : ℂ) < ε) : False := by
  have hf := h.da j
  obtain ⟨F', hS⟩ := exists_global hf
  have hA : ∀ w ∈ Sheet e j, w ∉ Dm e := fun w ⟨c, hc, hw⟩ hD => not_trace hD (on_trace he hc hw)
  obtain ⟨ρ, hρ, ε, hε, honto⟩ := local_onto he.gen hA hδ hb
  rw [hθ] at honto
  obtain ⟨hv, c, hc, hcz⟩ := hb θ ⟨by linarith, by linarith⟩
  rw [hθ] at hcz
  set z₀ := b x with hz₀
  set p₀ := F'.F z₀ with hp₀
  have hp0 : p₀.im = 0 := by rw [hp₀, ← hcz]; exact hS.real c
  have hrange : ∀ w, (F'.F w).im = 0 → ∃ c', (deck j ∘ e.tipLog) c' = w := fun w hw => (hS.mem_range hf).1 hw
  obtain ⟨r₁, hr₁, hr1⟩ : ∃ r₁ > 0, ∀ p, dist p p₀ < r₁ → F'.F.symm p ∈ ball z₀ ρ := by
    have h1 : ContinuousAt F'.F.symm p₀ := F'.F.symm.continuous.continuousAt
    have h2 : F'.F.symm p₀ = z₀ := F'.F.symm_apply_apply _
    obtain ⟨r₁, a1, a2⟩ := Metric.continuousAt_iff.1 h1 ρ hρ
    exact ⟨r₁, a1, fun p hp => by have := a2 hp; rwa [h2] at this⟩
  -- the radius in the chart
  obtain ⟨r, hr, hrr, hr2⟩ : ∃ r > 0, r ≤ r₁ ∧ (c < 1 → r ≤ (F'.F ((deck j ∘ e.tipLog) 1)).re - p₀.re) := by
    by_cases h1 : c < 1
    · have h2 : 0 < (F'.F ((deck j ∘ e.tipLog) 1)).re - p₀.re := by rw [hp₀, ← hcz]; exact sub_pos.2 (hS.mono h1)
      exact ⟨min r₁ _, lt_min hr₁ h2, min_le_left _ _, fun _ => min_le_right _ _⟩
    · exact ⟨r₁, hr₁, le_rfl, fun h => absurd h h1⟩
  -- the cover map close to `θ`
  obtain ⟨ε', hε', hεε, hP⟩ : ∃ ε' > 0, ε' ≤ ε ∧ ∀ y : ℂ, 0 ≤ y.im → dist y (θ : ℂ) < ε' → dist (F'.F (Psi e 1 y)) p₀ < r := by
    have h1 : ContinuousWithinAt (fun y => F'.F (Psi e 1 y)) {z | 0 ≤ z.im} (θ : ℂ) :=
      F'.F.continuous.continuousAt.comp_continuousWithinAt (Psi_cont he.gen hv)
    obtain ⟨d, a1, a2⟩ := Metric.continuousWithinAt_iff.1 h1 r hr
    refine ⟨min d ε, lt_min a1 hε, min_le_right _ _, fun y hy hd => ?_⟩
    have := a2 (show y ∈ {z : ℂ | 0 ≤ z.im} from hy) (hd.trans_le (min_le_left _ _))
    rwa [hθ] at this
  -- a sheet of the stub through the closing point
  have arcA : ∀ (i : ℤ) (s : ℝ), i ≠ j → s ≤ 1 → deck i (e.tipLog s) = z₀ →
      (∀ w, w ∈ Sheet e i → dist (F'.F w) p₀ < r → (F'.F w).im = 0) → False := by
    intro i s hij hs1 hs hall
    have h1 : Continuous fun w => F'.F (deck i (e.tipLog w)) := F'.F.continuous.comp (h.da i).cont
    obtain ⟨d, a1, a2⟩ := Metric.continuousAt_iff.1 (h1.continuousAt (x := s)) r hr
    refine h.naa hij (show s - d / 2 < s by linarith) ?_
    rintro _ ⟨w, hw, rfl⟩
    have h2 := a2 (show dist w s < d by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hw.1, hw.2])
    rw [hs] at h2
    exact hrange _ (hall _ ⟨w, hw.2.trans hs1, rfl⟩ h2)
  have arcB : (∀ r', r' ∈ After e b → dist (cov e F b r') (θ : ℂ) < ε' → (F'.F (b r')).im = 0) → False := by
    intro hall
    obtain ⟨r', h1, h2⟩ := hfr ε' hε'
    obtain ⟨d, a1, a2⟩ := Metric.continuousWithinAt_iff.1 (cov_cont he h hF h1 (r' + 1) r' ⟨le_rfl, by linarith⟩) (ε' - dist (cov e F b r') θ) (by linarith)
    refine h.na j (show r' < r' + min (d / 2) 1 by linarith [lt_min (half_pos a1) one_pos]) ?_
    rintro _ ⟨w, hw, rfl⟩
    have h3 := a2 (x := w) ⟨hw.1, hw.2.trans (by linarith [min_le_right (d / 2) 1])⟩ (by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hw.1, hw.2, min_le_left (d / 2) 1])
    exact hrange _ (hall w (fun r'' h4 => h1 r'' (hw.1.trans h4)) (by linarith [dist_triangle (cov e F b w) (cov e F b r') θ]))
  obtain ⟨s, hs1, s', hs1', hs, hs'⟩ := hx
  have hs : deck 0 (e.tipLog s) = z₀ := by rw [deck0]; exact hs
  have hsheet : ∀ i, ∀ w ∈ Sheet e i, w ∉ Dm e := fun i w ⟨c, hc, hw⟩ hD => not_trace hD (on_trace he hc hw)
  rcases hc.lt_or_eq with hc1 | hc1
  · -- a point which is not the tip
    have hne : ∀ y ∈ H, dist y (θ : ℂ) < ε' → (F'.F (Psi e 1 y)).im ≠ 0 := fun y hy hd h0 => by
      obtain ⟨c', hc'⟩ := hrange _ h0
      refine hA _ ⟨c', ?_, hc'⟩ (mem_Dm he.gen hy)
      have h1 := hP y (le_of_lt hy) hd
      have h2 := (Complex.abs_re_le_norm _).trans_lt (by rwa [dist_eq_norm] at h1)
      rw [Complex.sub_re, ← hc'] at h2
      have h3 : (F'.F ((deck j ∘ e.tipLog) c')).re < (F'.F ((deck j ∘ e.tipLog) 1)).re := by linarith [(abs_lt.1 h2).2, hr2 hc1]
      exact (hS.mono.lt_iff_lt.1 h3).le
    have half : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → (∀ y ∈ H, dist y (θ : ℂ) < ε' → 0 < σ * (F'.F (Psi e 1 y)).im) →
        (∀ i w, w ∈ Sheet e i → dist (F'.F w) p₀ < r → σ * (F'.F w).im ≤ 0) ∧
        ∀ y : ℂ, Vis e 1 y → dist y (θ : ℂ) < ε' → 0 ≤ σ * (F'.F (Psi e 1 y)).im := by
      intro σ hσ hpos
      constructor
      · intro i w hw hd
        by_contra hc
        push Not at hc
        set S : Set ℂ := ball p₀ r ∩ {p | 0 < σ * p.im} with hSd
        have hSc : IsPreconnected S := by
          refine ((convex_ball _ _).inter ?_).isPreconnected
          rcases hσ with rfl | rfl
          · simpa using convex_halfSpace_im_gt 0
          · simpa using convex_halfSpace_im_lt 0
        have h1 := honto (F'.F.symm '' S) (hSc.image _ F'.F.symm.continuous.continuousOn) (by
          rintro _ ⟨p, hp, rfl⟩; exact hr1 p ((mem_ball.1 hp.1).trans_le hrr)) (by
          rintro _ ⟨p, hp, rfl⟩ ⟨c', -, hc'⟩
          have h2 := hS.real c'
          rw [show (deck j ∘ e.tipLog) c' = F'.F.symm p from hc', F'.F.apply_symm_apply] at h2
          have h3 : 0 < σ * p.im := hp.2
          rw [h2, mul_zero] at h3; exact lt_irrefl _ h3) (by
          have h2 : ((θ : ℂ) + ((ε' / 2 : ℝ) : ℂ) * I) ∈ H := by
            show 0 < ((θ : ℂ) + ((ε' / 2 : ℝ) : ℂ) * I).im; simpa using hε'
          have h3 : dist ((θ : ℂ) + ((ε' / 2 : ℝ) : ℂ) * I) (θ : ℂ) < ε' := by
            rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hε')]
            linarith
          exact ⟨_, h2, h3.trans_le hεε, _, ⟨hP _ (le_of_lt h2) h3, hpos _ h2 h3⟩, F'.F.symm_apply_apply _⟩)
        exact hsheet i w hw (h1 ⟨F'.F w, ⟨hd, hc⟩, F'.F.symm_apply_apply _⟩)
      · intro y hy hd
        rcases hy.1.lt_or_eq with h1 | h1
        · exact (hpos y h1 hd).le
        have h2 : Tendsto (fun η : ℝ => y + (η : ℂ) * I) (𝓝[>] 0) (𝓝[{z : ℂ | 0 ≤ z.im}] y) := by
          refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
          · have : Tendsto (fun η : ℝ => y + (η : ℂ) * I) (𝓝 0) (𝓝 (y + ((0 : ℝ) : ℂ) * I)) :=
              (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).tendsto 0
            simp only [Complex.ofReal_zero, zero_mul, add_zero] at this
            exact this.mono_left nhdsWithin_le_nhds
          · filter_upwards [self_mem_nhdsWithin] with η hη
            show 0 ≤ (y + (η : ℂ) * I).im
            have : (0 : ℝ) < η := hη
            simp [← h1, this.le]
        have h3 : Tendsto (fun η : ℝ => σ * (F'.F (Psi e 1 (y + (η : ℂ) * I))).im) (𝓝[>] 0) (𝓝 (σ * (F'.F (Psi e 1 y)).im)) :=
          (((Complex.continuous_im.comp F'.F.continuous).tendsto _).comp ((Psi_cont he.gen hy).tendsto.comp h2)).const_mul σ
        have h4 : ∀ᶠ η : ℝ in 𝓝[>] 0, dist (y + (η : ℂ) * I) (θ : ℂ) < ε' :=
          (h2.mono_right nhdsWithin_le_nhds).eventually (isOpen_ball.mem_nhds (mem_ball.2 hd))
        refine ge_of_tendsto h3 ?_
        filter_upwards [h4, self_mem_nhdsWithin] with η h5 h6
        refine (hpos _ ?_ h5).le
        show 0 < (y + (η : ℂ) * I).im
        have : (0 : ℝ) < η := h6
        simpa [← h1] using this
    -- the sign
    have hN : IsPreconnected (ball (θ : ℂ) ε' ∩ H) := ((convex_ball _ _).inter (convex_halfSpace_im_gt 0)).isPreconnected
    have hNc : ContinuousOn (fun y => (F'.F (Psi e 1 y)).im) (ball (θ : ℂ) ε' ∩ H) :=
      (Complex.continuous_im.comp F'.F.continuous).comp_continuousOn ((Psi_diff he.gen 1).continuousOn.mono inter_subset_right)
    have hsign : (∀ y ∈ H, dist y (θ : ℂ) < ε' → 0 < (1 : ℝ) * (F'.F (Psi e 1 y)).im) ∨
        ∀ y ∈ H, dist y (θ : ℂ) < ε' → 0 < (-1 : ℝ) * (F'.F (Psi e 1 y)).im := by
      by_contra hc
      push Not at hc
      obtain ⟨⟨y₁, a1, a2, a3⟩, y₂, b1, b2, b3⟩ := hc
      obtain ⟨y, hy, hy0⟩ := hN.intermediate_value ⟨a2, a1⟩ ⟨b2, b1⟩ hNc (show (0 : ℝ) ∈ Icc _ _ from ⟨by linarith, by linarith⟩)
      exact hne y hy.2 hy.1 hy0
    rcases hsign with hsg | hsg
    · obtain ⟨q1, q2⟩ := half 1 (Or.inl rfl) hsg
      rcases le_or_gt j 0 with hj | hj
      · refine arcA 1 s' (by omega) hs1' hs' fun w hw hd => ?_
        have h1 := q1 1 w hw hd
        obtain ⟨c', -, rfl⟩ := hw
        have h2 := fun h3 => (h.aj (show j ≤ 1 by omega)).up (h.da 1) c' ((hS.down _).1 h3)
        exact le_antisymm (by linarith) (not_lt.1 h2)
      · refine arcB fun r' hr' hd => ?_
        obtain ⟨v1, v2⟩ := cov_spec he h hF hr'
        have h1 := q2 _ v1 hd
        rw [v2] at h1
        have h2 := fun h3 => (h.a_above hj).down h.lb r' ((hS.up _).1 h3)
        exact le_antisymm (not_lt.1 h2) (by linarith)
    · obtain ⟨q1, q2⟩ := half (-1) (Or.inr rfl) hsg
      rcases le_or_gt j 0 with hj | hj
      · refine arcB fun r' hr' hd => ?_
        obtain ⟨v1, v2⟩ := cov_spec he h hF hr'
        have h1 := q2 _ v1 hd
        rw [v2] at h1
        have h2 := fun h3 => (h.a_below hj).up h.lb r' ((hS.down _).1 h3)
        exact le_antisymm (by linarith) (not_lt.1 h2)
      · refine arcA 0 s (by omega) hs1 hs fun w hw hd => ?_
        have h1 := q1 0 w hw hd
        obtain ⟨c', -, rfl⟩ := hw
        have h2 := fun h3 => (h.aj (show (0 : ℤ) ≤ j by omega)).down (h.da 0) c' ((hS.up _).1 h3)
        exact le_antisymm (not_lt.1 h2) (by linarith)
  · -- the tip
    set S : Set ℂ := ball p₀ r ∩ {p | ¬ (p.im = 0 ∧ p.re ≤ p₀.re)} with hSd
    have hSc : IsPreconnected S := by
      set q₀ : ℂ := p₀ + ((r / 2 : ℝ) : ℂ) with hq₀
      have hqb : q₀ ∈ ball p₀ r := by
        rw [mem_ball, dist_eq_norm, hq₀, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hr)]; linarith
      have hq1 : q₀.re = p₀.re + r / 2 := by simp [hq₀]
      have hq2 : q₀.im = 0 := by simp [hq₀, hp0]
      have hst : StarConvex ℝ q₀ S := by
        intro p hp α β hα hβ hαβ
        refine ⟨(convex_ball p₀ r) hqb hp.1 hα hβ hαβ, fun hh => ?_⟩
        have a1 : (α • q₀ + β • p).im = β * p.im := by simp [hq2]
        have a2 : (α • q₀ + β • p).re = α * (p₀.re + r / 2) + β * p.re := by simp [hq1]
        rw [a1, a2] at hh
        obtain ⟨h1, h2⟩ := hh
        rcases mul_eq_zero.1 h1 with h3 | h3
        · have : α = 1 := by linarith
          rw [h3, this] at h2; linarith
        · have h4 : p₀.re < p.re := by by_contra h5; exact hp.2 ⟨h3, not_lt.1 h5⟩
          rcases hβ.lt_or_eq with h5 | h5
          · have h6 : p₀.re = α * p₀.re + β * p₀.re := by rw [← add_mul, hαβ, one_mul]
            nlinarith [mul_nonneg hα hr.le, mul_pos h5 (sub_pos.2 h4)]
          · have : α = 1 := by linarith
            rw [← h5, this] at h2; linarith
      exact (hst.isPathConnected ⟨hqb, fun hh => by rw [hq1] at hh; linarith [hh.2]⟩).isConnected.isPreconnected
    have h1 := honto (F'.F.symm '' S) (hSc.image _ F'.F.symm.continuous.continuousOn) (by
      rintro _ ⟨p, hp, rfl⟩; exact hr1 p ((mem_ball.1 hp.1).trans_le hrr)) (by
      rintro _ ⟨p, hp, rfl⟩ ⟨c', hc', hw⟩
      have h2 := hS.real c'
      have h3 : (F'.F ((deck j ∘ e.tipLog) c')).re ≤ (F'.F ((deck j ∘ e.tipLog) c)).re := hS.mono.monotone (hc1 ▸ hc')
      rw [show (deck j ∘ e.tipLog) c' = F'.F.symm p from hw, F'.F.apply_symm_apply] at h2 h3
      rw [show (deck j ∘ e.tipLog) c = z₀ from hcz] at h3
      exact hp.2 ⟨h2, h3⟩) (by
      have h2 : ((θ : ℂ) + ((ε' / 2 : ℝ) : ℂ) * I) ∈ H := by
            show 0 < ((θ : ℂ) + ((ε' / 2 : ℝ) : ℂ) * I).im; simpa using hε'
      have h3 : dist ((θ : ℂ) + ((ε' / 2 : ℝ) : ℂ) * I) (θ : ℂ) < ε' := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hε')]
        linarith
      refine ⟨_, h2, h3.trans_le hεε, _, ⟨hP _ (le_of_lt h2) h3, fun hh => ?_⟩, F'.F.symm_apply_apply _⟩
      obtain ⟨c', hc'⟩ := hrange _ hh.1
      refine hA _ ⟨c', ?_, hc'⟩ (mem_Dm he.gen h2)
      have h4 := hh.2
      rw [← hc', hp₀, ← hcz] at h4
      exact (hS.mono.le_iff_le.1 h4).trans hc)
    have h2 : ∀ i w, w ∈ Sheet e i → dist (F'.F w) p₀ < r → (F'.F w).im = 0 := fun i w hw hd => by
      by_contra h3
      exact hsheet i w hw (h1 ⟨F'.F w, ⟨hd, fun hh => h3 hh.1⟩, F'.F.symm_apply_apply _⟩)
    by_cases hj : j = 0
    · exact arcA 1 s' (by omega) hs1' hs' (h2 1)
    · exact arcA 0 s (Ne.symm hj) hs1 hs (h2 0)

/-- **The second line starts at the last closing point.** -/
theorem start_lim (he : Fine e) (h : Mid e.tipLog b) (hF : Straight F b) (hX : e.X 1 ∈ Ioo 0 (2 * π)) {L : Filter ℝ}
    (hL : ∀ᶠ r in L, r ∈ After e b) (hcase : Tendsto (fun r => cexp (b r)) L (𝓝 0) ∨ ∃ x, Closing e.tipLog b x ∧ L ≤ 𝓝 x) :
    Tendsto (fun r => cexp (I * cov e F b r)) L (𝓝 (cis (e.v 1))) := by
  set g : ℝ → ℂ := fun r => cexp (I * cov e F b r) with hg
  refine (tendsto_iff_ultrafilter _ _ _).2 fun 𝒰 h𝒰 => ?_
  have hA : ∀ᶠ r in (𝒰 : Filter ℝ), r ∈ After e b := h𝒰 hL
  have hcl : ∀ q : ℂ, q ∈ closure D → pt q ∈ closure disc := fun q hq =>
    image_closure_subset_closure_image OnePoint.continuous_coe ⟨q, hq, rfl⟩
  have hgD : ∀ᶠ r in (𝒰 : Filter ℝ), g r ∈ closure D := hA.mono fun r hr => exp_mem_cl (cov_spec he h hF hr).1.1
  have hK : IsCompact (closure D) := isBounded_ball.isCompact_closure
  obtain ⟨q, hq, hqt⟩ := hK.ultrafilter_le_nhds (𝒰.map g) (by rw [Ultrafilter.coe_map]; exact le_principal_iff.2 hgD)
  rw [Ultrafilter.coe_map] at hqt
  have hgq : Tendsto g 𝒰 (𝓝 q) := hqt
  obtain ⟨w, hw, hwt⟩ : ∃ w ∈ e.trace 1, Tendsto (fun r => cexp (b r)) 𝒰 (𝓝 w) := by
    rcases hcase with h1 | ⟨x, ⟨s, hs, -, -, h2, -⟩, h1⟩
    · exact ⟨0, zero_mem_trace e 1, h1.mono_left h𝒰⟩
    · exact ⟨cexp (b x), on_trace he hs (j := 0) (by rw [deck0]; exact h2),
        ((Complex.continuous_exp.comp h.lb.cont).tendsto x).mono_left (h𝒰.trans h1)⟩
  have hqw : e.inv 1 (pt q) = pt w := by
    have h1 : Tendsto (fun r => pt (g r)) 𝒰 (𝓝[closure disc] (pt q)) :=
      tendsto_nhdsWithin_iff.2 ⟨(OnePoint.continuous_coe.tendsto q).comp hgq, hgD.mono fun r hr => hcl _ hr⟩
    have h2 := ((gen_disk he.gen 1).1.2 (pt q) (hcl q hq)).tendsto.comp h1
    refine tendsto_nhds_unique h2 (((OnePoint.continuous_coe.tendsto w).comp hwt).congr' (hA.mono fun r hr => ?_))
    obtain ⟨a1, a2⟩ := cov_spec he h hF hr
    show pt (cexp (b r)) = e.inv 1 (pt (cexp (I * cov e F b r)))
    rw [inv_exp he.gen a1, a2]
  have hq1 : ‖q‖ = 1 := by
    have h1 : ‖q‖ ≤ 1 := by rwa [show closure D = closedBall (0 : ℂ) 1 from closure_ball _ one_ne_zero, mem_closedBall_zero_iff] at hq
    refine le_antisymm h1 (not_lt.1 fun h2 => ?_)
    have h3 := (gen_disk he.gen 1).1.1.2.2.1.mapsTo (mem_image_of_mem pt (show q ∈ D by simpa [D] using h2))
    rw [hqw] at h3
    exact not_trace h3 hw
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, cis θ = q := ⟨q.arg, by
    unfold cis; conv_rhs => rw [← Complex.norm_mul_exp_arg_mul_I q, hq1]
    simp⟩
  by_cases hθv : cis θ = cis (e.v 1)
  · rw [← hθv, hθ]; exact hgq
  exfalso
  have hvθ : Vis e 1 (θ : ℂ) := by
    obtain ⟨j, δ, hδ, h1⟩ := sheet_near he hX hθv
    exact (h1 θ ⟨by linarith, by linarith⟩).1
  have hi := inv_cpt he.gen hvθ
  rw [show cpt θ = pt q by rw [← hθ]; rfl, hqw] at hi
  have hi := OnePoint.coe_injective hi
  rcases hcase with h1 | ⟨x, hx, h1⟩
  · have h2 := tendsto_nhds_unique hwt (h1.mono_left h𝒰)
    exact Complex.exp_ne_zero _ (hi.symm.trans h2)
  have hbx : Tendsto b 𝒰 (𝓝 (b x)) := (h.lb.cont.tendsto x).mono_left (h𝒰.trans h1)
  have h2 : cexp (b x) = cexp (Psi e 1 (θ : ℂ)) :=
    (tendsto_nhds_unique ((Complex.continuous_exp.tendsto _).comp hbx) hwt).trans hi
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h2
  set θ' : ℝ := θ - 2 * π * n with hθ'
  have hc' : cis θ' = cis θ := by
    rw [← N28_1Fin.cis_add_turn θ (-n)]; congr 1; rw [hθ']; push_cast; ring
  have hP : Psi e 1 (θ' : ℂ) = b x := by
    rw [hθ', psi_shift, hn]; simp only [deck, fullTurn]; push_cast; ring
  obtain ⟨j, δ, hδ, h3⟩ := sheet_near he hX (θ := θ') (by rw [hc']; exact hθv)
  have hv' := (h3 θ' ⟨by linarith, by linarith⟩).1
  -- the lift converges
  have hcov : Tendsto (cov e F b) 𝒰 (𝓝 (θ' : ℂ)) := by
    set Y : ℝ → ℂ := fun r => (θ' : ℂ) + -I * Complex.log (g r / cis θ') with hY
    have hne : cis θ' ≠ 0 := Complex.exp_ne_zero _
    have hYt : Tendsto Y 𝒰 (𝓝 (θ' : ℂ)) := by
      have a1 : Tendsto (fun r => g r / cis θ') 𝒰 (𝓝 1) := by
        have := hgq.div_const (cis θ')
        rwa [← hθ, ← hc', div_self hne] at this
      have a2 := ((continuousAt_clog (by simp : (1 : ℂ) ∈ Complex.slitPlane)).tendsto.comp a1).const_mul (-I)
      have a3 := a2.const_add (θ' : ℂ)
      rwa [Complex.log_one, mul_zero, add_zero] at a3
    have hYe : ∀ r, cexp (I * Y r) = g r := fun r => by
      have a1 : I * Y r = I * θ' + Complex.log (g r / cis θ') := by simp only [hY]; linear_combination (-Complex.log (g r / cis θ')) * Complex.I_mul_I
      rw [a1, Complex.exp_add, exp_real, Complex.exp_log (div_ne_zero (Complex.exp_ne_zero _) hne), mul_comm]
      exact div_mul_cancel₀ _ hne
    choose k hk using fun r => exp_eq_period (show cexp (I * cov e F b r) = cexp (I * Y r) from (hYe r).symm)
    have him : ∀ r, (Y r).im = (cov e F b r).im := fun r => by rw [hk r]; simp
    have hYP : Tendsto (fun r => Psi e 1 (Y r)) 𝒰 (𝓝 (b x)) := by
      rw [← hP]
      refine (Psi_cont he.gen hv').tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hYt, hA.mono fun r hr => ?_⟩)
      show 0 ≤ (Y r).im
      rw [him]; exact (cov_spec he h hF hr).1.1
    have hk0 : ∀ᶠ r in (𝒰 : Filter ℝ), k r = 0 := by
      have a1 := hYP.sub hbx
      rw [sub_self] at a1
      have a2 := a1.norm.eventually (gt_mem_nhds (show ‖(0 : ℂ)‖ < 1 by simp))
      filter_upwards [a2, hA] with r b1 b2
      have b3 := (cov_spec he h hF b2).2
      rw [hk r, Psi_period] at b3
      have b4 : Psi e 1 (Y r) - b r = ((2 * π * k r : ℝ) : ℂ) * I := by rw [← b3]; push_cast; ring
      rw [b4, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos Real.two_pi_pos] at b1
      have b5 : |(k r : ℝ)| < 1 := by nlinarith [Real.pi_gt_three, abs_nonneg (k r : ℝ)]
      exact Int.abs_lt_one_iff.1 (by exact_mod_cast b5)
    refine hYt.congr' (hk0.mono fun r hr => ?_)
    have := hk r
    rw [hr] at this
    rw [this]; simp
  refine no_sheet he h hF hδ h3 hx hP fun ε hε => ?_
  obtain ⟨r, a1, a2⟩ := (hA.and (hcov.eventually (ball_mem_nhds _ hε))).exists
  exact ⟨r, a1, a2⟩

end IGBlueprint.Lib.N79_1Fogeo
