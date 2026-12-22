import IGBlueprint.Lib.N34_5FinSamLvl

/-!
# Node 34.5, step `SameStep`: the domains, the levels and the two lifts

`dom_eq`: the past determines the domain and the level. `ident_eq`: the identification of a mark determines both points of the circle.
`turns`: two pairs of lifts which agree on the circle at a dense set of levels differ by one multiple of the full turn.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N34_5Fin

open IGBlueprint

variable {e e₁ : Inward} {c c₁ : Contour} {u : ℂ}

theorem past_img (h : e.fromContour u c) {t : ℝ} (ht : t < c.through u) :
    e.η '' Iic t = (fun z => z - u) '' (c.η '' Iic t) := by
  rw [← image_comp]
  exact image_congr fun s hs => h.2.1 s (by rw [h.1]; exact lt_of_le_of_lt hs ht)

/-- **The past determines the domain and the level.** -/
theorem dom_eq (h : e.fromContour u c) (h₁ : e₁.fromContour u c₁) {t t₁ : ℝ} (ht : t < c.through u) (ht₁ : t₁ < c₁.through u)
    (hp : c.η '' Iic t = c₁.η '' Iic t₁) : e.U (e.A t) = e₁.U (e₁.A t₁) ∧ e.A t = e₁.A t₁ := by
  have a1 := (h.2.2.1.2.2.2.2.2.2.2 t (by rw [h.1]; exact ht)).2
  have a2 := (h₁.2.2.1.2.2.2.2.2.2.2 t₁ (by rw [h₁.1]; exact ht₁)).2
  rw [past_img h ht, hp] at a1
  rw [past_img h₁ ht₁] at a2
  have h1 : e.U (e.A t) = e₁.U (e₁.A t₁) := TopologicalSpace.Opens.ext (a1.trans a2.symm)
  refine ⟨h1, ?_⟩
  have h2 := h.2.2.2.2.2.1 (e.A t)
  rw [h1] at h2
  exact lvl_eq h2 (h₁.2.2.2.2.2.1 (e₁.A t₁))

/-- Each level up to the level of `T` is the level of a time up to `T`. -/
theorem lvl_time (h : e.physical) {T s : ℝ} (hT : T ∈ e.I) (hs : s ≤ e.A T) : ∃ t ≤ T, e.A t = s := by
  obtain ⟨t, ht, rfl⟩ := h.2.2.2.2.2.2.1.symm.subset (mem_univ s)
  rcases le_total t T with h1 | h1
  · exact ⟨t, h1, rfl⟩
  · exact ⟨T, le_rfl, le_antisymm (h.2.2.2.2.2.1 hT ht h1) hs⟩

/-- **The identification of a mark determines both points of the circle.** -/
theorem ident_eq {s : ℝ} {z : ℂ} {l : Lens} (hU : e.U s = e₁.U s) (hf : normalizedDisk (e.U s) s (e.f s))
    (h : e.identifies s z u l) (h₁ : e₁.identifies s z u l) : cis (e.w s) = cis (e₁.w s) ∧ cis (e.v s) = cis (e₁.v s) := by
  have hF : e₁.f s = e.f s := by unfold Inward.f; rw [hU]
  obtain ⟨-, T, hT, hE⟩ := h
  obtain ⟨-, T₁, hT₁, hE₁⟩ := h₁
  rw [hF] at hE₁
  have h1 : EqOn T T₁ half := fun x hx => by
    obtain ⟨a, ha, h2⟩ := hT.1.1.1.2.2.1.mapsTo hx
    obtain ⟨b, hb, h3⟩ := hT₁.1.1.1.2.2.1.mapsTo hx
    have h4 : translate u (e.f s (T x)) = translate u (e.f s (T₁ x)) := (hE hx).trans (hE₁ hx).symm
    rw [← h2, ← h3, (chart_val hf ha).2, (chart_val hf hb).2] at h4
    have h5 : localCoord (e.f s) a + u = localCoord (e.f s) b + u := OnePoint.coe_injective h4
    rw [← h2, ← h3, chart_inj hf ha hb (add_right_cancel h5)]
  have h2 : EqOn T T₁ (closure half) := h1.of_subset_closure hT.1.1.2 hT₁.1.1.2 subset_closure Subset.rfl
  have hcl : ∀ x : ℝ, pt x ∈ closure half := fun x => by
    refine map_mem_closure OnePoint.continuous_coe (s := H) (t := half) ?_ fun z hz => mem_image_of_mem pt hz
    refine mem_closure_of_tendsto (f := fun r : ℝ => (x : ℂ) + r * Complex.I) (b := 𝓝[>] 0) ?_ ?_
    · refine tendsto_nhdsWithin_of_tendsto_nhds ?_
      have : Continuous fun r : ℝ => (x : ℂ) + r * Complex.I := by fun_prop
      simpa using this.tendsto 0
    · filter_upwards [self_mem_nhdsWithin] with r hr
      show 0 < ((x : ℂ) + r * Complex.I).im
      simpa using hr
  have hpole : pole ∈ closure half := by
    refine mem_closure_of_tendsto (f := fun r : ℝ => pt ((r : ℂ) * Complex.I)) (b := atTop) ?_ ?_
    · refine OnePoint.tendsto_coe_infty.comp ?_
      rw [Filter.coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
      refine tendsto_abs_atTop_atTop.congr fun r => ?_
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    · filter_upwards [eventually_gt_atTop 0] with r hr
      refine mem_image_of_mem pt ?_
      show 0 < ((r : ℂ) * Complex.I).im
      simpa using hr
  have h0 := hcl 0
  rw [Complex.ofReal_zero] at h0
  exact ⟨OnePoint.coe_injective (hT.1.2.1.symm.trans ((h2 h0).trans hT₁.1.2.1)),
    OnePoint.coe_injective (hT.1.2.2.symm.trans ((h2 hpole).trans hT₁.1.2.2))⟩

theorem cis_int {x y : ℝ} (h : cis x = cis y) : ∃ m : ℤ, y = x + m * fullTurn := by
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 h.symm
  refine ⟨m, ?_⟩
  have h1 : ((y : ℂ) - x - m * fullTurn) * Complex.I = 0 := by
    unfold fullTurn; push_cast; linear_combination hm
  have h2 := (mul_eq_zero.1 h1).resolve_right Complex.I_ne_zero
  have h3 : ((y - x - m * fullTurn : ℝ) : ℂ) = 0 := by push_cast; exact h2
  have := Complex.ofReal_eq_zero.1 h3
  linarith

theorem turn_pos : 0 < fullTurn := by unfold fullTurn; positivity

/-- **The turns of the lifts.** -/
theorem turns {S : ℝ} {D : Set ℝ} (hcl : Iic S ⊆ closure D) (hDS : D ⊆ Iic S) {w v w₁ v₁ : ℝ → ℝ} (cw : Continuous w)
    (cv : Continuous v) (cw₁ : Continuous w₁) (cv₁ : Continuous v₁) (h : ∀ s ∈ D, cis (w s) = cis (w₁ s) ∧
      cis (v s) = cis (v₁ s) ∧ w s - v s ∈ Ioo 0 fullTurn ∧ w₁ s - v₁ s ∈ Ioo 0 fullTurn) :
    ∃ m : ℤ, ∀ s ≤ S, w₁ s = w s + m * fullTurn ∧ v₁ s = v s + m * fullTurn := by
  have hp := turn_pos
  set g : ℝ → ℝ := fun s => (w₁ s - w s) / fullTurn with hg
  have cg : Continuous g := (cw₁.sub cw).div_const _
  have h1 : ∀ s ∈ Iic S, g s ∈ range ((↑) : ℤ → ℝ) := fun s hs => by
    refine closure_minimal (s := D) ?_ (Int.isClosedEmbedding_coe_real.isClosed_range.preimage cg) (hcl hs)
    intro r hr
    obtain ⟨m, hm⟩ := cis_int (h r hr).1
    refine ⟨m, ?_⟩
    simp only [hg]
    rw [hm]; field_simp; ring
  choose! m hm using h1
  have cm : ContinuousOn m (Iic S) := by
    rw [Int.isClosedEmbedding_coe_real.isInducing.continuousOn_iff]
    exact cg.continuousOn.congr hm
  have hc : ∀ s ∈ Iic S, m s = m S := fun s hs => isPreconnected_Iic.constant cm hs self_mem_Iic
  have hw : ∀ s ∈ Iic S, w₁ s = w s + m S * fullTurn := fun s hs => by
    have h2 := hm s hs
    rw [hc s hs] at h2
    simp only [hg] at h2
    rw [h2]; field_simp; ring
  refine ⟨m S, fun s hs => ⟨hw s hs, ?_⟩⟩
  refine closure_minimal (s := D) (t := {s | v₁ s = v s + m S * fullTurn}) ?_ (isClosed_eq cv₁ (cv.add continuous_const)) (hcl hs)
  intro r hr
  obtain ⟨-, h2, h3, h4⟩ := h r hr
  obtain ⟨n, hn⟩ := cis_int h2
  have h5 := hw r (hDS hr)
  have h6 : n = m S := by
    rw [h5, hn] at h4
    have e1 : ((m S - n : ℤ) : ℝ) * fullTurn < 1 * fullTurn := by push_cast; linarith [h4.2, h3.1]
    have e2 : (-1) * fullTurn < ((m S - n : ℤ) : ℝ) * fullTurn := by push_cast; linarith [h4.1, h3.2]
    have e3 := lt_of_mul_lt_mul_right e1 hp.le
    have e4 := lt_of_mul_lt_mul_right e2 hp.le
    have e5 : m S - n < 1 := by exact_mod_cast e3
    have e6 : -1 < m S - n := by exact_mod_cast e4
    omega
  show v₁ r = _
  rw [hn, h6]

end IGBlueprint.Lib.N34_5Fin
