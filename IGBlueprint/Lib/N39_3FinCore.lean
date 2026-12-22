import IGBlueprint.Lib.N39_3FinShift

/-!
# Node 39.3: the bound for one seed

`core`: from `GaussStep`, `CMStep` and `LimStep`, an event of the field on `D`, which is implied by an observation of probability `a`,
has probability at least `κ (a, L)` for the shifted field on `D \ E`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal Real RealInnerProductSpace

namespace IGBlueprint.Lib.N39_3Fin

open IGBlueprint IGBlueprint.Lib

/-- A lower bound for events passes to the upper limit. -/
theorem le_of_limsup {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {A : ℕ → Set Ω} {B : Set Ω} {b : ℝ≥0∞}
    (hA : ∀ j, NullMeasurableSet (A j) P) (hb : ∀ j, b ≤ P (A j)) (hB : ∀ᵐ x ∂P, (∃ᶠ j in atTop, x ∈ A j) → x ∈ B) :
    b ≤ P B := by
  have h1 : b ≤ P (⋂ n, ⋃ j ≥ n, A j) := by
    refine ge_of_tendsto' (tendsto_measure_iInter_atTop
      (fun n => NullMeasurableSet.iUnion fun j => NullMeasurableSet.iUnion fun _ => hA j) ?_ ⟨0, measure_ne_top _ _⟩) fun n =>
      (hb n).trans (measure_mono fun x hx => mem_iUnion₂.2 ⟨n, le_rfl, hx⟩)
    intro n k hnk x hx
    obtain ⟨j, hj, hx⟩ := mem_iUnion₂.1 hx
    exact mem_iUnion₂.2 ⟨j, le_trans hnk hj, hx⟩
  refine h1.trans (measure_mono_ae ?_)
  filter_upwards [hB] with x hx h2
  refine hx (frequently_atTop.2 fun n => ?_)
  obtain ⟨j, hj, h3⟩ := mem_iUnion₂.1 (mem_iInter.1 h2 n)
  exact ⟨j, hj, h3⟩

theorem measurable_ev {D : Window} {m : ℕ} (ψ : Fin m → Test D) : Measurable (ev ψ) :=
  (PiLp.continuous_toLp 2 _).measurable.comp (Measurable.of_eval fun i => LQGMetric.measurable_distOn_apply (ψ i))

theorem numbers {c L : ℝ} (hc : 0 < c) {g q s : ℝ≥0∞} (hg0 : g ≠ 0) (hg1 : g ≠ ∞) (ht : ENNReal.ofReal c * g ≤ s)
    (h : s ^ 2 ≤ ENNReal.ofReal (Real.exp (L ^ 2)) *
      ((q + ENNReal.ofReal (c ^ 2 * Real.exp (-(L ^ 2 + 2 * L)) / 2)) * g) * (ENNReal.ofReal (Real.exp (2 * L)) * g)) :
    ENNReal.ofReal (c ^ 2 * Real.exp (-(L ^ 2 + 2 * L)) / 2) ≤ q := by
  rcases eq_or_ne q ∞ with rfl | hq
  · exact le_top
  lift q to NNReal using hq
  lift g to NNReal using hg1
  have hg : 0 < (g : ℝ) := by
    have : g ≠ 0 := by exact_mod_cast hg0
    exact_mod_cast pos_iff_ne_zero.2 this
  have h1 := (pow_le_pow_left₀ bot_le ht 2).trans h
  have h2 : ((ENNReal.ofReal c * g) ^ 2).toReal ≤ (ENNReal.ofReal (Real.exp (L ^ 2)) *
      ((q + ENNReal.ofReal (c ^ 2 * Real.exp (-(L ^ 2 + 2 * L)) / 2)) * g) * (ENNReal.ofReal (Real.exp (2 * L)) * g)).toReal :=
    ENNReal.toReal_mono (by finiteness) h1
  have hp : 0 ≤ c ^ 2 * Real.exp (-(L ^ 2 + 2 * L)) / 2 := by positivity
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hc.le, ENNReal.toReal_ofReal (Real.exp_pos _).le,
    ENNReal.coe_toReal, ENNReal.toReal_add ENNReal.coe_ne_top ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp] at h2
  rw [← ENNReal.ofReal_coe_nnreal]
  refine ENNReal.ofReal_le_ofReal ?_
  set e := Real.exp (-(L ^ 2 + 2 * L)) with he
  have h3 : Real.exp (L ^ 2) * Real.exp (2 * L) * e = 1 := by
    rw [he, ← Real.exp_add, ← Real.exp_add]; simp
  have he0 : 0 < e := Real.exp_pos _
  have h4 : c ^ 2 * (g : ℝ) ^ 2 ≤ (Real.exp (L ^ 2) * Real.exp (2 * L)) * (q + c ^ 2 * e / 2) * (g : ℝ) ^ 2 := by
    calc c ^ 2 * (g : ℝ) ^ 2 = (c * g) ^ 2 := by ring
      _ ≤ _ := h2
      _ = _ := by ring
  have h5 : c ^ 2 ≤ (Real.exp (L ^ 2) * Real.exp (2 * L)) * (q + c ^ 2 * e / 2) := le_of_mul_le_mul_right h4 (by positivity)
  have h6 := mul_le_mul_of_nonneg_right h5 he0.le
  have h7 : (Real.exp (L ^ 2) * Real.exp (2 * L)) * (q + c ^ 2 * e / 2) * e = q + c ^ 2 * e / 2 := by
    calc _ = (Real.exp (L ^ 2) * Real.exp (2 * L) * e) * (q + c ^ 2 * e / 2) := by ring
      _ = _ := by rw [h3, one_mul]
  linarith

theorem core (hG : GaussStep) (hC : CMStep) (hL : LimStep) : ∀ a L : ℝ, 0 < a → 0 ≤ L → ∃ κ : ℝ, 0 < κ ∧
    ∀ (D : Window) (E N : Set ℂ) (U : Window), Bornology.IsBounded (points D) → IsCompact E → IsOpen N → E ⊆ N →
    IsCompact (closure (points U)) → closure (points U) ⊆ points D \ E → (points U).Nonempty →
    ∀ {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y] (P : Measure Ω) (h : Ω → Fld D) (F : Ω → Y)
      (K : Y → Measure (Fld D)) (C : Set Y), IsProbabilityMeasure P → HasLawOn P h (gffLaw D 0) → Given P F h K →
      MeasurableSet C → ENNReal.ofReal a ≤ P {x | F x ∈ C} →
      (∀ᵐ x ∂P, F x ∈ C → ∃ (J : Set ℂ) (M : Fld D), IsClosed J ∧
        (∀ φ : Test D, ∫ T, cis (T φ) ∂K (F x) = charGaussian (M φ) (greenCov (points D \ J) φ φ)) ∧
        ∀ (m : ℕ) (ψ : Fin m → Test D), (∀ i, tsupport (ψ i) ⊆ N) →
          (∀ u, greenCov (points D) (cmb ψ u) (cmb ψ u) ≤ ∑ i, u i ^ 2) →
          ∑ i, (greenCov (points D) (ψ i) (ψ i) - greenCov (points D \ J) (ψ i) (ψ i)) ≤ 1 / 8) →
      ∀ Q : Set (Fld U), MeasurableSet Q → (∀ᵐ x ∂P, F x ∈ C → restrictField U (h x) ∈ Q) →
      ∀ f, Dual D f L → ENNReal.ofReal κ ≤ gffLaw (win (points D \ E)) f {k | restrictField U k ∈ Q} := by
  intro a L ha hL0
  obtain ⟨c, hc, hG⟩ := hG a L ha hL0
  have hε : 0 < c ^ 2 * Real.exp (-(L ^ 2 + 2 * L)) / 2 := by positivity
  refine ⟨_, hε, ?_⟩
  intro D E N U hD hE hN hEN hU1 hU2 hU0 Ω Y _ _ P h F K C hP hh hK hCm hCa hCt Q hQ hCQ f hf
  obtain ⟨m, X, ψ, r, hr0, hr1, hX, hXl, hs, hg1, hg2, hca, hlim, hae, hfin⟩ := hL D E N U hD hE hN hEN hU1 hU2 hU0 _ hε
  have hUD : U ≤ D := fun z hz => (hU2 (subset_closure hz)).1
  have hDn : (points D).Nonempty := hU0.mono hUD
  have hA := adm_bdd hD
  have hμ := prob_zero hA
  obtain ⟨x₀, hx₀⟩ := pr_tendsto hf ψ hca
  have hxL : ‖x₀‖ ≤ L := le_of_tendsto hx₀.norm (.of_forall fun j => dual_vec hL0 hf (ψ j) (hg1 j))
  have hev : ∀ j, Measurable (ev (ψ j)) := fun j => measurable_ev (ψ j)
  -- the pinned event for the free field
  let B : Set (Fld D) := X ⁻¹' closedBall x₀ r
  let S : Set (Fld D) := restrictField U ⁻¹' Q ∩ B
  have hBm : MeasurableSet B := hX measurableSet_closedBall
  have hSm : MeasurableSet S := (N2_3R.measurable_restrictField hUD hQ).inter hBm
  have h1 : ENNReal.ofReal c * gb m r ≤ gffLaw D 0 S := by
    rw [← hh.2, Measure.map_apply_of_aemeasurable hh.1 hSm]
    refine le_of_limsup (A := fun j => {x | F x ∈ C ∧ ev (ψ j) (h x) ∈ closedBall (pr f (ψ j)) r}) ?_ ?_ ?_
    · intro j
      exact (hK.1.nullMeasurableSet_preimage hCm).inter
        (((hev j).comp_aemeasurable hh.1).nullMeasurableSet_preimage measurableSet_closedBall)
    · intro j
      refine hG D hD m (ψ j) (hg1 j) (hg2 j) P h F K C hP hh hK hCm hCa ?_ _ (dual_vec hL0 hf (ψ j) (hg1 j)) r hr0 hr1
      filter_upwards [hCt] with x hx hxC
      obtain ⟨J, M, hJ, h2, h3⟩ := hx hxC
      have e : points (win (points D \ J)) = points D \ J := (D.isOpen.sdiff hJ).interior_eq
      refine ⟨win (points D \ J), M, fun z hz => (interior_subset hz).1, ?_, ?_⟩
      · rw [e]; exact h2
      · rw [e]; exact h3 m (ψ j) (hs j) (hg1 j)
    · have h2 : ∀ᵐ x ∂P, ∃ y, Tendsto (fun j => ev (ψ j) (h x)) atTop (𝓝 y) := by
        rw [← hh.2] at hae
        exact ae_of_ae_map hh.1 hae
      filter_upwards [h2, hCQ] with x ⟨y, hy⟩ hxQ hfr
      have h3 : F x ∈ C := (hfr.exists.choose_spec).1
      refine ⟨hxQ h3, ?_⟩
      change X (h x) ∈ closedBall x₀ r
      rw [hlim _ _ hy, mem_closedBall]
      by_contra h4
      push Not at h4
      have h5 : ∀ᶠ j in atTop, r < dist (ev (ψ j) (h x)) (pr f (ψ j)) := (hy.dist hx₀).eventually (lt_mem_nhds h4)
      obtain ⟨j, h6, h7⟩ := (hfr.and_eventually h5).exists
      exact (not_lt.2 (mem_closedBall.1 h6.2)) h7
  have h2 := (hC D hD hDn f L hf).2 S B hSm hBm inter_subset_right
  -- the values of `X` under the shifts
  have hsh : ∀ (g : ℂ → ℝ) (x : EuclideanSpace ℝ (Fin m)), Tendsto (fun j => pr g (ψ j)) atTop (𝓝 x) →
      ∀ᵐ k ∂gffLaw D 0, X (k + regular D g) = X k + x := by
    intro g x hx
    filter_upwards [hae] with k ⟨y, hy⟩
    rw [hlim _ _ hy]
    refine hlim _ _ ?_
    exact hy.add hx
  have h3 : gffLaw D f S ≤ (gffLaw (win (points D \ E)) f {k | restrictField U k ∈ Q} +
      ENNReal.ofReal (c ^ 2 * Real.exp (-(L ^ 2 + 2 * L)) / 2)) * gb m r := by
    refine le_trans ?_ (hfin f hf.1 Q hQ)
    rw [← law_shift hA hf.1, Measure.map_apply (N25_2.measurable_add_fld _) hSm]
    refine measure_mono_ae ?_
    filter_upwards [hsh f x₀ hx₀] with k hk hkS
    refine ⟨?_, ?_⟩
    · rw [← restrict_shift hUD hf.1]; exact hkS.1
    · have h4 : X (k + regular D f) ∈ closedBall x₀ r := hkS.2
      rw [hk, mem_closedBall, dist_eq_norm, add_sub_cancel_right] at h4
      exact mem_closedBall_zero_iff.2 h4
  have h4 : gffLaw D (-f) B ≤ ENNReal.ofReal (Real.exp (2 * L)) * gb m r := by
    have hn : LocallyIntegrableOn (-f) (points D) := hf.1.neg
    have e1 : ∀ j, pr (-f) (ψ j) = -pr f (ψ j) := by
      intro j
      ext i
      change regular D (-f) (ψ j i) = -regular D f (ψ j i)
      rw [N25_2.regular_apply hn, N25_2.regular_apply hf.1, ← integral_neg]
      exact integral_congr_ae (.of_forall fun z => neg_mul _ _)
    have h5 : Tendsto (fun j => pr (-f) (ψ j)) atTop (𝓝 (-x₀)) := by simpa only [e1] using hx₀.neg
    rw [← law_shift hA hn, Measure.map_apply (N25_2.measurable_add_fld _) hBm]
    have h6 : gffLaw D 0 ((fun T => T + regular D (-f)) ⁻¹' B) ≤ (gffLaw D 0).map X (closedBall ((2 : ℝ) • x₀) r) := by
      rw [Measure.map_apply hX measurableSet_closedBall]
      refine measure_mono_ae ?_
      filter_upwards [hsh _ _ h5] with k hk hkB
      have h7 : X (k + regular D (-f)) ∈ closedBall x₀ r := hkB
      rw [hk, mem_closedBall, dist_eq_norm] at h7
      change X k ∈ closedBall ((2 : ℝ) • x₀) r
      rw [mem_closedBall, dist_eq_norm, two_smul]
      convert h7 using 2
      abel
    refine h6.trans ?_
    rw [hXl]
    refine (ball_upper _).trans ?_
    have h8 : ‖(2 : ℝ) • x₀‖ * r ≤ 2 * L := by
      rw [norm_smul, Real.norm_ofNat]
      nlinarith [norm_nonneg x₀]
    gcongr
  refine numbers (g := gb m r) hc (gb_pos hr0).ne' ((gb_le r).trans_lt ENNReal.one_lt_top).ne h1 (h2.trans ?_)
  gcongr

end IGBlueprint.Lib.N39_3Fin
