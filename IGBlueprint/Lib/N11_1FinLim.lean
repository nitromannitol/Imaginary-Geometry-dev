import IGBlueprint.Lib.N11_1FinAffB

/-!
# Node 11.1: affinities are limits over finitely many observations

`aff_lim`: if the sigma fields of the observations `r m` increase to the full one, then
`aff (P.map (r m)) (Q.map (r m))` tends to `aff P Q`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N11_1FinAff

/-- The cut of a number to `[1/M, M]`. -/
def clip (M t : ℝ) : ℝ := max M⁻¹ (min t M)

theorem continuous_clip (M : ℝ) : Continuous (clip M) := by unfold clip; fun_prop

theorem clip_pos {M : ℝ} (hM : 0 < M) (t : ℝ) : M⁻¹ ≤ clip M t ∧ 0 < clip M t :=
  ⟨le_max_left _ _, (inv_pos.2 hM).trans_le (le_max_left _ _)⟩

theorem clip_le {M : ℝ} (hM : 1 ≤ M) (t : ℝ) : clip M t ≤ M :=
  max_le ((inv_le_one_of_one_le₀ hM).trans hM) (min_le_right _ _)

theorem clip_self {M t : ℝ} (h1 : M⁻¹ ≤ t) (h2 : t ≤ M) : clip M t = t := by
  unfold clip
  rw [min_eq_left h2, max_eq_right h1]

theorem clip_le_add {M t : ℝ} (hM : 0 < M) (ht : 0 ≤ t) : clip M t ≤ t + M⁻¹ :=
  max_le (by linarith) ((min_le_left _ _).trans (by have := inv_pos.2 hM; linarith))

theorem clip_inv_le {M t : ℝ} (hM : 0 < M) (ht : 0 < t) : (clip M t)⁻¹ ≤ t⁻¹ + M⁻¹ := by
  have h1 : 0 < M⁻¹ := inv_pos.2 hM
  have h2 : 0 < t⁻¹ := inv_pos.2 ht
  have h : min t M ≤ clip M t := le_max_right _ _
  have h3 : 0 < min t M := lt_min ht hM
  refine (inv_anti₀ h3 h).trans ?_
  rcases min_choice t M with h' | h' <;> rw [h'] <;> linarith

theorem aff_lim {X : Type*} [mX : MeasurableSpace X] {Y : ℕ → Type*} [∀ m, MeasurableSpace (Y m)]
    (r : ∀ m, X → Y m) (hr : ∀ m, Measurable (r m))
    (hmono : Monotone fun m => MeasurableSpace.comap (r m) inferInstance)
    (hsup : ⨆ m, MeasurableSpace.comap (r m) inferInstance = mX)
    (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    Tendsto (fun m => aff (P.map (r m)) (Q.map (r m))) atTop (𝓝 (aff P Q)) := by
  rw [tendsto_order]
  refine ⟨fun a ha => Eventually.of_forall fun m => ha.trans_le (aff_map (hr m)), fun a ha => ?_⟩
  obtain ⟨⟨f,hf⟩,hfa⟩ := iInf_lt_iff.1 ha
  simp only at hfa
  have hft : ∀ x, 0 < (f x).toReal := fun x => ENNReal.toReal_pos (hf.2 x).1 (hf.2 x).2
  have hfm : Measurable fun x => (f x).toReal := hf.1.ennreal_toReal
  -- a bounded competitor
  have hM : ∃ M : ℝ, 1 ≤ M ∧ (∫⁻ x, ENNReal.ofReal (clip M (f x).toReal) ∂P +
      ∫⁻ x, ENNReal.ofReal ((clip M (f x).toReal)⁻¹) ∂Q)/2 < a := by
    have hle : ∀ M : ℝ, 0 < M → (∫⁻ x, ENNReal.ofReal (clip M (f x).toReal) ∂P +
        ∫⁻ x, ENNReal.ofReal ((clip M (f x).toReal)⁻¹) ∂Q)/2 ≤
        (∫⁻ x, f x ∂P + ∫⁻ x, (f x)⁻¹ ∂Q)/2 + ENNReal.ofReal M⁻¹ := by
      intro M hM
      have h1 : ∫⁻ x, ENNReal.ofReal (clip M (f x).toReal) ∂P ≤ ∫⁻ x, f x ∂P + ENNReal.ofReal M⁻¹ := by
        calc _ ≤ ∫⁻ x, (f x + ENNReal.ofReal M⁻¹) ∂P := by
              refine lintegral_mono fun x => ?_
              refine (ENNReal.ofReal_le_ofReal (clip_le_add hM (hft x).le)).trans ?_
              rw [ENNReal.ofReal_add (hft x).le (inv_pos.2 hM).le, ENNReal.ofReal_toReal (hf.2 x).2]
          _ = _ := by rw [lintegral_add_right _ measurable_const]; simp
      have h2 : ∫⁻ x, ENNReal.ofReal ((clip M (f x).toReal)⁻¹) ∂Q ≤
          ∫⁻ x, (f x)⁻¹ ∂Q + ENNReal.ofReal M⁻¹ := by
        calc _ ≤ ∫⁻ x, ((f x)⁻¹ + ENNReal.ofReal M⁻¹) ∂Q := by
              refine lintegral_mono fun x => ?_
              refine (ENNReal.ofReal_le_ofReal (clip_inv_le hM (hft x))).trans ?_
              rw [ENNReal.ofReal_add (inv_pos.2 (hft x)).le (inv_pos.2 hM).le, ENNReal.ofReal_inv_of_pos (hft x),
                ENNReal.ofReal_toReal (hf.2 x).2]
          _ = _ := by rw [lintegral_add_right _ measurable_const]; simp
      calc _ ≤ ((∫⁻ x, f x ∂P + ENNReal.ofReal M⁻¹) + (∫⁻ x, (f x)⁻¹ ∂Q + ENNReal.ofReal M⁻¹))/2 :=
            ENNReal.div_le_div_right (add_le_add h1 h2) 2
        _ = _ := by
            rw [add_add_add_comm, ENNReal.add_div (a := _ + _), ENNReal.add_div (a := ENNReal.ofReal M⁻¹),
              ENNReal.add_halves]
    have hl : Tendsto (fun M : ℝ => (∫⁻ x, f x ∂P + ∫⁻ x, (f x)⁻¹ ∂Q)/2 + ENNReal.ofReal M⁻¹) atTop
        (𝓝 ((∫⁻ x, f x ∂P + ∫⁻ x, (f x)⁻¹ ∂Q)/2 + ENNReal.ofReal 0)) :=
      tendsto_const_nhds.add (ENNReal.tendsto_ofReal tendsto_inv_atTop_zero)
    rw [ENNReal.ofReal_zero, add_zero] at hl
    obtain ⟨M,hM1,hM2⟩ := ((hl.eventually (gt_mem_nhds hfa)).and (eventually_ge_atTop 1)).exists
    exact ⟨M,hM2,(hle M (by linarith)).trans_lt hM1⟩
  obtain ⟨M,hM1,hMa⟩ := hM
  have hM0 : 0 < M := by linarith
  let g : X → ℝ := fun x => clip M (f x).toReal
  have hg : Measurable g := (continuous_clip M).measurable.comp hfm
  let ℱ : Filtration ℕ mX := ⟨_,hmono,fun m => (hr m).comap_le⟩
  let μ := P + Q
  have hgi : Integrable g μ := by
    refine (integrable_const M).mono' hg.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (clip_pos hM0 _).2.le]
    exact clip_le hM1 _
  have hlim := hgi.tendsto_ae_condExp (ℱ := ℱ) (by
    have : (⨆ n, ℱ n) = mX := hsup
    rw [this]
    exact hg.stronglyMeasurable)
  -- factor the conditional expectations
  have hfac : ∀ m, ∃ G : Y m → ℝ, Measurable G ∧ (μ[g | ℱ m]) = G ∘ r m := by
    intro m
    have h : StronglyMeasurable[ℱ m] (μ[g | ℱ m]) := stronglyMeasurable_condExp
    have h' : Measurable[MeasurableSpace.comap (r m) inferInstance] (μ[g | ℱ m]) := h.measurable
    exact h'.exists_eq_measurable_comp
  choose G hG hGe using hfac
  have hPos : ∀ m, Pos fun y => ENNReal.ofReal (clip M (G m y)) := by
    intro m
    refine ⟨((continuous_clip M).measurable.comp (hG m)).ennreal_ofReal, fun y => ⟨?_,ENNReal.ofReal_ne_top⟩⟩
    simpa using (clip_pos hM0 (G m y)).2
  have hval : ∀ m, aff (P.map (r m)) (Q.map (r m)) ≤
      (∫⁻ x, ENNReal.ofReal (clip M ((μ[g | ℱ m]) x)) ∂P +
        ∫⁻ x, ENNReal.ofReal ((clip M ((μ[g | ℱ m]) x))⁻¹) ∂Q)/2 := by
    intro m
    refine (aff_le (hPos m)).trans (le_of_eq ?_)
    rw [lintegral_map (hPos m).1 (hr m), lintegral_map (hPos m).inv.1 (hr m)]
    rw [hGe m]
    congr 2
    refine lintegral_congr fun x => ?_
    rw [Function.comp_apply, ENNReal.ofReal_inv_of_pos (clip_pos hM0 _).2]
  have hcm : ∀ m, Measurable (μ[g | ℱ m]) := fun m => by rw [hGe m]; exact (hG m).comp (hr m)
  have hPl : ∀ᵐ x ∂P, Tendsto (fun m => (μ[g | ℱ m]) x) atTop (𝓝 (g x)) :=
    (Measure.AbsolutelyContinuous.rfl.add_right Q : P ≪ P + Q).ae_le hlim
  have hQl : ∀ᵐ x ∂Q, Tendsto (fun m => (μ[g | ℱ m]) x) atTop (𝓝 (g x)) := by
    have : Q ≪ P + Q := by rw [add_comm]; exact Measure.AbsolutelyContinuous.rfl.add_right P
    exact this.ae_le hlim
  have hgg : ∀ x, clip M (g x) = g x := fun x => clip_self (clip_pos hM0 _).1 (clip_le hM1 _)
  have l1 : Tendsto (fun m => ∫⁻ x, ENNReal.ofReal (clip M ((μ[g | ℱ m]) x)) ∂P) atTop
      (𝓝 (∫⁻ x, ENNReal.ofReal (g x) ∂P)) := by
    refine tendsto_lintegral_of_dominated_convergence (fun _ => ENNReal.ofReal M)
      (fun m => ((continuous_clip M).measurable.comp (hcm m)).ennreal_ofReal)
      (fun m => ae_of_all _ fun x => ENNReal.ofReal_le_ofReal (clip_le hM1 _)) (by simp) ?_
    filter_upwards [hPl] with x hx
    have := ((continuous_clip M).tendsto _).comp hx
    rw [hgg] at this
    exact ENNReal.tendsto_ofReal this
  have l2 : Tendsto (fun m => ∫⁻ x, ENNReal.ofReal ((clip M ((μ[g | ℱ m]) x))⁻¹) ∂Q) atTop
      (𝓝 (∫⁻ x, ENNReal.ofReal ((g x)⁻¹) ∂Q)) := by
    refine tendsto_lintegral_of_dominated_convergence (fun _ => ENNReal.ofReal M)
      (fun m => ((continuous_clip M).measurable.comp (hcm m)).inv.ennreal_ofReal)
      (fun m => ae_of_all _ fun x => ENNReal.ofReal_le_ofReal ?_) (by simp) ?_
    · have h := inv_anti₀ (inv_pos.2 hM0) (clip_pos hM0 ((μ[g | ℱ m]) x)).1
      rwa [inv_inv] at h
    · filter_upwards [hQl] with x hx
      have := ((continuous_clip M).tendsto _).comp hx
      rw [hgg] at this
      exact ENNReal.tendsto_ofReal (this.inv₀ (clip_pos hM0 _).2.ne')
  have l3 := ENNReal.Tendsto.div_const (l1.add l2) (b := 2) (Or.inr two_ne_zero)
  exact (l3.eventually (gt_mem_nhds hMa)).mono fun m h => (hval m).trans_lt h

end IGBlueprint.Lib.N11_1FinAff
