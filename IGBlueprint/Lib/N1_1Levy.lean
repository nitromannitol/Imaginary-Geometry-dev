import IGBlueprint.Lib.ContinuousLevy

/-!
# Node 1.1, step 4: from restart to the martingale form (IG.tex 298-314)

"Until zero, in the clock `ds = dt/X²`, `Y_s = log(X_t/x)` thus restarts by independent
stationary increments ... Thus on `[0, ∞)` we have `Y_s = σ B_s + m s` in law."

* `hasIndepIncrements_of_indep`: if every increment `Y t - Y s` (`s ≤ t`) is independent of a
  σ-algebra `𝓖 s` that contains the past `Y u`, `u ≤ s`, then `Y` has independent increments.
  This is the form in which the restart statement delivers the Markov property at the stops
  `t = T s`.
* `indep_of_restart`: the restart identity `P (B ∩ {Y t - Y s ∈ A}) = P B · P {Y (t - s) ∈ A}`
  for `B ∈ 𝓖 s` gives both the independence and the stationarity of the increment.
* `levy_martingales`: a continuous process from `0` with independent stationary increments has
  `Y - m s` and `(Y - m s)² - σ² s` as martingales for its natural filtration (the input of
  `martingale_sN_stopped` and `gap_of_sclock`), with `σ ≥ 0`.
* `levy_of_restart`: the two combined.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N1_1

open IGBlueprint.Lib.ContinuousLevy

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- **Independent increments from independence of the past.** -/
theorem hasIndepIncrements_of_indep [IsProbabilityMeasure P] {Y : ℝ≥0 → Ω → ℝ} (𝓖 : ℝ≥0 → MeasurableSpace Ω)
    (hY : ∀ u s, u ≤ s → Measurable[𝓖 s] (Y u))
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => Y t ω - Y s ω) inferInstance) (𝓖 s) P) :
    HasIndepIncrements Y P := by
  intro n t ht
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets
  revert hsets
  induction S using Finset.induction_on_max with
  | empty => intro _; simp
  | insert a S hlt ih =>
    intro hsets
    have haS : a ∉ S := fun h => lt_irrefl a (hlt a h)
    rw [Finset.prod_insert haS, Finset.set_biInter_insert,
      ← ih fun i hi => hsets i (Finset.mem_insert_of_mem hi)]
    have hB : MeasurableSet[𝓖 (t a.castSucc)]
        (⋂ i ∈ S, (fun ω => Y (t i.succ) ω - Y (t i.castSucc) ω) ⁻¹' sets i) := by
      refine Finset.measurableSet_biInter S fun i hi => ?_
      have hia : i.succ ≤ a.castSucc := by
        have := hlt i hi
        rw [Fin.le_def]
        simp only [Fin.val_succ, Fin.coe_castSucc]
        exact this
      have h1 : t i.succ ≤ t a.castSucc := ht hia
      have h2 : t i.castSucc ≤ t a.castSucc := ht ((Fin.castSucc_le_succ i).trans hia)
      exact ((hY _ _ h1).sub (hY _ _ h2)) (hsets i (Finset.mem_insert_of_mem hi))
    have hA : MeasurableSet[MeasurableSpace.comap
        (fun ω => Y (t a.succ) ω - Y (t a.castSucc) ω) inferInstance]
        ((fun ω => Y (t a.succ) ω - Y (t a.castSucc) ω) ⁻¹' sets a) :=
      ⟨sets a, hsets a (Finset.mem_insert_self a S), rfl⟩
    exact (Indep_iff _ _ P).1 (hind _ _ (ht (Fin.castSucc_le_succ a))) _ _ hA hB

/-- **The restart identity gives independence and stationarity of an increment.** -/
theorem indep_of_restart [IsProbabilityMeasure P] {Y : ℝ≥0 → Ω → ℝ} (hm : ∀ t, Measurable (Y t))
    (𝓖 : ℝ≥0 → MeasurableSpace Ω) {s t : ℝ≥0}
    (hR : ∀ B A, MeasurableSet[𝓖 s] B → MeasurableSet A →
      P (B ∩ (fun ω => Y t ω - Y s ω) ⁻¹' A) = P B * P (Y (t - s) ⁻¹' A)) :
    Indep (MeasurableSpace.comap (fun ω => Y t ω - Y s ω) inferInstance) (𝓖 s) P ∧
      P.map (fun ω => Y t ω - Y s ω) = P.map (Y (t - s)) := by
  have hlaw : ∀ A, MeasurableSet A →
      P ((fun ω => Y t ω - Y s ω) ⁻¹' A) = P (Y (t - s) ⁻¹' A) := fun A hA => by
    have := hR univ A MeasurableSet.univ hA
    rwa [univ_inter, measure_univ, one_mul] at this
  refine ⟨?_, ?_⟩
  · refine (Indep_iff _ _ P).2 ?_
    rintro _ B ⟨A, hA, rfl⟩ hB
    rw [inter_comm, hR B A hB hA, hlaw A hA, mul_comm]
  · ext A hA
    rw [Measure.map_apply (show Measurable fun ω => Y t ω - Y s ω from (hm t).sub (hm s)) hA, Measure.map_apply (hm _) hA, hlaw A hA]

/-- A process that vanishes almost surely at every time is a martingale. -/
theorem martingale_of_ae_zero {𝓕 : Filtration ℝ≥0 mΩ} {f : ℝ≥0 → Ω → ℝ}
    (ha : StronglyAdapted 𝓕 f) (hz : ∀ t, f t =ᵐ[P] 0) : Martingale f 𝓕 P := by
  refine ⟨ha, fun i j _ => ?_⟩
  refine (condExp_congr_ae (hz j)).trans ?_
  rw [condExp_zero]
  exact (hz i).symm

/-- **The martingale form of a continuous Lévy process.** -/
theorem levy_martingales [IsProbabilityMeasure P] {Y : ℝ≥0 → Ω → ℝ}
    (hm : ∀ t, Measurable (Y t)) (hc : ∀ ω, Continuous fun s => Y s ω) (h0 : ∀ ω, Y 0 ω = 0)
    (hind : HasIndepIncrements Y P)
    (hstat : ∀ s t : ℝ≥0, P.map (fun ω => Y (s + t) ω - Y s ω) = P.map (Y t)) :
    ∃ m σ : ℝ, 0 ≤ σ ∧ Martingale (fun s ω => Y s ω - m * s) (filt hm) P ∧
      Martingale (fun s ω => (Y s ω - m * s) ^ 2 - σ ^ 2 * s) (filt hm) P := by
  set m := ∫ ω, Y 1 ω ∂P with hmdef
  set g := var Y P 1 with hg
  have hg0 : 0 ≤ g := var_nonneg hm hind hc h0 hstat
  have hvl := var_linear hm hind hc h0 hstat
  have hYa : ∀ t, Measurable[filt hm t] (Y t) := fun t => (stronglyAdapted_filt hm t).measurable
  rcases hg0.eq_or_lt with hz | hpos
  · -- zero variance: `Y t = m t` almost surely
    have hae : ∀ t : ℝ≥0, (fun ω => Y t ω - m * t) =ᵐ[P] 0 := fun t => by
      have hvt : var Y P t = 0 := by rw [hvl t, ← hg, ← hz, mul_zero]
      have hI2 : Integrable (fun ω => (Y t ω - t * m) ^ 2) P :=
        (memLp_two_iff_integrable_sq ((hm t).sub_const _).aestronglyMeasurable).1
          ((memLp_two hm hind hc h0 t).sub (memLp_const _))
      have h := (integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg _) hI2).1 hvt
      filter_upwards [h] with ω hω
      have : (Y t ω - t * m) ^ 2 = 0 := hω
      have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
      simp only [Pi.zero_apply]
      linarith
    refine ⟨m, 0, le_rfl, martingale_of_ae_zero (fun t => ?_) hae,
      martingale_of_ae_zero (fun t => ?_) fun t => ?_⟩
    · exact ((hYa t).sub_const _).stronglyMeasurable
    · exact ((((hYa t).sub_const _).pow_const 2).sub_const _).stronglyMeasurable
    · filter_upwards [hae t] with ω hω
      simp only [Pi.zero_apply] at hω ⊢
      rw [hω]
      simp
  · -- positive variance: `Z = (Y - m t) / √g` and `Z² - t` are martingales
    set σ := Real.sqrt g
    have hσ : 0 < σ := Real.sqrt_pos.2 hpos
    let Z : ℝ≥0 → Ω → ℝ := fun t ω => (Y t ω - t * m) / σ
    have hincr : ∀ s u : ℝ≥0, ∀ ω, Z (s + u) ω - Z s ω = ((Y (s + u) ω - Y s ω) - u * m) / σ :=
      fun s u ω => by
        simp only [Z]
        push_cast
        ring
    have hsplit : ∀ s t : ℝ≥0, s ≤ t → ∃ u, t = s + u := fun s t hst =>
      ⟨t - s, (add_tsub_cancel_of_le hst).symm⟩
    have hZa : StronglyAdapted (filt hm) Z := fun t =>
      ((((stronglyAdapted_filt hm t).measurable.sub_const _).div_const _)).stronglyMeasurable
    have hZL : ∀ t, MemLp (Z t) 2 P := fun t => by
      have h := ((memLp_two hm hind hc h0 t).sub (memLp_const ((t : ℝ) * m))).const_mul σ⁻¹
      convert h using 1
      ext ω
      simp only [Z, Pi.sub_apply, div_eq_inv_mul]
    have hZind : ∀ s t, s ≤ t → Indep (MeasurableSpace.comap (fun ω => Z t ω - Z s ω)
        inferInstance) (filt hm s) P := by
      intro s t hst
      obtain ⟨u, rfl⟩ := hsplit s t hst
      refine indep_of_indep_of_le_left (indep_filt hm hind hc h0 hst) ?_
      have hφ : Measurable fun x : ℝ => (x - u * m) / σ := by fun_prop
      have := hφ.comp (comap_measurable (m := (inferInstance : MeasurableSpace ℝ))
        (fun ω => Y (s + u) ω - Y s ω))
      refine Measurable.comap_le ?_
      convert this using 1
      ext ω
      exact hincr s u ω
    have hZmean : ∀ s t, s ≤ t → ∫ ω, (Z t ω - Z s ω) ∂P = 0 := by
      intro s t hst
      obtain ⟨u, rfl⟩ := hsplit s t hst
      simp_rw [hincr]
      rw [integral_div, integral_incr hm hstat (fun x => x - u * m) (by fun_prop),
        integral_sub ((memLp_two hm hind hc h0 u).integrable one_le_two) (integrable_const _),
        mean_linear hm hind hc h0 hstat u]
      simp [hmdef]
    have hZvar : ∀ s t, s ≤ t → ∫ ω, (Z t ω - Z s ω) ^ 2 ∂P = t - s := by
      intro s t hst
      obtain ⟨u, rfl⟩ := hsplit s t hst
      simp_rw [hincr, div_pow]
      rw [integral_div, integral_incr hm hstat (fun x => (x - u * m) ^ 2) (by fun_prop),
        show ∫ ω, (Y u ω - u * m) ^ 2 ∂P = var Y P u from rfl, hvl u, ← hg, Real.sq_sqrt hg0,
        mul_div_assoc, div_self hpos.ne']
      push_cast
      ring
    obtain ⟨hM, hM2⟩ := martingale_of_incr hZa hZL hZind hZmean hZvar
    refine ⟨m, σ, hσ.le, ?_, ?_⟩
    · convert hM.smul σ using 1
      ext t ω
      simp only [Pi.smul_apply, smul_eq_mul, Z]
      field_simp
    · convert hM2.smul (σ ^ 2) using 1
      ext t ω
      simp only [Pi.smul_apply, smul_eq_mul, Z]
      field_simp

/-- **Restart to the martingale form.** If every increment `Y t - Y s` satisfies the restart
identity against a σ-algebra `𝓖 s` containing the past, then `Y - m s` and `(Y - m s)² - σ² s`
are martingales for the natural filtration of `Y`. -/
theorem levy_of_restart [IsProbabilityMeasure P] {Y : ℝ≥0 → Ω → ℝ}
    (hm : ∀ t, Measurable (Y t)) (hc : ∀ ω, Continuous fun s => Y s ω) (h0 : ∀ ω, Y 0 ω = 0)
    (𝓖 : ℝ≥0 → MeasurableSpace Ω) (hY : ∀ u s, u ≤ s → Measurable[𝓖 s] (Y u))
    (hR : ∀ s t, s ≤ t → ∀ B A, MeasurableSet[𝓖 s] B → MeasurableSet A →
      P (B ∩ (fun ω => Y t ω - Y s ω) ⁻¹' A) = P B * P (Y (t - s) ⁻¹' A)) :
    ∃ m σ : ℝ, 0 ≤ σ ∧ Martingale (fun s ω => Y s ω - m * s) (filt hm) P ∧
      Martingale (fun s ω => (Y s ω - m * s) ^ 2 - σ ^ 2 * s) (filt hm) P := by
  have hI := fun s t (hst : s ≤ t) => indep_of_restart hm 𝓖 (hR s t hst)
  refine levy_martingales hm hc h0
    (hasIndepIncrements_of_indep 𝓖 hY fun s t hst => (hI s t hst).1) fun s t => ?_
  rw [(hI s (s + t) le_self_add).2, add_tsub_cancel_left]

end IGBlueprint.Lib.N1_1
