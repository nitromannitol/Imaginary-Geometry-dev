import MoT.S07N4G
import MoT.S04B1
import MoT.LevTests

/-!
# 7.4, part H: the killed reverse driver exists

On a space with a Brownian motion, a filtration with the null events, and killed Bessel paths, the driver of case 1 exists
(`exists_driver`). Such paths are those of 4.B1 (`S04B1.bessel_clock`) for a drift `d < 0` (`exists_kill`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real

namespace MoT.S07N4

/-- Brownian motion on Wiener space (squared) with a killed Bessel path of any coefficient `a < 1/2`. -/
theorem exists_kill {a u : ℝ} (ha : a < 1 / 2) (hu : 0 < u) :
    ∃ β : ℝ≥0 → HalfPath × HalfPath → ℝ, IsPreBrownianReal β (wiener.prod wiener) ∧ (∀ p, Continuous (β · p)) ∧
      (∀ t, Measurable (β t)) ∧ ∀ᵐ p ∂wiener.prod wiener, ∃ Y ζ, Kill a u (β · p) Y ζ := by
  have hd : (2 * a - 1) / 4 < 0 := by linarith
  have hc : S04B1.coef 1 1 ((2 * a - 1) / 4) = a := by unfold S04B1.coef S04B1.dim; ring
  have hx : Real.exp (1 / 2 * (2 * Real.log u)) = u := by
    rw [show 1 / 2 * (2 * Real.log u) = Real.log u by ring, Real.exp_log hu]
  obtain ⟨β, h1, h2, h3, h4⟩ := S04B1.bessel_clock (P := wiener) S04B1.isPreBrownianReal_coord (fun w => w.continuous)
    (fun t => S04L2.measurable_evalP t) one_pos one_pos ((2 * a - 1) / 4) (2 * Real.log u)
  refine ⟨β, h1, h2, h3, h4.mono fun p hp => ?_⟩
  obtain ⟨-, k1, -, k3, k4, k5, k6⟩ := hp.2 hd _ rfl _ rfl
  rw [hc, hx] at k6
  set ζ := ∫ y in Ici 0, S04B1.speed 1 1 (S04B1.driftPath 1 ((2 * a - 1) / 4) (2 * Real.log u) (p.1 ·)) y
  have hζ : ((ζ.toNNReal : ℝ≥0) : ℝ) = ζ := Real.coe_toNNReal _ k1.le
  exact ⟨_, ζ.toNNReal, k3, Real.toNNReal_pos.2 k1, fun s hs => k4 s (by rw [← hζ]; exact hs), fun s hs => k5 s (by rw [← hζ]; exact hs),
    (k6 _ hζ.le).1, fun s hs => (k6 s (by rw [← hζ]; exact hs)).2⟩

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

theorem isIncrFilt_sign {𝓕 : Filtration ℝ≥0 mΩ} {β : ℝ≥0 → Ω → ℝ} (h : Lev.IsIncrFilt 𝓕 β P) (c : ℝ) :
    Lev.IsIncrFilt 𝓕 (fun t ω => c * β t ω) P where
  adapted t := (h.adapted t).const_mul c
  indep t := by
    refine indep_of_indep_of_le_right (h.indep t) ?_
    have e : (fun ω (r : ℝ≥0) => c * β (t + r) ω - c * β t ω) =
        (fun (f : ℝ≥0 → ℝ) r => c * f r) ∘ fun ω (r : ℝ≥0) => β (t + r) ω - β t ω := by
      funext ω r; simp only [Function.comp_apply]; ring
    rw [e, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_pi_iff.2 fun r => (measurable_pi_apply r).const_mul c).comap_le
  null := h.null

theorem exists_driver {γ w z₀ : ℝ} (hγ : 0 < γ) (s : Side) {𝓕 : Filtration ℝ≥0 mΩ} {β : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal β P) (hF : Lev.IsIncrFilt 𝓕 β P) (hc : ∀ ω, Continuous (β · ω))
    (hk : ∀ᵐ ω ∂P, ∃ Y ζ, Kill (1 - w / γ ^ 2) (z₀ / γ) (β · ω) Y ζ) :
    ∃ (B U V : ℝ≥0 → Ω → ℝ) (T : Ω → ℝ≥0), Sk07.Killed γ w s z₀ P 𝓕 B U V T := by
  classical
  obtain ⟨G, hGm, hG⟩ := exists_adapted (1 - w / γ ^ 2) (z₀ / γ) 𝓕 hF.adapted hc
  have hall : ∀ᵐ ω ∂P, β 0 ω = 0 ∧ ∃ ζ, Kill (1 - w / γ ^ 2) (z₀ / γ) (β · ω) (G · ω) ζ := by
    filter_upwards [hB.toIsPreBrownianReal.eval_zero_ae_eq_zero, hk] with ω h0 h1
    obtain ⟨Y, ζ, h⟩ := h1
    have e : (G · ω) = Y := funext fun t => hG ω Y ζ h t
    exact ⟨h0, ζ, by rw [e]; exact h⟩
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hall)
  have hNF : ∀ t, MeasurableSet[𝓕 t] N := fun t => 𝓕.mono (zero_le : (0 : ℝ≥0) ≤ t) _ (hF.null N hNm hN0)
  have hg : ∀ ω ∉ N, β 0 ω = 0 ∧ ∃ ζ, Kill (1 - w / γ ^ 2) (z₀ / γ) (β · ω) (G · ω) ζ := fun ω hω => by
    by_contra h; exact hω (hN h)
  let Y : ℝ≥0 → Ω → ℝ := fun t => Nᶜ.indicator (G t)
  have hY1 : ∀ ω ∉ N, (Y · ω) = (G · ω) := fun ω hω => funext fun t => indicator_of_mem (show ω ∈ Nᶜ from hω) _
  have hYm : ∀ t, Measurable[𝓕 t] (Y t) := fun t => (hGm t).indicator (hNF t).compl
  have hYc : ∀ ω, Continuous (Y · ω) := fun ω => by
    by_cases hω : ω ∈ N
    · have : (Y · ω) = fun _ => 0 := funext fun t => indicator_of_notMem (fun h : ω ∈ Nᶜ => h hω) _
      rw [this]; exact continuous_const
    · rw [hY1 ω hω]; exact (hg ω hω).2.choose_spec.cont
  let T : Ω → ℝ≥0 := fun ω => if h : ω ∉ N then (hg ω h).2.choose else 0
  have hT : ∀ ω ∉ N, Kill (1 - w / γ ^ 2) (z₀ / γ) (β · ω) (Y · ω) (T ω) := fun ω hω => by
    rw [hY1 ω hω]
    have : T ω = (hg ω hω).2.choose := dite_eq_left hω
    rw [this]; exact (hg ω hω).2.choose_spec
  have hstop : IsStoppingTime 𝓕 fun ω => (T ω : WithTop ℝ≥0) := fun t => by
    have e : {ω | (T ω : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0)} = N ∪ (Nᶜ ∩ Y t ⁻¹' {0}) := by
      ext ω
      simp only [mem_ofPred_eq, WithTop.coe_le_coe, mem_union, mem_inter_iff, mem_compl_iff, mem_preimage, mem_singleton_iff]
      by_cases hω : ω ∈ N
      · have : T ω = 0 := dite_eq_right (not_not.2 hω)
        simp [hω, this]
      · simp only [hω, false_or, not_false_eq_true, true_and]
        refine ⟨(hT ω hω).after t, fun h => ?_⟩
        by_contra hlt
        exact ((hT ω hω).pos t (not_le.1 hlt)).ne' h
    rw [e]
    exact (hNF t).union ((hNF t).compl.inter (hYm t (measurableSet_singleton 0)))
  have hVm : ∀ t, Measurable[𝓕 t] fun ω => mkV γ z₀ s (Y · ω) t := fun t => by
    have := @measurable_primitive Ω (𝓕 t) Y t (fun r hr => (hYm r).mono (𝓕.mono hr) le_rfl) hYc
    exact (this.const_mul _).const_sub _
  have hae : ∀ᵐ ω ∂P, ω ∉ N := measure_eq_zero_iff_ae_notMem.1 hN0
  refine ⟨fun t ω => -s.sign * β t ω, fun t ω => mkU γ z₀ s (Y · ω) t, fun t ω => mkV γ z₀ s (Y · ω) t, T, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, isIncrFilt_sign hF _, fun t => (hVm t).sub ((hYm t).const_mul _), hVm, hstop, ?_, ?_⟩
    · cases s
      · simpa [Side.sign] using hB
      · convert hB.neg using 3; simp [Side.sign]
    · exact hae.mono fun ω hω => (hT ω hω).marked hγ
    · exact hae.mono fun ω hω t ht => (hT ω hω).drive hγ (hg ω hω).1 ht
  · exact hae.mono fun ω hω => (hT ω hω).startU hγ (hg ω hω).1
  · exact ae_of_all _ fun ω => by simp [mkV]
  · refine hae.mono fun ω hω => ⟨?_, fun t ht h => ?_⟩
    · have := mk_gap (γ := γ) (z₀ := z₀) (s := s) (Y := (Y · ω)) (T ω)
      rw [(hT ω hω).after _ le_rfl, mul_zero] at this
      exact sub_eq_zero.1 this
    · have h1 := mk_gap (γ := γ) (z₀ := z₀) (s := s) (Y := (Y · ω)) t
      have h2 : s.sign ≠ 0 := fun e => by have := sign_mul_self s; simp [e] at this
      exact mul_ne_zero (mul_ne_zero h2 hγ.ne') ((hT ω hω).pos t ht).ne' (h1.symm.trans (sub_eq_zero.2 h))

/-- The augmented filtration of a Brownian motion. -/
theorem isIncrFilt_aug [IsProbabilityMeasure P] {β : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal β P) (hm : ∀ t, Measurable (β t)) :
    Lev.IsIncrFilt (Lev.augFilt β P) β P := by
  refine Lev.isIncrFilt_augFilt hm fun t => ?_
  refine indep_of_indep_of_le_left (QuantumZipper.StrongMarkov.indep_shift_of_le_past hB
    (InteractingSLE.Bessel.natFilt_le_past hm) t) (iSup_le fun r => ?_)
  exact ((InteractingSLE.Bessel.natFilt_adapted hm r.1).mono ((InteractingSLE.Bessel.natFilt hm).mono r.2) le_rfl).comap_le

/-- **7.4, existence.** -/
theorem exists_killed_aux {γ w z₀ : ℝ} (hγ : γ ∈ Ioo 0 2) (hw : γ ^ 2 / 2 < w) (hz : 0 < z₀) (s : Side)
    {Y : Type} [MeasurableSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν] :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (𝓕 : Filtration ℝ≥0 mΩ) (B U V : ℝ≥0 → Ω → ℝ)
      (T : Ω → ℝ≥0) (y : Ω → Y), IsProbabilityMeasure P ∧ Sk07.Killed γ w s z₀ P 𝓕 B U V T ∧
        HasLawOn P y ν ∧ Indep (MeasurableSpace.comap y inferInstance) (⨆ t, 𝓕 t) P := by
  have hγ0 := hγ.1
  have hk0 : 0 < γ ^ 2 := by positivity
  have ha : 1 - w / γ ^ 2 < 1 / 2 := by
    have : 1 / 2 < w / γ ^ 2 := by rw [lt_div_iff₀ hk0]; linarith
    linarith
  obtain ⟨β, hB, hc, hm, hk⟩ := exists_kill ha (div_pos hz hγ0)
  let P : Measure ((HalfPath × HalfPath) × Y) := (wiener.prod wiener).prod ν
  have hP : MeasurePreserving Prod.fst P (wiener.prod wiener) := measurePreserving_fst
  let β' : ℝ≥0 → (HalfPath × HalfPath) × Y → ℝ := fun t ω => β t ω.1
  have hm' : ∀ t, Measurable (β' t) := fun t => (hm t).comp measurable_fst
  have hB' : IsBrownianReal β' P :=
    { hasLaw := fun I => (hB.hasLaw I).comp hP.hasLaw
      cont := ae_of_all _ fun ω => hc ω.1 }
  obtain ⟨B, U, V, T, h⟩ := exists_driver (w := w) (z₀ := z₀) hγ0 s hB' (isIncrFilt_aug hB'.toIsPreBrownianReal hm') (fun ω => hc ω.1)
    (hP.quasiMeasurePreserving.ae hk)
  refine ⟨_, _, P, _, B, U, V, T, Prod.snd, inferInstance, h, ⟨measurable_snd.aemeasurable, measurePreserving_snd.map_eq⟩, ?_⟩
  let 𝓖 := Lev.augFilt (fun _ : ℝ≥0 => (Prod.fst : (HalfPath × HalfPath) × Y → HalfPath × HalfPath)) P
  have hle : (⨆ t, Lev.augFilt β' P t) ≤ 𝓖 0 := by
    refine iSup_le fun t A hA => ?_
    obtain ⟨hA, C, hC, e⟩ := hA
    refine ⟨hA, C, ?_, e⟩
    have : (⨆ r : Iic t, MeasurableSpace.comap (β' r) inferInstance) ≤
        ⨆ _ : Iic (0 : ℝ≥0), MeasurableSpace.comap (Prod.fst : (HalfPath × HalfPath) × Y → HalfPath × HalfPath) inferInstance := by
      refine iSup_le fun r => le_iSup_of_le ⟨0, mem_Iic.2 le_rfl⟩ ?_
      rw [show β' r = β r ∘ Prod.fst from rfl, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (hm r).comap_le
    exact this C hC
  refine indep_of_indep_of_le_right ?_ hle
  have hi : Indep (MeasurableSpace.comap (Prod.snd : (HalfPath × HalfPath) × Y → Y) inferInstance)
      (MeasurableSpace.comap (Prod.fst : (HalfPath × HalfPath) × Y → HalfPath × HalfPath) inferInstance) P :=
    ((IndepFun_iff_Indep _ _ _).1 (indepFun_prod (X := id) (Y := id) measurable_id measurable_id)).symm
  rw [Indep_iff] at hi ⊢
  rintro A C hA ⟨hC, D, hD, e⟩
  have e1 : (A ∩ C : Set _) =ᵐ[P] (A ∩ D : Set _) := Filter.EventuallyEqSet.inter (ae_eq_refl A) e
  rw [measure_congr e1, measure_congr e]
  refine hi A D hA ?_
  have : (⨆ _ : Iic (0 : ℝ≥0), MeasurableSpace.comap (Prod.fst : (HalfPath × HalfPath) × Y → HalfPath × HalfPath) inferInstance) ≤
      MeasurableSpace.comap Prod.fst inferInstance := iSup_le fun _ => le_rfl
  exact this D hD

end MoT.S07N4
