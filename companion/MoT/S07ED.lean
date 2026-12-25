import MoT.S07EA
import MoT.S07N4E

/-!
# 7.5, part D: the recurrent reverse driver exists

From a Bessel path `Y` of coefficient `w/k` from zero, driven by `-B`, the gap is `Z = γ Y`, the force point `V = -2 ∫ 1/Z`, the driver
`U = V - Z` (`S07N4.mkV`, `S07N4.mkU` with `z₀ = 0` on the right side). The local time is that of 4.B3a, the time `T` that of `Pf.S02_B6b.localTime_stop`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real
open InteractingSLE.Bessel MoT.S07N4

namespace MoT.S07E

section Path

variable {γ w : ℝ} {b Y : ℝ≥0 → ℝ}

theorem mk_gap' (t : ℝ≥0) : mkV γ 0 .right Y t - mkU γ 0 .right Y t = γ * Y t := by
  rw [mk_gap]; simp [Side.sign]

theorem mk_marked (h : IsBesselPath (w / γ ^ 2) 0 b Y) (hγ : 0 < γ) (N : ℝ≥0) :
    S07A.RevMarked (fun t => mkU γ 0 .right Y t.toNNReal) (fun t => mkV γ 0 .right Y t.toNNReal) 0 N := by
  have hN : (0 : ℝ) ≤ N := N.coe_nonneg
  have hV : ContinuousOn (fun t : ℝ => mkV γ 0 .right Y t.toNNReal) (Icc 0 N) := by
    have h1 := intervalIntegral.continuousOn_primitive_interval' (h.2.2.2.1 N) (a := 0) left_mem_uIcc
    rw [uIcc_of_le hN] at h1
    refine ((continuousOn_const (c := Side.right.sign * (0 : ℝ))).sub (h1.const_mul (2 * (Side.right.sign / γ)))).congr fun t ht => ?_
    simp only [mkV, Real.coe_toNNReal t ht.1]; rfl
  refine ⟨hN, hV.sub (h.continuous_real.continuousOn.const_mul _), hV, Or.inl fun r _ => ?_, ?_, ?_, fun r hr => ?_⟩
  · rw [mk_gap']; exact mul_nonneg hγ.le (h.2.1 _)
  · refine measure_mono_null (fun r hr => ?_) h.2.2.1
    obtain ⟨h1, h2⟩ := hr
    rw [mk_gap'] at h2
    exact ⟨h1.1, (mul_eq_zero.1 h2).resolve_left hγ.ne'⟩
  · have h1 := (intervalIntegrable_iff_integrableOn_Icc_of_le hN).1 (h.2.2.2.1 N)
    refine (h1.const_mul γ⁻¹).congr (ae_of_all _ fun r => ?_)
    simp only [mk_gap', abs_mul, mul_inv, abs_of_pos hγ, abs_of_nonneg (h.2.1 r.toNNReal)]
  · have e := mk_int (γ := γ) (z₀ := 0) (s := .right) (Y := Y) r.toNNReal
    rw [Real.coe_toNNReal r hr.1] at e
    show mkV γ 0 .right Y r.toNNReal = mkV γ 0 .right Y (0 : ℝ).toNNReal - 2 * _
    rw [e]; simp only [mkV, Real.coe_toNNReal r hr.1]; simp; ring

theorem mk_start (h : IsBesselPath (w / γ ^ 2) 0 b Y) (hb : b 0 = 0) : mkU γ 0 .right Y 0 = 0 ∧ mkV γ 0 .right Y 0 = 0 := by
  have h0 : Y 0 = 0 := by simpa [hb] using h.2.2.2.2 0
  simp [mkU, mkV, h0]

theorem mk_drive (h : IsBesselPath (w / γ ^ 2) 0 b Y) (hγ : 0 < γ) (hb : b 0 = 0) (t : ℝ≥0) :
    mkU γ 0 .right Y t = mkU γ 0 .right Y 0 + γ * (-Side.right.sign * b t) -
      (w + 2) * ∫ x in (0 : ℝ)..t, (mkV γ 0 .right Y x.toNNReal - mkU γ 0 .right Y x.toNNReal)⁻¹ := by
  have e := h.2.2.2.2 t
  simp only [div_eq_mul_inv (w / γ ^ 2)] at e
  rw [intervalIntegral.integral_const_mul] at e
  have hg := hγ.ne'
  rw [mk_int, (mk_start h hb).1, mkU, mkV, e]
  simp only [Side.sign]
  generalize (∫ r in (0 : ℝ)..t, (Y r.toNNReal)⁻¹) = J
  field_simp
  ring

end Path

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

/-- On any space with a Brownian motion and a filtration with the null events the driver of case 2 exists. -/
theorem exists_block_of [IsProbabilityMeasure P] {γ w : ℝ} (hγ : 0 < γ) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) (u : ℝ≥0)
    {𝓕 : Filtration ℝ≥0 mΩ} {β : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal β P) (hF : Lev.IsIncrFilt 𝓕 β P) (hc : ∀ ω, Continuous (β · ω)) :
    ∃ (B U V : ℝ≥0 → Ω → ℝ) (ℓ : Ω → ℝ≥0 → ℝ≥0) (T : Ω → ℝ≥0), Sk07.Block γ w u P 𝓕 B U V ℓ T := by
  have hk : 0 < γ ^ 2 := by positivity
  have ha : w / γ ^ 2 ∈ Ioo (0 : ℝ) (1 / 2) := ⟨div_pos hw hk, by rw [div_lt_iff₀ hk]; linarith⟩
  obtain ⟨G, hGm, hG⟩ := exists_isBesselPath (P := P) (x := 0) 𝓕 hB.toIsPreBrownianReal hF.adapted hc ha.1 le_rfl
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 (hB.toIsPreBrownianReal.eval_zero_ae_eq_zero.and hG))
  have hNF : ∀ t, MeasurableSet[𝓕 t] N := fun t => 𝓕.mono (zero_le : (0 : ℝ≥0) ≤ t) _ (hF.null N hNm hN0)
  have hg : ∀ ω ∉ N, β 0 ω = 0 ∧ IsBesselPath (w / γ ^ 2) 0 (β · ω) (G · ω) := fun ω hω => by
    by_contra h; exact hω (hN h)
  let Y : ℝ≥0 → Ω → ℝ := fun t => Nᶜ.indicator (G t)
  have hY1 : ∀ ω ∉ N, (Y · ω) = (G · ω) := fun ω hω => funext fun t => indicator_of_mem (show ω ∈ Nᶜ from hω) _
  have hYm : ∀ t, Measurable[𝓕 t] (Y t) := fun t => (hGm t).indicator (hNF t).compl
  have hYc : ∀ ω, Continuous (Y · ω) := fun ω => by
    by_cases hω : ω ∈ N
    · have : (Y · ω) = fun _ => 0 := funext fun t => indicator_of_notMem (fun h : ω ∈ Nᶜ => h hω) _
      rw [this]; exact continuous_const
    · rw [hY1 ω hω]; exact (hg ω hω).2.1
  have hYb : ∀ ω ∉ N, IsBesselPath (w / γ ^ 2) 0 (β · ω) (Y · ω) := fun ω hω => by rw [hY1 ω hω]; exact (hg ω hω).2
  have hae : ∀ᵐ ω ∂P, ω ∉ N := measure_eq_zero_iff_ae_notMem.1 hN0
  obtain ⟨hreg, ℓ, hℓ⟩ := MoT.S04B3A.n4_B3a ha hB hF hYm (hae.mono hYb)
  obtain ⟨T, hT, hT'⟩ := Pf.S02_B6b.localTime_stop hreg (by linarith [ha.2]) (by linarith [ha.1]) hℓ u
  have hVm : ∀ t, Measurable[𝓕 t] fun ω => mkV γ 0 .right (Y · ω) t := fun t => by
    have := @measurable_primitive Ω (𝓕 t) Y t (fun r hr => (hYm r).mono (𝓕.mono hr) le_rfl) hYc
    exact (this.const_mul _).const_sub _
  have hz : ∀ ω, {t | mkV γ 0 .right (Y · ω) t = mkU γ 0 .right (Y · ω) t} = {t | Y t ω = 0} := fun ω => by
    ext t
    rw [mem_ofPred_eq, mem_ofPred_eq, ← sub_eq_zero, mk_gap', mul_eq_zero, or_iff_right hγ.ne']
  refine ⟨fun t ω => -Side.right.sign * β t ω, fun t ω => mkU γ 0 .right (Y · ω) t, fun t ω => mkV γ 0 .right (Y · ω) t, Lev.path ℓ, T,
    fun M => ⟨isBrownianReal_sign hB .right, isIncrFilt_sign hF _, fun t => (hVm t).sub ((hYm t).const_mul _), hVm, isStoppingTime_const 𝓕 M, ?_, ?_⟩,
    ?_, ?_, ?_, hT, hT'.mono fun ω h => h.1.trans h.2.1⟩
  · exact hae.mono fun ω hω => mk_marked (hYb ω hω) hγ M
  · exact hae.mono fun ω hω t _ => mk_drive (hYb ω hω) hγ (hg ω hω).1 t
  · exact hae.mono fun ω hω => mk_start (hYb ω hω) (hg ω hω).1
  · refine hae.mono fun ω hω t => sub_nonneg.1 ?_
    rw [mk_gap']; exact mul_nonneg hγ.le ((hYb ω hω).2.1 t)
  · filter_upwards [hℓ.clock, hℓ.gaps (by linarith [ha.1])] with ω h1 h2
    rw [hz]
    exact ⟨h1, h2⟩

/-- On a product the second coordinate is independent of the augmented filtration of a process of the first. -/
theorem indep_aug {Z Y : Type} [MeasurableSpace Z] [MeasurableSpace Y] {μ : Measure Z} [IsProbabilityMeasure μ] {ν : Measure Y}
    [IsProbabilityMeasure ν] {β : ℝ≥0 → Z → ℝ} (hm : ∀ t, Measurable (β t)) :
    Indep (MeasurableSpace.comap (Prod.snd : Z × Y → Y) inferInstance)
      (⨆ t, Lev.augFilt (fun t (ω : Z × Y) => β t ω.1) (μ.prod ν) t) (μ.prod ν) := by
  let 𝓖 := Lev.augFilt (fun _ : ℝ≥0 => (Prod.fst : Z × Y → Z)) (μ.prod ν)
  have hle : (⨆ t, Lev.augFilt (fun t (ω : Z × Y) => β t ω.1) (μ.prod ν) t) ≤ 𝓖 0 := by
    refine iSup_le fun t A hA => ?_
    obtain ⟨hA, C, hC, e⟩ := hA
    refine ⟨hA, C, ?_, e⟩
    have : (⨆ r : Iic t, MeasurableSpace.comap (fun ω : Z × Y => β r ω.1) inferInstance) ≤
        ⨆ _ : Iic (0 : ℝ≥0), MeasurableSpace.comap (Prod.fst : Z × Y → Z) inferInstance := by
      refine iSup_le fun r => le_iSup_of_le ⟨0, mem_Iic.2 le_rfl⟩ ?_
      rw [show (fun ω : Z × Y => β r ω.1) = β r ∘ Prod.fst from rfl, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (hm r).comap_le
    exact this C hC
  refine indep_of_indep_of_le_right ?_ hle
  have hi : Indep (MeasurableSpace.comap (Prod.snd : Z × Y → Y) inferInstance)
      (MeasurableSpace.comap (Prod.fst : Z × Y → Z) inferInstance) (μ.prod ν) :=
    ((IndepFun_iff_Indep _ _ _).1 (indepFun_prod (X := id) (Y := id) measurable_id measurable_id)).symm
  rw [Indep_iff] at hi ⊢
  rintro A C hA ⟨hC, D, hD, e⟩
  have e1 : (A ∩ C : Set _) =ᵐ[μ.prod ν] (A ∩ D : Set _) := Filter.EventuallyEqSet.inter (ae_eq_refl A) e
  rw [measure_congr e1, measure_congr e]
  refine hi A D hA ?_
  have : (⨆ _ : Iic (0 : ℝ≥0), MeasurableSpace.comap (Prod.fst : Z × Y → Z) inferInstance) ≤
      MeasurableSpace.comap Prod.fst inferInstance := iSup_le fun _ => le_rfl
  exact this D hD

/-- **7.5, existence.** -/
theorem exists_block_aux {γ w : ℝ} (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) {u : ℝ≥0} (_hu : 0 < u)
    {Y : Type} [MeasurableSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν] :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (𝓕 : Filtration ℝ≥0 mΩ) (B U V : ℝ≥0 → Ω → ℝ)
      (ℓ : Ω → ℝ≥0 → ℝ≥0) (T : Ω → ℝ≥0) (y : Ω → Y), IsProbabilityMeasure P ∧ Sk07.Block γ w u P 𝓕 B U V ℓ T ∧
        HasLawOn P y ν ∧ Indep (MeasurableSpace.comap y inferInstance) (⨆ t, 𝓕 t) P := by
  have hm : ∀ t, Measurable (coord t) := fun t => S04L2.measurable_evalP t
  have hP : MeasurePreserving Prod.fst (wiener.prod ν) wiener := measurePreserving_fst
  have hB' : IsBrownianReal (fun t (ω : HalfPath × Y) => coord t ω.1) (wiener.prod ν) :=
    { hasLaw := fun I => (S04B1.isPreBrownianReal_coord.hasLaw I).comp hP.hasLaw
      cont := ae_of_all _ fun ω => ω.1.continuous }
  obtain ⟨B, U, V, ℓ, T, h⟩ := exists_block_of hγ.1 hw hw' u hB'
    (isIncrFilt_aug hB'.toIsPreBrownianReal fun t => (hm t).comp measurable_fst) fun ω => ω.1.continuous
  exact ⟨_, _, wiener.prod ν, _, B, U, V, ℓ, T, Prod.snd, inferInstance, h, ⟨measurable_snd.aemeasurable, measurePreserving_snd.map_eq⟩,
    indep_aug hm⟩

end MoT.S07E
