import IGBlueprint.Lib.N4_1AmbientEvolutionCoeff
import IGBlueprint.Lib.N4_1AmbientClockSigma

/-! Joint spatial and time reads of stopped point Poisson factors. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory QuantumZipper InteractingSLE
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1
open N2_2Green N2_2Adapt
variable {Ω : Type} {mΩ : MeasurableSpace Ω} {F : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞} {σ : Ω → ℝ≥0} {G : Set Ω}

theorem ambient_protected_coeff_spatial_slab (hW : AdaptedBefore F ζ W)
    (hGc : ∀ ω∈G, ContinuousOn (W · ω) {t | (t:ℝ≥0∞)<ζ ω})
    (hGm : MeasurableSet[F 0] G) (hσ : IsStoppingTime F (fun ω => (σ ω:WithTop ℝ≥0)))
    (t : ℝ≥0) :
    @Measurable (ℝ × (ℂ × Ω)) ℝ ((borel ℝ).prod ((borel ℂ).prod (F t))) _
      (fun p => ambientProtectedCoeff W ζ σ G p.2.1 p.2.2 (min p.1 (t:ℝ))) := by
  refine @measurable_uncurry_of_rightCont (ℂ × Ω) ((borel ℂ).prod (F t))
    (fun u p => ambientProtectedCoeff W ζ σ G p.1 p.2 (min u (t:ℝ))) (fun u => ?_) (fun p u => ?_)
  · let s := min u (t:ℝ)
    have hs : s≤(t:ℝ) := min_le_right _ _
    letI : MeasurableSpace Ω := F t
    have hpk := measurable_pkW_le hGc hW hGm hs
    have hst : s.toNNReal≤t := Real.toNNReal_le_iff_le_coe.2 hs
    have hcut : MeasurableSet[F t] {ω | ENNReal.ofReal s<(σ ω:ℝ≥0∞)} := by
      have hm := hσ.measurableSet_gt s.toNNReal
      have he : {ω | ENNReal.ofReal s<(σ ω:ℝ≥0∞)} =
        {ω | (s.toNNReal:WithTop ℝ≥0)<(σ ω:WithTop ℝ≥0)} := by
        ext ω
        simp only [mem_setOf_eq,WithTop.coe_lt_coe,ENNReal.ofReal,ENNReal.coe_lt_coe]
      rw [he]
      exact F.mono hst _ hm
    exact Measurable.ite ((((F.mono (zero_le : (0:ℝ≥0)≤t)) _ hGm).inter hcut).preimage measurable_snd) hpk measurable_const
  · have hrc := ambient_protected_coeff_rightCont (σ:=σ) hGc p.1 p.2
    rcases lt_or_ge u (t:ℝ) with hu | hu
    · have hev : ∀ᶠ v in 𝓝[Ici u] u, v < (t:ℝ) :=
        nhdsWithin_le_nhds (eventually_lt_nhds hu)
      exact (hrc u).congr_of_eventuallyEq
        (hev.mono fun v hv => by simp only [min_eq_left hv.le]) (by simp only [min_eq_left hu.le])
    · exact (continuousWithinAt_const (b := ambientProtectedCoeff W ζ σ G p.1 p.2 (t:ℝ))).congr
        (fun v hv => by simp only [min_eq_right (hu.trans hv)]) (by simp only [min_eq_right hu])

theorem ambient_protected_coeff_joint (hW : AdaptedBefore F ζ W)
    (hGc : ∀ ω∈G, ContinuousOn (W · ω) {t | (t:ℝ≥0∞)<ζ ω})
    (hGm : MeasurableSet[F 0] G) (hσ : IsStoppingTime F (fun ω => (σ ω:WithTop ℝ≥0))) :
    Measurable (fun p : ℝ × (ℂ × Ω) => ambientProtectedCoeff W ζ σ G p.2.1 p.2.2 p.1) := by
  refine measurable_uncurry_of_rightCont (f:=fun u (p : ℂ × Ω) => ambientProtectedCoeff W ζ σ G p.1 p.2 u) (fun u => ?_) (fun p u => ambient_protected_coeff_rightCont (σ:=σ) hGc p.1 p.2 u)
  let t := u.toNNReal
  have hm := @Measurable.comp _ _ _ ((borel ℂ).prod (F t)) ((borel ℝ).prod ((borel ℂ).prod (F t))) _
    _ (fun p => (u,p)) (ambient_protected_coeff_spatial_slab hW hGc hGm hσ t)
    (measurable_const.prodMk measurable_id)
  have he : min u (t:ℝ)=u := min_eq_left (Real.le_coe_toNNReal u)
  have hm' := hm.mono (sup_le_sup le_rfl (MeasurableSpace.comap_mono (F.le t))) le_rfl
  simpa only [Function.comp_def,he] using hm'

end IGBlueprint.Lib.N4_1
