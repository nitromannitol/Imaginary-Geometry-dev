import IGBlueprint.Lib.N4_1AmbientSamplingUsual
import IGBlueprint.Lib.N2_2Adapt
import QuantumZipper.Proofs.Thm11.AddendumMartPath

/-! The image driver stopped at the original past time is measurable in
that past. Its finite forward Poisson read agrees also at the endpoint
of the available continuous driver. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology QuantumZipper InteractingSLE InteractingSLE.Ito.GenCont
open scoped NNReal ENNReal Classical
namespace IGBlueprint.Lib.N4_1
open N2_2Green N2_2Adapt

theorem ambient_pk_closed_congr {W V : ℝ → ℝ} (hW : Continuous W) (hV : Continuous V)
    {z : ℂ} (hz : z ∈ H) {t T : ℝ} (ht : 0 ≤ t) (htT : t ≤ T)
    (he : EqOn W V (Icc 0 T)) :
    pk W t z = pk V t z := by
  have he' : EqOn W V (Icc 0 t) := he.mono (Icc_subset_Icc_right htT)
  have hiff : ENNReal.ofReal t < swallowTime W z ↔ ENNReal.ofReal t < swallowTime V z := by
    constructor
    · intro h
      obtain ⟨u,hu⟩ := Ito.exists_isForwardSol_of_mem ht (mem_compl_hull hz h)
      have hv : IsForwardSol V z t u := by
        refine ⟨hu.1,fun s hs => ⟨(hu.2 s hs).1,?_⟩⟩
        rw [← he' hs]
        exact (hu.2 s hs).2
      exact Thm11Asm.ofReal_lt_swallowTime_of_sol hV hz ht ⟨u,hv⟩
    · intro h
      obtain ⟨u,hu⟩ := Ito.exists_isForwardSol_of_mem ht (mem_compl_hull hz h)
      have hv : IsForwardSol W z t u := by
        refine ⟨hu.1,fun s hs => ⟨(hu.2 s hs).1,?_⟩⟩
        rw [he' hs]
        exact (hu.2 s hs).2
      exact Thm11Asm.ofReal_lt_swallowTime_of_sol hW hz ht ⟨u,hv⟩
  by_cases h : ENNReal.ofReal t < swallowTime W z
  · rw [pk_eq_of_lt h,pk_eq_of_lt (hiff.1 h),
      Ito.fwdMap_congr_of_eqOn_of_le he htT]
  · rw [pk_eq_zero_of_le (le_of_not_gt h),pk_eq_zero_of_le (le_of_not_gt fun hv => h (hiff.2 hv))]

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {F : Filtration ℝ≥0 mΩ}
  {a s : ℝ≥0 → Ω → ℝ≥0} {V W : ℝ≥0 → Ω → ℝ}

theorem ambient_clamped_image_driver_measurable
    (ha : ∀ u, IsStoppingTime F (fun ω => (a u ω : WithTop ℝ≥0)))
    (hs : ∀ ω, Monotone (s · ω))
    (hInv : ∀ u ω, s (a u ω) ω = u)
    (hV : StronglyAdapted F V) (hVc : ∀ ω, Continuous (V · ω))
    (hread : ∀ t ω, V t ω = W (s t ω) ω) (t u : ℝ≥0) :
    Measurable[F t] (fun ω => W (min u (s t ω)) ω) := by
  have hst := (ha u).min_const t
  have hm := (stronglyMeasurable_stoppedValue
    (hV.isStronglyProgressive_of_rightContinuous (fun ω => (hVc ω).isRightContinuous))
    (fun ω => (hVc ω).isRightContinuous) hst).mono
      (hst.measurableSpace_le_of_le_const (fun ω => min_le_right _ _))
  have he : (fun ω => W (min u (s t ω)) ω) =
      stoppedValue V (fun ω => min (a u ω : WithTop ℝ≥0) (t:WithTop ℝ≥0)) := by
    funext ω
    change W (min u (s t ω)) ω = V (min (a u ω) t) ω
    rw [hread, (hs ω).map_min, hInv]
  rw [he]
  exact hm.measurable

theorem ambient_pk_image_past_slab
    (ha : ∀ u, IsStoppingTime F (fun ω => (a u ω : WithTop ℝ≥0)))
    (hs : ∀ ω, Monotone (s · ω))
    (hInv : ∀ u ω, s (a u ω) ω = u)
    (hV : StronglyAdapted F V) (hVc : ∀ ω, Continuous (V · ω))
    (hWc : ∀ ω, Continuous (W · ω))
    (hread : ∀ t ω, V t ω = W (s t ω) ω)
    (hsm : ∀ t, Measurable[F t] (s t)) (hsc : ∀ ω, Continuous (s · ω))
    (t : ℝ≥0) :
    @Measurable (ℝ × (ℂ × Ω)) ℝ ((borel ℝ).prod ((borel ℂ).prod (F t))) _
      (fun p => if p.2.1 ∈ H then
        pk (Ito.rpath (W · p.2.2)) (s (min p.1.toNNReal t) p.2.2 : ℝ) p.2.1 else 0) := by
  let Wt (u : ℝ≥0) (ω : Ω) := W (min u (s t ω)) ω
  have hWt : ∀ u, Measurable[F t] (Wt u) := fun u =>
    ambient_clamped_image_driver_measurable ha hs hInv hV hVc hread t u
  have hWtc (ω : Ω) : Continuous (Wt · ω) := (hWc ω).comp (continuous_id.min continuous_const)
  have hsm' (u : ℝ) : Measurable[F t] (fun ω => s (min u.toNNReal t) ω) :=
    (hsm _).mono (F.mono (min_le_right _ _)) le_rfl
  letI mt : MeasurableSpace Ω := F t
  let 𝓖 := Filtration.const ℝ≥0 mt le_rfl
  have hWa : AdaptedBefore 𝓖 (fun _ => ⊤) Wt := by
    intro u S hS
    change @MeasurableSet Ω (F t) {ω | (u:ℝ≥0∞) < ⊤ ∧ Wt u ω ∈ S}
    have he : {ω | (u:ℝ≥0∞) < ⊤ ∧ Wt u ω ∈ S} = Wt u ⁻¹' S := by
      ext ω
      simp only [mem_setOf_eq,ENNReal.coe_lt_top,true_and,mem_preimage]
    rw [he]
    exact hWt u hS
  have hGc : ∀ ω∈(univ:Set Ω), ContinuousOn (Wt · ω) {u | (u:ℝ≥0∞) < ⊤} :=
    fun ω _ => (hWtc ω).continuousOn
  have hpk : Measurable (fun p : ℝ × (ℂ × Ω) => pkW Wt (fun _ => ⊤) univ p.1 p.2) := by
    apply measurable_uncurry_of_rightCont
    · intro u
      exact measurable_pkW_le hGc hWa MeasurableSet.univ (Real.le_coe_toNNReal u)
    · exact fun p u => rightCont_pkW hGc p u
  have hSjoint : Measurable (fun p : ℝ × Ω => (s (min p.1.toNNReal t) p.2:ℝ)) :=
    measurable_uncurry_of_continuous_of_measurable
      (fun ω => NNReal.continuous_coe.comp ((hsc ω).comp (continuous_real_toNNReal.min continuous_const)))
      (fun u => NNReal.continuous_coe.measurable.comp (hsm' u))
  have hcomp : Measurable (fun p : ℝ × (ℂ × Ω) =>
      pkW Wt (fun _ => ⊤) univ (s (min p.1.toNNReal t) p.2.2) p.2) :=
    hpk.comp ((hSjoint.comp (measurable_fst.prodMk measurable_snd.snd)).prodMk measurable_snd)
  have heq : (fun p : ℝ × (ℂ × Ω) => if p.2.1 ∈ H then
      pk (Ito.rpath (W · p.2.2)) (s (min p.1.toNNReal t) p.2.2 : ℝ) p.2.1 else 0) =
      fun p => pkW Wt (fun _ => ⊤) univ (s (min p.1.toNNReal t) p.2.2) p.2 := by
    funext p
    let u := s (min p.1.toNNReal t) p.2.2
    have hu : u ≤ s t p.2.2 := hs _ (min_le_right _ _)
    have he : EqOn (Ito.rpath (W · p.2.2)) (Ito.rpath (Wt · p.2.2)) (Icc 0 (s t p.2.2 : ℝ)) := by
      intro r hr
      change W r.toNNReal p.2.2 = W (min r.toNNReal (s t p.2.2)) p.2.2
      rw [min_eq_left (Real.toNNReal_le_iff_le_coe.2 hr.2)]
    change (if p.2.1∈H then pk (Ito.rpath (W · p.2.2)) u p.2.1 else 0) =
      pkW Wt (fun _ => ⊤) univ u p.2
    simp only [pkW,mem_univ,true_and,ENNReal.ofReal_lt_top,max_eq_left u.coe_nonneg]
    by_cases hz : p.2.1 ∈ H
    · rw [if_pos hz,if_pos hz]
      exact ambient_pk_closed_congr ((hWc _).comp continuous_real_toNNReal)
        ((hWtc _).comp continuous_real_toNNReal) hz u.coe_nonneg (NNReal.coe_le_coe.2 hu) he
    · rw [if_neg hz,if_neg hz]
  rw [heq]
  exact hcomp

end IGBlueprint.Lib.N4_1
