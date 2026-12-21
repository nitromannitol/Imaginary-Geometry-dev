import IGBlueprint.Lib.N2_2Ito2
import Mathlib.MeasureTheory.Function.Floor
import IGBlueprint.Lib.N4_1SlabClock
import InteractingSLE.Spec.Zhan.TargetChangeProcessBrownianMart
import IGBlueprint.Lib.N4_1SlabAdapted

/-! Continuous observations available before a finite stopping time
also have adapted stopped values, including at the stopping time. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal
namespace IGBlueprint.Lib.N4_1
open N2_2Ito N2_2Avg

private def lowerGrid (n : ℕ) (v : ℝ≥0) : ℕ :=
  ⌊(v : ℝ) * ((n : ℝ) + 1)⌋₊

private theorem lowerGrid_le (n : ℕ) (v : ℝ≥0) : gridT n (lowerGrid n v) ≤ v := by
  rw [← NNReal.coe_le_coe,coe_gridT,grid,mesh,← div_eq_mul_inv,div_le_iff₀ (by positivity)]
  exact Nat.floor_le (by positivity)

private theorem lowerGrid_tendsto (v : ℝ≥0) :
    Tendsto (fun n => gridT n (lowerGrid n v)) atTop (𝓝 v) := by
  rw [← NNReal.tendsto_coe]
  have hmesh : Tendsto mesh atTop (𝓝 0) := by
    unfold mesh
    exact tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le
      (show Tendsto (fun n => (v : ℝ) - mesh n) atTop (𝓝 (v : ℝ)) by simpa using tendsto_const_nhds.sub hmesh)
      tendsto_const_nhds
  · intro n
    have h := Nat.lt_floor_add_one ((v : ℝ) * ((n : ℝ) + 1))
    have h' := mul_lt_mul_of_pos_right h (mesh_pos n)
    have he : (v : ℝ) * ((n : ℝ) + 1) * mesh n = v := by
      unfold mesh
      field_simp
    rw [he,add_mul] at h'
    dsimp [Function.comp_def]
    rw [grid,lowerGrid]
    linarith
  · exact fun n => NNReal.coe_le_coe.2 (lowerGrid_le n v)

private theorem measurable_indexed_read {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    {g : ℕ → Ω → E} {k : Ω → ℕ} (hg : ∀ i, Measurable (g i)) (hk : Measurable k) :
    Measurable (fun ω => g (k ω) ω) := by
  intro A hA
  have he : {ω | g (k ω) ω ∈ A} = ⋃ i : ℕ, {ω | k ω = i} ∩ (g i ⁻¹' A) := by
    ext ω
    simp only [mem_setOf_eq,mem_iUnion,mem_inter_iff,mem_preimage]
    exact ⟨fun h => ⟨k ω,rfl,h⟩,fun ⟨i,he,h⟩ => he.symm ▸ h⟩
  change MeasurableSet {ω | g (k ω) ω ∈ A}
  rw [he]
  exact MeasurableSet.iUnion fun i => ((measurableSet_singleton i).preimage hk).inter (hg i hA)

set_option maxHeartbeats 400000 in
theorem adapted_stopped_reads {Ω E : Type} {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    [NormedAddCommGroup E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {σ : Ω → ℝ≥0} (hσ : IsStoppingTime 𝓕 fun ω => (σ ω : WithTop ℝ≥0))
    {Y : ℝ≥0 → Ω → E}
    (hY : ∀ t, Measurable[𝓕 t] ({ω | t ≤ σ ω}.indicator (Y t)))
    (hc : ∀ ω, ContinuousOn (fun u => Y u ω) (Icc 0 (σ ω))) :
    Adapted 𝓕 (fun t ω => Y (min t (σ ω)) ω) := by
  intro t
  letI : MeasurableSpace Ω := 𝓕 t
  let z := fun ω => min t (σ ω)
  have hz : Measurable z := by
    have h := ((isStoppingTime_const 𝓕 t).min hσ).measurable_of_le (i := t) (fun ω => min_le_left _ _)
    have h' := h.untopA
    convert h' using 1
    funext ω
    rw [← WithTop.coe_min]
    rfl
  let k := fun n ω => lowerGrid n (z ω)
  have hk (n : ℕ) : Measurable (k n) :=
    Nat.measurable_floor.comp ((NNReal.continuous_coe.measurable.comp hz).mul_const ((n : ℝ)+1))
  let u := fun n i => min t (gridT n i)
  let g (n i : ℕ) : Ω → E := {ω | u n i ≤ σ ω}.indicator (Y (u n i))
  let f (n : ℕ) (ω : Ω) : E := g n (k n ω) ω
  have hm (n : ℕ) : Measurable (f n) :=
    measurable_indexed_read (g := g n) (k := k n)
      (fun i => (hY (u n i)).mono (𝓕.mono (min_le_left _ _)) le_rfl) (hk n)
  have he (n : ℕ) (ω : Ω) : u n (k n ω) = gridT n (k n ω) :=
    min_eq_right ((lowerGrid_le n (z ω)).trans (min_le_left _ _))
  have hf (n : ℕ) (ω : Ω) : f n ω = Y (gridT n (k n ω)) ω := by
    change ({ω' | u n (k n ω) ≤ σ ω'}.indicator (Y (u n (k n ω)))) ω = _
    rw [he,indicator_of_mem]
    exact (lowerGrid_le n (z ω)).trans (min_le_right _ _)
  have hlim (ω : Ω) : Tendsto (fun n => f n ω) atTop (𝓝 (Y (z ω) ω)) := by
    have hq : z ω ∈ Icc 0 (σ ω) := ⟨bot_le,min_le_right _ _⟩
    have htend : Tendsto (fun n => gridT n (k n ω)) atTop (𝓝[Icc 0 (σ ω)] (z ω)) :=
      tendsto_nhdsWithin_iff.2 ⟨lowerGrid_tendsto (z ω),Eventually.of_forall fun n => ⟨bot_le,(lowerGrid_le n (z ω)).trans hq.2⟩⟩
    exact ((hc ω (z ω) hq).tendsto.comp htend).congr' (Eventually.of_forall fun n => (hf n ω).symm)
  have hM : Measurable (fun ω => limUnder atTop (fun n => f n ω)) :=
    (StronglyMeasurable.limUnder (l := atTop) (f := f) fun n => (hm n).stronglyMeasurable).measurable
  have heq : (fun ω => limUnder atTop (fun n => f n ω)) = fun ω => Y (z ω) ω :=
    funext fun ω => (hlim ω).limUnder_eq
  rw [heq] at hM
  exact hM

end IGBlueprint.Lib.N4_1


/-! The image capacity is observed from the stopped slope alone. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal
open InteractingSLE Zhan.Retarget
namespace IGBlueprint.Lib.N4_1.SharedSlab
variable {ι : Type} {Ω : Type} {mΩ : MeasurableSpace Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} {σ : Ω → ℝ≥0} {p : ∀ ω, SharedSlab ι (σ ω)}

theorem stopped_clock_read (t : ℝ≥0) (ω : Ω) :
    (p ω).s (cut (σ ω) t) =
      (∫ u in (0 : ℝ)..t, (p ω).a (cut (σ ω) u.toNNReal)^2) -
        ((t : ℝ)-cut (σ ω) t)*(p ω).a (cut (σ ω) t)^2 := by
  by_cases ht : t ≤ σ ω
  · rw [(p ω).clock_integral ht,cut_eq ht,sub_self,zero_mul,sub_zero]
  · have ht' := le_of_not_ge ht
    have hcut : cut (σ ω) t = σ ω := by simp [cut,min_eq_right ht']
    have hc : Continuous fun u : ℝ => (p ω).a (cut (σ ω) u.toNNReal)^2 :=
      ((p ω).cont_slope.comp continuous_real_toNNReal).pow 2
    have htail : (∫ u in (σ ω : ℝ)..(t : ℝ), (p ω).a (cut (σ ω) u.toNNReal)^2) =
        ((t : ℝ)-(σ ω : ℝ))*(p ω).a (σ ω)^2 := by
      calc
        _ = ∫ _u in (σ ω : ℝ)..(t : ℝ), (p ω).a (σ ω)^2 := by
          apply intervalIntegral.integral_congr
          intro u hu
          rw [uIcc_of_le (show (σ ω : ℝ) ≤ t from ht')] at hu
          have hs : σ ω ≤ u.toNNReal := (Real.le_toNNReal_iff_coe_le (show 0 ≤ u from (σ ω).coe_nonneg.trans hu.1)).2 hu.1
          simp [cut,min_eq_right hs]
        _ = _ := by rw [intervalIntegral.integral_const,smul_eq_mul]
    have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hc.intervalIntegrable 0 (σ ω : ℝ)) (hc.intervalIntegrable (σ ω : ℝ) t)
    have hinit := (p ω).clock_integral (t := σ ω) le_rfl
    rw [cut_eq le_rfl] at hinit
    rw [hcut,← hsplit,← hinit,htail]
    ring

theorem adapted_clock_of_slope (hσ : IsStoppingTime 𝓕 fun ω => (σ ω : WithTop ℝ≥0))
    (ha : StronglyAdapted 𝓕 fun t ω => (p ω).a (cut (σ ω) t)) :
    StronglyAdapted 𝓕 fun t ω => (p ω).s (cut (σ ω) t) := by
  let A := fun t ω => (p ω).a (cut (σ ω) t)
  have hp : IsStronglyProgressive 𝓕 A :=
    ha.isStronglyProgressive_of_continuous fun ω => (p ω).cont_slope
  intro t
  have hI := stronglyMeasurable_integral_comp₂ hp hp (g := fun x : ℝ × ℝ => x.1^2) (by fun_prop) t
  have hcut : Measurable[𝓕 t] fun ω => cut (σ ω) t := by
    have h := ((isStoppingTime_const 𝓕 t).min hσ).measurable_of_le (i := t) (fun ω => min_le_left _ _)
    have h' := NNReal.continuous_coe.measurable.comp h.untopA
    convert h' using 1
    funext ω
    change ((min t (σ ω) : ℝ≥0) : ℝ) = ((min (t : WithTop ℝ≥0) (σ ω : WithTop ℝ≥0)).untopA : ℝ)
    rw [← WithTop.coe_min]
    rfl
  have hM : Measurable[𝓕 t] (fun ω => (∫ u in (0 : ℝ)..t, A u.toNNReal ω^2) -
      ((t : ℝ) - cut (σ ω) t)*(A t ω)^2) :=
    hI.measurable.sub ((measurable_const.sub hcut).mul ((ha t).measurable.pow_const 2))
  convert hM.stronglyMeasurable using 1
  funext ω
  exact stopped_clock_read t ω

end IGBlueprint.Lib.N4_1.SharedSlab


/-! Protected deterministic-time observations of the real coordinates
and chart derivatives suffice for the adapted stopped slab. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal
namespace IGBlueprint.Lib.N4_1.SharedSlab
variable {ι : Type} [Fintype ι] {Ω : Type} {mΩ : MeasurableSpace Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} {σ : Ω → ℝ≥0} {p : ∀ ω, SharedSlab ι (σ ω)}

private theorem protected_reads {E : Type} [NormedAddCommGroup E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {Y : ℝ → Ω → E} (hσ : IsStoppingTime 𝓕 fun ω => (σ ω : WithTop ℝ≥0))
    (hm : ∀ t : ℝ≥0, Measurable[𝓕 t] ({ω | t ≤ σ ω}.indicator (Y t)))
    (hc : ∀ ω, ContinuousOn (fun u => Y u ω) (Icc 0 (σ ω : ℝ))) :
    StronglyAdapted 𝓕 (fun t ω => Y (cut (σ ω) t) ω) :=
  (adapted_stopped_reads hσ hm (fun ω => (hc ω).comp NNReal.continuous_coe.continuousOn
    (fun u hu => ⟨u.coe_nonneg,NNReal.coe_le_coe.2 hu.2⟩))).stronglyAdapted

theorem Observed.of_protected_reads {R : Ω → ℝ → ℝ}
    (hσ : IsStoppingTime 𝓕 fun ω => (σ ω : WithTop ℝ≥0))
    (hw : ∀ t : ℝ≥0, Measurable[𝓕 t] ({ω | t ≤ σ ω}.indicator fun ω => (p ω).w t))
    (hv : ∀ i, ∀ t : ℝ≥0, Measurable[𝓕 t] ({ω | t ≤ σ ω}.indicator fun ω => (p ω).v t i))
    (hW : ∀ t : ℝ≥0, Measurable[𝓕 t] ({ω | t ≤ σ ω}.indicator fun ω => (p ω).W ((p ω).s t)))
    (hV : ∀ i, ∀ t : ℝ≥0, Measurable[𝓕 t] ({ω | t ≤ σ ω}.indicator fun ω => (p ω).V ((p ω).s t) i))
    (ha : ∀ t : ℝ≥0, Measurable[𝓕 t] ({ω | t ≤ σ ω}.indicator fun ω => (p ω).a t))
    (hsecond : ∀ t : ℝ≥0, Measurable[𝓕 t] ({ω | t ≤ σ ω}.indicator fun ω =>
      deriv (deriv ((p ω).f t)) ((p ω).w t)))
    (hr : ∀ t : ℝ≥0, Measurable[𝓕 t] ({ω | t ≤ σ ω}.indicator fun ω => R ω t))
    (hRc : ∀ ω, ContinuousOn (R ω) (Icc 0 (σ ω : ℝ))) :
    Observed 𝓕 p R := by
  have ha' : StronglyAdapted 𝓕 fun t ω => (p ω).a (cut (σ ω) t) := by
    refine protected_reads (Y := fun t ω => (p ω).a t) hσ ha fun ω => ?_
    have hc : ContinuousOn (fun t : ℝ => (p ω).a (cut (σ ω) t.toNNReal)) (Icc 0 (σ ω : ℝ)) :=
      ((p ω).cont_slope.comp continuous_real_toNNReal).continuousOn
    exact hc.congr fun t ht => by dsimp only; rw [cut_real le_rfl ht]
  refine ⟨hσ,protected_reads (Y := fun t ω => (p ω).w t) hσ hw (fun ω => (p ω).cont),
    fun i => protected_reads (Y := fun t ω => (p ω).v t i) hσ (hv i) (fun ω => ?_),
    protected_reads (Y := fun t ω => (p ω).W ((p ω).s t)) hσ hW (fun ω => (p ω).mapped_cont),
    fun i => protected_reads (Y := fun t ω => (p ω).V ((p ω).s t) i) hσ (hV i) (fun ω => ?_),
    adapted_clock_of_slope hσ ha',ha',protected_reads (Y := fun t ω => deriv (deriv ((p ω).f t)) ((p ω).w t)) hσ hsecond (fun ω => ?_),
    protected_reads (Y := fun t ω => R ω t) hσ hr hRc⟩
  · have h := ((p ω).ac i).continuousOn
    rwa [uIcc_of_le (σ ω).coe_nonneg] at h
  · have hI := ((p ω).image_force i).1
    have h0 := (p ω).clock_mem (right_mem_Icc.2 (σ ω).coe_nonneg)
    have hC := intervalIntegral.continuousOn_primitive_interval' hI left_mem_uIcc
    rw [uIcc_of_le h0.1] at hC
    have h' : ContinuousOn (fun u => (p ω).V u i) (Icc 0 ((p ω).s (σ ω))) :=
      (continuousOn_const.add hC).congr fun u hu => ((p ω).image_force i).2.1 u hu
    exact h'.comp (p ω).clock (fun t ht => (p ω).clock_mem ht)
  · exact (p ω).second.comp
      (continuousOn_id.prodMk (Complex.continuous_ofReal.comp_continuousOn (p ω).cont))
      (fun t ht => ⟨ht,(p ω).driver_mem t ht⟩)

end IGBlueprint.Lib.N4_1.SharedSlab

#print axioms IGBlueprint.Lib.N4_1.SharedSlab.stopped_clock_read
#print axioms IGBlueprint.Lib.N4_1.SharedSlab.adapted_clock_of_slope
#print axioms IGBlueprint.Lib.N4_1.SharedSlab.Observed.of_protected_reads
