import IGBlueprint.Lib.PrintedR4AEndTimes

/-!
# The stopped processes and their size

The processes stopped at the announcing times are continuous and adapted. Their size is a
continuous adapted process, and the first time it exceeds a level is a stopping time.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open QuantumZipper (fwdMap)
open scoped Classical NNReal ENNReal

namespace IGBlueprint.PrintedIV.EndMart

open InteractingSLE IGBlueprint.PrintedIV.DriveLaw

variable {nL nR : ℕ} {a α β : ℝ} {z : ℂ} {xL : Fin nL → ℝ} {xR : Fin nR → ℝ}
  {ρL : Fin nL → ℝ} {ρR : Fin nR → ℝ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {𝓕 𝓖 : Filtration ℝ≥0 mΩ} {B W : ℝ≥0 → Ω → ℝ} {VL : Fin nL → ℝ≥0 → Ω → ℝ}
  {VR : Fin nR → ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞} {G H : Set Ω} {T : ℕ → Ω → ℝ≥0∞}

/-- The force points at time zero. -/
def xx (xL : Fin nL → ℝ) (xR : Fin nR → ℝ) : Fin nL ⊕ Fin nR → ℝ := Sum.elim xL xR

/-- The driving function stopped at `tau`. -/
def wS (H : Set Ω) (T : ℕ → Ω → ℝ≥0∞) (W : ℝ≥0 → Ω → ℝ) (n : ℕ) : ℝ≥0 → Ω → ℝ :=
  stp H T n W 0

/-- A force point stopped at `tau`. -/
def vS (H : Set Ω) (T : ℕ → Ω → ℝ≥0∞) (VL : Fin nL → ℝ≥0 → Ω → ℝ)
    (VR : Fin nR → ℝ≥0 → Ω → ℝ) (n : ℕ) (i : Fin nL ⊕ Fin nR) : ℝ≥0 → Ω → ℝ :=
  stp H T n (vv VL VR i) 0

/-- The flow of `z` stopped at `tau`. -/
def xiS (H : Set Ω) (T : ℕ → Ω → ℝ≥0∞) (z : ℂ) (W : ℝ≥0 → Ω → ℝ) (n : ℕ) : ℝ≥0 → Ω → ℂ :=
  stp H T n (fun s ω => flow z W ω s) z

/-- The noise stopped at `tau`. -/
def bS (H : Set Ω) (T : ℕ → Ω → ℝ≥0∞) (B : ℝ≥0 → Ω → ℝ) (n : ℕ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  B (min t (tau H T n ω)) ω

/-- The integral of the inverse distance to a force point. -/
def jj (H : Set Ω) (T : ℕ → Ω → ℝ≥0∞) (W : ℝ≥0 → Ω → ℝ) (VL : Fin nL → ℝ≥0 → Ω → ℝ)
    (VR : Fin nR → ℝ≥0 → Ω → ℝ) (n : ℕ) (i : Fin nL ⊕ Fin nR) (s : ℝ≥0) (ω : Ω) : ℝ :=
  ∫ r in (0 : ℝ)..(s : ℝ), |(wS H T W n r.toNNReal ω - vS H T VL VR n i r.toNNReal ω)⁻¹|

/-- The size of the stopped processes. -/
def size (H : Set Ω) (T : ℕ → Ω → ℝ≥0∞) (z : ℂ) (B W : ℝ≥0 → Ω → ℝ)
    (VL : Fin nL → ℝ≥0 → Ω → ℝ) (VR : Fin nR → ℝ≥0 → Ω → ℝ) (n : ℕ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  (min t (tau H T n ω) : ℝ≥0) + |wS H T W n t ω| + |bS H T B n t ω|
    + (∑ i, |vS H T VL VR n i t ω|) + (∑ i, jj H T W VL VR n i (min t (tau H T n ω)) ω)
    + ((xiS H T z W n t ω).im)⁻¹

section Paths

variable (S : Setup a α β z xL xR ρL ρR P 𝓕 B W VL VR ζ G) (h : Times 𝓖 G ζ H T)
include S h

omit h in
theorem contV {ω : Ω} (hω : ω ∈ G) (i : Fin nL ⊕ Fin nR) :
    ContinuousOn (vv VL VR i · ω) {r : ℝ≥0 | (r : ℝ≥0∞) < ζ ω} := by
  obtain ⟨-, -, -, -, hL, hR, -⟩ := S.path ω hω
  rcases i with i | i
  · exact hL i
  · exact hR i

omit h in
theorem contF {ω : Ω} (hω : ω ∈ G) :
    ContinuousOn (flow z W ω) {r : ℝ≥0 | (r : ℝ≥0∞) < ζ ω} := by
  intro r hr
  obtain ⟨c, hrc, hc⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hr
  have hrc' : r < c := ENNReal.coe_lt_coe.1 hrc
  exact (cont_flow S hω hc r hrc'.le).mono_of_mem_nhdsWithin
    (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds hrc'))

theorem cont_wS (n : ℕ) (ω : Ω) : Continuous fun t => wS H T W n t ω :=
  continuous_stp h n (fun _ hω => contW S (h.sub hω)) ω

theorem cont_vS (n : ℕ) (i : Fin nL ⊕ Fin nR) (ω : Ω) :
    Continuous fun t => vS H T VL VR n i t ω :=
  continuous_stp h n (fun _ hω => contV S (h.sub hω) i) ω

theorem cont_xiS (n : ℕ) (ω : Ω) : Continuous fun t => xiS H T z W n t ω :=
  continuous_stp h n (fun _ hω => contF S (h.sub hω)) ω

theorem im_xiS_pos (n : ℕ) (t : ℝ≥0) (ω : Ω) : 0 < (xiS H T z W n t ω).im := by
  unfold xiS stp
  by_cases hω : ω ∈ H
  · rw [if_pos hω]
    have ht : (min t (tau H T n ω) : ℝ≥0∞) < ζ ω :=
      lt_of_le_of_lt (min_le_right _ _) (tau_lt h n hω)
    rw [← ENNReal.coe_min] at ht
    exact Ito.im_fwdMap_pos_of_continuousOn (NNReal.coe_nonneg _) (contDr S (h.sub hω) ht) S.hz
      (exists_sol S (h.sub hω) ht) ⟨NNReal.coe_nonneg _, le_rfl⟩
  · rw [if_neg hω]
    exact S.hz

theorem intg_inv (n : ℕ) {ω : Ω} (hω : ω ∈ H) (i : Fin nL ⊕ Fin nR) :
    IntervalIntegrable
      (fun r : ℝ => (wS H T W n r.toNNReal ω - vS H T VL VR n i r.toNNReal ω)⁻¹) volume 0
      (tau H T n ω) := by
  have hτ := tau_lt h n hω
  have hbase : IntervalIntegrable
      (fun r : ℝ => (W r.toNNReal ω - vv VL VR i r.toNNReal ω)⁻¹) volume 0 (tau H T n ω) := by
    obtain ⟨-, -, -, -, -, -, -, hI, -⟩ := S.path ω (h.sub hω)
    rcases i with i | i
    · exact ((hI _ hτ).1 i).1
    · exact ((hI _ hτ).2 i).1
  refine hbase.congr fun r hr => ?_
  rw [uIoc_of_le (NNReal.coe_nonneg _)] at hr
  have hle : r.toNNReal ≤ tau H T n ω := Real.toNNReal_le_iff_le_coe.2 hr.2
  simp only [wS, vS, stp, if_pos hω, min_eq_left hle]

theorem contOn_jj (n : ℕ) (i : Fin nL ⊕ Fin nR) (ω : Ω) :
    ContinuousOn (jj H T W VL VR n i · ω) (Iic (tau H T n ω)) := by
  by_cases hω : ω ∈ H
  · have hc := intervalIntegral.continuousOn_primitive_interval' (intg_inv S h n hω i).abs
      (left_mem_uIcc (a := (0 : ℝ)))
    rw [uIcc_of_le (NNReal.coe_nonneg _)] at hc
    exact hc.comp NNReal.continuous_coe.continuousOn fun s hs =>
      ⟨NNReal.coe_nonneg _, NNReal.coe_le_coe.2 hs⟩
  · have e : (fun s => jj H T W VL VR n i s ω) = fun _ => 0 := by
      funext s
      simp [jj, wS, vS, stp, hω]
    rw [e]
    exact continuousOn_const

theorem cont_size (n : ℕ) (ω : Ω) : Continuous fun t => size H T z B W VL VR n t ω := by
  have hm : Continuous fun t : ℝ≥0 => min t (tau H T n ω) := continuous_id.min continuous_const
  have hb : Continuous fun t => bS H T B n t ω := (S.Bc ω).comp hm
  have hj : ∀ i, Continuous fun t => jj H T W VL VR n i (min t (tau H T n ω)) ω := fun i =>
    (contOn_jj S h n i ω).comp_continuous hm fun t => mem_Iic.2 (min_le_right t _)
  have hi : Continuous fun t => ((xiS H T z W n t ω).im)⁻¹ :=
    (Complex.continuous_im.comp (cont_xiS S h n ω)).inv₀ fun t => (im_xiS_pos S h n t ω).ne'
  exact (((((NNReal.continuous_coe.comp hm).add (cont_wS S h n ω).abs).add hb.abs).add
    (continuous_finsetSum _ fun i _ => (cont_vS S h n i ω).abs)).add
    (continuous_finsetSum _ fun i _ => hj i)).add hi

end Paths

section Adapted

variable (S : Setup a α β z xL xR ρL ρR P 𝓕 B W VL VR ζ G) (h : Times 𝓖 G ζ H T)
  (hle : 𝓕 ≤ 𝓖)
include S h hle

theorem meas_killed {X : ℝ≥0 → Ω → ℝ} (hX : AdaptedBefore 𝓕 ζ X) (r : ℝ≥0) :
    Measurable[𝓖 r] fun ω => if ω ∈ H ∧ (r : ℝ≥0∞) < ζ ω then X r ω else 0 := by
  have hH : MeasurableSet[𝓖 r] H := 𝓖.mono zero_le _ h.H0
  have hm : Measurable[𝓖 r] fun ω => if (r : ℝ≥0∞) < ζ ω then X r ω else 0 :=
    (measurable_killed_of_adaptedBefore hX (fun t => meas_zeta S t) r).mono (hle r) le_rfl
  have e : (fun ω => if ω ∈ H ∧ (r : ℝ≥0∞) < ζ ω then X r ω else 0) = fun ω =>
      if ω ∈ H then (if (r : ℝ≥0∞) < ζ ω then X r ω else 0) else 0 := by
    funext ω
    by_cases hω : ω ∈ H <;> simp [hω]
  rw [e]
  exact Measurable.ite hH hm measurable_const

theorem meas_wS (n : ℕ) (t : ℝ≥0) : Measurable[𝓖 t] (wS H T W n t) :=
  measurable_stp h n (meas_killed S h hle S.adW) (fun _ hω => contW S (h.sub hω)) t

theorem meas_vS (n : ℕ) (i : Fin nL ⊕ Fin nR) (t : ℝ≥0) :
    Measurable[𝓖 t] (vS H T VL VR n i t) := by
  have had : AdaptedBefore 𝓕 ζ (vv VL VR i) := by
    rcases i with i | i
    · exact S.adVL i
    · exact S.adVR i
  exact measurable_stp h n (meas_killed S h hle had) (fun _ hω => contV S (h.sub hω) i) t

theorem meas_xiS (n : ℕ) (t : ℝ≥0) : Measurable[𝓖 t] (xiS H T z W n t) := by
  refine measurable_stp h n (fun r => ?_) (fun _ hω => contF S (h.sub hω)) t
  have hH : MeasurableSet[𝓖 r] H := 𝓖.mono zero_le _ h.H0
  have hz : MeasurableSet[𝓖 r] {ω | (r : ℝ≥0∞) < ζ ω} := hle r _ (meas_zeta S r)
  have e : (fun ω => if ω ∈ H ∧ (r : ℝ≥0∞) < ζ ω then flow z W ω r else z) = fun ω =>
      if ω ∈ H ∩ {ω | (r : ℝ≥0∞) < ζ ω} then flowM z W ζ G r ω else z := by
    funext ω
    by_cases hω : ω ∈ H ∧ (r : ℝ≥0∞) < ζ ω
    · rw [if_pos hω, if_pos (show ω ∈ H ∩ {ω | (r : ℝ≥0∞) < ζ ω} from hω),
        flowM_eq S (h.sub hω.1) hω.2]
    · rw [if_neg hω, if_neg (show ω ∉ H ∩ {ω | (r : ℝ≥0∞) < ζ ω} from hω)]
  rw [e]
  exact Measurable.ite (hH.inter hz) ((measurable_flowM S r).mono (hle r) le_rfl)
    measurable_const

theorem meas_bS (n : ℕ) (t : ℝ≥0) : Measurable[𝓖 t] (bS H T B n t) :=
  measurable_comp_time (𝓖 := 𝓖) (t := t) (X := B) (τ := fun ω => min t (tau H T n ω))
    (fun r _ => (S.bm.2.1 r).mono (hle r) le_rfl) (measurable_min_tau h n t)
    (fun _ => min_le_left _ _) fun ω => (S.Bc ω).continuousOn

theorem meas_jj (n : ℕ) (i : Fin nL ⊕ Fin nR) (s : ℝ≥0) :
    Measurable[𝓖 s] (jj H T W VL VR n i s) := by
  letI : MeasurableSpace Ω := 𝓖 s
  have hr : ∀ r : ℝ, min r.toNNReal s ≤ s := fun r => min_le_right _ _
  have hu : ∀ (Y : ℝ≥0 → Ω → ℝ), (∀ ω, Continuous fun t => Y t ω) →
      (∀ t, Measurable[𝓖 t] (Y t)) →
      Measurable (Function.uncurry fun (r : ℝ) (ω : Ω) => Y (min r.toNNReal s) ω) := by
    intro Y hc hm
    refine (stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
      (u := fun (r : ℝ) (ω : Ω) => Y (min r.toNNReal s) ω) (fun ω => ?_) fun r => ?_).measurable
    · exact (hc ω).comp (continuous_real_toNNReal.min continuous_const)
    · exact ((hm _).mono (𝓖.mono (hr r)) le_rfl).stronglyMeasurable
  have hF : StronglyMeasurable fun p : ℝ × Ω =>
      |(wS H T W n (min p.1.toNNReal s) p.2 - vS H T VL VR n i (min p.1.toNNReal s) p.2)⁻¹| :=
    ((hu _ (cont_wS S h n) (meas_wS S h hle n)).sub
      (hu _ (cont_vS S h n i) (meas_vS S h hle n i))).inv.norm.stronglyMeasurable
  have e : jj H T W VL VR n i s = fun ω => ∫ r in Ioc (0 : ℝ) s,
      |(wS H T W n (min r.toNNReal s) ω - vS H T VL VR n i (min r.toNNReal s) ω)⁻¹| := by
    funext ω
    rw [jj, intervalIntegral.integral_of_le (NNReal.coe_nonneg _)]
    refine setIntegral_congr_fun measurableSet_Ioc fun r hr => ?_
    have : r.toNNReal ≤ s := Real.toNNReal_le_iff_le_coe.2 hr.2
    simp only [min_eq_left this]
  rw [e]
  exact (hF.integral_prod_left' (μ := volume.restrict (Ioc (0 : ℝ) s))).measurable

theorem meas_size (n : ℕ) (t : ℝ≥0) : Measurable[𝓖 t] (size H T z B W VL VR n t) := by
  have hm := measurable_min_tau h n t
  have hw := meas_wS S h hle n t
  have hb := meas_bS S h hle n t
  have hv := fun i => meas_vS S h hle n i t
  have hx := meas_xiS S h hle n t
  have hj : ∀ i, Measurable[𝓖 t] fun ω => jj H T W VL VR n i (min t (tau H T n ω)) ω := fun i =>
    measurable_comp_time (𝓖 := 𝓖) (t := t) (X := jj H T W VL VR n i)
      (τ := fun ω => min t (tau H T n ω)) (fun r _ => meas_jj S h hle n i r) hm
      (fun _ => min_le_left _ _) fun ω =>
        (contOn_jj S h n i ω).mono (Iic_subset_Iic.2 (min_le_right _ _))
  letI : MeasurableSpace Ω := 𝓖 t
  exact (((((measurable_coe_nnreal_real.comp hm).add hw.norm).add hb.norm).add
    (Finset.measurable_sum _ fun i _ => (hv i).norm)).add
    (Finset.measurable_sum _ fun i _ => hj i)).add (Complex.measurable_im.comp hx).inv

end Adapted

end IGBlueprint.PrintedIV.EndMart
