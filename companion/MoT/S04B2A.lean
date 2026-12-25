import MoT.S04L2B

/-!
# B2, part A: the strong Markov property at the first hit of `-m`, for the laws `Lev.driftLaw`

`hit m w` is the first time at which `w = -m`; `stp m w` the path stopped there; `pst m w` the path afterwards, plus `m`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace MoT.S04B2

open S04L1 S04L2 QuantumZipper.Williams

/-- First hit of `-m`. -/
def hit (m : ℝ) (w : HalfPath) : ℝ≥0 := hitLevel w (-m)

/-- The paths which hit `-m`. -/
def Hits (m : ℝ) : Set HalfPath := {w | ∃ t, w t = -m}

/-- The path stopped at the first hit of `-m`. -/
def stp (m : ℝ) (w : HalfPath) : HalfPath := stopT (hit m w, w)

/-- The path after the first hit of `-m`, plus `m`. -/
def pst (m : ℝ) (w : HalfPath) : HalfPath := fwdT (-m) (hit m w, w)

/-- Follow `w` up to the time `T`, then add `y`. -/
def gl (q : ℝ≥0 × HalfPath × HalfPath) : HalfPath := ⟨fun u => q.2.1 (min u q.1) + q.2.2 (u - q.1), by fun_prop⟩

theorem continuous_gl : Continuous gl := by
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  show Continuous fun p : (ℝ≥0 × HalfPath × HalfPath) × ℝ≥0 => p.1.2.1 (min p.2 p.1.1) + p.1.2.2 (p.2 - p.1.1)
  fun_prop

theorem measurable_hit2 : Measurable fun q : ℝ × HalfPath => hit q.1 q.2 := by
  have h := measurable_hitLevel_gen (f := fun (q : ℝ × HalfPath) t => q.2 t + q.1) (fun q => q.2.continuous.add continuous_const)
    (fun t => ((measurable_evalP t).comp measurable_snd).add measurable_fst) 0
  have e : (fun q : ℝ × HalfPath => hit q.1 q.2) = fun q => hitLevel (fun t => q.2 t + q.1) 0 := by
    funext q
    show sInf {t | q.2 t = -q.1} = sInf {t | q.2 t + q.1 = 0}
    congr 1; ext t; exact eq_neg_iff_add_eq_zero
  rw [e]; exact h

theorem measurable_hit (m : ℝ) : Measurable (hit m) := measurable_hit2.comp measurable_prodMk_left

theorem measurable_stp (m : ℝ) : Measurable (stp m) :=
  continuous_stopT.measurable.comp ((measurable_hit m).prodMk measurable_id)

theorem measurable_pst (m : ℝ) : Measurable (pst m) :=
  (continuous_fwdT (-m)).measurable.comp ((measurable_hit m).prodMk measurable_id)

theorem measurableSet_Hits (m : ℝ) : MeasurableSet (Hits m) := by
  have e : Hits m = {w | w (hit m w) = -m} := by
    ext w
    exact ⟨fun h => hitLevel_mem w.continuous h, fun h => ⟨_, h⟩⟩
  rw [e]
  have h1 : Measurable fun w : HalfPath => w (hit m w) :=
    (continuous_eval : Continuous fun p : HalfPath × ℝ≥0 => p.1 p.2).measurable.comp (measurable_id.prodMk (measurable_hit m))
  exact measurableSet_eq_fun h1 measurable_const

theorem at_hit {m : ℝ} {w : HalfPath} (h : w ∈ Hits m) : w (hit m w) = -m := hitLevel_mem w.continuous h

theorem stp_apply (m : ℝ) (w : HalfPath) (u : ℝ≥0) : stp m w u = w (min u (hit m w)) := rfl

theorem pst_apply (m : ℝ) (w : HalfPath) (u : ℝ≥0) : pst m w u = w (hit m w + u) + m := sub_neg_eq_add _ _

/-- The stopped path has the same first hit. -/
theorem hit_stp {m : ℝ} {w : HalfPath} (h : w ∈ Hits m) : hit m (stp m w) = hit m w := by
  refine le_antisymm (csInf_le (OrderBot.bddBelow _) ?_) (le_csInf ⟨hit m w, ?_⟩ fun s hs => ?_)
  · show stp m w (hit m w) = -m
    rw [stp_apply, min_self, at_hit h]
  · show stp m w (hit m w) = -m
    rw [stp_apply, min_self, at_hit h]
  · have hs : w (min s (hit m w)) = -m := hs
    have : hit m w ≤ min s (hit m w) := csInf_le (OrderBot.bddBelow _) hs
    exact this.trans (min_le_left _ _)

/-- A path is glued from its two parts. -/
theorem gl_parts {m : ℝ} {w : HalfPath} (h : w ∈ Hits m) : gl (hit m w, stp m w, pst m w) = w := by
  ext u
  show stp m w (min u (hit m w)) + pst m w (u - hit m w) = w u
  rw [stp_apply, pst_apply, min_assoc, min_self]
  rcases le_total u (hit m w) with hu | hu
  · rw [min_eq_left hu, tsub_eq_zero_of_le hu, add_zero, at_hit h]; ring
  · rw [min_eq_right hu, add_tsub_cancel_of_le hu, at_hit h]; ring

/-- The motion with drift as a function on Wiener space, from zero for every path. -/
def dpC (v d : ℝ) (w : HalfPath) : HalfPath := ⟨dpath (√v) d (fun t (w : HalfPath) => w t - w 0) w, continuous_dpath goodBM _ _ w⟩

theorem measurable_dpC (v d : ℝ) : Measurable (dpC v d) :=
  ContinuousMap.measurable_iff_eval.2 fun t => (((measurable_eval t).sub (measurable_eval 0)).const_mul _).add_const _

theorem driftLaw_dpC (v d : ℝ) : Lev.driftLaw v d 0 = Lev.wiener.map (dpC v d) := by
  rw [S04L1.driftLaw_eq]
  refine Measure.map_congr ?_
  filter_upwards [ae_wiener_zero] with w hw
  ext t
  show 0 + √v * w t + d * t = √v * (w t - w 0) + d * t
  rw [hw]; ring

/-- Every measurable set of paths comes from the product σ-algebra. -/
theorem exists_preimage {A : Set HalfPath} (hA : MeasurableSet A) :
    ∃ A' : Set (ℝ≥0 → ℝ), MeasurableSet A' ∧ (fun (w : HalfPath) (t : ℝ≥0) => w t) ⁻¹' A' = A := by
  set m := MeasurableSpace.comap (fun (w : HalfPath) (t : ℝ≥0) => w t) MeasurableSpace.pi
  have h : @Measurable HalfPath HalfPath m ContinuousMap.measurableSpace id :=
    (@ContinuousMap.measurable_iff_eval ℝ≥0 ℝ _ _ _ _ _ _ _ _ HalfPath m id).2 fun t =>
      (measurable_pi_apply t).comp (comap_measurable _)
  exact h hA

/-- **Strong Markov property at the first hit of `-m`**, on the paths which hit. -/
theorem map_parts (v d m : ℝ) :
    ((Lev.driftLaw v d 0).restrict (Hits m)).map (fun w => (stp m w, pst m w)) =
      (((Lev.driftLaw v d 0).restrict (Hits m)).map (stp m)).prod (Lev.driftLaw v d 0) := by
  have hpr : Measurable fun w => (stp m w, pst m w) := (measurable_stp m).prodMk (measurable_pst m)
  refine (Measure.prod_eq fun A B hA hB => ?_).symm
  have hAm := hA
  have hBm := hB
  obtain ⟨A', hA', rfl⟩ := exists_preimage hA
  obtain ⟨B', hB', rfl⟩ := exists_preimage hB
  have H := strongMarkov_hit goodBM (√v) d (-m) (A := A'.indicator 1) (G := B'.indicator 1)
    (measurable_one.indicator hA') (measurable_one.indicator hB')
  have hpre : dpC v d ⁻¹' Hits m = {w | ∃ t : ℝ≥0, dpath (√v) d (fun t (w : HalfPath) => w t - w 0) w t = -m} := rfl
  have hset : MeasurableSet {w : HalfPath | ∃ t : ℝ≥0, dpath (√v) d (fun t (w : HalfPath) => w t - w 0) w t = -m} :=
    measurable_dpC v d (measurableSet_Hits m)
  have hA1 : MeasurableSet ((stp m ∘ dpC v d) ⁻¹' ((fun (w : HalfPath) (t : ℝ≥0) => w t) ⁻¹' A')) :=
    ((measurable_stp m).comp (measurable_dpC v d)) hAm
  have hB1 : MeasurableSet ((pst m ∘ dpC v d) ⁻¹' ((fun (w : HalfPath) (t : ℝ≥0) => w t) ⁻¹' B')) :=
    ((measurable_pst m).comp (measurable_dpC v d)) hBm
  have hB2 : MeasurableSet (dpC v d ⁻¹' ((fun (w : HalfPath) (t : ℝ≥0) => w t) ⁻¹' B')) := measurable_dpC v d hBm
  rw [Measure.map_apply hpr (hAm.prod hBm), Measure.map_apply (measurable_stp m) hAm,
    Measure.restrict_apply (hpr (hAm.prod hBm)), Measure.restrict_apply (measurable_stp m hAm), driftLaw_dpC,
    Measure.map_apply (measurable_dpC v d) ((hpr (hAm.prod hBm)).inter (measurableSet_Hits m)),
    Measure.map_apply (measurable_dpC v d) ((measurable_stp m hAm).inter (measurableSet_Hits m)),
    Measure.map_apply (measurable_dpC v d) hBm]
  set SA := (stp m ∘ dpC v d) ⁻¹' ((fun (w : HalfPath) (t : ℝ≥0) => w t) ⁻¹' A')
  set SB := (pst m ∘ dpC v d) ⁻¹' ((fun (w : HalfPath) (t : ℝ≥0) => w t) ⁻¹' B')
  set SC := dpC v d ⁻¹' ((fun (w : HalfPath) (t : ℝ≥0) => w t) ⁻¹' B')
  set S := {w : HalfPath | ∃ t : ℝ≥0, dpath (√v) d (fun t (w : HalfPath) => w t - w 0) w t = -m}
  have H' : ∫⁻ w in S, SA.indicator 1 w * SB.indicator 1 w ∂Lev.wiener =
      (∫⁻ w in S, SA.indicator 1 w ∂Lev.wiener) * ∫⁻ w, SC.indicator 1 w ∂Lev.wiener := H
  have e : ∀ w : HalfPath, SA.indicator (1 : HalfPath → ℝ≥0∞) w * SB.indicator 1 w = (SA ∩ SB).indicator 1 w := by
    intro w
    by_cases h1 : w ∈ SA <;> by_cases h2 : w ∈ SB <;> simp [h1, h2]
  simp only [e] at H'
  rw [lintegral_indicator_one (hA1.inter hB1), lintegral_indicator_one hA1, lintegral_indicator_one hB2,
    Measure.restrict_apply (hA1.inter hB1), Measure.restrict_apply hA1] at H'
  exact H'

/-- The same for functions of the two parts. -/
theorem lintegral_parts (v d m : ℝ) {Φ : HalfPath × HalfPath → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ w in Hits m, Φ (stp m w, pst m w) ∂Lev.driftLaw v d 0 =
      ∫⁻ w in Hits m, ∫⁻ y, Φ (stp m w, y) ∂Lev.driftLaw v d 0 ∂Lev.driftLaw v d 0 := by
  have hpr : Measurable fun w => (stp m w, pst m w) := (measurable_stp m).prodMk (measurable_pst m)
  rw [← lintegral_map hΦ hpr, map_parts, lintegral_prod _ hΦ.aemeasurable, lintegral_map hΦ.lintegral_prod_right' (measurable_stp m)]

end MoT.S04B2
