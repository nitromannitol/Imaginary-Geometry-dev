import IGBlueprint.Lib.N38_6FinFresh
import IGBlueprint.Lib.N38_6FinMeas
import IGBlueprint.Lib.N38_6FinBack

/-!
# Node 38.6: from the plane ray to its reciprocal path

`mul_inward`: at all early cuts `s` the reciprocal path has the disk statement. A visit of an interior point is a visit of the
ray; a visit of a point of the circle is a visit of the past ray, so there is one more visit before `s`; the point with the
maximal number of visits is off the ray up to `s` when `s` is early. `inwardStep`: by stationarity the same holds at `0`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N38_6Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N23_1Fin (AllGen)

variable {e : PlaneRay}

theorem step_eq (hg : e.generated) (s : ℝ) (v : ℝ≥0) :
    e.inv s (pt (radialTip (e.inward s).W v)) = pt (e.η (s + v)) := (N28_1Fin.step_at hg s v).2.1

theorem vis_plane (hg : e.generated) {s : ℝ} {k : ℕ} {z : ℂ} {t : Fin (k + 1) → ℝ≥0}
    (ht : ∀ i, radialTip (e.inward s).W (t i) = z) (i : Fin (k + 1)) : e.η (s + t i) = e.η (s + t 0) :=
  OnePoint.coe_injective (by
    show pt (e.η (s + t i)) = pt (e.η (s + t 0))
    rw [← step_eq hg, ← step_eq hg, ht i, ht 0])

theorem upper_inward (hg : e.generated) (hne : ∀ t, e.η t ≠ 0) {m : ℕ} (h : MulP e m) (s : ℝ) (z : ℂ) :
    ¬ Vis (e.inward s).W (m + 2) z := by
  rintro ⟨t, htm, ht⟩
  refine h.upper _ (hne (s + t 0)) ⟨fun i => s + t i, fun i j hij => ?_, fun i => vis_plane hg ht i⟩
  have : (t i : ℝ) < t j := htm hij
  show s + (t i : ℝ) < s + t j
  linarith

theorem rim_inward (hg : e.generated) (hne : ∀ t, e.η t ≠ 0) {m : ℕ} (h : MulP e m) (s : ℝ) {z : ℂ} (hz : z ∈ circle)
    (hz0 : z ≠ cis ((e.inward s).W 0)) : ¬ Vis (e.inward s).W (m + 1) z := by
  rintro ⟨t, htm, ht⟩
  have hA := N28_1Fin.inward_allGen hg s
  have hpos : ∀ i, 0 < t i := fun i => pos_iff_ne_zero.2 fun h0 => hz0 (by
    rw [← ht i, h0, tip_zero hA])
  have hmem := N28_1Fin.trace_of_tip_circle hg (s := s) (v := t 0) (by rw [ht 0]; exact hz)
  obtain ⟨u, hu, hue⟩ := hmem.resolve_left (hne _)
  let t' : Fin (m + 2) → ℝ := Fin.cons u fun i => s + t i
  have hlt : ∀ i, u < s + t i := fun i => by
    have : (0 : ℝ) < t i := hpos i
    have := mem_Iic.1 hu
    linarith
  refine h.upper _ (hne (s + t 0)) ⟨t', fun i j hij => ?_, fun i => ?_⟩
  · induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => exact absurd hij (lt_irrefl _)
      | succ j => simpa [t'] using hlt j
    | succ i =>
      induction j using Fin.cases with
      | zero => exact absurd hij (by simp)
      | succ j =>
        have : (t i : ℝ) < t j := htm (Fin.succ_lt_succ_iff.1 hij)
        simpa [t'] using this
  · induction i using Fin.cases with
    | zero => simpa [t'] using hue
    | succ i => simpa [t'] using vis_plane hg ht i

/-- **The disk statement at all early cuts.** -/
theorem mul_inward (hg : e.generated) (hne : ∀ t, e.η t ≠ 0) {m : ℕ} (h : MulP e m) :
    ∃ s₀, ∀ s ≤ s₀, Mul (e.inward s).W m := by
  obtain ⟨y, hy, t, htm, ht⟩ := h.reach
  have h1 : ∀ᶠ u in atBot, e.η u ≠ y := (hg 0).1.eventually_ne hy.symm
  obtain ⟨s₀, hs₀⟩ := eventually_atBot.1 h1
  refine ⟨s₀, fun s hs => ⟨fun z _ _ => upper_inward hg hne h s z, ?_, fun z hz hz0 => rim_inward hg hne h s hz hz0⟩⟩
  have hlt : ∀ i, s < t i := fun i => by
    by_contra hc
    exact hs₀ (t i) ((not_lt.1 hc).trans hs) (ht i)
  have hytr : y ∉ e.trace s := by
    rintro (h0 | ⟨u, hu, hue⟩)
    · exact hy h0
    · exact hs₀ u ((mem_Iic.1 hu).trans hs) hue
  let v : Fin (m + 1) → ℝ≥0 := fun i => (t i - s).toNNReal
  have hv : ∀ i, s + (v i : ℝ) = t i := fun i => by
    rw [Real.coe_toNNReal _ (sub_nonneg.2 (hlt i).le)]; ring
  have hst : ∀ i, e.inv s (pt (radialTip (e.inward s).W (v i))) = pt y := fun i => by
    rw [step_eq hg, hv, ht i]
  have hD : ∀ i, radialTip (e.inward s).W (v i) ∈ D := fun i =>
    (N28_1Fin.closure_D_cases (N28_1Fin.tip_closure hg s (v i))).resolve_right fun hc => hytr (by
      have := N28_1Fin.trace_of_tip_circle hg hc
      rwa [hv, ht i] at this)
  have hat := (N24_5Ray.atTip_of_generated hg s).1
  refine ⟨_, hD 0, fun h0 => ?_, v, fun i j hij => ?_, fun i => ?_⟩
  · have := hst 0
    rw [h0, hat.2.1] at this
    exact OnePoint.infty_ne_coe _ this
  · exact (Real.toNNReal_lt_toNNReal_iff (sub_pos.2 (hlt j))).2 (sub_lt_sub_right (htm hij) _)
  · exact OnePoint.coe_injective (hat.1.1.2.2.1.injOn (mem_image_of_mem pt (hD i)) (mem_image_of_mem pt (hD 0))
      ((hst i).trans (hst 0).symm))

/-- **`InwardStep` holds.** -/
theorem inwardStep : InwardStep := by
  intro q ρ μ m hq hρ h
  have hP := wp_law' μ hq hρ
  have := hP.1
  obtain ⟨S, hS, hSm⟩ := exists_mul_set m
  have hreg := wp_reg μ hq hρ
  let P := wpLaw q ρ μ
  let B : Set PlaneRay := {a | (a.inward 0).W ∉ S}
  have hB : MeasurableSet B := (measurable_inwardWall 0) hS.compl
  let C : ℕ → Set PlaneRay := fun n => (fun a => a.viewedAt (-(n : ℝ))) ⁻¹' B
  have hCm : ∀ n, MeasurableSet (C n) := fun n => N24_5.measurable_viewedAt _ hB
  have hPC : ∀ n, P (C n) = P B := fun n => by
    rw [← Measure.map_apply (N24_5.measurable_viewedAt _) hB]
    exact congrArg (fun Q : Measure PlaneRay => Q B) (hP.2.2 (-(n : ℝ))).1
  have hmem : ∀ n a, a ∈ C n ↔ (a.inward (-(n : ℝ))).W ∉ S := fun n a => by
    show ((a.viewedAt (-(n : ℝ))).inward 0).W ∉ S ↔ _
    rw [N24_5Scale.inward_viewedAt, zero_add]
  let U : ℕ → Set PlaneRay := fun n => ⋃ k ≥ n, C k
  have hU : Antitone U := fun a b hab => biUnion_subset_biUnion_left fun k hk => le_trans hab hk
  have hUm : ∀ n, MeasurableSet (U n) := fun n => .iUnion fun k => .iUnion fun _ => hCm k
  have hzero : P (⋂ n, U n) = 0 := by
    refine measure_mono_null (t := {a | ¬ ∃ N : ℕ, ∀ n ≥ N, a ∉ C n}) (fun a ha hc => ?_) (ae_iff.1 ?_)
    · obtain ⟨N, hN⟩ := hc
      obtain ⟨k, hk⟩ := mem_iUnion.1 (mem_iInter.1 ha N)
      obtain ⟨hk1, hk2⟩ := mem_iUnion.1 hk
      exact hN k hk1 hk2
    · filter_upwards [hreg, h] with a ha hma
      obtain ⟨s₀, hs₀⟩ := mul_inward ha.1 ha.2.2 hma
      obtain ⟨N, hN⟩ := exists_nat_ge (-s₀)
      refine ⟨N, fun n hn hc => (hmem n a).1 hc ?_⟩
      have h2 : (N : ℝ) ≤ n := by exact_mod_cast hn
      exact (hSm _ (N28_1Fin.inward_allGen ha.1 _)).2 (hs₀ _ (by linarith))
  have hlim : Tendsto (fun n => P (U n)) atTop (𝓝 0) := by
    rw [← hzero]
    exact tendsto_measure_iInter_atTop (fun n => (hUm n).nullMeasurableSet) hU ⟨0, measure_ne_top _ _⟩
  have hPB : P B = 0 := le_antisymm (ge_of_tendsto' hlim fun n => by
    rw [← hPC n]
    exact measure_mono (subset_biUnion_of_mem (u := C) (mem_Ici.2 le_rfl))) bot_le
  have h3 : ∀ᵐ a ∂P, ¬ (a.inward 0).W ∉ S := measure_eq_zero_iff_ae_notMem.1 hPB
  filter_upwards [h3, hreg] with a h4 h5
  exact (hSm _ (N28_1Fin.inward_allGen h5.1 0)).1 (not_not.1 h4)

end IGBlueprint.Lib.N38_6Fin
