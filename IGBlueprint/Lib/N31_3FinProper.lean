import IGBlueprint.Lib.N31_3FinDefs
import IGBlueprint.Lib.N30_1FinFamily
import IGBlueprint.Lib.N26_3FinPropRec

/-!
# Node 31.3: continuity in the seed passes to a proper domain

`traceShiftProper_of`: near `w` all windows `B + v n` lie in one window `O` inside the domain. There the field is coupled with
a plane field which has the same local field up to the period, so the almost sure convergence in the plane holds in the domain.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N31_3Fin

open IGBlueprint IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_8Prop
open IGBlueprint.Lib.N28_2Fin (exists_conditional_sample)

variable {p : Seed} {U B O : Window} {z w : ℂ} {c : ℝ}

theorem lf_top (g : PlaneField) :
    lf p ⊤ B z c g = reduceField p.r (restrictField B (moveField (⊤ : Window) z c g)) := by
  unfold lf
  have h : around ⊤ z = ⊤ := ite_eq_left rfl
  rw [h]

/-- One window for all close seeds. -/
theorem exists_common (hB : insideCompactly B (around U w)) (hne : (points B).Nonempty) {v : ℕ → ℂ} (hv : Tendsto v atTop (𝓝 w)) :
    ∃ O : Window, insideCompactly O U ∧ (points O).Nonempty ∧ (∀ b ∈ points B, b + w ∈ points O) ∧
      ∃ N, ∀ n ≥ N, ∀ b ∈ points B, b + v n ∈ points O := by
  set K : Set ℂ := (fun b => b + w) '' closure (points B) with hK
  have hKc : IsCompact K := hB.1.image (continuous_id.add continuous_const)
  have hKU : K ⊆ points U := by
    rintro _ ⟨b, hb, rfl⟩
    exact N25_1Fin.mem_around.1 (hB.2 hb)
  obtain ⟨δ, hδ, hδU⟩ := hKc.exists_cthickening_subset_open U.isOpen hKU
  let O : Window := ⟨thickening δ K, isOpen_thickening⟩
  have h1 : ∀ b ∈ points B, b + w ∈ points O := fun b hb =>
    self_subset_thickening hδ K ⟨b, subset_closure hb, rfl⟩
  have hcl : closure (points O) ⊆ cthickening δ K := closure_thickening_subset_cthickening δ K
  refine ⟨O, ⟨hKc.cthickening.of_isClosed_subset isClosed_closure hcl, hcl.trans hδU⟩, ⟨_, h1 _ hne.some_mem⟩, h1, ?_⟩
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hv δ hδ
  refine ⟨N, fun n hn b hb => mem_thickening_iff.2 ⟨b + w, ⟨b, subset_closure hb, rfl⟩, ?_⟩⟩
  rw [dist_add_left]
  exact hN n hn

/-- The local fields seen from one seed agree for coupled fields. -/
theorem lf_eq (hp : p.good) (hOU : O ≤ U) (hne : (points O).Nonempty) (hz : ∀ b ∈ points B, b + z ∈ points O)
    {h : Fld U} {g : PlaneField} (e : pfp p O g = pfp p O h) : lf p U B z c h = lf p ⊤ B z c g := by
  obtain ⟨N, hN⟩ := fields_rel hp hne e
  rw [lf_top]
  exact N30_1Fin.read_same' hOU (fun b hb => N25_1Fin.mem_around.2 (hOU (hz b hb))) hz hN c

theorem isProb_gffLaw {m : ℂ → ℝ} (hm : properMean U m) : IsProbabilityMeasure (gffLaw U m) := by
  have hmc : ContinuousOn m (points U) := fun w hw => (hm.2.2.2 w hw).1.continuousAt.continuousWithinAt
  exact (N25_2.gff_gffLaw hm.1.2 (hmc.locallyIntegrableOn U.isOpen.measurableSet)).1

/-- **Continuity in the seed, in a proper domain.** -/
theorem traceShiftProper_of (hT : TraceShift) : TraceShiftProper := by
  intro p hp U m hm B G hG hne c w v hB hv
  obtain ⟨O, hO, hOne, hw, N, hN⟩ := exists_common hB hne hv
  have hOU : O ≤ U := subset_closure.trans hO.2
  obtain ⟨φ, hφ, hconv⟩ := hT p hp B G hG c w (fun n => v (n + N)) (hv.comp (tendsto_add_atTop_nat N))
  refine ⟨fun l => φ l + N, fun i j hij => Nat.add_lt_add_right (hφ hij) N, ?_⟩
  have := isProb_gffLaw hm
  have := isProb_plaw hp
  obtain ⟨J, hJ, hJ1, hJ2, hJe, hJx, -⟩ := exists_conditional_sample (gffLaw U m) (plaw p)
    (measurable_pfp hp hOne hOU).aemeasurable (measurable_pfp hp hOne le_top) (pfp_ac hp hm.1 hm.2.2.2 hO hOne)
  refine (hJx (fun y => directedLimit atTop (fun l => G (lf p U B (v (φ l + N)) c y.1)) (G (lf p U B w c y.1))) ?_).mono
    fun x ⟨_, hx⟩ => hx
  filter_upwards [hJe, ae_of_ae_map measurable_snd.aemeasurable (hJ2.ae_le hconv)] with y h1 h2
  rw [lf_eq hp hOU hOne hw h1]
  simp only [lf_eq hp hOU hOne (hN _ (Nat.le_add_left _ _)) h1]
  exact h2

end IGBlueprint.Lib.N31_3Fin
