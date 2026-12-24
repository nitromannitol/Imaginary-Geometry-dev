import IGBlueprint.S30Observation
import IGBlueprint.Lib.N30_2FinFPlane
import IGBlueprint.Lib.N30_5FinMkCovB
import IGBlueprint.Lib.N32_3FinSpA

/-!
# P7: tests of mass one with small variance off the explored set, in the plane

The tests are sums of separated bumps in annuli about the seeds. They do not depend on the
sample. A positive request has observed a continuum through its seed, so every small circle
about that seed meets the explored set, and the variance of such a test off that set is small.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology Metric

namespace IGBlueprint.PrintedIV

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N25_1Fin IGBlueprint.Lib.N30_2FinG
  IGBlueprint.Lib.N30_2AnnulusTests IGBlueprint.Lib.N30_2AnnulusSequence LQGMetric

variable {n m : ℕ} {Ω : Type} [MeasurableSpace Ω] {d : Survey n}

private theorem p7_exists_test (U : Window) (hU : U = ⊤) (z : ℂ) (k N : ℕ) :
    ∃ a : ℝ, 0 < a ∧ ∃ φ : TestC, (∃ ψ : Test U, (ψ : ℂ → ℝ) = φ) ∧
      tsupport φ ⊆ {w : ℂ | ‖w - z‖ ∈ Ioo a (1 / ((k : ℝ) + 1))} ∧ (∫ w, φ w) = 1 ∧
      (2 * Real.pi) ^ 3 * (∫ w, (φ w * ‖w - z‖) ^ 2) ≤ annulusVarianceBound N := by
  obtain ⟨a, ha, -, φ, hS, -, hM, hQ⟩ := exists_normalized_annulus_test (U := ⊤) z
    (Nat.succ_pos N) (r := 1 / ((k : ℝ) + 1)) (by positivity) (subset_univ _)
  refine ⟨a, ha, φ, ?_, hS, hM, ?_⟩
  · subst hU
    exact ⟨φ, rfl⟩
  · have h := mul_le_mul_of_nonneg_left hQ (by positivity : (0 : ℝ) ≤ (2 * Real.pi) ^ 3)
    unfold annulusVarianceBound
    push_cast at h
    refine h.trans_eq ?_
    ring

/-- On the whole plane there is one fixed sequence of tests of mass one such that, almost
surely, some of them have arbitrarily small variance off the explored set. -/
theorem p7_small_tests (P : Measure Ω) (r : SurveyRun d m Ω) (hr : r.legal P) (hU : d.b.U = ⊤) :
    ∃ T : ℕ → Test d.b.U, (∀ j, mass (T j) = 1) ∧
      ∀ᵐ x ∂P.restrict r.positive, ∀ δ : ℝ, 0 < δ →
        ∃ j, greenCov (points (r.complement x)) (T j) (T j) < δ := by
  set c : ℕ → ℂ := fun i => if h : i < n then d.z ⟨i, h⟩ else 0 with hc
  choose a ha φ hψ hS hM hQ using fun j : ℕ =>
    p7_exists_test d.b.U hU (c j.unpair.1) j.unpair.2.unpair.1 j.unpair.2.unpair.2
  choose T hT using hψ
  refine ⟨T, fun j => ?_, ?_⟩
  · show (∫ w, T j w) = 1
    rw [hT]
    exact hM j
  have hs : d.samples P r.h r.γ := hr.1
  have hf := hs.2.2.2
  have hsm : AEMeasurable r.s P := by
    rcases hr.2 with h | h
    exacts [h.1, h.1.1]
  have hseed : MeasurableSet {q : Request n | q.atCut = .seed} :=
    ⟨{p | p.2.1 = .seed}, (measurable_fst.comp measurable_snd) N30_2Rec.measurableSet_seed, rfl⟩
  have hpos : NullMeasurableSet r.positive P := by
    have h1 : MeasurableSet {s : Schedule n m | Schedule.positive s} := by
      have e : {s : Schedule n m | Schedule.positive s} =
          ⋃ i, (fun s : Schedule n m => s i) ⁻¹' {q : Request n | q.atCut = .seed}ᶜ := by
        ext s
        simp [Schedule.positive]
      rw [e]
      exact MeasurableSet.iUnion fun i => measurable_pi_apply i hseed.compl
    exact hsm.nullMeasurableSet_preimage h1
  rw [ae_restrict_iff'₀ hpos]
  filter_upwards [N30_5FinMkCov.ae_adm hs, ae_nontrivial h21 hs.1 hf hU, (ae_rays hs).2]
    with x hadm h4 h5 hx δ hδ
  by_cases hne : (points (r.complement x)).Nonempty
  swap
  · refine ⟨0, ?_⟩
    have h0 : greenCov (points (r.complement x)) (φ 0) (φ 0) = 0 :=
      N32_3FinSp.gc_zero (A := r.complement x) (ρ := φ 0) (hadm m (r.s x) hx)
        fun z hz => absurd ⟨z, hz⟩ hne
    rw [hT, h0]
    exact hδ
  obtain ⟨i, hi⟩ := hx
  obtain ⟨K, hKc, hK, hzK, ⟨w, hw, hwne⟩, hsub⟩ :=
    seen_continuum (h5 (r.s x i).label) (h4 _) hi
  set l := (r.s x i).label with hl
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (dist_pos.2 hwne)
  obtain ⟨N, hN⟩ := (tendsto_annulusVarianceBound.eventually_lt_const hδ).exists
  set j := Nat.pair l.val (Nat.pair k N) with hj
  have h1 : j.unpair.1 = l.val := by simp [hj]
  have h2 : j.unpair.2.unpair.1 = k := by simp [hj]
  have h3 : j.unpair.2.unpair.2 = N := by simp [hj]
  have hcl : c j.unpair.1 = d.z l := by simp [hc, h1, l.isLt]
  refine ⟨j, ?_⟩
  have hA : Anch (r.complement x) := by
    refine (anch_compl_at hKc hK hzK ⟨w, hw, hwne⟩).mono fun v hv hvK => ?_
    have h6 : v ∈ points (Schedule.outside d.b.U d.z (r.γ x) (r.s x)) := hv
    rw [points_outside] at h6
    exact h6.2 (subset_closure (mem_iUnion.2 ⟨i, hsub hvK⟩))
  have hS' := hS j
  have hQ' := hQ j
  rw [hcl, h2] at hS'
  rw [hcl, h3] at hQ'
  have hcross : ∀ s ∈ Ioo (a j) (1 / ((k : ℝ) + 1)), ∃ v ∈ sphere (d.z l) s,
      v ∉ (r.complement x : Set ℂ) := fun s hs' => by
    obtain ⟨v, hv, hvK⟩ := exists_sphere_mem_of_connected hK.isPreconnected hzK ⟨w, hw, hk.le⟩
      ((ha j).le.trans hs'.1.le) hs'.2.le
    refine ⟨v, hv, fun h => ?_⟩
    have h6 : v ∈ points (Schedule.outside d.b.U d.z (r.γ x) (r.s x)) := h
    rw [points_outside] at h6
    exact h6.2 (subset_closure (mem_iUnion.2 ⟨i, hsub hvK⟩))
  rw [hT]
  exact ((N30_2FinF.cov_le hA hne (φ j) (ha j) hS' hcross).trans hQ').trans_lt hN

end IGBlueprint.PrintedIV
