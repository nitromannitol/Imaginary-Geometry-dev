import IGBlueprint.Lib.N78_MthAre
import IGBlueprint.Lib.N78_McoCon
import IGBlueprint.Lib.N27_1RayMarginal
import IGBlueprint.Lib.N27_3_CandRep

/-!
# Node 78.1, thin seed lines: from the plane to the half-plane

`stage_thin`: the stages of a complete seed line are stopped whole-plane rays up to an absolutely continuous change of the law, so they are thin.
`seedThin_of_plane`: a seed line ends outside the half-plane, so on a compact set it is one stage.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N78_Mth

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib
open IGBlueprint.Lib.N78_Mco (nearSet ThinIn)

theorem ThinPl.insert_zero {A : Set ℂ} (h : ThinPl A) : ThinPl (insert 0 A) := fun R => by
  obtain ⟨α, C, hα, h1⟩ := h R
  refine ⟨min α 1, |C| + π, lt_min hα one_pos, fun ε hε => ?_⟩
  have hs : nearSet (closedBall 0 R) (insert 0 A) ε ⊆ closedBall 0 ε ∪ nearSet (closedBall 0 R) A ε := by
    rintro z ⟨hz, y, rfl | hy, hd⟩
    · exact Or.inl hd
    · exact Or.inr ⟨hz, y, hy, hd⟩
  refine (measure_mono hs).trans ((measure_union_le _ _).trans ((add_le_add (vol_ball ε hε.1.le).le (h1 ε hε)).trans ?_))
  have e1 : ε ^ α ≤ ε ^ min α 1 := Real.rpow_le_rpow_of_exponent_ge hε.1 hε.2 (min_le_left _ _)
  have e2 : ε ^ 2 ≤ ε ^ min α 1 := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hε.1 hε.2 ((min_le_right _ _).trans (by norm_num))
  have e3 : C * ε ^ α ≤ |C| * ε ^ min α 1 :=
    (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.rpow_nonneg hε.1.le _)).trans (mul_le_mul_of_nonneg_left e1 (abs_nonneg C))
  have e4 : 0 ≤ ε ^ min α 1 := Real.rpow_nonneg hε.1.le _
  calc _ ≤ ENNReal.ofReal (π * ε ^ min α 1) + ENNReal.ofReal (|C| * ε ^ min α 1) :=
        add_le_add (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left e2 Real.pi_pos.le)) (ENNReal.ofReal_le_ofReal e3)
    _ = _ := by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring

/-- **The stopped rays of a proper window are thin.** -/
theorem stage_thin (hS : PlaneOneStep) {q : ℝ} (hq : flowing q) {U V : Window} {m : ℂ → ℝ} (hU : properData U m) (hV : exitWindow V U) :
    ∀ᵐ a ∂(exitJoint (Seed.flow q 0 0) m V U).map Prod.fst, ThinPl (insert 0 (range a.η)) := by
  refine N27_1.RayMarginal.ae_exitRay_of_rayLaw (N27_3.candidateRep_exit (good_flow hq) hU hV) ?_
  filter_upwards [plane_thin hS hq] with e he n
  refine (he.mono ?_).insert_zero
  rintro _ ⟨t, rfl⟩
  exact ⟨_, rfl⟩

/-- All stages of a seed line are thin. -/
theorem seed_stage (hS : PlaneOneStep) {q : ℝ} (hq : flowing q) (w : Word) {z : ℂ} (hz : z ∈ H) (θ : ℝ) :
    ∀ᵐ h ∂w.field q, ∀ n, ThinPl (insert 0 (range (seedLine q w z θ h n).η)) := by
  have hU := N78_Msp.seen_proper q θ w hz
  have hE := N25_1Fin.exitLaws_of N30_2Fin.h22 (good_flow hq) hU
  have h1 : ∀ᵐ x ∂maximal (Seed.flow q 0 0) (around hWin z) (seenMean q θ w z), ∀ n, ThinPl (insert 0 (range (x.1 n).η)) := by
    refine ae_all_iff.2 fun n => ?_
    have h2 := stage_thin hS hq hU (hE.ex.1 n).1
    rw [← (hE.max.2.2 n).2] at h2
    exact ae_of_ae_map (hE.max.2.2 n).1 (ae_of_ae_map measurable_fst.aemeasurable h2)
  have hs := (N78_Msp.seedLine_all hq w hz θ).2
  rw [← hs.2] at h1
  exact ae_of_ae_map hs.1 h1

/-- **`SeedThinStep` from the one-point estimate in the plane.** -/
theorem seedThin_of_plane (hS : PlaneOneStep) : N78_Mco.SeedThinStep := by
  intro q hq w z hz θ
  have hz' : ∀ i : Fin 1, (fun _ => z) i ∈ H := fun _ => hz
  have h1 := (N30_2FinG.ae_rays (N78_Mco.samplesH (w := w) (θ := fun _ : Fin 1 => θ) hq hz')).2
  have h2 := N78_Mco.escapesH (w := w) (θ := fun _ : Fin 1 => θ) hq hz'
  rcases h2 with h2 | h2
  · exact absurd h2 N25_6Fin.hWin_ne_top
  filter_upwards [seed_stage hS hq w hz θ, N78_Mco.seed_trace (w := w) (θ := θ) hq hz, h1, h2] with h a b c d
  have hrg := c 0
  intro K hK hKH
  obtain ⟨δ, hδ, hδH⟩ := hK.exists_cthickening_subset_open QuantumZipper.isOpen_H hKH
  obtain ⟨n, hn⟩ := N30_5Fin.range_local hrg (d 0 rfl) (L := cthickening δ K) hδH hK.cthickening
  obtain ⟨α, C, hα, hC⟩ := (a n).thinIn_on z (B := (seedCurve q w z θ h).finiteTrace) hK ⟨δ, hδ, fun y ⟨hy, hyL⟩ => by
    have h3 := hn ⟨((Set.ext_iff.1 b y).1 ⟨hy, hδH hyL⟩).1, hyL⟩
    rw [hrg.geometry_trace] at h3
    exact image_mono (insert_subset_insert (image_subset_range _ _)) h3⟩
  exact ⟨α, C, hα, hC⟩

end IGBlueprint.Lib.N78_Mth
