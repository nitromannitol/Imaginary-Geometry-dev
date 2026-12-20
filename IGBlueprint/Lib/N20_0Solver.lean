import IGBlueprint.Lib.N20_0RecordWord
import IGBlueprint.Lib.N20_0RandomGap
import IGBlueprint.Lib.N20_0GapAllCuts
import IGBlueprint.Lib.N20_0Sample

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal Real ENNReal

namespace IGBlueprint.Lib.N20_0

open OneLaw OneRad RMk RadTransfer N20_1R QuantumZipper.RS

/-- Identification with the canonical radial solver at a single reciprocal cut.
The initial word may vary from sample to sample. -/
theorem inward_eq_canonical {q ρ μ : ℝ} (hρ : -2 < ρ) {a : PlaneRay} {s : ℝ}
    {b : CPath} (hs : (a.inward s).solves q (-μ) (a.initial ρ s) (fun t => canonBM0 t b))
    (hfin : (2 * π - a.X s, b) ∈ canonicalGapEvent q ρ (-μ)) :
    a.inward s = Sh (-(2 * π)) (radProc q ρ (-μ) (a.w s) (2 * π - a.X s) canonBM0 b) := by
  let x := 2 * π - a.X s
  let r := Sh (2 * π) (a.inward s)
  have hsol : r.solves q (-μ) (CircleWord.one (a.w s) (a.w s + x) ρ) (fun t => canonBM0 t b) := by
    change (a.inward s).solves q (-μ) (a1 (a.w s) (a.v s) ρ 1) _ at hs
    change r.solves q (-μ) (a1 (a.w s) (a.w s + x) ρ 0) _
    rw [show a.w s + x = a.v s + 2 * π by unfold PlaneRay.v; dsimp [x]; ring]
    apply (solves_iff _ _ _ _).2
    have hn := (solves_iff _ _ _ _).1 hs
    -- The shifted raw force coordinate moves by one full turn.
    refine (NF_Sh (r := a.inward s) (k := 0) (k' := 1) (c := 2 * π)
      (d := 0) (v := a.v s + 2 * π) (by push_cast; ring)).2 ?_
    unfold NF at hn ⊢
    refine ⟨hn.1, fun t ht => ?_⟩
    obtain ⟨h1, h2, ⟨h3, h4⟩, h5⟩ := hn.2 t ht
    exact ⟨h1, h2, ⟨h3, by linarith⟩, h5⟩
  have g1 := goodGap_of_solves hρ hsol
  have g2 := goodGap_of_canonicalGapEvent hρ hfin
  have e1 := gapEq_of_goodGap g1 (canonBM0_zero b)
  have e2 := gapEq_of_goodGap g2 (canonBM0_zero b)
  have z1 := goodGap_zero g1 (canonBM0_zero b)
  have z2 := goodGap_zero g2 (canonBM0_zero b)
  have hcon := GapContraction.gapContraction q ρ (-μ) hρ.le _ _ _ e1 e2
  have hG : (fun t => r.V 0 t - r.W t) = gapPath q ρ (-μ) x canonBM0 b := by
    funext t
    have hh := hcon 0 t bot_le
    rw [z1, z2, sub_self, abs_zero, mul_zero] at hh
    exact sub_eq_zero.1 (abs_nonpos_iff.1 hh)
  have he : r = radProc q ρ (-μ) (a.w s) x canonBM0 b := by
    rw [eq_build_of_solves hρ hsol, hG, radProc, if_pos hfin.1]
  rw [← he]
  exact (Sh_Sh (2 * π) (a.inward s)).symm

def planeSolver (q ρ μ : ℝ) (p : PlaneRecord × CPath) : Radial :=
  Sh (-(2 * π)) (radProc q ρ (-μ) (planeMarks p.1).1 (planeMarks p.1).2 canonBM0 p.2)

set_option maxHeartbeats 1000000 in
theorem measurable_planeSolver {q ρ μ : ℝ} (hq : 0 < q) (hρ : -2 < ρ) :
    Measurable (planeSolver q ρ μ) := by
  have hr : Measurable (fun p : (ℝ × ℝ) × CPath => radProc q ρ (-μ) p.1.1 p.1.2 canonBM0 p.2) :=
    measurable_radProc2 (μ := -μ) measurable_canonBM0 continuous_canonBM0 hq hρ
  have hp : Measurable (fun p : PlaneRecord × CPath => (planeMarks p.1, p.2)) :=
    (measurable_planeMarks.comp measurable_fst).prodMk measurable_snd
  change Measurable (Sh (-(2 * π)) ∘ ((fun p : (ℝ × ℝ) × CPath => radProc q ρ (-μ) p.1.1 p.1.2 canonBM0 p.2) ∘
    (fun p : PlaneRecord × CPath => (planeMarks p.1, p.2))))
  exact (measurable_Sh (-(2 * π))).comp (hr.comp hp)

/-- The measurable solver kernel agrees with the frozen reciprocal radial law
on all legal observed records, including either endpoint as initial gap. -/
theorem planeSolver_kernel_eq {q ρ μ : ℝ} (hρ : -2 < ρ) {W : Measure CPath}
    [IsProbabilityMeasure W] (hB : IsBrownianReal canonBM0 W) {z : PlaneRecord} (hz : z ∈ legalPlaneRecord ρ) :
    W.map (fun b => planeSolver q ρ μ (z,b)) = radial q (-μ) z.2.2 := by
  have he := eq_reciprocal_of_mem hz.1
  have hx : headV z.2.2 + 2 * π - z.2.2.w ∈ Icc 0 (2 * π) := hz.2
  conv_rhs => rw [he, reciprocal_radial_eq_map q ρ (-μ) _ _ hρ hx]
  unfold planeSolver
  change W.map (fun b => Sh (-(2 * π)) (radProc q ρ (-μ) z.2.2.w (headV z.2.2 + 2 * π - z.2.2.w) canonBM0 b)) = _
  change W.map (Sh (-(2 * π)) ∘ radProc q ρ (-μ) z.2.2.w (headV z.2.2 + 2 * π - z.2.2.w) canonBM0) = _
  rw [← Measure.map_map (measurable_Sh _) (measurable_radProc measurable_canonBM0 continuous_canonBM0 hρ)]
  congr 1
  exact kern_eq hρ hx hB measurable_canonBM0 continuous_canonBM0 canonBM0_zero _

end IGBlueprint.Lib.N20_0
