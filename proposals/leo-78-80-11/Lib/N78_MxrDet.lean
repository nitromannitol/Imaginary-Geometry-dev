import IGBlueprint.Lib.N78_1FinWrdB
import IGBlueprint.Lib.N27_3K1Fib
import IGBlueprint.Lib.N37_4FinGau
import IGBlueprint.Lib.N9_5FinField
import IGBlueprint.Lib.N25_6TerminalLocalField
import IGBlueprint.Lib.N24_2FinInit
import IGBlueprint.Lib.N4_1CorrA
import IGBlueprint.Lib.N7_1Field
import IGBlueprint.Lib.N79_2Collar

/-! # Node 78.1, `chamber_markov`: the field in one chamber, for a fixed datum

`ChamberChart`: the word of the other group, unchanged. `chamber_law`: a law `κ` on fields has the characters with the mean `regular hWin g` and the
Green form of the open set `A`. Then in the chart `ψ` of a component of `A` the field has the law of the word `v`. The function `g` need not be
harmonic in the other components. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.E3
open IGBlueprint

/-- The chamber `ψ '' H` of `A` in the chart `ψ`, with the harmonic function `g` of the field off the local set: its
boundary values, pulled back with the turning of the chart, are those of the word `v`. -/
def ChamberChart (q : ℝ) (A : Set ℂ) (g : ℂ → ℝ) (ψ : ℂ → ℂ) (α : ℂ → ℝ) (v : Word) : Prop :=
  IsOpen A ∧ A ⊆ H ∧ (∃ u ∈ A, ψ '' H = connectedComponentIn A u) ∧ DifferentiableOn ℂ ψ H ∧ InjOn ψ H ∧
    Lift H ψ α ∧ v.ordered ∧ (∀ φ : HTest, regular hWin g φ = ∫ u, g u * φ u) ∧
    ∀ u ∈ H, g (ψ u) - chi q * α u = v.mean q u

end IGBlueprint.E3

namespace IGBlueprint.Lib.N78_Mxr
open IGBlueprint IGBlueprint.Lib LQGMetric SupercriticalConformalCovariance

variable {q : ℝ} {A : Set ℂ} {g : ℂ → ℝ} {ψ : ℂ → ℂ} {α : ℂ → ℝ} {v : Word}

/-- The function `g` is harmonic in the chamber: in the chart it is the mean of the word and the turning. -/
theorem harm (hd : DifferentiableOn ℂ ψ H) (hi : InjOn ψ H) (hl : Lift H ψ α) (hm : ∀ u ∈ H, g (ψ u) - chi q * α u = v.mean q u) :
    Harmonic (ψ '' H) g := by
  have oH : IsOpen H := hWin.isOpen
  have hF : IsConformalBijection ψ H (ψ '' H) := ⟨hd, hi.bijOn_image⟩
  have hI := InteractingSLE.isConformalBijection_invFunOn oH hF
  have oC : IsOpen (ψ '' H) := (QuantumZipper.CA.univalentOPH_target oH hd hi) ▸ (QuantumZipper.CA.univalentOPH oH hd hi).open_target
  have h1 : InnerProductSpace.HarmonicOnNhd (fun u => v.mean q u + chi q * α u) H := fun z hz =>
    ((N4_1.mean_spec' q v).1 z hz).add ((N4_1.harmonicOnNhd_lift oH hd hl z hz).const_smul (c := chi q))
  intro w hw
  have h2 := N4_1.harmonicAt_comp (h1 _ (hI.2.mapsTo hw)) (hI.1.analyticAt (oC.mem_nhds hw))
  refine (InnerProductSpace.harmonicAt_congr_nhds ?_).2 h2
  filter_upwards [oC.mem_nhds hw] with y hy
  have h3 := hm _ (hI.2.mapsTo hy)
  rw [Function.invFunOn_eq hy] at h3
  show g y = v.mean q _ + chi q * α _
  linarith

/-- **The field in one chamber.** -/
theorem chamber_law (hc : E3.ChamberChart q A g ψ α v) {κ : Measure HField} [IsProbabilityMeasure κ]
    (hG : ∀ φ : HTest, ∫ T, cis (T φ) ∂κ = charGaussian (regular hWin g φ) (greenCov A φ φ)) :
    κ.map (coordField hWin ψ α (chi q)) = v.field q := by
  obtain ⟨hA, hAH, ⟨u, -, hC⟩, hd, hi, hl, -, hr, hm⟩ := hc
  have hgh := harm hd hi hl hm
  let W : Window := ⟨A, hA⟩
  let C : Window := ⟨ψ '' H, hC ▸ hA.connectedComponentIn⟩
  have hWU : W ≤ hWin := hAH
  have hCW : C ≤ W := by
    show ψ '' H ⊆ A
    rw [hC]; exact connectedComponentIn_subset _ _
  have hCU : C ≤ hWin := hCW.trans hWU
  have hsp : IsOpen (points W \ points C) := by
    show IsOpen (A \ ψ '' H)
    rw [hC]; exact N24_2Fin.isOpen_diff_comp hA u
  have hF : IsConformalBijection ψ hWin C := ⟨hd, hi.bijOn_image⟩
  have hrep : ∀ φ : Test C, restrictField C (regular hWin g) φ = ∫ z, g z * φ z := fun φ => by
    rw [N37_4Fin.part_apply hCU, hr, InteractingSLE.GFF.coe_testIncl hCU]
  have h1 : κ.map (restrictField C) = gffLaw C g := by
    refine (N37_4Fin.law_part (A := W) (h := fun T => T) N7_1F.hWin_adm hWU measurable_id hG hCW hsp ⟨g, hgh, fun φ _ => hrep φ⟩).trans
      (N79_2.gffLaw_congr fun z hz => ?_)
    exact N26_2.hvalue_eq C.isOpen subset_rfl hgh (fun φ _ => hrep φ) hz
  have hg : ContinuousOn g (points C) := fun z hz => (hgh z hz).1.continuousAt.continuousWithinAt
  have ha : ContinuousOn (fun z => -chi q * α z) (points hWin) := continuousOn_const.mul hl.1
  have h2 : coordField hWin ψ α (chi q) = pullAdd hWin ψ (fun z => -chi q * α z) ∘ (restrictField C : HField → Fld C) :=
    funext fun T => (N25_6.pullAdd_restrict_domain hCU hd hi hF.2.mapsTo ha T).symm
  rw [h2, ← Measure.map_map (N9_5Fin.meas_pull hF ha) (N2_3R.measurable_restrictField hCU), h1,
    N9_5Fin.pull_law (InteractingSLE.GFF.zbAdmissible_mono hCU N7_1F.hWin_adm) N7_1F.hWin_adm hF hg ha]
  exact N79_2.gffLaw_congr fun z hz => by rw [← hm z hz]; ring

end IGBlueprint.Lib.N78_Mxr
