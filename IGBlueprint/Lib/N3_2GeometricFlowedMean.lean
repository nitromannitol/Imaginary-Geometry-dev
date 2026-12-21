import IGBlueprint.Lib.N3_2GlobalAdjacent
import InteractingSLE.Spec.Sec5.CrossCondGenCloseMarks
import InteractingSLE.Spec.Supplement.Q3ChainWord

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N3_2
open IGBlueprint InteractingSLE QuantumZipper
open InteractingSLE.Supp8 Q3Chain
open InteractingSLE.Sec5.CrossCond.Gen

/-- The geometric force coordinates used by the martingale
characterization are exactly the flowed boundary word, before any
stochastic characterization of the relative branch is invoked. -/
theorem geom_flowed_mean {Ω : Type} [MeasurableSpace Ω]
    {W : ℝ≥0→Ω→ℝ} (ω : Ω) (hW : Continuous (fun s : ℝ=>W s.toNNReal ω))
    (hW0 : W 0 ω=0) (t : ℝ≥0) (k : ℝ)
    {nL nR : ℕ} (ρL : Fin nL→ℝ) (ρR : Fin nR→ℝ)
    {xL : Fin nL→ℝ} {xR : Fin nR→ℝ} (hxL : ∀ i,xL i≤0) (hxR : ∀ j,0≤xR j) :
    IsBoundedHarmonicExtension
      (flowedData k ρL ρR xL xR (fun s : ℝ=>W s.toNNReal ω) t)
      (flowedJumps xL xR (fun s : ℝ=>W s.toNNReal ω) t)
      (MartChar.meanExt k ρL ρR (W t ω) (fun i=>MartChar.geomL W xL i t ω)
        (fun j=>MartChar.geomR W xR j t ω)) := by
  let D := fun s : ℝ=>W s.toNNReal ω
  have hD0 : D 0=0 := by simpa [D] using hW0
  have hL (i : Fin nL) : Exist.StagedLaw.markPosL D t (xL i)=MartChar.geomL W xL i t ω-W t ω := by
    rw [markPosL_eq_rightImg_of_nonpos hW hD0 t.coe_nonneg (hxL i)]
    simp [MartChar.geomL,Bessel.realPath,D]
    rfl
  have hR (j : Fin nR) : Exist.StagedLaw.markPos D t (xR j)=MartChar.geomR W xR j t ω-W t ω := by
    rw [markPos_eq_rightImg_of_nonneg hW hD0 t.coe_nonneg (hxR j)]
    simp [MartChar.geomR,Bessel.realPath,D]
    rfl
  change IsBoundedHarmonicExtension (flowedData k ρL ρR xL xR D t)
    (flowedJumps xL xR D t) _
  unfold flowedData flowedJumps
  rw [coe_initJumps]
  simp_rw [hL,hR]
  exact MartChar.isBoundedHarmonicExtension_meanExt k ρL ρR _ _ _

end IGBlueprint.Lib.N3_2
