import IGBlueprint.Lib.N24_3UniformOldPointTransfer
import IGBlueprint.Lib.N21_3Had

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal
namespace IGBlueprint.Lib.N24_3
open IGBlueprint IGBlueprint.Lib

/-- Interior survival and the actual trajectories commute with the
normalized nested-increment conjugacy. Here the two radial words may
have different capacity clocks. -/
theorem conjugate_diskSol {W V : Angle} {T U : ℝ≥0}
    (σ : ℝ ≃o ℝ) (hσ₀ : σ 0=0) (hσT : σ T=U)
    {A : ℝ→ℂ→ℂ} (hA : ∀ u∈Icc 0 (T:ℝ),MapsTo (A u) D D)
    (hgen : ∀ v : ℝ≥0,v≤U→ diskGenerated V v)
    (hconj : ∀ u∈Icc 0 (T:ℝ),∀ w∈D,
      radialInv V (σ u).toNNReal (A u w)=A 0 (radialInv W u.toNNReal w))
    {z : ℂ} {y : ℝ→ℂ} (hy : DiskSol W T z y) :
    ∃ Y,DiskSol V U (A 0 z) Y ∧
      ∀ u∈Icc 0 (T:ℝ),Y (σ u)=A u (y u) := by
  have hT : (T:ℝ)∈Icc 0 (T:ℝ) := ⟨T.coe_nonneg,le_rfl⟩
  have hTmap : A T (y T)∈D := hA T hT (hy.2.1 hT)
  have hEq := hconj T hT (y T) (hy.2.1 hT)
  rw [hσT,Real.toNNReal_coe,Real.toNNReal_coe,←radialMap_eq hy,
    radialInv_radialMap ⟨y,hy⟩] at hEq
  have hz : A 0 z∈radialDomain V U := hEq ▸ N20_2.radialInv_mem (hgen U le_rfl) (by rw [radialMap_eq hy];exact hTmap)
  obtain ⟨Y,hY⟩ := hz
  refine ⟨Y,hY,fun u hu=>?_⟩
  have hu₀ : 0≤σ u := by rw [←hσ₀];exact σ.monotone hu.1
  have huT : u.toNNReal≤T := by rw [←NNReal.coe_le_coe,Real.coe_toNNReal _ hu.1];exact hu.2
  have huU : (σ u).toNNReal≤U := by
    rw [←NNReal.coe_le_coe,Real.coe_toNNReal _ hu₀,←hσT]
    exact σ.monotone hu.2
  have hyu := N21_3.diskSol_restrict hy huT
  have hYu := N21_3.diskSol_restrict hY huU
  have hInv : radialInv W u.toNNReal (y u)=z := by
    have hh := radialInv_radialMap (W:=W) (T:=u.toNNReal) (z:=z) ⟨y,hyu⟩
    rwa [radialMap_eq hyu,Real.coe_toNNReal _ hu.1] at hh
  have he := hconj u hu (y u) (hy.2.1 hu)
  rw [hInv] at he
  have hmap := congrArg (radialMap V (σ u).toNNReal) he
  rw [N20_2.radialMap_radialInv (hgen _ huU) (hA u hu (hy.2.1 hu)),
    radialMap_eq hYu,Real.coe_toNNReal _ hu₀] at hmap
  exact hmap.symm

/-- Transport a uniformly approximated circle track by a compact
jointly continuous collar. The actual target interior solutions
survive on the complete mapped time interval. -/
theorem conjugate_uniform_diskSol {W V : Angle} {T U : ℝ≥0}
    (σ : ℝ ≃o ℝ) (hσ₀ : σ 0=0) (hσT : σ T=U)
    {A : ℝ→ℂ→ℂ} (hA : ∀ u∈Icc 0 (T:ℝ),MapsTo (A u) D D)
    (hgen : ∀ v : ℝ≥0,v≤U→ diskGenerated V v)
    (hconj : ∀ u∈Icc 0 (T:ℝ),∀ w∈D,
      radialInv V (σ u).toNNReal (A u w)=A 0 (radialInv W u.toNNReal w))
    {K : Set ℂ} (hK : IsCompact K)
    (hAc : ContinuousOn (fun x : ℝ× ℂ=>A x.1 x.2) (Icc 0 (T:ℝ)×ˢK))
    {z : ℕ→ℂ} {y : ℕ→ℝ→ℂ} (hy : ∀ n,DiskSol W T (z n) (y n))
    {b b' : ℝ→ℂ} (hbm : MapsTo b (Icc 0 (T:ℝ)) K)
    (hym : ∀ᶠ n in atTop,MapsTo (y n) (Icc 0 (T:ℝ)) K)
    (hlim : ∀ ε>0,∀ᶠ n in atTop,∀ u∈Icc 0 (T:ℝ),dist (y n u) (b u)<ε)
    (hb' : ∀ u∈Icc 0 (T:ℝ),b' (σ u)=A u (b u)) :
    ∃ Y : ℕ→ℝ→ℂ,(∀ n,DiskSol V U (A 0 (z n)) (Y n)) ∧
      ∀ ε>0,∀ᶠ n in atTop,∀ v∈Icc 0 (U:ℝ),dist (Y n v) (b' v)<ε := by
  choose Y hY hread using fun n=>conjugate_diskSol σ hσ₀ hσT hA hgen hconj (hy n)
  refine ⟨Y,hY,?_⟩
  intro ε hε
  filter_upwards [uniform_landing_of_compact_family isCompact_Icc hK hAc
    hym hbm hlim ε hε] with n hn v hv
  have hu : σ.symm v∈Icc 0 (T:ℝ) := by
    constructor
    · rw [←σ.symm_apply_apply 0,hσ₀]
      exact σ.symm.monotone hv.1
    · rw [←σ.symm_apply_apply (T:ℝ),hσT]
      exact σ.symm.monotone hv.2
  have hr := hread n _ hu
  have hb := hb' _ hu
  rw [σ.apply_symm_apply] at hr hb
  rw [hr,hb]
  exact hn _ hu

end IGBlueprint.Lib.N24_3
