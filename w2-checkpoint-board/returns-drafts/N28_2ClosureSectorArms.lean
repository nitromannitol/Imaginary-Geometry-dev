import IGBlueprint.Lib.N28_2MarkedClosureCorrection
import IGBlueprint.Lib.N6_3Nest

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex Metric

namespace IGBlueprint.Lib.N28_2
open N29_1

/-- The two incident old-circle real sector arms use opposite
physical signs. Their true time changes approach the common
sector base through the complete charged old-circle clock. -/
theorem closure_sector_arms {u s r : ℝ} (hus : u<s) (hr : 0<r) (e : Side)
    {X : ℝ→ℝ} (hXc : ContinuousOn X (Icc u s)) (hXm : StrictMonoOn X (Icc u s))
    (hXu : X u=0) (hXs : X s=fullTurn) :
    let x := fun v=>e.sign*X v
    let y := fun v=>e.sign*(X v-fullTurn)
    let K := closure (halfDisk r)
    x u=0 ∧ y s=0 ∧ (0:ℂ)∈K ∧
      Tendsto x (𝓝[>] u) (𝓝 0) ∧ Tendsto y (𝓝[<] s) (𝓝 0) ∧
      (∀ᶠ v in 𝓝[>] u,v∈Ioo u s ∧ x v∈e.ray ∧ (x v:ℂ)∈K) ∧
      ∀ᶠ v in 𝓝[<] s,v∈Ioo u s ∧ y v∈e.opp.ray ∧ (y v:ℂ)∈K := by
  let x := fun v=>e.sign*X v
  let y := fun v=>e.sign*(X v-fullTurn)
  let K := closure (halfDisk r)
  have hx : x u=0 := by simp [x,hXu]
  have hy : y s=0 := by simp [y,hXs]
  have hK (v : ℝ) (hv : |v|<r) : (v:ℂ)∈K := by
    apply N6_3Nest.cdisk_sub_closure hr
    constructor
    · simp
    · rw [Complex.norm_real,Real.norm_eq_abs];exact hv.le
  have hKL : ∀ᶠ v in 𝓝[>] u,v∈Ioo u s := Ioo_mem_nhdsGT hus
  have hKR : ∀ᶠ v in 𝓝[<] s,v∈Ioo u s := Ioo_mem_nhdsLT hus
  have hLc : Tendsto x (𝓝[>] u) (𝓝 0) := by
    rw [←hx]
    exact ((hXc.const_mul e.sign) u ⟨le_rfl,hus.le⟩).tendsto.mono_left
      (nhdsWithin_le_iff.2 (hKL.mono fun _ h=>Ioo_subset_Icc_self h))
  have hRc : Tendsto y (𝓝[<] s) (𝓝 0) := by
    rw [←hy]
    exact (((hXc.sub continuousOn_const).const_mul e.sign) s ⟨hus.le,le_rfl⟩).tendsto.mono_left
      (nhdsWithin_le_iff.2 (hKR.mono fun _ h=>Ioo_subset_Icc_self h))
  have hPos (v : ℝ) (hv : v∈Ioo u s) : 0<X v := by
    have h := hXm ⟨le_rfl,hus.le⟩ (Ioo_subset_Icc_self hv) hv.1
    rwa [hXu] at h
  have hLess (v : ℝ) (hv : v∈Ioo u s) : X v<fullTurn := by
    have h := hXm (Ioo_subset_Icc_self hv) ⟨hus.le,le_rfl⟩ hv.2
    rwa [hXs] at h
  refine ⟨hx,hy,hK 0 (by simpa using hr),hLc,hRc,?_,?_⟩
  · filter_upwards [hKL,Metric.tendsto_nhds.1 hLc r hr] with v hv hclose
    refine ⟨hv,?_,hK _ (by simpa [Real.dist_eq] using hclose)⟩
    have h := hPos v hv
    cases e <;> simpa [Side.ray,Side.sign,x] using h
  · filter_upwards [hKR,Metric.tendsto_nhds.1 hRc r hr] with v hv hclose
    refine ⟨hv,?_,hK _ (by simpa [Real.dist_eq] using hclose)⟩
    have h := hLess v hv
    cases e <;> simp [Side.ray,Side.opp,Side.sign,y] <;> linarith

end IGBlueprint.Lib.N28_2
