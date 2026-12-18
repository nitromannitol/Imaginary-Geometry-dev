import IGBlueprint.Lib.N21_1DiskVCovLimit

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal RealInnerProductSpace Classical

namespace IGBlueprint.Lib.N21_1Pair

open IGBlueprint.Lib.N2_2Ito IGBlueprint.Lib.N2_2Avg
open IGBlueprint.Lib.N2_2Integrand (filt)

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {X : Ω → Radial} {N : ℕ}

/-- The actual tested radial Poisson factors form a linear map into the
half-line L² space. The full-time Green bracket identifies their Gram
form and yields linearity without an unjustified pointwise integral at
an exceptional time. -/
def diskIntegrandL {ω : Ω} (hc : Continuous (X ω).W ∧ ∀ i,Continuous ((X ω).V i))
    (hInt : ∀ φ : DiskTest, MemLp (diskIntegrand N X φ ω) 2 (volume.restrict (Ioi (0:ℝ)))) :
    DiskTest →ₗ[ℝ] Lp ℝ 2 (volume.restrict (Ioi (0:ℝ))) := by
  let f (φ : DiskTest) := (hInt φ).toLp (diskIntegrand N X φ ω)
  have hGram (φ ψ : DiskTest) : ⟪f φ,f ψ⟫=greenCov D φ ψ-diskVCov N X (fun _ => ⊤) φ ψ ω := by
    unfold diskVCov
    have he : (below (fun _ : Ω => ⊤) ω ∩ Ioi 0)=Ioi 0 := by
      ext u
      simp [below]
    rw [he,sub_sub_cancel,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(hInt φ).coeFn_toLp,(hInt ψ).coeFn_toLp] with u hu hv
    change ⟪(f φ) u,(f ψ) u⟫=diskIntegrand N X φ ω u*diskIntegrand N X ψ ω u
    rw [show (f φ) u=diskIntegrand N X φ ω u from hu,show (f ψ) u=diskIntegrand N X ψ ω u from hv]
    simp [RCLike.inner_apply,mul_comm]
  refine { toFun := f, map_add' := ?_,map_smul' := ?_ }
  · intro φ ψ
    let d := f (φ+ψ)-(f φ+f ψ)
    have ho (ξ : DiskTest) : ⟪d,f ξ⟫=0 := by
      simp only [d,inner_sub_left,inner_add_left,hGram,disk_greenCov_add_left RadGen.isOpen_D subset_rfl,
        diskVCov_add_left hc hInt]
      ring
    have hd : ⟪d,d⟫=0 := by
      change ⟪d,f (φ+ψ)-(f φ+f ψ)⟫=0
      simp only [inner_sub_right,inner_add_right,ho,add_zero,sub_zero]
    exact sub_eq_zero.1 (inner_self_eq_zero.1 hd)
  · intro c φ
    let d := f (c • φ)-c • f φ
    have ho (ξ : DiskTest) : ⟪d,f ξ⟫=0 := by
      simp only [d,inner_sub_left,real_inner_smul_left,hGram,disk_greenCov_smul_left RadGen.isOpen_D subset_rfl,
        diskVCov_smul_left hc hInt]
      ring
    have hd : ⟪d,d⟫=0 := by
      change ⟪d,f (c • φ)-c • f φ⟫=0
      simp only [inner_sub_right,real_inner_smul_right,ho,mul_zero,sub_zero]
    exact sub_eq_zero.1 (inner_self_eq_zero.1 hd)

/-- The corresponding additive identity holds almost everywhere in
radial time. -/
theorem ae_diskIntegrand_add {ω : Ω} (hc : Continuous (X ω).W ∧ ∀ i,Continuous ((X ω).V i))
    (hInt : ∀ φ : DiskTest, MemLp (diskIntegrand N X φ ω) 2 (volume.restrict (Ioi (0:ℝ))))
    (φ ψ : DiskTest) : diskIntegrand N X (φ+ψ) ω =ᵐ[volume.restrict (Ioi (0:ℝ))]
      diskIntegrand N X φ ω+diskIntegrand N X ψ ω := by
  have h := (diskIntegrandL hc hInt).map_add φ ψ
  change (hInt (φ+ψ)).toLp _=(hInt φ).toLp _+(hInt ψ).toLp _ at h
  rw [← MemLp.toLp_add] at h
  exact (MemLp.toLp_eq_toLp_iff _ _).1 h

theorem ae_diskIntegrand_smul {ω : Ω} (hc : Continuous (X ω).W ∧ ∀ i,Continuous ((X ω).V i))
    (hInt : ∀ φ : DiskTest, MemLp (diskIntegrand N X φ ω) 2 (volume.restrict (Ioi (0:ℝ))))
    (c : ℝ) (φ : DiskTest) : diskIntegrand N X (c • φ) ω =ᵐ[volume.restrict (Ioi (0:ℝ))]
      c • diskIntegrand N X φ ω := by
  have h := (diskIntegrandL hc hInt).map_smul c φ
  change (hInt (c • φ)).toLp _=c • (hInt φ).toLp _ at h
  rw [← MemLp.toLp_const_smul] at h
  exact (MemLp.toLp_eq_toLp_iff _ _).1 h

/-- Every predictable block coefficient, hence every finite stopped
stochastic sum, is linear in the disk test on each sample. -/
theorem disk_predSum_add (hc : ∀ ω,Continuous (X ω).W ∧ ∀ i,Continuous ((X ω).V i))
    (hInt : ∀ ω φ,MemLp (diskIntegrand N X φ ω) 2 (volume.restrict (Ioi (0:ℝ))))
    (Y : ℝ≥0 → Ω → ℝ) (φ ψ : DiskTest) (n : ℕ) :
    predSum Y (diskIntegrand N X (φ+ψ)) n=predSum Y (diskIntegrand N X φ) n+predSum Y (diskIntegrand N X ψ) n := by
  have hAvg (ω : Ω) (i : ℕ) : avgB n (diskIntegrand N X (φ+ψ) ω) i=avgB n (diskIntegrand N X φ ω) i+avgB n (diskIntegrand N X ψ ω) i := by
    have hle := grid_mono n (Nat.sub_le i 1)
    have h0 := grid_nonneg n (i-1)
    unfold avgB
    rw [← add_div,← intervalIntegral.integral_add (intervalIntegrable_of_memLp (hInt ω φ) h0 hle)
      (intervalIntegrable_of_memLp (hInt ω ψ) h0 hle)]
    congr 1
    apply intervalIntegral.integral_congr_ae
    have h := ae_diskIntegrand_add (hc ω) (hInt ω) φ ψ
    rw [Filter.EventuallyEq,ae_restrict_iff' measurableSet_Ioi] at h
    filter_upwards [h] with u hu hu'
    rw [uIoc_of_le hle] at hu'
    exact hu (h0.trans_lt hu'.1)
  funext ω
  simp only [predSum,elemSum,coef,Pi.add_apply,hAvg,add_mul,Finset.sum_add_distrib]

theorem disk_predSum_smul (hc : ∀ ω,Continuous (X ω).W ∧ ∀ i,Continuous ((X ω).V i))
    (hInt : ∀ ω φ,MemLp (diskIntegrand N X φ ω) 2 (volume.restrict (Ioi (0:ℝ))))
    (Y : ℝ≥0 → Ω → ℝ) (c : ℝ) (φ : DiskTest) (n : ℕ) :
    predSum Y (diskIntegrand N X (c • φ)) n=c • predSum Y (diskIntegrand N X φ) n := by
  have hAvg (ω : Ω) (i : ℕ) : avgB n (diskIntegrand N X (c • φ) ω) i=c*avgB n (diskIntegrand N X φ ω) i := by
    have hle := grid_mono n (Nat.sub_le i 1)
    have h0 := grid_nonneg n (i-1)
    unfold avgB
    rw [← mul_div_assoc,← intervalIntegral.integral_const_mul]
    congr 1
    apply intervalIntegral.integral_congr_ae
    have h := ae_diskIntegrand_smul (hc ω) (hInt ω) c φ
    rw [Filter.EventuallyEq,ae_restrict_iff' measurableSet_Ioi] at h
    filter_upwards [h] with u hu hu'
    rw [uIoc_of_le hle] at hu'
    exact hu (h0.trans_lt hu'.1)
  funext ω
  simp only [predSum,elemSum,coef,Pi.smul_apply,smul_eq_mul,hAvg,Finset.mul_sum,mul_assoc]

end IGBlueprint.Lib.N21_1Pair
