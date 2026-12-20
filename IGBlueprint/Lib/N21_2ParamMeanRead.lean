import IGBlueprint.Lib.N21_2KernelWeakMean
import IGBlueprint.Lib.N21_1DiskParamLimit
import IGBlueprint.Lib.N21_2CutRestart

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N21_2
open IGBlueprint IGBlueprint.Lib N21_1Pair N21_3 LQGMetric

def reciprocalKernel (p : Seed) (hp : p.good) : Kernel (ℝ×ℝ) Radial :=
  (paramRadialKernel p.q (p.b/Real.sqrt p.q) hp.1 1).comap
    (fun z=>readParamWord 1 (CircleWord.reciprocal z.1 z.2 p.ρ))
    ((measurable_readParamWord 1).comp (measurable_reciprocal p.ρ))

theorem reciprocalKernel_eq (p : Seed) (hp : p.good) {w v : ℝ} (hw : w-v∈Icc 0 (2*π)) :
    reciprocalKernel p hp (w,v)=radial p.q (p.b/Real.sqrt p.q) (CircleWord.reciprocal w v p.ρ) := by
  rw [reciprocalKernel,Kernel.comap_apply]
  change (if (paramWord 1 (readParamWord 1 (CircleWord.reciprocal w v p.ρ))).ordered then
      radial p.q (p.b/Real.sqrt p.q) (paramWord 1 (readParamWord 1 (CircleWord.reciprocal w v p.ρ))) else 0)=_
  rw [paramWord_read _ (by rfl),if_pos (reciprocal_ordered hw)]

/-- Jointly Borel scalar stopped mean reads, for every reciprocal
parameter, using the stochastic predictable-sum limit. -/
theorem exists_reciprocal_mean_read (p : Seed) (hp : p.good) (φ : DiskTest) (t : ℝ≥0) :
    ∃ A : (ℝ×ℝ)×Radial→ℝ,Measurable A ∧
      ∀ {w v : ℝ}, w-v∈Icc 0 (2*π) →
      let a := CircleWord.reciprocal w v p.ρ
      TendstoInMeasure (radial p.q (p.b/Real.sqrt p.q) a)
        (fun n r=>diskPredRead a p.q p.b (fun _=>(t:ℝ≥0∞)) φ n (encodeRadial r)) atTop
        (fun r=>A ((w,v),r)) := by
  obtain ⟨L,hL⟩ := exists_diskKernels_all p.q p.b p.C hp.1
  have hK : DiskKernels p.q p.b p.C L := hL
  let κ := reciprocalKernel p hp
  letI : IsFiniteKernel κ := by
    dsimp [κ, reciprocalKernel]
    infer_instance
  let a (u : ℝ×ℝ) := CircleWord.reciprocal u.1 u.2 p.ρ
  let S (n : ℕ) (z : (ℝ×ℝ)×Radial) := diskPredRead (a z.1) p.q p.b (fun _=>(t:ℝ≥0∞)) φ n (encodeRadial z.2)
  have hS (n : ℕ) : Measurable (S n) := by
    let f (z : (ℝ×ℝ)×Radial) : (ParamWord 1×RadialCode)×ℝ≥0∞ :=
      ((readParamWord 1 (a z.1),encodeRadial z.2),t)
    have hf : Measurable f := (((measurable_readParamWord 1).comp ((measurable_reciprocal p.ρ).comp measurable_fst)).prodMk
      (measurable_encodeRadial.comp measurable_snd)).prodMk measurable_const
    have hm := (measurable_paramDiskPredReadAt (N:=1) p.q p.b φ n).comp hf
    have he : S n=(fun z=>diskPredReadAt (paramWord 1 (f z).1.1) p.q p.b φ n ((f z).1.2,(f z).2)) := by
      funext z
      dsimp [S,f,diskPredRead]
      rw [paramWord_read _ (by rfl)]
    rw [he]
    exact hm
  have hConv (u : ℝ×ℝ) : ∃ j : Radial→ℝ,TendstoInMeasure (κ u) (fun n r=>S n (u,r)) atTop j := by
    by_cases hu : u.1-u.2∈Icc 0 (2*π)
    · obtain ⟨M,hMm,hSeal,hStop⟩ := disk_kernel_weak_mean p hp hK hu
      have hτ := radialRecordStop_const (radial p.q (p.b/Real.sqrt p.q) (a u)) t
      have h := (hStop (fun _=>t) hτ).2.1 φ
      have hQ : (L (a u)).map Prod.fst=radial p.q (p.b/Real.sqrt p.q) (a u) := (hK.2 _ (reciprocal_ordered hu)).1.1
      have hm : Measurable (fun r : Radial=>-M (r,t) φ) := ((measurable_distOn_apply φ).comp (hMm.comp (measurable_id.prodMk measurable_const))).neg
      have hC : ∀ᵐ r∂radial p.q (p.b/Real.sqrt p.q) (a u),r∈RadTransfer.Cont ∧ r.life=⊤ := by
        rw [← neg_seed_μ];exact ae_reciprocal_cont_live p hp hu
      have hC' : ∀ᵐ x∂L (a u),x.1∈RadTransfer.Cont ∧ x.1.life=⊤ := ae_of_ae_map measurable_fst.aemeasurable (hQ.symm ▸ hC)
      have hLim : TendstoInMeasure (L (a u)) (fun n x=>S n (u,x.1)) atTop (fun x=>-M (x.1,t) φ+against ((a u).harmonic p.q p.C) φ) := by
        apply h.congr
        · intro n
          filter_upwards [hC'] with x hx
          exact (diskPredRead_encode (a u) p.q p.b (fun _=>(t:ℝ≥0∞)) φ n hx.1).symm
        · exact ae_of_all _ fun x=>by ring
      refine ⟨fun r=>-M (r,t) φ+against ((a u).harmonic p.q p.C) φ,?_⟩
      rw [show κ u=radial p.q (p.b/Real.sqrt p.q) (a u) from reciprocalKernel_eq p hp hu,← hQ]
      exact (disk_tendstoInMeasure_map_iff measurable_fst (fun n=>(hS n).comp measurable_prodMk_left) (hm.add_const _)).2 hLim
    · have ha : ¬(a u).ordered := by
        intro h
        have hh := h.2 ⟨0,by simp [a,CircleWord.reciprocal]⟩
        change u.2+2*π*(1:ℤ)-u.1∈Icc 0 (2*π) at hh
        simp only [Int.cast_one,mul_one,mem_Icc] at hh
        exact hu ⟨by linarith [hh.2],by linarith [hh.1]⟩
      have hz : κ u=0 := by
        change (if (paramWord 1 (readParamWord 1 (a u))).ordered then _ else 0)=0
        rw [paramWord_read _ (by rfl),if_neg ha]
      refine ⟨0,?_⟩
      rw [hz]
      intro ε hε
      simp
  obtain ⟨J,hJm,hJ⟩ := exists_measurable_kernel_limit κ S hS hConv
  refine ⟨J,hJm,?_⟩
  intro w v hw
  obtain ⟨j,hj⟩ := hConv (w,v)
  have he := hJ (w,v) j hj
  have h := hj.congr_right he.symm
  rw [show κ (w,v)=radial p.q (p.b/Real.sqrt p.q) (a (w,v)) from reciprocalKernel_eq p hp hw] at h
  exact h

end IGBlueprint.Lib.N21_2
