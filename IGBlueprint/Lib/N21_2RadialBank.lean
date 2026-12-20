import IGBlueprint.Lib.N21_1DiskBumpMean
import IGBlueprint.Lib.N21_2WeakSealed

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N21_2
open IGBlueprint IGBlueprint.Lib N21_1Pair
open InteractingSLE.GFF (bumpTest bumpFun bumpMass bumpMass_pos coe_bumpTest integral_mul_bumpFun_of_harmonic tsupport_bumpFun_subset)

theorem radial_residual_antitone (r : Radial) : Antitone r.residual := by
  intro s t h z hz
  exact ⟨hz.1,fun h'=>hz.2 (image_mono (Icc_subset_Icc_right h) h')⟩

/-- A point swallowed before a requested live cut, but not on the
actual trace, has a finite pointwise mean limit at its loss time.
Weak continuity and the sealed-pocket stability of the ambient mean
identify this limit with the later harmonic representative. -/
theorem radial_bank_limit {r : Radial} (hc : Continuous r.W) (hv : r.valid) (hl : r.life=⊤)
    (a : CircleWord) (q b C : ℝ) {M : ℝ≥0→DiskField}
    (hM : r.sealedMeans a q b C M) (hWeak : ∀ φ : DiskTest,Continuous (fun t=>M t φ))
    {T ℓ : ℝ≥0} (hℓ : ℓ≤T) {z : ℂ} (hz : z∈r.residual T)
    (hBefore : ∀ t<ℓ,z∈r.dom t) (hAfter : ∀ t,ℓ<t → z∉r.dom t)
    {g : ℂ→ℝ} (hg : Harmonic (r.residual T) g) (hRep : Represents (M T) (r.residual T) g) :
    Tendsto (fun t : ℝ≥0=>r.survivorMean a q b C t z) (𝓝[<] ℓ) (𝓝 (g z)) := by
  have hLive (t : ℝ≥0) : (t:ℝ≥0∞)<r.life := by rw [hl];exact ENNReal.coe_lt_top
  have hO := (radial_residual_open hv (hLive T)).1
  obtain ⟨ε,hε,hεO⟩ := Metric.isOpen_iff.1 hO z hz
  let δ := ε/2
  have hδ : 0<δ := half_pos hε
  let B := closedBall z δ
  have hB : B⊆r.residual T := (closedBall_subset_ball (half_lt_self hε)).trans hεO
  have hBD : B⊆(dWin:Set ℂ) := by
    intro y hy
    have hD := (hB hy).1
    simpa [dWin,win,RadGen.isOpen_D.interior_eq] using hD
  let φ : DiskTest := bumpTest z hδ hBD
  have hS : tsupport φ⊆B := by rw [coe_bumpTest];exact tsupport_bumpFun_subset hδ
  have hBm : 0<δ^2*bumpMass := by have := bumpMass_pos;positivity
  have hBT (t : ℝ≥0) (ht : t≤T) : B⊆r.residual t := hB.trans (radial_residual_antitone r ht)
  have hzB : z∈B := mem_closedBall_self hδ.le
  have hpre := (convex_closedBall z δ).isPreconnected
  have hDom (t : ℝ≥0) (ht : t<ℓ) : B⊆r.dom t := by
    have hEq : r.dom t=connectedComponentIn (r.residual t) 0 := (hv.2 t (hLive t)).2.2.2.2.2
    have hc := hpre.subset_connectedComponentIn hzB (hBT t (ht.le.trans hℓ))
    have hmem := hBefore t ht
    rw [hEq] at hmem ⊢
    exact (connectedComponentIn_eq hmem).symm ▸ hc
  have hSeal (t : ℝ≥0) (ht : ℓ<t) (htT : t<T) : B⊆r.residual t\r.dom t := by
    intro y hy
    refine ⟨hBT t htT.le hy,?_⟩
    intro hyD
    have hEq : r.dom t=connectedComponentIn (r.residual t) 0 := (hv.2 t (hLive t)).2.2.2.2.2
    have hc := hpre.subset_connectedComponentIn hy (hBT t htT.le)
    rw [hEq] at hyD
    have hmem := hc hzB
    rw [← connectedComponentIn_eq hyD,← hEq] at hmem
    exact hAfter t ht hmem
  have hMT : M T φ=g z*(δ^2*bumpMass) := by
    rw [hRep φ (hS.trans hB),coe_bumpTest]
    exact integral_mul_bumpFun_of_harmonic hO hg hδ hB
  have hML : M ℓ φ=M T φ := by
    by_cases hEq : ℓ=T
    · rw [hEq]
    · have hlt : ℓ<T := lt_of_le_of_ne hℓ hEq
      have hlim : Tendsto (fun t=>M t φ) (𝓝[>] ℓ) (𝓝 (M ℓ φ)) :=
        (hWeak φ).continuousAt.continuousWithinAt
      have hEq' : (fun t=>M t φ)=ᶠ[𝓝[>] ℓ] fun _=>M T φ := by
        filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hlt)] with t ht htT
        exact (hM T (hLive T)).2.2 t htT φ (hS.trans (hSeal t ht htT))
      exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' hEq'.symm)
  have hLim : Tendsto (fun t=>M t φ/(δ^2*bumpMass)) (𝓝[<] ℓ) (𝓝 (g z)) := by
    have hh : Tendsto (fun t=>M t φ/(δ^2*bumpMass)) (𝓝[<] ℓ) (𝓝 (M ℓ φ/(δ^2*bumpMass))) := ((hWeak φ).continuousAt.continuousWithinAt : Tendsto (fun t=>M t φ) (𝓝[<] ℓ) (𝓝 (M ℓ φ))).div_const (δ^2*bumpMass)
    rw [hML,hMT,mul_div_cancel_right₀ _ hBm.ne'] at hh
    exact hh
  refine hLim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hh := (hM t (hLive t)).1 φ (hS.trans (hDom t ht))
  rw [← against] at hh
  rw [show φ=bumpTest z hδ hBD from rfl,radial_survivorMean_bump r hc a q b C t hδ hBD (hDom t ht)] at hh
  rw [hh,mul_div_cancel_right₀ _ hBm.ne']

end IGBlueprint.Lib.N21_2
