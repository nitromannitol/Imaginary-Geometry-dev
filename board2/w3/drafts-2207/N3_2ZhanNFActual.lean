import IGBlueprint.Lib.N3_2ZhanNFSpace

set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex
open InteractingSLE.ZhanGT4
open QuantumZipper (IsForwardSol fwdMap)
namespace IGBlueprint.Lib.N3_2

/-- The N/F correction has the exact exponential generator zero at the
physical driver, using the native Schwarzian derivative. -/
theorem intermediateNF_actual_jets {W W' a : ℝ→ℝ} {K : Set ℂ} {φ : ℂ→ℂ} {T : ℝ}
    (h : OwnData W K φ T a W') {b c y r : ℝ} (hJ : Icc b c⊆Icc 0 T)
    (hdisj : ∀ t∈Icc b c,Disjoint (Metric.ball (y:ℂ) (2*r)) ((fun z=>fwdMap W t z+W t) '' K))
    (hWm : ∀ t∈Icc b c,(W t:ℂ)∈Metric.ball (y:ℂ) r)
    (hq0 : ∀ t∈Icc b c,∀ z∈Metric.ball (y:ℂ) r,dslope (ownExt W W' a φ t) (W t) z≠0)
    {t : ℝ} (ht : t∈Icc b c) {ζ₀ : ℝ} {v₀ : ℝ→ℂ} (hv₀ : IsForwardSol W' ζ₀ (a T) v₀)
    {k : ℝ} (hk : k≠0) :
    let A (s x : ℝ) := (ownExt W W' a φ s x).re
    let A1 (s x : ℝ) := (deriv (ownExt W W' a φ s) x).re
    let O := frzImg W' a ζ₀
    let O1 := frzImgD W' a ζ₀
    let F := frzLogF W W' a φ
    let N (s x : ℝ) := intermediateNFLog k (A s x) (A1 s x) (O s) (O1 s) (F s)
    let u := frzA W W' a φ 2 t/frzA W W' a φ 1 t
    let v := frzA W W' a φ 1 t/(A t (W t)-O t)
    ∃ nx nxx nt : ℝ,HasDerivAt (N t) nx (W t) ∧
      HasDerivAt (deriv (N t)) nxx (W t) ∧
      HasDerivWithinAt (fun s=>N s (W t)) nt (Icc b c) t ∧
      nx=(3-k/2)*(u-2*v)/k ∧ nt+k/2*(nxx+nx^2)=0 := by
  intro A A1 O O1 F N u v
  have hA1 : A1 t (W t)≠0 := (h.frzA_one_pos (hJ ht)).ne'
  have hAO : A t (W t)≠O t := by
    change frzA W W' a φ 0 t≠frzImg W' a ζ₀ t
    exact (sub_ne_zero.mp (h.frzImg_sub_ne_zero hv₀ (hJ ht))).symm
  obtain ⟨h₁,h₂⟩ := intermediateNF_space (O1:=O1 t) (F:=F t) (k:=k) h hJ hdisj ht (hWm t ht) hA1 hAO
  have h₃ := intermediateNF_time_deriv h hJ hdisj hWm hq0 ht hv₀ k
  refine ⟨_,_,_,h₁,h₂,h₃,?_ ,?_⟩
  · dsimp [u,v,A,A1]
    change (6-k)/(2*k)*(frzA W W' a φ 2 t/frzA W W' a φ 1 t-
      2*frzA W W' a φ 1 t/(frzA W W' a φ 0 t-O t))=_
    field_simp [hk] <;> ring
  · have hGap : A t (W t)-O t≠0 := sub_ne_zero.mpr hAO
    have hAlg := intermediateNF_generator_algebra hk hA1 hGap
      (A2:=frzA W W' a φ 2 t) (A3:=frzA W W' a φ 3 t)
    dsimp only at hAlg ⊢
    simp only [frzRate,frzA] at hAlg ⊢
    dsimp [u,v,A,A1,O] at *
    convert hAlg using 1 <;> ring

end IGBlueprint.Lib.N3_2
