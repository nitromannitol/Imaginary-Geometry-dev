import IGBlueprint.Lib.N21_2AssemblyWindowLaw
import IGBlueprint.Lib.N21_2WPApprox
import IGBlueprint.Lib.N21_2NearCov
import IGBlueprint.Lib.N21_2GaussianConvergence

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical RealInnerProductSpace
namespace IGBlueprint.Lib.N21_2
open IGBlueprint IGBlueprint.Lib N21_1Pair N21_3 LQGMetric

theorem away_test_window (φ : PlaneTest) (hφ : (0:ℂ)∉tsupport φ) :
    ∃ n : ℕ,∃ ψ : Test (entranceWindow n),asTest ⊤ ψ=φ := by
  obtain ⟨n,hn⟩ := compact_subset_entrance φ.hasCompactSupport.isCompact hφ
  let ψ : Test (entranceWindow n) := ⟨φ,φ.contDiff,φ.hasCompactSupport,hn⟩
  refine ⟨n,ψ,?_⟩
  apply DFunLike.ext
  intro z
  exact asTest_apply_of_le le_top ψ z

theorem selected_plane_zeroMass {p : Seed} (hp : p.good)
    {Q : Measure EntranceSample} {F : EntranceSample→PlaneField} (hF : AEMeasurable F Q)
    (hred : ∀ᵐ x∂Q,reduceField p.r (F x)=reduceField p.r x.2)
    (hQ : Q.map Prod.snd=(wpField p.r).map (anchorLift (seed_r_pos hp) mass_entrancePlaneAnchor))
    (φ : PlaneTest) (hφ : mass φ=0) :
    Q.map (fun x=>F x φ)=gaussianReal 0 (planeCov φ φ).toNNReal := by
  have he : (fun x=>F x φ)=ᵐ[Q] fun x=>x.2 φ := by
    filter_upwards [hred] with x hx
    obtain ⟨j,hj⟩ := reduce_eq_iff_window.1 hx
    rw [hj,shift_apply_window,hφ,mul_zero,add_zero]
  rw [Measure.map_congr he,show (fun x : EntranceSample=>x.2 φ)=(fun g : PlaneField=>g φ) ∘ Prod.snd from rfl,
    ← Measure.map_map (measurable_distOn_apply φ) measurable_snd,hQ,
    Measure.map_map (measurable_distOn_apply φ) (measurable_anchorLift _ _)]
  exact wp_anchored_zeroMass p hp φ hφ

theorem plane_kernel_gaussian_test {p : Seed} (hp : p.good)
    {Q : Measure EntranceSample} [IsProbabilityMeasure Q]
    {H : EntranceSample→CutRec} {F : EntranceSample→PlaneField} {K : Kernel CutRec PlaneField} [IsMarkovKernel K]
    (hGiven : Given Q H F K)
    (hred : ∀ᵐ x∂Q,reduceField p.r (F x)=reduceField p.r x.2)
    (hQ : Q.map Prod.snd=(wpField p.r).map (anchorLift (seed_r_pos hp) mass_entrancePlaneAnchor))
    {e : EntranceSample→PlaneRay} {t : EntranceSample→ℝ}
    (hGen : ∀ᵐ x∂Q,(e x).generated)
    (hWindow : ∀ᵐ x∂Q,∀ n : ℕ,∃ M : Fld (entranceWindow n),∀ ψ : Test (entranceWindow n),
      (K (H x)).map (fun g=>g (asTest ⊤ ψ))=gaussianReal (M ψ) (greenCov ((e x).outside (t x)) (asTest ⊤ ψ) (asTest ⊤ ψ)).toNNReal)
    (φ : PlaneTest) :
    ∀ᵐ x∂Q,∃ a : ℝ,(K (H x)).map (fun g=>g φ)=gaussianReal a (greenCov ((e x).outside (t x)) φ φ).toNNReal := by
  let f (n : ℕ) (x : EntranceSample) := F x (entranceDelta φ n)
  have hG (n : ℕ) : Q.map (f n)=gaussianReal 0 (planeCov (entranceDelta φ n) (entranceDelta φ n)).toNNReal :=
    selected_plane_zeroMass hp hGiven.2.1 hred hQ _ (entranceDelta_mass φ n)
  have hconv := centered_gaussian_tendstoInMeasure (fun n=>(measurable_distOn_apply (entranceDelta φ n)).comp_aemeasurable hGiven.2.1)
    (fun n=>planeCov_nonneg_zeroMass _ (entranceDelta_mass φ n)) hG (entranceDelta_planeCov_tendsto φ)
  obtain ⟨s,hs,hS⟩ := hconv.exists_seq_tendsto_ae
  let B : Set PlaneField := {g|Tendsto (fun n=>g (entranceDelta φ (s n))) atTop (𝓝 0)}
  have hB : MeasurableSet B := measurableSet_tendsto _ (fun n=>measurable_distOn_apply _)
  have hBae : ∀ᵐ x∂Q,F x∈B := hS
  have hk := given_ae_fiber hGiven hB hBae
  filter_upwards [hk,hGen,hWindow] with x hx he hw
  let ν := K (H x)
  letI : IsProbabilityMeasure ν := inferInstance
  let g (n : ℕ) (y : PlaneField) := y (entranceApprox φ (s n))
  have hG' (n : ℕ) : ∃ a : ℝ,ν.map (g n)=gaussianReal a (greenCov ((e x).outside (t x)) (entranceApprox φ (s n)) (entranceApprox φ (s n))).toNNReal := by
    obtain ⟨j,ψ,hψ⟩ := away_test_window _ (entranceApprox_away φ (s n))
    obtain ⟨M,hM⟩ := hw j
    exact ⟨M ψ,by simpa [hψ,g] using hM ψ⟩
  choose m hm using hG'
  have hA (n : ℕ) : 0≤greenCov ((e x).outside (t x)) (entranceApprox φ (s n)) (entranceApprox φ (s n)) := by
    rw [plane_greenCov_inner he]
    exact real_inner_self_nonneg
  have hV : 0≤greenCov ((e x).outside (t x)) φ φ := by rw [plane_greenCov_inner he];exact real_inner_self_nonneg
  refine gaussian_limit_ae (fun n=>measurable_distOn_apply _) (measurable_distOn_apply φ) hA hV hm
    ((plane_approx_cov_tendsto he (t x) φ).comp hs.tendsto_atTop) ?_
  filter_upwards [hx] with y hy
  have hh := (tendsto_const_nhds (x:=y φ)).sub hy
  simpa [g,entranceApprox,map_sub] using hh

end IGBlueprint.Lib.N21_2
