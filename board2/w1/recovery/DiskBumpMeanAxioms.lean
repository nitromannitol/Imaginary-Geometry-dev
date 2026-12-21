import IGBlueprint.Lib.N21_1DiskPoissonHarm
import IGBlueprint.Lib.N21_1DiskMean
import InteractingSLE.WangWu.PrefixLocalMean

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory InnerProductSpace Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair

open InteractingSLE.GFF (bumpTest bumpFun bumpMass bumpMass_pos coe_bumpTest integral_mul_bumpFun_of_harmonic tsupport_bumpFun_subset)
open InteractingSLE.WangWu (ratPt denseRange_ratPt)
open LQGMetric

/-- Countable radial bump family covering the interior of the disk. -/
def diskRationalBump (i : ℚ × ℚ × ℚ) : DiskTest :=
  if hi : 0<(i.2.2:ℝ) ∧ closedBall (ratPt i.1 i.2.1) i.2.2⊆(dWin:Set ℂ) then
    bumpTest (ratPt i.1 i.2.1) hi.1 hi.2 else 0

/-- A harmonic distribution on an open set is identified by the
rational radial bump tests against any harmonic candidate. -/
theorem disk_represents_of_rationalBump {M : DiskField} {O : Set ℂ} {g : ℂ → ℝ}
    (hO : IsOpen O) (hOD : O⊆(dWin:Set ℂ)) (hM : HarmonicDist M O) (hg : Harmonic O g)
    (hEq : ∀ i : ℚ × ℚ × ℚ,0<(i.2.2:ℝ) → closedBall (ratPt i.1 i.2.1) i.2.2⊆O →
      M (diskRationalBump i)=against g (diskRationalBump i)) :
    Represents M O g := by
  obtain ⟨v,hv,hvg⟩ := hM
  have hcont {f : ℂ → ℝ} (hf : Harmonic O f) : ContinuousOn f O :=
    fun z hz => (hf z hz).1.continuousAt.continuousWithinAt
  have hrat (x y : ℚ) (hxy : ratPt x y∈O) : v (ratPt x y)=g (ratPt x y) := by
    obtain ⟨ε,hε,hεO⟩ := Metric.isOpen_iff.1 hO _ hxy
    obtain ⟨δ,hδ,hδε⟩ := exists_rat_btwn (half_pos hε)
    have hδ' : (0:ℝ)<δ := by exact_mod_cast hδ
    have hB : closedBall (ratPt x y) δ⊆O := (closedBall_subset_ball (by linarith)).trans hεO
    have hBD := hB.trans hOD
    have he : diskRationalBump (x,y,δ)=bumpTest (ratPt x y) hδ' hBD := by
      simp only [diskRationalBump,show 0<(δ:ℝ) ∧ closedBall (ratPt x y) δ⊆(dWin:Set ℂ) from ⟨hδ',hBD⟩,and_self,↓reduceDIte]
    have hS : tsupport (diskRationalBump (x,y,δ))⊆O := by
      rw [he,coe_bumpTest]
      exact (tsupport_bumpFun_subset hδ').trans hB
    have hh := hEq (x,y,δ) hδ' hB
    rw [hvg _ hS,he] at hh
    unfold against at hh
    rw [coe_bumpTest,integral_mul_bumpFun_of_harmonic hO hv hδ' hB,integral_mul_bumpFun_of_harmonic hO hg hδ' hB] at hh
    have hpos : 0<(δ:ℝ)^2*bumpMass := by have := bumpMass_pos; positivity
    exact mul_right_cancel₀ hpos.ne' hh
  have heq : EqOn v g O := by
    refine Set.EqOn.of_subset_closure (s := O∩range fun p : ℚ × ℚ => ratPt p.1 p.2) ?_
      (hcont hv) (hcont hg) inter_subset_left (denseRange_ratPt.open_subset_closure_inter hO)
    rintro z ⟨hz,⟨⟨x,y⟩,rfl⟩⟩
    exact hrat x y hz
  intro φ hφ
  rw [hvg φ hφ]
  apply integral_congr_ae
  exact ae_of_all _ fun z => by
    change v z*φ z=g z*φ z
    by_cases hz : z∈O
    · rw [heq hz]
    · have he : φ z=0 := image_eq_zero_of_notMem_tsupport fun h => hz (hφ h)
      rw [he,mul_zero,mul_zero]

/-- A live survivor bump measures exactly its center's Poisson factor. -/
theorem radial_poisson_bump {r : Radial} (hc : Continuous r.W) (hv : r.valid) {t : ℝ≥0}
    (ht : (t:ℝ≥0∞)<r.life) {z : ℂ} {δ : ℝ} (hδ : 0<δ)
    (hBD : closedBall z δ⊆(dWin:Set ℂ)) (hB : closedBall z δ⊆r.residual t) :
    against (r.poisson t) (bumpTest z hδ hBD)=r.poisson t z*(δ^2*bumpMass) := by
  unfold against
  rw [coe_bumpTest]
  exact integral_mul_bumpFun_of_harmonic (radial_residual_open hv ht).1 (radial_poisson_harmonic_residual hc hv ht) hδ hB

/-- The candidate mean's bump value equals its point value times the
same fixed mass on the surviving target component. -/
theorem radial_survivorMean_bump (r : Radial) (hc : Continuous r.W) (a : CircleWord)
    (q b C : ℝ) (t : ℝ≥0) {z : ℂ} {δ : ℝ} (hδ : 0<δ)
    (hBD : closedBall z δ⊆(dWin:Set ℂ)) (hB : closedBall z δ⊆r.dom t) :
    against (r.survivorMean a q b C t) (bumpTest z hδ hBD)=r.survivorMean a q b C t z*(δ^2*bumpMass) := by
  unfold against
  rw [coe_bumpTest]
  exact integral_mul_bumpFun_of_harmonic (RadGen.isOpen_radialDomain (IGBlueprint.Lib.RadSew.contW hc t))
    (survivorMean_harmonic r hc a q b C t) hδ hB

end IGBlueprint.Lib.N21_1Pair

#print axioms IGBlueprint.Lib.N21_1Pair.diskRationalBump
#print axioms IGBlueprint.Lib.N21_1Pair.disk_represents_of_rationalBump
#print axioms IGBlueprint.Lib.N21_1Pair.radial_poisson_bump
#print axioms IGBlueprint.Lib.N21_1Pair.radial_survivorMean_bump
