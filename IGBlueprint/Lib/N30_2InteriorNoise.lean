import IGBlueprint.Lib.N30_2ZeroBoundaryIso
import IGBlueprint.Lib.N25_2Markov
import QuantumZipper.Proofs.GFF.K3.MixedM7D2
import LQGMetric.Field.StandardBorelRange

/-! A genuine smooth Dirichlet noise direction supported away from a
fixed observed window is independent of its entire restricted field.
This is the Gaussian orthogonality input for exterior localization. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm InteractingSLE.GFF

namespace IGBlueprint.Lib.N30_2InteriorNoise

/-- A smooth interior Dirichlet pairing is independent of the entire
restricted field on an open window disjoint from the support of the
smooth energy test. The actual compact tests determine that field. -/
theorem indep_dirichlet_restrict {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {U V : Window} (hU : ZBAdmissible U) (hUne : (U : Set ℂ).Nonempty) (hVU : V ≤ U)
    {h : Ω → Fld U} (hh : IsZeroBoundaryGFF U h P) (f : zsSub U)
    (hf : Disjoint (tsupport f.1) (V : Set ℂ)) :
    IndepFun (fun ω => h ω (cmTestOn f)) (fun ω => restrictField V (h ω)) P := by
  let X (_ : Unit) (ω : Ω) := h ω (cmTestOn f)
  let Y (j : ℕ × ℕ) (ω : Ω) := h ω (testIncl V U (distGen V j))
  let I : Unit ⊕ (ℕ × ℕ) → TestOn U := Sum.elim (fun _ => cmTestOn f) (fun j => testIncl V U (distGen V j))
  have hG := hh.process.gaussian.comp_right I
  have he : (fun φ ω => h ω φ) ∘ I = Sum.elim X Y := by
    funext i
    cases i <;> rfl
  rw [he] at hG
  have hcross (i : Unit) (j : ℕ × ℕ) : cov[X i,Y j;P] = 0 := by
    dsimp only [X,Y]
    rw [hh.process.covariance_eq,zeroGFFTestCov_eq_inner hU]
    obtain ⟨Ω₀, _, P₀, h₀, hP₀, hh₀⟩ := GFFExist.exists_wholePlaneGFF
    rw [zbRiesz_cmTestOn hh₀ hU f,real_inner_comm,
      inner_zbRiesz_gradFeat hU (exists_pos_energy_zeroSpace_m7d U.isOpen hUne) _ f.2]
    apply integral_eq_zero_of_ae
    exact ae_of_all _ fun z => by
      change f.1 z*testIncl V U (distGen V j) z = 0
      by_cases hz : z ∈ V
      · rw [image_eq_zero_of_notMem_tsupport (fun hs => Set.disjoint_left.1 hf hs hz),zero_mul]
      · rw [show testIncl V U (distGen V j) z = 0 by
          rw [coe_testIncl hVU]
          exact image_eq_zero_of_notMem_tsupport (fun hs => hz ((distGen V j).tsupport_subset hs)),mul_zero]
  have hind := hG.indepFun_of_covariance_eq_zero (fun _ => (hh.process.measurable _).aemeasurable)
    (fun _ => (hh.process.measurable _).aemeasurable) hcross
  let code (T : Fld V) (j : ℕ × ℕ) := T (distGen V j)
  have hcode : Measurable code := measurable_pi_iff.2 fun j => measurable_distOn_apply _
  let e := hcode.measurableEmbedding (injective_distOn_pairings V)
  have hind' := hind.comp (measurable_pi_apply ()) e.measurable_invFun
  have hdecode : e.invFun ∘ (fun ω j => Y j ω) = fun ω => restrictField V (h ω) := by
    funext ω
    have ha : (fun j => Y j ω) = code (restrictField V (h ω)) := by
      funext j
      change h ω (testIncl V U (distGen V j)) = restrictField V (h ω) (distGen V j)
      rw [N25_2.restrictField_eq hVU,restrictDist_apply]
    change e.invFun (fun j => Y j ω) = _
    rw [ha,e.leftInverse_invFun]
  rw [hdecode] at hind'
  exact hind'

end IGBlueprint.Lib.N30_2InteriorNoise
