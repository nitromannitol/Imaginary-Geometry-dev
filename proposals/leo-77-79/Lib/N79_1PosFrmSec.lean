import IGBlueprint.Lib.N79_1PosFrmTst
import InteractingSLE.GFF.Markov

/-!
# `RemainderStep` of 79.1: the remainder and its pairings with small bumps

`rem`: the part of the field `h` of `U` which is harmonic in `E O`, read in `O`. Its pairings with `tst z` are bounded in `L²` and tend weakly to
0 at the edges.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N79_1Pos.Frm

open IGBlueprint IGBlueprint.Lib LQGMetric QuantumZipper InteractingSLE.GFF IGBlueprint.Lib.N4_1
open SupercriticalConformalCovariance SupercriticalConformalCovariance.ZBConformal
open IGBlueprint.Lib.N79_1Pos.Fld (edge)

variable {s k : ℝ} {E σ : ℂ → ℂ} {U O : Window} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {h v : Ω → Fld U}

/-- The harmonic part of `h`, read in `O`; `v` is the zero boundary part in `E O`. -/
def rem (H : Rd s E σ U O) (h v : Ω → Fld U) (ω : Ω) : Fld O := distPullback H.bij (restrictDist H.W (h ω - v ω))

omit [MeasurableSpace Ω] in
theorem rem_apply (H : Rd s E σ U O) (ω : Ω) (ψ : Test O) :
    rem H h v ω ψ = h ω (testIncl H.W U (H.psh ψ)) - restrictDist H.W (v ω) (H.psh ψ) := rfl

theorem var_h (H : Rd s E σ U O) (hh : IsZeroBoundaryGFF U h P) (hk : 0 < k) (hk2 : k ≤ 1 / 2) (hks : k * s ≤ 6) (z : ℂ) :
    ∫ ω, (h ω (testIncl H.W U (H.psh (tst s k O z)))) ^ 2 ∂P ≤ var1 k := by
  simp only [sq]
  rw [Gen.mean_mul hh]
  exact H.cov_tst hk hk2 hks z

theorem var_v (H : Rd s E σ U O) (d : IsMarkovDecomposition H.W U h v P) (hk : 0 < k) (hk2 : k ≤ 1 / 2) (hks : k * s ≤ 6) (z : ℂ) :
    ∫ ω, (restrictDist H.W (v ω) (H.psh (tst s k O z))) ^ 2 ∂P ≤ var1 k := by
  simp only [sq]
  rw [Gen.mean_mul d.isZeroBoundaryGFF]
  exact (zeroGFFTestCov_self_mono H.le H.admW H.adm _ _ (coe_testIncl H.le _)).trans (H.cov_tst hk hk2 hks z)

omit [IsProbabilityMeasure P] in
theorem memLp_rem (H : Rd s E σ U O) (hh : IsZeroBoundaryGFF U h P) (d : IsMarkovDecomposition H.W U h v P) (ψ : Test O) :
    MemLp (fun ω => rem H h v ω ψ) 2 P :=
  (Gen.memLp_test hh _).sub (Gen.memLp_test d.isZeroBoundaryGFF _)

theorem var_rem (H : Rd s E σ U O) (hh : IsZeroBoundaryGFF U h P) (d : IsMarkovDecomposition H.W U h v P) (hk : 0 < k) (hk2 : k ≤ 1 / 2)
    (hks : k * s ≤ 6) (z : ℂ) : ∫ ω, (rem H h v ω (tst s k O z)) ^ 2 ∂P ≤ 4 * var1 k := by
  have i1 := (Gen.memLp_test hh (testIncl H.W U (H.psh (tst s k O z)))).integrable_sq
  have i2 := (Gen.memLp_test d.isZeroBoundaryGFF (H.psh (tst s k O z))).integrable_sq
  calc ∫ ω, (rem H h v ω (tst s k O z)) ^ 2 ∂P
      ≤ ∫ ω, (2 * (h ω (testIncl H.W U (H.psh (tst s k O z)))) ^ 2 + 2 * (restrictDist H.W (v ω) (H.psh (tst s k O z))) ^ 2) ∂P := by
        refine integral_mono (memLp_rem H hh d _).integrable_sq ((i1.const_mul 2).add (i2.const_mul 2)) fun ω => ?_
        show (rem H h v ω (tst s k O z)) ^ 2 ≤ _
        rw [rem_apply]
        nlinarith [sq_nonneg (h ω (testIncl H.W U (H.psh (tst s k O z))) + restrictDist H.W (v ω) (H.psh (tst s k O z)))]
    _ ≤ 4 * var1 k := by
        rw [integral_add (i1.const_mul 2) (i2.const_mul 2), integral_const_mul, integral_const_mul]
        linarith [var_h H hh hk hk2 hks z, var_v H d hk hk2 hks z]

/-- **The remainder vanishes weakly at the edges.** -/
theorem weak_rem (H : Rd s E σ U O) (hO : (points O).Nonempty) (hh : IsZeroBoundaryGFF U h P) (d : IsMarkovDecomposition H.W U h v P)
    (hk : 0 < k) (hk2 : k ≤ 1 / 2) (hks : k * s ≤ 6) {l : Filter ℂ} (hl : Tendsto (edge s) l (𝓝 0)) {X : Ω → ℝ} (hX : MemLp X 2 P) :
    Tendsto (fun z => ∫ ω, X ω * rem H h v ω (tst s k O z) ∂P) l (𝓝 0) := by
  have hW : (points H.W).Nonempty := hO.image E
  have t1 := Gen.weak_zero H.adm (hW.mono H.le) hh (l := l) (ψ := fun z => testIncl H.W U (H.psh (tst s k O z)))
    (fun z => var_h H hh hk hk2 hks z) (fun C hC hCU => by
      filter_upwards [H.leave hk hk2 hl hC hCU] with z hz
      refine hz.mono_right ?_
      rw [coe_testIncl H.le]; exact H.supp _) hX
  have t2 := Gen.weak_zero H.admW hW d.isZeroBoundaryGFF (l := l) (ψ := fun z => H.psh (tst s k O z))
    (fun z => var_v H d hk hk2 hks z) (fun C hC hCW => by
      filter_upwards [H.leave hk hk2 hl hC (hCW.trans H.le)] with z hz
      exact hz.mono_right (H.supp _)) hX
  have t3 := t1.sub t2
  rw [sub_zero] at t3
  refine t3.congr fun z => ?_
  rw [← integral_sub]
  · refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    show X ω * _ - X ω * _ = X ω * _
    rw [rem_apply, mul_sub]
  · exact hX.integrable_mul (Gen.memLp_test hh _)
  · exact hX.integrable_mul (Gen.memLp_test d.isZeroBoundaryGFF _)

omit [IsProbabilityMeasure P] in
/-- Almost surely the remainder is a harmonic function. -/
theorem rep_rem (H : Rd s E σ U O) (d : IsMarkovDecomposition H.W U h v P) :
    ∀ᵐ ω ∂P, ∃ g, IsHarmRep O (restrictDist O (rem H h v ω)) g := by
  filter_upwards [d.ae_harmonic] with ω ⟨g, hg, hp⟩
  refine ⟨fun z => g (E z), fun z hz => ?_, fun φ => ?_⟩
  · exact harmonicOnNhd_comp_holo H.W.isOpen O.isOpen hg H.bij.1 H.bij.2.mapsTo z hz
  · have e : restrictDist O (rem H h v ω) φ = restrictDist H.W (h ω - v ω) (H.psh φ) := by
      rw [restrictDist_apply]
      show restrictDist H.W (h ω - v ω) (H.psh (testIncl O O φ)) = _
      congr 2
      exact DFunLike.coe_injective (coe_testIncl le_rfl φ)
    rw [e, hp, H.int_psh]

end IGBlueprint.Lib.N79_1Pos.Frm
