import IGBlueprint.Lib.N79_1Cut
import IGBlueprint.Lib.N79_1DiscLimit
import IGBlueprint.Gauges

/-!
# Finiteness of the energy of a test density in a smaller window

A window of the plane which misses a closed connected set with two points need not be contained in an admissible window
which carries the support of a given test function. The support is split into small discs, and for each disc a part of
the set away from the disc is removed from the plane.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric QuantumZipper LQGMetric
open scoped NNReal ENNReal Classical

namespace IGBlueprint.PrintedIV

private lemma testMeasPos_add_eq {f g : ℂ → ℝ} (hf : Continuous f) (hf0 : ∀ z, 0 ≤ f z * g z)
    (_hg : Continuous g) :
    testMeasPos (f + g) = testMeasPos f + testMeasPos g := by
  unfold testMeasPos
  rw [← withDensity_add_left (by fun_prop)]
  congr 1
  funext z
  show ENNReal.ofReal (f z + g z) = ENNReal.ofReal (f z) + ENNReal.ofReal (g z)
  rcases le_total 0 (f z) with h | h <;> rcases le_total 0 (g z) with h' | h'
  · exact ENNReal.ofReal_add h h'
  · rcases mul_nonneg_iff.1 (hf0 z) with ⟨_, h2⟩ | ⟨h1, _⟩
    · rw [le_antisymm h' h2, add_zero, ENNReal.ofReal_zero, add_zero]
    · rw [le_antisymm h1 h, zero_add, ENNReal.ofReal_zero, zero_add]
  · rcases mul_nonneg_iff.1 (hf0 z) with ⟨h1, _⟩ | ⟨_, h2⟩
    · rw [le_antisymm h h1, zero_add, ENNReal.ofReal_zero, zero_add]
    · rw [le_antisymm h2 h', add_zero, ENNReal.ofReal_zero, add_zero]
  · rw [ENNReal.ofReal_of_nonpos h, ENNReal.ofReal_of_nonpos h', add_zero,
      ENNReal.ofReal_of_nonpos (add_nonpos h h')]

private lemma isFiniteMeasure_testMeasPos_of {f : ℂ → ℝ} (hf : Continuous f) (hc : HasCompactSupport f) :
    IsFiniteMeasure (testMeasPos f) :=
  isFiniteMeasure_withDensity_ofReal (hf.integrable_of_hasCompactSupport hc).hasFiniteIntegral

/-- The energy of the positive part is finite in a window which misses a closed connected set with two points. -/
lemma dualNormSq_testMeasPos_lt_top_of_cut {W : Window} {C : Set ℂ} (hC : IsClosed C) (hco : IsConnected C)
    (hnt : C.Nontrivial) (hW : Disjoint (points W) C) {ψ : ℂ → ℝ}
    (hψ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ) (hψc : HasCompactSupport ψ) :
    dualNormSq (points W) (zeroSpace (points W)) (testMeasPos ψ) < ⊤ := by
  obtain ⟨a, ha, b, hb, hab⟩ := hnt
  set ρ : ℝ := dist a b / 16 with hρ
  have hρ0 : 0 < ρ := by
    have := dist_pos.2 hab
    positivity
  have key : ∀ S : Finset ℂ, ∀ ψ : ℂ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ ⋃ c ∈ S, ball c ρ →
      dualNormSq (points W) (zeroSpace (points W)) (testMeasPos ψ) < ⊤ := by
    intro S
    induction S using Finset.induction with
    | empty =>
      intro ψ _ _ hs
      have h0 : ψ = 0 := tsupport_eq_empty_iff.1 (subset_empty_iff.1 (by simpa using hs))
      have : testMeasPos ψ = 0 := by
        rw [h0]
        unfold testMeasPos
        simp
      rw [this]
      refine lt_of_le_of_lt (iSup₂_le fun f _ => ?_) ENNReal.zero_lt_top
      simp
    | insert c S _ ih =>
      intro ψ hψ hψc hs
      let β : ContDiffBump c := ⟨ρ, 3 * ρ / 2, hρ0, by linarith⟩
      set f : ℂ → ℝ := fun z => β z * ψ z with hf
      set g : ℂ → ℝ := fun z => (1 - β z) * ψ z with hg
      have hfs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f := β.contDiff.mul hψ
      have hgs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g := (contDiff_const.sub β.contDiff).mul hψ
      have hfc : HasCompactSupport f := hψc.mul_left
      have hgc : HasCompactSupport g := hψc.mul_left
      have e : ψ = f + g := by
        funext z
        show ψ z = β z * ψ z + (1 - β z) * ψ z
        ring
      have hfg : ∀ z, 0 ≤ f z * g z := fun z => by
        have h1 : 0 ≤ β z := β.nonneg
        have h2 : 0 ≤ 1 - β z := sub_nonneg.2 β.le_one
        have : f z * g z = (β z * (1 - β z)) * (ψ z * ψ z) := by
          simp only [hf, hg]
          ring
        rw [this]
        exact mul_nonneg (mul_nonneg h1 h2) (mul_self_nonneg _)
      have hfin_f : dualNormSq (points W) (zeroSpace (points W)) (testMeasPos f) < ⊤ := by
        set E : Set ℂ := C \ ball c (2 * ρ) with hE
        have hEc : IsClosed E := hC.sdiff isOpen_ball
        let D' : Window := ⟨Eᶜ, hEc.isOpen_compl⟩
        obtain ⟨z₀, hz₀, hfar⟩ : ∃ z₀ ∈ C, 4 * ρ < dist z₀ c := by
          have h := dist_triangle a c b
          rw [dist_comm c b] at h
          have h16 : dist a b = 16 * ρ := by rw [hρ]; ring
          by_cases h1 : 4 * ρ < dist a c
          · exact ⟨a, ha, h1⟩
          · exact ⟨b, hb, by linarith [not_lt.1 h1]⟩
        have hD' : ZBAdmissible D' := by
          refine IGBlueprint.Lib.N79_1Cut.zbAdmissible_of_circles (z₀ := z₀) (r := ρ) hρ0 fun s hs0 hs1 => ?_
          obtain ⟨y, hy, hys⟩ : ∃ y ∈ C, dist y z₀ = s := by
            obtain ⟨y', hy', hfar'⟩ : ∃ y' ∈ C, s ≤ dist y' z₀ := by
              have h := dist_triangle a z₀ b
              rw [dist_comm z₀ b] at h
              have h16 : dist a b = 16 * ρ := by rw [hρ]; ring
              by_cases h1 : s ≤ dist a z₀
              · exact ⟨a, ha, h1⟩
              · exact ⟨b, hb, by linarith [not_le.1 h1]⟩
            have hcont : ContinuousOn (fun y => dist y z₀) C := (continuous_id.dist continuous_const).continuousOn
            have := hco.isPreconnected.intermediate_value hz₀ hy' hcont
            obtain ⟨y, hy, he⟩ := this ⟨by rw [dist_self]; exact hs0.le, hfar'⟩
            exact ⟨y, hy, he⟩
          refine ⟨y, fun h => h ⟨hy, fun hyc => ?_⟩, by rw [← dist_eq_norm]; exact hys⟩
          rw [mem_ball] at hyc
          have h := dist_triangle z₀ y c
          rw [dist_comm z₀ y] at h
          linarith
        have hWD : points W ⊆ points D' := fun z hz h => hW.ne_of_mem hz h.1 rfl
        have hfD : tsupport f ⊆ points D' := by
          have h1 : tsupport f ⊆ closedBall c (3 * ρ / 2) :=
            (tsupport_mul_subset_left (f := fun z => β z) (g := ψ)).trans β.tsupport_eq.subset
          intro z hz h
          have h2 := mem_closedBall.1 (h1 hz)
          exact h.2 (mem_ball.2 (by linarith))
        have h := ((hD' ⟨f, hfs, hfc, hfD⟩).1).2.2
        exact lt_of_le_of_lt (QuantumZipper.K3.dualNormSq_zeroSpace_mono W.isOpen hWD) h
      have hfin_g : dualNormSq (points W) (zeroSpace (points W)) (testMeasPos g) < ⊤ := by
        refine ih g hgs hgc fun z hz => ?_
        have h1 : z ∈ tsupport ψ := tsupport_mul_subset_right (f := fun z => 1 - β z) (g := ψ) hz
        have h2 : z ∉ ball c ρ := by
          intro h
          refine notMem_tsupport_iff_eventuallyEq.2 ?_ hz
          filter_upwards [isOpen_ball.mem_nhds h] with w hw
          have : β w = 1 := β.one_of_mem_closedBall (ball_subset_closedBall hw)
          simp [hg, this]
        have h3 := hs h1
        rw [Finset.set_biUnion_insert] at h3
        exact h3.resolve_left h2
      have := isFiniteMeasure_testMeasPos_of hfs.continuous hfc
      have := isFiniteMeasure_testMeasPos_of hgs.continuous hgc
      rw [e, testMeasPos_add_eq hfs.continuous hfg hgs.continuous]
      exact IGBlueprint.Lib.N79_1Disc.dualNormSq_add_lt_top _ _ _ hfin_f hfin_g
  obtain ⟨t, -, htf, ht⟩ := hψc.isCompact.finite_cover_balls hρ0
  refine key htf.toFinset ψ hψ hψc (ht.trans ?_)
  simp

/-- Both parts of a test function of `D` have finite energy in a window `W ⊆ D`; in the plane, in a window which misses
a closed connected set with two points. -/
lemma dualNormSq_test_lt_top {D W : Window} (hD : Greenian D ∨ D = ⊤) (hWD : points W ⊆ points D)
    (hC : D = ⊤ → ∃ C : Set ℂ, IsClosed C ∧ IsConnected C ∧ C.Nontrivial ∧ Disjoint (points W) C)
    (φ : Test D) :
    dualNormSq (points W) (zeroSpace (points W)) (testMeasPos φ) < ⊤ ∧
      dualNormSq (points W) (zeroSpace (points W)) (testMeasNeg φ) < ⊤ := by
  rcases hD with hD | hD
  · have h := hD.2 φ
    exact ⟨lt_of_le_of_lt (QuantumZipper.K3.dualNormSq_zeroSpace_mono W.isOpen hWD) h.1.2.2,
      lt_of_le_of_lt (QuantumZipper.K3.dualNormSq_zeroSpace_mono W.isOpen hWD) h.2.2.2⟩
  · obtain ⟨C, hCc, hCo, hCn, hd⟩ := hC hD
    have e : testMeasNeg φ = testMeasPos (fun z => -φ z) := rfl
    refine ⟨dualNormSq_testMeasPos_lt_top_of_cut hCc hCo hCn hd φ.contDiff φ.hasCompactSupport, ?_⟩
    rw [e]
    exact dualNormSq_testMeasPos_lt_top_of_cut hCc hCo hCn hd φ.contDiff.neg φ.hasCompactSupport.neg

/-- The zero boundary covariance converges along open sets increasing to a window in which the two parts of the test
function have finite energy. -/
lemma greenCov_tendsto_of_increasing {D : Window} (V : ℕ → Set ℂ) (ho : ∀ n, IsOpen (V n)) (hm : Monotone V)
    (φ : Test D)
    (hp : dualNormSq (⋃ n, V n) (zeroSpace (⋃ n, V n)) (testMeasPos φ) < ⊤)
    (hn : dualNormSq (⋃ n, V n) (zeroSpace (⋃ n, V n)) (testMeasNeg φ) < ⊤) :
    Tendsto (fun n => zeroGFFTestCov (V n) φ φ) atTop (𝓝 (zeroGFFTestCov (⋃ n, V n) φ φ)) := by
  have : IsFiniteMeasure (testMeasPos φ) :=
    isFiniteMeasure_testMeasPos_of φ.contDiff.continuous φ.hasCompactSupport
  have : IsFiniteMeasure (testMeasNeg φ) :=
    isFiniteMeasure_testMeasPos_of φ.contDiff.continuous.neg φ.hasCompactSupport.neg
  have hex : ∀ K, IsCompact K → K ⊆ ⋃ n, V n → ∀ᶠ n in atTop, K ⊆ V n := by
    intro K hK hKs
    obtain ⟨n, hn⟩ := hK.elim_directed_cover V ho hKs hm.directed_le
    exact eventually_atTop.2 ⟨n, fun k hk => hn.trans (hm hk)⟩
  have h : ∀ μ ν : Measure ℂ, [IsFiniteMeasure μ] → [IsFiniteMeasure ν] →
      dualNormSq (⋃ n, V n) (zeroSpace (⋃ n, V n)) μ < ⊤ →
      dualNormSq (⋃ n, V n) (zeroSpace (⋃ n, V n)) ν < ⊤ →
      Tendsto (fun n => dualCov (V n) (zeroSpace (V n)) μ ν) atTop
        (𝓝 (dualCov (⋃ n, V n) (zeroSpace (⋃ n, V n)) μ ν)) := fun μ ν _ _ hμ hν =>
    IGBlueprint.Lib.N79_1Disc.tendsto_dualCov hm (fun n => subset_iUnion V n) hex μ ν hμ hν
  unfold zeroGFFTestCov
  exact (((h _ _ hp hp).sub (h _ _ hp hn)).sub (h _ _ hn hp)).add (h _ _ hn hn)

end IGBlueprint.PrintedIV
