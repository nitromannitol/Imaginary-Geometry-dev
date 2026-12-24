import IGBlueprint.Lib.PrintedP5A3ClosedHS
import IGBlueprint.Lib.PrintedP5LineDefs
import IGBlueprint.Lib.N30_4FinEne
import IGBlueprint.Lib.N30_4FinEneLim
import IGBlueprint.Lib.N30_2CompletedTruncation
import IGBlueprint.Lib.N30_2EnergyHarmonic
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho

/-!
# One sample: the energy representative of the mean, and the outer boundary values

From square-summable pairings along a Gram-Schmidt family and convergence along small tests: an element `v` of the
energy space represented by `θ u` (`rep_of_data`), and from it the outer boundary values (`member_of_rep_closed`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric TopologicalSpace InnerProductSpace
open scoped Real RealInnerProductSpace

namespace IGBlueprint.PrintedP5.Ene

open IGBlueprint IGBlueprint.Lib.N26_1Fin QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB
open LQGMetric.MarkovHarm IGBlueprint.Lib IGBlueprint.Lib.N30_2MultiplierRiesz
open IGBlueprint.Lib.N30_2CompletedMultiplier IGBlueprint.Lib.N30_2EnergyTesting IGBlueprint.Lib.N30_4FinEne
open IGBlueprint.Lib.N30_2LocalEnergySpace IGBlueprint.Lib.N30_2BoundaryGaussian
open IGBlueprint.Lib.N30_2CompletedTruncation

variable {U A : Window}

theorem gradLin_inj (hne : (U : Set ℂ).Nonempty) (hU : ZBAdmissible U) : Function.Injective (gradLin U) := by
  refine (injective_iff_map_eq_zero _).2 fun g hg => ?_
  let φ : Test U := ⟨g.1, g.2.1, g.2.2.1, g.2.2.2⟩
  have h := tv_inner hne hU φ g
  rw [hg, inner_zero_right] at h
  have hc : Continuous fun z => g.1 z * g.1 z := g.2.1.continuous.mul g.2.1.continuous
  have h0 : (fun z => g.1 z * g.1 z) =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun z => mul_self_nonneg _)
      (hc.integrable_of_hasCompactSupport g.2.2.1.mul_left)).1 h.symm
  have h1 := (Continuous.ae_eq_iff_eq volume hc continuous_const).1 h0
  refine Subtype.ext (funext fun z => ?_)
  exact mul_self_eq_zero.1 (congrFun h1 z)

theorem norm_sum_orth {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {e : ℕ → E}
    (he1 : ∀ k, e k ≠ 0 → ‖e k‖ = 1) (heo : Pairwise fun i j => ⟪e i, e j⟫ = 0) (c : ℕ → ℝ) (t : Finset ℕ) :
    ‖∑ k ∈ t, c k • e k‖ ^ 2 ≤ ∑ k ∈ t, c k ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [inner_sum, Finset.sum_eq_single_of_mem i hi fun j _ hj => by
    rw [real_inner_smul_left, real_inner_smul_right, heo hj.symm, mul_zero, mul_zero]]
  rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
  have h1 : ‖e i‖ ^ 2 ≤ 1 := by
    by_cases h : e i = 0
    · rw [h, norm_zero]; norm_num
    · rw [he1 i h, one_pow]
  nlinarith [sq_nonneg (c i)]

theorem summable_orth {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {e : ℕ → E}
    (he1 : ∀ k, e k ≠ 0 → ‖e k‖ = 1) (heo : Pairwise fun i j => ⟪e i, e j⟫ = 0) {c : ℕ → ℝ}
    (hc : Summable fun k => c k ^ 2) : Summable fun k => c k • e k := by
  refine summable_iff_vanishing_norm.2 fun ε hε => ?_
  obtain ⟨s, hs⟩ := summable_iff_vanishing_norm.1 hc (ε ^ 2) (by positivity)
  refine ⟨s, fun t ht => ?_⟩
  have h := hs t ht
  rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun k _ => sq_nonneg _)] at h
  exact lt_of_pow_lt_pow_left₀ 2 hε.le ((norm_sum_orth he1 heo c t).trans_lt h)

theorem test_int {q : ℂ → ℝ} (hq : ContinuousOn q U) (φ : Test U) : Integrable fun z => q z * φ z :=
  N30_2EnergyLocalRep.integrable_mul_test hq φ

/-- The pairing of a continuous function with the densities of the compact tests. -/
def lapPair (q : ℂ → ℝ) (hq : ContinuousOn q U) : zsSub (U : Set ℂ) →ₗ[ℝ] ℝ where
  toFun x := ∫ z, q z * cmTestOn x z
  map_add' x y := by
    rw [← integral_add (test_int hq _) (test_int hq _)]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    have e : cmTestOn (x + y) z = cmTestOn x z + cmTestOn y z :=
      congrArg (fun φ : TestC => φ z) (cmTest_add x.2 y.2 (x + y).2)
    simp only [e]
    ring
  map_smul' a x := by
    rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    have e : cmTestOn (a • x) z = a * cmTestOn x z :=
      congrArg (fun φ : TestC => φ z) (cmTest_smul a x.2 (a • x).2)
    simp only [e]
    ring

/-- **The representative.** -/
theorem rep_of_data (hne : (U : Set ℂ).Nonempty) (hU : ZBAdmissible U) (hAU : A ≤ U) {u : ℂ → ℝ}
    (hu : Harmonic (points A) u) {T : Fld U} (hT : Represents T (points A) u) {θ : ℂ → ℝ} (hθ : Sm θ)
    (hθA : tsupport θ ∩ U ⊆ A) (hq : ContinuousOn (fun z => θ z * u z) U)
    {f : ℕ × ℕ → ℕ → zsSub (U : Set ℂ)} (hf : ∀ j n, ‖testVector (distGen U j - cmTestOn (f j n))‖ ≤ (1 / 2 : ℝ) ^ n)
    (hlim : ∀ j, Tendsto (fun n => T (cutoffTest θ hθ (distGen U j - cmTestOn (f j n)))) atTop (𝓝 0))
    {enum : ℕ → (ℕ × ℕ) × ℕ} (henum : Function.Surjective enum) {g : ℕ → zsSub (U : Set ℂ)}
    (hg : ∀ k, gradLin U (g k) = gramSchmidtNormed ℝ (fun k => gradLin U (f (enum k).1 (enum k).2)) k)
    {h : ℕ → zsSub (U : Set ℂ)} (hh : ∀ k, tsupport (h k).1 ⊆ A)
    (hsum : Summable fun k => (T (cutoffTest θ hθ (cmTestOn (g k)) - cmTestOn (testMul U θ hθ (g k))
      - cmTestOn (h k))) ^ 2) :
    ∃ v : gradClosure U (zeroSpace U), EnergyRep v (fun z => θ z * u z) := by
  set q : ℂ → ℝ := fun z => θ z * u z with hqdef
  set F : ℕ → zsSub (U : Set ℂ) := fun k => f (enum k).1 (enum k).2 with hF
  set e : ℕ → gradClosure U (zeroSpace U) := gramSchmidtNormed ℝ (fun k => gradLin U (F k)) with he
  have he1 : ∀ k, e k ≠ 0 → ‖e k‖ = 1 := fun k hk => gramSchmidtNormed_unit_length' hk
  have heo : Pairwise fun i j => ⟪e i, e j⟫ = 0 := fun i j hij => by
    simp only [he, gramSchmidtNormed, real_inner_smul_left, real_inner_smul_right,
      gramSchmidt_orthogonal ℝ _ hij, mul_zero]
  have hcm : ∀ x : zsSub (U : Set ℂ), tsupport x.1 ⊆ A → T (cmTestOn x) = 0 := by
    intro x hx
    have h1 : tsupport (cmTestOn x : ℂ → ℝ) ⊆ A := (tsupport_cmTest_subset x.2).trans hx
    rw [hT _ h1]
    exact HarmLoc.integral_mul_cmTest_of_harmonic A.isOpen hu (zsTest x.2) hx
  have hcut : ∀ φ : Test U, T (cutoffTest θ hθ φ) = ∫ z, q z * φ z := by
    intro φ
    have h1 : tsupport (cutoffTest θ hθ φ : ℂ → ℝ) ⊆ A := fun z hz =>
      hθA ⟨(tsupport_mul_subset_left (f := θ) (g := φ)) hz,
        φ.tsupport_subset ((tsupport_mul_subset_right (f := θ) (g := φ)) hz)⟩
    rw [hT _ h1]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    show u z * (θ z * φ z) = θ z * u z * φ z
    ring
  set a : ℕ → ℝ := fun k => T (cutoffTest θ hθ (cmTestOn (g k)) - cmTestOn (testMul U θ hθ (g k))
    - cmTestOn (h k)) with ha
  have haq : ∀ k, a k = ∫ z, q z * cmTestOn (g k) z := by
    intro k
    have h1 : tsupport (testMul U θ hθ (g k)).1 ⊆ A := fun z hz =>
      hθA ⟨(tsupport_mul_subset_left (f := θ) (g := (g k).1)) hz,
        (g k).2.2.2 ((tsupport_mul_subset_right (f := θ) (g := (g k).1)) hz)⟩
    simp only [ha, map_sub, hcm _ h1, hcm _ (hh k), sub_zero, hcut]
  have hs : Summable fun k => a k • e k := summable_orth he1 heo hsum
  set v := ∑' k, a k • e k with hv
  have hev : ∀ j, ⟪e j, v⟫ = a j := by
    intro j
    have h1 : ⟪e j, v⟫ = ∑' k, ⟪e j, a k • e k⟫ := (innerSL ℝ (e j)).map_tsum hs
    rw [h1, tsum_eq_single j fun k hk => by rw [real_inner_smul_right, heo hk.symm, mul_zero],
      real_inner_smul_right, real_inner_self_eq_norm_sq]
    by_cases h0 : e j = 0
    · have hg0 : g j = 0 := gradLin_inj hne hU (by rw [hg j, map_zero]; exact h0)
      have : a j = 0 := by
        rw [haq j, hg0]
        exact (lapPair q hq).map_zero
      rw [this, zero_mul]
    · rw [he1 j h0, one_pow, mul_one]
  set L1 : zsSub (U : Set ℂ) →ₗ[ℝ] ℝ := ((innerSL ℝ v : _ →L[ℝ] ℝ) : _ →ₗ[ℝ] ℝ) ∘ₗ gradLin U with hL1
  have hL1a : ∀ x, L1 x = ⟪gradLin U x, v⟫ := fun x => real_inner_comm _ _
  have hon : EqOn L1 (lapPair q hq) (Submodule.span ℝ (range g)) := by
    refine LinearMap.eqOn_span ?_
    rintro _ ⟨j, rfl⟩
    rw [hL1a, hg j]
    exact (hev j).trans (haq j)
  have hFv : ∀ k, ⟪gradLin U (F k), v⟫ = ∫ z, q z * cmTestOn (F k) z := by
    intro k
    have h1 : gradLin U (F k) ∈ Submodule.span ℝ (range e) := by
      rw [he, span_gramSchmidtNormed_range, span_gramSchmidt]
      exact Submodule.subset_span ⟨k, rfl⟩
    have h2 : range e = gradLin U '' range g := by
      rw [← range_comp]
      exact congrArg range (funext fun j => (hg j).symm)
    rw [h2, ← Submodule.map_span] at h1
    obtain ⟨y, hy, hyF⟩ := h1
    have : y = F k := gradLin_inj hne hU hyF
    have h3 := hon (this ▸ hy : F k ∈ Submodule.span ℝ (range g))
    rw [hL1a] at h3
    exact h3
  refine ⟨v, N30_2EnergyTestFamily.energyRep_of_distGen hne hU hq fun j => ?_⟩
  have hjn : ∀ n, ⟪gradLin U (f j n), v⟫ = ∫ z, q z * cmTestOn (f j n) z := by
    intro n
    obtain ⟨k, hk⟩ := henum (j, n)
    have h1 := hFv k
    simp only [hF, hk] at h1
    exact h1
  have h2 : Tendsto (fun n => testVector (distGen U j - cmTestOn (f j n))) atTop (𝓝 0) :=
    squeeze_zero_norm (hf j) (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  have h3 : Tendsto (fun n => gradLin U (f j n)) atTop (𝓝 (testVector (distGen U j))) := by
    have h4 := h2.const_sub (testVector (distGen U j))
    rw [sub_zero] at h4
    refine h4.congr fun n => ?_
    rw [tv_sub hne hU, tv_lap hU, sub_sub_cancel]
  have h5 : Tendsto (fun n => ∫ z, q z * cmTestOn (f j n) z) atTop (𝓝 ⟪testVector (distGen U j), v⟫) :=
    (h3.inner (𝕜 := ℝ) (tendsto_const_nhds (x := v))).congr hjn
  have h6 : Tendsto (fun n => ∫ z, q z * cmTestOn (f j n) z) atTop (𝓝 (∫ z, q z * distGen U j z)) := by
    have h7 := (hlim j).const_sub (∫ z, q z * distGen U j z)
    rw [sub_zero] at h7
    refine h7.congr fun n => ?_
    have e1 : ∫ z, q z * (distGen U j - cmTestOn (f j n)) z
        = (∫ z, q z * distGen U j z) - ∫ z, q z * cmTestOn (f j n) z := by
      rw [← integral_sub (test_int hq _) (test_int hq _)]
      exact integral_congr_ae (ae_of_all _ fun z => mul_sub _ _ _)
    rw [hcut, e1, sub_sub_cancel]
  exact tendsto_nhds_unique h5 h6

/-- **The boundary values from the representative.** -/
theorem member_of_rep_closed (hne : (U : Set ℂ).Nonempty) (hU : ZBAdmissible U) (hAU : A ≤ U) {F : Set ℂ}
    (hF : IsClosed F) (hFA : (U : Set ℂ) \ F ⊆ A) {u θ g : ℂ → ℝ} {v : gradClosure U (zeroSpace U)}
    (hv : EnergyRep v (fun z => θ z * u z)) (hg : Sm g)
    (hc : HasCompactSupport g ∨ HasCompactSupport (fun z => 1 - g z))
    (hgF : Disjoint (tsupport fun z => 1 - g z) F) (hθ1 : EqOn θ 1 (tsupport fun z => 1 - g z)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ φ : Test A, (∫ z, (1 - g z) * u z * φ z) ^ 2 ≤ C * greenCov (points A) φ φ := by
  set β : ℂ → ℝ := fun z => 1 - g z with hβ
  have hβs : Sm β := contDiff_const.sub hg
  have hβc : HasCompactSupport (fderiv ℝ β) := by
    rcases hc with h | h
    · refine HasCompactSupport.intro (h.fderiv ℝ).isCompact fun z hz => ?_
      have h0 : fderiv ℝ g z = 0 := image_eq_zero_of_notMem_tsupport hz
      rw [hβ, fderiv_const_sub, h0, neg_zero]
    · exact h.fderiv ℝ
  obtain ⟨M, hM0, hM⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ z, |β z| ≤ M := by
    rcases hc with h | h
    · obtain ⟨M, hM⟩ := hg.continuous.bounded_above_of_compact_support h
      refine ⟨1 + M, add_nonneg zero_le_one ((norm_nonneg _).trans (hM 0)), fun z => ?_⟩
      have h2 := hM z
      rw [Real.norm_eq_abs] at h2
      calc |1 - g z| ≤ |1| + |g z| := abs_sub _ _
        _ ≤ 1 + M := by rw [abs_one]; linarith
    · obtain ⟨M, hM⟩ := hβs.continuous.bounded_above_of_compact_support h
      exact ⟨M, (norm_nonneg _).trans (hM 0), fun z => hM z⟩
  set w := mulGrad U β hβs v with hw
  have hwr : EnergyRep w (fun z => β z * (θ z * u z)) :=
    N30_2EnergyHarmonic.energyRep_mulGrad hne hU hβs hβc hM0 hM hv
  let B : Opens ℂ := ⟨Fᶜ, hF.isOpen_compl⟩
  have hwS : w ∈ supportedEnergy U B :=
    cutoff_range_supported hne hU hβs (fun z hz => disjoint_left.1 hgF hz) hβc hM0 hM v
  obtain ⟨f, hfB, hft⟩ := exists_supported_approximation (⟨w, hwS⟩ : supportedEnergy U B)
  refine ⟨‖w‖ ^ 2, sq_nonneg _, fun φ => ?_⟩
  let φ' : Test U := ⟨φ, φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset.trans hAU⟩
  have hG : greenCov (points A) φ φ = ‖ambientRiesz A φ'‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← greenCov_eq hU hAU φ' φ']; rfl
  have key : |⟪testVector φ', w⟫| ≤ ‖ambientRiesz A φ'‖ * ‖w‖ := by
    refine le_of_tendsto_of_tendsto' ((tendsto_const_nhds (x := testVector φ')).inner (𝕜 := ℝ) hft).abs
      (hft.norm.const_mul ‖ambientRiesz A φ'‖) fun n => ?_
    have hfA : (f n).1 ∈ zeroSpace (A : Set ℂ) :=
      ⟨(f n).2.1, (f n).2.2.1, fun z hz => hFA ⟨(f n).2.2.2 hz, hfB n hz⟩⟩
    have e1 : ⟪testVector φ', gradLin U (f n)⟫ = ⟪ambientRiesz A φ', gradFeat (A : Set ℂ) (f n).1⟫ := by
      rw [tv_inner hne hU, inner_aR hU hAU φ' hfA]
      rfl
    have e2 : ‖gradFeat (A : Set ℂ) (f n).1‖ = ‖gradLin U (f n)‖ := by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
      rw [← energy_eq_norm hfA, N30_2LocalEnergySpace.norm_gradLin_sq]
      exact (N30_2Around.energy_of_tsupport hfA.2.2).trans (N30_2Around.energy_of_tsupport (f n).2.2.2).symm
    rw [e1, ← e2]
    exact abs_real_inner_le_norm _ _
  have e : ∫ z, (1 - g z) * u z * φ z = ⟪testVector φ', w⟫ := by
    rw [hwr φ']
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    show β z * u z * φ z = β z * (θ z * u z) * φ z
    by_cases h : z ∈ tsupport β
    · rw [hθ1 h, Pi.one_apply, one_mul]
    · rw [image_eq_zero_of_notMem_tsupport h]
      ring
  rw [e, hG, ← sq_abs, mul_comm, ← mul_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) key 2

end IGBlueprint.PrintedP5.Ene
