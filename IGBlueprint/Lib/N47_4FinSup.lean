import IGBlueprint.Lib.N47_4FinUni

/-!
# Node 47.4, the law of the field in the cells: countably many unit tests suffice

`unit_sup`: for a test `φ` and `ε > 0` there are countably many unit Dirichlet tests such that for each nonempty open `O` in the half-plane one of
them has its support in `O` and `(∫ v φ)² ≤ σ²_O(φ) ≤ (∫ v φ)² + ε`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical RealInnerProductSpace

namespace IGBlueprint.Lib.N47_4Fin

open IGBlueprint InteractingSLE QuantumZipper QuantumZipper.K3 QuantumZipper.Thm11Asm LQGMetric InteractingSLE.LocalSets LQGMetric.MarkovZB
  LQGMetric.MarkovNorm
open IGBlueprint.Lib.N42_1Fin (gc)

/-- The vector of a test in the energy space of an open set. -/
abbrev vec (O : Set ℂ) (v : ℂ → ℝ) : GradSpace O := gradFeat O v

variable {O : Set ℂ}

theorem vec_smul (O : Set ℂ) (c : ℝ) {v : HTest} (hv : tsupport (v : ℂ → ℝ) ⊆ O) : vec O (c • v : HTest) = c • vec O v :=
  gradFeat_smul (isDNSpace_zeroSpace O) c (f := v) ⟨v.contDiff, v.hasCompactSupport, hv⟩

theorem pair_vec (hO : IsOpen O) (hOH : O ⊆ IGBlueprint.H) {v : HTest} (hv : tsupport (v : ℂ → ℝ) ⊆ O) :
    dirPair (points hWin) v v = ‖vec O v‖ ^ 2 := by
  rw [← N2_2Integrand.inner_covVec_dirTest hO hOH hv hv, N2_2Integrand.covVec_dirTest hO hOH v hv, real_inner_self_eq_norm_sq]

theorem int_vec (hO : IsOpen O) (hOH : O ⊆ IGBlueprint.H) {v : HTest} (hv : tsupport (v : ℂ → ℝ) ⊆ O) (φ : HTest) :
    ∫ z, v z * φ z = ⟪vec O v, covVec O φ⟫ := by
  rw [← N2_2Integrand.inner_covVec_dirTest_left hO hOH hv φ, N2_2Integrand.covVec_dirTest hO hOH v hv]

theorem gc_vec (hO : IsOpen O) (hOH : O ⊆ IGBlueprint.H) (φ : HTest) : gc O φ φ = ‖covVec O φ‖ ^ 2 := N42_1Fin.cov_sq hO hOH φ

theorem unit_iff (hO : IsOpen O) (hOH : O ⊆ IGBlueprint.H) {v : HTest} (hv : tsupport (v : ℂ → ℝ) ⊆ O) :
    OrthonormalTests (one v) ↔ ‖vec O v‖ = 1 := by
  have h1 : OrthonormalTests (one v) ↔ dirPair (points hWin) v v = 1 := by
    constructor
    · intro h; have := h 0 0; rwa [ite_eq_left rfl] at this
    · intro h i j; rw [Subsingleton.elim i j, ite_eq_left rfl]; exact h
  rw [h1, pair_vec hO hOH hv]
  constructor
  · intro h
    nlinarith [norm_nonneg (vec O v)]
  · intro h; rw [h]; norm_num

/-- A unit test gives a lower bound. -/
theorem unit_le (hO : IsOpen O) (hOH : O ⊆ IGBlueprint.H) {v : HTest} (hv : tsupport (v : ℂ → ℝ) ⊆ O) (h1 : OrthonormalTests (one v)) (φ : HTest) :
    (∫ z, v z * φ z) ^ 2 ≤ gc O φ φ := by
  rw [int_vec hO hOH hv, gc_vec hO hOH, ← sq_abs]
  have := abs_real_inner_le_norm (vec O v) (covVec O φ)
  rw [(unit_iff hO hOH hv).1 h1, one_mul] at this
  exact pow_le_pow_left₀ (abs_nonneg _) this 2

/-- Normalisation of a test. -/
theorem normed (hO : IsOpen O) (hOH : O ⊆ IGBlueprint.H) {v : HTest} (hv : tsupport (v : ℂ → ℝ) ⊆ O) (h0 : vec O v ≠ 0) (φ : HTest) :
    ∃ w : HTest, tsupport (w : ℂ → ℝ) ⊆ O ∧ OrthonormalTests (one w) ∧ ∫ z, w z * φ z = ‖vec O v‖⁻¹ * ⟪vec O v, covVec O φ⟫ := by
  have hs : tsupport ((‖vec O v‖⁻¹ • v : HTest) : ℂ → ℝ) ⊆ O := (closure_mono (Function.support_const_smul_subset _ _)).trans hv
  refine ⟨‖vec O v‖⁻¹ • v, hs, (unit_iff hO hOH hs).2 ?_, ?_⟩
  · rw [vec_smul O _ hv, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h0)]
  · rw [int_vec hO hOH hs, vec_smul O _ hv, real_inner_smul_left]

/-- **One open set.** -/
theorem unit_near (hO : IsOpen O) (hOH : O ⊆ IGBlueprint.H) (hne : O.Nonempty) (φ : HTest) {ε : ℝ} (hε : 0 < ε) :
    ∃ v : HTest, tsupport (v : ℂ → ℝ) ⊆ O ∧ OrthonormalTests (one v) ∧ gc O φ φ ≤ (∫ z, v z * φ z) ^ 2 + ε := by
  have test : ∀ f : zsSub O, ∃ v : HTest, (v : ℂ → ℝ) = f.1 ∧ tsupport (v : ℂ → ℝ) ⊆ O := fun f =>
    ⟨⟨f.1, f.2.1, f.2.2.1, f.2.2.2.trans hOH⟩, rfl, f.2.2.2⟩
  by_cases hx : covVec O φ = 0
  · obtain ⟨g, hg, hpos⟩ := exists_pos_energy_zeroSpace_m7d hO hne
    obtain ⟨v, hv, hvs⟩ := test ⟨g, hg⟩
    have h1 : vec O v ≠ 0 := by
      intro h0
      have h2 := norm_gradFeat_sq (D := O) ((isDNSpace_zeroSpace O).smooth g hg) ((isDNSpace_zeroSpace O).energy g hg)
      have h3 : gradFeat O g = 0 := by rw [← show (v : ℂ → ℝ) = g from hv]; exact h0
      rw [h3, norm_zero] at h2
      exact hpos.ne' (by linarith)
    obtain ⟨w, hw, hw1, -⟩ := normed hO hOH hvs h1 φ
    refine ⟨w, hw, hw1, ?_⟩
    rw [gc_vec hO hOH, hx, norm_zero]
    nlinarith [sq_nonneg (∫ z, w z * φ z)]
  · obtain ⟨f, hf⟩ := exists_tendsto_gradFeat_covVec ⟨O, hO⟩ φ
    have hf' : Tendsto (fun n => gradFeat O (f n).1) atTop (𝓝 (covVec O φ)) := hf
    have h1 : Tendsto (fun n => (‖gradFeat O (f n).1‖⁻¹ * ⟪gradFeat O (f n).1, covVec O φ⟫) ^ 2) atTop
        (𝓝 ((‖covVec O φ‖⁻¹ * ⟪covVec O φ, covVec O φ⟫) ^ 2)) :=
      ((hf'.norm.inv₀ (norm_ne_zero_iff.2 hx)).mul (hf'.inner tendsto_const_nhds)).pow 2
    have h2 : (‖covVec O φ‖⁻¹ * ⟪covVec O φ, covVec O φ⟫) ^ 2 = gc O φ φ := by
      rw [gc_vec hO hOH, real_inner_self_eq_norm_sq]
      have := norm_ne_zero_iff.2 hx
      field_simp
    rw [h2] at h1
    obtain ⟨n, hn, hn0⟩ := ((h1.eventually (lt_mem_nhds (show gc O φ φ - ε < gc O φ φ by linarith))).and
      (hf'.eventually (isOpen_ne.mem_nhds hx))).exists
    obtain ⟨v, hv, hvs⟩ := test (f n)
    have e : vec O v = gradFeat O (f n).1 := by rw [← hv]
    obtain ⟨w, hw, hw1, hw2⟩ := normed hO hOH hvs (e ▸ hn0) φ
    refine ⟨w, hw, hw1, ?_⟩
    rw [hw2, e]
    linarith

/-- **Countably many unit tests suffice.** -/
theorem unit_sup (φ : HTest) {ε : ℝ} (hε : 0 < ε) : ∃ v : ℕ → HTest, (∀ k, OrthonormalTests (one (v k))) ∧
    ∀ O : Set ℂ, IsOpen O → O ⊆ IGBlueprint.H → O.Nonempty →
      ∃ k, tsupport (v k : ℂ → ℝ) ⊆ O ∧ (∫ z, v k z * φ z) ^ 2 ≤ gc O φ φ ∧ gc O φ φ ≤ (∫ z, v k z * φ z) ^ 2 + ε := by
  set 𝓑 := TopologicalSpace.countableBasis ℂ with h𝓑
  have hB := TopologicalSpace.isBasis_countableBasis ℂ
  -- the best value on a finite union of basic sets
  let I := {s : Finset 𝓑 // ∃ v : HTest, OrthonormalTests (one v) ∧ tsupport (v : ℂ → ℝ) ⊆ ⋃ b ∈ s, (b : Set ℂ)}
  have : Countable 𝓑 := (TopologicalSpace.countable_countableBasis ℂ).to_subtype
  have hbd : ∀ v : HTest, OrthonormalTests (one v) → (∫ z, v z * φ z) ^ 2 ≤ gc IGBlueprint.H φ φ := fun v hv =>
    unit_le QuantumZipper.isOpen_H subset_rfl (N2_2Integrand.tsupport_test v) hv φ
  have hch : ∀ s : I, ∃ w : HTest, OrthonormalTests (one w) ∧ tsupport (w : ℂ → ℝ) ⊆ (⋃ b ∈ s.1, (b : Set ℂ)) ∧
      ∀ v : HTest, OrthonormalTests (one v) → tsupport (v : ℂ → ℝ) ⊆ (⋃ b ∈ s.1, (b : Set ℂ)) →
        (∫ z, v z * φ z) ^ 2 ≤ (∫ z, w z * φ z) ^ 2 + ε / 2 := by
    intro s
    set A : Set ℝ := {x | ∃ v : HTest, OrthonormalTests (one v) ∧ tsupport (v : ℂ → ℝ) ⊆ (⋃ b ∈ s.1, (b : Set ℂ)) ∧ x = (∫ z, v z * φ z) ^ 2} with hA
    have hAne : A.Nonempty := by obtain ⟨v, h1, h2⟩ := s.2; exact ⟨_, v, h1, h2, rfl⟩
    have hAb : BddAbove A := ⟨gc IGBlueprint.H φ φ, by rintro x ⟨v, h1, -, rfl⟩; exact hbd v h1⟩
    obtain ⟨x, ⟨w, h1, h2, rfl⟩, hx⟩ := exists_lt_of_lt_csSup hAne (show sSup A - ε / 2 < sSup A by linarith)
    exact ⟨w, h1, h2, fun v h3 h4 => by linarith [le_csSup hAb ⟨v, h3, h4, rfl⟩]⟩
  choose w hw1 hw2 hw3 using hch
  have fin : ∀ O : Set ℂ, IsOpen O → ∀ v : HTest, tsupport (v : ℂ → ℝ) ⊆ O →
      ∃ s : Finset 𝓑, tsupport (v : ℂ → ℝ) ⊆ (⋃ b ∈ s, (b : Set ℂ)) ∧ (⋃ b ∈ s, (b : Set ℂ)) ⊆ O := by
    intro O hO v hv
    let J := {b : 𝓑 // (b : Set ℂ) ⊆ O}
    obtain ⟨t, ht⟩ := v.hasCompactSupport.isCompact.elim_finite_subcover (fun b : J => (b.1 : Set ℂ)) (fun b => hB.isOpen b.1.2) fun z hz => by
      obtain ⟨b, hb, hzb, hbO⟩ := hB.exists_subset_of_mem_open (hv hz) hO
      exact mem_iUnion.2 ⟨⟨⟨b, hb⟩, hbO⟩, hzb⟩
    refine ⟨t.image Subtype.val, fun z hz => ?_, fun z hz => ?_⟩
    · obtain ⟨b, hb, hzb⟩ := mem_iUnion₂.1 (ht hz)
      exact mem_iUnion₂.2 ⟨b.1, Finset.mem_image_of_mem _ hb, hzb⟩
    · obtain ⟨b, hb, hzb⟩ := mem_iUnion₂.1 hz
      obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hb
      exact c.2 hzb
  have hIne : Nonempty I := by
    obtain ⟨v, h1, h2, -⟩ := unit_near QuantumZipper.isOpen_H subset_rfl ⟨Complex.I, by show 0 < Complex.I.im; simp⟩ φ hε
    obtain ⟨s, hs, -⟩ := fin _ QuantumZipper.isOpen_H v h1
    exact ⟨⟨s, v, h2, hs⟩⟩
  obtain ⟨e, he⟩ := exists_surjective_nat I
  refine ⟨fun k => w (e k), fun k => hw1 _, fun O hO hOH hne => ?_⟩
  obtain ⟨v, h1, h2, h3⟩ := unit_near hO hOH hne φ (half_pos hε)
  obtain ⟨s, hs, hsO⟩ := fin O hO v h1
  obtain ⟨k, hk⟩ := he ⟨s, v, h2, hs⟩
  have h4 : tsupport (w (e k) : ℂ → ℝ) ⊆ O := by rw [hk]; exact (hw2 _).trans hsO
  refine ⟨k, h4, unit_le hO hOH h4 (hw1 _) φ, ?_⟩
  have h5 := hw3 (e k) v h2 (by rw [hk]; exact hs)
  linarith

end IGBlueprint.Lib.N47_4Fin
