import IGBlueprint.Lib.N4_1Meas
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! # Node 4.1, fact 5: small pieces of a test, and tests pushed to the coordinate of a launch

* `exists_pieces`: a test is a finite sum, without cancellation, of tests with small supports;
* `exists_push`: the push of a test of the middle cap to the coordinate of a launch, with its support,
  its additivity, and the formula of the local field. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Function
open scoped ENNReal NNReal Manifold ContDiff

namespace IGBlueprint.Lib.N4_1Diff

open IGBlueprint IGBlueprint.Lib.N4_1

/-- **A test cut into small pieces.** -/
theorem exists_pieces {V : Window} (χ : Test V) {ε : ℝ} (hε : 0 < ε) :
    ∃ (ι : Type) (_ : Fintype ι) (χ' : ι → Test V), (∀ z, ∑ i, χ' i z = χ z) ∧
      (∀ z, ∑ i, |χ' i z| = |χ z|) ∧ ∀ i, tsupport (χ' i) ⊆ tsupport χ ∧
        ∀ y ∈ tsupport (χ' i), ∀ y' ∈ tsupport (χ' i), dist y y' < ε := by
  have hK : IsCompact (tsupport χ) := χ.hasCompactSupport
  obtain ⟨t, -, ht⟩ := hK.elim_nhds_subcover (fun c => Metric.ball c (ε / 2))
    fun c _ => Metric.ball_mem_nhds c (half_pos hε)
  obtain ⟨p, hp⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, ℂ) (isClosed_tsupport χ)
    (fun c : {c // c ∈ t} => Metric.ball (c : ℂ) (ε / 2)) (fun _ => Metric.isOpen_ball) (by
      intro z hz
      obtain ⟨c, hc, hzc⟩ := mem_iUnion₂.1 (ht hz)
      exact mem_iUnion.2 ⟨⟨c, hc⟩, hzc⟩)
  have hsm : ∀ c, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (p c : ℂ → ℝ) := fun c =>
    contMDiff_iff_contDiff.1 (p c).contMDiff
  have hsub : ∀ c, tsupport (fun z => p c z * χ z) ⊆ tsupport χ := fun c =>
    tsupport_mul_subset_right (f := fun z => p c z) (g := χ)
  have hone : ∀ z ∈ tsupport χ, ∑ c, p c z = 1 := fun z hz => by
    rw [← p.sum_eq_one hz, finsum_eq_sum_of_fintype]
  refine ⟨{c // c ∈ t}, inferInstance, fun c => ⟨fun z => p c z * χ z, (hsm c).mul χ.contDiff,
    χ.hasCompactSupport.mul_left, (hsub c).trans χ.tsupport_subset⟩, fun z => ?_, fun z => ?_, fun c =>
      ⟨hsub c, fun y hy y' hy' => ?_⟩⟩
  · show ∑ c, p c z * χ z = χ z
    rw [← Finset.sum_mul]
    by_cases hz : z ∈ tsupport χ
    · rw [hone z hz, one_mul]
    · rw [image_eq_zero_of_notMem_tsupport hz, mul_zero]
  · show ∑ c, |p c z * χ z| = |χ z|
    simp only [abs_mul, abs_of_nonneg (p.nonneg _ z)]
    rw [← Finset.sum_mul]
    by_cases hz : z ∈ tsupport χ
    · rw [hone z hz, one_mul]
    · rw [image_eq_zero_of_notMem_tsupport hz, abs_zero, mul_zero]
  · have h1 : tsupport (fun z => p c z * χ z) ⊆ Metric.ball (c : ℂ) (ε / 2) :=
      (tsupport_mul_subset_left (f := fun z => p c z) (g := χ)).trans (hp c)
    have a := h1 hy
    have b := h1 hy'
    rw [Metric.mem_ball] at a b
    calc dist y y' ≤ dist y c + dist y' c := dist_triangle_right _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add a b
      _ = ε := add_halves ε

/-- **The push of the tests of the middle cap to the coordinate of a launch.** -/
theorem exists_push {N : Nest} (hN : N.valid) {A : Launch} (hA : A.valid N) (q : ℝ) :
    ∃ Pu : Test N.middle.inside → HTest,
      (∀ (h : HField) (φ : Test N.middle.inside),
        A.localField N q h φ = h (Pu φ) + ∫ z, -chi q * A.arg z * φ z) ∧
      (∀ (u : ℂ → ℝ) (φ : Test N.middle.inside),
        ∫ y, u y * Pu φ y = ∫ z, u (localCoord A.embed z) * φ z) ∧
      (∀ φ, tsupport (Pu φ) ⊆ localCoord A.embed '' tsupport φ) ∧
      (∀ φ, ∀ z ∈ points N.middle.inside, Pu φ (localCoord A.embed z) ≠ 0 → φ z ≠ 0) ∧
      ∀ {ι : Type} [Fintype ι] (χ : Test N.middle.inside) (χ' : ι → Test N.middle.inside),
        (∀ z, ∑ i, χ' i z = χ z) → (∀ z, ∑ i, |χ' i z| = |χ z|) →
          (∀ y, ∑ i, Pu (χ' i) y = Pu χ y) ∧ ∀ y, ∑ i, |Pu (χ' i) y| = |Pu χ y| := by
  have hsub := middle_subset_outer hN
  obtain ⟨-, -, -, -, -, -, hd, ⟨hac, harg⟩, -⟩ := id hA
  have hinj := (injOn_localCoord hA).mono hsub
  have hd0 : ∀ z ∈ points N.middle.inside, deriv (localCoord A.embed) z ≠ 0 :=
    fun z hz => (harg z (hsub hz)).1
  have hdm := hd.mono hsub
  obtain ⟨Pu, h1, h2, h3, h4⟩ := pullAdd_eq (g := fun z => -chi q * A.arg z) hdm hinj
    (fun z hz => (embed_pt hA (hsub hz)).2) hd0 (continuousOn_const.mul (hac.mono hsub))
  have hval : ∀ (φ : Test N.middle.inside), ∀ z ∈ points N.middle.inside,
      Pu φ (localCoord A.embed z) = φ z / ‖deriv (localCoord A.embed) z‖ ^ 2 := fun φ z hz => by
    rw [eq_div_iff (pow_ne_zero 2 (norm_ne_zero_iff.2 (hd0 z hz)))]; exact h4 φ z hz
  have hout : ∀ (φ : Test N.middle.inside), ∀ y ∉ localCoord A.embed '' points N.middle.inside,
      Pu φ y = 0 := fun φ y hy => image_eq_zero_of_notMem_tsupport fun h => hy (h1 φ h)
  refine ⟨Pu, fun h φ => h2 h φ, h3, fun φ => ?_, fun φ z hz hne h0 => hne ?_, ?_⟩
  · have hc : IsCompact (localCoord A.embed '' tsupport φ) :=
      IsCompact.image_of_continuousOn φ.hasCompactSupport (hdm.continuousOn.mono φ.tsupport_subset)
    refine closure_minimal (fun y hy => ?_) hc.isClosed
    by_cases hy' : y ∈ localCoord A.embed '' points N.middle.inside
    · obtain ⟨z, hz, rfl⟩ := hy'
      refine ⟨z, subset_tsupport _ fun h0 => hy ?_, rfl⟩
      show Pu φ (localCoord A.embed z) = 0
      rw [hval φ z hz, h0, zero_div]
    · exact absurd (hout φ y hy') hy
  · rw [hval φ z hz, h0, zero_div]
  · intro ι _ χ χ' e1 e2
    refine ⟨fun y => ?_, fun y => ?_⟩
    · by_cases hy' : y ∈ localCoord A.embed '' points N.middle.inside
      · obtain ⟨z, hz, rfl⟩ := hy'
        simp only [hval _ z hz, ← Finset.sum_div, e1]
      · simp only [hout _ y hy', Finset.sum_const_zero]
    · by_cases hy' : y ∈ localCoord A.embed '' points N.middle.inside
      · obtain ⟨z, hz, rfl⟩ := hy'
        simp only [hval _ z hz, abs_div, ← Finset.sum_div, e2]
      · simp only [hout _ y hy', abs_zero, Finset.sum_const_zero]

end IGBlueprint.Lib.N4_1Diff
