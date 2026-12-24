import IGBlueprint.Lib.PrintedP5P8dCommon

/-!
# Theorem 1.7 of Imaginary Geometry IV: the Green covariance off a fixed wall and a growing path

The covariance of one test in the domain without a closed connected wall `C` and without the path `γ` up to time `t`
does not increase with `t`, and it is continuous in `t` as soon as the path up to time `t` is not one point.
From the right the domains increase (`greenCov_domains_tendsto`); from the left the walls increase
(`greenCov_walls_tendsto`).

`t` is the time of the path. The change to the size of a line is not made here.

The first section compares the covariances of one test in two open sets, one inside the other: both are squares of norms
in the one space of gradients on the plane, and the vector of the smaller set is a projection of the other one.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedIV

open IGBlueprint

/-! ## A smaller open set -/

section Smaller

open QuantumZipper QuantumZipper.K3
open scoped RealInnerProductSpace

/-- A smaller open set has no larger covariance of one test, as soon as both parts of the test have finite energy in
the larger set. -/
lemma greenCov_self_mono {D : Window} {U V : Set ℂ} (hU : IsOpen U) (hV : IsOpen V) (hVU : V ⊆ U) (φ : Test D)
    (hp : dualNormSq U (zeroSpace U) (testMeasPos φ) < ⊤)
    (hn : dualNormSq U (zeroSpace U) (testMeasNeg φ) < ⊤) :
    zeroGFFTestCov V φ φ ≤ zeroGFFTestCov U φ φ := by
  have hfin : IsFiniteMeasure (testMeasPos φ) ∧ IsFiniteMeasure (testMeasNeg φ) :=
    ⟨isFiniteMeasure_withDensity_ofReal
        (φ.contDiff.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport).hasFiniteIntegral,
      isFiniteMeasure_withDensity_ofReal
        (φ.contDiff.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport).neg.hasFiniteIntegral⟩
  have := hfin.1
  have := hfin.2
  have hzero : testMeasPos φ (tsupport φ)ᶜ = 0 ∧ testMeasNeg φ (tsupport φ)ᶜ = 0 := by
    have hms : MeasurableSet (tsupport φ)ᶜ := (isClosed_tsupport _).isOpen_compl.measurableSet
    constructor <;> [unfold testMeasPos; unfold testMeasNeg] <;>
      (rw [withDensity_apply _ hms]
       refine setLIntegral_eq_zero hms fun z hz => ?_
       simp [image_eq_zero_of_notMem_tsupport hz])
  have adm (m : Measure ℂ) [IsFiniteMeasure m] (hm0 : m (tsupport φ)ᶜ = 0)
      (hfm : dualNormSq U (zeroSpace U) m < ⊤) : IsAdmissibleDual univ (zeroSpace U) (m.restrict U) := by
    refine ⟨inferInstance, ⟨tsupport φ, φ.hasCompactSupport.isCompact, by simp,
      Measure.absolutelyContinuous_of_le Measure.restrict_le_self hm0⟩, ?_⟩
    rw [← IGBlueprint.Lib.N24_4.ground_dual, ← dualNormSq_zeroSpace_restrict hU]
    exact hfm
  set μ := (testMeasPos φ).restrict U
  set ν := (testMeasNeg φ).restrict U
  have hμ : IsAdmissibleDual univ (zeroSpace U) μ := adm _ hzero.1 hp
  have hν : IsAdmissibleDual univ (zeroSpace U) ν := adm _ hzero.2 hn
  have form (O : Set ℂ) (hO : IsOpen O) (hsub : O ⊆ U) :
      zeroGFFTestCov O φ φ = ‖rieszVec univ (zeroSpace O) μ - rieszVec univ (zeroSpace O) ν‖ ^ 2 := by
    have hμO := IGBlueprint.Lib.N24_4.ground_bound hsub hμ
    have hνO := IGBlueprint.Lib.N24_4.ground_bound hsub hν
    have tr (a b : Measure ℂ) [IsFiniteMeasure a] [IsFiniteMeasure b] :
        dualCov O (zeroSpace O) a b = dualCov O (zeroSpace O) (a.restrict U) (b.restrict U) := by
      rw [QuantumZipper.K3.dualCov_zeroSpace_restrict hO,
        QuantumZipper.K3.dualCov_zeroSpace_restrict hO (μ := a.restrict U) (ν := b.restrict U),
        Measure.restrict_restrict_of_subset hsub, Measure.restrict_restrict_of_subset hsub]
    unfold zeroGFFTestCov
    rw [tr (testMeasPos φ) (testMeasPos φ), tr (testMeasPos φ) (testMeasNeg φ),
      tr (testMeasNeg φ) (testMeasPos φ), tr (testMeasNeg φ) (testMeasNeg φ),
      IGBlueprint.Lib.N24_4.ground_cov hμO hμO, IGBlueprint.Lib.N24_4.ground_cov hμO hνO,
      IGBlueprint.Lib.N24_4.ground_cov hνO hμO, IGBlueprint.Lib.N24_4.ground_cov hνO hνO,
      ← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left, inner_sub_right]
    ring
  rw [form V hV hVU, form U hU subset_rfl, ← IGBlueprint.Lib.N24_4.ground_project hVU hμ,
    ← IGBlueprint.Lib.N24_4.ground_project hVU hν, ← map_sub]
  exact pow_le_pow_left₀ (norm_nonneg _) (Submodule.norm_starProjection_apply_le _ _) 2

/-- Off a closed set which contains a closed connected set with two points both parts of a test have finite energy. -/
private lemma energy_off_wall (D : Window) (hD : Greenian D ∨ D = ⊤) {C S : Set ℂ} (hC : IsClosed C)
    (hCc : IsConnected C) (hCn : C.Nontrivial) (hS : IsClosed S) (hCS : C ⊆ S) (φ : Test D) :
    dualNormSq (points D \ S) (zeroSpace (points D \ S)) (testMeasPos φ) < ⊤ ∧
      dualNormSq (points D \ S) (zeroSpace (points D \ S)) (testMeasNeg φ) < ⊤ :=
  dualNormSq_test_lt_top (W := ⟨points D \ S, D.isOpen.sdiff hS⟩) hD
    (show points D \ S ⊆ points D from sdiff_subset)
    (fun _ => ⟨C, hC, hCc, hCn, disjoint_left.2 fun _ hz h => hz.2 (hCS h)⟩) φ

end Smaller

/-! ## The path -/

/-- A continuous path up to a time is compact. -/
private lemma isCompact_path {γ : ℝ → ℂ} (hγ : ContinuousOn γ (Ici 0)) (t : ℝ) : IsCompact (γ '' Icc 0 t) :=
  isCompact_Icc.image_of_continuousOn (hγ.mono Icc_subset_Ici_self)

/-- A continuous path up to a positive time lies in the closure of the path before that time. -/
private lemma path_subset_closure {γ : ℝ → ℂ} (hγ : ContinuousOn γ (Ici 0)) {t : ℝ} (ht : 0 < t) :
    γ '' Icc 0 t ⊆ closure (γ '' Ico 0 t) := by
  have h := ContinuousOn.image_closure (f := γ) (s := Ico 0 t)
    (by rw [closure_Ico ht.ne]; exact hγ.mono Icc_subset_Ici_self)
  rwa [closure_Ico ht.ne] at h

/-- The domains off a longer and longer piece of the path decrease. -/
private lemma off_path_subset (D : Window) (C : Set ℂ) (γ : ℝ → ℂ) {s t : ℝ} (h : s ≤ t) :
    points D \ (C ∪ γ '' Icc 0 t) ⊆ points D \ (C ∪ γ '' Icc 0 s) :=
  sdiff_subset_sdiff_right (union_subset_union_right C (image_mono (Icc_subset_Icc_right h)))

/-- A longer piece of the path gives a smaller domain and no larger covariance. -/
theorem greenCov_path_antitone (D : Window) (hD : Greenian D ∨ D = ⊤) {γ : ℝ → ℂ} (hγ : ContinuousOn γ (Ici 0))
    {C : Set ℂ} (hC : IsClosed C) (hCc : IsConnected C) (hCn : C.Nontrivial) (φ : Test D) :
    Antitone fun t : ℝ => greenCov (points D \ (C ∪ γ '' Icc 0 t)) φ φ := by
  intro s t hst
  have hcl (r : ℝ) : IsClosed (C ∪ γ '' Icc 0 r) := hC.union (isCompact_path hγ r).isClosed
  have h := energy_off_wall D hD hC hCc hCn (hcl s) subset_union_left φ
  exact greenCov_self_mono (D.isOpen.sdiff (hcl s)) (D.isOpen.sdiff (hcl t)) (off_path_subset D C γ hst) φ h.1 h.2

/-- The covariance is continuous at every time up to which the path is not one point. -/
theorem greenCov_path_continuousAt (D : Window) (hD : Greenian D ∨ D = ⊤) {γ : ℝ → ℂ}
    (hγ : ContinuousOn γ (Ici 0)) {C : Set ℂ} (hC : IsClosed C) (hCc : IsConnected C) (hCn : C.Nontrivial)
    (φ : Test D) {t : ℝ} (ht : (γ '' Icc 0 t).Nontrivial) :
    ContinuousAt (fun s : ℝ => greenCov (points D \ (C ∪ γ '' Icc 0 s)) φ φ) t := by
  have hanti := greenCov_path_antitone D hD hγ hC hCc hCn φ
  have hcl (r : ℝ) : IsClosed (C ∪ γ '' Icc 0 r) := hC.union (isCompact_path hγ r).isClosed
  -- The path up to `t` has two points, so `t` is positive, and some earlier piece has two points.
  have ht0 : 0 < t := by
    by_contra h
    exact ht.not_subsingleton ((subsingleton_Icc_of_ge (not_lt.1 h)).image γ)
  obtain ⟨r, hr0, hrt, hr⟩ : ∃ r, 0 ≤ r ∧ r < t ∧ γ r ≠ γ 0 := by
    by_contra h
    have h1 : γ '' Ico 0 t ⊆ {γ 0} := by
      rintro _ ⟨r, hr, rfl⟩
      by_contra h2
      exact h ⟨r, hr.1, hr.2, h2⟩
    exact ht.not_subsingleton (subsingleton_singleton.anti
      ((path_subset_closure hγ ht0).trans (closure_minimal h1 isClosed_singleton)))
  obtain ⟨a, ha, har, hat⟩ := exists_seq_strictMono_tendsto' hrt
  obtain ⟨b, hb, hbt, hbl⟩ := exists_seq_strictAnti_tendsto' (lt_add_one t)
  have ha0 (n : ℕ) : 0 ≤ a n := hr0.trans (har n).1.le
  -- From the left the walls increase.
  have hleft : Tendsto (fun n => greenCov (points D \ (C ∪ γ '' Icc 0 (a n))) φ φ) atTop
      (𝓝 (greenCov (points D \ (C ∪ γ '' Icc 0 t)) φ φ)) := by
    let K : Bool → ℕ → Set ℂ := fun i n => cond i C (γ '' Icc 0 (a n))
    have h1 : ∀ i n, IsClosed (K i n) := by
      rintro (_ | _) n
      · exact (isCompact_path hγ (a n)).isClosed
      · exact hC
    have h2 : ∀ i n, IsConnected (K i n) := by
      rintro (_ | _) n
      · exact (isConnected_Icc (ha0 n)).image γ (hγ.mono Icc_subset_Ici_self)
      · exact hCc
    have h3 : ∀ i, (K i 0).Nontrivial := by
      have h5 : (γ '' Icc 0 (a 0)).Nontrivial :=
        ⟨γ r, mem_image_of_mem γ ⟨hr0, (har 0).1.le⟩, γ 0, mem_image_of_mem γ ⟨le_rfl, ha0 0⟩, hr⟩
      rintro (_ | _)
      · exact h5
      · exact hCn
    have h4 : ∀ i, Monotone (K i) := by
      rintro (_ | _) m n hmn
      · show γ '' Icc 0 (a m) ⊆ γ '' Icc 0 (a n)
        exact image_mono (Icc_subset_Icc_right (ha.monotone hmn))
      · show C ⊆ C
        exact subset_rfl
    have e1 (n : ℕ) : ⋃ i, K i n = C ∪ γ '' Icc 0 (a n) :=
      (union_eq_iUnion (s₁ := C) (s₂ := γ '' Icc 0 (a n))).symm
    have e2 : closure (⋃ i, ⋃ n, K i n) = C ∪ γ '' Icc 0 t := by
      refine subset_antisymm (closure_minimal (iUnion_subset ?_) (hcl t)) (union_subset ?_ ?_)
      · rintro (_ | _)
        · refine iUnion_subset fun n => ?_
          show γ '' Icc 0 (a n) ⊆ C ∪ γ '' Icc 0 t
          exact (image_mono (Icc_subset_Icc_right (har n).2.le)).trans subset_union_right
        · refine iUnion_subset fun n => ?_
          show C ⊆ C ∪ γ '' Icc 0 t
          exact subset_union_left
      · exact fun z hz => subset_closure (mem_iUnion.2 ⟨true, mem_iUnion.2 ⟨0, hz⟩⟩)
      · refine (path_subset_closure hγ ht0).trans (closure_mono ?_)
        rintro _ ⟨s, hs, rfl⟩
        obtain ⟨n, hn⟩ := (hat.eventually_mem (Ioi_mem_nhds hs.2)).exists
        have h5 : γ s ∈ γ '' Icc 0 (a n) := mem_image_of_mem γ ⟨hs.1, (mem_Ioi.1 hn).le⟩
        exact mem_iUnion.2 ⟨false, mem_iUnion.2 ⟨n, h5⟩⟩
    have h := greenCov_walls_tendsto D hD K h1 h2 h3 h4 φ
    rw [e2] at h
    exact h.congr fun n => congrArg (fun S : Set ℂ => greenCov (points D \ S) φ φ) (e1 n)
  -- From the right the domains increase; a point on every longer piece is on the path up to `t`.
  have hright : Tendsto (fun n => greenCov (points D \ (C ∪ γ '' Icc 0 (b n))) φ φ) atTop
      (𝓝 (greenCov (points D \ (C ∪ γ '' Icc 0 t)) φ φ)) := by
    have e : ⋃ n, points D \ (C ∪ γ '' Icc 0 (b n)) = points D \ (C ∪ γ '' Icc 0 t) := by
      refine subset_antisymm (iUnion_subset fun n => off_path_subset D C γ (hbt n).1.le) fun z hz => ?_
      by_contra hno
      have hmem (n : ℕ) : z ∈ γ '' Icc 0 (b n) := by
        by_contra h'
        refine hno (mem_iUnion.2 ⟨n, hz.1, ?_⟩)
        rintro (h | h)
        exacts [hz.2 (Or.inl h), h' h]
      have hT : IsCompact (Icc 0 (b 0) ∩ γ ⁻¹' {z}) := isCompact_Icc.of_isClosed_subset
        ((hγ.mono Icc_subset_Ici_self).preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
      obtain ⟨s, hs, hsz⟩ := hmem 0
      obtain ⟨m, hm, hmin⟩ := hT.exists_isLeast ⟨s, hs, hsz⟩
      have hmt : m ≤ t := ge_of_tendsto' hbl fun n => by
        obtain ⟨x, hx, hxz⟩ := hmem n
        exact (hmin ⟨⟨hx.1, hx.2.trans (hb.antitone (Nat.zero_le n))⟩, hxz⟩).trans hx.2
      exact hz.2 (Or.inr ⟨m, ⟨hm.1.1, hmt⟩, hm.2⟩)
    have h := greenCov_domains_tendsto D hD (fun n => points D \ (C ∪ γ '' Icc 0 (b n)))
      (fun n => D.isOpen.sdiff (hcl (b n))) (fun m n hmn => off_path_subset D C γ (hb.antitone hmn))
      (fun n => sdiff_subset)
      (fun _ => ⟨C, hC, hCc, hCn, disjoint_left.2 fun z hz h => by
        obtain ⟨n, hn⟩ := mem_iUnion.1 hz
        exact hn.2 (Or.inl h)⟩) φ
    rw [e] at h
    exact h
  -- The covariance decreases, so the two sequences are enough.
  show Tendsto (fun s : ℝ => greenCov (points D \ (C ∪ γ '' Icc 0 s)) φ φ) (𝓝 t)
    (𝓝 (greenCov (points D \ (C ∪ γ '' Icc 0 t)) φ φ))
  refine tendsto_order.2 ⟨fun c hc => ?_, fun c hc => ?_⟩
  · obtain ⟨n, hn⟩ := (hright.eventually_mem (Ioi_mem_nhds hc)).exists
    filter_upwards [Iio_mem_nhds (hbt n).1] with s hs
    exact (mem_Ioi.1 hn).trans_le (hanti (mem_Iio.1 hs).le)
  · obtain ⟨n, hn⟩ := (hleft.eventually_mem (Iio_mem_nhds hc)).exists
    filter_upwards [Ioi_mem_nhds (har n).2] with s hs
    exact (hanti (mem_Ioi.1 hs).le).trans_lt (mem_Iio.1 hn)

end IGBlueprint.PrintedIV
