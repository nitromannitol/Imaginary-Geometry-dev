import IGBlueprint.Lib.N34_3_NoiseDefs
import IGBlueprint.Lib.N22_1AdmissibleBall
import IGBlueprint.Lib.N21_2ClopenCov
import InteractingSLE.Spec.Supplement.GW3LawJointIndep

/-! Node 34.4, `bandNoise`, the deterministic steps of `disk_gauss`: on the event that the
point lies in an open side of the contour, the window of the disk lens is a component of
that side; the covariance of the two open sides splits between a test in the window and a
test supported in the rest; and the window of the field off the disk is a measurable
function of the walls. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology TopologicalSpace Metric
open scoped ENNReal
open QuantumZipper LQGMetric

namespace IGBlueprint.Lib.N34_4

open IGBlueprint
open IGBlueprint.Lib.N34_3 (rightLens)

/-- The disk lens at a point of the right open side is a lens of the walls, and its window
is a component of that side. -/
theorem rightLens_isComp {Ω : Type} [MeasurableSpace Ω] (k : ℝ) (z w : ℂ) (L R : Ω → Ray)
    (x : Ω) (c : Contour) (hg : c.onDisks k (wallData L R x) z .right)
    (hw : w ∈ points (c.openSide z .right)) :
    IsComp (points (c.openSide z .right)) (points ((rightLens k z w L R x).window z)) := by
  set V := points (c.openSide z .right) with hV
  obtain ⟨l, hl, hs, hwin⟩ := hg.2.1 (connectedComponentIn V w) ⟨w, hw, rfl⟩
  have hmem : w ∈ points (l.window z) := by
    rw [hwin]
    exact mem_connectedComponentIn hw
  have hphys : w - z ∈ l.physical := by
    have h1 : w ∈ (fun x => x + z) '' l.physical := interior_subset hmem
    obtain ⟨u, hu, rfl⟩ := h1
    simpa using hu
  have hex : ∃ l : Lens, l.atWalls k (wallData L R x) .right ∧ l.scaled ∧ w - z ∈ l.physical :=
    ⟨l, hl, hs, hphys⟩
  have hspec := Classical.epsilon_spec hex
  exact (hg.2.2 _ hspec.1).2.2.1

/-- A component of one of two disjoint open sets is a relatively clopen part of their
union. -/
theorem isComp_split {A B C : Set ℂ} (hA : IsOpen A) (hB : IsOpen B) (hd : Disjoint B A)
    (hC : IsComp A C) :
    IsOpen C ∧ C ⊆ B ∪ A ∧ IsOpen ((B ∪ A) \ C) ∧ C.Nonempty := by
  obtain ⟨a, ha, rfl⟩ := hC
  have hsub : connectedComponentIn A a ⊆ A := connectedComponentIn_subset A a
  refine ⟨hA.connectedComponentIn, hsub.trans subset_union_right, ?_,
    ⟨a, mem_connectedComponentIn ha⟩⟩
  have hrest : IsOpen (A \ connectedComponentIn A a) := by
    rw [isOpen_iff_mem_nhds]
    rintro y ⟨hyA, hyC⟩
    have hy : connectedComponentIn A y ∈ 𝓝 y :=
      hA.connectedComponentIn.mem_nhds (mem_connectedComponentIn hyA)
    refine mem_of_superset hy fun u hu => ⟨connectedComponentIn_subset A y hu, fun huC => ?_⟩
    have h1 := connectedComponentIn_eq hu
    have h2 := connectedComponentIn_eq huC
    exact hyC (by rw [h2, ← h1]; exact mem_connectedComponentIn hyA)
  have e : (B ∪ A) \ connectedComponentIn A a = B ∪ (A \ connectedComponentIn A a) := by
    rw [union_sdiff_distrib]
    congr 1
    exact (hd.mono_right hsub).sdiff_eq_left
  rw [e]
  exact hB.union hrest

/-- The dual norm of a sum of measures of finite dual norm is finite. -/
theorem dualNormSq_add_ne_top {D : Set ℂ} {μ ν : Measure ℂ} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (hμ : dualNormSq D (zeroSpace D) μ ≠ ⊤)
    (hν : dualNormSq D (zeroSpace D) ν ≠ ⊤) :
    dualNormSq D (zeroSpace D) (μ + ν) ≠ ⊤ := by
  refine ne_top_of_le_ne_top
    (ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofNat_ne_top hμ,
      ENNReal.mul_ne_top ENNReal.ofNat_ne_top hν⟩ :
        2 * dualNormSq D (zeroSpace D) μ + 2 * dualNormSq D (zeroSpace D) ν ≠ ⊤) ?_
  refine iSup₂_le fun f hf => ?_
  have hi (m : Measure ℂ) [IsFiniteMeasure m] : Integrable f m :=
    hf.1.1.continuous.integrable_of_hasCompactSupport hf.1.2.1
  have hle (m : Measure ℂ) :
      ENNReal.ofReal ((∫ x, f x ∂m) ^ 2 / dirichletEnergyOn D f)
        ≤ dualNormSq D (zeroSpace D) m :=
    le_iSup₂ (f := fun g (_ : g ∈ {g ∈ zeroSpace D | 0 < dirichletEnergyOn D g}) =>
      ENNReal.ofReal ((∫ x, g x ∂m) ^ 2 / dirichletEnergyOn D g)) f hf
  rw [integral_add_measure (hi μ) (hi ν)]
  have hE := hf.2
  have h2 : (∫ x, f x ∂μ + ∫ x, f x ∂ν) ^ 2 / dirichletEnergyOn D f
      ≤ 2 * ((∫ x, f x ∂μ) ^ 2 / dirichletEnergyOn D f)
        + 2 * ((∫ x, f x ∂ν) ^ 2 / dirichletEnergyOn D f) := by
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
    gcongr
    nlinarith [sq_nonneg (∫ x, f x ∂μ - ∫ x, f x ∂ν)]
  refine (ENNReal.ofReal_le_ofReal h2).trans ?_
  rw [ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num),
    show ENNReal.ofReal 2 = 2 by norm_num]
  exact add_le_add (mul_le_mul_right (hle μ) 2) (mul_le_mul_right (hle ν) 2)

/-- The test measures of a test supported in an open set which misses a disk are finite,
have finite dual norm there, and give no mass to any set off the set. -/
theorem testMeas_data {C : Set ℂ} (hC : IsOpen C) {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hd : Disjoint C (ball c r)) (φ : PlaneTest) (hφ : tsupport φ ⊆ C) :
    ∀ m ∈ ({testMeasPos φ, testMeasNeg φ} : Set (Measure ℂ)),
      IsFiniteMeasure m ∧ dualNormSq C (zeroSpace C) m ≠ ⊤ ∧ m Cᶜ = 0 := by
  have hz : ZBAdmissible (⟨C, hC⟩ : Window) :=
    IGBlueprint.Lib.N22_1.zbAdmissible_of_disjoint_ball (V := ⟨C, hC⟩) hr hd
  have h := hz ⟨φ, φ.contDiff, φ.hasCompactSupport, hφ⟩
  intro m hm
  rcases hm with rfl | hm
  · refine ⟨h.1.1, h.1.2.2.ne, ?_⟩
    exact measure_mono_null (compl_subset_compl.2 hφ) (LQGMetric.testMeasPos_compl_tsupport φ)
  · rw [mem_singleton_iff] at hm
    subst hm
    refine ⟨h.2.1, h.2.2.2.ne, ?_⟩
    exact measure_mono_null (compl_subset_compl.2 hφ) (LQGMetric.testMeasNeg_compl_tsupport φ)

/-- The covariance of the two parts of a split domain is additive. -/
theorem dualCov_add_of_split {V C : Set ℂ} (hC : IsOpen C) (hVC : IsOpen (V \ C))
    (hCV : C ⊆ V) {μ μ' ν ν' : Measure ℂ} [IsFiniteMeasure μ] [IsFiniteMeasure μ']
    [IsFiniteMeasure ν] [IsFiniteMeasure ν']
    (hμ : dualNormSq C (zeroSpace C) μ ≠ ⊤ ∧ μ Cᶜ = 0)
    (hμ' : dualNormSq C (zeroSpace C) μ' ≠ ⊤ ∧ μ' Cᶜ = 0)
    (hν : dualNormSq (V \ C) (zeroSpace (V \ C)) ν ≠ ⊤ ∧ ν (V \ C)ᶜ = 0)
    (hν' : dualNormSq (V \ C) (zeroSpace (V \ C)) ν' ≠ ⊤ ∧ ν' (V \ C)ᶜ = 0) :
    dualCov V (zeroSpace V) (μ + ν) (μ' + ν')
      = dualCov C (zeroSpace C) μ μ'
        + dualCov (V \ C) (zeroSpace (V \ C)) ν ν' := by
  have hsum : ∀ a b : Measure ℂ, [IsFiniteMeasure a] → [IsFiniteMeasure b] →
      a Cᶜ = 0 → b (V \ C)ᶜ = 0 →
      dualNormSq V (zeroSpace V) (a + b)
        = dualNormSq C (zeroSpace C) a + dualNormSq (V \ C) (zeroSpace (V \ C)) b := by
    intro a b _ _ ha hb
    have ha' : a (V \ C) = 0 := measure_mono_null (fun _ h => h.2) ha
    have hsub : C ⊆ (V \ C)ᶜ := fun u hu h => h.2 hu
    have hb' : b C = 0 := measure_mono_null hsub hb
    rw [InteractingSLE.Theorem14.GW3Joint.dualNormSq_add_of_split hC hVC hCV ha' hb']
    have hrest : IsOpen (V \ (V \ C)) := by rwa [sdiff_sdiff_cancel_left hCV]
    rw [IGBlueprint.Lib.N21_3.dualNormSq_eq_of_isClopen hC hCV hVC ha,
      IGBlueprint.Lib.N21_3.dualNormSq_eq_of_isClopen hVC sdiff_subset hrest hb]
  have h0 : (μ + μ') Cᶜ = 0 := by rw [Measure.add_apply, hμ.2, hμ'.2, add_zero]
  have h1 : (ν + ν') (V \ C)ᶜ = 0 := by rw [Measure.add_apply, hν.2, hν'.2, add_zero]
  have e : μ + ν + (μ' + ν') = (μ + μ') + (ν + ν') := by abel
  unfold dualCov
  rw [e, hsum _ _ h0 h1, hsum _ _ hμ.2 hν.2, hsum _ _ hμ'.2 hν'.2,
    ENNReal.toReal_add (dualNormSq_add_ne_top hμ.1 hμ'.1) (dualNormSq_add_ne_top hν.1 hν'.1),
    ENNReal.toReal_add hμ.1 hν.1, ENNReal.toReal_add hμ'.1 hν'.1]
  ring

/-- The covariance in an open set depends on the two measures only through their parts in
it. -/
theorem dualCov_congr_restrict {D : Set ℂ} (hD : IsOpen D) {m m' n n' : Measure ℂ}
    [IsFiniteMeasure m] [IsFiniteMeasure m'] [IsFiniteMeasure n] [IsFiniteMeasure n']
    (h : m.restrict D = n.restrict D) (h' : m'.restrict D = n'.restrict D) :
    dualCov D (zeroSpace D) m m' = dualCov D (zeroSpace D) n n' := by
  have key : ∀ a b : Measure ℂ, [IsFiniteMeasure a] → [IsFiniteMeasure b] →
      a.restrict D = b.restrict D →
      dualNormSq D (zeroSpace D) a = dualNormSq D (zeroSpace D) b := by
    intro a b _ _ hab
    rw [QuantumZipper.K3.dualNormSq_zeroSpace_restrict hD (μ := a),
      QuantumZipper.K3.dualNormSq_zeroSpace_restrict hD (μ := b), hab]
  unfold dualCov
  rw [key (m + m') (n + n') (by rw [Measure.restrict_add, Measure.restrict_add, h, h']),
    key m n h, key m' n' h']

/-- The test measures of a plane test are finite. -/
theorem isFiniteMeasure_testMeas (φ : PlaneTest) :
    ∀ m ∈ ({testMeasPos φ, testMeasNeg φ} : Set (Measure ℂ)), IsFiniteMeasure m := by
  have hi : Integrable (φ : ℂ → ℝ) volume :=
    φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport
  intro m hm
  rcases hm with rfl | hm
  · exact isFiniteMeasure_withDensity_ofReal hi.hasFiniteIntegral
  · rw [mem_singleton_iff] at hm
    subst hm
    exact isFiniteMeasure_withDensity_ofReal hi.neg.hasFiniteIntegral

/-- Two tests which agree on an open set have the same variance there. -/
theorem greenCov_congr_on {D : Set ℂ} (hD : IsOpen D) (φ ψ : PlaneTest)
    (h : ∀ u ∈ D, φ u = ψ u) : greenCov D φ φ = greenCov D ψ ψ := by
  have hp : (testMeasPos φ).restrict D = (testMeasPos ψ).restrict D := by
    unfold testMeasPos
    rw [restrict_withDensity hD.measurableSet, restrict_withDensity hD.measurableSet]
    refine withDensity_congr_ae ?_
    filter_upwards [ae_restrict_mem hD.measurableSet] with u hu
    rw [h u hu]
  have hn : (testMeasNeg φ).restrict D = (testMeasNeg ψ).restrict D := by
    unfold testMeasNeg
    rw [restrict_withDensity hD.measurableSet, restrict_withDensity hD.measurableSet]
    refine withDensity_congr_ae ?_
    filter_upwards [ae_restrict_mem hD.measurableSet] with u hu
    rw [h u hu]
  have := isFiniteMeasure_testMeas φ _ (Or.inl rfl)
  have := isFiniteMeasure_testMeas φ _ (Or.inr rfl)
  have := isFiniteMeasure_testMeas ψ _ (Or.inl rfl)
  have := isFiniteMeasure_testMeas ψ _ (Or.inr rfl)
  unfold greenCov zeroGFFTestCov
  rw [dualCov_congr_restrict hD hp hp, dualCov_congr_restrict hD hp hn,
    dualCov_congr_restrict hD hn hp, dualCov_congr_restrict hD hn hn]

/-- The variance of the sum of a test in one part and a test which vanishes near that part
is the sum of the variance in the part and the variance in the rest of the domain. The
second test may cross the boundary of the domain. -/
theorem greenCov_add_of_split {V C : Set ℂ} (hC : IsOpen C) (hVC : IsOpen (V \ C))
    (hCV : C ⊆ V) (hne : C.Nonempty) (φ χ ψ : PlaneTest) (hφ : tsupport φ ⊆ C)
    (hχ : Disjoint (tsupport χ) (closure C)) (hψ : ∀ u, ψ u = φ u + χ u) :
    greenCov V ψ ψ = greenCov C φ φ + greenCov (V \ C) χ χ := by
  have hV : IsOpen V := by
    rw [← union_sdiff_cancel hCV]
    exact hC.union hVC
  have hχC : ∀ u ∈ C, χ u = 0 := fun u hu =>
    image_eq_zero_of_notMem_tsupport fun h => disjoint_left.1 hχ h (subset_closure hu)
  rcases (V \ C).eq_empty_or_nonempty with he | hne'
  · have eV : V = C := Subset.antisymm (sdiff_eq_empty.1 he) hCV
    have h00 : greenCov (V \ C) χ χ = 0 := by
      have hz : ∀ m : Measure ℂ, [IsFiniteMeasure m] →
          dualNormSq (V \ C) (zeroSpace (V \ C)) m = 0 := by
        intro m _
        rw [QuantumZipper.K3.dualNormSq_zeroSpace_restrict hVC (μ := m), he,
          Measure.restrict_empty,
          InteractingSLE.Theorem14.GW3Joint.dualNormSq_zero_measure]
      have := isFiniteMeasure_testMeas χ _ (Or.inl rfl)
      have := isFiniteMeasure_testMeas χ _ (Or.inr rfl)
      unfold greenCov zeroGFFTestCov dualCov
      simp [hz]
    rw [h00, add_zero, eV]
    exact greenCov_congr_on hC ψ φ fun u hu => by rw [hψ u, hχC u hu, add_zero]
  obtain ⟨a, ha⟩ := hne
  obtain ⟨b, hb⟩ := hne'
  obtain ⟨r, hr, hrC⟩ := Metric.isOpen_iff.1 hC a ha
  obtain ⟨s, hs, hsR⟩ := Metric.isOpen_iff.1 hVC b hb
  have hball : closedBall a (r / 2) ⊆ C :=
    (closedBall_subset_ball (by linarith)).trans hrC
  set D : Set ℂ := (closedBall a (r / 2))ᶜ with hD
  have hDo : IsOpen D := isClosed_closedBall.isOpen_compl
  have hχD : tsupport χ ⊆ D := fun u hu h =>
    disjoint_left.1 hχ hu (subset_closure (hball h))
  have hDsub : V \ C ⊆ D := fun u hu h => hu.2 (hball h)
  have hφd := testMeas_data hC hs
    (disjoint_left.2 fun u huC hu => (hsR hu).2 huC) φ hφ
  have hχd := testMeas_data hDo (half_pos hr)
    (disjoint_left.2 fun u huD hu => huD (ball_subset_closedBall hu)) χ hχD
  have hχn : ∀ n ∈ ({testMeasPos χ, testMeasNeg χ} : Set (Measure ℂ)), n C = 0 := by
    have hsub : C ⊆ (tsupport χ)ᶜ := fun u hu h =>
      disjoint_left.1 hχ h (subset_closure hu)
    intro n hn
    rcases hn with rfl | hn
    · exact measure_mono_null hsub (LQGMetric.testMeasPos_compl_tsupport χ)
    · rw [mem_singleton_iff] at hn
      subst hn
      exact measure_mono_null hsub (LQGMetric.testMeasNeg_compl_tsupport χ)
  have key : ∀ m ∈ ({testMeasPos φ, testMeasNeg φ} : Set (Measure ℂ)),
      ∀ m' ∈ ({testMeasPos φ, testMeasNeg φ} : Set (Measure ℂ)),
      ∀ n ∈ ({testMeasPos χ, testMeasNeg χ} : Set (Measure ℂ)),
      ∀ n' ∈ ({testMeasPos χ, testMeasNeg χ} : Set (Measure ℂ)),
      dualCov V (zeroSpace V) (m + n) (m' + n')
        = dualCov C (zeroSpace C) m m' + dualCov (V \ C) (zeroSpace (V \ C)) n n' := by
    intro m hm m' hm' n hnn n' hn'
    have := (hφd m hm).1
    have := (hφd m' hm').1
    have := (hχd n hnn).1
    have := (hχd n' hn').1
    have hres : ∀ x y : Measure ℂ, y C = 0 →
        (x + y).restrict V = (x + y.restrict (V \ C)).restrict V := by
      intro x y hy
      rw [Measure.restrict_add, Measure.restrict_add,
        Measure.restrict_restrict hV.measurableSet, inter_eq_right.2 sdiff_subset]
      congr 1
      exact Measure.restrict_congr_set (sdiff_null_ae_eq_self hy).symm
    have hfin : ∀ y ∈ ({testMeasPos χ, testMeasNeg χ} : Set (Measure ℂ)),
        dualNormSq (V \ C) (zeroSpace (V \ C)) (y.restrict (V \ C)) ≠ ⊤ ∧
          (y.restrict (V \ C)) (V \ C)ᶜ = 0 := by
      intro y hy
      have := (hχd y hy).1
      refine ⟨?_, by
        rw [Measure.restrict_apply hVC.measurableSet.compl, compl_inter_self, measure_empty]⟩
      rw [← QuantumZipper.K3.dualNormSq_zeroSpace_restrict hVC (μ := y)]
      exact ne_top_of_le_ne_top (hχd y hy).2.1
        (QuantumZipper.K3.dualNormSq_zeroSpace_mono hVC hDsub)
    have hself : ∀ y : Measure ℂ,
        (y.restrict (V \ C)).restrict (V \ C) = y.restrict (V \ C) := fun y => by
      rw [Measure.restrict_restrict hVC.measurableSet, inter_self]
    rw [dualCov_congr_restrict hV (hres m n (hχn n hnn)) (hres m' n' (hχn n' hn')),
      dualCov_add_of_split hC hVC hCV (hφd m hm).2 (hφd m' hm').2 (hfin n hnn) (hfin n' hn')]
    congr 1
    exact dualCov_congr_restrict hVC (hself n) (hself n')
  have h0 : ∀ u, φ u = 0 ∨ χ u = 0 := by
    intro u
    by_cases hu : u ∈ C
    · exact Or.inr (hχC u hu)
    · exact Or.inl (image_eq_zero_of_notMem_tsupport fun h => hu (hφ h))
  have hp : testMeasPos ψ = testMeasPos φ + testMeasPos χ := by
    unfold testMeasPos
    rw [← withDensity_add_left φ.continuous.measurable.ennreal_ofReal]
    congr 1
    funext u
    rcases h0 u with h | h <;> simp [hψ u, h]
  have hn : testMeasNeg ψ = testMeasNeg φ + testMeasNeg χ := by
    unfold testMeasNeg
    rw [← withDensity_add_left
      (show Measurable (fun u => ENNReal.ofReal (-φ u)) from
        φ.continuous.measurable.neg.ennreal_ofReal)]
    congr 1
    funext u
    rcases h0 u with h | h <;> simp [hψ u, h]
  have m1 : testMeasPos φ ∈ ({testMeasPos φ, testMeasNeg φ} : Set (Measure ℂ)) := Or.inl rfl
  have m2 : testMeasNeg φ ∈ ({testMeasPos φ, testMeasNeg φ} : Set (Measure ℂ)) := Or.inr rfl
  have n1 : testMeasPos χ ∈ ({testMeasPos χ, testMeasNeg χ} : Set (Measure ℂ)) := Or.inl rfl
  have n2 : testMeasNeg χ ∈ ({testMeasPos χ, testMeasNeg χ} : Set (Measure ℂ)) := Or.inr rfl
  unfold greenCov zeroGFFTestCov
  rw [hp, hn, key _ m1 _ m1 _ n1 _ n1, key _ m1 _ m2 _ n1 _ n2, key _ m2 _ m1 _ n2 _ n1,
    key _ m2 _ m2 _ n2 _ n2]
  ring

/-- The windows which meet an open set form a measurable set. -/
theorem measurableSet_window_meets {V : Set ℂ} (hV : IsOpen V) :
    MeasurableSet {d : Window | (V ∩ points d).Nonempty} := by
  have e : {d : Window | (V ∩ points d).Nonempty}
      = ⋃ b ∈ {b ∈ countableBasis ℂ | b ⊆ V}, {d : Window | (b \ points d).Nonempty}ᶜ := by
    ext d
    simp only [mem_iUnion, mem_setOf_eq, mem_compl_iff, not_nonempty_iff_eq_empty,
      sdiff_eq_empty, exists_prop]
    constructor
    · rintro ⟨u, huV, hud⟩
      obtain ⟨b, hb, hub, hbs⟩ := (isBasis_countableBasis ℂ).exists_subset_of_mem_open
        (show u ∈ V ∩ points d from ⟨huV, hud⟩) (hV.inter d.isOpen)
      exact ⟨b, ⟨hb, hbs.trans inter_subset_left⟩, hbs.trans inter_subset_right⟩
    · rintro ⟨b, ⟨hb, hbV⟩, hbd⟩
      obtain ⟨u, hu⟩ := nonempty_of_mem_countableBasis hb
      exact ⟨u, hbV hu, hbd hu⟩
  rw [e]
  refine MeasurableSet.biUnion ((countable_countableBasis ℂ).mono (sep_subset _ _))
    fun b hb => ?_
  have h : MeasurableSet {d : Window | (b \ points d).Nonempty} :=
    MeasurableSpace.measurableSet_generateFrom ⟨b, isOpen_of_mem_countableBasis hb.1, rfl⟩
  exact h.compl

/-- The window of the field off the disk is a measurable function of the domain of the
lens. -/
theorem measurable_offWindow (z : ℂ) : Measurable fun d : Window =>
    win (closure (points (win ((fun x => x + z) '' (Complex.exp '' points d)))))ᶜ := by
  refine measurable_generateFrom ?_
  rintro _ ⟨U, hU, rfl⟩
  have hopen : ∀ d : Window, IsOpen ((fun x => x + z) '' (Complex.exp '' points d)) := fun d =>
    (Homeomorph.addRight z).isOpenMap _ (Complex.isOpenMap_exp _ d.isOpen)
  have e : (fun d : Window =>
        win (closure (points (win ((fun x => x + z) '' (Complex.exp '' points d)))))ᶜ) ⁻¹'
        {V : Window | (U \ points V).Nonempty}
      = {d : Window | ((fun u => Complex.exp u + z) ⁻¹' U ∩ points d).Nonempty} := by
    ext d
    show (U \ interior (closure (interior ((fun x => x + z) '' (Complex.exp '' points d))))ᶜ).Nonempty
      ↔ _
    rw [(hopen d).interior_eq, isClosed_closure.isOpen_compl.interior_eq, sdiff_compl]
    constructor
    · rintro ⟨u, huU, huc⟩
      obtain ⟨v, hvU, hv⟩ := mem_closure_iff.1 huc U hU huU
      obtain ⟨y, ⟨t, ht, rfl⟩, rfl⟩ := hv
      exact ⟨t, hvU, ht⟩
    · rintro ⟨t, htU, ht⟩
      exact ⟨_, htU, subset_closure ⟨_, ⟨t, ht, rfl⟩, rfl⟩⟩
  rw [e]
  exact measurableSet_window_meets (hU.preimage (by fun_prop))

/-- The window of the field off the disk is a measurable function of the walls, when the
chart code of the lens is recovered from them. -/
theorem exists_offWindow {Ω : Type} [MeasurableSpace Ω] {J : Measure Ω} (k : ℝ) (z w : ℂ)
    (L R : Ω → Ray) (h : Ω → PlaneField)
    (hb : Recovers J (wallData L R) (fun x => (rightLens k z w L R x).chartCode)) :
    ∃ δ : Walls → Window, Measurable δ ∧
      ∀ᵐ x ∂J, (offDisk (rightLens k z w L R x) z (h x)).dom = δ (wallData L R x) := by
  obtain ⟨-, f, hf, hae⟩ := hb
  refine ⟨fun q => win (closure (points (win
      ((fun x => x + z) '' (Complex.exp '' points (f q).1)))))ᶜ,
    (measurable_offWindow z).comp (measurable_fst.comp hf), ?_⟩
  filter_upwards [hae] with x hx
  rw [hx]
  rfl

end IGBlueprint.Lib.N34_4
