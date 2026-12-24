import IGBlueprint.Lib.PrintedP1Exhaust
import IGBlueprint.Lib.PrintedP1BesideDefs
import IGBlueprint.Lib.PrintedP1SameGeom
import IGBlueprint.Lib.N22_1FinExit
import IGBlueprint.Lib.N22_1GroundedHarmonic
import LQGMetric.Field.StandardBorelDist
import LQGMetric.Field.MarkovWeyl3

/-!
# The mean given the whole path is harmonic off the path

This is the first half of `PrintedWholeValuesStmt`, from `PrintedEscapeStmt` as a premise: the
escape of the path makes the complement of the whole path open, and there the limit of the grounded
means satisfies Laplace's equation.

The second half, the finite energy of the difference from the grounded mean of an earlier time away
from the later part of the path, is not proved: it enters `printed_wholeValues` as a second premise.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace
open scoped Real Classical Laplacian
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm
  InteractingSLE.GFF

namespace IGBlueprint.PrintedIV.Whole

open IGBlueprint IGBlueprint.Lib IGBlueprint.PrintedIV.Exhaust

variable {U : Window}

/-- The sum of the two second derivatives of a test function. -/
def lapT {V : Opens ℂ} (φ : TestOn V) : TestOn V :=
  TestFunction.lineDerivCLM ℝ (1 : ℂ) (TestFunction.lineDerivCLM ℝ (1 : ℂ) φ : TestOn V) +
    TestFunction.lineDerivCLM ℝ Complex.I (TestFunction.lineDerivCLM ℝ Complex.I φ : TestOn V)

theorem lineDeriv_twice {V : Opens ℂ} (φ : TestOn V) (v z : ℂ) :
    (TestFunction.lineDerivCLM ℝ v (TestFunction.lineDerivCLM ℝ v φ : TestOn V) : TestOn V) z =
      iteratedFDeriv ℝ 2 (⇑φ) z ![v, v] := by
  have h1 : ⇑(TestFunction.lineDerivCLM ℝ v φ : TestOn V) = fun w => fderiv ℝ (⇑φ) w v := by
    funext w
    rw [TestFunction.lineDerivCLM_apply, if_pos le_top]
    exact (φ.contDiff.differentiable (by simp)).differentiableAt.lineDeriv_eq_fderiv
  have h2 : Differentiable ℝ (fderiv ℝ (⇑φ)) :=
    (φ.contDiff.fderiv_right (m := 1) (WithTop.coe_le_coe.2 le_top)).differentiable one_ne_zero
  rw [TestFunction.lineDerivCLM_apply, if_pos le_top, h1, iteratedFDeriv_two_apply]
  have h3 : DifferentiableAt ℝ (fun w => fderiv ℝ (⇑φ) w v) z :=
    (h2 z).clm_apply (differentiableAt_const v)
  rw [h3.lineDeriv_eq_fderiv, fderiv_clm_apply (h2 z) (differentiableAt_const v)]
  simp

theorem lapT_apply {V : Opens ℂ} (φ : TestOn V) (z : ℂ) : lapT φ z = Δ (⇑φ) z := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
  show (TestFunction.lineDerivCLM ℝ (1 : ℂ) (TestFunction.lineDerivCLM ℝ (1 : ℂ) φ : TestOn V) :
      TestOn V) z + (TestFunction.lineDerivCLM ℝ Complex.I
        (TestFunction.lineDerivCLM ℝ Complex.I φ : TestOn V) : TestOn V) z = _
  rw [lineDeriv_twice, lineDeriv_twice]

/-- The distributional Laplacian is evaluation on `lapT`. -/
theorem exists_lapDist {V : Opens ℂ} (R : DistOn V) : ∃ S : DistOn V, ∀ φ, S φ = R (lapT φ) := by
  refine ⟨Distribution.lineDerivCLM (1 : ℂ) (Distribution.lineDerivCLM (1 : ℂ) R : DistOn V) +
    Distribution.lineDerivCLM Complex.I (Distribution.lineDerivCLM Complex.I R : DistOn V),
    fun φ => ?_⟩
  show (Distribution.lineDerivCLM (1 : ℂ) (Distribution.lineDerivCLM (1 : ℂ) R : DistOn V) :
      DistOn V) φ + (Distribution.lineDerivCLM Complex.I
        (Distribution.lineDerivCLM Complex.I R : DistOn V) : DistOn V) φ = _
  simp only [Distribution.lineDerivCLM_apply, map_neg, neg_neg, lapT, map_add]

/-- A distribution vanishing on the Laplacians of the generators of `V` vanishes on all
Laplacians of compactly supported smooth functions. -/
theorem vanish_of_generators {V : Opens ℂ} (R : DistOn V)
    (h : ∀ q, R (lapT (distGen V q)) = 0) (f : zsSub (V : Set ℂ)) : R (cmTestOn f) = 0 := by
  obtain ⟨S, hS⟩ := exists_lapDist R
  have h0 : S = 0 := injective_distOn_pairings V (funext fun q => by
    show S (distGen V q) = 0
    rw [hS]
    exact h q)
  let f' : TestOn V := ⟨f.1, f.2.1, f.2.2.1, f.2.2.2⟩
  have he : cmTestOn f = (-(2 * π)⁻¹ : ℝ) • lapT f' := by
    ext z
    show _ = -(2 * π)⁻¹ * lapT f' z
    rw [lapT_apply, cmTestOn_apply, cmTest_apply]
    rfl
  rw [he, map_smul, ← hS, h0]
  show _ • (0 : ℝ) = 0
  rw [smul_zero]

/-- The open ball of a rational triple: centre and radius. -/
def qc (b : ℚ × ℚ × ℚ) : ℂ := ⟨b.1, b.2.1⟩

/-- A finite union of rational balls. -/
def balls (s : Finset (ℚ × ℚ × ℚ)) : Opens ℂ :=
  ⟨⋃ b ∈ s, ball (qc b) b.2.2, isOpen_biUnion fun _ _ => isOpen_ball⟩

theorem exists_rat_ball {A : Set ℂ} (hA : IsOpen A) {z : ℂ} (hz : z ∈ A) :
    ∃ b : ℚ × ℚ × ℚ, z ∈ ball (qc b) b.2.2 ∧ closedBall (qc b) b.2.2 ⊆ A := by
  obtain ⟨ε, hε, hεA⟩ := Metric.isOpen_iff.1 hA z hz
  have hdense : DenseRange fun q : ℚ × ℚ => (⟨q.1, q.2⟩ : ℂ) := by
    have h := Complex.equivRealProdCLM.symm.surjective.denseRange.comp
      (Rat.denseRange_cast.prodMap (Rat.denseRange_cast (𝕜 := ℝ)))
      Complex.equivRealProdCLM.symm.continuous
    exact h
  obtain ⟨q, hq⟩ := hdense.exists_dist_lt z (show 0 < ε / 4 by positivity)
  obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show ε / 4 < ε / 2 by linarith)
  refine ⟨(q.1, q.2, r), ?_, ?_⟩
  · exact mem_ball.2 (hq.trans hr1)
  · intro w hw
    refine hεA (mem_ball.2 ?_)
    have h1 : dist w (qc (q.1, q.2, r)) ≤ r := mem_closedBall.1 hw
    have h2 : dist (qc (q.1, q.2, r)) z < ε / 4 := by rw [dist_comm]; exact hq
    linarith [dist_triangle w (qc (q.1, q.2, r)) z]

/-- **The first half of the values of the mean given the whole path.** -/
theorem printed_whole_harmonic (escape : PrintedEscapeStmt) :
    ∀ (p : Seed), p.good → flowing p.q → ∀ (U : Window) (m : ℂ → ℝ), properData U m →
    ∀ W : ℕ → Window, Exhausts U W →
    ∀ J : Measure (MaxPair U), PrintedMaximal p m W J →
    ∀ (F : MaxPair U → ℕ → ℝ × PlaneRay) (Mi : ℕ → MaxPair U → Fld U) (M : MaxPair U → Fld U),
    LawUpTo p m W J (fun _ => ⊤) F Mi M →
    ∀ᵐ x ∂J, HarmonicDist (M x) (points U \ ⋃ i, (F x i).2.trace (F x i).1) := by
  intro p hp hfl U m hU W hW J hJ F Mi M hlaw
  obtain ⟨-, hstep, htend, -⟩ := hlaw
  have hesc := escape p hp hfl U m hU W hW J hJ
  have hlim : ∀ᵐ x ∂J, ∀ (s : Finset (ℚ × ℚ × ℚ)) (q : ℕ × ℕ),
      Tendsto (fun i => Mi i x (testIncl (balls s) U (lapT (distGen (balls s) q)))) atTop
        (𝓝 (M x (testIncl (balls s) U (lapT (distGen (balls s) q))))) :=
    ae_all_iff.2 fun s => ae_all_iff.2 fun q => htend _
  filter_upwards [hstep, hesc, hlim, maximal_adm hJ, hJ.2.1] with x hx hxesc hxlim ha hcons
  set T : ℕ → ℝ := fun i => (x.1 i).exitTime (W i) with hTdef
  have hT : ∀ i, (F x i).1 = T i := fun i => by
    have h := (hx i).1
    rw [min_eq_right le_top] at h
    exact_mod_cast h
  have htr : ∀ i, (F x i).2.trace (F x i).1 = (x.1 i).trace (T i) := fun i => by
    obtain ⟨n, hn⟩ := (hx i).2.1
    rw [hn, hT i]
    show insert (0 : ℂ) ((fun s => (x.1 i).η (min (T i) s)) '' Iic (T i)) =
      insert 0 ((x.1 i).η '' Iic (T i))
    exact congrArg (insert (0 : ℂ)) (image_congr fun s (hs : s ≤ T i) => by rw [min_eq_right hs])
  have hK : ∀ i, IsCompact ((x.1 i).trace (T i)) := fun i =>
    IGBlueprint.PrintedIV.Same.isCompact_trace_cont (ha i).continuous_η (ha i).tendsto _
  have hKU : ∀ i, (F x i).2.trace (F x i).1 ⊆ points U := fun i => by
    rw [htr i]
    refine (IGBlueprint.Lib.N22_1Fin.Adm.trace_subset (ha i) (hW.1 i).1.1 le_rfl).trans ?_
    exact (hW.1 i).1.2.2.2
  -- the earlier parts of the later rays are the earlier rays
  have hearly : ∀ i j s, s ≤ T j → s ≤ T i → (x.1 j).η s = (x.1 i).η s := by
    intro i j s hj hi
    rcases le_total i j with h | h
    · have hr := (read_earlier hW hcons ha h).1
      have : (x.1 i).η s = (x.1 j).η (min (T i) s) :=
        congrArg (fun e : PlaneRay => e.η s) hr
      rw [this, min_eq_right hi]
    · have hr := (read_earlier hW hcons ha h).1
      have : (x.1 j).η s = (x.1 i).η (min (T j) s) :=
        congrArg (fun e : PlaneRay => e.η s) hr
      rw [this, min_eq_right hj]
  rw [iUnion_congr htr]
  set A : Set ℂ := points U \ ⋃ i, (x.1 i).trace (T i) with hAdef
  have hA : IsOpen A := by
    rw [Metric.isOpen_iff]
    intro z hz
    obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 U.isOpen z hz.1
    have hL : closedBall z (r / 2) ⊆ points U :=
      (closedBall_subset_ball (half_lt_self hr)).trans hrU
    obtain ⟨i, hi⟩ := hxesc _ hL (isCompact_closedBall _ _)
    have hzi : z ∉ (x.1 i).trace (T i) := fun h => hz.2 (mem_iUnion.2 ⟨i, h⟩)
    obtain ⟨δ, hδ, hδi⟩ := Metric.isOpen_iff.1 (hK i).isClosed.isOpen_compl z hzi
    refine ⟨min δ (r / 2), lt_min hδ (half_pos hr), fun w hw => ?_⟩
    have hwr : w ∈ closedBall z (r / 2) :=
      mem_closedBall.2 ((mem_ball.1 hw).le.trans (min_le_right _ _))
    refine ⟨hL hwr, fun h => ?_⟩
    obtain ⟨j, hj⟩ := mem_iUnion.1 h
    refine hδi (ball_subset_ball (min_le_left _ _) hw) ?_
    rcases mem_insert_iff.1 hj with h0 | ⟨s, hs, rfl⟩
    · exact mem_insert_iff.2 (Or.inl h0)
    by_cases hsi : s ≤ T i
    · exact mem_insert_iff.2 (Or.inr ⟨s, hsi, (hearly i j s hs hsi).symm⟩)
    · exact absurd hwr (hi j s (lt_of_not_ge hsi) hs)
  -- on a finite union of balls off the path the mean is weakly harmonic
  have hballs : ∀ s : Finset (ℚ × ℚ × ℚ), (∀ b ∈ s, closedBall (qc b) b.2.2 ⊆ A) →
      ∀ f : zsSub (balls s : Set ℂ), M x (testIncl (balls s) U (cmTestOn f)) = 0 := by
    intro s hs f
    have hVA : (balls s : Set ℂ) ⊆ A :=
      iUnion₂_subset fun b hb => ball_subset_closedBall.trans (hs b hb)
    have hVU : balls s ≤ U := hVA.trans sdiff_subset
    refine vanish_of_generators (restrictDist (balls s) (M x)) (fun q => ?_) f
    show M x (testIncl (balls s) U (lapT (distGen (balls s) q))) = 0
    refine tendsto_nhds_unique (hxlim s q) (tendsto_const_nhds.congr fun i => ?_)
    set D : Window := ⟨points U \ (F x i).2.trace (F x i).1,
      U.isOpen.sdiff (by rw [htr i]; exact (hK i).isClosed)⟩ with hDdef
    have hDU : D ≤ U := sdiff_subset
    obtain ⟨g, hg, hrep⟩ := IGBlueprint.Lib.N22_1.grounded_represents_harmonic (D := D) p
      (F x i).1 hU.1.2 hDU rfl hU.2.2.2.2 (by rw [htr i]; exact hK i) (hKU i) (hx i).2.2.2
    set φ : TestOn (balls s) := distGen (balls s) q with hφ
    have hVD : (balls s : Set ℂ) ⊆ points D := fun w hw =>
      ⟨(hVA hw).1, fun h => (hVA hw).2 (mem_iUnion.2 ⟨i, htr i ▸ h⟩)⟩
    have hsupp : tsupport (testIncl (balls s) U (lapT φ) : ℂ → ℝ) ⊆ points D := by
      rw [coe_testIncl hVU]
      exact (lapT φ).tsupport_subset.trans hVD
    rw [hrep _ hsupp]
    let φC : TestC := ⟨φ, φ.contDiff, φ.hasCompactSupport, subset_univ _⟩
    have h0 := LQGMetric.HarmLoc.integral_mul_cmTest_of_harmonic D.isOpen hg φC
      (φ.tsupport_subset.trans hVD)
    have he : (fun z => g z * testIncl (balls s) U (lapT φ) z) =
        fun z => -(2 * π) * (g z * cmTest φC z) := by
      funext z
      rw [coe_testIncl hVU, lapT_apply, cmTest_apply]
      have : (φC : ℂ → ℝ) = (φ : ℂ → ℝ) := rfl
      rw [this]
      field_simp
    rw [he, integral_const_mul, h0, mul_zero]
  -- glue
  set D : Window := ⟨A, hA⟩ with hDdef
  have hDU : D ≤ U := sdiff_subset
  have hweyl : ∀ f : zsSub (D : Set ℂ), restrictDist D (M x) (cmTestOn f) = 0 := by
    intro f
    have hfA : tsupport f.1 ⊆ A := f.2.2.2
    choose b hb1 hb2 using fun z : tsupport f.1 => exists_rat_ball hA (hfA z.2)
    obtain ⟨t, ht⟩ := f.2.2.1.isCompact.elim_finite_subcover
      (fun z : tsupport f.1 => ball (qc (b z)) (b z).2.2) (fun _ => isOpen_ball)
      (fun z hz => mem_iUnion.2 ⟨⟨z, hz⟩, hb1 ⟨z, hz⟩⟩)
    set s : Finset (ℚ × ℚ × ℚ) := t.image b with hsdef
    have hsA : ∀ c ∈ s, closedBall (qc c) c.2.2 ⊆ A := by
      intro c hc
      obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 hc
      exact hb2 z
    have hfV : tsupport f.1 ⊆ (balls s : Set ℂ) := fun z hz => by
      obtain ⟨y, hy, hzy⟩ := mem_iUnion₂.1 (ht hz)
      exact mem_iUnion₂.2 ⟨b y, Finset.mem_image_of_mem b hy, hzy⟩
    have hVU : balls s ≤ U :=
      (iUnion₂_subset fun c hc => ball_subset_closedBall.trans (hsA c hc)).trans sdiff_subset
    let f' : zsSub (balls s : Set ℂ) := ⟨f.1, f.2.1, f.2.2.1, hfV⟩
    have he : testIncl D U (cmTestOn f) = testIncl (balls s) U (cmTestOn f') := by
      ext z
      rw [coe_testIncl hDU, coe_testIncl hVU]
      rfl
    show M x (testIncl D U (cmTestOn f)) = 0
    rw [he]
    exact hballs s hsA f'
  obtain ⟨g, hg, hRep⟩ := MarkovWeyl3.exists_harmonic_of_laplacian_eq_zero _ hweyl
  refine ⟨g, hg, fun φ hφ => ?_⟩
  let ξ : Test D := ⟨φ, φ.contDiff, φ.hasCompactSupport, hφ⟩
  have he : testIncl D U ξ = φ := by
    ext z
    rw [coe_testIncl hDU]
    rfl
  have hh := hRep ξ
  change M x (testIncl D U ξ) = _ at hh
  rwa [he] at hh

/-- The second half, as a statement: away from the part of the path after the exit of `W i` the
difference from the grounded mean `Mi i` has finite energy off the path. -/
def PrintedTailValuesStmt : Prop :=
  ∀ (p : Seed), p.good → flowing p.q → ∀ (U : Window) (m : ℂ → ℝ), properData U m →
    ∀ W : ℕ → Window, Exhausts U W →
    ∀ J : Measure (MaxPair U), PrintedMaximal p m W J →
    ∀ (F : MaxPair U → ℕ → ℝ × PlaneRay) (Mi : ℕ → MaxPair U → Fld U) (M : MaxPair U → Fld U),
    LawUpTo p m W J (fun _ => ⊤) F Mi M →
    ∀ᵐ x ∂J,
      let A := points U \ ⋃ i, (F x i).2.trace (F x i).1
      ∀ i, ∀ χ : ℂ → ℝ, smooth χ → HasCompactSupport χ →
        Disjoint (tsupport χ)
          (closure (⋃ j, (x.1 j).η '' Icc ((x.1 i).exitTime (W i)) ((x.1 j).exitTime (W j)))) →
        dirichletMember (win A) (fun z => χ z * (hvalue (M x) z - hvalue (Mi i x) z))

theorem printed_wholeValues (escape : PrintedEscapeStmt) (tail : PrintedTailValuesStmt) :
    PrintedWholeValuesStmt := by
  intro p hp hfl U m hU W hW J hJ F Mi M hlaw
  filter_upwards [printed_whole_harmonic escape p hp hfl U m hU W hW J hJ F Mi M hlaw,
    tail p hp hfl U m hU W hW J hJ F Mi M hlaw] with x h1 h2
  exact ⟨h1, h2⟩

end IGBlueprint.PrintedIV.Whole
