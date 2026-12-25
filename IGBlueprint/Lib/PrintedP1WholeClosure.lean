import IGBlueprint.Lib.PrintedP1Whole
import IGBlueprint.Lib.PrintedP1UpTo

/-!
# The mean given the whole path, off the closure of the path

The statement of the values of the mean given the whole path, with the closure of the path removed from
the domain. That the limit of the grounded means is harmonic there needs no premise on the path. The
finite energy of the difference from the grounded mean of an earlier time, away from the later part of
the path, is not proved here: it enters `printed_wholeValuesClosure` as a premise. Both statements of the
values assume that `F` carries the lifts at the exits of the windows (`ExitLifts`), since a law of the
field alone does not fix the turn numbers of the lifts.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace
open scoped NNReal ENNReal Real Classical Laplacian
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm
  InteractingSLE.GFF

namespace IGBlueprint.PrintedIV

open IGBlueprint.Lib.N22_1 (liftRay)

variable {U : Window}

/-- `LawUpTo` with the closure of the path removed from the domain. -/
def LawUpToClosure (p : Seed) (m : ℂ → ℝ) (W : ℕ → Window) (J : Measure (MaxPair U))
    (σ : Ray → WithTop ℝ) (F : MaxPair U → ℕ → ℝ × PlaneRay) (Mi : ℕ → MaxPair U → Fld U)
    (M : MaxPair U → Fld U) : Prop :=
  AEMeasurable F J ∧
  (∀ᵐ x ∂J, ∀ i,
    ((F x i).1 : WithTop ℝ) = min (σ x.1) ((x.1 i).exitTime (W i) : WithTop ℝ) ∧
    (∃ n : ℤ, (F x i).2 = liftRay ((x.1 i).noLift (F x i).1) n) ∧
    (F x (i+1)).2.absolute (F x i).1 = (F x i).2 ∧
    (F x i).2.grounded p m (F x i).1 (Mi i x)) ∧
  (∀ φ : Test U, ∀ᵐ x ∂J, Tendsto (fun i => Mi i x φ) atTop (𝓝 (M x φ))) ∧
  GreenGiven J (readSigma J F) Prod.snd M
    (fun x => points U \ closure (⋃ i, (F x i).2.trace (F x i).1))

/-- Given the whole path, the mean is harmonic off the closure of the path and has, away from the
part of the path after the exit of `W i` and from the limit points of that part, the values of the
grounded mean `Mi i`. -/
def PrintedWholeValuesClosureStmt : Prop :=
  ∀ (p : Seed), p.good → flowing p.q → ∀ (U : Window) (m : ℂ → ℝ), properData U m →
    ∀ W : ℕ → Window, Exhausts U W →
    ∀ J : Measure (MaxPair U), PrintedMaximal p m W J →
    ∀ (F : MaxPair U → ℕ → ℝ × PlaneRay) (Mi : ℕ → MaxPair U → Fld U) (M : MaxPair U → Fld U),
    LawUpToClosure p m W J (fun _ => ⊤) F Mi M → IGBlueprint.PrintedIV.UpTo.ExitLifts p m W J F →
    ∀ᵐ x ∂J,
      let A := points U \ closure (⋃ i, (F x i).2.trace (F x i).1)
      HarmonicDist (M x) A ∧
      ∀ i, ∀ χ : ℂ → ℝ, smooth χ → HasCompactSupport χ →
        Disjoint (tsupport χ)
          (closure (⋃ j, (x.1 j).η '' Icc ((x.1 i).exitTime (W i)) ((x.1 j).exitTime (W j)))) →
        dirichletMember (win A) (fun z => χ z * (hvalue (M x) z - hvalue (Mi i x) z))

/-- The second half, as a statement, for the domain off the closure of the path. -/
def PrintedTailValuesClosureStmt : Prop :=
  ∀ (p : Seed), p.good → flowing p.q → ∀ (U : Window) (m : ℂ → ℝ), properData U m →
    ∀ W : ℕ → Window, Exhausts U W →
    ∀ J : Measure (MaxPair U), PrintedMaximal p m W J →
    ∀ (F : MaxPair U → ℕ → ℝ × PlaneRay) (Mi : ℕ → MaxPair U → Fld U) (M : MaxPair U → Fld U),
    LawUpToClosure p m W J (fun _ => ⊤) F Mi M → IGBlueprint.PrintedIV.UpTo.ExitLifts p m W J F →
    ∀ᵐ x ∂J,
      let A := points U \ closure (⋃ i, (F x i).2.trace (F x i).1)
      ∀ i, ∀ χ : ℂ → ℝ, smooth χ → HasCompactSupport χ →
        Disjoint (tsupport χ)
          (closure (⋃ j, (x.1 j).η '' Icc ((x.1 i).exitTime (W i)) ((x.1 j).exitTime (W j)))) →
        dirichletMember (win A) (fun z => χ z * (hvalue (M x) z - hvalue (Mi i x) z))

end IGBlueprint.PrintedIV

namespace IGBlueprint.PrintedIV.Whole

open IGBlueprint IGBlueprint.Lib IGBlueprint.PrintedIV.Exhaust

variable {U : Window}

/-- On the event that the stopping time is past every exit time, the mean is harmonic off the
closure of the path. -/
theorem printed_stop_closure_harmonic (σ : Ray → WithTop ℝ) :
    ∀ (p : Seed), p.good → flowing p.q → ∀ (U : Window) (m : ℂ → ℝ), properData U m →
    ∀ W : ℕ → Window, Exhausts U W →
    ∀ J : Measure (MaxPair U), PrintedMaximal p m W J →
    ∀ (F : MaxPair U → ℕ → ℝ × PlaneRay) (Mi : ℕ → MaxPair U → Fld U) (M : MaxPair U → Fld U),
    LawUpToClosure p m W J σ F Mi M →
    ∀ᵐ x ∂J, (∀ j, ((x.1 j).exitTime (W j) : WithTop ℝ) ≤ σ x.1) →
      HarmonicDist (M x) (points U \ closure (⋃ i, (F x i).2.trace (F x i).1)) := by
  intro p hp hfl U m hU W hW J hJ F Mi M hlaw
  obtain ⟨-, hstep, htend, -⟩ := hlaw
  have hlim : ∀ᵐ x ∂J, ∀ (s : Finset (ℚ × ℚ × ℚ)) (q : ℕ × ℕ),
      Tendsto (fun i => Mi i x (testIncl (balls s) U (lapT (distGen (balls s) q)))) atTop
        (𝓝 (M x (testIncl (balls s) U (lapT (distGen (balls s) q))))) :=
    ae_all_iff.2 fun s => ae_all_iff.2 fun q => htend _
  filter_upwards [hstep, hlim, maximal_adm hJ] with x hx hxlim ha hσ
  set T : ℕ → ℝ := fun i => (x.1 i).exitTime (W i) with hTdef
  have hT : ∀ i, (F x i).1 = T i := fun i => by
    have h := (hx i).1
    rw [min_eq_right (hσ i)] at h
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
  rw [iUnion_congr htr]
  set A : Set ℂ := points U \ closure (⋃ i, (x.1 i).trace (T i)) with hAdef
  have hA : IsOpen A := U.isOpen.sdiff isClosed_closure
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
      ⟨(hVA hw).1, fun h => (hVA hw).2 (subset_closure (mem_iUnion.2 ⟨i, htr i ▸ h⟩))⟩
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

/-- **The mean given the whole path is harmonic off the closure of the path.** -/
theorem printed_whole_closure_harmonic :
    ∀ (p : Seed), p.good → flowing p.q → ∀ (U : Window) (m : ℂ → ℝ), properData U m →
    ∀ W : ℕ → Window, Exhausts U W →
    ∀ J : Measure (MaxPair U), PrintedMaximal p m W J →
    ∀ (F : MaxPair U → ℕ → ℝ × PlaneRay) (Mi : ℕ → MaxPair U → Fld U) (M : MaxPair U → Fld U),
    LawUpToClosure p m W J (fun _ => ⊤) F Mi M →
    ∀ᵐ x ∂J, HarmonicDist (M x) (points U \ closure (⋃ i, (F x i).2.trace (F x i).1)) := by
  intro p hp hfl U m hU W hW J hJ F Mi M hlaw
  filter_upwards [printed_stop_closure_harmonic (fun _ => ⊤) p hp hfl U m hU W hW J hJ F Mi M hlaw]
    with x h
  exact h fun _ => le_top

theorem printed_wholeValuesClosure (tail : PrintedTailValuesClosureStmt) :
    PrintedWholeValuesClosureStmt := by
  intro p hp hfl U m hU W hW J hJ F Mi M hlaw hlift
  filter_upwards [printed_whole_closure_harmonic p hp hfl U m hU W hW J hJ F Mi M hlaw,
    tail p hp hfl U m hU W hW J hJ F Mi M hlaw hlift] with x h1 h2
  exact ⟨h1, h2⟩

end IGBlueprint.PrintedIV.Whole
