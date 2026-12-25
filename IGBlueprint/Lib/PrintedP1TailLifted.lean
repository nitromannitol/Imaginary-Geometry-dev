import IGBlueprint.Lib.PrintedP1WholeClosure

/-!
# The path up to the end time, off the closure of the path, with the lifts at the exits

The construction of the field given the path up to the end time satisfies the two premises of the
statements of the values given the whole path: the law with the closure of the path removed from the
domain, and the lifts at the exits of the windows.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedIV.Whole

open IGBlueprint IGBlueprint.Lib IGBlueprint.PrintedIV.Exhaust IGBlueprint.PrintedIV.UpTo

/-- The end time is a stopping time of every window. -/
lemma upToBoundary_top {p : Seed} {m : ℂ → ℝ} {U : Window} {W : ℕ → Window} (hW : Exhausts U W)
    {J : Measure (MaxPair U)} (hJ : PrintedMaximal p m W J) :
    UpToBoundary W J (fun _ => ⊤) := by
  intro i
  haveI := hJ.1
  have h0 : (0 : ℂ) ∈ points (W i) := (hW.1 i).1.1
  have hm : Measurable fun x : MaxPair U => x.1 i := (measurable_pi_apply i).comp measurable_fst
  have : IsProbabilityMeasure (J.map fun x => (x.1 i, x.2)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_piece i).aemeasurable).2 inferInstance
  have hA : ∀ᵐ y ∂J.map (fun x => (x.1 i, x.2)), IGBlueprint.Lib.N22_1Fin.Adm p (W i) y.1 :=
    (hJ.2.2 i).2.1
  have hgood : ∀ᵐ y ∂J.map (fun x => (x.1 i, x.2)), y.1 ∈ IGBlueprint.Lib.N22_1Fin.Good :=
    hA.mono fun y h => h.good
  have hfst : (J.map fun x => (x.1 i, x.2)).map Prod.fst = J.map fun x => x.1 i := by
    rw [Measure.map_map measurable_fst (measurable_piece i)]; rfl
  refine ⟨fun a => a.exitTime (W i), ?_, Eventually.of_forall fun x => ?_⟩
  · rw [← hfst]
    refine recordStop_exit_leaves h0 ?_
    refine IGBlueprint.Lib.N22_1Fin.ae_map_fst
      (p := fun a : PlaneRay => a ∈ IGBlueprint.Lib.N20_0.planeCont ∧
        (a.η (a.exitTime (W i)) ∉ points (W i) ∧ ∀ s < a.exitTime (W i), a.η s ∈ points (W i)) ∧
        Tendsto a.η atBot (𝓝 0)) hgood (hA.mono fun y hy => ?_)
    exact ⟨⟨⟨hy.good.1, hy.good.2.1⟩, hy.good.2.2⟩, hy.leaves_sub h0 Subset.rfl, hy.tendsto⟩
  · rw [min_eq_right le_top]

/-- There are lifts, grounded means and a limit satisfying the law off the closure of the path and
carrying the lifts at the exits. -/
theorem printed_upToClosure_exitLifts (p : Seed) (hp : p.good) (hq : flowing p.q) (U : Window)
    (m : ℂ → ℝ) (hU : properData U m) (W : ℕ → Window) (hW : Exhausts U W)
    (J : Measure (MaxPair U)) (hJ : PrintedMaximal p m W J) :
    ∃ (F : MaxPair U → ℕ → ℝ × PlaneRay) (Mi : ℕ → MaxPair U → Fld U) (M : MaxPair U → Fld U),
      LawUpToClosure p m W J (fun _ => ⊤) F Mi M ∧ ExitLifts p m W J F := by
  obtain ⟨F, Mi, M, ⟨h1, h2, h3, h4, h5, h6⟩, hlift⟩ :=
    printed_upTo_lifted p hp hq U m hU W hW J hJ _ (upToBoundary_top hW hJ)
  refine ⟨F, Mi, M, ⟨h1, h2, h3, h4, h5, fun φ => ?_⟩, hlift rfl⟩
  refine (h6 φ).trans (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [IGBlueprint.PrintedIV.Holes.greenCov_closure _ _ φ.continuous φ.continuous]

/-- The final form of the values given the whole path: there are lifts, grounded means and a limit
with the law off the closure of the path, the lifts at the exits and the values. -/
def PrintedWholeValuesClosureExistsStmt : Prop :=
  ∀ (p : Seed), p.good → flowing p.q → ∀ (U : Window) (m : ℂ → ℝ), properData U m →
    ∀ W : ℕ → Window, Exhausts U W →
    ∀ J : Measure (MaxPair U), PrintedMaximal p m W J →
    ∃ (F : MaxPair U → ℕ → ℝ × PlaneRay) (Mi : ℕ → MaxPair U → Fld U) (M : MaxPair U → Fld U),
      LawUpToClosure p m W J (fun _ => ⊤) F Mi M ∧ ExitLifts p m W J F ∧
      ∀ᵐ x ∂J,
        let A := points U \ closure (⋃ i, (F x i).2.trace (F x i).1)
        HarmonicDist (M x) A ∧
        ∀ i, ∀ χ : ℂ → ℝ, smooth χ → HasCompactSupport χ →
          Disjoint (tsupport χ)
            (closure (⋃ j, (x.1 j).η '' Icc ((x.1 i).exitTime (W i)) ((x.1 j).exitTime (W j)))) →
          dirichletMember (win A) (fun z => χ z * (hvalue (M x) z - hvalue (Mi i x) z))

/-- The final form follows from the second half. -/
theorem printed_wholeValuesClosure_exists (tail : PrintedTailValuesClosureStmt) :
    PrintedWholeValuesClosureExistsStmt := by
  intro p hp hq U m hU W hW J hJ
  obtain ⟨F, Mi, M, hlaw, hlift⟩ := printed_upToClosure_exitLifts p hp hq U m hU W hW J hJ
  exact ⟨F, Mi, M, hlaw, hlift,
    printed_wholeValuesClosure tail p hp hq U m hU W hW J hJ F Mi M hlaw hlift⟩

end IGBlueprint.PrintedIV.Whole
