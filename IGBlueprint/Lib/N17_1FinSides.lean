import IGBlueprint.Lib.N17_1FinTips
import IGBlueprint.Lib.N15_8FinCouple
import IGBlueprint.Lib.N15_8FinGaps

/-!
# Node 17.1: the walks of the past and of the future, with their laws

`past_walks`: in the field of the past the left walk contains a chord with the outgoing word and the right walk
contains the positive ray. `fut_walks`: in the field of the future the left walk contains `[-1, 0]` and the
translate by `-1` of a chord with the word `(k-4; 0, -k/2)`, and the right walk contains the positive ray.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N17_1Fin

open IGBlueprint IGBlueprint.Lib.FlowLineLaw IGBlueprint.Lib.N16_1Fin
open InteractingSLE InteractingSLE.Sec7.StripSysField PiecewiseConstantBoundaryData
open QuantumZipper (chiC)

variable {K : ℝ}

theorem half_chi (hK : 0 < K) : sleLambda K + Real.pi / 2 * chiC (dual K) = sleLambda (dual K) := by
  have h2 := chi_eq hK
  have h1 := lam_eq hK
  have : Real.pi / 2 * chiC (dual K) = (Real.pi * chiC (dual K)) / 2 := by ring
  rw [this, h2, h1]; ring

theorem past_jump {x : ℝ} (hx : x ∈ jumpSet (pastSteps K).value (pastSteps K).changes) : x ≤ 0 := by
  have h := (Finset.mem_filter.1 hx).1
  have : x = -1 := by simpa [pastSteps] using h
  linarith

theorem fut_jump {x : ℝ} (hx : x ∈ jumpSet (futSteps K).value (futSteps K).changes) :
    x = -1 ∨ x = 0 := by
  have h := (Finset.mem_filter.1 hx).1
  simpa [futSteps] using h

theorem fut_filter (hK : narrow K) :
    -1 ∈ jumpSet (futSteps K).value (futSteps K).changes ∧
    (jumpSet (futSteps K).value (futSteps K).changes).filter
      (fun x => x < 0 ∧ leftLim (futSteps K).value x + Real.pi / 2 * chiC (dual K) < sleLambda (dual K)) = {-1} := by
  have hK0 : 0 < K := by linarith [hK.1]
  have hl := lam_pos hK0
  have h1 := half_chi hK0
  have hc := chi_crit hK0
  have hd := crit_lt hK
  have l1 : leftLim (futSteps K).value (-1) = Real.pi * chiC (dual K) - sleLambda K :=
    leftLim_of_eq (u := -2) (by norm_num) fun x hx => fut_far hx.2
  have r1 : rightLim (futSteps K).value (-1) = sleLambda K :=
    rightLim_of_eq (v := 0) (by norm_num) fun x hx => fut_mid hx
  have h3 : Real.pi * chiC (dual K) < 2 * sleLambda K := by rw [hc]; nlinarith
  have hm : -1 ∈ jumpSet (futSteps K).value (futSteps K).changes :=
    Finset.mem_filter.2 ⟨by simp [futSteps], by rw [l1, r1]; linarith⟩
  refine ⟨hm, ?_⟩
  ext x
  simp only [Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨hx, h, -⟩
    rcases fut_jump hx with rfl | rfl
    · rfl
    · exact absurd h (lt_irrefl _)
  · rintro rfl
    exact ⟨hm, by norm_num, by rw [l1]; linarith⟩

variable {b : Steps} {w : Word} {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → HField} {X : Ω → Stage} {E : History Ω}

/-- The right walk is the positive ray when the data are `-λ'` on the right and small on the left. -/
theorem right_walk (hK : narrow K) (F : Frame K b w P h X E) (hR : rightLim b.value 0 = -sleLambda K)
    (hL : leftLim b.value 0 ≤ sleLambda K) (hJ : ∀ x ∈ jumpSet b.value b.changes, x ≤ 0) :
    ∀ᵐ ω ∂P, ((↑) : ℝ → ℂ) '' Ici 0 ⊆ boundaryWalkSet (dual K) b E .right ω := by
  have hK0 : 0 < K := by linarith [hK.1]
  have hk0 := dual_pos' hK0
  have hl := lam_pos hK0
  have hk := lam_pos hk0
  have h1 := half_chi hK0
  have hχ : 0 < Real.pi / 2 * chiC (dual K) := by
    have h2 := chi_crit hK0
    have : Real.pi / 2 * chiC (dual K) = (crit K + 2) * sleLambda K / 2 := by rw [← h2]; ring
    rw [this]; have := crit_gt hK; have : 0 < crit K + 2 := by linarith
    positivity
  have a1 : rightLim b.value 0 + (-(Real.pi / 2)) * chiC (dual K) ≤ -sleLambda (dual K) := by
    rw [hR]; linarith
  have a2 : leftLim b.value 0 + (-(Real.pi / 2)) * chiC (dual K) < sleLambda (dual K) := by linarith
  set spec := boundaryWalkSpec b.value b.changes (-(Real.pi / 2)) true with hspec
  have hprog : IsBoundaryContinuedProgram spec.2.2 :=
    Theorem14.isBoundaryContinuedProgram_boundaryWalkSpec b.value b.changes
      ⟨le_rfl, by linarith [Real.pi_pos]⟩ true
  filter_upwards [first_dead hk0 F.valid F.gff (F.hist spec hprog).1
    fun h => absurd h.2 (not_lt.2 a1)] with ω h0
  have := right_sub (D := fun j => E spec j ω) h0.1 a1 a2 hJ
  unfold boundaryWalkSet
  have e : (-(Side.right.sign) * Real.pi / 2) = -(Real.pi / 2) := by simp [Side.sign]; ring
  simpa only [e, decide_true] using this

/-- **The walks of the past.** -/
theorem past_walks (hK : narrow K) (F : Frame K (pastSteps K) w P h X E) :
    ∃ A : Ω → Curve, AEMeasurable A P ∧ P.map A = chordal (dual K) (outgoing (dual K)) ∧
      ∀ᵐ ω ∂P, (A ω).finiteTrace ⊆ boundaryWalkSet (dual K) (pastSteps K) E .left ω ∧
        ((↑) : ℝ → ℂ) '' Ici 0 ⊆ boundaryWalkSet (dual K) (pastSteps K) E .right ω := by
  have hK0 : 0 < K := by linarith [hK.1]
  have hk0 := dual_pos' hK0
  have hl := lam_pos hK0
  set spec := boundaryWalkSpec (pastSteps K).value (pastSteps K).changes (Real.pi / 2) false with hspec
  have hprog : IsBoundaryContinuedProgram spec.2.2 :=
    Theorem14.isBoundaryContinuedProgram_boundaryWalkSpec _ _ ⟨by linarith [Real.pi_pos], le_rfl⟩ false
  have hF : IsFlowLineDriver (dual K) (pastSteps K).value (pastSteps K).changes (Real.pi / 2) P h
      (fun t ω => (E spec 0 ω).1 t) (fun ω => (E spec 0 ω).2) := by
    refine IsStagedHistory.isFlowLineDriver_first hk0 F.valid F.gff (F.hist spec hprog).1 rfl (t := ⊤)
      (rest := (spec.2.2).tail) ?_
    simp [hspec, boundaryWalkSpec, List.replicate_succ]
  refine ⟨fun ω => drvPath (fun t => (E spec 0 ω).1 t) (E spec 0 ω).2, ?_, ?_, ?_⟩
  · obtain ⟨h₁, 𝓕, VL, VR, B, _, hC⟩ := hF
    obtain ⟨VL', VR', hE⟩ := evolution_wordOf hC.1
    exact ExtYu.aemeasurable_drvPath
      (w := flowWord (dual K) (pastSteps K).value (pastSteps K).changes (Real.pi / 2)) hk0 hE
  · rw [← out_word hK0]; exact (chordal_flowWord hk0 hF).symm
  have hR : rightLim (pastSteps K).value 0 = -sleLambda K :=
    rightLim_of_eq (v := 1) one_pos fun x hx => past_near (by linarith [hx.1])
  have hL : leftLim (pastSteps K).value 0 = -sleLambda K :=
    leftLim_of_eq (u := -1) (by norm_num) fun x hx => past_near hx.1
  have hspec0 : spec.2.2[0]? = some (Sum.inl (Real.pi / 2, ⊤)) := by
    simp [hspec, boundaryWalkSpec, List.replicate_succ]
  filter_upwards [(F.hist spec hprog).2, right_walk hK F hR (by rw [hL]; linarith) fun x hx => past_jump hx]
    with ω h4 h5
  refine ⟨?_, h5⟩
  obtain ⟨h0, hW, η, hη, hi⟩ := h4 0 (Real.pi / 2) ⊤ (Chart.id.recenter 0) hspec0 (by
    rw [Theorem14.GW1Conn.run_one_boundaryWalkSpec, Exist.Staged.launches_launch, Function.update_self]
    rfl)
  rw [top_inf_eq] at hW hη hi
  have e2 : (-(Side.left.sign) * Real.pi / 2) = Real.pi / 2 := by simp [Side.sign]
  have e3 : boundaryWalkSet (dual K) (pastSteps K) E .left ω =
      ExplState.physSet (dual K) (pastSteps K).value (pastSteps K).changes spec (fun k => E spec k ω) := by
    unfold boundaryWalkSet
    simp only [e2, reduceCtorEq, decide_false]
    rfl
  rw [e3]
  exact (drv_trace h0 hW hη hi).trans (first_tips (D := fun j => E spec j ω) h0 hW hη)

/-- **The walks of the future.** -/
theorem fut_walks (hK : narrow K) (F : Frame K (futSteps K) w P h X E) :
    ∃ B : Ω → Curve, AEMeasurable B P ∧ P.map B = chordal (dual K) (N15_8Fin.endw (dual K) 1) ∧
      ∀ᵐ ω ∂P, ((↑) : ℝ → ℂ) '' Icc (-1) 0 ∪ (· + (-1 : ℂ)) '' (B ω).finiteTrace ⊆
          boundaryWalkSet (dual K) (futSteps K) E .left ω ∧
        ((↑) : ℝ → ℂ) '' Ici 0 ⊆ boundaryWalkSet (dual K) (futSteps K) E .right ω ∧
        ∀ p ∈ boundaryWalkSet (dual K) (futSteps K) E .left ω, p ∉ ExplState.ordinarySet (dual K)
          (futSteps K).value (futSteps K).changes (boundaryWalkSpec (futSteps K).value (futSteps K).changes
            (Real.pi / 2) false) (fun i => E (boundaryWalkSpec (futSteps K).value (futSteps K).changes
            (Real.pi / 2) false) i ω) → p ∈ ((↑) : ℝ → ℂ) '' Ioc (-1) 0 := by
  have hK0 : 0 < K := by linarith [hK.1]
  have hk0 := dual_pos' hK0
  have hl := lam_pos hK0
  have hk := lam_pos hk0
  have hhc := half_chi hK0
  have hR : rightLim (futSteps K).value 0 = -sleLambda K :=
    rightLim_of_eq (v := 1) one_pos fun x hx => fut_near hx.1
  have hL : leftLim (futSteps K).value 0 = sleLambda K :=
    leftLim_of_eq (u := -1) (by norm_num) fun x hx => fut_mid hx
  have hR1 : rightLim (futSteps K).value (-1) = sleLambda K :=
    rightLim_of_eq (v := 0) (by norm_num) fun x hx => fut_mid hx
  have hχ : 0 < Real.pi / 2 * chiC (dual K) := by
    have h2 := chi_crit hK0
    have : Real.pi / 2 * chiC (dual K) = (crit K + 2) * sleLambda K / 2 := by rw [← h2]; ring
    rw [this]; have := crit_gt hK; have : 0 < crit K + 2 := by linarith
    positivity
  have hχ2 : Real.pi / 2 * chiC (dual K) < sleLambda K := by
    have h2 := chi_crit hK0
    have : Real.pi / 2 * chiC (dual K) = (crit K + 2) * sleLambda K / 2 := by rw [← h2]; ring
    rw [this]; have := crit_lt hK; nlinarith
  obtain ⟨hm, hfil⟩ := fut_filter hK
  set spec := boundaryWalkSpec (futSteps K).value (futSteps K).changes (Real.pi / 2) false with hspec
  have hprog : IsBoundaryContinuedProgram spec.2.2 :=
    Theorem14.isBoundaryContinuedProgram_boundaryWalkSpec _ _ ⟨by linarith [Real.pi_pos], le_rfl⟩ false
  have a1 : -sleLambda (dual K) < rightLim (futSteps K).value 0 + Real.pi / 2 * chiC (dual K) := by
    rw [hR]; linarith
  have a2 : sleLambda (dual K) ≤ leftLim (futSteps K).value 0 + Real.pi / 2 * chiC (dual K) := by
    rw [hL]; linarith
  have a4 : -sleLambda (dual K) < rightLim (futSteps K).value (-1) + Real.pi / 2 * chiC (dual K) := by
    rw [hR1]; linarith
  have hE := (F.hist spec hprog).1
  have hF := second_flow hk0 F.valid F.gff hE hm a1 a2 hfil a4
  have hJ : (1 : ℝ) ∈ (futSteps K).changes.image (· - (-1 : ℝ)) :=
    Finset.mem_image.2 ⟨0, by simp [futSteps], by norm_num⟩
  have hw : flowWord (dual K) (fun x => (futSteps K).value (x + -1))
      ((futSteps K).changes.image (· - (-1 : ℝ))) (Real.pi / 2) = N15_8Fin.endw (dual K) 1 := back_word hK0 hJ
  obtain ⟨h1, h2, h3⟩ := driver_path hk0 hF (by
    rw [hw]
    exact N15_8Fin.endw_legal (N15_8Fin.dual_range hK).1 (N15_8Fin.dual_range hK).2)
  rw [hw] at h2
  refine ⟨_, h1, h2, ?_⟩
  filter_upwards [h3, right_walk hK F hR hL.le fun x hx => by
    rcases fut_jump hx with rfl | rfl <;> norm_num,
    first_dead hk0 F.valid F.gff hE fun h => absurd h.1 (not_lt.2 a2)] with ω h4 h5 h0
  obtain ⟨h6, a, ha, haW, haP⟩ := h4
  have e2 : (-(Side.left.sign) * Real.pi / 2) = Real.pi / 2 := by simp [Side.sign]
  have e3 : boundaryWalkSet (dual K) (futSteps K) E .left ω =
      ExplState.physSet (dual K) (futSteps K).value (futSteps K).changes spec (fun k => E spec k ω) := by
    unfold boundaryWalkSet
    simp only [e2, reduceCtorEq, decide_false]
    rfl
  rw [e3]
  have h7 := ha.tipSet
  have h9 : ∀ z ∈ range a.η, z + (-1 : ℂ) ∈ (markChart (E spec 0 ω) (-1)).tipSet (E spec 2 ω).1 ⊤ := by
    intro z hz
    have h8 := markChart_tips h0.2 (-1) (W := a.W) ha.2.2.1 ha.2.2.2 (z := z) (by
      rw [show Chart.id.tipSet a.W ⊤ = range a.η from h7]; exact hz)
    rw [haW] at h8
    simpa using h8
  obtain ⟨o1, o2⟩ := left_ord (D := fun j => E spec j ω) h0.1 h6 hm a1 a2 hfil a4
  refine ⟨?_, h5, fun p hp hn => ?_⟩
  · refine Subset.trans ?_ (left_sub (D := fun j => E spec j ω) h0.1 h6 hm a1 a2 hfil a4)
    refine union_subset_union subset_rfl ?_
    rintro _ ⟨z, hz, rfl⟩
    rw [haP, ha.finiteTrace] at hz
    exact h9 z hz
  · rcases o2 hp with h | ⟨x, hx, rfl⟩
    · exact absurd h hn
    · refine ⟨x, ⟨lt_of_le_of_ne hx.1 fun h => hn (o1 ?_), hx.2⟩, rfl⟩
      have := h9 0 ⟨0, ha.trace.1⟩
      rw [← h]
      simpa using this

end IGBlueprint.Lib.N17_1Fin
