import IGBlueprint.Lib.N47_2FinTipSch
import IGBlueprint.Lib.N42_3FinChord
import InteractingSLE.Spec.LightConeAllQ.Main
import InteractingSLE.Frozen.Spec.exists_isStagedHistory

/-!
# Node 47.2, the light cone with all roots in terms of tips

`st`: the initial states of the candidates. `cone_roots`: the points of the counterflow line in the open
half-plane are limits of tips after programs with rational times from the point `0` and the roots of the first paper.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N47_2FinTip

open IGBlueprint IGBlueprint.Lib InteractingSLE LQGMetric
open IGBlueprint.Lib.N40_1Fin (cut tip Inc Fresh Al cs)
open IGBlueprint.Lib.N42_3Fin (HasData Tips ratT)

variable {k : ℝ} {b : Steps} {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → HField}

theorem law_of_data (hb : b.valid) (hf : HasData P f b) : P.map f = b.law := by
  have h1 := N25_6Fin.mean_spec hb
  have h2 : ContinuousOn b.mean (points hWin) := fun z hz => (h1.1 z hz).1.continuousAt.continuousWithinAt
  exact N9_5Fin.gff_eq N7_1F.hWin_adm (h2.locallyIntegrableOn hWin.isOpen.measurableSet) ⟨inferInstance, hf.1, hf.2 _ h1⟩

/-- The initial state of a candidate, read in the original half-plane. -/
def st (k : ℝ) (b : Steps) (x : ℝ) (f : HField) : SwitchState :=
  ⟨⟨translate x, (b.moved x).word k 0 0, pullAdd hWin (fun z => z + ((0 : ℝ) : ℂ)) (fun _ => 0) (moveField hWin x 0 f),
    .const (realPt x), false⟩, 0, []⟩

theorem pull_zero (g : HField) : pullAdd hWin (fun z => z + ((0 : ℝ) : ℂ)) (fun _ => 0) g = g := by
  have h1 := (cht_root 0 ⟨[], []⟩ 0 g).fld
  have e : (fun z : ℂ => chi 0 * (Chart.id.recenter 0).2.2 ((Chart.id.recenter 0).2.1 z)) = fun _ => 0 :=
    funext fun z => mul_zero _
  rw [e] at h1
  exact h1.symm

theorem moved_valid (hb : b.valid) (x : ℝ) : (b.moved x).valid := by
  intro y hy
  have h2 := hb (y + x) fun h => hy (Finset.mem_image.2 ⟨_, h, add_sub_cancel_right _ _⟩)
  have h3 : Tendsto (fun z : ℝ => z + x) (𝓝 y) (𝓝 (y + x)) := (continuous_id.add continuous_const).tendsto y
  exact h3.eventually h2

theorem strt_st (hk : 0 < k) (hb : b.valid) {x : ℝ} (hf : Measurable f)
    (h : P.map (fun ω => moveField hWin x 0 (f ω)) = (b.moved x).law) :
    Strt P k f (fun ω => st k b x (f ω)) ((b.moved x).word k 0 0) 0 x := by
  have hm : Measurable fun g : HField => moveField hWin x 0 g := (N42_1Fin.conf_shift x).meas_pull continuousOn_const
  have e : ∀ ω, (st k b x (f ω)).h = moveField hWin x 0 (f ω) := fun ω => pull_zero _
  refine ⟨?_, fun ω => ⟨rfl, rfl, rfl, N5_2.word_ordered _ _ _ _⟩, fun ω => ⟨Chart.isConformal_id.recenter x,
    Chart.continuousOn_recenter_lift Chart.continuousOn_id_lift, fun z _ => rfl, ?_⟩,
    fun ω => (inc_const (x := x) rfl rfl).1, fun ω => (inc_const (x := x) rfl rfl).2⟩
  · have e' : (fun ω => shift (st k b x (f ω)).h (0 * chi k)) = fun ω => moveField hWin x 0 (f ω) := by
      funext ω
      rw [zero_mul, N25_2Pin.shift_zero, e]
    rw [e']
    refine fresh_const (hm.comp hf) ?_
    rw [h]
    exact (N42_1Fin.field_word hk (moved_valid hb x)).symm
  · rw [e]
    show pullAdd hWin (fun z => z + (x : ℂ)) (fun _ => 0) (f ω) = pullAdd hWin (fun z => z + (x : ℂ)) (fun _ => chi k * 0) (f ω)
    rw [mul_zero]

variable [StandardBorelSpace Ω]

/-- The roots of the tips. -/
def rts (k : ℝ) (b : Steps) : Set ℝ := insert 0 (lowerArcRoots k b.value b.changes)

theorem countable_rts : (rts k b).Countable := by
  refine Countable.insert 0 ?_
  unfold lowerArcRoots
  split_ifs
  · refine (countable_range ((↑) : ℚ → ℝ)).mono ?_
    rintro v ⟨⟨q, rfl⟩, -⟩
    exact ⟨q, rfl⟩
  · exact countable_empty

/-- **The points of the counterflow line in the half-plane are limits of tips.** -/
theorem cone_roots (hk : flowing k) (hb : b.valid) (hf : HasData P f b) {c₀ : ℝ → Ω → SwitchState} {v : ℝ → Word}
    (hs : ∀ x, Strt P k f (c₀ x) (v x) 0 x) {W : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞}
    (hcf : IsCenteredCounterflowDriver k P f W ζ) (hζ : ∀ᵐ ω ∂P, ζ ω = ⊤) {A : Set ℝ} (hA : A.Countable)
    (hi : A ⊆ ordinaryAngles) (hc : ordinaryAngles ⊆ closure A) :
    ∀ᵐ ω ∂P, ∀ z ∈ IGBlueprint.H, z ∈ counterflowCompletedRange (fun t => W t ω) →
      pt z ∈ closure (⋃ x ∈ rts k b, Tips k A ratT (c₀ x ω)) := by
  obtain ⟨E, hE⟩ := InteractingSLE.exists_isStagedHistory hk.1 hk.2 b.value b.changes hb hf
  have h5 := (InteractingSLE.LightConeAllQ.lightConeAllSchedule_holds hk.1 hk.2 b.value b.changes
      hb hf hcf hζ A hi hA hc ratT (N42_3Fin.ratT_countable) dense_ratT (fun q hq => hq.1) E (fun s hs => (hE s hs).1)
      fun s hs => (hE s hs).2).1
  have h6 : ∀ᵐ ω ∂P, ∀ x ∈ rts k b, ∀ l ∈ {l : List (ℝ × ℝ≥0) | ∀ i ∈ l, i.1 ∈ A ∧ i.2 ∈ ratT}, l ≠ [] →
      l.Pairwise (fun p q => p.2 < q.2) → pt '' ExplState.physSet k b.value b.changes (x, true, scheduleProgram 0 l)
        (fun n => E (x, true, scheduleProgram 0 l) n ω) ⊆
          closure (insert (pt x) (Tips k {θ | ∃ i ∈ l, i.1 = θ} ratT (c₀ x ω))) := by
    refine (ae_ball_iff countable_rts).2 fun x _ => (ae_ball_iff (N42_3Fin.countable_lists hA N42_3Fin.ratT_countable)).2 fun l hl => ?_
    by_cases h1 : l = []
    · exact ae_of_all _ fun _ h => absurd h1 h
    by_cases h2 : l.Pairwise (fun p q => p.2 < q.2)
    · filter_upwards [sched_start hk (hs x) hE h1 (fun i hi' => ⟨hi (hl i hi').1, (hl i hi').2.1⟩) h2]
        with ω a _ _
      exact a.2 fun i hi' => (hl i hi').2
    · exact ae_of_all _ fun _ _ h => absurd h h2
  filter_upwards [h5, h6] with ω a1 a2 z hz hzR
  set Z := closure (⋃ x ∈ rts k b, Tips k A ratT (c₀ x ω)) with hZd
  have hZ : IsClosed ((pt ⁻¹' Z) ∪ {z : ℂ | z.im ≤ 0}) :=
    (isClosed_closure.preimage OnePoint.continuous_coe).union (isClosed_le Complex.continuous_im continuous_const)
  have hr : ∀ x : ℝ, ((x : ℝ) : ℂ) ∈ (pt ⁻¹' Z) ∪ {z : ℂ | z.im ≤ 0} := fun x => Or.inr (by simp)
  have key : ∀ x ∈ rts k b, ∀ l, IsSchedule A ratT l → ExplState.physSet k b.value b.changes (x, true, scheduleProgram 0 l)
      (fun n => E (x, true, scheduleProgram 0 l) n ω) ⊆ (pt ⁻¹' Z) ∪ {z : ℂ | z.im ≤ 0} := by
    intro x hx l hl
    by_cases h1 : l = []
    · subst h1
      have e : ExplState.physSet k b.value b.changes (x, true, scheduleProgram 0 [])
          (fun n => E (x, true, scheduleProgram 0 []) n ω) = {(x : ℂ)} := by
        simp [ExplState.physSet, ExplState.run, scheduleProgram, ExplState.init]
      rw [e]
      rintro _ rfl
      exact hr x
    · have h3 := a2 x hx l hl.1 h1 hl.2
      intro y hy
      have h4 := h3 ⟨y, hy, rfl⟩
      rw [insert_eq, closure_union, closure_singleton] at h4
      rcases h4 with h4 | h4
      · rw [OnePoint.coe_injective (mem_singleton_iff.1 h4)]
        exact hr x
      · refine Or.inl (closure_mono ?_ h4)
        rintro z ⟨m, b1, b2, b3, b4⟩
        refine mem_iUnion₂.2 ⟨x, hx, m, b1, fun i hi' => ⟨?_, (b2 i hi').2⟩, b3, b4⟩
        obtain ⟨j, hj, e⟩ := (b2 i hi').1
        exact e ▸ (hl.1 j hj).1
  rw [← a1] at hzR
  refine (closure_minimal (union_subset (union_subset (iUnion₂_subset fun l hl => ?_) (iUnion₂_subset fun y hv =>
    union_subset ?_ (iUnion₂_subset fun l hl => ?_))) ?_) hZ hzR).resolve_right fun h => absurd (show z.im ≤ 0 from h) (not_le.2 hz)
  · exact key 0 (mem_insert _ _) l hl
  · rintro _ ⟨y, -, rfl⟩
    exact hr y
  · exact key y (mem_insert_of_mem _ hv) l hl
  · rintro _ rfl
    exact Or.inr (by simp)

end IGBlueprint.Lib.N47_2FinTip
