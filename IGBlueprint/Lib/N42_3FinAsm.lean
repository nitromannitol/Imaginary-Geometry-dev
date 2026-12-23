import IGBlueprint.Lib.N42_3FinDefs
import IGBlueprint.Lib.N27_4FinOrder
import IGBlueprint.Lib.N17_1FinFrame
import IGBlueprint.Lib.N43_5FinTop
import IGBlueprint.Lib.N19_1CorArc
import IGBlueprint.Lib.N4_1Pull
import InteractingSLE.Spec.Sec5.Prop513BridgeFrameWord

/-!
# Node 42.3: the assembly

`start_root`: the initial state is a root state. `n42_3_of_steps`: the frozen statement from the steps of `N42_3FinDefs`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N42_3Fin

open IGBlueprint IGBlueprint.Lib.N40_1Fin

variable {k K : ℝ} {b : Steps} {w : Word}

/-! ### The initial state -/

theorem translate_zero : translate ((0 : ℝ) : ℂ) = id := by
  funext z
  induction z using OnePoint.rec with
  | infty => rfl
  | coe z => show pt (z + ((0 : ℝ) : ℂ)) = pt z; simp

theorem pull_zero (h : HField) : pullAdd hWin (fun z => z + ((0 : ℝ) : ℂ)) (fun _ => 0) h = h := by
  have h1 : PullAdd (fun z => z + ((0 : ℝ) : ℂ)) (fun _ => 0) h h := fun φ => by
    refine ⟨φ, ?_, fun z _ => ?_, ?_⟩
    · have e : (fun z : ℂ => z + ((0 : ℝ) : ℂ)) '' points hWin = points hWin := by simp
      rw [e]
      exact φ.tsupport_subset
    · simp
    · simp
  exact N4_1.pullAdd_unique (fun z _ => by simp) (Classical.epsilon_spec ⟨h, h1⟩) h1

theorem start_root (h : HField) : SwitchState.start k b 0 h = root (b.word k 0 0) 0 h := by
  unfold SwitchState.start root
  rw [translate_zero, pull_zero]
  rfl

/-- The data of the word of step data are the data. -/
theorem data_root {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {f : Ω → HField} (hk : 0 < k) (hb : b.valid)
    (hf : HasData P f b) : HasData P f (dat k (b.word k 0 0) 0) := by
  have hb' : InteractingSLE.IsPiecewiseConstantBoundaryData b.value (insert 0 b.changes) := fun y hy =>
    hb y fun h => hy (Finset.mem_insert_of_mem h)
  have h1 := InteractingSLE.Sec5.Prop513Bridge.isGFFWithBoundaryData_of_eq_off_union (K := insert 0 b.changes) hb hf fun _ _ => rfl
  refine InteractingSLE.Sec5.Prop513Bridge.isGFFWithBoundaryData_of_eq_off_union hb' h1 fun y hy => ?_
  simp only [Finset.mem_union, Finset.mem_insert, not_or] at hy
  have h := N5_2Fin.heights_value hk hb 0 0 hy.1.1 (by rw [add_zero]; exact hy.1.2)
  show _ = (b.word k 0 0).heights k y + -0 * chi k
  rw [h, add_zero]
  ring

theorem wall_valid : (w.wallData K).valid := by
  intro y hy
  refine N7_1H.stepsOf_valid K w y fun h => hy ?_
  have h1 : y ∈ (N7_1H.marksF w : Set ℝ) := h
  show y ∈ w.breaks
  simpa [N7_1H.marksF, Word.breaks] using h1

/-- The outward data are step data. -/
theorem outer_valid : (w.outerSteps K).valid := by
  intro y hy
  have h1 : y ≠ 0 := fun h => hy (h ▸ Finset.mem_insert_self _ _)
  have h2 : -y⁻¹ ∉ w.breaks := fun h => hy (Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨_, h, by
    rw [inv_neg, inv_inv, neg_neg]⟩))
  have h3 := (continuousAt_inv₀ h1).neg.eventually (wall_valid (K := K) _ h2)
  have h4 : ∀ᶠ z in 𝓝 y, (z < 0 ↔ y < 0) := by
    rcases lt_or_gt_of_ne h1 with h | h
    · filter_upwards [Iio_mem_nhds h] with z hz
      exact iff_of_true hz h
    · filter_upwards [Ioi_mem_nhds h] with z hz
      exact iff_of_false (not_lt.2 (le_of_lt hz)) (not_lt.2 h.le)
  filter_upwards [h3, h4] with z a1 a2
  show -(w.wallData K).value (-z⁻¹) + (if z < 0 then _ else _) = -(w.wallData K).value (-y⁻¹) + (if y < 0 then _ else _)
  rw [show (w.wallData K).value (-z⁻¹) = _ from a1]
  simp only [a2]
  rfl

theorem hK_dual (hK : 4 < K) : flowing (dual K) := N19_1Cor.dual_flow hK

theorem hasData_law (h : (w.outerSteps K).valid) : HasData (w.outerSteps K).law id (w.outerSteps K) :=
  N27_4Fin.gff_law h

/-! ### The assembly -/

theorem mem_trace_run {q : Curve} {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : q.run u ∈ q.trace := ⟨u, hu, rfl⟩

/-- The trace is covered by a closed set which covers the times before the end. -/
theorem trace_sub {q : Curve} {Z : Set Sph} (hZ : IsClosed Z) (h : ∀ u ∈ Ico (0 : ℝ) 1, q.run u ∈ Z) : q.trace ⊆ Z := by
  rintro _ ⟨u, hu, rfl⟩
  have h1 : u ∈ closure (Ico (0 : ℝ) 1) := by rw [closure_Ico zero_ne_one]; exact hu
  exact closure_minimal (s := Ico (0 : ℝ) 1) (t := q.run ⁻¹' Z) h
    (hZ.preimage (N17_2Window.continuous_run q)) h1

theorem countable_lists {A : Set ℝ} {T : Set ℝ≥0} (hA : A.Countable) (hT : T.Countable) :
    {l : List (ℝ × ℝ≥0) | ∀ i ∈ l, i.1 ∈ A ∧ i.2 ∈ T}.Countable := by
  have := (hA.prod hT).to_subtype
  refine (countable_range fun l : List {i : ℝ × ℝ≥0 // i ∈ A ×ˢ T} => l.map Subtype.val).mono fun l hl => ?_
  have h : ∀ l : List (ℝ × ℝ≥0), (∀ i ∈ l, i.1 ∈ A ∧ i.2 ∈ T) →
      ∃ m : List {i : ℝ × ℝ≥0 // i ∈ A ×ˢ T}, m.map Subtype.val = l := by
    intro l
    induction l with
    | nil => exact fun _ => ⟨[], rfl⟩
    | cons i l ih =>
      intro hl
      obtain ⟨m, hm⟩ := ih fun j hj => hl j (List.mem_cons_of_mem _ hj)
      exact ⟨⟨i, hl i List.mem_cons_self⟩ :: m, by rw [List.map_cons, hm]⟩
  exact h l hl

theorem ratT_countable : ratT.Countable := by
  refine (countable_range fun r : ℚ => (r : ℝ).toNNReal).mono ?_
  rintro t ⟨-, r, hr⟩
  exact ⟨r, by simp [← hr]⟩

/-- **The first clause.** -/
theorem first_of_steps (h1 : ChordStep) (h2 : ConeStep) (h3 : SlitStep) (h4 : SmallStep) (h5 : AllStep) (h6 : FirstStep)
    (w : Word) (A : Set ℝ) (φ : ℝ) (D : ChordDictionary) (hK : 4 < K) (hw : w.legal) (ha : A.Countable)
    (hi : A ⊆ ordinaryAngles) (hc : ordinaryAngles ⊆ closure A) (hφ : φ ∈ A)
    (hr : ((w.outerSteps K).word (dual K) 0 φ).ready) (hv : D.valid A)
    (hd : ∀ᵐ h ∂(w.outerSteps K).law, D.dense (SwitchState.start (dual K) (w.outerSteps K) 0 h) (dual K) A) :
    ∀ᵐ h ∂(w.outerSteps K).law, firstExhaustion K w A φ D h := by
  have hk := hK_dual hK
  have hb : (w.outerSteps K).valid := outer_valid
  have := prob_b hk.1 hb
  obtain ⟨W, ζ, a1, a2, a3⟩ := h1 K w hK hw (w.outerSteps K).law id (hasData_law hb)
  have hD := data_root hk.1 hb (hasData_law (w := w) (K := K) hb)
  obtain ⟨T, hT, a4⟩ := h5 (dual K) (w.outerSteps K) A D hk hb ha hi hv
  have a5 := (h2 (dual K) ((w.outerSteps K).word (dual K) 0 0) 0 hk (N5_2.word_ordered _ _ _ _) _ id W ζ hD a1 a2).1
  have a6 : ∀ᵐ h ∂(w.outerSteps K).law, Tips (dual K) A T (st K w h) ⊆ Rng fun t => W t h := by
    have b1 : ∀ᵐ h ∂(w.outerSteps K).law, ∀ l ∈ {l : List (ℝ × ℝ≥0) | ∀ i ∈ l, i.1 ∈ A ∧ i.2 ∈ T}, l ≠ [] →
        Al (dual K) (st K w h) (cs l) → tip ((st K w h).run (dual K) (cs l)) ∈ Rng fun t => W t h := by
      refine (ae_ball_iff (countable_lists ha hT)).2 fun l hl => ?_
      by_cases hn : l = []
      · exact ae_of_all _ fun _ h => absurd hn h
      · filter_upwards [a5 l hn fun i hi' => hi (hl i hi').1] with h b2 _
        unfold st
        rw [start_root]
        exact b2
    filter_upwards [b1] with h b2
    rintro z ⟨l, c1, c2, c3, rfl⟩
    exact b2 l c2 c1 c3
  have a7 : ∀ᵐ h ∂(w.outerSteps K).law, ∀ s ∈ ratT, Al (dual K) (st K w h) (cs [(φ, s)]) → ∀ u ∈ Ico (0 : ℝ) 1,
      Disjoint ((chord K w h).run '' Icc 0 u) ((st K w h).run (dual K) (cs [(φ, s)])).past.trace →
        (chord K w h).run u ∈ closure (Tips₁ (dual K) A ratT φ (st K w h)) :=
    (ae_ball_iff ratT_countable).2 fun s hs => h3 K w A φ s hK hw ha hi hc hφ hs
  filter_upwards [a3, a4, a6, a7, h4 K w φ hK hw (hi hφ) hr, h6 _ _ A D φ hk hb ha hi hv hφ hd] with h b1 b2 b3 b4 b5 b6
  have hcl : IsClosed (chord K w h).trace := N43_5Fin.isClosed_trace' _
  have c1 : (Rng fun t => W t h) ⊆ (chord K w h).trace := by
    rw [show (chord K w h).trace = _ from b1]; exact subset_insert _ _
  have c2 : pt 0 ∈ Rng fun t => W t h := ⟨0, Or.inr rfl, rfl⟩
  have c3 : ordinaryRanges (SwitchState.start (dual K) (w.outerSteps K) 0 h) (dual K) (D.programs A) ⊆
      (chord K w h).trace :=
    b2.trans (closure_minimal (insert_subset (c1 c2) (b3.trans c1)) hcl)
  have c4 : (chord K w h).trace ⊆
      ordinaryRanges (SwitchState.start (dual K) (w.outerSteps K) 0 h) (dual K) (fixedStart D A φ) := by
    refine trace_sub isClosed_closure fun u hu => ?_
    obtain ⟨s, hs, d1, d2⟩ := b5 u hu
    exact closure_minimal b6 isClosed_closure (b4 s hs d1 u hu d2)
  have c5 : ordinaryRanges (SwitchState.start (dual K) (w.outerSteps K) 0 h) (dual K) (fixedStart D A φ) ⊆
      ordinaryRanges (SwitchState.start (dual K) (w.outerSteps K) 0 h) (dual K) (D.programs A) := by
    refine closure_mono ?_
    rintro z ⟨p, hp, hz⟩
    exact ⟨p, hp.1, hz⟩
  exact ⟨(c5.trans c3).antisymm c4, c3.antisymm (c4.trans c5)⟩

/-- **The assembly.** -/
theorem n42_3_of_steps (h1 : ChordStep) (h2 : ConeStep) (h3 : SlitStep) (h4 : SmallStep) (h5 : AllStep) (h6 : FirstStep)
    (h7 : ExtraStep)
    (K : ℝ) (w : Word) (A : Set ℝ) (φ : ℝ) (D : ChordDictionary)
    (hK : 4 < K) (hw : w.legal) (ha : A.Countable) (hi : A ⊆ ordinaryAngles)
    (hc : ordinaryAngles ⊆ closure A) (hφ : φ ∈ A)
    (hr : ((w.outerSteps K).word (dual K) 0 φ).ready) (hv : D.valid A)
    (hd : ∀ᵐ h ∂(w.outerSteps K).law,
      D.dense (SwitchState.start (dual K) (w.outerSteps K) 0 h) (dual K) A) :
    (∀ᵐ h ∂(w.outerSteps K).law, firstExhaustion K w A φ D h) ∧ extraStarts K w A φ D := by
  have H := first_of_steps h1 h2 h3 h4 h5 h6 w A φ D hK hw ha hi hc hφ hr hv hd
  refine ⟨H, ?_⟩
  intro Ω _ _ P _ h E hh hE C hC hp
  have H' : ∀ᵐ x ∂P, firstExhaustion K w A φ D (h x) := ae_of_ae_map hh.1 (by rw [hh.2]; exact H)
  have hx := (ae_ball_iff hC).2 fun p hpC => h7 K w hK hw P h E hh hE p (hp p hpC)
  filter_upwards [H', hx] with x b1 b2
  have hcl : IsClosed (chord K w (h x)).trace := N43_5Fin.isClosed_trace' _
  have e : ordinaryRanges (SwitchState.start (dual K) (w.outerSteps K) 0 (h x)) (dual K) (fixedStart D A φ) =
      (chord K w (h x)).trace := b1.1
  show closure (_ ∪ _) = (chord K w (h x)).trace
  refine (closure_minimal (union_subset e.subset ?_) hcl).antisymm ?_
  · rw [image_iUnion₂]
    exact iUnion₂_subset b2
  · exact e.superset.trans (subset_union_left.trans subset_closure)

end IGBlueprint.Lib.N42_3Fin
