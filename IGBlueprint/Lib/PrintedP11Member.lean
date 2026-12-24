import IGBlueprint.Lib.N72_8FinFrhChg

/-!
# IV Theorem 1.7 (ii) in a proper window: the assumptions have a member

Two lines from the two different points `i` and `2 i` of the upper half plane, with any two angles,
in one field with boundary data zero.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology TopologicalSpace

namespace IGBlueprint.PrintedIV

open IGBlueprint

/-- A sample with two lines from two different points exists in a proper window. -/
theorem merged_stay_window_member (k : ℝ) (hk : flowing k) (θ : Fin 2 → ℝ) :
    ∃ (b : Background) (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (z : Fin 2 → ℂ)
      (h : Ω → Fld b.U) (γ : Ω → Fin 2 → Ray), b.U ≠ ⊤ ∧ SameField b k P z θ h γ ∧ z 0 ≠ z 1 := by
  have hI : Complex.I ∈ points hWin := by show (0 : ℝ) < Complex.I.im; simp
  have h2I : 2 * Complex.I ∈ points hWin := by show (0 : ℝ) < (2 * Complex.I).im; simp
  have : Nonempty (points hWin) := ⟨⟨_, hI⟩⟩
  let d : ℕ → ℂ := fun n => match n with
    | 0 => Complex.I
    | 1 => 2 * Complex.I
    | m + 2 => (denseSeq (points hWin) m : ℂ)
  have hd : denseList hWin d := by
    refine ⟨?_, fun w hw => ?_⟩
    · rintro _ ⟨n, rfl⟩
      match n with
      | 0 => exact hI
      | 1 => exact h2I
      | m + 2 => exact (denseSeq (points hWin) m).2
    · have h1 : (⟨w, hw⟩ : points hWin) ∈ closure (range (denseSeq (points hWin))) :=
        denseRange_denseSeq (points hWin) _
      have h2 := image_closure_subset_closure_image (s := range (denseSeq (points hWin)))
        (f := (Subtype.val : points hWin → ℂ)) continuous_subtype_val
      refine closure_mono ?_ (h2 ⟨⟨w, hw⟩, h1, rfl⟩)
      rintro _ ⟨_, ⟨m, rfl⟩, rfl⟩
      exact ⟨m + 2, rfl⟩
  let b : Steps := ⟨fun _ => 0, ∅⟩
  have hb : b.valid := fun _ _ => Eventually.of_forall fun _ => rfl
  have hlaw : (Background.proper hWin b.mean).law = b.law := by
    have h := (Lib.N72_8Fin.Frh.same_back (Ω := HField) (g := id) (P := b.law) hk hb hd
      (fun _ : Fin 2 => (0 : ℝ)) measurable_id Measure.map_id).2.2.2.1.2
    exact (Measure.map_id.symm.trans h).symm
  have h := Lib.N72_8Fin.Frh.same_back (Ω := HField) (g := id) (P := b.law) hk hb hd θ
    measurable_id Measure.map_id
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  let e : Fin 2 → ℕ × Fin 2 := fun i => ((i : ℕ), i)
  refine ⟨.proper hWin b.mean, HField, inferInstance, b.law, fun i => d i, id,
    fun x i => halfRay k (θ i) b (d i) x, ?_, ⟨h1, h2, h3, h4, fun i => h5 (e i)⟩, ?_⟩
  · exact Lib.N43_1Fin.half_greenian.2.1
  · show Complex.I ≠ 2 * Complex.I
    intro h
    have := congrArg Complex.im h
    simp at this

end IGBlueprint.PrintedIV
