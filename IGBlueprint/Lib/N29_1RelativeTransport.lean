import IGBlueprint.Lib.N29_1DyadicTip

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N29_1

open IGBlueprint

/-- A change of normalized capacity origin and of the selected deck translates the entire
lifted range by the inverse dilation and the corresponding real driver difference. -/
theorem selected_range_viewedAt {e : PlaneRay} (he : e.generated) (c : ℝ) (i j : ℤ) :
    let d := fracTurn (e.U c) + (j : ℝ) * fullTurn - (e.U c + (i : ℝ) * fullTurn)
    range (deck j ∘ (e.viewedAt c).tipLog) =
      (fun z => z + (-(c : ℂ) + (d : ℂ) * Complex.I)) '' range (deck i ∘ e.tipLog) := by
  intro d
  obtain ⟨k, hk, htip⟩ := tipLog_viewedAt he c
  have hd : d = ((k+j-i : ℤ) : ℝ) * fullTurn := by
    dsimp only [d]
    rw [hk]
    push_cast
    ring
  have ht (t : ℝ) : deck j ((e.viewedAt c).tipLog t) =
      deck i (e.tipLog (t+c)) + (-(c : ℂ) + (d : ℂ) * Complex.I) := by
    rw [htip, deck_deck, hd]
    simp only [deck, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_intCast, Int.cast_sub, Int.cast_add]
    push_cast
    ring
  ext z
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨deck i (e.tipLog (t+c)), ⟨t+c, rfl⟩, (ht t).symm⟩
  · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
    exact ⟨t-c, by simpa only [Function.comp_apply, sub_add_cancel] using ht (t-c)⟩

/-- For a pair of generated rays it suffices that the two real driver differences coincide;
the individual changes may be nonzero. The selected ranges then undergo one common
translation. -/
theorem common_selected_range_transport {e f : PlaneRay} (he : e.generated) (hf : f.generated)
    (c : ℝ) (i j i' j' : ℤ)
    (hd : fracTurn (e.U c) + (i' : ℝ) * fullTurn - (e.U c + (i : ℝ) * fullTurn) =
      fracTurn (f.U c) + (j' : ℝ) * fullTurn - (f.U c + (j : ℝ) * fullTurn)) :
    ∃ w : ℂ, range (deck i' ∘ (e.viewedAt c).tipLog) = (fun z => z + w) '' range (deck i ∘ e.tipLog) ∧
      range (deck j' ∘ (f.viewedAt c).tipLog) = (fun z => z + w) '' range (deck j ∘ f.tipLog) := by
  refine ⟨-(c : ℂ) + ((fracTurn (f.U c) + (j' : ℝ) * fullTurn - (f.U c + (j : ℝ) * fullTurn) : ℝ) : ℂ) * Complex.I, ?_, ?_⟩
  · have h := selected_range_viewedAt he c i i'
    dsimp only at h
    rw [hd] at h
    exact h
  · exact selected_range_viewedAt hf c j j'

end IGBlueprint.Lib.N29_1
