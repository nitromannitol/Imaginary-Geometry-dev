import IGBlueprint.S78AnnulusData
import IGBlueprint.Lib.N29_2D
import IGBlueprint.Lib.N79_1CrossMeas

/-!
# Step 1a of 79.1, `TopStep`: two separated proper lines

`lower_of_sep`: if at equal real part the first proper line is always below the second one, then it is lower in the sense of
`Passage.lower`, and the two have no common arc.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N79_1PosLan

open IGBlueprint
open IGBlueprint.Lib.N29_1

theorem start_ofFun {F : ℝ → Sph} (hF : Continuous F) : (Curve.ofFun F).start = F 0 := by
  have h : ∀ u : unitInterval, (⟨fun u : unitInterval => F u, hF.comp continuous_subtype_val⟩ : RawCurve) u = F u := fun _ => rfl
  rw [N17_2Chart.ofFun_eq h, N79_1Cross.start_ofRaw]
  show F ((0 : unitInterval) : ℝ) = F 0
  norm_num

theorem piece_start (a : Passage) (ha : Continuous a.pos) (s u : ℝ) : (a.piece s u).start = pt (a.pos s) := by
  unfold Passage.piece
  have h : Continuous fun v : ℝ => pt (a.pos (s + (u - s) * v)) :=
    OnePoint.continuous_coe.comp (ha.comp (continuous_const.add (continuous_const.mul continuous_id)))
  rw [start_ofFun h]
  simp

/-- At equal real part the line `a` is below the line `b`. -/
def Sep (a b : Passage) : Prop := ∀ s t, (a.pos s).re = (b.pos t).re → (a.pos s).im < (b.pos t).im

theorem Sep.ne {a b : Passage} (h : Sep a b) (s t : ℝ) : a.pos s ≠ b.pos t := fun e =>
  (h s t (by rw [e])).ne (by rw [e])

theorem Sep.down {a b : Passage} (hb : ProperLine b.pos) (h : Sep a b) : range a.pos ⊆ downSet b.pos := by
  rintro _ ⟨s, rfl⟩
  refine hb.mem_downSet_of_ray fun t ht => ?_
  rintro ⟨u, hu⟩
  have h1 := h s u (by rw [hu]; simp)
  rw [hu] at h1
  simp at h1
  linarith

theorem Sep.up {a b : Passage} (ha : ProperLine a.pos) (h : Sep a b) : range b.pos ⊆ upSet a.pos := by
  rintro _ ⟨s, rfl⟩
  refine ha.mem_upSet_of_ray fun t ht => ?_
  rintro ⟨u, hu⟩
  have h1 := h u s (by rw [hu]; simp)
  rw [hu] at h1
  simp at h1
  linarith

/-- **Two separated proper lines are ordered.** -/
theorem lower_of_sep {a b : Passage} (ha : ProperLine a.pos) (hb : ProperLine b.pos) (h : Sep a b) : a.lower b := by
  have h1 : Above a.pos b.pos := (h.up ha).trans subset_closure
  exact ⟨Above.down_subset ha hb h1, Above.up_subset ha hb h1, (h.down hb).trans subset_closure, h1⟩

theorem not_shared {a b : Passage} (ha : Continuous a.pos) (hb : Continuous b.pos) (h : ∀ s t, a.pos s ≠ b.pos t) :
    ¬ a.sharedAny b := by
  rintro ⟨s, -, u, -, t, -, v, -, -, -, e⟩
  have h1 := congrArg Curve.start e
  rw [piece_start a ha, piece_start b hb] at h1
  exact h s t (OnePoint.coe_injective h1)

theorem translate_proper {a : Passage} (ha : ProperLine a.pos) (j : ℤ) : ProperLine (a.translate j).pos := by
  have hre : ∀ t, ((a.translate j).pos t).re = (a.pos t).re := fun t => by
    show (deck j (a.pos t)).re = _
    simp [deck]
  refine ⟨?_, ?_, ?_, ?_⟩
  · show Continuous fun t => a.pos t + fullTurn * j * Complex.I
    exact ha.cont.add continuous_const
  · intro s t h
    exact ha.inj (add_right_cancel (show a.pos s + _ = a.pos t + fullTurn * j * Complex.I from h))
  · exact ha.lo.congr fun t => (hre t).symm
  · exact ha.hi.congr fun t => (hre t).symm

/-! ### The line through a curve -/

open IGBlueprint.Lib.N79_1Cross (ext Good sph)

theorem sph_zero {m : ℝ} {B : Curve} (hB : Good m B) (hinf : (OnePoint.infty : Sph) ∉ B.trace) (t : ℝ) :
    sph B 0 t = pt (ext B t) := by
  have h : sph B 0 t ≠ OnePoint.infty := fun h => hinf (N79_1Cross.infty_mem_trace hB h)
  rw [N79_1Cross.sph_eq_pt hB h, add_zero]

theorem ext_proper {m : ℝ} {B : Curve} (hB : Good m B) (hinf : (OnePoint.infty : Sph) ∉ B.trace) : ProperLine (ext B) := by
  have h0 := sph_zero hB hinf
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 := N79_1Cross.continuous_sph hB 0
    have h2 : Topology.IsEmbedding pt := OnePoint.isOpenEmbedding_coe.isEmbedding
    rw [h2.continuous_iff]
    exact h1.congr h0
  · intro s t h
    exact N79_1Cross.injective_sph hB (c := 0) rfl (by rw [h0, h0, h])
  · have h1 : (fun t : ℝ => (value B.start).re + t) =ᶠ[atBot] (Complex.re ∘ ext B) := by
      filter_upwards [eventually_lt_atBot (0 : ℝ)] with t ht
      simp [N79_1Cross.ext, ht]
    exact (tendsto_atBot_add_const_left _ _ tendsto_id).congr' h1
  · have h1 : (fun t : ℝ => (value B.finish).re + (t - 1)) =ᶠ[atTop] (Complex.re ∘ ext B) := by
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
      have a : ¬ t < 0 := by linarith
      have b : ¬ t ≤ 1 := by linarith
      simp [N79_1Cross.ext, a, b]
    exact (tendsto_atTop_add_const_left _ _ (tendsto_atTop_add_const_right _ (-1) tendsto_id)).congr' h1

end IGBlueprint.Lib.N79_1PosLan
