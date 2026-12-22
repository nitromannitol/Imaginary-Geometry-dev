import IGBlueprint.Lib.N15_8FinPock
import IGBlueprint.Lib.N15_8FinSwap

/-!
# Node 15.8: the gaps of the reflected strip arms

`shape_ae`: the strip arms have the shape used for the gaps, almost surely. `pockets_ae`: the last clause
of the node.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.Lib.N15_8Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N3_2
open IGBlueprint.Lib.N5_3Fin (Good)

variable {k ρ : ℝ}

theorem endw_cum_left {r : ℝ} (hr : 0 ≤ r) : (endw k 1).cum .left r = k - 4 := by
  rw [N14_1.cum_list']
  change (if |(0 : ℝ)| ≤ r then k - 4 else 0) + 0 = _
  rw [abs_zero, ite_eq_left hr, add_zero]

theorem endw_cum_right (r : ℝ) :
    (endw k 1).cum .right r = if 1 ≤ r then -k/2 else 0 := by
  rw [N14_1.cum_list']
  change (if |(0 : ℝ)| ≤ r then (0 : ℝ) else 0) + ((if |(1 : ℝ)| ≤ r then -k/2 else 0) + 0) = _
  rw [ite_self, zero_add, add_zero, abs_one]

theorem endw_legal (hk : flowing k) (hk2 : 2 < k) : (endw k 1).legal := by
  refine ⟨endw_ordered zero_le_one, fun s r hr => ?_⟩
  cases s
  · rw [endw_cum_left hr]; linarith
  · rw [endw_cum_right]
    split_ifs
    · linarith [hk.2]
    · norm_num

/-- A negative point is missed. -/
theorem endw_miss (hk : flowing k) (hk2 : 2 < k) {x : ℝ} (hx : x < 0) :
    ∀ᵐ c ∂chordal k (endw k 1), realPt x ∉ c.trace := by
  have hl := endw_legal hk hk2
  let w : Word := ⟨[(0,k-4),(x,0)],[(0,0),(1,-k/2)]⟩
  have hw : w.ordered := by
    rw [N7_1K.ordered_iff]
    simp [w, hx.le]
  have he : ∀ (s : Side) (r : ℝ), 0 ≤ r → w.cum s r = (endw k 1).cum s r := by
    intro s r hr
    cases s
    · rw [endw_cum_left hr, N14_1.cum_list']
      change (if |(0 : ℝ)| ≤ r then k - 4 else 0) + ((if |x| ≤ r then (0 : ℝ) else 0) + 0) = _
      rw [ite_self, abs_zero, ite_eq_left hr, add_zero, add_zero]
    · rfl
  let j : Fin w.left.length := ⟨1, by change 1 < 2; decide⟩
  have hj : w.xL j = x := rfl
  have h := N15_2.novisit_left hk.1 hw j (by rwa [hj])
    (fun r hr _ => by rw [he _ _ hr]; exact hl.2 _ _ hr)
    (by rw [he _ _ (abs_nonneg _), endw_cum_left (abs_nonneg _)]; unfold crit; linarith [hk.2])
  rw [N14_1.chordal_eq_of_cum hk.1 hw hl.1 he, hj] at h
  filter_upwards [h, N5_3Fin.legal_good ⟨hk.1, hk.2.le⟩ hl] with c h' hc
  exact h' hc.2.2.1

/-- **The strip arms have the shape.** -/
theorem shape_ae (H : Par k ρ) : ∀ᵐ a ∂stripArms k, ∃ E, Shape a E := by
  have := out_prob H
  have := endw_prob (k := k) H.flow.1 zero_le_one
  have hm : ∀ᵐ E ∂chordal k (endw k 1), ∀ x : ℚ, (x : ℝ) < 0 → realPt (x : ℝ) ∉ E.trace := by
    rw [ae_all_iff]
    intro x
    by_cases hx : (x : ℝ) < 0
    · exact (endw_miss H.flow H.two hx).mono fun _ h _ => h
    · exact Eventually.of_forall fun _ h => absurd h hx
  have h1 : ∀ᵐ z ∂(chordal k (outgoing k)).prod (chordal k (endw k 1)),
      ∃ E, Shape (z.1, inread z) E := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae H.land,
      Measure.quasiMeasurePreserving_snd.ae (N5_3Fin.legal_good ⟨H.flow.1, H.flow.2.le⟩
        (endw_legal H.flow H.two)), Measure.quasiMeasurePreserving_snd.ae hm] with z h1 h2 h3
    exact ⟨z.2, h1, h2, h3, inread_eq (exists_inc h1) h2.2.2.2⟩
  rw [strip_eq H.flow.1 H.land]
  exact AeFactor.ae_map_of_ae (π := fun z : Curve × Curve => (z.1, inread z))
    (measurable_fst.prodMk measurable_inread) (p := fun a => ∃ E, Shape a E) h1

/-- The reflection of the chambers is an involution. -/
theorem flip_invol (C : Chamber) :
    ((C.flip.image stripMirror).flip).image stripMirror = C := by
  show (⟨stripMirror '' (stripMirror '' C.U), stripMirror (stripMirror C.enter),
    stripMirror (stripMirror C.leave)⟩ : Chamber) = C
  rw [sm_invol, sm_invol, image_image, show (fun x => stripMirror (stripMirror x)) = id from
    funext sm_invol, image_id]

/-- **The gaps of the strip arms are exchanged by the reflection.** -/
theorem pockets_ae {K : ℝ} (hK : narrow K) : ∀ᵐ a ∂stripArms (dual K), reflectionPockets a := by
  have h1 := shape_ae (par_near hK)
  have h2 : ∀ᵐ a ∂stripArms (dual K), ∃ E, Shape (reflectArms a) E := by
    have h := h1
    rw [← strip_reflect hK] at h
    exact ae_of_ae_map measurable_reflect.aemeasurable h
  filter_upwards [h1, h2] with a h1 h2
  obtain ⟨E, h1⟩ := h1
  obtain ⟨E', h2⟩ := h2
  refine ⟨?_, gaps_eq h1 h2⟩
  have h3 := gaps_eq h2 (by rw [reflect_invol]; exact h1)
  rw [reflect_invol] at h3
  show (fun C : Chamber => C.flip.image stripMirror) '' pastGaps a = _
  rw [← h3, image_image]
  exact (image_congr fun C _ => flip_invol C).trans (image_id' _)

end IGBlueprint.Lib.N15_8Fin
