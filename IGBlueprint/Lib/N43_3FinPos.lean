import IGBlueprint.Lib.N43_3FinPosGiv
import IGBlueprint.Lib.N43_3FinVerC
import IGBlueprint.Lib.N43_3FinJoi

/-!
# Node 43.3: the second stage after a wrong landing

`positiveStep`: from the law in the slit chart (`RestartStep`), the chord of the outgoing word (`chordStep`) and the two arcs
together (`joinAt`). The repaired 25.6 gives that the first arc misses the points of `extra`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N43_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_4Fin
open IGBlueprint.Lib.N43_2Fin (Lands version R25.Repaired25_6)
open IGBlueprint.Lib.N28_2Fin (RayStd encR decR measurable_encR decR_encR)

variable {k K θ : ℝ} {b : Steps} {w : Word} {z : ℂ}

/-- **No landing at a given point of the line.** -/
theorem not_point (R : R25.Repaired25_6) (hK : 8 ≤ K) (hw : w.twoEnded K) (hz : z ∈ IGBlueprint.H)
    (hθ : ∃ m : ℤ, θ = π / 2 + 2 * m * π ∨ θ = -(π / 2) + 2 * m * π) (x : ℝ) :
    ∀ᵐ h ∂(w.unsigned K).law, ¬ Lands (dual K) θ (w.unsigned K) z h (realPt x) := by
  have hk := dual_flowing hK
  have hK0 := K_pos hK
  filter_upwards [ae_test (θ := θ) R hk.1 (steps_valid K w) hz x] with h h1 h2
  obtain ⟨h3, n, h4, h5⟩ := h1 h2
  obtain ⟨y₁, a1, y₂, a2, a3, a4, a5, a6, a7, a8⟩ := lims K w (θ * chi (dual K)) x
  rw [a7, a8] at h3
  rw [a8] at h4
  rw [a7] at h5
  have hl : 0 < lam (dual K) := N4_3.lam_pos hk.1.1
  have hl' : 0 < lam K := N4_3.lam_pos hK0
  have hKk := lam_mul hK0
  have hkl : lam K = dual K / 4 * lam (dual K) := lam_K hK0
  have hP := period_dual _ hk.1.1
  set k := dual K
  set l := lam k
  set l' := lam K
  have hk0 := hk.1.1
  have hk2 := hk.2
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [value_left hw (a1.trans hx) a3, value_left hw (a6 hx) a4, div_le_iff₀ hl] at h3
    have b1 := cum_bounds hw .left y₁
    have b2 := cum_bounds hw .left y₂
    nlinarith
  · rw [value_right hw a2 a4] at h4
    rw [value_left hw a1 a3] at h5
    have b1 := (cum_bounds hw .left y₁).2
    have b2 := (cum_bounds hw .right y₂).2
    refine no_branch hk2 hl hkl ?_ ?_ ?_ h4 h5 hθ
    · have : 2 * (π * chi k) = (4 - k) * l := by rw [← hP]; unfold period; ring
      rw [hkl]; linarith
    · nlinarith
    · nlinarith
  · rw [value_right hw (a5 hx) a3, value_right hw (hx.trans a2) a4, div_le_iff₀ hl] at h3
    have b1 := cum_bounds hw .right y₁
    have b2 := cum_bounds hw .right y₂
    nlinarith

/-- **The first arc of the positive colour misses a given finite set.** -/
theorem ae_off (R : R25.Repaired25_6) (hK : 8 ≤ K) (hw : w.twoEnded K) (hz : z ∈ H) (extra : Finset ℝ) :
    ∀ᵐ h ∂(w.unsigned K).law, Arc (inp K w z h) → (inp K w z h).x ∉ extra := by
  have hk := dual_flowing hK
  have hθ : ∃ m : ℤ, Side.left.θ = π / 2 + 2 * m * π ∨ Side.left.θ = -(π / 2) + 2 * m * π :=
    ⟨0, Or.inl (by unfold Side.θ Side.sign; push_cast; ring)⟩
  have h2 : ∀ᵐ h ∂(w.unsigned K).law, ∀ x ∈ extra, ¬ Lands (dual K) Side.left.θ (w.unsigned K) z h (realPt x) :=
    (ae_ball_iff extra.countable_toSet).2 fun x _ => not_point R hK hw hz hθ x
  filter_upwards [(frozen43_2 R (dual K) Side.left.θ (w.unsigned K) z hk.1 (steps_valid K w) hz).2.1, h2] with h h1 h3 hA hx
  refine h3 _ hx ?_
  have h4 : Lands (dual K) Side.left.θ (w.unsigned K) z h (inp K w z h).first.finish := h1.2.1
  rwa [hA.finish] at h4

/-- **The second stage after a wrong landing of the positive colour.** -/
theorem positiveStep (R : R25.Repaired25_6) (hR : RestartStep) : PositiveStep := by
  intro K w z extra hK hw hz
  have hk := dual_flowing hK
  have hb := steps_valid K w
  have hprob : IsProbabilityMeasure (w.unsigned K).law := N43_2Fin.isProb_law hk.1 hb
  have hE := null_wrong hK w hz
  obtain ⟨W, T, hG, hWT⟩ := hR K w z hK hw hz
  have hArc := (ae_restrict_iff'₀ hE).2 ((Rst.ae_arc (vertexStep R) hK hw hz).mono fun h hh => hh.2)
  have hWr := ae_restrict_mem₀ hE
  have hoff := ae_restrict_of_ae (s := {h | Wrong (inp K w z h)}) (ae_off R hK hw hz extra)
  have hfst := (aem_initial (w := w) hK hz .left).mono_measure (Measure.restrict_le_self (s := {h | Wrong (inp K w z h)}))
  have hgood := ae_restrict_of_ae (s := {h | Wrong (inp K w z h)})
    ((N43_2Fin.ae_rg_half (θ := Side.θ .left) hk.1 hb hz).mono fun h hh => decR_encR fun n => (hh.adm n).good)
  have hsl : ∀ᵐ h ∂(w.unsigned K).law.restrict {h | Wrong (inp K w z h)}, (inp K w z h).slit.valid (inp K w z h) :=
    hArc.mono fun h hh => Classical.epsilon_spec (slitStep _ hh)
  have key : ∀ (a : HField → ArmInput), (∀ h, a h = inp K w z h) → ∀ Q : Measure HField,
      Q = (w.unsigned K).law.restrict {h | Wrong (inp K w z h)} → ∀ᵐ h ∂Q, Second (a h) extra := by
    intro a ha Q hQ
    have hfin : IsFiniteMeasure Q := by rw [hQ]; infer_instance
    have e1 : ∀ h, (a h).K = K := fun h => by rw [ha]; rfl
    have e2 : ∀ h, (a h).w = w := fun h => by rw [ha]; rfl
    have e3 : ∀ h, (a h).z = z := fun h => by rw [ha]; rfl
    have ek : ∀ h, (a h).k = dual K := fun h => by show dual (a h).K = _; rw [e1]
    have hArc' : ∀ᵐ h ∂Q, Arc (a h) := by rw [hQ]; exact hArc.mono fun h hh => by rw [ha]; exact hh
    have hsl' : ∀ᵐ h ∂Q, (a h).slit.valid (a h) := by rw [hQ]; exact hsl.mono fun h hh => by rw [ha]; exact hh
    have hfst' : AEMeasurable (fun h => (a h).first) Q := by
      rw [hQ]; exact hfst.congr (ae_of_all _ fun h => by show _ = (a h).first; rw [ha]; rfl)
    have hoff' : ∀ᵐ h ∂Q, (a h).x ∉ extra := by
      rw [hQ]; filter_upwards [hoff, hArc] with h h1 h2; rw [ha]; exact h1 h2
    have hneg : ∀ᵐ h ∂Q, (a h).w.cum .right (a h).x < 0 := by
      rw [hQ]; exact hWr.mono fun h hh => by rw [ha]; exact hh.2
    have hch : ∀ᵐ h ∂Q, ((a h).slit.steps (a h)).valid ∧ ((a h).slit.word (a h)).ready ∧
        ∀ᵐ y ∂stageLaw (dual K) ((a h).slit.word (a h)), ∃ t,
          Reaches y ((a h).slit.M (a h).slit.other) (a h).slit.q (joinSet (a h).slit w extra) t := by
      filter_upwards [hArc', hsl', hneg] with h h1 h2 h3
      have h4 := chordStep (a h) (a h).slit (joinSet (a h).slit w extra) (by rw [e1]; exact hK) (by rw [e1, e2]; exact hw) h1 h2 h3
      rw [ek] at h4; exact h4
    have hr := ae_reach_slit (Q := Q) (a := a) (l := fun h => (a h).slit) (extra := extra) (R := halfRay (dual K) (Side.θ .left) (w.unsigned K) z) (W := W) (T := T) hk.1 ek e1 e2 e3
      (by rw [hQ, funext ha]; exact hG)
      (by rw [hQ]; exact hWT.mono fun h hh => by rw [ha]; exact hh)
      (by rw [hQ]; exact hgood) hfst' (by filter_upwards [hArc', hsl'] with h h1 h2 using ⟨h1, h2⟩) hoff' hch
    filter_upwards [hr, hArc', hsl', hoff', hch] with h ⟨t, h1⟩ h2 h3 h4 h5
    exact joinAt (a h) extra (by rw [e1]; exact hK) h2 h4 h3 h5.1 h5.2.1 t (by rw [e2]; exact h1)
  exact (ae_restrict_iff'₀ hE).1 (key _ (fun _ => rfl) _ rfl)

end IGBlueprint.Lib.N43_3Fin
