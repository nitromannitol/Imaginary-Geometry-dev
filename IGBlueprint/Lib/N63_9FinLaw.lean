import IGBlueprint.Lib.N63_9FinAsm
import IGBlueprint.Lib.N62_5Fin
import IGBlueprint.Lib.N62_2FinEnd
import IGBlueprint.Lib.N62_2FinIdx
import IGBlueprint.Lib.N62_2FinLnd
import IGBlueprint.Lib.N63_7FinRay
import IGBlueprint.Lib.N63_7FinNrm

/-!
# Node 63.9: the almost sure steps

`posStep`: a landing with a given integer has positive probability (the second clause of 62.2, with the proved 62.1).
`lowStep`: the lowered arrival. `chordsStep`: the chords at almost every regular landing, from the conditional law of 62.5.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N63_9Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_7Fin (Slit Good nearLen)
open IGBlueprint.Lib.N63_7Fin (Twin)

theorem flow5 : flowing (dual 5) := N56_9Fin.flowing_dual narrow5.1

/-- **A landing with the integer of the event has positive probability.** -/
theorem posStep : PosStep := fun e => by
  obtain ⟨hP, hl, hc5, hr, hle⟩ := nums
  have hv := N64_3Fin.const_valid c5
  have hz := N64_3Fin.I_H
  have hw : jumpWindow (dual 5) (c5 + (e.θ + π) * chi (dual 5)) (ind e) := fun s => by
    show s.sign * (_ - (s.select (lam (dual 5) - period (dual 5)) (-lam (dual 5)) + (ind e : ℝ) * period (dual 5))) ∈
      Ioo (-period (dual 5)/2) (2*lam (dual 5) - period (dual 5)/2)
    rw [hc5, hl]
    have i1 : (ind .left : ℝ) = 2 := by show ((2:ℤ):ℝ) = 2; norm_num
    have i2 : (ind .right : ℝ) = 1 := by show ((1:ℤ):ℝ) = 1; norm_num
    cases e
    · rw [hle, i1]
      cases s
      · show (-1:ℝ) * (_ - (5 * period (dual 5) / 4 - period (dual 5) + _)) ∈ _; constructor <;> linarith
      · show (1:ℝ) * (_ - (-(5 * period (dual 5) / 4) + _)) ∈ _; constructor <;> linarith
    · rw [hr, i2]
      cases s
      · show (-1:ℝ) * (_ - (5 * period (dual 5) / 4 - period (dual 5) + _)) ∈ _; constructor <;> linarith
      · show (1:ℝ) * (_ - (-(5 * period (dual 5) / 4) + _)) ∈ _; constructor <;> linarith
  have h1 := N62_2Fin.landStep (dual 5) (e.θ + π) (StepConstant c5) Complex.I 0 1 _ (ind e) flow5 hv hz one_pos
    (by simp [StepConstant]) (fun _ _ => rfl) hw
  refine (pos_iff_ne_zero.2 h1).trans_le (measure_mono_ae ?_)
  filter_upwards [N62_1Fin.jumpStep 5 narrow5 _ hv _ hz (e.θ + π), N62_2Fin.endStep (dual 5) (e.θ + π) _ _ flow5 hv hz,
    N62_2Fin.indexStep (dual 5) (e.θ + π) _ _ flow5 hv hz] with g a1 a2 a3
  rintro ⟨x, -, hj⟩
  obtain ⟨b1, b2⟩ := a2 x hj.1
  have hm := (a1 ⟨b1, by simp [StepConstant]⟩).1
  have he := a3 _ (ind e) hm (by rw [b2]; exact hj)
  rw [he] at hm
  exact hm

/-- **The lowered arrival.** -/
theorem lowStep : LowStep := by
  have hray := fun e : Side => N63_7Fin.rayStep (dual 5) (e.θ + π) (e.θ + π) (StepConstant c5) (StepConstant (c5 - period (dual 5))) Complex.I 1
    flow5 (N64_3Fin.const_valid _) (N64_3Fin.const_valid _) N64_3Fin.I_H (fun x _ _ => by
      show c5 + _ = c5 - period (dual 5) + _ + _
      push_cast; ring)
  have hs : ∀ (e : Side) (g : HField), shift g ((e.θ + π) * chi (dual 5) - (e.θ + π) * chi (dual 5) - (1:ℤ) * period (dual 5)) =
      shift g (-period (dual 5)) := fun e g => by congr 1; push_cast; ring
  refine ⟨?_, fun e => ?_⟩
  · have h := (hray .left).1
    simp only [hs] at h
    exact h
  · filter_upwards [(hray e).2] with g h hreg
    rw [hs] at h
    obtain ⟨h1, h2⟩ := h
    have hstem : (con c5 e g).stem = (low e g).stem := h1
    refine ⟨rfl, rfl, N64_3Fin.I_H, hstem, ?_, fun x _ _ => ?_, N64_3Fin.const_valid _, N64_3Fin.const_valid _, hreg,
      N63_7Fin.hit_of hstem h2 rfl hreg⟩
    · show shift g ((e.θ + π) * chi (dual 5)) =
        shift (shift (shift g (-period (dual 5))) ((e.θ + π) * chi (dual 5))) ((1:ℤ) * period (dual 5))
      simp only [N21_2.shift_shift_window]
      congr 1; push_cast; ring
    · show c5 + (e.θ + π) * chi (dual 5) = c5 - period (dual 5) + (e.θ + π) * chi (dual 5) + (1:ℤ) * period (dual 5)
      push_cast; ring

/-- The point `-w` is missed by a curve: a measurable condition. -/
theorem meas_miss : MeasurableSet {p : ℝ × Curve | realPt (-p.1) ∉ p.2.trace} := by
  have he : {p : ℝ × Curve | realPt (-p.1) ∉ p.2.trace} =
      ⋃ q : ℚ × ℚ, (Ioo (q.1:ℝ) q.2) ×ˢ {c : Curve | c.trace ⊆ (realPt '' Icc (-(q.2:ℝ)) (-q.1))ᶜ} := by
    ext ⟨w, c⟩
    simp only [mem_ofPred_eq, mem_iUnion, mem_prod]
    constructor
    · intro h
      have hcl : IsClosed (realPt ⁻¹' c.trace) :=
        ((isCompact_Icc.image (N59_2Fin.continuous_run c)).isClosed).preimage N43_3Fin.continuous_realPt
      obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hcl.isOpen_compl (-w) h
      obtain ⟨q1, h1, h2⟩ := exists_rat_btwn (show w - ε < w by linarith)
      obtain ⟨q2, h3, h4⟩ := exists_rat_btwn (show w < w + ε by linarith)
      refine ⟨(q1, q2), ⟨h2, h3⟩, ?_⟩
      rintro y hy ⟨v, hv, rfl⟩
      refine hb (show v ∈ Metric.ball (-w) ε from ?_) hy
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hv.1, hv.2]
    · rintro ⟨q, hq, h⟩ hc
      exact h hc ⟨-w, ⟨by linarith [hq.2], by linarith [hq.1]⟩, rfl⟩
  rw [he]
  refine MeasurableSet.iUnion fun q => measurableSet_Ioo.prod ?_
  have hs : ∀ L : Set Sph, IsClosed L → MeasurableSet {c : Curve | c.trace ⊆ Lᶜ} := fun L hL => by
    have he : {c : Curve | c.trace ⊆ Lᶜ} =
        {c : Curve | ∃ z ∈ Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1, (c.run z.1, c.run z.2) ∈ L ×ˢ (univ : Set Sph)}ᶜ := by
      ext c
      simp only [mem_ofPred_eq, mem_compl_iff]
      constructor
      · rintro h ⟨z, ⟨hz, -⟩, hz', -⟩; exact h ⟨z.1, hz, rfl⟩ hz'
      · rintro h _ ⟨t, ht, rfl⟩ hL'; exact h ⟨(t, t), ⟨ht, ht⟩, hL', trivial⟩
    rw [he]
    exact (N4_5I.meas_exists (isCompact_Icc.prod isCompact_Icc) (hL.prod isClosed_univ)).compl
  exact hs _ ((isCompact_Icc.image N43_3Fin.continuous_realPt).isClosed)

end IGBlueprint.Lib.N63_9Fin
