import IGBlueprint.Lib.N29_4LocalDriven
import IGBlueprint.Lib.N29_4ActualClockModel
import InteractingSLE.Spec.Sec2.T26PvLevy

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Complex Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N29_4
open IGBlueprint InteractingSLE InteractingSLE.Ito InteractingSLE.MartChar
open InteractingSLE.Sec7.PocketTraversal InteractingSLE.MartChar.RealFlow

/-- Include the side support end at index zero, with the source word
retained in its original order after that index. -/
def augX (w : Word) (s : Side) : Fin ((w.atSide s).length+1) → ℝ :=
  Fin.cases 0 (fun i => ((w.atSide s).get i).1)

def augRho (w : Word) (s : Side) (e : ℝ) : Fin ((w.atSide s).length+1) → ℝ :=
  Fin.cases (s.sign*e) (fun i => ((w.atSide s).get i).2)

theorem augX_side {w : Word} (hw : w.legal) (s : Side) (i : Fin ((w.atSide s).length+1)) :
    0 ≤ s.sign*augX w s i := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [augX]
  · rw [augX,Fin.cases_succ]
    cases s
    · simpa [augX,Fin.cases_succ,Word.atSide,Side.select,Side.sign,Word.xL] using hw.1.2.1 j
    · simpa [augX,Fin.cases_succ,Word.atSide,Side.select,Side.sign,Word.xR] using hw.1.2.2.2 j

theorem moment_augmented {a : HalfPath} (w : Word) (s : Side) (e : ℝ) (t : ℝ≥0)
    (hB : 0 ≤ a.extent s t) :
    (∑ i : Fin ((w.atSide s).length+1), augRho w s e i*a.mark s (augX w s i) t) =
      moment a w s t+s.sign*e*a.edge s t := by
  rw [Fin.sum_univ_succ]
  simp only [augRho,augX,Fin.cases_zero,Fin.cases_succ,moment]
  have hm0 : a.mark s 0 t = a.edge s t := by unfold HalfPath.mark; simp [hB]
  rw [hm0]; ring

theorem moment_augmented_initial {w : Word} (s : Side) (e : ℝ) :
    (∑ i : Fin ((w.atSide s).length+1), augRho w s e i*augX w s i) =
      ∑ i : Fin (w.atSide s).length, ((w.atSide s).get i).2*((w.atSide s).get i).1 := by
  rw [Fin.sum_univ_succ]
  simp [augRho,augX]

/-- The sampled martingale part in the actual normalized Laurent read is
the martingale part of the geometric capacity driver with its two
support-end weights. -/
theorem sampled_force_martProc {a : HalfPath} (ha : a.valid) {w : Word} (hw : w.legal)
    {V c : ℝ≥0 → ℝ} (hd : a.driven V) (hc : ContinuousOn c (range a.cap)) (hVc : V = c ∘ a.cap)
    (T : ℝ≥0) {W : ℝ≥0 → ℝ} (hW : Continuous W) (hW0 : W 0 = 0)
    (hWc : ∀ u, W u = c (min u (a.cap T))) (e : ℝ) {t : ℝ≥0} (ht : t ≤ T) :
    martProc (jointρ (augRho w .left e) (augRho w .right e)) (fun t (_ : Unit) => W t)
      (jointV (geomLW (fun t (_ : Unit) => W t) (fun _ => augX w .left))
        (geomRW (fun t (_ : Unit) => W t) (fun _ => augX w .right))) (a.cap t) () =
      readA a w t (V t) e-initialA w := by
  let W' := fun t (_ : Unit) => W t
  have hWv : W (a.cap t) = V t := by
    rw [hWc,hVc]; simp [min_eq_left ((n29_3 a ha).2.2.2.1 ht)]
  have hl (i : Fin ((w.atSide .left).length+1)) : geomLW W' (fun _ => augX w .left) i (a.cap t) () =
      a.mark .left (augX w .left i) t := by
    have h := clamped_mark_read ha hd hc hVc T ht hW hW0 hWc .left (augX w .left i) (augX_side hw .left i)
    simp [Side.sign] at h
    change -rightImg (fun u : ℝ => -W u.toNNReal) (-augX w .left i) (a.cap t) = _
    simpa using congrArg Neg.neg h.symm
  have hr (i : Fin ((w.atSide .right).length+1)) : geomRW W' (fun _ => augX w .right) i (a.cap t) () =
      a.mark .right (augX w .right i) t := by
    have h := clamped_mark_read ha hd hc hVc T ht hW hW0 hWc .right (augX w .right i) (augX_side hw .right i)
    change rightImg (fun u : ℝ => W u.toNNReal) (augX w .right i) (a.cap t) = _
    simpa [Side.sign] using h.symm
  have hL0 (i : Fin ((w.atSide .left).length+1)) : geomLW W' (fun _ => augX w .left) i 0 () = augX w .left i :=
    geomLW_zero (fun _ => hW) (fun _ => hW0) (by simpa [Side.sign] using augX_side hw .left i)
  have hR0 (i : Fin ((w.atSide .right).length+1)) : geomRW W' (fun _ => augX w .right) i 0 () = augX w .right i :=
    geomRW_zero (fun _ => hW) (fun _ => hW0) (by simpa [Side.sign] using augX_side hw .right i)
  unfold martProc martValue
  change W (a.cap t)-W 0 + 1/2*(∑ j : Fin ((w.atSide .left).length+1) ⊕ Fin ((w.atSide .right).length+1), _) = _
  rw [Fintype.sum_sum_type]
  simp only [jointρ,jointV,Sum.elim_inl,Sum.elim_inr]
  change W (a.cap t)-W 0 + 1/2 *
    ((∑ i, augRho w .left e i*(geomLW W' (fun _ => augX w .left) i (a.cap t) ()-
      geomLW W' (fun _ => augX w .left) i 0 ())) +
     ∑ j, augRho w .right e j*(geomRW W' (fun _ => augX w .right) j (a.cap t) ()-
      geomRW W' (fun _ => augX w .right) j 0 ())) = _
  simp_rw [hl,hr,hL0,hR0,mul_sub,Finset.sum_sub_distrib]
  rw [moment_augmented w .left e t (N29_3M.extent_nonneg ha.1 ha.2.1 (by simp [Side.sign]) t),
    moment_augmented w .right e t (N29_3M.extent_nonneg ha.1 ha.2.1 (by simp [Side.sign]) t),
    moment_augmented_initial (w := w) .left e,moment_augmented_initial (w := w) .right e,hWv,hW0]
  unfold readA initialA
  simp only [Side.sign]
  ring

end IGBlueprint.Lib.N29_4
