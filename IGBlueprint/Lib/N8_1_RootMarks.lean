import IGBlueprint.Lib.N8_1_ConnectSite
import IGBlueprint.Lib.N8_1_PassCases
import IGBlueprint.Lib.N42_1RootCode
import IGBlueprint.Lib.N8_1_MarkLimits
import IGBlueprint.Lib.N8_1_JumpOrder

/-!
# Re-rooting commutes with an increasing move of the marks (8.1, card 11).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N8_1StageAlign

open IGBlueprint IGBlueprint.Lib N8_2PassPrem N7_3Base
open InteractingSLE InteractingSLE.PiecewiseConstantBoundaryData N42_1RootCode

private theorem ofFn_cons_map {n m : ℕ} (h : m = n) (a a' r r' : ℝ) (t q : Fin n → ℝ)
    (t' q' : Fin m → ℝ) (g : ℝ × ℝ → ℝ × ℝ) (h0 : (a', r') = g (a, r))
    (ht : ∀ i : Fin n, (t' (Fin.cast h.symm i), q' (Fin.cast h.symm i)) = g (t i, q i)) :
    List.ofFn (fun i : Fin (m+1) =>
        ((Fin.cons a' t' : Fin (m+1) → ℝ) i, (Fin.cons r' q' : Fin (m+1) → ℝ) i)) =
      (List.ofFn fun i : Fin (n+1) =>
        ((Fin.cons a t : Fin (n+1) → ℝ) i, (Fin.cons r q : Fin (n+1) → ℝ) i)).map g := by
  subst h
  rw [List.ofFn_succ, List.ofFn_succ, List.map_cons, List.map_ofFn]
  simp only [Fin.cons_zero, Fin.cons_succ]
  congr 1
  exact congrArg _ (funext fun i => by simpa using ht i)

theorem root_marks {k : ℝ} {w u : Word} {f : ℝ → ℝ} (h0 : f 0 = 0)
    (he : ∀ d, u.atSide d = (w.atSide d).map (fun p => (f p.1,p.2)))
    (ho : StrictMonoOn f (↑w.breaks : Set ℝ))
    (hw : w.ordered) (hu : u.ordered) {x : ℝ} (hx : x ∈ w.breaks) (d : Side) :
    (root k u (f x)).atSide d =
      ((root k w x).atSide d).map (fun p => (f (p.1+x)-f x,p.2)) := by
  have hm : ∀ v : Word, N7_1H.stepsOf k v = ⟨v.heights k, v.breaks⟩ := fun v => by
    have h : N7_1H.marksF v = v.breaks := by
      simp [N7_1H.marksF, Word.breaks, List.map_append, List.toFinset_append]
    unfold N7_1H.stepsOf
    rw [h]
  rw [root_eq_steps hu, root_eq_steps hw, hm u, hm w]
  unfold Steps.word
  obtain ⟨hl1, hl2⟩ := mark_limits (k := k) h0 he ho hx
  cases d
  · obtain ⟨hc, hv⟩ := jump_order (k := k) h0 he ho hx (fun y a => y < a)
      (fun y hy => ho.lt_iff_lt hy hx)
    refine ofFn_cons_map hc _ _ _ _ _ _ _ _ (fun p => (f (p.1+x)-f x,p.2)) ?_ ?_
    · refine Prod.ext (by simp) ?_
      simp only [hl1]
    · intro i
      have hyA := Finset.orderEmbOfFin_mem
        ((jumpSet (w.heights k) w.breaks).filter (fun y => y < x)) rfl (Fin.rev i)
      have hyb := (Finset.mem_filter.mp (Finset.mem_filter.mp hyA).1).1
      have e : ((jumpSet (u.heights k) u.breaks).filter (fun y => y < f x)).orderEmbOfFin rfl
            (Fin.rev (Fin.cast hc.symm i)) =
          f (((jumpSet (w.heights k) w.breaks).filter (fun y => y < x)).orderEmbOfFin rfl
            (Fin.rev i)) := by
        rw [← hv (Fin.rev i), Finset.orderEmbOfFin_eq_orderEmbOfFin_iff]
        simp [Fin.val_rev, hc]
      obtain ⟨h1, h2⟩ := mark_limits (k := k) h0 he ho hyb
      refine Prod.ext ?_ ?_
      · simp only [e, sub_add_cancel]
      · simp only [e, h1, h2]
  · obtain ⟨hc, hv⟩ := jump_order (k := k) h0 he ho hx (fun y a => a < y)
      (fun y hy => ho.lt_iff_lt hx hy)
    refine ofFn_cons_map hc _ _ _ _ _ _ _ _ (fun p => (f (p.1+x)-f x,p.2)) ?_ ?_
    · refine Prod.ext (by simp) ?_
      simp only [hl2]
    · intro i
      have hyA := Finset.orderEmbOfFin_mem
        ((jumpSet (w.heights k) w.breaks).filter (fun y => x < y)) rfl i
      have hyb := (Finset.mem_filter.mp (Finset.mem_filter.mp hyA).1).1
      have e : ((jumpSet (u.heights k) u.breaks).filter (fun y => f x < y)).orderEmbOfFin rfl
            (Fin.cast hc.symm i) =
          f (((jumpSet (w.heights k) w.breaks).filter (fun y => x < y)).orderEmbOfFin rfl i) := by
        rw [← hv i, Finset.orderEmbOfFin_eq_orderEmbOfFin_iff]
        simp
      obtain ⟨h1, h2⟩ := mark_limits (k := k) h0 he ho hyb
      refine Prod.ext ?_ ?_
      · simp only [e, sub_add_cancel]
      · simp only [e, h1, h2]

end IGBlueprint.Lib.N8_1StageAlign
