import IGBlueprint.Lib.N25_6TerminalCorridorGeometry
import IGBlueprint.Lib.N25_6OpeningSign
import IGBlueprint.Lib.N5_4ReferenceHeights
import IGBlueprint.Lib.N29_2Opening

set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex
open scoped Real
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib InteractingSLE QuantumZipper

/-- The actual reciprocal one-mark opening has ordinary launch heights
on a genuine real interval, using its explicit strict-side geometry. -/
theorem separated_opening_unforced {w v ρ : ℝ} {z : ℂ} {R x : ℝ}
    (hv : (PlaneTurn.before w v ρ z R x).valid)
    (hgap : (PlaneTurn.before w v ρ z R x).a.gap (0:Fin 1)∈Ioo 0 fullTurn) :
    let o:=PlaneTurn.before w v ρ z R x
    o.word.ready∧(∀ s,o.word.cum s 0=0)∧
      ∀ k:ℝ,∃ ε>0,∀ t∈Ioo (-ε) ε,t≠0→
        t∉o.word.marks∧o.word.heights k t=if t<0 then -lam k else lam k := by
  intro o
  let i₀ : o.a.Idx := (0:Fin 1)
  obtain ⟨hR,hL,hne⟩:=reciprocal_location_sign hv hgap
  have hword : o.word = ⟨(if o.pivot < o.a.gap i₀ then [(o.location i₀,ρ)] else []),
      (if o.a.gap i₀ < o.pivot then [(o.location i₀,ρ)] else [])⟩ := by
    have hlist : List.ofFn (fun i : o.a.Idx => i) = [i₀] := by
      change List.ofFn (fun i : Fin 1 => i) = [(0:Fin 1)]
      simp [List.ofFn_succ]
    unfold Opening.word
    change Word.mk ((List.ofFn (fun i : o.a.Idx => i)).reverse.filter _ |>.map _)
      ((List.ofFn (fun i : o.a.Idx => i)).filter _ |>.map _) = _
    rw [hlist,List.reverse_singleton]
    have hρ : o.a.ρ i₀=ρ:=rfl
    have singleton_filter (P:o.a.Idx→Bool) :
        [i₀].filter P=if P i₀ then [i₀] else [] := by
      rw [List.filter_cons]
      simp
    rw [singleton_filter,singleton_filter]
    simp only [decide_eq_true_eq]
    split_ifs <;> simp [hρ]
  have hloc : o.location i₀≠0 := by
    rcases lt_or_gt_of_ne hne with h|h
    · exact (hR h).ne'
    · exact (hL h).ne
  have hw : o.word.ordered := by
    rcases lt_or_gt_of_ne hne with h|h
    · rw [hword,if_neg (not_lt_of_ge h.le),if_pos h]
      exact N2_4.ordered_one (hR h).le
    · rw [hword,if_pos h,if_neg (not_lt_of_ge h.le)]
      have hx : ∀ i, (⟨[(o.location i₀,ρ)],[]⟩:Word).xL i=o.location i₀ := by
        intro i
        have he : i=⟨0,by simp⟩ := Fin.ext (by simpa using i.2)
        subst i
        rfl
      exact ⟨fun i j _=>by rw [hx,hx],fun i=>by rw [hx];exact (hL h).le,
        fun i=>i.elim0,fun i=>i.elim0⟩
  obtain ⟨hready,hcum⟩:=N4_6.ready_of_away hw (fun s q hq=>by
    cases s
    · change q∈o.word.left at hq
      unfold Opening.word at hq
      obtain ⟨i,hi,rfl⟩:=List.mem_map.1 hq
      have he : i=i₀:=by
        change (show Fin 1 from i)=(show Fin 1 from i₀)
        exact Subsingleton.elim _ _
      rw [he]
      exact hloc
    · change q∈o.word.right at hq
      unfold Opening.word at hq
      obtain ⟨i,hi,rfl⟩:=List.mem_map.1 hq
      have he : i=i₀:=by
        change (show Fin 1 from i)=(show Fin 1 from i₀)
        exact Subsingleton.elim _ _
      rw [he]
      exact hloc)
  exact ⟨hready,hcum,fun k=>N5_4.unforced_heights_near_zero hw hcum k⟩

end IGBlueprint.Lib.N25_6
