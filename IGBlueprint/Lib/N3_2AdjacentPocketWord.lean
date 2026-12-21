import IGBlueprint.Lib.N5_3ActualPocketGraph
import IGBlueprint.Lib.N5_3CellMatchData
import IGBlueprint.Lib.N3_2Invariance

set_option autoImplicit false
noncomputable section
open Set Filter Topology

namespace IGBlueprint.Lib.N3_2
open IGBlueprint N5_3

/-- A zero physical mark is already passed on every open pocket base;
its pullback is precisely at the normalized root. -/
theorem pullThreshold_pocket_zero {p : Pocket} {c : Curve} (hp : p.ofChord c) :
    pullThreshold (pocketRadius p) 0=some 0 := by
  have hp' : ∀ r∈Ioi (0:ℝ),0<pocketRadius p r := fun r hr=>pocketRadius_pos hp hr
  have hne : ¬ ∃ r∈Ioi (0:ℝ),pocketRadius p r=0 := by
    rintro ⟨r,hr,he⟩
    exact (hp' r hr).ne' he
  rw [pullThreshold,dif_neg hne,if_pos hp']

/-- The two adjacent root weights stay at the normalized root; the
explicit branch word has a duplicated root on its exposed shore and
one mark at the holder root. -/
theorem secondPocketWord_adjacent_explicit {p : Pocket} {c : Curve} (hp : p.ofChord c)
    (k d b l r : ℝ) :
    secondPocketWord k d b (Word.adjacent l r) p =
      p.side.select ⟨[(0,d/lam k),(0,l)],[(0,b)]⟩
        ⟨[(0,b)],[(0,-(d/lam k)),(0,r)]⟩ := by
  have hz := pullThreshold_pocket_zero hp
  cases hs : p.side <;>
    simp [secondPocketWord,pocketWord,Word.more,Word.adjacent,Word.atSide,Side.select,hs,
      sortedPullMarks,pullMarks,hz,List.mergeSort]

/-- The local branch word's physical data is exactly that of a
single adjacent pair, with the two same-root weights summed. -/
theorem secondPocketWord_adjacent_cum {p : Pocket} {c : Curve} (hp : p.ofChord c)
    (k d b l r : ℝ) {t : ℝ} (ht : 0≤t) (s : Side) :
    (secondPocketWord k d b (Word.adjacent l r) p).cum s t =
      (p.side.select (Word.adjacent (l+d/lam k) b)
        (Word.adjacent b (r-d/lam k))).cum s t := by
  rw [secondPocketWord_adjacent_explicit hp,N14_1.cum_list',N14_1.cum_list']
  cases hp' : p.side <;> cases s <;> simp [hp',Side.select,Word.atSide,Word.adjacent,ht] <;> ring

end IGBlueprint.Lib.N3_2
