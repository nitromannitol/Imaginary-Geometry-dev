import IGBlueprint.S04Path
import IGBlueprint.Lib.N15_1Early
import IGBlueprint.S02Path
import IGBlueprint.Lib.N14_1Cum
import IGBlueprint.Lib.N15_1Simple
import IGBlueprint.Lib.N5_2PocketTotals
import IGBlueprint.Lib.N15_3Ins

/-! A terminal genuine probe outside all earlier force vertices is
strictly overshot on an infinite flowing stage, with no legality
assumption on earlier separated cumulatives. -/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped Classical NNReal ENNReal

namespace IGBlueprint.Lib.N62_4

/-- The inserted extreme passive probe keeps all cumulative readings. -/
abbrev addRight (w : Word) (x : ℝ) : Word := N15_3.insR w w.right.length x

theorem addRight_cum (w : Word) (x : ℝ) (s : Side) (r : ℝ) :
    (addRight w x).cum s r=w.cum s r := N15_3.cum_insR w le_rfl x s r

theorem addRight_ordered {w : Word} (hw : w.ordered) {x : ℝ} (hx : 0<x)
    (hfar : ∀ q∈w.right,q.1≤x) : (addRight w x).ordered := by
  apply N15_3.ordered_insR hw le_rfl hx.le
  · intro i _
    exact hfar _ (List.get_mem _ i)
  · intro i hi
    exact (not_le_of_gt i.2 hi).elim

theorem addRight_ready {w : Word} (hw : w.ready) {x : ℝ} (hx : 0<x)
    (hfar : ∀ q∈w.right,q.1≤x) : (addRight w x).ready := by
  have ho := addRight_ordered hw.1 hx hfar
  refine ⟨ho,fun h=>hw.2 ?_⟩
  rw [N15_1.threshold_iff_cum] at h ⊢
  simpa only [addRight_cum] using h

theorem addRight_extreme {w : Word} {x : ℝ} (hfar : ∀ q∈w.right,q.1≤x) :
    IsGreatest ((addRight w x).sites .right) x := by
  refine ⟨⟨0,?_⟩,?_⟩
  · change (x,0)∈w.right.insertIdx w.right.length (x,0)
    rw [List.mem_insertIdx le_rfl]
    exact Or.inl rfl
  · rintro y ⟨b,hb⟩
    change (y,b)∈w.right.insertIdx w.right.length (x,0) at hb
    rcases List.eq_or_mem_of_mem_insertIdx hb with he|h
    · exact le_of_eq (congrArg Prod.fst he)
    · exact hfar _ h

theorem addRight_total (w : Word) (x : ℝ) (s : Side) :
    (addRight w x).total s=w.total s := by
  obtain ⟨r,h₁,h₂⟩ := ((N5_2.eventually_cum_total (addRight w x) s).and
    (N5_2.eventually_cum_total w s)).exists
  exact h₁.symm.trans ((addRight_cum w x s r).trans h₂)

/-- At a marked extreme even a nonlegal ready word has an actual new
record beyond the probe on the infinite-life event. -/
theorem ae_right_overshoot {k : ℝ} (hk : flowing k) {w : Word} (hw : w.ready)
    {x : ℝ} (hx : IsGreatest (w.sites .right) x) (hxp : 0<x)
    (hR : w.total .right<avoid k) (hL : -2<w.total .left)
    (hc : crit k<w.cum .right |x|) :
    ∀ᵐ a ∂stageLaw k w,a.life=⊤ → ∃ t : ℝ≥0,
        a.toDrive.swallows x t ∧ NewRecord a .right t ∧ x<(a.η t).re := by
  have ho : ordinary k := ⟨hk.1,hk.2.le⟩
  have hxray : x∈Side.right.ray := by simpa [Side.ray,Side.sign] using hxp
  filter_upwards [n2_6 k w hk.1 hw hR hL x hx,n2_8 k w ho hw,
    n4_4 k w .right x ho hw hx.1 hxray hc] with a hsw hs hpol htop
  rcases hsw with hzero|⟨t,ht⟩|hfin
  · exact (hxp.ne' hzero).elim
  · obtain ⟨hrec,habs⟩ := hs.2.2 .right x hxray t ht
    have hpos : 0<(a.η t).re := by simpa [Side.ray,Side.sign] using hrec.2.1
    have hle : x≤(a.η t).re := by simpa [abs_of_pos hxp,abs_of_pos hpos] using habs
    refine ⟨t,ht,hrec,lt_of_le_of_ne hle ?_⟩
    intro he
    exact hpol t ht (Complex.ext (by simpa using he.symm) (by simpa using hrec.1))
  · exact (hfin.1.ne htop).elim

end IGBlueprint.Lib.N62_4

#print axioms IGBlueprint.Lib.N62_4.addRight_cum
#print axioms IGBlueprint.Lib.N62_4.addRight_ready
#print axioms IGBlueprint.Lib.N62_4.addRight_extreme
#print axioms IGBlueprint.Lib.N62_4.addRight_total
#print axioms IGBlueprint.Lib.N62_4.ae_right_overshoot
