import IGBlueprint.Lib.N8_1_PassCases
import IGBlueprint.Lib.N8_1_EndCoordinates
import IGBlueprint.Lib.N8_1_TravelSub
import IGBlueprint.Lib.N7_3ActiveStep

/-! 8.4: moving words whose coinciding marks may separate on the side which is not walked. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N8_1StageAlign
open IGBlueprint IGBlueprint.Lib N7_3Base N7_3Geometry N8_2PassPrem
open InteractingSLE LQGMetric N42_1RecordOperations N8_2CodeCont

/-- `PassMoving`, except that coinciding marks stay together only on the walked side `s`. -/
def SideMoving (s : Side) (w : Word) (v : ℕ → Word) : Prop :=
  (∀ n d, ((v n).atSide d).map Prod.snd = (w.atSide d).map Prod.snd) ∧
  (∀ n d i, pos w d i = 0 ↔ pos (v n) d i = 0) ∧
  (∀ d i, Tendsto (fun n => pos (v n) d i) atTop (𝓝 (pos w d i))) ∧
  ∀ i j, pos w s i ≠ 0 → pos w s i = pos w s j → ∀ n, pos (v n) s i = pos (v n) s j

theorem side_of_pass {s : Side} {w : Word} {v : ℕ → Word} (h : PassMoving w v) :
    SideMoving s w v :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2 s⟩

theorem side_length {s : Side} {w : Word} {v : ℕ → Word} (hv : SideMoving s w v) (n : ℕ)
    (r : Side) : ((v n).atSide r).length = (w.atSide r).length := by
  simpa using congrArg List.length (hv.1 n r)

/-- Readiness, emptiness of the walked side, and the hypotheses of 8.1 for one stage. -/
theorem side_pass_cases {k : ℝ} (hk : ordinary k) {s : Side} {w : Word} {v : ℕ → Word}
    (hw : PassWordOK k s w) (hv : ∀ n, PassWordOK k s (v n)) (hm : SideMoving s w v) :
    (∀ n, (v n).ready ↔ w.ready) ∧
    (∀ n, (v n).sites s ∩ s.ray = ∅ ↔ w.sites s ∩ s.ray = ∅) ∧
    (w.ready → Moving w v ∧ AllowedSplits k w v) := by
  have hz : ∀ (n : ℕ) (d : Side) (i : ℕ) (hi : i < (w.atSide d).length)
      (hi' : i < ((v n).atSide d).length),
      ((((v n).atSide d)[i]).1 = 0 ↔ (((w.atSide d)[i]).1 = 0)) ∧
        (((v n).atSide d)[i]).2 = ((w.atSide d)[i]).2 := by
    intro n d i hi hi'
    constructor
    · have h := hm.2.1 n d i
      have e1 : pos w d i = ((w.atSide d)[i]).1 := by
        unfold pos; rw [List.getD_eq_getElem _ _ hi]
      have e2 : pos (v n) d i = (((v n).atSide d)[i]).1 := by
        unfold pos; rw [List.getD_eq_getElem _ _ hi']
      rw [e1, e2] at h
      exact h.symm
    · have := congrArg (fun l => l[i]?) (hm.1 n d)
      simpa [List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi']
        using this
  have hcum : ∀ n d, (v n).cum d 0 = w.cum d 0 := by
    intro n d
    rw [N61_1.cum_eq, N61_1.cum_eq]
    refine congrArg List.sum (List.ext_getElem (by simp [side_length hm]) fun i h1 h2 => ?_)
    simp only [List.length_map] at h1 h2
    have h := hz n d i h2 h1
    simp only [List.getElem_map, abs_nonpos_iff, h.1, h.2]
  have hready : ∀ u : Word, u.ordered →
      (u.ready ↔ -2 < u.cum .left 0 ∧ -2 < u.cum .right 0) := by
    intro u hu
    simp only [Word.ready, ForceWord.ThresholdCondition, not_or, not_le]
    rw [N61_1.sum_filter_left, N61_1.sum_filter_right]
    exact and_iff_right hu
  have hr : ∀ n, (v n).ready ↔ w.ready := by
    intro n
    rw [hready _ (hv n).1, hready _ hw.1, hcum, hcum]
  have hray : ∀ u : Word, u.ordered → (u.sites s ∩ s.ray = ∅ ↔ ∀ p ∈ u.atSide s, p.1 = 0) := by
    intro u hu
    rw [eq_empty_iff_forall_notMem]
    constructor
    · intro h p hp
      by_contra h0
      refine h p.1 ⟨⟨p.2, hp⟩, ?_⟩
      have h1 := (N61_1.entry_props hu hp).2
      have h2 : s.sign * p.1 ≠ 0 := mul_ne_zero (by cases s <;> norm_num [Side.sign]) h0
      exact lt_of_le_of_ne h1 h2.symm
    · rintro h x ⟨⟨b, hb⟩, hx⟩
      have h0 : x = 0 := h _ hb
      simp [Side.ray, h0] at hx
  have hemp : ∀ n, (v n).sites s ∩ s.ray = ∅ ↔ w.sites s ∩ s.ray = ∅ := by
    intro n
    rw [hray _ (hv n).1, hray _ hw.1]
    constructor
    · intro h p hp
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
      have hi' : i < ((v n).atSide s).length := by rw [side_length hm]; exact hi
      exact (hz n s i hi hi').1.mp (h _ (List.getElem_mem hi'))
    · intro h p hp
      obtain ⟨i, hi', rfl⟩ := List.getElem_of_mem hp
      have hi : i < (w.atSide s).length := by rw [← side_length hm n]; exact hi'
      exact (hz n s i hi hi').1.mpr (h _ (List.getElem_mem hi))
  refine ⟨hr, hemp, fun hw' => ⟨⟨hw', fun n => (hr n).mpr hw', hm.1, hm.2.1, hm.2.2.1⟩, ?_⟩⟩
  intro x hx
  obtain ⟨hx0, d, i, j, hi, hj, n, hne⟩ := hx
  have h0 : pos w d i ≠ 0 := by
    rw [show pos w d i = x from hi]; exact hx0
  have hd : d = s.opp := by
    by_cases hds : d = s
    · subst hds
      exact absurd (hm.2.2.2 i j h0 (hi.trans hj.symm) n) hne
    · cases d <;> cases s <;> first
        | exact absurd rfl hds
        | rfl
  subst hd
  have hpos : 0 < s.opp.sign * x := by
    refine lt_of_le_of_ne ?_
      (mul_ne_zero (by cases s <;> norm_num [Side.sign, Side.opp]) hx0).symm
    have h := sign_position_nonneg hw.1 s.opp i
    rwa [show position w s.opp i = x from hi] at h
  filter_upwards [N7_3ActiveStep.ae_disjoint_opp_ray_of_passWordOK hk hw hw'] with c hc
  intro hmem
  exact Set.disjoint_left.1 hc hmem ⟨x, hpos, rfl⟩

/-- `Travels` with the weaker moving relation. -/
structure SideTravels (k : ℝ) (s : Side) (p : CodedCursor) (q : ℕ → CodedCursor) : Prop where
  live : p.2.2.1 = false
  lives : ∀ n, (q n).2.2.1 = false
  tip : AtTip p
  tips : ∀ n, AtTip (q n)
  good : PassWordOK k s p.2.1
  goods : ∀ n, PassWordOK k s (q n).2.1
  moving : SideMoving s p.2.1 (fun n => (q n).2.1)
  charts : Tendsto (fun n => (q n).1) atTop (𝓝 p.1)
  pasts : Tendsto (fun n => (q n).2.2.2) atTop (𝓝 p.2.2.2)

theorem side_travelSub {k : ℝ} {s : Side} {p : CodedCursor} {q : ℕ → CodedCursor}
    (h : SideTravels k s p q) {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) :
    SideTravels k s p (fun n => q (m n)) := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := h
  refine ⟨h1,fun n => h2 _,h3,fun n => h4 _,h5,fun n => h6 _,?_,h8.comp hm,h9.comp hm⟩
  obtain ⟨a,b,c,d⟩ := h7
  exact ⟨fun n s => a _ s,fun n s i => b _ s i,fun s i => (c s i).comp hm,
    fun i j h0 he n => d i j h0 he _⟩

end IGBlueprint.Lib.N8_1StageAlign
