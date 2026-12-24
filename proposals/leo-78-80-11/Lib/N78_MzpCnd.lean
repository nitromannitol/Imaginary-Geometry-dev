import IGBlueprint.Lib.N78_MzpEnd
import IGBlueprint.Lib.N78_MzpWld
import IGBlueprint.Lib.N78_MziEnd
import IGBlueprint.Lib.N78_MzsJon

/-!
# Node 78.1, `cx_cond`: the condition on the field for two landings of gap zero

`condF`: the seeds are on their sides, the moving line joins the boundary line, the held line lands on the wall with gap zero and does not meet the boundary line before.
**`reads_condF`**: both rays of the pockets land with gap zero ⇒ `condF`. **`back_condF`**: the converse. So the two laws agree for `condF`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Function
open scoped ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Mzp
open IGBlueprint IGBlueprint.Lib IGBlueprint.E3
open IGBlueprint.Lib.N78_Mof (Cnd stp isOpen_right)
open IGBlueprint.Lib.N78_Msm (AeGiven seed_one)
open IGBlueprint.Lib.N78_Myv (Jd joined_meas mergeJ end_meas on_meas Lnd lands_joint)
open IGBlueprint.Lib.N78_Mzi (FCond Reads reads_condH condH wallRay wall_law side_of)
open IGBlueprint.Lib.N78_Mzs (backJoin backWall)

attribute [-instance] IGBlueprint.curveTopology

/-- **The condition.** -/
def condF : FCond := fun p j n z₁ z₂ h =>
  ((onRight (graphPath p.q (movingWord p j) h) z₁ ↔ n = true) ∧ (onRight (graphPath p.q (movingWord p j) h) z₂ ↔ n = false)) ∧ condH p j n z₁ z₂ h ∧
    (stp p.q (movingWord p j) (turn p j (flag j (!n))) z₂ h).finish ∉ (graphPath p.q (movingWord p j) h).trace

theorem condF_null (p : PairParameters) (hp : p.good) (j n : Bool) (z₁ z₂ : ℂ) (hz₁ : z₁ ∈ H) (hz₂ : z₂ ∈ H) :
    NullMeasurableSet {h | condF p j n z₁ z₂ h} ((movingWord p j).field p.q) := by
  have hk : flowing p.q := ⟨hp.1.1, hp.1.2⟩
  have hGm : Measurable (graphPath p.q (movingWord p j)) := (N78_Mpk.given_chord ⟨hp.1.1, hp.1.2.le⟩ (N5_2.ready_of_legal (N78_Mpk.moving_legal hp j))).1
  have side : ∀ {z : ℂ}, z ∈ H → ∀ s : Prop, NullMeasurableSet {h | onRight (graphPath p.q (movingWord p j) h) z ↔ s} ((movingWord p j).field p.q) := fun {z} hz s => by
    have h1 : MeasurableSet {X : Curve | onRight X z ↔ s} := by
      have h2 := (isOpen_right hz).measurableSet
      by_cases h : s
      · have e : {X : Curve | onRight X z ↔ s} = {X : Curve | onRight X z} := Set.ext fun X => by simp [h]
        rwa [e]
      · have e : {X : Curve | onRight X z ↔ s} = {X : Curve | onRight X z}ᶜ := Set.ext fun X => by simp [h]
        rw [e]; exact h2.compl
    exact (hGm h1).nullMeasurableSet
  have h4 : AEMeasurable (fun h => (graphPath p.q (movingWord p j) h, seedCurve p.q (movingWord p j) z₂ (turn p j (flag j (!n))) h)) ((movingWord p j).field p.q) :=
    hGm.aemeasurable.prodMk (N78_Mpk.seed_good hk (movingWord p j) hz₂ _).2
  exact ((side hz₁ _).inter (side hz₂ _)).inter ((reads_condH.meas p hp j n z₁ z₂ hz₁ hz₂).inter (h4.nullMeasurable (on_meas end_meas).compl))

/-- A point of the wall is not on the boundary line. -/
theorem wall_off {X : Curve} {𝔭 : Pocket} (hof : 𝔭.ofChord X) {y : ℝ} (hy : y ∈ 𝔭.side.ray) : 𝔭.chart (realPt y) ∉ X.trace := fun h =>
  disjoint_left.1 hof.2.2.2.2.2.2.1 ⟨realPt y, ⟨y, hy, rfl⟩, rfl⟩ h

theorem ray_wall {n : Bool} {X : Curve} {z : ℂ} (hc : Cnd (!n) X z) (y : ℝ) : y ∈ (pocketOf X z).side.ray ↔ if (!n) = true then 0 < y else y < 0 := by
  rw [side_of hc]
  cases n
  · show 0 < Side.right.sign * y ↔ 0 < y
    simp [Side.sign]
  · show 0 < Side.left.sign * y ↔ y < 0
    simp [Side.sign]

theorem ray_bank {n : Bool} {X : Curve} {z : ℂ} (hc : Cnd n X z) (y : ℝ) : y ∈ (pocketOf X z).side.opp.ray ↔ if (!n) = true then 0 < y else y < 0 := by
  rw [side_of hc]
  cases n
  · show 0 < Side.right.sign * y ↔ 0 < y
    simp [Side.sign]
  · show 0 < Side.left.sign * y ↔ y < 0
    simp [Side.sign]

/-- **Two landings of gap zero give the condition.** -/
theorem reads_condF : Reads condF where
  meas := condF_null
  holds p hp j n z₁ z₂ hz₁ hz₂ κ hκ hν hc := by
    filter_upwards [reads_condH.holds p hp j n z₁ z₂ hz₁ hz₂ κ hκ hν hc, hc,
      endStep p hp j (!n) j (turn p j (flag j (!n))) (by unfold turn; ring) z₂ hz₂ κ hκ hν hc] with X a1 a2 a3
    filter_upwards [a1, a2.1, a3] with h b1 b2 b3 c₁ c₂ d₁ d₂ e₁ e₂
    refine ⟨?_, b1 c₁ c₂ d₁ d₂ e₁ e₂, ?_⟩
    · rw [b2]; exact ⟨d₁.2, by rw [d₂.2]; cases n <;> simp⟩
    · obtain ⟨q, -, q2, q3⟩ := b3 c₂ d₂
      obtain ⟨y, y1, y2, -⟩ := e₂
      rw [q2, b2, (q3 y).2 y2]
      exact wall_off c₂ ((ray_wall d₂ y).2 y1)

/-- The end of a line which joins the boundary line is in the half plane. -/
theorem joined_half {X L : Curve} (hX : X.Simple) (hJ : N78_Myu.Joined X L) (h0 : L.run 0 ∈ half) (ho : L.openTrace ⊆ half) : (L.through X.trace).finish ∈ half := by
  obtain ⟨t, t', t0, t1, t2, hp⟩ := hJ
  obtain ⟨e1, e2⟩ := N78_Myu.ends_joined hp
  have hf : (L.through X.trace).finish = L.run (L.firstTime X.trace) := N47_3Fin.run_part_one _ _ _
  have hm := N78_Myu.first_mem L X.trace
  rw [hf]
  rcases eq_or_lt_of_le hm.1 with h | h
  · rw [← h]; exact h0
  rcases eq_or_lt_of_le hm.2 with h' | h'
  · have : t = t' := hX ⟨t0.le, t1.le.trans t2⟩ ⟨t0.le.trans t1.le, t2⟩ (by rw [← e1, ← e2, h'])
    exact absurd this t1.ne
  · exact ho ⟨_, ⟨h, h'⟩, rfl⟩

/-- **The condition gives the two landings of gap zero.** -/
theorem back_condF : Back condF (fun n => Lnd (!n)) (fun n => Lnd (!n)) where
  meas := condF_null
  sides p j n z₁ z₂ h hh := hh.1
  holds p hp j n z₁ z₂ hz₁ hz₂ κ hκ hν hc := by
    have hk : flowing p.q := ⟨hp.1.1, hp.1.2⟩
    have hG₁ := (N78_Mpk.seed_good hk (movingWord p j) hz₁ 0).1
    have hG₂ := (N78_Mpk.seed_good hk (movingWord p j) hz₂ (turn p j (flag j (!n)))).1
    have hW := N62_2Fin.ae_wlk (θ := 0) hk (N7_1H.stepsOf_valid p.q (movingWord p j)) hz₁
    rw [N78_Mom.law_eq] at hW
    rw [hν] at hG₁ hG₂ hW
    filter_upwards [hc, backJoin p hp j n z₁ hz₁ κ hκ hν hc, backWall p hp j (!n) (turn p j (flag j (!n))) z₂ hz₂ κ hκ hν hc,
      endStep p hp j n (!j) 0 (by rw [add_zero]) z₁ hz₁ κ hκ hν hc, endStep p hp j (!n) j (turn p j (flag j (!n))) (by unfold turn; ring) z₂ hz₂ κ hκ hν hc,
      Measure.ae_ae_of_ae_comp hG₁, Measure.ae_ae_of_ae_comp hG₂, Measure.ae_ae_of_ae_comp hW] with X a1 a2 a3 a4 a5 a6 a7 a8
    by_cases hC : ((pocketOf X z₁).ofChord X ∧ (pocketOf X z₂).ofChord X) ∧ Cnd n X z₁ ∧ Cnd (!n) X z₂
    swap
    · exact ae_of_all _ fun h c₁ c₂ d₁ d₂ => absurd ⟨⟨c₁, c₂⟩, d₁, d₂⟩ hC
    obtain ⟨⟨o₁, o₂⟩, k₁, k₂⟩ := hC
    obtain ⟨w1, w2, w3, -⟩ := wall_law hp (c' := !j) (θ := 0) (by rw [add_zero]) hz₁ a1.2 a6 k₁ o₁
    obtain ⟨v1, v2, v3, -⟩ := wall_law hp (c' := j) (θ := turn p j (flag j (!n))) (by unfold turn; ring) hz₂ a1.2 a7 k₂ o₂
    have g1 := lands_joint hp (flag j n) (!j) (!n) (seed_one k₁.1)
    have g2 := lands_joint hp (flag j (!n)) j (!n) (seed_one k₂.1)
    rw [← w3] at g1
    rw [← v3] at g2
    filter_upwards [a1.1, a2, a3, a4, a5, ae_of_ae_map (w2.comp w1).aemeasurable g1, ae_of_ae_map (v2.comp v1).aemeasurable g2, a8] with h b1 b2 b3 b4 b5 b6 b7 b8
    intro c₁ c₂ d₁ d₂ hF
    obtain ⟨-, ⟨f1, f2⟩, f3⟩ := hF
    rw [b1] at f1 f3
    refine ⟨b6.1 ?_, b7.1 ?_⟩
    · obtain ⟨q, q1, q2, q3⟩ := b4 c₁ d₁
      obtain ⟨q', W⟩ := b8
      have hs := N78_Mpk.seedCurve_eq (k := p.q) (w := movingWord p j) (θ := 0) hz₁
      have h9 : (stp p.q (movingWord p j) 0 z₁ h).finish ∈ half := by
        unfold stp
        rw [b1]
        refine joined_half f1.1 f1.2 ?_ ?_
        · rw [hs]
          show (halfPath _ _ _ _ _).start ∈ half
          rw [W.start]; exact ⟨z₁, hz₁, rfl⟩
        · rw [hs]; exact W.open_sub
      rw [q2] at h9
      obtain ⟨y, y1, y2⟩ := end_bank c₁ q1 h9
      have y3 := (ray_bank d₁ y).1 y1
      have y4 := (q3 y).1 y2
      exact ⟨y, y3, y4, b2 c₁ d₁.1 d₁.2 f1 y y3 y4⟩
    · obtain ⟨q, q1, q2, q3⟩ := b5 c₂ d₂
      rw [q2] at f3
      obtain ⟨y, y1, y2⟩ := end_wall c₂ q1 f3
      have y3 := (ray_wall d₂ y).1 y1
      have y4 := (q3 y).1 y2
      exact ⟨y, y3, y4, b3 c₂ d₂.1 d₂.2 f2 y y3 y4⟩

end IGBlueprint.Lib.N78_Mzp
