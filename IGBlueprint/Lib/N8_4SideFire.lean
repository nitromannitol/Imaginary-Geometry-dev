import IGBlueprint.Lib.N8_1_FirePieces
import IGBlueprint.Lib.N8_1_FireTravel
import IGBlueprint.Lib.N8_1_FiniteTravel
import IGBlueprint.Lib.N8_1_PieceLimit
import IGBlueprint.Lib.N8_4SideEnd

/-! 8.4: one aligned fire keeps `SideTravels` (copies of 8.1 lemmas). -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N8_1StageAlign
open IGBlueprint IGBlueprint.Lib N7_3Base N7_3Geometry N8_2PassPrem
open InteractingSLE LQGMetric N42_1RecordOperations N8_2CodeCont
open InteractingSLE.MartChar.RealFlow

attribute [local irreducible] foldChart in
theorem side_PieceLimit {k : ℝ} {s : Side} {p : CodedCursor} {q : ℕ → CodedCursor}
    (h : SideTravels k s p q)
    {a : Curve} {b : ℕ → Curve} (ht : Tendsto b atTop (𝓝 a))
    (ha : a.trace ⊆ closure half) (hb : ∀ n, (b n).trace ⊆ closure half)
    (h0 : a.start = pt 0) (h1 : ∀ n, (b n).start = pt 0) :
    Tendsto (fun n => (q n).2.2.2.join (mapCurve (q n).1 (b n))) atTop
      (𝓝 (p.2.2.2.join (mapCurve p.1 a))) := by
  have e : ∀ n, mapCurve (q n).1 (b n) = (b n).map (foldChart (q n).1) :=
    fun n => mapCurve_eq_foldChart _ (hb n)
  simp only [e]
  rw [mapCurve_eq_foldChart _ ha]
  have hm := (N8_2FoldRead.continuous_foldRead.tendsto (p.1,a)).comp (h.charts.prodMk_nhds ht)
  have j : p.2.2.2.finish = (a.map (foldChart p.1)).start := by
    rw [(N7_3OnePass.map_ends (continuous_foldChart p.1).continuousOn ha).1, h0]
    exact h.tip
  have jn : ∀ n, (q n).2.2.2.finish = ((b n).map (foldChart (q n).1)).start := by
    intro n
    rw [(N7_3OnePass.map_ends (continuous_foldChart _).continuousOn (hb n)).1, h1]
    exact h.tips n
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.1 hm ε hε, Metric.tendsto_nhds.1 h.pasts ε hε] with n h2 h3
  exact lt_of_le_of_lt (CurveMeas.dist_join_le (jn n) j) (max_lt h3 h2)

theorem side_FirePieces {k : ℝ} {s : Side} {p : CodedCursor} {q : ℕ → CodedCursor}
    (h : SideTravels k s p q)
    {a : Stage} {b : ℕ → Stage} (ha : FireOK k s p.2.1 a) (hb : ∀ n, FireOK k s (q n).2.1 (b n))
    {ε : ℕ → ℝ} (he : Tendsto ε atTop (𝓝 0))
    (hm : ∀ n, AlignAt p.2.1 (q n).2.1 (ε n) a (b n)) :
    Tendsto (fun n => (afterFire (q n) (b n)).2.2.2) atTop (𝓝 (afterFire p a).2.2.2) ∧
    ((afterFire p a).2.2.1 = true ↔ a.life = ⊤) ∧
    (∀ n, (afterFire (q n) (b n)).2.2.1 = true ↔ a.life = ⊤) := by
  obtain ⟨d, -, -, htop, hpath⟩ := ScaleSequence ha hb he hm
  have hpiece : ∀ (p : CodedCursor) (a : Stage), a.generated →
      (afterFire p a).2.2.2 = p.2.2.2.join (mapCurve p.1 a.path) := by
    intro p a hg
    rw [PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated hg)]
    unfold afterFire
    split_ifs <;> rfl
  have hdone : ∀ (p : CodedCursor) (a : Stage), (afterFire p a).2.2.1 = true ↔ a.life = ⊤ := by
    intro p a
    unfold afterFire
    split_ifs with h
    · exact iff_of_true rfl h
    · exact iff_of_false (by simp) h
  have h0 : ∀ a : Stage, a.generated → a.path.start = pt 0 := by
    intro a hg
    rw [N4_3Start.path_start hg]
    simp [realPt]
  refine ⟨?_, hdone p a, fun n => (hdone (q n) (b n)).trans (htop n)⟩
  have := side_PieceLimit h hpath (path_in_closure_half ha.1)
    (fun n => path_in_closure_half (hb n).1) (h0 a ha.1) (fun n => h0 (b n) (hb n).1)
  rw [hpiece p a ha.1]
  simp only [fun n => hpiece (q n) (b n) (hb n).1]
  exact this

theorem side_FireTravel {k : ℝ} {s : Side} {p : CodedCursor} {q : ℕ → CodedCursor}
    (h : SideTravels k s p q)
    {a : Stage} {b : ℕ → Stage} (ha : FireOK k s p.2.1 a) (hb : ∀ n, FireOK k s (q n).2.1 (b n))
    {ε : ℕ → ℝ} (he : Tendsto ε atTop (𝓝 0))
    (hm : ∀ n, AlignAt p.2.1 (q n).2.1 (ε n) a (b n)) (ht : a.life ≠ ⊤)
    (hw : SideMoving s (a.reword p.2.1 a.life.toNNReal)
      (fun n => (b n).reword (q n).2.1 (b n).life.toNNReal)) :
    SideTravels k s (afterFire p a) (fun n => afterFire (q n) (b n)) := by
  have hpast := (side_FirePieces h ha hb he hm).1
  obtain ⟨d, -, -, htop, -⟩ := ScaleSequence ha hb he hm
  have htb : ∀ n, (b n).life ≠ ⊤ := fun n h => ht ((htop n).1 h)
  have single : ∀ (p : CodedCursor) (a : Stage), FireOK k s p.2.1 a → a.life ≠ ⊤ →
      afterFire p a = (compCode (p.1, zCode a), a.reword p.2.1 a.life.toNNReal, false,
        p.2.2.2.join (mapCurve p.1 a.path)) := by
    intro p a ha ht
    obtain ⟨hg, -, -, -, -, -, -, -, hfr⟩ := ha
    unfold afterFire
    rw [if_neg ht, N42_1WordReads.rewordC_eq hfr,
      ← PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated hg)]
    rfl
  have good : ∀ (w : Word) (a : Stage), FireOK k s w a → a.life ≠ ⊤ →
      PassWordOK k s (a.reword w a.life.toNNReal) := by
    intro w a ha ht
    exact (ha.2.2.2.2.2.2.1 _ (ENNReal.coe_toNNReal ht)).1
  have tip : ∀ (p : CodedCursor), AtTip p → ∀ (w : Word) (a : Stage) (w' : Word),
      FireOK k s w a → a.life ≠ ⊤ →
      AtTip (compCode (p.1, zCode a), w', false, p.2.2.2.join (mapCurve p.1 a.path)) := by
    intro p hp w a w' ha ht
    have hz := ZCodeTip ha ht
    have h0 : a.path.start = pt 0 := by
      rw [N4_3Start.path_start ha.1]
      simp [realPt]
    exact AttachTip hp (path_in_closure_half ha.1) h0 hz.2.1 hz.2.2.1 w'
  have e0 := single p a ha ht
  have en := fun n => single (q n) (b n) (hb n) (htb n)
  rw [e0] at hpast ⊢
  simp only [en] at hpast ⊢
  exact ⟨rfl, fun _ => rfl, tip p h.tip _ a _ ha ht,
    fun n => tip (q n) (h.tips n) _ (b n) _ (hb n) (htb n),
    good _ a ha ht, fun n => good _ (b n) (hb n) (htb n), hw,
    CodeCompLimit h.charts (ZipLimit ha hb he hm ht) (ZCodeTip ha ht).2.1
      (fun n => (ZCodeTip (hb n) (htb n)).2.1),
    hpast⟩

theorem side_FiniteTravel {k : ℝ} {s : Side} {p : CodedCursor} {q : ℕ → CodedCursor}
    (hk : ordinary k) (h : SideTravels k s p q)
    {a : Stage} {b : ℕ → Stage} (ha : FireOK k s p.2.1 a) (hb : ∀ n, FireOK k s (q n).2.1 (b n))
    (hp : 0 < a.life) (ht : a.life ≠ ⊤) {ε : ℕ → ℝ} (he : Tendsto ε atTop (𝓝 0))
    (hm : ∀ n, AlignAt p.2.1 (q n).2.1 (ε n) a (b n)) :
    ∃ M : ℕ, SideTravels k s (afterFire p a) (fun n => afterFire (q (n+M)) (b (n+M))) := by
  obtain ⟨d, hd, hs, -, -⟩ := ScaleSequence ha hb he hm
  obtain ⟨M, hM⟩ := side_EndMoving hk h.good.1 h.moving ha ht hp hb hd hs
  have hshift : Tendsto (fun n : ℕ => n + M) atTop atTop := tendsto_add_atTop_nat M
  refine ⟨M, ?_⟩
  exact side_FireTravel (side_travelSub h hshift) ha (fun n => hb (n+M)) (ε := fun n => ε (n+M))
    (he.comp hshift) (fun n => hm (n+M)) ht hM

end IGBlueprint.Lib.N8_1StageAlign
