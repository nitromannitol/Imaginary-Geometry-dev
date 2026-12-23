import IGBlueprint.Lib.N72_9FinTchCho
import IGBlueprint.Lib.N72_2FinChG
import IGBlueprint.S44Order

/-!
# Node 72.9, `TouchStep`: the chord of a word between the thresholds

`dent_ae`: the graph of a word with `0 ≤` sums `≤ K/2 - 4` is `Dent`, from 44.3. `dentTest`, `dentTest_full`: this as a test for 72.2.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N72_9FinTch
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N43_3Fin (flip)

variable {K : ℝ} {w : Word}

/-- An arm meets the line only at its foot. -/
theorem foot_of {L : Curve} (hs : L.start ∈ half) (ho : L.openTrace ⊆ half) {x : ℝ} (h : realPt x ∈ L.trace) : realPt x = L.finish := by
  obtain ⟨t, ht, e⟩ := h
  rcases eq_or_lt_of_le ht.1 with h0 | h0
  · exact (real_not_half x (by rw [← e, ← h0]; exact hs)).elim
  · rcases eq_or_lt_of_le ht.2 with h1 | h1
    · rw [← e, h1]; rfl
    · exact (real_not_half x (e ▸ ho ⟨t, ⟨h0, h1⟩, rfl⟩)).elim

theorem line_trace {l r : ℝ} (h : l ≤ r) : (linePiece l r).trace = realPt '' Icc l r := by
  rw [N7_4.linePiece_trace]
  ext p
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨_, ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    rcases eq_or_lt_of_le h with rfl | h
    · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [le_antisymm hx.2 hx.1]⟩
    · have h1 : 0 < r - l := sub_pos.2 h
      exact ⟨(x - l) / (r - l), ⟨div_nonneg (by linarith [hx.1]) h1.le, (div_le_one h1).2 (by linarith [hx.2])⟩, by
        show realPt (l + (x - l) / (r - l) * (r - l)) = _
        rw [div_mul_cancel₀ _ h1.ne']; congr 1; ring⟩

theorem feet_ae (hK : 8 ≤ K) (hw : w.filling K) (hn : w.nonneg) (H3 : ∀ z ∈ H, ∀ᵐ h ∂w.field K, N44_3Fin.betweenArms K w z h) {z : ℂ} (hz : z ∈ H) :
    ∀ᵐ g ∂w.field K, Feet (N44_2Fin.highFill K w g) z := by
  have h43 : N43_3Fin.Statement flip := N43_3Fin.n43_3_of n25_6 N27_6Fin.n27_6
  filter_upwards [H3 z hz, N44_3Fin.steps.band h43 K w z hK hw hn hz, N44_1Fin.ae_shape h43 hK (N44_3Fin.filling_two hw) hz ∅] with g h1 h2 h3
  obtain ⟨-, a1, a2, -, -, -, -, d1, d2, d3, t, d4, d5⟩ := h1
  have ht : (N44_2Fin.highFill K w g).times (pt z) = {t} := Subset.antisymm (fun s hs => d5 s hs) (singleton_subset_iff.2 d4)
  set L := (IGBlueprint.matchingPair K w z g).1.path with hL
  set R := (IGBlueprint.matchingPair K w z g).2.path with hR
  obtain ⟨l, hl, el⟩ := a1
  obtain ⟨r, hr, er⟩ := a2
  have hl0 : l < 0 := by have : 0 < Side.left.sign * l := hl; simp only [Side.sign] at this; linarith
  have hr0 : 0 < r := by have : 0 < Side.right.sign * r := hr; simp only [Side.sign] at this; linarith
  have sL : L.start ∈ half := by rw [show L.start = pt z from (h3 .left).2.1]; exact ⟨z, hz, rfl⟩
  have sR : R.start ∈ half := by rw [show R.start = pt z from (h3 .right).2.1]; exact ⟨z, hz, rfl⟩
  have oL : L.openTrace ⊆ half := h2 .left
  have oR : R.openTrace ⊆ half := h2 .right
  refine ⟨t, l, r, openingSide (IGBlueprint.matchingPair K w z g), L.trace ∪ R.trace, ht, by linarith, (N46_3Fin.jd_of d1).1, inter_subset_left, ?_,
    (isCompact_Icc.image (run_cont L)).isClosed.union (isCompact_Icc.image (run_cont R)).isClosed, ?_, ?_⟩
  · rw [← d3]
    show _ = ((N44_2Fin.highFill K w g).part 0 ((N44_2Fin.highFill K w g).firstTime {pt z})).trace
    rw [N46_3Fin.first_of_times ht, N36_2Fin.trace_zero _ d4.1]; rfl
  · rw [d2]
    have e1 : (value L.finish).re = l := by rw [← el]; rfl
    have e2 : (value R.finish).re = r := by rw [← er]; rfl
    rw [e1, e2, line_trace (by linarith), union_assoc]
  · rintro x (h | h)
    · left; exact real_inj ((foot_of sL oL h).trans el.symm)
    · right; exact real_inj ((foot_of sR oR h).trans er.symm)

/-- **The chord of a word between the thresholds.** -/
theorem dent_ae (hK : 8 ≤ K) (hw : w.filling K) (hn : w.nonneg) :
    ∀ᵐ g ∂w.field K, Dent (jointGraph ((K, w), g)) ∧ (jointGraph ((K, w), g)).start = pt 0 ∧ (jointGraph ((K, w), g)).trace = closure half := by
  have h44 : N44_3Fin.Statement := N44_3Fin.n44_3_of n25_6 n44_2
  obtain ⟨f, a, b, hf⟩ := N43_3Fin.exists_strip
  obtain ⟨h1, -⟩ := N46_3Fin.bb_of h44 hK hw hn N46_3Fin.bdd_disc hf
  obtain ⟨z, hz, -⟩ := N44_1Fin.list_through N29_8Plane.I_mem
  have hzi : ∀ i, z i ∈ H := fun i => hz.1.1 ⟨i, rfl⟩
  filter_upwards [h1.gra hw, N72_2Fin.Ch.graphs_eq (by linarith : 0 < K) hw.1.1, h1.rd.rng, h1.rd.vis z hz, ae_all_iff.2 fun i => feet_ae hK hw hn h1.2.2 (hzi i)]
    with g e1 e2 ⟨e3, _, e4⟩ e5 e6
  rw [e2, ← e1]
  exact ⟨dent_of e4 e5 e6, e3, e4⟩

/-- The test. -/
def dentTest (K : ℝ) : ChordTests := fun w => {g | w.filling K → w.nonneg →
  Dent (jointGraph ((K, w), g)) ∧ (jointGraph ((K, w), g)).start = pt 0 ∧ (jointGraph ((K, w), g)).trace = closure half}

theorem dentTest_full (hK : 8 ≤ K) : FullChord K (dentTest K) := fun w _ => by
  by_cases h : w.filling K ∧ w.nonneg
  · filter_upwards [dent_ae hK h.1 h.2] with g hg _ _ using hg
  · exact Eventually.of_forall fun g h1 h2 => (h ⟨h1, h2⟩).elim

end IGBlueprint.Lib.N72_9FinTch
