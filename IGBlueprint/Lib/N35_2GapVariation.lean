import IGBlueprint.Lib.N35_2WeightedDecrease

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Finset
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N35_2
open IGBlueprint IGBlueprint.Lib.N21_1Pair

/-- The decreasing separation between a label and the terminal label. -/
def gapDecrease (r : Radial) (a : CircleWord) (i j : a.Idx) (u : ℝ) :=
  Real.cot (r.gap a i u.toNNReal/2)-Real.cot (r.gap a j u.toNNReal/2)

theorem intervalIntegrable_gapDecrease {q μ : ℝ} {a : CircleWord} {r : Radial} {B : Angle}
    (hs : r.solves q μ a B) (hl : r.life = ⊤) (i j : a.Idx) (T : ℝ≥0) :
    IntervalIntegrable (gapDecrease r a i j) volume 0 T :=
  (GapContraction.intervalIntegrable_cot (passive_gap_of_global hs hl i).1
    ((hs.2 T (by simp [hl])).2.2.1 i).1).sub
    (GapContraction.intervalIntegrable_cot (passive_gap_of_global hs hl j).1
    ((hs.2 T (by simp [hl])).2.2.1 j).1)

theorem ae_gapDecrease_nonneg {q μ : ℝ} {a : CircleWord} {r : Radial} {B : Angle}
    (hs : r.solves q μ a B) (hl : r.life = ⊤) {i j : a.Idx} (hij : i ≤ j) (T : ℝ≥0) :
    ∀ᵐ u ∂volume.restrict (Icc (0:ℝ) (T:ℝ)), 0 ≤ gapDecrease r a i j u := by
  have hi := ((hs.2 T (by simp [hl])).2.2.1 i).1.1
  have hj := ((hs.2 T (by simp [hl])).2.2.1 j).1.1
  filter_upwards [hi,hj] with u hi hj
  exact sub_nonneg.2 (GapPath.antitoneOn_cot_half' hi hj
    (((ordered_cut_iff a r u.toNNReal).1 (hs.2 u.toNNReal (by simp [hl])).1).1 hij))

theorem gap_separation_primitive {q μ : ℝ} {a : CircleWord} {r : Radial} {B : Angle}
    (hs : r.solves q μ a B) (hl : r.life = ⊤) (i j : a.Idx) (t : ℝ≥0) :
    r.gap a j t-r.gap a i t = r.gap a j 0-r.gap a i 0-
      ∫ u in (0:ℝ)..(t:ℝ), gapDecrease r a i j u := by
  have hV (k : a.Idx) := ((hs.2 t (by simp [hl])).2.2.1 k).2
  have h0 (k : a.Idx) : r.V k.val 0 = a.v k := by
    simpa [cotInt] using ((hs.2 0 (by simp)).2.2.1 k).2
  have hi := GapContraction.intervalIntegrable_cot (passive_gap_of_global hs hl i).1 ((hs.2 t (by simp [hl])).2.2.1 i).1
  have hj := GapContraction.intervalIntegrable_cot (passive_gap_of_global hs hl j).1 ((hs.2 t (by simp [hl])).2.2.1 j).1
  unfold gapDecrease
  rw [intervalIntegral.integral_sub hi hj]
  change r.V j.val t+a.offset j-r.W t-(r.V i.val t+a.offset i-r.W t) =
    r.V j.val 0+a.offset j-r.W 0-(r.V i.val 0+a.offset i-r.W 0)-
    (cotInt (r.gap a i) t-cotInt (r.gap a j) t)
  rw [hV i,hV j,h0 i,h0 j]
  ring

/-- The singular derivative cost of the variation in any passive gap
is bounded uniformly as the lower cutoff tends to zero. -/
theorem radial_weighted_gapDecrease {q μ : ℝ} {a : CircleWord} {r : Radial} {B : Angle}
    (hs : r.solves q μ a B) (hl : r.life = ⊤) {i j : a.Idx} (hij : i ≤ j)
    {p ε : ℝ} (hp : 0 < p) (hp' : p < 1) (hε : 0 < ε) (T : ℝ≥0) :
    (∫ u in (0:ℝ)..(T:ℝ), (max ε (r.gap a j u.toNNReal))^(-p)*gapDecrease r a i j u) ≤
      (r.gap a j 0-r.gap a i 0)^(1-p)/(1-p) := by
  let D := fun u : ℝ => r.gap a j 0-r.gap a i 0-∫ v in (0:ℝ)..u, gapDecrease r a i j v
  have hD0 : D 0 = r.gap a j 0-r.gap a i 0 := by simp [D]
  have hD (u : ℝ) (hu : 0 ≤ u) : D u = r.gap a j u.toNNReal-r.gap a i u.toNNReal := by
    have h := gap_separation_primitive hs hl i j u.toNNReal
    rw [Real.coe_toNNReal _ hu] at h
    exact h.symm
  have h := weighted_decrease_bound T.coe_nonneg hp hp' hε (D := D) (S := fun u => r.gap a j u.toNNReal)
    (intervalIntegrable_gapDecrease hs hl i j T) (ae_gapDecrease_nonneg hs hl hij T)
    (fun u => by simp [D])
    (fun u hu => by
      rw [hD u hu.1]
      have hm := (ordered_cut_iff a r u.toNNReal).1 (hs.2 u.toNNReal (by simp [hl])).1
      exact ⟨sub_nonneg.2 (hm.1 hij),sub_le_self _ (hm.2 i).1⟩)
    (((passive_gap_of_global hs hl j).1.comp continuous_real_toNNReal).continuousOn)
  rwa [hD0] at h

end IGBlueprint.Lib.N35_2
