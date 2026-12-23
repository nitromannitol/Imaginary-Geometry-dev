import IGBlueprint.Lib.N79_1RulMovLnd
import IGBlueprint.Lib.N79_1RulSee
import IGBlueprint.Lib.N8_3FinEnd
import IGBlueprint.Lib.N37_4FinBnkFaiA
import IGBlueprint.Lib.N6_4FinFollow
import IGBlueprint.Lib.N6_3Adjacent
import IGBlueprint.Lib.N7_4FinC

/-!
# Step 1b of 79.1, `MoveStep`: the chord in one disk

`chord_facts`: the chord of the field read in a disk is a simple curve in the closed disk, from the entrance to the exit in a complete disk, and
to some point of the outer edge in a last disk. The word of a last disk may pass the threshold on the outer edge only.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1RulMov

open IGBlueprint N79_1Rul

variable {p : PairParameters} {I : AnnularCut} {A : Curve} {second : Bool} {D : Chamber}

/-- The weights of the rule are above the threshold. -/
theorem cum_word (hp : p.good) (s : Side) {r : ℝ} (hr : 0 ≤ r) : -2 < (AnnularCut.word p second I A D).cum s r := by
  have hl : 0 < lam p.q := div_pos Real.pi_pos (Real.sqrt_pos.2 hp.1.1)
  have r1 : -2 < p.right := by have := div_pos hp.2.1 hl; unfold PairParameters.right; linarith
  have r2 : -2 < p.left := by have := div_pos (sub_pos.2 hp.2.2) hl; unfold PairParameters.left; linarith
  have r3 : -2 < p.swap.right := by have := div_pos (sub_pos.2 hp.2.2) hl; simp only [PairParameters.right, PairParameters.swap]; linarith
  have r4 : -2 < p.swap.left := by
    have := div_pos hp.2.1 hl; simp only [PairParameters.left, PairParameters.swap, sub_sub_cancel]; linarith
  have adj : ∀ l m : ℝ, -2 < l → -2 < m → -2 < (Word.adjacent l m).cum s r := fun l m h1 h2 => by
    rw [N6_3Adjacent.cum_adjacent l m s hr]; cases s <;> assumption
  unfold AnnularCut.word
  split_ifs with h1 h2
  · exact adj _ _ r2 r1
  · cases s
    · show -2 < ∑ _i : Fin 1, if _ ≤ r then p.right else 0
      rw [Fin.sum_univ_one]; split_ifs <;> linarith
    · show -2 < ∑ _i : Fin 1, if _ ≤ r then p.left else 0
      rw [Fin.sum_univ_one]; split_ifs <;> linarith
  · exact adj _ _ r4 r3

open InteractingSLE.Theorem14.SB.Vq (IsBadPoint wR wL) in
/-- An end point on the real line has a weight at most `-2`. -/
theorem bad_cum {w : Word} (hw : w.ordered) {z : ℂ} (hz : IsBadPoint w.xL w.xR w.ρL w.ρR z) :
    ∃ (s : Side) (r : ℝ), 0 ≤ r ∧ pt z = realPt (s.sign * r) ∧ w.cum s r ≤ -2 := by
  obtain ⟨h0, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := hz
  · refine ⟨.right, z.re, h1, congrArg pt (Complex.ext (by simp [Side.sign]) (by simpa using h0)), ?_⟩
    rw [N5_1End.cum_right_eq w hw]; exact h2
  · refine ⟨.left, -z.re, by linarith, congrArg pt (Complex.ext (by simp [Side.sign]) (by simpa using h0)), le_of_eq_of_le ?_ h2⟩
    have h : w.cum .left (-z.re) = ∑ i : Fin w.left.length, if |w.xL i| ≤ -z.re then w.ρL i else 0 := rfl
    rw [h]; unfold wL; rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [abs_of_nonpos (hw.2.1 i)]
    simp only [neg_le_neg_iff]

theorem disk_sub (hD : D ∈ I.disks A second) : D.U ⊆ I.strip := by
  obtain ⟨y, -, h2⟩ := hD.1
  rw [h2]; exact (connectedComponentIn_subset _ _).trans sdiff_subset

/-- Finite points of a closed disk. -/
theorem disk_re (hD : D ∈ I.disks A second) {x : Sph} (hx : x ∈ closure D.U) (h0 : x ≠ pole) :
    ∃ w : ℂ, x = pt w ∧ 0 ≤ w.re ∧ w.re ≤ I.modulus := by
  have hc : IsClosed (insert pole (pt '' {z : ℂ | 0 ≤ z.re ∧ z.re ≤ I.modulus})) :=
    N5_2Fin.isClosed_insert_pole ((isClosed_le continuous_const Complex.continuous_re).inter (isClosed_le Complex.continuous_re continuous_const))
  have h1 := closure_minimal (t := insert pole (pt '' {z : ℂ | 0 ≤ z.re ∧ z.re ≤ I.modulus})) (fun y hy => by
    obtain ⟨w, hw, rfl⟩ := disk_sub hD hy
    exact Or.inr ⟨w, ⟨hw.1.le, hw.2.le⟩, rfl⟩) hc hx
  rcases h1 with h2 | ⟨w, hw, rfl⟩
  · exact absurd h2 h0
  · exact ⟨w, rfl, hw.1, hw.2⟩

/-- **The chord of one disk.** -/
theorem chord_facts (hp : p.good) {Q : Measure (Fld I.window)} {a : ℂ → ℝ} {w : Word} (hD : D ∈ complete I A second ∨ IsLast I A second D)
    (hw : rightWord p I A second D w) (hl : HasLawOn Q (readDisk p I second D a) (w.field p.q)) :
    ∀ᵐ h ∂Q, (graphPath p.q w (readDisk p I second D a h)).trace ⊆ closure half ∧ (chordIn p I second D a w h).Simple ∧
      (chordIn p I second D a w h).start = D.enter ∧ (chordIn p I second D a w h).trace ⊆ closure D.U ∧
      (D ∈ complete I A second → (chordIn p I second D a w h).finish = D.leave) ∧
      (IsLast I A second D → (chordIn p I second D a w h).finish ∈ I.oneEdge) := by
  have hq := hp.1.1
  have hr := hw.1
  have hdm : D.marked := (hD.elim (fun h => h.1) fun h => h.1).2.1
  have hG := (N15_6.fieldGraph_graphPath hq hr.1).1
  have h1 : HasLawOn Q (fun ω => graphPath p.q w (readDisk p I second D a ω)) (chordal p.q w) := by
    refine ⟨hG.comp_aemeasurable hl.1, ?_⟩
    rw [← law_graph hq hr.1, ← hl.2, AEMeasurable.map_map_of_aemeasurable hG.aemeasurable hl.1]
    rfl
  have h2 : ∀ᵐ c ∂chordal p.q w, c.Simple := by
    rw [← N15_6.paired_fst hq hr.1]
    have h0 : ∀ᵐ x ∂paired p.q w, x.1.Simple := (N37_4Fin.path_offl hp.1 hr).mono fun x hx => hx.1
    exact (ae_map_iff measurable_fst.aemeasurable N4_5I.measurableSet_simple).2 h0
  have h3 : ∀ᵐ c ∂chordal p.q w, (c.trace ⊆ closure half ∧ c.start = pt 0) ∧ c.Simple ∧
      (c.finish ≠ pole → ∃ z : ℂ, c.finish = pt z ∧ InteractingSLE.Theorem14.SB.Vq.IsBadPoint w.xL w.xR w.ρL w.ρR z) :=
    ((N3_2.ae_trace hq hr.1).and (N4_3Start.ae_start hq hr.1 (PathMeasurable.aemeasurable_path hq hr.1))).and
      (h2.and (N8_3Fin.ae_finish ⟨hq, hp.1.2.le⟩ hr))
  rw [← h1.2] at h3
  filter_upwards [ae_of_ae_map h1.1 h3] with h ⟨⟨c1, c2⟩, c3, c4⟩
  have hcc := chart_cont hdm
  obtain ⟨m1, m2, m3⟩ := N7_4Fin.map_facts' (hcc.mono c1)
  have hfin : (chordIn p I second D a w h).finish = D.chart (graphPath p.q w (readDisk p I second D a h)).finish := m2
  have bad : (graphPath p.q w (readDisk p I second D a h)).finish ≠ pole → ∃ (s : Side) (r : ℝ), 0 ≤ r ∧
      (graphPath p.q w (readDisk p I second D a h)).finish = realPt (s.sign * r) ∧ w.cum s r ≤ -2 := fun h0 => by
    obtain ⟨z, hz, hb⟩ := c4 h0
    obtain ⟨s, r, h1, h2, h3⟩ := bad_cum hr.1 hb
    exact ⟨s, r, h1, hz.trans h2, h3⟩
  refine ⟨c1, N6_4Fin.simple_map_on c3 c1 hcc (chart_inj hdm), ?_, m3.subset.trans ((image_mono c1).trans (chart_image hdm)), fun hc => ?_, fun hlst => ?_⟩
  · show (Curve.map _ _).run 0 = _
    rw [m1, show Curve.run _ 0 = pt 0 from c2, chart_zero hdm]
  · have h5 : (graphPath p.q w (readDisk p I second D a h)).finish = pole := by
      by_contra h0
      obtain ⟨s, r, hr0, -, h6⟩ := bad h0
      rw [hw.2.1 hc] at h6
      exact absurd h6 (not_le.2 (cum_word hp s hr0))
    rw [hfin, h5]; exact (chart_strip hdm).1.2.2
  · by_cases h0 : (graphPath p.q w (readDisk p I second D a h)).finish = pole
    · rw [hfin, h0, (chart_strip hdm).1.2.2]; exact hlst.2
    · obtain ⟨s, r, hr0, h5, h6⟩ := bad h0
      by_contra h7
      rw [hfin, h5] at h7
      rw [(hw.2.2 hlst).2.1 s r hr0 h7] at h6
      exact absurd h6 (not_le.2 (cum_word hp s hr0))

end IGBlueprint.Lib.N79_1RulMov
