import IGBlueprint.Lib.N19_1CorFacts
import IGBlueprint.Lib.N19_1CorWalk
import IGBlueprint.Lib.N17_1FinSides
import IGBlueprint.Lib.N42_1FinVisit
import IGBlueprint.Lib.ExtMillerWuReal

/-!
# Node 19.1, corrected: the first flow piece of the left walk of the past

`arcW`: its word. `arcW_facts`: the chord of `arcW` misses every fixed real point but its root, and, if `w` is
nonnegative, the whole positive ray.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N19_1Cor

open IGBlueprint IGBlueprint.Lib InteractingSLE
open IGBlueprint.Lib.N17_1Fin (lam_pos dual_pos' lam_eq chi_crit half_chi)
open QuantumZipper (chiC)

variable {K : ℝ} {w : Word} {x : ℝ}

theorem dual_flow (hK : 4 < K) : flowing (dual K) := ⟨N15_1.dual_pos hK, N15_1.dual_lt_four hK⟩

theorem lam_dual_eq (hK : 0 < K) : sleLambda (dual K) = sleLambda K * (2 + crit K / 2) := by
  rw [← half_chi hK, show Real.pi / 2 * chiC (dual K) = Real.pi * chiC (dual K) / 2 by ring, chi_crit hK]; ring

theorem half_angle (hK : 0 < K) : Real.pi / 2 * chiC (dual K) = sleLambda K * (1 + crit K / 2) := by
  rw [show Real.pi / 2 * chiC (dual K) = Real.pi * chiC (dual K) / 2 by ring, chi_crit hK]; ring

theorem lam_half (hK : 0 < K) : sleLambda (dual K) * (dual K / 2) = 2 * sleLambda K := by
  rw [lam_eq hK]; ring

/-- The word of the first piece of the left walk. -/
def arcW (K : ℝ) (w : Word) (x : ℝ) : Word := (pastS K w x).word (dual K) 0 (Real.pi / 2)

/-- The values of the past data. -/
theorem near_bounds (hK : 0 < K) (hw : w.filling K) {y : ℝ} (h : -x⁻¹ < y) (hy : y ∉ (pastS K w x).changes) :
    -(sleLambda K * (crit K + 3)) < (pastS K w x).value y ∧ (pastS K w x).value y ≤ -sleLambda K := by
  have hl := lam_pos hK
  rw [past_near hK hw.1.1 h hy]
  have h1 := hw.1.2 .left (y + x⁻¹)⁻¹ (inv_nonneg.2 (by linarith))
  have h2 := hw.2 .left (y + x⁻¹)⁻¹ (inv_nonneg.2 (by linarith))
  constructor <;> nlinarith

theorem far_bounds (hK : 0 < K) (hw : w.filling K) {y : ℝ} (h : y < -x⁻¹) :
    sleLambda K ≤ (pastS K w x).value y ∧ (pastS K w x).value y < sleLambda K * (crit K + 3) := by
  have hl := lam_pos hK
  rw [past_far hK hw.1.1 h]
  have h0 : 0 ≤ -(y + x⁻¹)⁻¹ := neg_nonneg.2 (inv_nonpos.2 (by linarith))
  have h1 := hw.1.2 .right _ h0
  have h2 := hw.2 .right _ h0
  constructor <;> nlinarith

theorem arc_right (hK : 0 < K) {r : ℝ} (hr : 0 ≤ r) : ∃ y > r, y ∉ (pastS K w x).changes ∧
    sleLambda (dual K) * (1 + (arcW K w x).cum .right r) = (pastS K w x).value y + sleLambda K * (1 + crit K / 2) := by
  have h := N5_2Fin.cum_out (dual_pos' hK) (pastS_valid (K := K) (w := w) (x := x)) 0 (Real.pi / 2) .right hr
  obtain ⟨y, ⟨h1, h2⟩, h3⟩ := ((N5_2Fin.eventually_limR (pastS_valid (K := K) (w := w) (x := x)) r).and
    self_mem_nhdsWithin).exists
  refine ⟨y, h3, h1, ?_⟩
  have h5 : 1 * lam (dual K) * (1 + (arcW K w x).cum .right r) =
    N5_2Fin.limR (pastS K w x).value (1 * r + 0) + Real.pi / 2 * chiC (dual K) := h
  rw [show 1 * r + 0 = r by ring, ← h2, half_angle hK, one_mul] at h5
  exact h5

theorem arc_left (hK : 0 < K) (hx : 0 < x) {r : ℝ} (hr : 0 ≤ r) : ∃ y < -r, y ∉ (pastS K w x).changes ∧
    (r = 0 → -x⁻¹ < y) ∧
    -(sleLambda (dual K) * (1 + (arcW K w x).cum .left r)) = (pastS K w x).value y + sleLambda K * (1 + crit K / 2) := by
  have h := N5_2Fin.cum_out (dual_pos' hK) (pastS_valid (K := K) (w := w) (x := x)) 0 (Real.pi / 2) .left hr
  have h4 : ∀ᶠ y in 𝓝[<] (-r), r = 0 → -x⁻¹ < y := by
    by_cases h0 : r = 0
    · subst h0
      filter_upwards [Ioo_mem_nhdsLT (show -x⁻¹ < -0 by simpa using hx)] with y hy _ using hy.1
    · exact Eventually.of_forall fun _ h => absurd h h0
  obtain ⟨y, ⟨⟨h1, h2⟩, h3⟩, h6⟩ := (((N5_2Fin.eventually_limL (pastS_valid (K := K) (w := w) (x := x)) (-r)).and
    self_mem_nhdsWithin).and h4).exists
  refine ⟨y, h3, h1, h6, ?_⟩
  have h5 : -1 * lam (dual K) * (1 + (arcW K w x).cum .left r) =
    N5_2Fin.limL (pastS K w x).value (-1 * r + 0) + Real.pi / 2 * chiC (dual K) := h
  rw [show -1 * r + 0 = -r by ring, ← h2, half_angle hK] at h5
  rw [← h5]; show _ = -1 * sleLambda (dual K) * _; ring

theorem crit_pos (hK : 4 < K) : -2 < crit K := by unfold crit; linarith

/-- **The readings of the arc.** -/
theorem arc_reads (hK : 4 < K) (hw : w.filling K) (hx : 0 < x) :
    (∀ r, 0 ≤ r → -2 < (arcW K w x).cum .right r) ∧ -2 < (arcW K w x).cum .left 0 ∧
    (∀ r, 0 ≤ r → crit (dual K) < (arcW K w x).cum .left r) ∧
    (w.nonneg → ∀ r, 0 ≤ r → avoid (dual K) ≤ (arcW K w x).cum .right r) := by
  have hK0 : 0 < K := by linarith
  have hl := lam_pos hK0
  have hk := lam_pos (dual_pos' hK0)
  have hd := lam_dual_eq hK0
  have hh := lam_half hK0
  have hc := crit_pos hK
  have hx' := inv_pos.2 hx
  refine ⟨fun r hr => ?_, ?_, fun r hr => ?_, fun hn r hr => ?_⟩
  · obtain ⟨y, h1, h2, h3⟩ := arc_right (w := w) hK0 hr
    have h4 := (near_bounds hK0 hw (by linarith) h2).1
    by_contra h5
    have : sleLambda (dual K) * (1 + (arcW K w x).cum .right r) ≤ sleLambda (dual K) * (-1) :=
      mul_le_mul_of_nonneg_left (by linarith) hk.le
    nlinarith
  · obtain ⟨y, h1, h2, h6, h3⟩ := arc_left (w := w) hK0 hx le_rfl
    have h4 := (near_bounds hK0 hw (h6 rfl) h2).2
    by_contra h5
    have : sleLambda (dual K) * (1 + (arcW K w x).cum .left 0) ≤ sleLambda (dual K) * (-1) :=
      mul_le_mul_of_nonneg_left (by linarith) hk.le
    nlinarith
  · obtain ⟨y, h1, h2, h6, h3⟩ := arc_left (w := w) hK0 hx hr
    have h4 : (pastS K w x).value y < sleLambda K * (crit K + 3) := by
      have hne : y ≠ -x⁻¹ := fun h => (mark_of_past h2).1 (by rw [h, neg_add_cancel])
      rcases lt_or_gt_of_ne hne with h | h
      · exact (far_bounds hK0 hw h).2
      · have := (near_bounds hK0 hw h h2).2
        nlinarith
    by_contra h5
    have : sleLambda (dual K) * (1 + (arcW K w x).cum .left r) ≤ sleLambda (dual K) * (dual K / 2 - 3) :=
      mul_le_mul_of_nonneg_left (by unfold crit at h5; linarith) hk.le
    nlinarith
  · obtain ⟨y, h1, h2, h3⟩ := arc_right (w := w) hK0 hr
    rw [past_near hK0 hw.1.1 (by linarith) h2] at h3
    have h4 := hn .left (y + x⁻¹)⁻¹ (inv_nonneg.2 (by linarith))
    by_contra h5
    have : sleLambda (dual K) * (1 + (arcW K w x).cum .right r) < sleLambda (dual K) * (dual K / 2 - 1) :=
      mul_lt_mul_of_pos_left (by unfold avoid at h5; linarith) hk
    nlinarith

/-- **The chord of the arc misses fixed real points.** -/
theorem arcW_facts (hK : 4 < K) (hw : w.filling K) (hx : 0 < x) : ∀ᵐ c ∂chordal (dual K) (arcW K w x),
    (∀ q : ℚ, (q : ℝ) ≠ 0 → realPt q ∉ c.trace) ∧ (w.nonneg → ∀ y > 0, realPt y ∉ c.trace) := by
  have hk := dual_flow hK
  obtain ⟨r1, r2, r3, r4⟩ := arc_reads hK hw hx
  have ho : (arcW K w x).ordered := N5_2.word_ordered _ _ _ _
  have hck : crit (dual K) < -2 := by have := hk.2; unfold crit; linarith
  -- a word with the same readings
  have key : ∀ v : Word, v.ordered → (∀ s r, v.cum s r = (arcW K w x).cum s r) →
      ∀ᵐ a ∂stageLaw (dual K) v, N42_1Fin.StrandOK (dual K) v a := fun v hv hc => by
    refine N42_1Fin.ae_strand hk (N5_2Fin.ready_of_cum hv fun s => ?_) fun s y hy => ?_
    · rw [hc]; cases s
      · exact r2
      · exact r1 0 le_rfl
    · rw [hc]; cases s
      · exact r3 _ (abs_nonneg _)
      · exact hck.trans (r1 _ (abs_nonneg _))
  have hvis : ∀ {v : Word} {a : Stage}, N42_1Fin.StrandOK (dual K) v a → ∀ {y : ℝ}, y ≠ 0 → realPt y ∈ a.path.trace →
      ∃ s : Side, y ∈ s.ray ∧ y ∉ v.sites s ∧ v.cum s |y| < avoid (dual K) := by
    intro v a ha y hy hm
    rw [N9_2Path.trace_path ha.reg.gen] at hm
    obtain ⟨u, hu, he⟩ := hm
    have h1 : ∃ t : ℝ≥0, (t : ℝ≥0∞) ≤ a.life ∧ a.η t = (y : ℂ) := by
      have h2 : ∀ t : ℝ≥0, a.η t = (y : ℂ) → ∃ t : ℝ≥0, (t : ℝ≥0∞) ≤ a.life ∧ a.η t = (y : ℂ) := by
        intro t ht
        rcases le_total (t : ℝ≥0∞) a.life with h3 | h3
        · exact ⟨t, h3, ht⟩
        · have h4 : a.life ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top h3
          exact ⟨a.life.toNNReal, (ENNReal.coe_toNNReal h4).le, by rw [← ha.reg.gen.2.2.1 t h3]; exact ht⟩
      unfold Stage.fromTime Stage.endPoint at he
      split_ifs at he with h1 h2'
      · exact h2 _ (OnePoint.coe_injective he)
      · exact absurd he.symm (OnePoint.coe_ne_infty _)
      · exact h2 _ (OnePoint.coe_injective he)
    obtain ⟨t, ht, hty⟩ := h1
    have h0 : 0 < t := by
      refine pos_iff_ne_zero.2 fun h0 => hy ?_
      rw [h0, show a.η 0 = 0 by simpa [ha.reg.zero] using ha.reg.gen.1.1] at hty
      exact_mod_cast hty.symm
    rcases lt_or_gt_of_ne hy with h | h
    · have hr : y ∈ Side.left.ray := by show 0 < -1 * y; linarith
      exact ⟨.left, hr, ha.visit t h0 ht .left y hr hty⟩
    · have hr : y ∈ Side.right.ray := by show 0 < 1 * y; linarith
      exact ⟨.right, hr, ha.visit t h0 ht .right y hr hty⟩
  have tr : ∀ v : Word, v.ordered → ∀ {p : Curve → Prop}, (∀ᵐ a ∂stageLaw (dual K) v, p a.path) →
      ∀ᵐ c ∂chordal (dual K) v, p c := fun v hv p h => by
    have hp : AEMeasurable Stage.path (stageLaw (dual K) v) := PathMeasurable.aemeasurable_path hk.1 hv
    obtain ⟨e, X, hstd, hR, hlaw⟩ := ExtMillerWu.exists_std_run hk.1 hv
    have hP : IsProbabilityMeasure e.law := by obtain ⟨F, B, hE⟩ := hR.2.1; exact hE.1
    have hXa : AEMeasurable X e.law := hR.1.aemeasurable
    rw [← hlaw] at hp h
    have h1 : chordal (dual K) v = e.law.map (fun ω => (X ω).path) := by
      show (stageLaw (dual K) v).map Stage.path = _
      rw [← hlaw, AEMeasurable.map_map_of_aemeasurable hp hXa]; rfl
    rw [h1]
    exact frame_ae (hp.comp_aemeasurable hXa) (ae_of_ae_map hXa h)
  refine Eventually.and (ae_all_iff.2 fun q => ?_) ?_
  · by_cases hq : (q : ℝ) = 0
    · exact Eventually.of_forall fun _ h => absurd hq h
    have h1 : ∃ v : Word, v.ordered ∧ chordal (dual K) v = chordal (dual K) (arcW K w x) ∧
        (∀ s r, v.cum s r = (arcW K w x).cum s r) ∧ ∀ s : Side, (q : ℝ) ∈ s.ray → (q : ℝ) ∈ v.sites s := by
      rcases lt_or_gt_of_ne hq with h | h
      · obtain ⟨v, v1, v2, v3, ⟨j, hj⟩, -, -⟩ := N10_1.step_L hk.1 _ ho h.le
        refine ⟨v, v1, v2, v3, fun s hs => ?_⟩
        cases s
        · exact ⟨v.ρL j, by rw [← hj]; exact List.get_mem _ _⟩
        · have : 0 < 1 * (q : ℝ) := hs
          linarith
      · obtain ⟨v, v1, v2, v3, ⟨j, hj⟩, -, -⟩ := N10_1.step_R hk.1 _ ho h.le
        refine ⟨v, v1, v2, v3, fun s hs => ?_⟩
        cases s
        · have : 0 < -1 * (q : ℝ) := hs
          linarith
        · exact ⟨v.ρR j, by rw [← hj]; exact List.get_mem _ _⟩
    obtain ⟨v, v1, v2, v3, v4⟩ := h1
    rw [← v2]
    refine tr v v1 ?_
    filter_upwards [key v v1 v3] with a ha _ hm
    obtain ⟨s, h1, h2, -⟩ := hvis ha hq hm
    exact h2 (v4 s h1)
  · refine tr _ ho ?_
    filter_upwards [key _ ho fun _ _ => rfl] with a ha hn y hy hm
    obtain ⟨s, h1, -, h3⟩ := hvis ha hy.ne' hm
    cases s
    · have : 0 < -1 * y := h1
      linarith
    · exact absurd h3 (not_lt.2 (r4 hn _ (abs_nonneg _)))

end IGBlueprint.Lib.N19_1Cor
