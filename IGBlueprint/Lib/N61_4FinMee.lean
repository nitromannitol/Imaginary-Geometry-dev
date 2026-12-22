import IGBlueprint.Lib.N61_4FinDefs
import IGBlueprint.Lib.N52_1FinBoxA
import IGBlueprint.Lib.N52_1FinFine
import IGBlueprint.Lib.N43_4FinPln

/-!
# Node 61.4: step 2, a contact of two rays of opposite angles

The height of a contact is an odd multiple of half the period. By the local rule 27.5 it is above `-π χ`, so that it is positive and
the contact is one-sided. **`meetStep : MeetStep`.**
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N61_4Fin

open IGBlueprint IGBlueprint.Lib.N52_1Fin IGBlueprint.Lib.N28_2Fin
open IGBlueprint.Lib.N43_2Fin (version ae_fine_half isProb_law)

/-- **A contact with an odd height is one-sided.** -/
theorem meet_of_rule {k : ℝ} (hk : flowing k) {O : Window} {f : Fld O} {a b : Passage} {s t : ℝ}
    (hr : LocalRule k (fineTest k) f a b s t) (hb : BoxRule k (fineTest k) a b s t) (pa : IsPath a) (pb : IsPath b)
    (hs : s ∈ a.I) (ht : t ∈ b.I) (hodd : ∃ i : ℤ, b.offset - a.offset = (2 * i + 1) * (π * chi k)) : Meet k a b s t := by
  have hχ : 0 < π * chi k := mul_pos Real.pi_pos (N27_5Fin.chi_pos hk)
  obtain ⟨i, hi⟩ := hodd
  have hin : ¬ a.sameIn b s t := fun h => by
    obtain ⟨j, hj⟩ := N29_11Fin.raises_of_out (pa.arc s hs) (pb.arc t ht) ((matchedOut_iff pa pb hs ht).1 (hr.1 h).2)
    rw [hi] at hj
    have h1 : (2 * (i : ℝ) + 1 + 2 * j) * (π * chi k) = 0 := by unfold period at hj; linarith
    have h2 : (2 * (i : ℝ) + 1 + 2 * j) = 0 := (mul_eq_zero.1 h1).resolve_right hχ.ne'
    have h3 : 2 * i + 1 + 2 * j = 0 := by exact_mod_cast h2
    omega
  obtain ⟨-, ⟨e, d, hd⟩, h2, -⟩ := hr.2.1 hin
  obtain ⟨h3, ⟨j, hj⟩, -, -, h4⟩ := h2 e d hd
  have hpos : 0 < e.sign * d := by
    have hlow : -π * chi k < e.sign * d := h3.1
    rw [hi] at hj
    unfold period at hj
    obtain ⟨n, hn⟩ : ∃ n : ℤ, e.sign * d = (2 * n + 1) * (π * chi k) := by
      cases e
      · refine ⟨-(i + j) - 1, ?_⟩
        show (-1 : ℝ) * d = _
        rw [hj]; push_cast; ring
      · refine ⟨i + j, ?_⟩
        show (1 : ℝ) * d = _
        rw [hj]; push_cast; ring
    rw [hn] at hlow ⊢
    have h5 : (-1 : ℝ) < 2 * n + 1 := by
      by_contra hcon
      have := mul_le_mul_of_nonneg_right (not_lt.1 hcon) hχ.le
      linarith
    have h6 : -1 < 2 * n + 1 := by exact_mod_cast h5
    have h7 : (0 : ℝ) < 2 * n + 1 := by
      have : 0 < 2 * n + 1 := by omega
      exact_mod_cast this
    exact mul_pos h7 hχ
  obtain ⟨hon, hno⟩ := h4.1 hpos
  refine ⟨e, hon, fun δ hδ => ?_⟩
  obtain ⟨g, H', C, O', s₀, s₁, t₀, t₁, τ, σ, b1, b2, b3⟩ := hb hin e hon hno δ hδ
  refine ⟨g, H', C, O', s₀, s₁, t₀, t₁, τ, σ, b1, b2 e b1 ?_, b3⟩
  have h5 := (h2 _ _ b3.2.2.2.2.2.2.2.2.2.2.2.2).1.2
  rwa [lp_range hk] at h5

/-- The offsets of the two rays. -/
theorem odd_gap {k : ℝ} (z z' : ℂ) (γ δ : Ray) (s : Side) :
    ∃ i : ℤ, (Passage.fromRay hWin z' δ (.flow k 0 0) s.opp.θ 0).offset -
      (Passage.fromRay hWin z γ (.flow k 0 0) s.θ 0).offset = (2 * i + 1) * (π * chi k) := by
  show ∃ i : ℤ, (-s.opp.θ * chi k - (0 : ℤ) * (Seed.flow k 0 0).r) - (-s.θ * chi k - (0 : ℤ) * (Seed.flow k 0 0).r) = _
  cases s
  · refine ⟨0, ?_⟩
    show (-(-(1 : ℝ) * π / 2) * chi k - (0 : ℤ) * _) - (-(-(-1 : ℝ) * π / 2) * chi k - (0 : ℤ) * _) = _
    push_cast; ring
  · refine ⟨-1, ?_⟩
    show (-(-(-1 : ℝ) * π / 2) * chi k - (0 : ℤ) * _) - (-(-(1 : ℝ) * π / 2) * chi k - (0 : ℤ) * _) = _
    push_cast; ring

/-- **Step 2.** -/
theorem meetStep : MeetStep := by
  intro k b z z' e hk hb hz hz'
  have hP := isProb_law hk hb
  have hlaw : (Background.proper hWin b.mean).law = b.law := ite_eq_right N43_1Fin.half_greenian.2.1
  have hid : HasLawOn b.law (id : HField → HField) (Background.proper hWin b.mean).law :=
    ⟨aemeasurable_id, by rw [hlaw]; exact Measure.map_id⟩
  have hT := typical_fine (fineGates hk)
  -- all small sheets
  have key : ∀ (m n : ℕ) (N M : ℤ), ∀ᵐ h ∂b.law,
      let q := TopologicalSpace.denseSeq ℂ m
      ball q (1 / ((n : ℝ) + 1)) ⊆ H → z ∉ ball q (1 / ((n : ℝ) + 1)) → z' ∉ ball q (1 / ((n : ℝ) + 1)) →
      ∀ s t : ℝ,
        let A := rayAt k b z e.θ h 0
        let B := rayAt k b z' e.opp.θ h 0
        A.freshAt B s t → A.pos s ∈ points (ballWin q (1 / ((n : ℝ) + 1))) →
        (discSheet z q N).marked hWin (halfRay k e.θ b z h) s 0 → (discSheet z' q M).marked hWin (halfRay k e.opp.θ b z' h) t 0 →
          LocalRule k (fineTest k) ((discSheet z q N).field (ballWin q (1 / ((n : ℝ) + 1))) (.flow k 0 0) h) A B s t ∧
            BoxRule k (fineTest k) A B s t := by
    intro m n N M
    set q := TopologicalSpace.denseSeq ℂ m
    have hρ : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    by_cases hc : ball q (1 / ((n : ℝ) + 1)) ⊆ H ∧ z ∉ ball q (1 / ((n : ℝ) + 1)) ∧ z' ∉ ball q (1 / ((n : ℝ) + 1))
    · have hle : ballWin q (1 / ((n : ℝ) + 1)) ≤ hWin := fun w hw => hc.1 (by
        have hw' : w ∈ points (ballWin q (1 / ((n : ℝ) + 1))) := hw
        rwa [ballWin, N25_2.points_ballWin] at hw')
      have ha : OnSheet b.law k (.proper hWin b.mean) (.flow k 0 0) e.θ id (halfRay k e.θ b z) (ballWin q (1 / ((n : ℝ) + 1)))
          (discSheet z q N) := ⟨N26_1Fin.flow_good k hk, rfl, N43_1Fin.half_fits hb, hid, (version hk hb hz).2, hle,
            discSheet_over hρ hc.2.1 N⟩
      have hb' : OnSheet b.law k (.proper hWin b.mean) (.flow k 0 0) e.opp.θ id (halfRay k e.opp.θ b z')
          (ballWin q (1 / ((n : ℝ) + 1))) (discSheet z' q M) := ⟨N26_1Fin.flow_good k hk, rfl, N43_1Fin.half_fits hb, hid,
            (version hk hb hz').2, hle, discSheet_over hρ hc.2.2 M⟩
      filter_upwards [N27_5Closed.n27_5 b.law k (ballWin q (1 / ((n : ℝ) + 1))) (.proper hWin b.mean) (.proper hWin b.mean)
          (.flow k 0 0) (.flow k 0 0) (discSheet z q N) (discSheet z' q M) e.θ e.opp.θ id id (halfRay k e.θ b z)
          (halfRay k e.opp.θ b z') hk hP ha hb' _ hT,
        fresh_boxes hk b.law (ballWin q (1 / ((n : ℝ) + 1))) (.proper hWin b.mean) (.proper hWin b.mean)
          (.flow k 0 0) (.flow k 0 0) (discSheet z q N) (discSheet z' q M) e.θ e.opp.θ id id (halfRay k e.θ b z)
          (halfRay k e.opp.θ b z') hP ha hb' _ hT] with h h1 h2
      intro q' _ _ _ s t A B h3 h4 h5 h6
      have e1 : ∀ l : Sheet, l.field (ballWin q (1 / ((n : ℝ) + 1))) (.flow k 0 0) h = restrictField _ h := fun l =>
        flow_field hk.1 l _ h
      exact ⟨h1 ((e1 _).trans (e1 _).symm) 0 0 s t h3 h4 h5 h6, h2 ((e1 _).trans (e1 _).symm) 0 0 s t h3 h4 h5 h6⟩
    · exact ae_of_all _ fun h h1 h2 h3 => absurd ⟨h1, h2, h3⟩ hc
  simp only [← ae_all_iff] at key
  filter_upwards [key, ae_fine_half (θ := e.θ) hk hb hz, ae_fine_half (θ := e.opp.θ) hk hb hz'] with h h1 hx hy s t A B hfr hH hvz hvw
  refine ⟨0, 0, ?_⟩
  set v := (A 0).pos s with hv
  obtain ⟨r, hr, hrH⟩ := Metric.isOpen_iff.1 QuantumZipper.isOpen_H v hH
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show 0 < min r (min (dist v z) (dist v z')) / 2 by
    have := dist_pos.2 hvz; have := dist_pos.2 hvw; positivity)
  have hρ : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  obtain ⟨q, hq, m, rfl⟩ := Metric.dense_iff.1 (TopologicalSpace.denseRange_denseSeq ℂ) v _ hρ
  have hvq : v ∈ ball (TopologicalSpace.denseSeq ℂ m) (1 / ((n : ℝ) + 1)) := by
    rw [mem_ball, dist_comm]; exact hq
  have m1 : min r (min (dist v z) (dist v z')) ≤ r := min_le_left _ _
  have m2 : min r (min (dist v z) (dist v z')) ≤ dist v z := (min_le_right _ _).trans (min_le_left _ _)
  have m3 : min r (min (dist v z) (dist v z')) ≤ dist v z' := (min_le_right _ _).trans (min_le_right _ _)
  have hfar : ∀ u : ℂ, 1 / ((n : ℝ) + 1) < dist v u / 2 → u ∉ ball (TopologicalSpace.denseSeq ℂ m) (1 / ((n : ℝ) + 1)) :=
    fun u h2 h3 => by
      rw [mem_ball] at h3 hvq
      have := dist_triangle_right v u (TopologicalSpace.denseSeq ℂ m)
      linarith
  have hball : ball (TopologicalSpace.denseSeq ℂ m) (1 / ((n : ℝ) + 1)) ⊆ H := fun u hu => hrH (by
    rw [mem_ball] at hu hvq ⊢
    have := dist_triangle_right u v (TopologicalSpace.denseSeq ℂ m)
    linarith)
  have hzb := hfar z (hn.trans_le (by linarith))
  have hwb := hfar z' (hn.trans_le (by linarith))
  have hsA : s ∈ N25_6Fin.Alive (around hWin z) (halfRay k e.θ b z h) := by
    obtain ⟨d, hd, h2, -⟩ := hfr.1.1; exact h2 ⟨by linarith, by linarith⟩
  have htA : t ∈ N25_6Fin.Alive (around hWin z') (halfRay k e.opp.θ b z' h) := by
    obtain ⟨d, hd, h2, -⟩ := hfr.2.1.1; exact h2 ⟨by linarith, by linarith⟩
  have hmem : v ∈ points (ballWin (TopologicalSpace.denseSeq ℂ m) (1 / ((n : ℝ) + 1))) := by
    rw [ballWin, N25_2.points_ballWin]; exact hvq
  obtain ⟨N, hN⟩ := exists_marked hρ hzb hx hsA
    (by rw [hx.atPoint_eq (p := .flow k 0 0) (θ := e.θ) (j := 0) hsA]; exact hmem) 0
  obtain ⟨M, hM⟩ := exists_marked hρ hwb hy htA
    (by rw [hy.atPoint_eq (p := .flow k 0 0) (θ := e.opp.θ) (j := 0) htA]; exact hfr.2.2 ▸ hmem) 0
  obtain ⟨r1, r2⟩ := h1 m n N M hball hzb hwb s t hfr hmem hN hM
  exact meet_of_rule hk r1 r2 hx.isPath hy.isPath hsA htA (odd_gap _ _ _ _ _)

end IGBlueprint.Lib.N61_4Fin
