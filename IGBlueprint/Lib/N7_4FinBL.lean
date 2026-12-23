import IGBlueprint.Lib.N7_4FinH
import IGBlueprint.Lib.N7_4FinK
import IGBlueprint.Lib.N10_7FinAwy
import IGBlueprint.Lib.N10_7FinRst
import IGBlueprint.Lib.N5_1Full

/-!
# Node 7.4: the first steps of a line for a word with known weights near the launch point

`miss_near`: weights at least `avoid` near the launch point: the line misses the near part of the ray.
`finish_far`: weights above `-2` near the launch point: the line does not end there.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N7_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N7_3Fin (sign_opp sign_ne sign_sq)
open InteractingSLE.Theorem14.SB.Vq (IsBadPoint wR wL)

variable {k : ℝ} {v : Word} {d : Side} {L : ℝ}

/-- The places of the marks of a side. -/
def plc (v : Word) (d : Side) : Set ℝ := range fun i : Fin (v.atSide d).length => |((v.atSide d).get i).1|

theorem finite_plc (v : Word) (d : Side) : (plc v d).Finite := finite_range _

/-- The weights are constant between the marks. -/
theorem cum_gap {p q x : ℝ} (hq : ∀ y ∈ Ioo p q, y ∉ plc v d) (hx : x ∈ Ioo p q) : v.cum d x = v.cum d p := by
  unfold Word.cum
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : (|((v.atSide d).get i).1| ≤ x) ↔ |((v.atSide d).get i).1| ≤ p := by
    refine ⟨fun h => ?_, fun h => h.trans hx.1.le⟩
    by_contra h2
    exact hq _ ⟨not_le.1 h2, h.trans_lt hx.2⟩ ⟨i, rfl⟩
  exact if_congr h1 rfl rfl

/-- **The line misses the near part of a ray with weights at least `avoid`.** -/
theorem miss_near (hk : ordinary k) (hv : v.ready) (h : ∀ z ∈ Ico 0 L, avoid k ≤ v.cum d z) :
    ∀ᵐ c ∂chordal k v, ∀ y : ℝ, 0 < d.sign * y → d.sign * y < L / 2 → realPt y ∉ c.trace := by
  have hav : -2 < avoid k := by unfold avoid; linarith [hk.1]
  have hyd : ∀ y : ℝ, y = d.sign * (d.sign * y) := fun y => by rw [← mul_assoc, sign_sq, one_mul]
  -- the marks
  have h1 : ∀ᵐ c ∂chordal k v, ∀ x ∈ plc v d ∩ Ioo 0 (L / 2), realPt (d.sign * x) ∉ c.trace := by
    refine (ae_ball_iff ((finite_plc v d).inter_of_left _).countable).2 fun x hx => ?_
    set B : ℝ := ((N10_7Fin.wts v .left).map fun x => |x|).sum + ((N10_7Fin.wts v .right).map fun x => |x|).sum with hB
    have b1 := (abs_nonneg _).trans (N10_7Fin.cum_abs v .left 0)
    have b2 := (abs_nonneg _).trans (N10_7Fin.cum_abs v .right 0)
    refine N10_7Fin.no_real hk hav (add_nonneg b1 b2) hv (fun σ z _ => ?_) hx.2.1
      fun z hz => h z ⟨hz.1, by linarith [hz.2, hx.2.2]⟩
    cases σ
    · exact (N10_7Fin.cum_abs v .left z).trans (le_add_of_nonneg_right b2)
    · exact (N10_7Fin.cum_abs v .right z).trans (le_add_of_nonneg_left b1)
  -- the intervals between the marks
  have h2 : ∀ᵐ c ∂chordal k v, ∀ p q : ℚ, 0 < (p : ℝ) → (p : ℝ) < q → (q : ℝ) < L →
      (∀ y ∈ Ioo (p : ℝ) q, y ∉ plc v d) → Disjoint c.realTrace ((fun x => d.sign * x) '' Ioo (p : ℝ) q) := by
    rw [ae_all_iff]; intro p
    rw [ae_all_iff]; intro q
    by_cases hp : 0 < (p : ℝ) ∧ (p : ℝ) < q ∧ (q : ℝ) < L ∧ ∀ y ∈ Ioo (p : ℝ) q, y ∉ plc v d
    swap
    · exact Eventually.of_forall fun c a1 a2 a3 a4 => absurd ⟨a1, a2, a3, a4⟩ hp
    obtain ⟨a1, a2, a3, a4⟩ := hp
    have ho : IsOpenMap fun x : ℝ => d.sign * x := (Homeomorph.mulLeft₀ _ (sign_ne d)).isOpenMap
    have hR : OpenReading v d ((fun x => d.sign * x) '' Ioo (p : ℝ) q) (v.cum d p) := by
      refine ⟨ho _ isOpen_Ioo, (isConnected_Ioo a2).image _ (by fun_prop), ?_, ?_⟩
      · rintro _ ⟨x, hx, rfl⟩
        show 0 < d.sign * (d.sign * x)
        rw [← hyd]; exact a1.trans hx.1
      · rintro _ ⟨x, hx, rfl⟩
        have : |d.sign * x| = x := by
          rw [abs_mul, show |d.sign| = 1 by cases d <;> simp [Side.sign], one_mul, abs_of_pos (a1.trans hx.1)]
        beta_reduce
        rw [this]
        exact cum_gap a4 hx
    filter_upwards [N5_1Full.n5_1_full k v d _ _ hk hv hR (h _ ⟨a1.le, a2.trans a3⟩)] with c hc _ _ _ _
    exact hc
  filter_upwards [h1, h2] with c h1 h2 y hy hy1 hm
  set x := d.sign * y with hx
  by_cases hxM : x ∈ plc v d
  · refine h1 x ⟨hxM, hy, hy1⟩ ?_
    rwa [hx, ← hyd]
  · have h3 : ∀ᶠ z in 𝓝 x, z ∉ plc v d := (finite_plc v d).isClosed.isOpen_compl.mem_nhds hxM
    obtain ⟨p', q', hpq, hpqs⟩ := mem_nhds_iff_exists_Ioo_subset.1
      (h3.and ((lt_mem_nhds hy).and (gt_mem_nhds (show x < L by linarith))))
    obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn (max_lt hpq.1 hy)
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (lt_min hpq.2 (show x < L by linarith))
    refine disjoint_left.1 (h2 p q ((le_max_right _ _).trans_lt hp1) (hp2.trans hq1) (hq2.trans_le (min_le_right _ _))
      fun z hz => (hpqs ⟨((le_max_left _ _).trans_lt hp1).trans hz.1,
        hz.2.trans (hq2.trans_le (min_le_left _ _))⟩).1) (show y ∈ c.realTrace from hm) ⟨x, ⟨hp2, hq1⟩, ?_⟩
    beta_reduce
    rw [hx, ← hyd]

/-- **The line does not end near the launch point.** -/
theorem finish_far (hk : ordinary k) (hv : v.ready) (h : ∀ σ : Side, ∀ z ∈ Ico 0 L, -2 < v.cum σ z) :
    ∀ᵐ c ∂chordal k v, c.finish ≠ pole → ∃ z : ℝ, c.finish = realPt z ∧ L ≤ |z| := by
  filter_upwards [N8_3Fin.ae_finish hk hv] with c hc hp
  obtain ⟨z, hz, hb⟩ := hc hp
  refine ⟨z.re, ?_, ?_⟩
  · rw [hz]; exact congrArg pt (Complex.ext (by simp) (by simpa using hb.1))
  · by_contra hn
    have hn' := not_le.1 hn
    rcases le_or_gt 0 z.re with h0 | h0
    · have h1 := (bad_side' (s := .right) hv hb (by simp [Side.sign, Side.opp, h0])).2.1 rfl
      have h2 := h .right |z.re| ⟨abs_nonneg _, hn'⟩
      refine absurd h2 (not_lt.2 (le_trans (le_of_eq ?_) h1))
      unfold wR Word.cum
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => if_congr ?_ rfl rfl
      show |v.xR i| ≤ |z.re| ↔ v.xR i ≤ z.re
      rw [abs_of_nonneg h0, abs_of_nonneg (hv.1.2.2.2 i)]
    · have h1 := (bad_side' (s := .left) hv hb (by simp [Side.sign, Side.opp, h0.le])).2.2 rfl
      have h2 := h .left |z.re| ⟨abs_nonneg _, hn'⟩
      refine absurd h2 (not_lt.2 (le_trans (le_of_eq ?_) h1))
      unfold wL Word.cum
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => if_congr ?_ rfl rfl
      show |v.xL i| ≤ |z.re| ↔ z.re ≤ v.xL i
      rw [abs_of_neg h0, abs_of_nonpos (hv.1.2.1 i)]
      exact neg_le_neg_iff

end IGBlueprint.Lib.N7_4Fin
