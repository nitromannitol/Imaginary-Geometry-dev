import IGBlueprint.Lib.N47_2FinWalStep

/-!
# Node 47.2, the two walks: the advance to the next admissible jump

`At.round`: a walk at a real point beyond which the reading is at most `-2` advances to the first jump beyond which
the reading is larger than `-2`; the number of steps is the number of jumps up to it, and the walk is then ready. If
there is no such jump, the walk ends with the whole ray.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N47_2Fin.Wal

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin
open InteractingSLE (Chart)
open InteractingSLE.PiecewiseConstantBoundaryData (jumpSet leftLim rightLim)

variable {k : ℝ} {b : Steps} {s e : Side} {f : HField} {c : Outward} {ch : Chart} {A : Set ℂ} {p : ℝ}
  {u : BoundaryPlan} {θ : ℝ}

/-- The number of jumps beyond `p` and not beyond `q`. -/
def jumps (b : Steps) (s : Side) (p q : ℝ) : ℕ :=
  ((jumpSet b.value b.changes).filter fun x => s.sign * p < s.sign * x ∧ s.sign * x ≤ s.sign * q).card

theorem seg_union {p q r : ℝ} (h1 : s.sign * p ≤ s.sign * q) (h2 : s.sign * q ≤ s.sign * r) :
    seg s p q ∪ seg s q r = seg s p r := by
  unfold seg
  rw [← image_union]
  congr 1
  ext x
  constructor
  · rintro (⟨h3, h4⟩ | ⟨h3, h4⟩)
    · exact ⟨h3, h4.trans h2⟩
    · exact ⟨h1.trans h3, h4⟩
  · rintro ⟨h3, h4⟩
    rcases le_total (s.sign * x) (s.sign * q) with h5 | h5
    · exact Or.inl ⟨h3, h5⟩
    · exact Or.inr ⟨h5, h4⟩

theorem seg_tail {p q : ℝ} (h1 : s.sign * p ≤ s.sign * q) : seg s p q ∪ tail s q = tail s p := by
  unfold seg tail
  rw [← image_union]
  congr 1
  ext x
  constructor
  · rintro (⟨h3, -⟩ | h3)
    · exact h3
    · exact h1.trans h3
  · intro h3
    rcases le_total (s.sign * x) (s.sign * q) with h5 | h5
    · exact Or.inl ⟨h3, h5⟩
    · exact Or.inr h5

theorem recenter_twice (ch : Chart) (x y : ℂ) : (ch.recenter (ch.1 x).re).recenter ((ch.recenter (ch.1 x).re).1 y).re =
    ch.recenter (ch.1 y).re := by
  have h1 : ((ch.recenter (ch.1 x).re).1 y).re = (ch.1 y).re - (ch.1 x).re := by
    show (ch.1 y - (((ch.1 x).re : ℝ) : ℂ)).re = _
    rw [Complex.sub_re, Complex.ofReal_re]
  rw [h1]
  unfold Chart.recenter
  refine Prod.ext (funext fun z => ?_) (Prod.ext (funext fun z => ?_) rfl)
  · show ch.1 z - (((ch.1 x).re : ℝ) : ℂ) - (((ch.1 y).re - (ch.1 x).re : ℝ) : ℂ) = ch.1 z - (((ch.1 y).re : ℝ) : ℂ)
    push_cast
    ring
  · show ch.2.1 (z + (((ch.1 y).re - (ch.1 x).re : ℝ) : ℂ) + (((ch.1 x).re : ℝ) : ℂ)) = ch.2.1 (z + (((ch.1 y).re : ℝ) : ℂ))
    push_cast
    ring_nf

/-- A walk just after an advance to an admissible point is ready. -/
theorem At.ready (h : At k b s f c ch A p) (hk : flowing k) (hb : b.valid) (hst : St k b [foreverTurn θ s] c)
    (h1 : -2 < outRead k b θ s p)
    (h2 : ∀ᶠ y in 𝓝[far s.opp 0] (0 : ℝ), c.state.chart (realPt y) ∈ c.state.past.trace) : (c.state.turn k θ).ready := by
  obtain ⟨hf, -⟩ := hst.live h.live
  refine ready_iff.2 ⟨turnW_ordered hf.ord _, fun e => ?_⟩
  by_cases he : e = s
  · subst he
    rw [h.read hk.1 hb hf θ]
    exact h1
  · have he' : e = s.opp := by cases e <;> cases s <;> simp_all [Side.opp]
    subst he'
    exact back_read hk hf (i := foreverTurn θ s) (List.mem_singleton_self _) h2

/-- **The advance to the next admissible jump.** -/
theorem At.round (hk : flowing k) (hb : b.valid) {h : HField} (hp : Path k b [foreverTurn θ s] h) :
    ∀ (N m : ℕ) (ch : Chart) (A : Set ℂ) (p : ℝ),
      ((jumpSet b.value b.changes).filter fun x => s.sign * p < s.sign * x).card = N →
      At k b s f (Outward.atStage k b [foreverTurn θ s] h m) ch A p → outRead k b θ s p ≤ -2 →
      ((∀ x ∈ far s p, x ∈ jumpSet b.value b.changes → outRead k b θ s x ≤ -2) ∧
        ∃ n, (Outward.atStage k b [foreverTurn θ s] h n).state.done = true ∧
          (Outward.atStage k b [foreverTurn θ s] h n).state.past.finiteTrace = A ∪ tail s p ∧
          acts (Outward.atStage k b [foreverTurn θ s] h n).log = acts (Outward.atStage k b [foreverTurn θ s] h m).log) ∨
      ∃ q ∈ far s p, q ∈ jumpSet b.value b.changes ∧ -2 < outRead k b θ s q ∧
        (∀ x ∈ far s p, x ∈ jumpSet b.value b.changes → s.sign * x < s.sign * q → outRead k b θ s x ≤ -2) ∧
        At k b s f (Outward.atStage k b [foreverTurn θ s] h (m + jumps b s p q)) (ch.recenter (ch.1 q).re) (A ∪ seg s p q) q ∧
        ((Outward.atStage k b [foreverTurn θ s] h (m + jumps b s p q)).state.turn k θ).ready ∧
        acts (Outward.atStage k b [foreverTurn θ s] h (m + jumps b s p q)).log =
          acts (Outward.atStage k b [foreverTurn θ s] h m).log := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro m ch A p hN hat hbad
    rcases hat.walk hk hb (hp.st m) hbad with ⟨h1, h2, h3, h4⟩ | ⟨q, h1, h2, h3, h4, h5, h6⟩
    · rw [← atStage_succ] at h2 h3 h4
      exact Or.inl ⟨fun x hx hj => absurd hj (h1 x hx), m + 1, h2, h3, h4⟩
    · rw [← atStage_succ] at h4 h5 h6
      have hone : jumps b s p q = 1 := by
        unfold jumps
        rw [Finset.card_eq_one]
        refine ⟨q, Finset.eq_singleton_iff_unique_mem.2 ⟨Finset.mem_filter.2 ⟨h2, h1, le_rfl⟩, fun x hx => ?_⟩⟩
        obtain ⟨h7, h8, h9⟩ := Finset.mem_filter.1 hx
        exact mul_left_cancel₀ (N7_3Fin.sign_ne s) (le_antisymm h9 (h3 x h8 h7))
      by_cases hq : -2 < outRead k b θ s q
      · right
        refine ⟨q, h1, h2, hq, fun x hx hj hlt => absurd hlt (not_lt.2 (h3 x hx hj)), ?_⟩
        rw [hone]
        exact ⟨h4, h4.ready hk hb (hp.st _) hq h5, h6⟩
      · have hlt : ((jumpSet b.value b.changes).filter fun x => s.sign * q < s.sign * x).card < N := by
          rw [← hN]
          refine Finset.card_lt_card (Finset.ssubset_iff_of_subset (fun x hx => ?_) |>.2 ⟨q, ?_, ?_⟩)
          · obtain ⟨h7, h8⟩ := Finset.mem_filter.1 hx
            exact Finset.mem_filter.2 ⟨h7, lt_trans (show s.sign * p < s.sign * q from h1) h8⟩
          · exact Finset.mem_filter.2 ⟨h2, h1⟩
          · exact fun h7 => lt_irrefl _ (Finset.mem_filter.1 h7).2
        have hcase : ∀ x ∈ far s p, x ∈ jumpSet b.value b.changes → x = q ∨ x ∈ far s q := fun x hx hj => by
          rcases (h3 x hx hj).eq_or_lt with h7 | h7
          · exact Or.inl (mul_left_cancel₀ (N7_3Fin.sign_ne s) h7.symm)
          · exact Or.inr h7
        have hpq : s.sign * p < s.sign * q := h1
        rcases ih _ hlt (m + 1) _ _ q rfl h4 (not_lt.1 hq) with ⟨a1, n, a2, a3, a4⟩ | ⟨r, a1, a2, a3, a4, a5, a6, a7⟩
        · left
          refine ⟨fun x hx hj => ?_, n, a2, ?_, a4.trans h6⟩
          · rcases hcase x hx hj with rfl | h7
            · exact not_lt.1 hq
            · exact a1 x h7 hj
          · rw [a3, union_assoc, seg_tail hpq.le]
        · right
          have hqr : s.sign * q < s.sign * r := a1
          have hcard : m + jumps b s p r = m + 1 + jumps b s q r := by
            have h7 : jumps b s p r = jumps b s p q + jumps b s q r := by
              unfold jumps
              rw [← Finset.card_union_of_disjoint]
              · congr 1
                ext x
                simp only [Finset.mem_union, Finset.mem_filter]
                constructor
                · rintro ⟨b1, b2, b3⟩
                  rcases le_or_gt (s.sign * x) (s.sign * q) with h8 | h8
                  · exact Or.inl ⟨b1, b2, h8⟩
                  · exact Or.inr ⟨b1, h8, b3⟩
                · rintro (⟨b1, b2, b3⟩ | ⟨b1, b2, b3⟩)
                  · exact ⟨b1, b2, b3.trans hqr.le⟩
                  · exact ⟨b1, hpq.trans b2, b3⟩
              · refine Finset.disjoint_left.2 fun x h8 h9 => ?_
                exact absurd (Finset.mem_filter.1 h8).2.2 (not_le.2 (Finset.mem_filter.1 h9).2.1)
            rw [h7, hone]
            ring
          refine ⟨r, hpq.trans hqr, a2, a3, fun x hx hj hxr => ?_, ?_⟩
          · rcases hcase x hx hj with rfl | h7
            · exact not_lt.1 hq
            · exact a4 x h7 hj hxr
          · rw [hcard]
            refine ⟨?_, a6, a7.trans h6⟩
            rw [recenter_twice, union_assoc, seg_union hpq.le hqr.le] at a5
            exact a5

end IGBlueprint.Lib.N47_2Fin.Wal
