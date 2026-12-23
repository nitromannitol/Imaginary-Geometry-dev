import IGBlueprint.Lib.N37_4FinPsC
import IGBlueprint.Lib.N37_4FinGrpGl
import IGBlueprint.Lib.N37_4FinDec

/-!
# Node 37.4: the second ray between the two lines of the first ray

`Duo U a q T t₁ e k`: a ray of the plane which is the first ray up to `T`, and a line between its two lines which is the second ray up to `t₁`.
`Hit U a q w σ`: the second ray visits the pinch `w` at the time `σ`. `Two.closed_iff`, `Two.last_iff`: the second ray is in a face exactly
between its visits of the opening and of the closing. `Two.dense`: it is off the first ray at a dense set of times.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open InteractingSLE.WangWu (jordanIn)

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N25_6Fin IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin IGBlueprint.Lib.N29_7Fin
open IGBlueprint.Lib.N28_2Fin (low_alive)
open IGBlueprint.Lib.N29_8Geo (il il_mem il_mono lt_il il_lt)

variable {U : Window} {a q : Ray} {T t₁ s₀ s₁ r₀ r₁ s t u σ σ' : ℝ} {e : PlaneRay} {k : ℝ → ℂ} {w w' : ℝ × ℝ} {d : SlitFace} {p : Seed}

/-- **A pair of lines of the plane** which reads the two rays up to given times. -/
structure Duo (U : Window) (a q : Ray) (T t₁ : ℝ) (e : PlaneRay) (k : ℝ → ℂ) : Prop where
  m : Mate U a T e
  line : ProperLine k
  lo : Below e.tipLog k
  hi : Below k (deck 1 ∘ e.tipLog)
  dense : ∀ s t, s < t → ∃ r ∈ Ioo s t, k r ∈ Gap e.tipLog (deck 1 ∘ e.tipLog)
  live : t₁ ∈ Alive U q
  pos : ∀ t ≤ t₁, Ray.logPath U q t = k t

/-- The second ray visits the pinch `w` at the time `σ`. -/
def Hit (U : Window) (a q : Ray) (w : ℝ × ℝ) (σ : ℝ) : Prop := σ ∈ Alive U q ∧ Ray.logPath U q σ = Ray.logPath U a w.1

namespace Duo
variable (D : Duo U a q T t₁ e k)
include D

theorem at_time (hq : N28_2Fin.Fine U q) (ht : t ≤ t₁) : posAt U q t = Complex.exp (k t) := by
  have h1 := low_alive D.live ht
  rw [← D.pos t ht, hq.walks.exp_logPath h1 (hq.ne_zero h1)]

theorem mem_gap (h1 : k s ∉ range e.tipLog) (h2 : k s ∉ range (deck 1 ∘ e.tipLog)) : k s ∈ Gap e.tipLog (deck 1 ∘ e.tipLog) := by
  have hf := D.m.ln.fine.line
  have hg := D.m.ln.line'
  constructor
  · have h5 : k s ∈ upSet e.tipLog ∪ downSet e.tipLog := by rw [hf.sides'.2.2.2.1]; exact h1
    exact h5.resolve_right (D.lo.up D.line s)
  · have h5 : k s ∈ upSet (deck 1 ∘ e.tipLog) ∪ downSet (deck 1 ∘ e.tipLog) := by rw [hg.sides'.2.2.2.1]; exact h2
    exact h5.resolve_left (D.hi.down D.line s)

theorem gap_slit (h : k s ∈ Gap e.tipLog (deck 1 ∘ e.tipLog)) : Complex.exp (k s) ∈ slit e := by
  rw [slit_eq D.m.ln.fine]; exact (bijOn_gap D.m.ln.fine.line D.m.ln.below).mapsTo h

theorem slit_gap (h : Complex.exp (k s) ∈ slit e) : k s ∈ Gap e.tipLog (deck 1 ∘ e.tipLog) := by
  refine D.mem_gap ?_ ?_
  · rintro ⟨x, hx⟩
    exact h (Or.inr ⟨x, by rw [← hx, D.m.ln.fine.exp]⟩)
  · rintro ⟨x, hx⟩
    exact h (Or.inr ⟨x, by rw [← hx, D.m.ln.exp]⟩)

/-- A point of the line over a pocket is in the cell of the pocket. -/
theorem lift (P : Pck e T s₀ s₁ r₀ r₁) (h : Complex.exp (k s) ∈ reg e s₀ s₁ r₀ r₁) :
    pk (k s) ∈ jordanIn (loop e.tipLog (deck 1 ∘ e.tipLog) s₀ s₁ r₀ r₁) := by
  have h1 := D.slit_gap (P.reg_slit D.m.ln h)
  obtain ⟨w, hw, he⟩ := h
  obtain ⟨y, hy, h2⟩ := P.cell.inside_gap D.m.ln.fine.line D.m.ln.line' D.m.ln.below hw
  obtain rfl := pk_injective h2
  rw [← (bijOn_gap D.m.ln.fine.line D.m.ln.below).injOn hy h1 he]; exact hw

theorem contact (hw : pinchAt U a w) (h1 : w.1 ≤ T) (h2 : w.2 ≤ T) : e.tipLog w.1 = (deck 1 ∘ e.tipLog) w.2 := by
  rw [Function.comp_apply, ← D.m.pos _ h1, ← D.m.pos _ h2]; exact hw.2.2

theorem exists_time (h : e.tipLog s = (deck 1 ∘ e.tipLog) t) : ∃ u, k u = e.tipLog s :=
  middle_time D.m.ln.fine.line D.line D.m.ln.line' D.lo D.hi h

theorem hit_iff (h1 : w.1 ≤ T) (hu : u ≤ t₁) : Hit U a q w u ↔ k u = e.tipLog w.1 := by
  unfold Hit
  rw [D.pos u hu, D.m.pos _ h1]
  exact ⟨fun h => h.2, fun h => ⟨low_alive D.live hu, h⟩⟩

/-- Before a contact the line is in the gap, if it is off the trace up to a time after the contact. -/
theorem early_gap {T₀ : ℝ} (h : e.tipLog s = (deck 1 ∘ e.tipLog) t) (hs : s ≤ T₀) (ht : t ≤ T₀) (hu : k u = e.tipLog s) (hσ : σ ≤ u)
    (hoff : Complex.exp (k σ) ∉ e.trace T₀) : k σ ∈ Gap e.tipLog (deck 1 ∘ e.tipLog) := by
  have hf := D.m.ln.fine.line
  have hg := D.m.ln.line'
  refine D.mem_gap ?_ ?_
  · rintro ⟨x, hx⟩
    have hxT : T₀ < x := by
      by_contra! hc
      exact hoff (by rw [← hx, D.m.ln.fine.exp]; exact mem_trace_of hc)
    have h1 := (contact_lt_iff hf D.line D.lo (il_I s) (il_I u) (il_I x) (il_I σ) (by rw [arc_il, arc_il, hu]) (by rw [arc_il, arc_il, hx])).1
      (il_mono (hs.trans_lt hxT))
    exact absurd (il_mono.lt_iff_lt.1 h1) (not_lt.2 hσ)
  · rintro ⟨x, hx⟩
    have hxT : T₀ < x := by
      by_contra! hc
      exact hoff (by rw [← hx, D.m.ln.exp]; exact mem_trace_of hc)
    have h1 := (contact_lt_iff D.line hg D.hi (il_I u) (il_I t) (il_I σ) (il_I x) (by rw [arc_il, arc_il, hu, h])
      (by rw [arc_il, arc_il, hx])).2 (il_mono (ht.trans_lt hxT))
    exact absurd (il_mono.lt_iff_lt.1 h1) (not_lt.2 hσ)

/-- **The times of the line in a pocket.** -/
theorem of_reg (P : Pck e T s₀ s₁ r₀ r₁) (h : Complex.exp (k s) ∈ reg e s₀ s₁ r₀ r₁) :
    (s₀ ≠ 0 → ∃ u < s, k u = e.tipLog (lt s₀)) ∧ ∃ u, s < u ∧ k u = e.tipLog (lt s₁) := by
  have hf := D.m.ln.fine.line
  have hg := D.m.ln.line'
  have hJ := D.lift P h
  have hG := D.slit_gap (P.reg_slit D.m.ln h)
  have hoff : ∀ x, k s ≠ e.tipLog x := fun x hx => P.reg_slit D.m.ln h (Or.inr ⟨x, by rw [hx, D.m.ln.fine.exp]⟩)
  constructor
  · intro h0
    obtain ⟨hs, ht, h1⟩ := P.pinch₀ D.m.ln h0
    obtain ⟨u, hu⟩ := D.exists_time h1
    refine ⟨u, ?_, hu⟩
    by_contra! hc
    rcases hc.eq_or_lt with hc | hc
    · exact hoff _ (hc ▸ hu)
    · have h2 := (closed_before P.cell hf D.line hg D.lo D.hi h1 hu hJ hc).1
      rw [il_lt hs] at h2
      exact absurd P.cell.slt (not_lt.2 h2)
  · have h1 := P.pinch₁
    obtain ⟨u, hu⟩ := D.exists_time h1
    refine ⟨u, ?_, hu⟩
    have h2 := visited_before P.cell hf D.line hg D.lo D.hi hu hJ (by rw [il_lt ⟨P.cell.s0.trans_lt P.cell.slt, P.s1⟩])
    exact h2.lt_of_ne fun h3 => hoff _ (h3 ▸ hu)

/-- **The line is in the pocket between its visits of the opening and of the closing.** -/
theorem in_reg (P : Pck e T s₀ s₁ r₀ r₁) (h0 : s₀ ≠ 0 → ∃ u < s, k u = e.tipLog (lt s₀)) (h1 : s < u) (hu : k u = e.tipLog (lt s₁))
    (hoff : Complex.exp (k s) ∉ e.trace T) : Complex.exp (k s) ∈ reg e s₀ s₁ r₀ r₁ := by
  have hf := D.m.ln.fine.line
  have hg := D.m.ln.line'
  have hs1 : s₁ ∈ Ioo (0 : ℝ) 1 := ⟨P.cell.s0.trans_lt P.cell.slt, P.s1⟩
  have hG := D.early_gap P.pinch₁ P.st P.tt hu h1.le hoff
  obtain ⟨x₀, x₁, y₀, y₁, c, hJ, -⟩ := exists_cell hf hg D.m.ln.below hG
  have h2 := (closed_before c hf D.line hg D.lo D.hi P.pinch₁ hu hJ h1).1
  rw [il_lt hs1] at h2
  have h3 : s₀ < x₁ := by
    rcases eq_or_ne s₀ 0 with h3 | h3
    · rw [h3]; exact c.s0.trans_lt c.slt
    · by_contra! h4
      obtain ⟨u₀, hu₀, h5⟩ := h0 h3
      obtain ⟨hs, -, -⟩ := P.pinch₀ D.m.ln h3
      exact absurd (visited_before c hf D.line hg D.lo D.hi h5 hJ (by rw [il_lt hs]; exact h4)) (not_le.2 hu₀)
  obtain ⟨rfl, rfl, rfl, rfl⟩ := P.cell.eq_of_overlap hg c (c.slt.trans_le h2) h3
  exact ⟨k s, hJ, rfl⟩

end Duo
end IGBlueprint.Lib.N37_4Fin
