import IGBlueprint.Lib.N5_3FinShore
import IGBlueprint.Lib.N15_1Same
import InteractingSLE.Spec.Supplement.SB4SewSides
import InteractingSLE.Spec.Supplement.S9BTransfer
import InteractingSLE.Spec.RealContact.TermOrder
import InteractingSLE.Spec.AuditFix.FrontierTopology

/-!
# The passage of an ordered chord through the pockets of its left neighbour (deterministic part)

`L` and `R` are proper chords from `0` with `L` to the left of `R`, and the times at which `R` is in the
open half-plane and off `L` are dense. For each pocket `p` to the right of `L`, `R` is at the entry and the
exit of `p` at two times `e < l`, and `(e, l)` is exactly the set of times at which `R` is in the pocket, on
its base or on the open arc of `L`.
-/

set_option autoImplicit false

noncomputable section

open Set Filter Topology Metric
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.ExtYu

open IGBlueprint IGBlueprint.Lib.N5_3Fin IGBlueprint.Lib.N6_6Region IGBlueprint.Lib.N15_1
open InteractingSLE (closedLeftSide seedRayClosure leftSideOf rightSideOf)
open InteractingSLE.Supp9B (IsProperCurve closedRightSide)
open N3_2 (heightOf height_real height_infty real_height_lt)

theorem ptInj : Function.Injective pt := OnePoint.coe_injective
theorem ptCont : Continuous pt := OnePoint.continuous_coe
theorem ptOpen : IsOpenMap pt := OnePoint.isOpenEmbedding_coe.isOpenMap
theorem pt_ne (z : ℂ) : pt z ≠ pole := OnePoint.coe_ne_infty z

/-- `L` is the chord `c`, `R` is a chord to its right, and `R` is off `L` and off the real line at a dense
set of times. -/
structure Pair (c : Curve) (L R : ℝ≥0 → ℂ) : Prop where
  good : Good c
  comps : ∀ A, IsComp (H \ c.finiteTrace) A → ∃ p : Pocket, p.ofChord c ∧ A = points p.dom
  tr : c.finiteTrace = range L
  hL : IsProperCurve L
  hL0 : L 0 = 0
  hR : IsProperCurve R
  hR0 : R 0 = 0
  ord : range L ⊆ closedLeftSide R
  gen : ∀ a b : ℝ≥0, a < b → ∃ t ∈ Ioo a b, R t ∈ H \ range L

namespace Pair

variable {c : Curve} {L R : ℝ≥0 → ℂ} {p q : Pocket} (S : Pair c L R)
include S

theorem mem_trace {z : ℂ} : pt z ∈ c.trace ↔ z ∈ range L := by rw [← S.tr]; rfl

theorem L0 : (L 0).im = 0 := by rw [S.hL0]; rfl
theorem R0 : (R 0).im = 0 := by rw [S.hR0]; rfl

theorem im_nonneg (t : ℝ≥0) : 0 ≤ (R t).im := S.hR.2.2.1 t

/-- Nonnegative real points of `L` are on `R`. -/
theorem mem_R {x : ℝ} (hx : 0 ≤ x) (h : (x : ℂ) ∈ range L) : (x : ℂ) ∈ range R := by
  rcases hx.eq_or_lt with h0 | h0
  · exact ⟨0, by rw [S.hR0, ← h0]; rfl⟩
  · exact InteractingSLE.RealContact.Term.mem_range_of_mem_closedLeftSide S.hR S.R0 (by rw [S.hR0]; exact h0) (S.ord h)

theorem ordR : range R ⊆ closedRightSide L :=
  InteractingSLE.Supp9B.range_subset_closedRightSide S.hR S.hL S.R0 S.L0
    (by rw [S.hR0, S.hL0]) S.ord

/-- Negative real points of `R` are on `L`. -/
theorem mem_L {x : ℝ} (hx : x < 0) (h : (x : ℂ) ∈ range R) : (x : ℂ) ∈ range L :=
  InteractingSLE.RealContact.Term.mem_range_of_mem_closedRightSide S.hL S.L0 (by rw [S.hL0]; exact hx) (S.ordR h)

/-- Off `L` the curve `R` is in pockets to the right. -/
theorem side_right (hq : q.ofChord c) {z : ℂ} (hz : z ∈ range R) (hzq : z ∈ points q.dom) : q.side = .right := by
  by_contra hs
  have hs : q.side = .left := by
    rcases h : q.side with _ | _
    · rfl
    · exact absurd h hs
  have hd := dom_in hq (mem_image_of_mem pt hzq)
  have hzH : z ∈ H := by obtain ⟨w, hw, he⟩ := hd.1; exact ptInj he ▸ hw
  have hzL : z ∉ range L := fun h => hd.2 (S.mem_trace.2 h)
  have hR : z ∈ rightSideOf (range L) := by
    rw [InteractingSLE.Theorem14.SB.rightSideOf_range_eq_inter_H S.hL S.hL0]
    refine ⟨?_, hzH⟩
    rcases S.ordR hz with h | h
    · exact h
    · rcases h with h | h
      · exact absurd h hzL
      · have : z.im ≤ 0 := by have := h.2; rwa [S.L0] at this
        exact absurd hzH (not_lt.2 this)
  refine Set.disjoint_left.1 (InteractingSLE.AuditFix.Frontier.disjoint_leftSideOf_rightSideOf_range S.hL S.hL0) ?_ hR
  refine ⟨⟨hzH, hzL⟩, ?_⟩
  have hu : (-1 : ℝ) ∈ q.side.ray := by rw [hs]; show (0:ℝ) < -1 * -1; norm_num
  have hb := base_coord hq hu
  have hx := (coord_base hq hu).2.2
  refine ⟨q.atReal (-1), ?_, fun h => Set.disjoint_left.1 hq.2.2.2.2.2.2.1 hb (S.mem_trace.2 h), ?_⟩
  · rw [hs] at hx; have : (0:ℝ) < -1 * q.atReal (-1) := hx; linarith
  · have hcl := base_closure hq hb
    obtain ⟨z₁, hz₁, he⟩ := hq.2.2.2.1
    have hzc : points q.dom = connectedComponentIn (H \ range L) z := by
      rw [he, S.tr] at hzq ⊢; exact connectedComponentIn_eq hzq
    have : ((q.atReal (-1) : ℝ) : ℂ) ∈ closure (points q.dom) := by
      rw [OnePoint.isOpenEmbedding_coe.isInducing.closure_eq_preimage_closure_image]; exact hcl
    rwa [hzc] at this

/-! ### Entry and exit times -/

/-- `R` is at the entry of `p` at time `e` and at its exit at time `l` (at the end if `l = ∞`). -/
structure Times (R : ℝ≥0 → ℂ) (p : Pocket) (e : ℝ≥0) (l : ℝ≥0∞) : Prop where
  lt : (e : ℝ≥0∞) < l
  entry : p.entry = pt (R e)
  exit_top : l = ⊤ → p.exit = pole
  exit : ∀ v : ℝ≥0, l = v → p.exit = pt (R v)

omit S in
theorem entry_eq (hp : p.ofChord c) : p.entry = c.run p.first := chart_zero hp
omit S in
theorem exit_eq (hp : p.ofChord c) : p.exit = c.run p.last := chart_pole hp

/-- A contact of `c` with the closed positive ray is the end or a point of `R`. -/
theorem contact_R {t : ℝ} (ht : t ∈ contacts .right c) : c.run t = pole ∨ ∃ r, c.run t = pt (R r) := by
  rcases shore_cases ht.2 with h | ⟨x, hx, h⟩
  · exact Or.inl h
  · obtain ⟨r, hr⟩ := S.mem_R (by simpa [Side.sign] using hx) (S.mem_trace.1 (show realPt x ∈ c.trace from h ▸ mem_image_of_mem c.run ht.1))
    exact Or.inr ⟨r, by rw [h, hr]; rfl⟩

theorem goodR : Good (chordOf S.hR) := ⟨chordOf_simple S.hR, chordOf_halfChord S.hR S.hR0⟩

theorem time_lt {s t : ℝ≥0} (hs : pt (R s) ∈ shore .right) (ht : pt (R t) ∈ shore .right)
    (h : heightOf (pt (R s)) < heightOf (pt (R t))) : s < t := by
  have key : ∀ r : ℝ≥0, (chordOf S.hR).run (N4_3Rep.Phi (chordRaw S.hR) (tauI r)) = pt (R r) := fun r => by
    rw [chord_run_phi, chordRaw_tau]
  have hmem : ∀ r : ℝ≥0, pt (R r) ∈ shore .right →
      (N4_3Rep.Phi (chordRaw S.hR) (tauI r) : ℝ) ∈ contacts .right (chordOf S.hR) := fun r hr =>
    ⟨Subtype.prop _, by rw [mem_preimage, key]; exact hr⟩
  have h1 := (contact_order (σ := .right) S.goodR).lt_iff_lt (hmem s hs) (hmem t ht)
  simp only [Function.comp_apply, key] at h1
  exact tau_strictMono.lt_iff_lt.1 ((phi_strictMono S.hR).lt_iff_lt.1 (h1.1 h))

theorem exists_times (hp : p.ofChord c) (hs : p.side = .right) : ∃ e l, Times R p e l := by
  have hc := left_contacts hp hs
  have hlt := contact_order S.good hc.1 hc.2 hp.2.1
  simp only [Function.comp_apply] at hlt
  rcases S.contact_R hc.1 with h | ⟨e, he⟩
  · rw [h, height_infty] at hlt
    rcases shore_cases hc.2.2 with h' | ⟨x, -, h'⟩
    · rw [h', height_infty] at hlt; exact absurd hlt (lt_irrefl _)
    · rw [h'] at hlt; exact absurd hlt (not_lt.2 (real_height_lt x).le)
  · rcases S.contact_R hc.2 with h' | ⟨l, hl⟩
    · exact ⟨e, ⊤, ENNReal.coe_lt_top, (entry_eq hp).trans he, fun _ => (exit_eq hp).trans h',
        fun v hv => absurd hv.symm ENNReal.coe_ne_top⟩
    · refine ⟨e, l, ENNReal.coe_lt_coe.2 (S.time_lt (he ▸ hc.1.2) (hl ▸ hc.2.2) (by rwa [he, hl] at hlt)),
        (entry_eq hp).trans he, fun h => absurd h ENNReal.coe_ne_top, fun v hv => ?_⟩
      rw [← ENNReal.coe_injective hv]; exact (exit_eq hp).trans hl

end Pair

end IGBlueprint.Lib.ExtYu
