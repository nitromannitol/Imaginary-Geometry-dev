import IGBlueprint.Lib.N78_MxhRdg
import IGBlueprint.Lib.N78_MxhHed

/-!
# Node 78.1, `MarkStep`: the readings of the inner edge, of the held crossing and of the walls of a lens

`edge_stub`: the inner edge is read on the first path. `held_read`: the held crossing is read on the held path. `wall_arc`: the real points of the chart of a
lens are on the two copies of the held line. `head_arc`: the head of the chord is on the line of the moving path.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N78_Myn
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib IGBlueprint.E3 IGBlueprint.Lib.N77_2Fin
open IGBlueprint.Lib.N78_Mxh (Gd Cut)
open IGBlueprint.Lib.N78_Muf
open IGBlueprint.Lib.N29_5Fin (lineArc)
open IGBlueprint.Lib.N77_5Second (Span pl)
open IGBlueprint.Lib.N77_5FinFst.Len (ChT inv)
open IGBlueprint.Lib.N78_Mxt (lf)

attribute [-instance] IGBlueprint.curveTopology

local notation "J" => unitInterval

variable {p : PairParameters} {s : ℝ} {m : ℕ} {x : DirectedPair} {I : AnnularCut} {B : DirectedPair} {D₀ : Chamber}

/-- **The inner edge is read on the first path.** -/
theorem edge_stub (hg : Gd p s true x) (hC : Cut p s true m x I B D₀) (y : ℝ) : I.logPoint ((y : ℂ) * Complex.I) ∈ x.1.trace := by
  have h2π : 0 < fullTurn := by unfold fullTurn; positivity
  have hst : I.stub.trace ⊆ x.1.trace := by
    obtain ⟨hgm, -⟩ := N78_OlfFin.clock_of (cuts_of_ordered hg.lifts).1 hg.lifts.1
    obtain ⟨u, hu, e⟩ := N77_5RayMeas.prefix_nonempty hgm s
    rw [hC.stub, show orderedPrefix x.1 s = (coordinateRay x.1).prefixTo s from rfl, ← e, N15_1.trace_part _ le_rfl hu.1 hu.2]
    exact image_mono (Icc_subset_Icc_right hu.2)
  obtain ⟨m₁, m₂, ⟨-, -, -, h1⟩, ⟨-, -, -, h2⟩, -⟩ := hC.mark
  obtain ⟨k, hk, -⟩ := existsUnique_sub_zsmul_mem_Ico h2π y I.driver
  have hk : y - k • fullTurn ∈ Ico I.driver (I.driver + fullTurn) := hk
  have e : I.logPoint ((y : ℂ) * Complex.I) = I.logPoint (((y - k • fullTurn : ℝ) : ℂ) * Complex.I) := by
    rw [← I.logPoint_deck k (((y - k • fullTurn : ℝ) : ℂ) * Complex.I)]
    congr 1
    unfold deck; push_cast [zsmul_eq_mul]; ring
  rw [e]
  apply hst
  rcases le_total (y - k • fullTurn) I.force with h | h
  · obtain ⟨a1, a2⟩ := h1 _ ⟨hk.1, h⟩
    rw [a2]; exact ⟨_, a1, rfl⟩
  · obtain ⟨a1, a2⟩ := h2 _ ⟨h, hk.2.le⟩
    rw [a2]; exact ⟨_, a1, rfl⟩

/-- **The held crossing is read on the held path.** -/
theorem held_read (hg : Gd p s true x) (hC : Cut p s true m x I B D₀) {w : ℂ} (hw : pt w ∈ B.2.trace) : I.logPoint w ∈ x.2.trace := by
  obtain ⟨tail1, tail2⟩ := N78_Mxh.tails hC.marked hC.mark hg.first hg.second hg.lifts hC.cross hg.safe.1 hg.safe.2
  obtain ⟨-, β, θ, r₁, r₂, R⟩ := N78_Mwc.roles hC.marked hC.sep hC.mark hg.first hg.second hC.stub hg.tip hg.lifts hC.cross tail1 tail2
  obtain ⟨v, hv, e⟩ := hw
  obtain ⟨u, hu, rfl⟩ := R.ride.onto hv
  rw [R.ride.run u hu] at e
  obtain rfl : β u = w := OnePoint.coe_injective e
  rw [R.lift.reads u hu]
  obtain ⟨a1, a2, a3⟩ := R.lift.times
  exact ⟨_, ⟨by nlinarith [hu.1, hu.2], by nlinarith [hu.1, hu.2]⟩, rfl⟩

/-- **The real points of the chart of a lens** are on a line of the held path. -/
theorem wall_arc (hg : Gd p s true x) {n : ℕ} (hn : n ∈ lensIdx x.2) (σ : Side) : ∃ a : Passage, a.lifts x.2 ∧
    ∀ y ∈ σ.ray, ∃ u ∈ J, (lensAt x.2 n).chart (realPt y) = pt (lineArc a.pos u) := by
  have ho : N78_Mxt.Ov x.2 x.1 := hg.moves.lifts
  have hin : (lensAt x.2 n).incident (heldLift x.2) ((heldLift x.2).translate 1) := (N78_Mxt.Lf_inc (⟨n, hn⟩ : lensIdx x.2)).1
  obtain ⟨hv, -, w1, w2, w3, w4⟩ := hin
  have T := N78_Mxt.trip ho
  have hl : (heldLift x.2).lifts x.2 := ho.1
  have key : ∀ a : Passage, a.line → a.packedLine.precedes (lensAt x.2 n).entry (lensAt x.2 n).exit →
      (a.packedLine.between (lensAt x.2 n).entry (lensAt x.2 n).exit).openTrace = bank (lensAt x.2 n).chart σ →
      ∀ y ∈ σ.ray, ∃ u ∈ J, (lensAt x.2 n).chart (realPt y) = pt (lineArc a.pos u) := fun a ha h1 h2 y hy => by
    obtain ⟨u, v, S⟩ := N77_5Second.exists_span hv ha h1
    have h3 : (lensAt x.2 n).chart (realPt y) ∈ bank (lensAt x.2 n).chart σ := ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    rw [← h2, (N77_5Second.between_span ha S).2] at h3
    obtain ⟨_, ⟨q, hq, rfl⟩, e⟩ := h3
    exact ⟨q, ⟨S.s0.1.trans hq.1.le, hq.2.le.trans S.t1.2⟩, e.symm⟩
  cases σ
  · exact ⟨(heldLift x.2).translate 1, trans_lifts hl 1, key _ T.hc w2 w4⟩
  · exact ⟨heldLift x.2, hl, key _ T.ha w1 w3⟩

/-- **The head of the chord is on the line of the moving path.** -/
theorem head_arc (hg : Gd p s true x) {n : ℕ} (hn : n ∈ lensIdx x.2) {s' t' v : ℝ} {χ : ℝ → ℝ} (S : Span (lensAt x.2 n) (lf x.2 x.1) s' t')
    (hχ : ChT (lensPart x.2 (lensAt x.2 n) x.1) (lensAt x.2 n) (lf x.2 x.1) s' t' χ) (hv : v ∈ J) {q : Sph}
    (hq : q ∈ ((lensPart x.2 (lensAt x.2 n) x.1).part 0 v).trace) : ∃ u ∈ J, (lensAt x.2 n).chart q = pt (lineArc (lf x.2 x.1).pos u) := by
  have ho : N78_Mxt.Ov x.2 x.1 := hg.moves.lifts
  set i : lensIdx x.2 := ⟨n, hn⟩
  rw [N15_1.trace_part _ le_rfl hv.1 hv.2] at hq
  obtain ⟨r, hr, rfl⟩ := hq
  obtain ⟨τ, hτ, rfl⟩ := hχ.surj r ⟨hr.1, hr.2.trans hv.2⟩
  refine ⟨τ, ⟨S.s0.1.trans hτ.1, hτ.2.trans S.t1.2⟩, ?_⟩
  rw [hχ.run τ hτ]
  exact (N77_5FinFst.Len.inv_spec (N78_Mxt.Lf_inc i).1.1 (N77_5Second.span_room (N78_Mxt.trip ho).hb S (N78_Mxt.crs ho i) hτ)).2

end IGBlueprint.Lib.N78_Myn
