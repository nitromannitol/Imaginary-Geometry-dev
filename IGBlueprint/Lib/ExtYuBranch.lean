import IGBlueprint.Lib.ExtYuGeoPaste
import IGBlueprint.Lib.ExtYuThread
import IGBlueprint.Lib.N6_6Branch
import IGBlueprint.Lib.N1_1Curve

/-!
# The branch of the right chord in a pocket is a thread

The part of `R` between the entry and the exit of a right pocket, read in the chart of the pocket, is a path
from `0` to `∞` in the closed half-plane to which the clock of `ExtYuThread` applies.
-/

set_option autoImplicit false

noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.ExtYu

open IGBlueprint IGBlueprint.Lib.N5_3Fin IGBlueprint.Lib.N6_6Region IGBlueprint.Lib.N15_1

/-- The inverse chart of a pocket, on finite points. -/
def undo (p : Pocket) (z : ℂ) : ℂ := value (InverseOn p.chart (closure half) (pt z))

/-- The path `R` read in the chart of `p`. -/
def pull (p : Pocket) (R : ℝ≥0 → ℂ) (t : ℝ≥0) : ℂ := undo p (R t)

theorem mem_Hbar_iff {z : ℂ} : pt z ∈ closure half ↔ z ∈ QuantumZipper.Hbar :=
  ⟨N1_1.mem_closure_half, fun h => by
    rw [half, ← Pair.closure_pt, IGBlueprint.H, QuantumZipper.H, Complex.closure_setOfPred_lt_im]; exact h⟩

theorem ptValue {x : Sph} (hx : x ≠ pole) : pt (value x) = x := by
  obtain ⟨z, rfl⟩ := OnePoint.ne_infty_iff_exists.1 hx; rfl

/-- The points that are close to infinity. -/
theorem far_nhds (M : ℝ) : {x : Sph | x = pole ∨ M < ‖value x‖} ∈ 𝓝 pole := by
  have h1 : IsClosed (((↑) : ℂ → OnePoint ℂ) '' Metric.closedBall 0 M) :=
    OnePoint.isClosed_image_coe.2 ⟨Metric.isClosed_closedBall, isCompact_closedBall 0 M⟩
  refine mem_of_superset (h1.isOpen_compl.mem_nhds ?_) fun x hx => ?_
  · rintro ⟨z, -, h⟩; exact pt_ne z h
  · rcases eq_or_ne x pole with h | h
    · exact Or.inl h
    · refine Or.inr (not_le.1 fun h' => hx ⟨value x, ?_, ptValue h⟩)
      rwa [Metric.mem_closedBall, dist_zero_right]

section Chart

variable {c : Curve} {p : Pocket}

theorem undo_spec (hp : p.ofChord c) {z : ℂ} (hz : pt z ∈ closure (onSphere p.dom)) (hne : pt z ≠ p.exit) :
    undo p z ∈ QuantumZipper.Hbar ∧ p.chart (pt (undo p z)) = pt z := by
  obtain ⟨h1, h2⟩ := inverse_mem hp hz
  have h3 : InverseOn p.chart (closure half) (pt z) ≠ pole := fun h => hne (by rw [← h2, h]; rfl)
  refine ⟨?_, ?_⟩
  · rw [← mem_Hbar_iff, undo, ptValue h3]; exact h1
  · rw [undo, ptValue h3, h2]

theorem undo_chart (hp : p.ofChord c) {z : ℂ} (hz : z ∈ QuantumZipper.Hbar) {w : ℂ} (h : p.chart (pt z) = pt w) :
    undo p w = z := by
  rw [undo, ← h, N6_6Branch.inverse_at hp (mem_Hbar_iff.2 hz)]; rfl

theorem undo_coord (hp : p.ofChord c) {z : ℂ} (hz : pt z ∈ closure (onSphere p.dom)) (hne : pt z ≠ p.exit) :
    localCoord p.chart (undo p z) = z := by
  show value (p.chart (pt (undo p z))) = z
  rw [(undo_spec hp hz hne).2]; rfl

/-- A point of the pocket is read in the open half-plane. -/
theorem undo_mem_H (hp : p.ofChord c) {z : ℂ} (hz : z ∈ points p.dom) : undo p z ∈ QuantumZipper.H := by
  obtain ⟨x, ⟨w, hw, rfl⟩, hx⟩ := hp.2.2.2.2.1.1.1.1.2.2.1.surjOn (mem_image_of_mem pt hz)
  rw [undo_chart hp (le_of_lt (show (0:ℝ) < w.im from hw)) hx]
  exact hw

/-- A point read in the open half-plane is in the pocket. -/
theorem coord_mem (hp : p.ofChord c) {z : ℂ} (hz : z ∈ QuantumZipper.H) :
    localCoord p.chart z ∈ points p.dom ∧ p.chart (pt z) = pt (localCoord p.chart z) := by
  obtain ⟨w, hw, h⟩ := hp.2.2.2.2.1.1.1.1.2.2.1.mapsTo (mem_image_of_mem pt hz)
  have h1 : localCoord p.chart z = w := by show value (p.chart (pt z)) = w; rw [← h]; rfl
  rw [h1]; exact ⟨hw, h.symm⟩

end Chart

namespace Pair

variable {c : Curve} {L R : ℝ≥0 → ℂ} {p : Pocket} (S : Pair c L R)
include S

theorem ne_exit {e : ℝ≥0} {l : ℝ≥0∞} (hT : Times R p e l) {t : ℝ≥0} (htl : (t : ℝ≥0∞) < l) :
    pt (R t) ≠ p.exit := fun h => by
  rcases eq_or_ne l ⊤ with hl | hl
  · exact pt_ne _ (h.trans (hT.exit_top hl))
  · lift l to ℝ≥0 using hl
    rw [hT.exit l rfl] at h
    rw [S.hR.2.1 (ptInj h)] at htl
    exact lt_irrefl _ htl

/-- Shortly before the exit time, `R` is close to the exit. -/
theorem near_exit {e : ℝ≥0} {l : ℝ≥0∞} (hT : Times R p e l) {W : Set Sph} (hW : W ∈ 𝓝 p.exit) :
    ∃ t₀ : ℝ≥0, e ≤ t₀ ∧ (t₀ : ℝ≥0∞) < l ∧ ∀ t : ℝ≥0, t₀ ≤ t → (t : ℝ≥0∞) < l → pt (R t) ∈ W := by
  rcases eq_or_ne l ⊤ with hl | hl
  · have hlim : Tendsto (fun s => pt (R s)) atTop (𝓝 pole) :=
      OnePoint.tendsto_coe_infty.comp (by
        rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
        exact tendsto_norm_atTop_iff_cobounded.1 S.hR.2.2.2)
    rw [hT.exit_top hl] at hW
    obtain ⟨a, ha⟩ := eventually_atTop.1 (hlim.eventually hW)
    exact ⟨max a e, le_max_right _ _, hl ▸ ENNReal.coe_lt_top, fun t ht _ => ha t ((le_max_left _ _).trans ht)⟩
  · lift l to ℝ≥0 using hl
    have hel := ENNReal.coe_lt_coe.1 hT.lt
    rw [hT.exit l rfl] at hW
    have h1 : ∀ᶠ t in 𝓝 l, pt (R t) ∈ W :=
      (OnePoint.continuous_coe.comp S.hR.1).continuousAt.eventually hW
    obtain ⟨a, ha, hsub⟩ := exists_Ioc_subset_of_mem_nhds h1 ⟨e, hel⟩
    obtain ⟨b, hb1, hb2⟩ := exists_between (max_lt ha hel)
    exact ⟨b, ((le_max_right _ _).trans_lt hb1).le, ENNReal.coe_lt_coe.2 hb2, fun t ht htl =>
      hsub ⟨((le_max_left _ _).trans_lt hb1).trans_le ht, (ENNReal.coe_lt_coe.1 htl).le⟩⟩

theorem pull_spec (hp : p.ofChord c) (hs : p.side = .right) {e : ℝ≥0} {l : ℝ≥0∞} (hT : Times R p e l)
    {t : ℝ≥0} (het : e ≤ t) (htl : (t : ℝ≥0∞) < l) :
    pull p R t ∈ QuantumZipper.Hbar ∧ p.chart (pt (pull p R t)) = pt (R t) ∧
      localCoord p.chart (pull p R t) = R t :=
  ⟨(undo_spec hp (S.closed_mem hp hs hT het htl.le) (S.ne_exit hT htl)).1,
    (undo_spec hp (S.closed_mem hp hs hT het htl.le) (S.ne_exit hT htl)).2,
    undo_coord hp (S.closed_mem hp hs hT het htl.le) (S.ne_exit hT htl)⟩

/-- **The branch of the right chord in a right pocket is a thread.** -/
theorem thread (hp : p.ofChord c) (hs : p.side = .right) {e : ℝ≥0} {l : ℝ≥0∞} (hT : Times R p e l) :
    Thread (pull p R) e l := by
  have hinv := N6_6Branch.inverse_continuous hp
  refine ⟨hT.lt, ?_, ?_, fun t h1 h2 => (S.pull_spec hp hs hT h1 h2).1, ?_, fun M => ?_, fun a b h1 h2 h3 => ?_⟩
  · intro t ht
    have h1 := S.closed_mem hp hs hT ht.1 ht.2.le
    have h2 : InverseOn p.chart (closure half) (pt (R t)) ≠ pole := fun h => S.ne_exit hT ht.2 (by
      rw [← (inverse_mem hp h1).2, h]; rfl)
    have h3 : ContinuousAt value (InverseOn p.chart (closure half) (pt (R t))) := by
      rw [← ptValue h2]; exact N1_1.continuousAt_value _
    refine ContinuousAt.comp_continuousWithinAt
      (f := fun s => InverseOn p.chart (closure half) (pt (R s))) h3
      (ContinuousWithinAt.comp (f := fun s => pt (R s)) (hinv _ h1)
      (OnePoint.continuous_coe.comp S.hR.1).continuousWithinAt fun s hs' => ?_)
    exact S.closed_mem hp hs hT hs'.1 hs'.2.le
  · refine undo_chart hp (show (0 : ℝ) ≤ (0 : ℂ).im by simp) ?_
    rw [chart_zero hp, ← entry_eq hp, hT.entry]
  · intro s hs' t ht h
    have h1 := (S.pull_spec hp hs hT hs'.1 hs'.2).2.2
    rw [h, (S.pull_spec hp hs hT ht.1 ht.2).2.2] at h1
    exact (S.hR.2.1 h1).symm
  · have h1 : p.exit ∈ closure (onSphere p.dom) := by
      rw [exit_eq hp]
      exact (run_mem hp S.good.1 (time_unit hp (right_mem_Icc.2 hp.2.1.le))).2 (right_mem_Icc.2 hp.2.1.le)
    have h2 : InverseOn p.chart (closure half) p.exit = pole := N6_6Branch.inverse_at hp N1_1.pole_mem_closure_half
    have h3 := (hinv p.exit h1).preimage_mem_nhdsWithin (t := {x : Sph | x = pole ∨ M < ‖value x‖})
      (by rw [h2]; exact far_nhds M)
    obtain ⟨W, hW, hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 h3
    obtain ⟨t₀, h4, h5, h6⟩ := S.near_exit hT hW
    refine ⟨t₀, h4, h5, fun t h7 h8 => ?_⟩
    have h9 := S.closed_mem hp hs hT (h4.trans h7) h8.le
    rcases hsub ⟨h6 t h7 h8, h9⟩ with h | h
    · exact absurd (by rw [← (inverse_mem hp h9).2, h]; rfl) (S.ne_exit hT h8)
    · exact h
  · obtain ⟨t, ht, hgen⟩ := S.gen a b h2
    have h4 : (t : ℝ≥0∞) < l := (ENNReal.coe_lt_coe.2 ht.2).trans h3
    exact ⟨t, ht, undo_mem_H hp (S.generic_mem hp hs hT (h1.trans_lt ht.1) h4 hgen)⟩

end Pair

end IGBlueprint.Lib.ExtYu
