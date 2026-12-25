import IGBlueprint.Lib.N76_1FinTransport
import LQGMetric.Papers.CONF.S3D112M2
import LQGMetric.Papers.CONF.S3D127A1
import MoT.S09B2AA
import MoT.Sk09Test
import MoT.Anc6EDef
import MoT.S03A2MA
import MoT.SrfGroup

/-!
# Piece 9g1, part B: the lists determine the chain

The rules of part A for beads in their half-area charts. Used from others: `S03A2M.area_borel` (3.A2m, proved: the area is a Borel function of the field).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S09B2A

open Anc Anc6 Sk09

theorem shift_zero {U : Window} (h : Fld U) : shift h 0 = h := by
  refine DFunLike.ext _ _ fun φ => ?_
  simp only [S03F1.shift_eval]; ring

theorem qArea_compl (γ : ℝ) {U : Window} (h : Fld U) : qArea γ h (points U)ᶜ = 0 := by
  by_cases H : ∃ μ, QuantumZipper.IsVagueLimitOn (points U) (areaSeq γ h) μ
  · obtain ⟨μ, h1⟩ := H; exact (qArea_eq h1).1
  · unfold qArea; rw [dite_eq_right H]; simp

theorem qArea_univ (γ : ℝ) {U : Window} (h : Fld U) : qArea γ h univ = qArea γ h (points U) := by
  rw [← measure_inter_conull (s := univ) (qArea_compl γ h), univ_inter]

section Scale

variable {γ : ℝ} {h : HField}

theorem halfScale_pos (hh : ∃! x : ℝ, 0 < x ∧ Gauge.area.size γ univ h x = qArea γ h univ / 2) : 0 < halfScale γ h := by
  obtain ⟨x, ⟨h0, hx⟩, hu⟩ := hh
  have e : {a : ℝ | 0 < a ∧ ENNReal.ofReal a < ⊤ ∧ Gauge.area.size γ univ h a = qArea γ h univ / 2} = {x} := by
    ext y
    exact ⟨fun hy => hu y ⟨hy.1, hy.2.2⟩, fun hy => by rw [mem_singleton_iff.1 hy]; exact ⟨h0, ENNReal.ofReal_lt_top, hx⟩⟩
  unfold halfScale scaleOf
  rw [e, ite_eq_left (singleton_nonempty x), csInf_singleton]
  exact h0

/-- The half-area chart is the same bead. -/
theorem bead_half (hh : ∃! x : ℝ, 0 < x ∧ Gauge.area.size γ univ h x = qArea γ h univ / 2) :
    Bead.of γ (halfChart γ h) = Bead.of γ h := by
  unfold halfChart rescale
  rw [shift_zero]
  exact (Quot.sound ⟨halfScale γ h, halfScale_pos hh, Prod.ext rfl (funext fun i => i.elim0)⟩).symm

/-- It has the same area. -/
theorem area_half (hh : ∃! x : ℝ, 0 < x ∧ Gauge.area.size γ univ h x = qArea γ h univ / 2) (H : AreaReadings γ h) :
    qArea γ (halfChart γ h) univ = qArea γ h univ := by
  have hs := halfScale_pos hh
  unfold halfChart rescale
  rw [shift_zero, qArea_univ, H.chart hWin _ (conf_mul_half hs) _ subset_rfl hWin.isOpen.measurableSet, qArea_univ]
  congr 1
  refine Subset.antisymm (image_subset_iff.2 (conf_mul_half hs).maps) fun z hz => ?_
  refine ⟨mulChart ((halfScale γ h)⁻¹ : ℝ) z, (conf_mul_half (inv_pos.2 hs)).maps hz, ?_⟩
  unfold mulChart
  rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hs.ne', Complex.ofReal_one, one_mul]

end Scale

section Chain

variable {γ : ℝ} {ι : Type} {before : ι → ι → Prop}

theorem isLists {f : ι → HField} (G : GoodBeads γ before f) :
    IsLists (fun h : HField => qArea γ h univ) before (fun i => qArea γ (f i) univ) (fun i => halfChart γ (f i))
      fun n => nthBig γ (1 / ((n : ℝ) + 1)) before f where
  irrefl := G.irrefl
  trans := G.trans
  total := G.total
  pos i := (G.pos i).1
  size i := area_half (G.half i) (G.read i)
  finite n i := G.finite _ (by positivity) i
  found n i hi := Sk09.Test.found (by positivity) G i hi
  only n J x hx := by
    unfold nthBig at hx
    split_ifs at hx with h
    obtain ⟨i, h1, -, h3⟩ := h
    exact ⟨i, h1, h3⟩

theorem lists_same {mark : ι → Bead γ} {c c' : RawChain (Bead γ)} (h : Lists before mark c) (h' : Lists before mark c') :
    Chain.mk c = Chain.mk c' := by
  obtain ⟨e, h1, h2⟩ := h
  obtain ⟨e', h1', h2'⟩ := h'
  refine Quotient.sound ⟨e.trans e'.symm, fun n => ?_, fun n m => ?_⟩
  · rw [h1, h1']; simp
  · rw [h2, h2']; simp

end Chain

open scoped ProbabilityTheory in
/-- **9g1, the lists determine the chain** (`12-inward.tex` lines 164 to 170). One Borel map gives, for every good
family, the ordered chain of its beads from the lists at the cutoffs `1, 1/2, 1/3, …`. -/
theorem lists_determine_chain : ∀ (γ : ℝ), ∃ Ψ : (ℕ → ℕ → Option HField) → Chain (Bead γ), Measurable Ψ ∧
    ∀ (ι : Type) (before : ι → ι → Prop) (f : ι → HField), GoodBeads γ before f →
      IsChainOf before (fun i => Bead.of γ (f i)) (Ψ fun n => nthBig γ (1 / ((n : ℝ) + 1)) before f) := by
  intro γ
  have hs : Measurable fun h : HField => qArea γ h univ :=
    (Measure.measurable_coe MeasurableSet.univ).comp (S03A2M.area_borel γ hWin).1
  refine ⟨fun L => plainBeads γ (raw (fun h : HField => qArea γ h univ) L), (measurable_plainBeads γ).comp (measurable_raw hs), ?_⟩
  intro ι before f G
  have hr := (isLists G).raw_lists
  show IsChainOf before _ (plainBeads γ (raw (fun h : HField => qArea γ h univ) fun n => nthBig γ (1 / ((n : ℝ) + 1)) before f))
  generalize raw (fun h : HField => qArea γ h univ) (fun n => nthBig γ (1 / ((n : ℝ) + 1)) before f) = r at hr ⊢
  obtain ⟨e, h1, h2⟩ := hr
  have hsome : ∀ n, ((r.map (Bead.of γ)) n).isSome ↔ (r n).isSome := fun n => by simp [RawChain.map]
  have hget : ∀ (n : ℕ) (h : ((r.map (Bead.of γ)) n).isSome), ((r.map (Bead.of γ)) n).get h =
      (((r n).get ((hsome n).1 h)).1, Bead.of γ ((r n).get ((hsome n).1 h)).2) := fun n h => by simp [RawChain.map]
  have key : Lists before (fun i => Bead.of γ (f i)) (r.map (Bead.of γ)) := by
    refine ⟨(Equiv.subtypeEquivRight hsome).trans e, fun n => ?_, fun n m => ?_⟩
    · rw [hget]
      show Bead.of γ _ = _
      rw [h1 ⟨n.1, (hsome _).1 n.2⟩, bead_half (G.half _)]; rfl
    · rw [hget, hget]
      exact h2 ⟨n.1, (hsome _).1 n.2⟩ ⟨m.1, (hsome _).1 m.2⟩
  exact ⟨⟨_, key⟩, fun c hc => lists_same key hc⟩

end MoT.S09B2A
