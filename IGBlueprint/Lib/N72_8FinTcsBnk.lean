import IGBlueprint.Lib.N72_8FinTcsCht
import IGBlueprint.Lib.N77_3FinFirstCut
import IGBlueprint.Lib.N62_4GraphReference
import IGBlueprint.Lib.N42_1FinCum

/-!
# Node 72.8, `CutSample`: the heights at the cut

`Cu.opening`: no weight at the root. `Cu.flank`: the right side of the strand has the height `lam`. `Cu.circ`: at the free points of the line the word has the heights of the data
and the argument vanishes.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_8Fin.Tcs

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N42_1Fin
open IGBlueprint.Lib.N7_3Fin
open IGBlueprint.Lib.N27_4Fin (Plate FarTame zipMap zipArg)
open IGBlueprint.Lib.N62_4 (openingWord)
open QuantumZipper (Hbar)

namespace Cu

variable {k : ℝ} {b : Steps} {u : BoundaryPlan} {G : HField} {R : Curve} {i : BoundaryTurn} {f : SphereMap} {q : Curve} {w : Word} {l : ℝ} {h : HField} {X : Stage}
  {S : ℝ≥0∞} {f₁ : ℂ → ℂ} {θ₁ : ℂ → ℝ} {s₀ s₁ v : ℝ} {σ : ℝ≥0}
variable (C : Cu k b u G R i f q w l h X S f₁ θ₁ s₀ s₁ v σ)
include C

theorem tipH : X.η σ ∈ H := by
  refine C.go.up C.simple C.ok.reg (C.past ▸ C.fit.geo) (t := v) ⟨C.hv.1, C.hv.2.le⟩ C.pos C.life.le C.at_ C.up

theorem opening : openingWord (X.reword (turnW k w (i.θ - l)) σ) = Word.adjacent 0 0 := by
  obtain ⟨a, ha, -, haη, -, -, har⟩ := C.ok.reg.exists_fine C.pos C.life.le
  have h1 : 0 < (a.η σ).im := by rw [haη σ le_rfl]; exact C.tipH
  unfold openingWord
  rw [← har, N77_3Fin.Sup.tip_cum ha h1, N77_3Fin.Sup.tip_cum ha h1]

/-- A real point which goes to the strand is a point of the strand. -/
theorem seg_of {y : ℝ} (hy : 0 < y) {o : ℝ} (ho : o ∈ Ioo s₀ v) (e : (f ∘ X.zipChart σ) (realPt y) = R.run o) : X.zipChart σ (realPt y) ∈ (X.segment σ).trace := by
  have g := C.piece.geo
  have hyr : y ∈ Side.right.ray := by show 0 < (1 : ℝ) * y; linarith
  rcases g.bd .right y hyr with h1 | ⟨a, ha, h1⟩
  · exact h1
  obtain ⟨p, hp, h2⟩ := (C.seg_iff (p := R.run o)).2 ⟨o, Ioo_subset_Icc_self ho, rfl⟩
  have hs := Geo.seen_of g.sub C.exp hp
  -- the point is not in the older past
  have hn : R.run o ∉ q.trace := by
    rw [C.past, N47_3Fin.trace_part R le_rfl C.go.zero_le (C.go.lt.le.trans C.go.le_one)]
    rintro ⟨o', ho', h3⟩
    have := C.simple ⟨ho'.1, ho'.2.trans (C.go.lt.le.trans C.go.le_one)⟩ ⟨C.go.zero_le.trans ho.1.le, ho.2.le.trans C.v1.le⟩ h3
    exact absurd ho.1 (not_lt.2 (this ▸ ho'.2))
  have h3 : f (realPt a) = R.run o := by rw [← h1]; exact e
  have h4 := C.fit.geo.inj_seen (Or.inr (Or.inr (Or.inr ⟨.right, a, ha, rfl, h3 ▸ hn⟩))) hs (h3.trans h2.symm)
  rw [h1, h4]; exact hp

/-- **The right side of the strand.** -/
theorem flank (y : ℝ) (hy : 0 < y) (hf : ∀ y' ∈ Ioc 0 y, (f ∘ X.zipChart σ) (realPt y') ∈ R.run '' Ioo s₀ v) (y' : ℝ) (hy' : y' ∈ Ioo 0 y) :
    y' ∉ (X.reword (turnW k w (i.θ - l)) σ).marks ∧ (X.reword (turnW k w (i.θ - l)) σ).heights k y' = lam k := by
  obtain ⟨W, -, hd, -, h2, h3, h4, h5⟩ := C.ok.reg.alive C.pos C.life.le
  obtain ⟨o, ho, e⟩ := hf y ⟨hy, le_rfl⟩
  have hseg := C.seg_of hy ho e.symm
  have ho' := h5 C.ordered
  rw [h4] at ho' ⊢
  -- all marks are beyond `y`
  have key : ∀ m ∈ (pushed (turnW k w (i.θ - l)) W σ).atSide .right, y ≤ m.1 := by
    intro m' hm'
    rw [atSide_pushed] at hm'
    obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hm'
    by_contra hlt
    obtain ⟨z, -, h6, h7⟩ := hd.surj (s := .right) (m := m.1) (y := y) (ordered_side C.ordered hm) (by
      show 1 * loc .right W σ m.1 < 1 * y
      rw [one_mul, one_mul]; exact not_le.1 hlt)
    have h8 := h3 z h6
    rw [h7] at h8
    exact h2 z h6 (h8 ▸ hseg)
  have hyr : y' ∈ Side.right.ray := by show 0 < (1 : ℝ) * y'; linarith [hy'.1]
  have hnm : ∀ m ∈ (pushed (turnW k w (i.θ - l)) W σ).atSide .right, m.1 ≠ y' := fun m hm e => absurd (e ▸ key m hm) (not_le.2 hy'.2)
  refine ⟨fun hm => ?_, ?_⟩
  · obtain ⟨m, h6, h7⟩ := mark_side ho' hyr hm
    exact hnm m h6 h7
  · rw [heights_side .right _ hyr hnm]
    have h6 : (((pushed (turnW k w (i.θ - l)) W σ).atSide .right).map fun m => if Side.right.sign * m.1 ≤ Side.right.sign * y' then m.2 else 0).sum = 0 := by
      refine List.sum_eq_zero fun x hx => ?_
      obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hx
      refine ite_eq_right fun hle => ?_
      have h7 : m.1 ≤ y' := by have : (1 : ℝ) * m.1 ≤ 1 * y' := hle; linarith
      exact absurd (key m hm) (not_le.2 (h7.trans_lt hy'.2))
    rw [h6]
    show (1 : ℝ) * lam k * (1 + 0) = lam k
    ring

/-- **The free points of the line.** -/
theorem circ (y y' : ℝ) (e : (f ∘ X.zipChart σ) (realPt y) = realPt y') (hy : y' ∉ b.changes) (hn : realPt y' ∉ (R.part 0 v).trace) :
    y ∉ (X.reword (turnW k w (i.θ - l)) σ).marks ∧ (X.reword (turnW k w (i.θ - l)) σ).heights k y = b.value y' + i.θ * chi k ∧
      Tendsto (fun z => θ₁ (zipMap X σ z) + zipArg X σ z) (𝓝[H] (y : ℂ)) (𝓝 0) := by
  have hn' := hn
  rw [← C.trace] at hn'
  have hF := C.fit'
  have hy0 : y ≠ 0 := by
    rintro rfl
    have h1 : (f ∘ X.zipChart σ) (pt 0) = realPt y' := by rw [← e]; rfl
    rw [C.tip] at h1
    exact N7_3Fin.realPt_not_half y' (h1 ▸ C.up)
  obtain ⟨s, hs⟩ := N19_2.exists_side hy0
  have hm : y ∉ (X.reword (turnW k w (i.θ - l)) σ).marks := fun hm => hy (hF.mrk s y hs hm y' e hn')
  refine ⟨hm, by have := hF.shown C.hb hm hy e hn'; linarith, C.cht.slit.flat y hy0 fun h1 => ?_⟩
  refine hn ?_
  have h2 : pt ((f₁ ∘ zipMap X σ) y) ∈ (R.part 0 v).trace := h1
  rw [C.at_pt (N59_1Fin.real_mem y)] at h2
  exact e ▸ h2

end Cu

end IGBlueprint.Lib.N72_8Fin.Tcs
