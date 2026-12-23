import IGBlueprint.LandingCharts
import IGBlueprint.Lib.N78_McoCon
import IGBlueprint.Lib.N78_MpkAsm
import IGBlueprint.Lib.N43_4FinTrn

/-!
# Node 78.1, `OneContinueStep`: the continuation of a seed line, and the cut

The seed line `L` of the field `h` meets the real line for the first time at its end `W`. In the chart of the unbounded component of the complement of `L`
(`hydroChart`) the field given `L` is the field of the step data `slitData` (node 62.5, all `0 < q < 4`), so that the continuation is ONE boundary line of a
step field, from the corner over `W` on the side `chosen` to which the terminal index of `L` points (`contLine`). It is not continued when the index is
not the one of a line which has not yet turned around (`turns = 0`), or when the corner looks back at the origin; both are known from `L`.

Parts: `ContKernStep` (measurability and the kernel), `ContThinStep`, `ContMergeStep`. `oneContinueStep_of`: they give `OneContinueStep`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N78_Moc

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib IGBlueprint.Lib.N78_Mco
open IGBlueprint.Lib.N43_5Fin (Kern)

/-- The landing of the seed line from `z` of angle `0` in the field `h` of the word `w`. -/
def arr (q : ℝ) (w : Word) (z : ℂ) (h : HField) : Arrival := ⟨q, 0, N7_1H.stepsOf q w, z, h⟩

/-- The seed line lands at a real point `x` which is not a mark, the terminal index is `0` or `1`, and the corner to which it points looks away from the
origin. -/
def Goes (a : Arrival) : Prop := a.regularHit ∧ a.turns = 0 ∧ 0 < a.chosen.sign * a.x

/-- The field in the slit seen from the chosen corner. -/
def contField (q : ℝ) (w : Word) (z : ℂ) (h : HField) : HField :=
  let a := arr q w z h
  pullAdd hWin (fun v => v + ((a.port a.chosen : ℝ) : ℂ)) (fun _ => 0 * chi q) a.unzipped

/-- The word of the slit seen from the chosen corner. -/
def contWord (q : ℝ) (w : Word) (z : ℂ) (h : HField) : Word :=
  let a := arr q w z h
  a.slitData.word q (a.port a.chosen) 0

open Classical in
/-- **The continuation**: the boundary line of the field in the slit from the chosen corner; the end point alone if there is none. It is `Steps.line` with
`jointGraph` in place of `graphPath`: the word varies with the sample, and `graphPath` is a separate choice for each word, so that nothing could be
proved almost surely about `graphPath` at a random word. For each fixed word the two agree almost surely (`N47_3Fin.graph_joint`). -/
def contLine (q : ℝ) (w : Word) (z : ℂ) (h : HField) : Curve :=
  let a := arr q w z h
  if Goes a then ((jointGraph ((q, contWord q w z h), contField q w z h)).map (translate ((a.port a.chosen : ℝ) : ℂ))).map a.stem.hydroChart
  else Curve.const a.stem.finish

/-- **Open.** The continuation is measurable (up to a null set), it starts at the end of the seed line, and with the seed line it has a free kernel. -/
def ContKernStep : Prop :=
  ∀ (q : ℝ) (w : Word) (z : ℂ), flowing q → w.legal → z ∈ H → ∃ (Cn : HField → Curve) (T : HField → HField), Measurable Cn ∧
    (∀ᵐ h ∂w.field q, Cn h = contLine q w z h ∧ (seedCurve q w z 0 h).finish ∈ (Cn h).trace) ∧
    Kern (w.field q) (fun h => (seedLine q w z 0 h, Cn h)) (contSet z) T

/-- **Open.** The continuation is thin on compact sets of the half-plane. -/
def ContThinStep : Prop :=
  ∀ p : PairParameters, p.good → ∀ (j : Bool) (z : ℂ), z ∈ H →
    ∀ᵐ h ∂(movingWord p j).field p.q, ThinIn (contLine p.q (movingWord p j) z h).finiteTrace

/-- **Open.** Where the seed line and the boundary line have merged, the continuation is the rest of the boundary line. -/
def ContMergeStep : Prop :=
  ∀ p : PairParameters, p.good → ∀ (j : Bool) (z : ℂ), z ∈ H → ∀ᵐ h ∂(movingWord p j).field p.q,
    Merged (graphPath p.q (movingWord p j) h) (seedCurve p.q (movingWord p j) z 0 h) →
      contLine p.q (movingWord p j) z h = afterEnd (graphPath p.q (movingWord p j) h) (seedCurve p.q (movingWord p j) z 0 h)

/-- A curve which ends outside the half-plane, together with a curve which passes through its end, is attached to the outside. -/
theorem attached_union {c d : Curve} (hc : c.finish ∉ half) (hd : c.finish ∈ d.trace) : Attached (c.finiteTrace ∪ d.finiteTrace) := by
  have e : (pt '' (H \ (c.finiteTrace ∪ d.finiteTrace)))ᶜ = (pt '' N43_5Fin.off c)ᶜ ∪ d.trace := by
    ext p
    induction p using OnePoint.rec with
    | infty =>
      have h1 : ∀ A : Set ℂ, (OnePoint.infty : Sph) ∉ pt '' A := by rintro A ⟨x, -, hx⟩; exact OnePoint.coe_ne_infty _ hx
      simp [h1]
    | coe x =>
      have h1 : ∀ A : Set ℂ, (x : Sph) ∈ pt '' A ↔ x ∈ A := fun A => OnePoint.coe_injective.mem_set_image
      have h3 : x ∈ d.finiteTrace ↔ (x : Sph) ∈ d.trace := Iff.rfl
      rw [mem_compl_iff, mem_union, mem_compl_iff, h1, h1, ← h3]
      show ¬ (_ ∧ _) ↔ ¬ (x ∈ H ∧ x ∉ c.finiteTrace) ∨ _
      rw [mem_union]
      tauto
  unfold Attached
  rw [e]
  refine (N43_5Fin.connected_off hc).union ⟨c.finish, ?_, hd⟩ ?_
  · rintro ⟨x, hx, he⟩
    exact hc ⟨x, hx.1, he⟩
  · rw [N19_2.trace_eq_range]; exact isConnected_range d.rep.continuous

theorem moving_legal {p : PairParameters} (hp : p.good) (j : Bool) : (movingWord p j).legal := N78_Mpk.moving_legal hp j

/-- **`OneContinueStep`** from its three parts. -/
theorem oneContinueStep_of (hK : ContKernStep) (hT : ContThinStep) (hM : ContMergeStep) : OneContinueStep := by
  intro p hp j z hz
  obtain ⟨Cn, T, hCn, hae, k⟩ := hK p.q (movingWord p j) z hp.1 (moving_legal hp j) hz
  refine ⟨Cn, hCn, ?_, ⟨T, k⟩, ?_⟩
  · filter_upwards [hae, hM p hp j z hz] with h a b c
    rw [a.1]; exact b c
  · filter_upwards [hae, hT p hp j z hz, seed_finish (w := movingWord p j) (θ := 0) hp.1 hz, seedCurve_eq (w := movingWord p j) (θ := 0) hp.1 hz]
      with h a b c d
    refine ⟨by rw [a.1]; exact b, ?_⟩
    show Attached ((N62_2Fin.curveOf z (seedLine p.q (movingWord p j) z 0 h)).finiteTrace ∪ (Cn h).finiteTrace)
    rw [d]
    exact attached_union c a.2

end IGBlueprint.Lib.N78_Moc
