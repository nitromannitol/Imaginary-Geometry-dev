import IGBlueprint.Lib.N47_2FinWalCon
import IGBlueprint.Lib.N47_2FinTipStep

/-!
# Node 47.2, the two walks: the common states

`Here`: the first paper stands at an even instruction `2j`, the outward walk at its stage `n`, and they agree: the
chart, the traced set, the point, the pieces. `Over`: both have ended with the same set. `here_zero`: the root.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N47_2Fin.Wal

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin
open InteractingSLE
open InteractingSLE.Exist InteractingSLE.Exist.Staged InteractingSLE.Exist.StagedLaw
open InteractingSLE.PiecewiseConstantBoundaryData (jumpSet leftLim rightLim)
open InteractingSLE.Theorem14 InteractingSLE.Theorem14.GW1WalkExit InteractingSLE.Theorem14.GW1WalkFinish
  InteractingSLE.Theorem14.GW1Bookkeep InteractingSLE.Theorem14.GW1WalkChain
open IGBlueprint.Lib.N47_2FinTip (Cht Agree)

variable {k : ℝ} {b : Steps} {s : Side} {θ : ℝ} {D : ℕ → (ℝ≥0 → ℝ) × ℝ≥0∞} {h : HField} {o j n : ℕ}

/-- The stage `n` of the outward walk. -/
def ow (k : ℝ) (b : Steps) (s : Side) (θ : ℝ) (h : HField) (n : ℕ) : Outward :=
  Outward.atStage k b [foreverTurn θ s] h n

/-- The record of a piece of the outward walk. -/
def datum (x : Stage × ℝ≥0∞) : RecData := readRec (fun r => x.1.W (min (r : ℝ≥0∞) x.2).toNNReal, x.2, true)

/-- The records of the first paper from the pieces of the outward walk; `o = 1` if the root is not ready. -/
def dec (o : ℕ) (l : List (Stage × ℝ≥0∞)) (i : ℕ) : RecData :=
  if i % 2 = 1 then readRec (fun _ => 0, 0, false)
  else if i / 2 < o then readRec (fun _ => 0, 0, true)
  else ((l[i / 2 - o]?).map datum).getD (readRec (fun _ => 0, 0, false))

theorem dec_append {l : List (Stage × ℝ≥0∞)} {x : Stage × ℝ≥0∞} {i : ℕ} (hl : l.length = j - o) (hi : i < 2 * j) :
    dec o (l ++ [x]) i = dec o l i := by
  unfold dec
  split_ifs with h1 h2
  · rfl
  · rfl
  · rw [List.getElem?_append_left (by omega)]

theorem dec_last {l : List (Stage × ℝ≥0∞)} {x : Stage × ℝ≥0∞} (hl : l.length = j - o) (ho : o ≤ j) :
    dec o (l ++ [x]) (2 * j) = datum x := by
  unfold dec
  have h1 : 2 * j / 2 - o = l.length := by omega
  rw [ite_eq_right (by omega), ite_eq_right (by omega), h1, List.getElem?_concat_length]
  rfl

theorem dec_odd (l : List (Stage × ℝ≥0∞)) : dec o l (2 * j + 1) = readRec (fun _ => 0, 0, false) := by
  unfold dec
  rw [ite_eq_left (by omega)]

/-- The number of steps of the outward walk up to the instruction `2j`. -/
def cnt (b : Steps) (s : Side) (S : ℕ → ExplState) : ℕ → ℕ
  | 0 => 0
  | j + 1 => cnt b s S j + (if ((S (2 * j + 1)).2.2.1 (2 * j)).2.1 = 0 then 0 else 1) +
      jumps b s (stPt (S (2 * j + 1))) (stPt (S (2 * (j + 1))))

/-- **The two walks at an even instruction.** -/
structure Here (k : ℝ) (b : Steps) (s : Side) (θ : ℝ) (D : ℕ → (ℝ≥0 → ℝ) × ℝ≥0∞) (h : HField) (o j n : ℕ) :
    Prop where
  rdy : LaunchReady k b.value θ (dir s) (St1 k b s θ D (2 * j))
  pos : At k b s h (ow k b s θ h n) (stChart (St1 k b s θ D (2 * j))) (statePhysicalSet 0 (St1 k b s θ D (2 * j)))
    (stPt (St1 k b s θ D (2 * j)))
  len : (acts (ow k b s θ h n).log).length = j - o
  turn : 0 < j → ((ow k b s θ h n).state.turn k θ).ready
  ret : ∀ i < 2 * j, readRec ((St1 k b s θ D (2 * j)).2.2.1 i) = dec o (acts (ow k b s θ h n).log) i
  num : n = cnt b s (St1 k b s θ D) j

/-- **The two walks after their ends.** -/
def Over (k : ℝ) (b : Steps) (s : Side) (θ : ℝ) (D : ℕ → (ℝ≥0 → ℝ) × ℝ≥0∞) (h : HField) (o j : ℕ) : Prop :=
  stStatus (St1 k b s θ D (2 * j)) = stDone ∧ ∃ M, (ow k b s θ h M).state.done = true ∧
    (ow k b s θ h M).state.past.finiteTrace = statePhysicalSet 0 (St1 k b s θ D (2 * j)) ∧
    (acts (ow k b s θ h M).log).length ≤ j - o

/-- The root state. -/
theorem root_state (k : ℝ) (b : Steps) (h : HField) :
    SwitchState.start k b 0 h = N42_3Fin.root (b.word k 0 0) 0 h := by
  unfold SwitchState.start N42_3Fin.root
  congr 2
  · funext z
    show translate ((0 : ℝ) : ℂ) z = z
    unfold translate atInfinity
    induction z using OnePoint.rec with
    | infty => rfl
    | coe z => simp
  · exact pullAdd_zero h

theorem front_zero (s : Side) : Front s (Chart.id.recenter 0) {((0 : ℝ) : ℂ)} 0 := by
  have h1 : ∀ x : ℝ, (Chart.id.recenter 0).1 (x : ℂ) = x := fun x => by
    show (x : ℂ) - ((0 : ℝ) : ℂ) = x
    simp
  have h2 : ∀ x : ℂ, Tendsto (Chart.id.recenter 0).2.1 (𝓝[IGBlueprint.H] x) (𝓝 x) := fun x => by
    have h3 : Continuous fun z : ℂ => z + ((0 : ℝ) : ℂ) := continuous_id.add continuous_const
    have h4 := (h3.tendsto x).mono_left (nhdsWithin_le_nhds (s := IGBlueprint.H))
    have h5 : x + ((0 : ℝ) : ℂ) = x := by simp
    rw [h5] at h4
    exact h4
  refine ⟨by simpa using h2 0, fun x hx => ⟨x, by rw [ray_eq]; exact hx, h1 x⟩, fun x _ => by rw [h1]; exact h2 x,
    fun y hy => ⟨y, by rw [← ray_eq]; exact hy, h1 y⟩, fun x hx => ?_⟩
  have h3 : x = 0 := Complex.ofReal_injective hx
  rw [h3]

/-- **The root.** -/
theorem here_zero (hb : b.valid) (hp : Path k b [foreverTurn θ s] h) (o : ℕ) : Here k b s θ D h o 0 0 := by
  have hS : St1 k b s θ D (2 * 0) = ExplState.init 0 := rfl
  have h0 : ow k b s θ h 0 = Outward.initial k b h := rfl
  obtain ⟨hf, -⟩ := (hp.st 0).live rfl
  refine ⟨Or.inl rfl, ?_, by rw [h0]; simp [Outward.initial, acts], fun h1 => absurd h1 (lt_irrefl 0),
    fun i hi => absurd hi (by omega), rfl⟩
  rw [hS]
  have h2 : statePhysicalSet 0 (ExplState.init 0) = {((0 : ℝ) : ℂ)} := by
    unfold statePhysicalSet ExplState.init
    simp
  rw [h2]
  refine at_front hf.geo rfl rfl ?_ ?_ (front_zero s) fun y hy x hx _ => ?_
  · show Cht k (SwitchState.start k b 0 h) (Chart.id.recenter 0) h
    rw [root_state]
    exact N47_2FinTip.cht_root k _ 0 h
  · show (Curve.const (realPt 0)).finiteTrace = _
    unfold Curve.finiteTrace
    rw [DefectA06.trace_const]
    ext z
    exact ⟨fun h3 => OnePoint.coe_injective h3, fun h3 => congrArg pt h3⟩
  · have h3 : SwitchState.start k b 0 h = N42_3Fin.root (b.word k 0 0) 0 h := root_state k b h
    have h4 : realPt y = realPt x := by
      have h5 : (SwitchState.start k b 0 h).chart (realPt y) = realPt x := hx
      rw [h3] at h5
      exact h5
    obtain rfl := N7_3Fin.realPt_inj h4
    rw [mem_jump hb]
    show y ∈ (b.word k 0 0).marks ↔ _
    rw [N5_2Fin.word_marks hb]
    simp only [ray_ne hy, false_or, ne_eq, add_zero]

/-! ### A launch of zero duration -/

theorem cht_zero {c : SwitchState} {ch : Chart} {f : HField} {e : (ℝ≥0 → ℝ) × ℝ≥0∞} (hc : Cht k c ch f)
    (hr : GW1P.PieceRegular e.1 (min ⊤ e.2)) (he : e.2 = 0) :
    Cht k c (ch.loewner (stopDrv ⊤ e) (stopTime ⊤ e)) f := by
  obtain ⟨hU, hU0⟩ := hr.continuous_stoppedReal
  have hT : stopTime ⊤ e = 0 := by
    unfold stopTime
    rw [he]
    simp
  have hU0' : stopDrv ⊤ e 0 = 0 := hU0
  have hz : ∀ z ∈ IGBlueprint.H, QuantumZipper.fwdMapInv (stopDrv ⊤ e) 0 z = z := fun z hz => by
    have h1 := QuantumZipper.Thm18Asm.G1Pkg.fwdMapInv_zero_time (W := stopDrv ⊤ e) hU hz
    rw [h1, hU0']
    simp
  have hL : ∀ z ∈ IGBlueprint.H, (QuantumZipper.logDerivFwd (stopDrv ⊤ e) 0 z).im = 0 := fun z _ => by
    unfold QuantumZipper.logDerivFwd
    simp
  refine ⟨hc.conf.loewner hU hU0 (stopTime_nonneg _ _), hc.conf.continuousOn_loewner_lift hc.lift hU hU0
    (stopTime_nonneg _ _), fun z hzH => ?_, ?_⟩
  · show c.chart (pt z) = pt (ch.2.1 (QuantumZipper.fwdMapInv (stopDrv ⊤ e) (stopTime ⊤ e) z))
    rw [hT, hz z hzH]
    exact hc.map z hzH
  · rw [hc.fld]
    refine pullAdd_congr (fun z hzH => ?_) (fun z hzH => ?_) f
    · show ch.2.1 z = ch.2.1 (QuantumZipper.fwdMapInv (stopDrv ⊤ e) (stopTime ⊤ e) z)
      rw [hT, hz z hzH]
    · show chi k * ch.2.2 (ch.2.1 z) = chi k * ((QuantumZipper.logDerivFwd (stopDrv ⊤ e) (stopTime ⊤ e)
        (ch.1 (ch.2.1 (QuantumZipper.fwdMapInv (stopDrv ⊤ e) (stopTime ⊤ e) z)))).im +
          ch.2.2 (ch.2.1 (QuantumZipper.fwdMapInv (stopDrv ⊤ e) (stopTime ⊤ e) z)))
      rw [hT, hz z hzH, hc.conf.2.2 z hzH, hL z hzH, zero_add]

end IGBlueprint.Lib.N47_2Fin.Wal
