import IGBlueprint.Lib.N79_1RulLevPts
import IGBlueprint.Lib.N79_1RulSee
import IGBlueprint.Lib.N79_1RulFst
import IGBlueprint.Lib.N79_1PosStaCut
import IGBlueprint.Lib.N28_2P3FibField
import IGBlueprint.Lib.N29_8PropLaw
import IGBlueprint.Lib.N6_4FinCorr

/-!
# Node 79.1, `LevelStep`: the change of the turn by whole turns, and the heights on the edges

`isMean_turn`: if the argument of the chart is moved by `k` turns then the mean moves by `-2πχk`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1Rul

open IGBlueprint
open IGBlueprint.Lib.N79_1PosSta (E map_facts maps_window turn_facts)

variable {p : PairParameters} {I : AnnularCut} {A : Curve} {second : Bool} {D : Chamber}

/-- The chart of a disk in the plane. -/
theorem disk_map (hD : D ∈ I.disks A second) :
    DifferentiableOn ℂ (localCoord D.chart) H ∧ MapsTo (localCoord D.chart) H I.openStrip := by
  have hc := (chart_strip hD.2.1).1.1.1
  have hU : ∀ z ∈ H, D.chart (pt z) ∈ D.U := fun z hz => hc.2.2.1.mapsTo ⟨z, hz, rfl⟩
  have hs : ∀ x ∈ D.U, ∃ u ∈ I.openStrip, x = pt u := fun x hx => by
    obtain ⟨y, -, h2⟩ := hD.1
    rw [h2] at hx
    obtain ⟨u, h4, h3⟩ := (connectedComponentIn_subset _ _ hx).1
    exact ⟨u, h4, h3.symm⟩
  refine ⟨fun z hz => ?_, fun z hz => ?_⟩
  · obtain ⟨u, -, hu⟩ := hs _ (hU z hz)
    exact (hc.2.2.2.2 z ⟨z, hz, rfl⟩ (by rw [hu]; exact OnePoint.coe_ne_infty u)).differentiableWithinAt
  · obtain ⟨u, h1, hu⟩ := hs _ (hU z hz)
    show value (D.chart (pt z)) ∈ _
    rw [hu]; exact h1

theorem lift_turn {f : ℂ → ℂ} {a : ℂ → ℝ} (ha : Lift H f a) (k : ℤ) : Lift H f (fun z => a z + fullTurn * k) := by
  refine ⟨ha.1.add continuousOn_const, fun z hz => ⟨(ha.2 z hz).1, ?_⟩⟩
  have h := (ha.2 z hz).2
  have e := cis_turns (a z) (-k)
  rw [show a z - fullTurn * ((-k : ℤ) : ℝ) = a z + fullTurn * k by push_cast; ring] at e
  rw [e]; exact h

/-- **A change by whole turns.** -/
theorem isMean_turn (hI : I.marked) (hD : D ∈ I.disks A second)
    (hi : InjOn (fun z => localCoord (I.logPoint ∘ value) (localCoord D.chart z)) H) {P : Measure (Fld I.window)} {a m : ℂ → ℝ}
    (h : IsMean p I second P D a m) (k : ℤ) :
    IsMean p I second P D (fun z => a z + fullTurn * k) (fun z => m z + -(chi p.q * (fullTurn * k))) := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨d1, d2⟩ := disk_map hD
  obtain ⟨t1, t2, t3, t4⟩ := turn_facts hI
  have hw : points hWin = H := rfl
  have hmc : ContinuousOn m (points hWin) := by rw [hw]; exact h2.continuousOn
  have hg : ContinuousOn (fun z => let w := localCoord D.chart z;
      -AnnularCut.γ p*(I.diskLift w).im - chi p.q*I.diskTurn w - chi p.q*a z + (if second then p.d else 0)) (points hWin) := by
    rw [hw]
    exact (((continuousOn_const.mul (t2.continuousOn.comp d1.continuousOn d2)).sub
      (continuousOn_const.mul (t3.continuousOn.comp d1.continuousOn d2))).sub (continuousOn_const.mul h1.1)).add continuousOn_const
  have key : ∀ x : Fld I.window, readDisk p I second D (fun z => a z + fullTurn * k) x =
      shift (readDisk p I second D a x) (-(chi p.q * (fullTurn * k))) := fun x => by
    have h4 := N28_2P3.pullAdd_const (U := I.window) (W := hWin)
      (f := fun z => localCoord (I.logPoint ∘ value) (localCoord D.chart z))
      (by rw [hw]; exact (map_facts hI).1.comp d1 d2) (by rw [hw]; exact hi) (by rw [hw]; exact (maps_window hI).comp d2) hg
      (-(chi p.q * (fullTurn * k))) x
    refine Eq.trans ?_ h4
    unfold readDisk
    congr 1
    funext z
    ring
  refine ⟨lift_turn h1 k, h2.add (fun z _ => InnerProductSpace.harmonicAt_const _), ?_⟩
  have hs : Measurable fun g : HField => shift g (-(chi p.q * (fullTurn * k))) := N25_2.measurable_add_fld _
  have e : readDisk p I second D (fun z => a z + fullTurn * k) =
      (fun g : HField => shift g (-(chi p.q * (fullTurn * k)))) ∘ readDisk p I second D a := funext key
  rw [e]
  refine ⟨hs.comp_aemeasurable h3.1, ?_⟩
  rw [← AEMeasurable.map_map_of_aemeasurable hs.aemeasurable h3.1, h3.2]
  exact N29_8Prop.gffLaw_shift N6_4Fin.greenian_hWin hmc _

/-- The outer datum is locally constant off its changes. -/
theorem right_near (hI : I.marked) {y : ℝ} (hy : y - fullTurn * (⌊y / fullTurn⌋ : ℤ) ∉ I.rightBank.changes) :
    ∀ᶠ t in 𝓝 y, I.rightHeight p t = I.rightHeight p y := by
  have hT : (0 : ℝ) < fullTurn := by unfold fullTurn; positivity
  set n : ℤ := ⌊y / fullTurn⌋ with hn
  have h1 : (n : ℝ) * fullTurn ≤ y := (le_div_iff₀ hT).1 (Int.floor_le _)
  have h2 : y < (n + 1) * fullTurn := (div_lt_iff₀ hT).1 (Int.lt_floor_add_one _)
  have h3 : y - fullTurn * n ≠ 0 := fun h => hy (by rw [h]; exact Finset.mem_insert_self _ _)
  have h4 : y - fullTurn * n ∈ Ioo (0 : ℝ) fullTurn :=
    ⟨lt_of_le_of_ne (by linarith) h3.symm, by linarith⟩
  have h5 : ∀ᶠ v in 𝓝 (y - fullTurn * n), I.rightBank.value v = I.rightBank.value (y - fullTurn * n) :=
    N79_2.eventually_readSteps (N79_2.valid_of_jumps I.outer.jumps) (I.edgeAngle_continuous hI).continuousOn
      (I.edgeAngle_mono hI).injective.injOn h4 hy
  have h6 : Tendsto (fun t : ℝ => t - fullTurn * n) (𝓝 y) (𝓝 (y - fullTurn * n)) := (continuous_id.sub continuous_const).tendsto _
  filter_upwards [h6.eventually h5, h6.eventually (Ioo_mem_nhds h4.1 h4.2)] with t h7 h8
  have h9 : ⌊t / fullTurn⌋ = n := by
    rw [Int.floor_eq_iff, le_div_iff₀ hT, div_lt_iff₀ hT]
    constructor <;> linarith [h8.1, h8.2]
  unfold AnnularCut.rightHeight
  simp only [h9, ← hn, h7]

end IGBlueprint.Lib.N79_1Rul
