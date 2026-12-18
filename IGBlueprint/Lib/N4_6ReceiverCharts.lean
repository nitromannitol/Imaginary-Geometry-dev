import IGBlueprint.Lib.N4_6ReceiverIndex
import IGBlueprint.Lib.N4_6HistoryLaunch
import IGBlueprint.Lib.N4_6TurnGraph

/-! Past-readable normalized receiving chart data and the common reference
graph at each rational nest and integer turn. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Metric
open scoped Classical NNReal ENNReal ComplexOrder

namespace IGBlueprint.Lib.N4_6ReceiverCharts

open IGBlueprint InteractingSLE InteractingSLE.LocalExt SupercriticalConformalCovariance
open IGBlueprint.Lib.N4_6ReceiverIndex IGBlueprint.Lib.N4_6RationalWindow
open IGBlueprint.Lib.N4_6HistoryLaunch IGBlueprint.Lib.N4_6HistoryRotation
open IGBlueprint.Lib.N4_6Component IGBlueprint.Lib.N4_6ReceiveInverse
open IGBlueprint.Lib.N4_6PoleSelection IGBlueprint.Lib.N4_6PostForward
open IGBlueprint.Lib.N4_6TurnGraph IGBlueprint.Lib.N4_6
open IGBlueprint.Lib.N4_6PrefixInverse IGBlueprint.Lib.N4_6LiftCode
open QuantumZipper (fwdHull)

abbrev History (w : Word) := DrivingHist w.left.length w.right.length

/-- The disk choice is made before choosing the pole, nest or turn. -/
structure DiskCharts (C : Cap) (A : BankView) (j : DiskIndex C) where
  Φ : Curve → ℂ → ℂ
  Ψ : Curve → ℂ → ℂ
  Φm : Measurable (fun p : Curve × ℂ => Φ p.1 p.2)
  Ψm : Measurable (fun p : Curve × ℂ => Ψ p.1 p.2)
  chart : ∀ c, c.start = pt 0 → pole ∉ c.trace → WangWu.ratPt j.2.1 j.2.2 ∈ localOff (rationalWindow j.1.1) A c →
    let probe := WangWu.ratPt j.2.1 j.2.2
    let U := connectedComponentIn (localOff (rationalWindow j.1.1) A c) probe
    IsConformalBijection (Φ c) U (ball 0 1) ∧ Φ c probe = 0 ∧ 0 < deriv (Φ c) probe ∧
      (∀ z ∉ U, Φ c z = 0) ∧ IsConformalBijection (Ψ c) (ball 0 1) U ∧
      (∀ z ∈ U, Ψ c (Φ c z) = z)

theorem exists_disk_charts {C : Cap} (hC : C.valid) {A : BankView} {v : ℝ} {s : Side}
    (hA : A.good C v s) (j : DiskIndex C) : Nonempty (DiskCharts C A j) := by
  obtain ⟨Φ,Ψ,hΦ,hΨ,hchart⟩ := exists_prefix_inverse hC hA (window_open j.1)
    (window_simplyConnected j.1) j.1.2.2 (window_proper j.1) (WangWu.ratPt j.2.1 j.2.2)
  refine ⟨⟨Φ,Ψ,hΦ,hΨ,?_⟩⟩
  intro c hc hf hp
  obtain ⟨hF,h0,hd,hz,hG,hI,-⟩ := hchart c hc hf hp
  exact ⟨hF,h0,hd,hz,hG,hI⟩

/-- The normalized inverse and launch choose their continuous lifts before
selecting the receiving nest and its turn. -/
structure ReceiverCharts (C : Cap) (A : BankView) (w : Word) (j : ChartIndex C)
    (D : DiskCharts C A j.1) where
  P : History w → ℂ → ℂ
  θ : History w → ℂ → ℝ
  F : History w → ℂ → ℂ
  arg : History w → ℂ → ℝ
  Pm : Measurable (fun p : History w × ℂ => P p.1 p.2)
  θm : Measurable (fun p : History w × ℂ => θ p.1 p.2)
  Fm : Measurable (fun p : History w × ℂ => F p.1 p.2)
  argm : Measurable (fun p : History w × ℂ => arg p.1 p.2)
  inverse : ∀ y, P y = receiveInverse (- (histOpening C A D.Φ y)⁻¹) (poleRotation j.2) (D.Ψ (IGBlueprint.Lib.N4_6HistoryRead.histPrefix y))
  lift : ∀ y, DifferentiableOn ℂ (P y) QuantumZipper.H → InjOn (P y) QuantumZipper.H →
    Lift QuantumZipper.H (P y) (θ y) ∧ θ y Complex.I = Complex.arg (deriv (P y) Complex.I)
  launch : ∀ y (a : Stage) (t : ℝ≥0), histChart y = N37_3.lchart a.toDrive.realDriver t →
    Continuous a.W → a.W 0 = 0 → ∀ z, P y z ∈ points C.inside →
    localCoord A.f (P y z) ∈ QuantumZipper.H \ fwdHull a.toDrive.realDriver t →
    F y z = postForward A a t (P y z) ∧
    arg y z = θ y z + A.a (P y z) + N37_3.logTerm a.toDrive.realDriver t (postForward A a t (P y z))

theorem exists_receiver_charts {C : Cap} (hC : C.valid) {A : BankView} {v : ℝ} {s : Side}
    (hA : A.good C v s) (w : Word) (j : ChartIndex C) (D : DiskCharts C A j.1) :
    Nonempty (ReceiverCharts C A w j D) := by
  let Ω := History w
  let β (y : Ω) := - (histOpening C A D.Φ y)⁻¹
  have hβm : Measurable β := (measurable_histOpening hC hA D.Φm).inv.neg
  let Ξ (y : Ω) := D.Ψ (IGBlueprint.Lib.N4_6HistoryRead.histPrefix y)
  have hΞm : Measurable fun p : Ω × ℂ => Ξ p.1 p.2 :=
    D.Ψm.comp (((IGBlueprint.Lib.N4_6HistoryRead.measurable_histPrefix _ _).comp measurable_fst).prodMk measurable_snd)
  let P (y : Ω) := receiveInverse (β y) (poleRotation j.2) (Ξ y)
  have hPm : Measurable fun p : Ω × ℂ => P p.1 p.2 :=
    measurable_receiveInverse (Ω := Ω) (Ψ := Ξ) (β := β) (γ := fun _ : Ω => poleRotation j.2) hΞm hβm measurable_const
  obtain ⟨θ,hθm,hθ⟩ := exists_normalized_physical_lift_code (Ω := Ω) (F := P) hPm
  obtain ⟨F,arg,hF,harg,hL⟩ := exists_history_launch (θ := fun y z => θ (y,z)) hA hPm hθm
  exact ⟨⟨P,fun y z => θ (y,z),F,arg,hPm,hθm,hF,harg,fun _ => rfl,hθ,hL⟩⟩

/-- The reference graphs depend only on the rational receiving nest and
integer turn, so the graphs chosen for two banks are literally the same. -/
theorem exists_receiver_graphs {k v : ℝ} (hk : 0 < k) (hv : -2 < v) (h41 : Launch41 k)
    (s : Side) :
    ∃ G : ∀ i : FlaredIndex × ℤ, Fld (nest i.1).middle.inside → Curve,
      (∀ i, Measurable (G i)) ∧
      ∀ i (L : Launch), L.valid (nest i.1) →
        (turnLaunch (Word.one s 0 v) i.2).matchesOn (nest i.1) k L →
        ∀ᵐ z ∂paired k L.word, G i (L.localField (nest i.1) k z.2) = L.segment (nest i.1) z.1 := by
  choose G hG hGe using fun i : FlaredIndex × ℤ =>
    exists_turn_graph hk h41 (nest_valid i.1) (ready_one s hv) i.2
  exact ⟨G,hG,hGe⟩

end IGBlueprint.Lib.N4_6ReceiverCharts
