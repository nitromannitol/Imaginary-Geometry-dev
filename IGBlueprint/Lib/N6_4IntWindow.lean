import IGBlueprint.Lib.N4_6ReceiverCharts

/-! Node 6.4, interior tips. Past-readable normalized receiving charts on
rational open disks inside a cap. The 4.6 receiving windows are rational
half disks on the physical bank; an interior tip needs windows away from the
bank. The disk choice, the pole rotation and the continuous lifts are made
exactly as for the 4.6 receiving charts, by the same generic measurable
constructions. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Metric
open scoped Classical NNReal ENNReal ComplexOrder

namespace IGBlueprint.Lib.N6_4

open IGBlueprint InteractingSLE InteractingSLE.LocalExt SupercriticalConformalCovariance
open IGBlueprint.Lib.N4_6ReceiverIndex IGBlueprint.Lib.N4_6ReceiverCharts
open IGBlueprint.Lib.N4_6HistoryLaunch IGBlueprint.Lib.N4_6HistoryRotation
open IGBlueprint.Lib.N4_6Component IGBlueprint.Lib.N4_6ReceiveInverse
open IGBlueprint.Lib.N4_6PoleSelection IGBlueprint.Lib.N4_6PostForward
open IGBlueprint.Lib.N4_6PrefixInverse IGBlueprint.Lib.N4_6LiftCode
open QuantumZipper (fwdHull)

/-- A rational open disk. -/
def ratDisk (j : (ℚ × ℚ) × ℚ) : Set ℂ := ball (WangWu.ratPt j.1.1 j.1.2) (j.2 : ℝ)

/-- Rational open disks inside a cap. -/
abbrev IntWindowIndex (C : Cap) :=
  {j : (ℚ × ℚ) × ℚ // 0 < j.2 ∧ ratDisk j ⊆ points C.inside}

theorem ratDisk_open (j : (ℚ × ℚ) × ℚ) : IsOpen (ratDisk j) := isOpen_ball

theorem ratDisk_proper (j : (ℚ × ℚ) × ℚ) : ratDisk j ≠ univ := by
  intro he
  have h : WangWu.ratPt j.1.1 j.1.2 + (((|(j.2 : ℝ)| + 1 : ℝ)) : ℂ) ∈ ratDisk j := by
    rw [he]; trivial
  change dist _ _ < _ at h
  rw [Complex.dist_eq, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity)] at h
  linarith [le_abs_self (j.2 : ℝ)]

theorem ratDisk_simplyConnected {j : (ℚ × ℚ) × ℚ} (hj : 0 < j.2) :
    IsSimplyConnected (ratDisk j) := by
  have hr : 0 < (j.2 : ℝ) := by exact_mod_cast hj
  have hn : (ball (WangWu.ratPt j.1.1 j.1.2) (j.2 : ℝ)).Nonempty := ⟨_, mem_ball_self hr⟩
  letI := (convex_ball (WangWu.ratPt j.1.1 j.1.2) (j.2 : ℝ)).contractibleSpace hn
  change SimplyConnectedSpace (ball (WangWu.ratPt j.1.1 j.1.2) (j.2 : ℝ))
  infer_instance

abbrev IntDiskIndex (C : Cap) := IntWindowIndex C × (ℚ × ℚ)

abbrev IntChartIndex (C : Cap) := IntDiskIndex C × ℚ

abbrev IntReceiverIndex (C : Cap) := IntChartIndex C × (FlaredIndex × ℤ)

/-- The interior disk choice is made before choosing the pole, nest or turn. -/
structure IntDiskCharts (C : Cap) (A : BankView) (j : IntDiskIndex C) where
  Φ : Curve → ℂ → ℂ
  Ψ : Curve → ℂ → ℂ
  Φm : Measurable (fun p : Curve × ℂ => Φ p.1 p.2)
  Ψm : Measurable (fun p : Curve × ℂ => Ψ p.1 p.2)
  chart : ∀ c, c.start = pt 0 → pole ∉ c.trace → WangWu.ratPt j.2.1 j.2.2 ∈ localOff (ratDisk j.1.1) A c →
    let probe := WangWu.ratPt j.2.1 j.2.2
    let U := connectedComponentIn (localOff (ratDisk j.1.1) A c) probe
    IsConformalBijection (Φ c) U (ball 0 1) ∧ Φ c probe = 0 ∧ 0 < deriv (Φ c) probe ∧
      (∀ z ∉ U, Φ c z = 0) ∧ IsConformalBijection (Ψ c) (ball 0 1) U ∧
      (∀ z ∈ U, Ψ c (Φ c z) = z)

theorem exists_int_disk_charts {C : Cap} (hC : C.valid) {A : BankView} {v : ℝ} {s : Side}
    (hA : A.good C v s) (j : IntDiskIndex C) : Nonempty (IntDiskCharts C A j) := by
  obtain ⟨Φ,Ψ,hΦ,hΨ,hchart⟩ := exists_prefix_inverse hC hA (ratDisk_open j.1.1)
    (ratDisk_simplyConnected j.1.2.1) j.1.2.2 (ratDisk_proper j.1.1) (WangWu.ratPt j.2.1 j.2.2)
  refine ⟨⟨Φ,Ψ,hΦ,hΨ,?_⟩⟩
  intro c hc hf hp
  obtain ⟨hF,h0,hd,hz,hG,hI,-⟩ := hchart c hc hf hp
  exact ⟨hF,h0,hd,hz,hG,hI⟩

/-- The interior normalized inverse and launch choose their continuous lifts
before selecting the receiving nest and its turn. -/
structure IntReceiverCharts (C : Cap) (A : BankView) (w : Word) (j : IntChartIndex C)
    (D : IntDiskCharts C A j.1) where
  P : IGBlueprint.Lib.N4_6ReceiverCharts.History w → ℂ → ℂ
  θ : IGBlueprint.Lib.N4_6ReceiverCharts.History w → ℂ → ℝ
  F : IGBlueprint.Lib.N4_6ReceiverCharts.History w → ℂ → ℂ
  arg : IGBlueprint.Lib.N4_6ReceiverCharts.History w → ℂ → ℝ
  Pm : Measurable (fun p : IGBlueprint.Lib.N4_6ReceiverCharts.History w × ℂ => P p.1 p.2)
  θm : Measurable (fun p : IGBlueprint.Lib.N4_6ReceiverCharts.History w × ℂ => θ p.1 p.2)
  Fm : Measurable (fun p : IGBlueprint.Lib.N4_6ReceiverCharts.History w × ℂ => F p.1 p.2)
  argm : Measurable (fun p : IGBlueprint.Lib.N4_6ReceiverCharts.History w × ℂ => arg p.1 p.2)
  inverse : ∀ y, P y = receiveInverse (- (histOpening C A D.Φ y)⁻¹) (poleRotation j.2)
    (D.Ψ (IGBlueprint.Lib.N4_6HistoryRead.histPrefix y))
  lift : ∀ y, DifferentiableOn ℂ (P y) QuantumZipper.H → InjOn (P y) QuantumZipper.H →
    Lift QuantumZipper.H (P y) (θ y) ∧ θ y Complex.I = Complex.arg (deriv (P y) Complex.I)
  launch : ∀ y (a : Stage) (t : ℝ≥0), histChart y = N37_3.lchart a.toDrive.realDriver t →
    Continuous a.W → a.W 0 = 0 → ∀ z, P y z ∈ points C.inside →
    localCoord A.f (P y z) ∈ QuantumZipper.H \ fwdHull a.toDrive.realDriver t →
    F y z = postForward A a t (P y z) ∧
    arg y z = θ y z + A.a (P y z) + N37_3.logTerm a.toDrive.realDriver t (postForward A a t (P y z))

theorem exists_int_receiver_charts {C : Cap} (hC : C.valid) {A : BankView} {v : ℝ} {s : Side}
    (hA : A.good C v s) (w : Word) (j : IntChartIndex C) (D : IntDiskCharts C A j.1) :
    Nonempty (IntReceiverCharts C A w j D) := by
  let Ω := IGBlueprint.Lib.N4_6ReceiverCharts.History w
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

end IGBlueprint.Lib.N6_4
