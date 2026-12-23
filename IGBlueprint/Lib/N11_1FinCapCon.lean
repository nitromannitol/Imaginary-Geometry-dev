import IGBlueprint.Lib.N11_1FinCapDic

/-! # Node 11.1, `CapDensity`: the constants

The readings and the observations as pairings with moved tests (`read_mv`, `Dic.obs_eq`), and the difference of
the constants in the two experiments (`const_diff`). -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory Filter Topology Set Function Metric
open IGBlueprint.Lib.N11_1FinCov
open IGBlueprint.Lib.N11_1FinRail
open IGBlueprint.Lib.N11_1FinGeo
open IGBlueprint.Lib.N11_1FinDefs

namespace IGBlueprint.Lib.N11_1FinCap

open IGBlueprint

/-- A function which is continuous near the support of a test is integrable against the test. -/
theorem int_test {S : Set ℂ} (hS : IsOpen S) {u : ℂ → ℝ} (hu : ContinuousOn u S) {φ : ℂ → ℝ}
    (hc : Continuous φ) (hK : HasCompactSupport φ) (hφ : tsupport φ ⊆ S) : Integrable fun z => u z * φ z := by
  refine Continuous.integrable_of_hasCompactSupport (continuous_iff_continuousAt.2 fun z => ?_) hK.mul_left
  by_cases hz : z ∈ tsupport φ
  · exact (hu.continuousAt (hS.mem_nhds (hφ hz))).mul hc.continuousAt
  · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hz] with w hw
    rw [hw, Pi.zero_apply, mul_zero]

theorem int_eq {S : Set ℂ} {u v : ℂ → ℝ} {φ : ℂ → ℝ} (hφ : tsupport φ ⊆ S) (h : ∀ z ∈ S, u z = v z) :
    ∫ z, u z * φ z = ∫ z, v z * φ z := by
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  by_cases hz : z ∈ tsupport φ
  · simp only [h z (hφ hz)]
  · simp only [image_eq_zero_of_notMem_tsupport hz, mul_zero]

variable {n : ℕ} {C : Comparison n} {s : Twin} {m : SphereMap} {N : ℕ} {B δ k : ℝ}

section One

variable (hC : C.valid N B δ)
include hC

theorem cht (t : Bool) : Cht (dm (C.A t).d) (nc (C.A t).d) where
  op := dm_open (hC.2.2.2.1 t).1
  sub := dm_H (hC.2.2.2.1 t).1
  diff := (nc_cht (hC.2.2.2.1 t).1).diff
  inj := (nc_cht (hC.2.2.2.1 t).1).inj
  img := Subset.antisymm (by rintro _ ⟨z, hz, rfl⟩; exact nc_mem hz) fun ζ hζ =>
    ⟨fc (C.A t).d ζ, mem_image_of_mem _ hζ, nc_fc (hC.2.2.2.1 t).1 hζ⟩

theorem nc_ne (t : Bool) : ∀ z ∈ dm (C.A t).d, deriv (nc (C.A t).d) z ≠ 0 := fun _ hz =>
  QuantumZipper.CA.deriv_ne_zero_of_injOn (cht hC t).op (cht hC t).diff (cht hC t).inj hz

theorem sum_eval (u : HField) (ψ : Fin n → HTest) : u (∑ i, ψ i) = ∑ i, u (ψ i) := map_sum u _ _

end One

section Two

variable (hC : C.valid N B δ) (h : s.Ok k) (hS : Starts C s m)
include hC h hS

/-- The test of the common coordinate, moved to one of the half-planes. -/
theorem moved_mv (t : Bool) {φ₀ φ φ' : HTest} (h1 : Mv (Ph C s) IGBlueprint.H φ₀ φ)
    (h2 : Mv (nc (C.A t).d) (dm (C.A t).d) φ φ') : Mv (s.f t) IGBlueprint.H φ₀ φ' :=
  (h1.comp QuantumZipper.isOpen_H (ph_diff hC h hS) (cht hC t).op (cht hC t).diff (cht hC t).inj
    (by rintro _ ⟨ζ, hζ, rfl⟩; exact ph_mem hC h hS t hζ) h2).congr QuantumZipper.isOpen_H fun ζ hζ =>
      (nc_ph hC h hS t hζ).symm

/-- The readings are pairings. -/
theorem read_mv (t : Bool) {φ₀ φ φ' : HTest} (h1 : Mv (Ph C s) IGBlueprint.H φ₀ φ)
    (h2 : Mv (nc (C.A t).d) (dm (C.A t).d) φ φ') (u : HField) :
    s.read k t u φ₀ = u φ' + -(chi k * ∫ z, s.a t z * φ₀ z) := by
  have hne : ∀ z ∈ points hWin, deriv (s.f t) z ≠ 0 := fun z hz =>
    QuantumZipper.CA.deriv_ne_zero_of_injOn QuantumZipper.isOpen_H (h.diff t) (h.inj t) hz
  obtain ⟨P, p1, p2, -, p3⟩ := N4_1.pullAdd_eq (V := hWin) (g := fun z => -chi k * s.a t z) (h.diff t) (h.inj t)
    (h.maps t) hne (continuousOn_const.mul (h.lift t).1)
  have h3 : Mv (s.f t) IGBlueprint.H φ₀ (P φ₀) := ⟨φ₀.tsupport_subset, p1 φ₀, p3 φ₀⟩
  have e : P φ₀ = φ' := h3.unique hne (moved_mv hC h hS t h1 h2)
  have h4 : s.read k t u φ₀ = u (P φ₀) + ∫ z, -chi k * s.a t z * φ₀ z := p2 u φ₀
  rw [h4, e, ← integral_const_mul, ← integral_neg]
  congr 2
  funext z
  ring

/-- The mean of the readings. -/
theorem read_mean (t : Bool) {φ₀ φ φ' : HTest} (h1 : Mv (Ph C s) IGBlueprint.H φ₀ φ)
    (h2 : Mv (nc (C.A t).d) (dm (C.A t).d) φ φ') :
    (∫ z, (C.A t).d.w.mean k z * φ' z) - chi k * ∫ z, s.a t z * φ₀ z = ∫ z, mc s k t z * φ₀ z := by
  have hφ : tsupport φ₀ ⊆ IGBlueprint.H := φ₀.tsupport_subset
  have hmc : ContinuousOn (fun z => (C.A t).d.w.mean k (s.f t z)) IGBlueprint.H := fun z hz =>
    (((N4_1.mean_spec' k _).1 _ (h.maps t hz)).1.continuousAt.comp
      ((h.diff t).differentiableAt (QuantumZipper.isOpen_H.mem_nhds hz)).continuousAt).continuousWithinAt
  rw [(moved_mv hC h hS t h1 h2).int QuantumZipper.isOpen_H (h.diff t) (h.inj t) (h.maps t),
    ← integral_const_mul, ← integral_sub
    (int_test QuantumZipper.isOpen_H hmc φ₀.contDiff.continuous φ₀.hasCompactSupport hφ)
    ((int_test QuantumZipper.isOpen_H (h.lift t).1 φ₀.contDiff.continuous φ₀.hasCompactSupport hφ).const_mul _)]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [mc, hS.word]
  ring

end Two

end IGBlueprint.Lib.N11_1FinCap
