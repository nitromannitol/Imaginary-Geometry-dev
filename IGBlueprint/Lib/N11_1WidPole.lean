import IGBlueprint.Lib.N11_1FinPole
import IGBlueprint.Lib.N11_1WidRail

/-! # Node 11.1 for wider gates: moving the pole to a point of the rail -/

set_option autoImplicit false

set_option linter.unusedSectionVars false
noncomputable section

open Filter
open Topology
open Set
open Function
open Metric
open QuantumZipper.CA.Koebe (koebeCovConst koebeCovConst_pos koebeDistExp koebeDistExp_pos)
open IGBlueprint.Lib.N11_1FinCov (box isOpen_box box_mono)
open scoped ComplexConjugate

namespace IGBlueprint.Lib.Wid.N11_1FinRail

open IGBlueprint.Lib.N11_1FinRail

variable [Tall]

def tall : Set ℂ := {z | z.re ∈ J ∧ z.im ∈ Icc 0 Hh}

/-- A map of the rectangle into the half-plane with real rails. -/
structure Rail (P : ℂ → ℂ) : Prop where
  cont : ContinuousOn P tall
  diff : DifferentiableOn ℂ P (box J 0 Hh)
  inj : InjOn P tall
  up : ∀ z ∈ box J 0 Hh, 0 < (P z).im
  real : ∀ z : ℂ, z.re ∈ J → (z.im = 0 ∨ z.im = Hh) → (P z).im = 0

theorem box_tall : box J 0 Hh ⊆ tall := fun _ hz => ⟨hz.1, hz.2.1.le, hz.2.2.le⟩

theorem low_tall : lowBox ⊆ tall := fun _ hz => ⟨hz.1, hz.2.1, hz.2.2.le⟩

def turn (z : ℂ) : ℂ := iH - z

theorem turn_re (z : ℂ) : (turn z).re = -z.re := by simp [turn]

theorem turn_im (z : ℂ) : (turn z).im = Hh - z.im := by simp [turn]

theorem turn_turn (z : ℂ) : turn (turn z) = z := by simp [turn]

theorem turn_tall {z : ℂ} (hz : z ∈ tall) : turn z ∈ tall :=
  ⟨by rw [turn_re, neg_J]; exact hz.1, by
    rw [turn_im]; exact ⟨by linarith [hz.2.2], by linarith [hz.2.1]⟩⟩

theorem turn_box {z : ℂ} (hz : z ∈ box J 0 Hh) : turn z ∈ box J 0 Hh :=
  ⟨by rw [turn_re, neg_J]; exact hz.1, by
    rw [turn_im]; exact ⟨by linarith [hz.2.2], by linarith [hz.2.1]⟩⟩

theorem turn_diff : Differentiable ℂ turn := by unfold turn; fun_prop

theorem Rail.flip {P : ℂ → ℂ} (h : Rail P) : Rail fun z => P (turn z) where
  cont := h.cont.comp turn_diff.continuous.continuousOn fun _ hz => turn_tall hz
  diff := h.diff.comp turn_diff.differentiableOn fun _ hz => turn_box hz
  inj := fun z hz w hw he => by
    have h1 := h.inj (turn_tall hz) (turn_tall hw) he
    rw [← turn_turn z, h1, turn_turn]
  up := fun z hz => h.up _ (turn_box hz)
  real := fun z hz h0 => h.real _ (by rw [turn_re, neg_J]; exact hz) (by
    rw [turn_im]
    rcases h0 with h0 | h0 <;> rw [h0] <;> norm_num)

variable {P P' : ℂ → ℂ}

theorem Rail.real0 (h : Rail P) : Real0 P := fun z hz h0 => h.real z hz (Or.inl h0)

theorem Rail.rdiff (h : Rail P) : DifferentiableOn ℂ (rf P) (box J (-Hh) Hh) :=
  rf_diff (h.cont.mono low_tall) h.diff h.real0

theorem Rail.nonneg (h : Rail P) {z : ℂ} (hz : z ∈ lowBox) : 0 ≤ (P z).im := by
  rcases eq_or_lt_of_le hz.2.1 with h0 | h0
  · rw [h.real0 z hz.1 h0.symm]
  · exact (h.up z ⟨hz.1, h0, hz.2.2⟩).le

theorem conj_low {z : ℂ} (hz : z ∈ box J (-Hh) Hh) (h : z.im < 0) : conj z ∈ box J 0 Hh :=
  ⟨by rw [Complex.conj_re]; exact hz.1, by
    rw [Complex.conj_im]; exact ⟨by linarith, by linarith [hz.2.1]⟩⟩

theorem Rail.rf_neg (h : Rail P) {z : ℂ} (hz : z ∈ box J (-Hh) Hh) (h0 : z.im < 0) :
    (rf P z).im < 0 := by
  rw [rf_down h0, Complex.conj_im]
  linarith [h.up _ (conj_low hz h0)]

theorem Rail.rinj (h : Rail P) : InjOn (rf P) (box J (-Hh) Hh) := by
  have hsame : ∀ z ∈ box J (-Hh) Hh, 0 ≤ z.im → 0 ≤ (rf P z).im := fun z hz h0 => by
    rw [rf_up h0]
    exact h.nonneg ⟨hz.1, h0, hz.2.2⟩
  intro z hz w hw he
  rcases le_or_gt 0 z.im with h1 | h1 <;> rcases le_or_gt 0 w.im with h2 | h2
  · rw [rf_up h1, rf_up h2] at he
    exact h.inj ⟨hz.1, h1, hz.2.2.le⟩ ⟨hw.1, h2, hw.2.2.le⟩ he
  · exact absurd (he ▸ hsame z hz h1) (not_le.2 (h.rf_neg hw h2))
  · exact absurd (he ▸ hsame w hw h2) (not_le.2 (h.rf_neg hz h1))
  · rw [rf_down h1, rf_down h2] at he
    have h3 := h.inj (box_tall (conj_low hz h1)) (box_tall (conj_low hw h2))
      (by simpa using congrArg conj he)
    simpa using congrArg conj h3

theorem real_box {x : ℝ} (hx : x ∈ J) : (x : ℂ) ∈ box J (-Hh) Hh := ⟨by simpa using hx, by simp⟩

theorem Rail.dpos (h : Rail P) {x : ℝ} (hx : x ∈ J) :
    0 < (deriv (rf P) x).re ∧ (deriv (rf P) x).im = 0 := by
  have hO := isOpen_box isOpen_J (-Hh) Hh
  have hd : HasDerivAt (rf P) (deriv (rf P) x) (x : ℂ) :=
    (h.rdiff.differentiableAt (hO.mem_nhds (real_box hx))).hasDerivAt
  have hne : deriv (rf P) x ≠ 0 :=
    QuantumZipper.CA.deriv_ne_zero_of_injOn hO h.rdiff h.rinj (real_box hx)
  have hre : ∀ y ∈ J, (rf P (y : ℂ)).im = 0 := fun y hy => by
    rw [rf_up (by simp)]
    exact h.real0 _ (by simpa using hy) (by simp)
  have him : (deriv (rf P) x).im = 0 := by
    have h1 : HasDerivAt (fun y : ℝ => (rf P (y : ℂ)).im) (deriv (rf P) x).im x := by
      have h2 := hd.comp_ofReal
      have h3 := Complex.imCLM.hasFDerivAt.comp_hasDerivAt x h2
      exact h3
    have h2 : (fun y : ℝ => (rf P (y : ℂ)).im) =ᶠ[𝓝 x] fun _ => 0 :=
      Filter.mem_of_superset (isOpen_J.mem_nhds hx) hre
    exact h1.unique ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq h2)
  refine ⟨?_, him⟩
  have hreal : (deriv (rf P) x).re ≠ 0 := fun h0 => hne (Complex.ext h0 him)
  refine lt_of_le_of_ne ?_ (Ne.symm hreal)
  -- the vertical derivative
  have h1 : HasDerivAt (fun y : ℝ => (rf P (x + y * Complex.I)).im) (deriv (rf P) x).re 0 := by
    have e1 : HasDerivAt (fun y : ℝ => (x : ℂ) + y * Complex.I) Complex.I 0 := by
      have := ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const Complex.I).const_add (x : ℂ)
      simpa using this
    have e2 : HasDerivAt (rf P) (deriv (rf P) x) ((x : ℂ) + (0 : ℝ) * Complex.I) := by
      simpa using hd
    have e3 := HasDerivAt.comp (h₂ := rf P) (h := fun y : ℝ => (x : ℂ) + y * Complex.I) 0 e2 e1
    have e4 := Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) e3
    have e5 : Complex.imCLM (deriv (rf P) x * Complex.I) = (deriv (rf P) x).re := by simp
    rw [e5] at e4
    exact e4
  have h0 : (rf P (x + (0 : ℝ) * Complex.I)).im = 0 := by simpa using hre x hx
  have h2 := h1.hasDerivWithinAt (s := Ioi 0)
  rw [hasDerivWithinAt_iff_tendsto_slope' (by simp)] at h2
  refine ge_of_tendsto h2 ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with y hy
  rw [slope_def_field, h0, sub_zero, sub_zero]
  refine div_nonneg ?_ hy.1.le
  rw [rf_up (by simpa using hy.1.le)]
  exact h.nonneg ⟨by simpa using hx, by simpa using ⟨hy.1.le, hy.2.trans_le one_le_Hh⟩⟩

/-! ### The pole -/

theorem q_box : q ∈ box J (-Hh) Hh := real_box q_mem

end IGBlueprint.Lib.Wid.N11_1FinRail
