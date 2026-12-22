import IGBlueprint.Lib.N11_1FinRail

/-! # Node 11.1: moving the pole to a point of the rail -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open Filter Topology Set Function Metric
open QuantumZipper.CA.Koebe (koebeCovConst koebeCovConst_pos koebeDistExp koebeDistExp_pos)
open IGBlueprint.Lib.N11_1FinCov (box isOpen_box box_mono)
open scoped ComplexConjugate

namespace IGBlueprint.Lib.N11_1FinRail

def tall : Set ℂ := {z | z.re ∈ J ∧ z.im ∈ Icc 0 1}

/-- A map of the rectangle into the half-plane with real rails. -/
structure Rail (P : ℂ → ℂ) : Prop where
  cont : ContinuousOn P tall
  diff : DifferentiableOn ℂ P (box J 0 1)
  inj : InjOn P tall
  up : ∀ z ∈ box J 0 1, 0 < (P z).im
  real : ∀ z : ℂ, z.re ∈ J → (z.im = 0 ∨ z.im = 1) → (P z).im = 0

theorem box_tall : box J 0 1 ⊆ tall := fun _ hz => ⟨hz.1, hz.2.1.le, hz.2.2.le⟩

theorem low_tall : lowBox ⊆ tall := fun _ hz => ⟨hz.1, hz.2.1, hz.2.2.le⟩

def turn (z : ℂ) : ℂ := Complex.I - z

theorem turn_re (z : ℂ) : (turn z).re = -z.re := by simp [turn]

theorem turn_im (z : ℂ) : (turn z).im = 1 - z.im := by simp [turn]

theorem turn_turn (z : ℂ) : turn (turn z) = z := by simp [turn]

theorem neg_J {x : ℝ} : -x ∈ J ↔ x ∈ J := by rw [mem_J, mem_J, abs_neg]

theorem turn_tall {z : ℂ} (hz : z ∈ tall) : turn z ∈ tall :=
  ⟨by rw [turn_re, neg_J]; exact hz.1, by
    rw [turn_im]; exact ⟨by linarith [hz.2.2], by linarith [hz.2.1]⟩⟩

theorem turn_box {z : ℂ} (hz : z ∈ box J 0 1) : turn z ∈ box J 0 1 :=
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

theorem Rail.rdiff (h : Rail P) : DifferentiableOn ℂ (rf P) (box J (-1) 1) :=
  rf_diff (h.cont.mono low_tall) h.diff h.real0

theorem Rail.nonneg (h : Rail P) {z : ℂ} (hz : z ∈ lowBox) : 0 ≤ (P z).im := by
  rcases eq_or_lt_of_le hz.2.1 with h0 | h0
  · rw [h.real0 z hz.1 h0.symm]
  · exact (h.up z ⟨hz.1, h0, hz.2.2⟩).le

theorem conj_low {z : ℂ} (hz : z ∈ box J (-1) 1) (h : z.im < 0) : conj z ∈ box J 0 1 :=
  ⟨by rw [Complex.conj_re]; exact hz.1, by
    rw [Complex.conj_im]; exact ⟨by linarith, by linarith [hz.2.1]⟩⟩

theorem Rail.rf_neg (h : Rail P) {z : ℂ} (hz : z ∈ box J (-1) 1) (h0 : z.im < 0) :
    (rf P z).im < 0 := by
  rw [rf_down h0, Complex.conj_im]
  linarith [h.up _ (conj_low hz h0)]

theorem Rail.rinj (h : Rail P) : InjOn (rf P) (box J (-1) 1) := by
  have hsame : ∀ z ∈ box J (-1) 1, 0 ≤ z.im → 0 ≤ (rf P z).im := fun z hz h0 => by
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

theorem real_box {x : ℝ} (hx : x ∈ J) : (x : ℂ) ∈ box J (-1) 1 := ⟨by simpa using hx, by simp⟩

theorem Rail.dpos (h : Rail P) {x : ℝ} (hx : x ∈ J) :
    0 < (deriv (rf P) x).re ∧ (deriv (rf P) x).im = 0 := by
  have hO := isOpen_box isOpen_J (-1) 1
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
  exact h.nonneg ⟨by simpa using hx, by simpa using ⟨hy.1.le, hy.2⟩⟩

/-! ### The pole -/

def q : ℂ := ((7 / 2 : ℝ) : ℂ)

theorem q_mem : (7 / 2 : ℝ) ∈ J := by rw [mem_J, abs_of_pos] <;> norm_num

theorem q_box : q ∈ box J (-1) 1 := real_box q_mem

/-- The slope at the pole. -/
def cf (P : ℂ → ℂ) : ℂ := deriv (rf P) q

theorem Rail.cf_ne (h : Rail P) : cf P ≠ 0 := fun h0 => by
  have := (h.dpos q_mem).1
  rw [show deriv (rf P) ((7 / 2 : ℝ) : ℂ) = cf P from rfl, h0] at this
  exact lt_irrefl _ this

theorem Rail.cf_real (h : Rail P) : cf P = ((cf P).re : ℂ) :=
  Complex.ext rfl (by rw [Complex.ofReal_im]; exact (h.dpos q_mem).2)

theorem Rail.cf_pos (h : Rail P) : 0 < (cf P).re := (h.dpos q_mem).1

theorem ball_q {ρ : ℝ} (hρ : ρ ≤ 1 / 2) : ball q ρ ⊆ box J (-1) 1 := fun z hz => by
  rw [mem_ball, dist_eq_norm] at hz
  have e1 := (Complex.abs_re_le_norm (z - q)).trans_lt hz
  have e2 := (Complex.abs_im_le_norm (z - q)).trans_lt hz
  simp only [Complex.sub_re, Complex.sub_im, q, Complex.ofReal_re, Complex.ofReal_im, abs_lt] at e1 e2
  exact ⟨⟨by linarith [e1.1], by linarith [e1.2]⟩, by linarith [e2.1], by linarith [e2.2]⟩

theorem rf_q (P : ℂ → ℂ) : rf P q = P q := rf_up (by simp [q])

/-- **The quarter bound at the pole.** -/
theorem Rail.far (h : Rail P) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 2) {ζ : ℂ}
    (hζ : ζ ∉ rf P '' ball q ρ) : koebeCovConst * ρ * ‖cf P‖ ≤ ‖ζ - P q‖ := by
  have h1 := QuantumZipper.CA.Koebe.koebeCovConst_mul_le_infDist_of_mem (h.rdiff.mono (ball_q hρ))
    (h.rinj.mono (ball_q hρ)) (mem_ball_self hρ0)
  rw [dist_self, sub_zero, rf_q] at h1
  refine h1.trans ((infDist_le_dist_of_mem hζ).trans_eq ?_)
  rw [dist_eq_norm, norm_sub_rev]

theorem Rail.far_box (h : Rail P) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 2) {z : ℂ}
    (hz : z ∈ box J (-1) 1) (hzq : z ∉ ball q ρ) :
    koebeCovConst * ρ * ‖cf P‖ ≤ ‖rf P z - P q‖ := by
  refine h.far hρ0 hρ ?_
  rintro ⟨w, hw, he⟩
  exact hzq (h.rinj (ball_q hρ hw) hz he ▸ hw)

theorem Rail.far_up (h : Rail P) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 2) {ζ : ℂ} (hζ : 0 < ζ.im)
    (hn : ζ ∉ P '' (box J 0 1 ∩ ball q ρ)) : koebeCovConst * ρ * ‖cf P‖ ≤ ‖ζ - P q‖ := by
  refine h.far hρ0 hρ ?_
  rintro ⟨w, hw, he⟩
  have hwb := ball_q hρ hw
  rcases le_or_gt w.im 0 with h0 | h0
  · rcases eq_or_lt_of_le h0 with h1 | h1
    · rw [rf_up h1.ge] at he
      rw [← he, h.real0 w hwb.1 h1] at hζ
      exact lt_irrefl _ hζ
    · rw [← he] at hζ
      exact absurd (h.rf_neg hwb h1) (not_lt.2 hζ.le)
  · rw [rf_up h0.le] at he
    exact hn ⟨w, ⟨⟨hwb.1, h0, hwb.2.2⟩, hw⟩, he⟩

/-- The constant bounding the map with the moved pole. -/
def CT : ℝ := 4 / koebeCovConst

theorem CT_pos : 0 < CT := by have := koebeCovConst_pos; unfold CT; positivity

/-- The coordinate with the pole at `q`, as a function of the old coordinate. -/
def mv (P : ℂ → ℂ) (ζ : ℂ) : ℂ := -(cf P) / (ζ - P q)

theorem Rail.mv_le (h : Rail P) {ζ : ℂ} (hb : koebeCovConst * (1 / 4) * ‖cf P‖ ≤ ‖ζ - P q‖) :
    ‖mv P ζ‖ ≤ CT := by
  have h1 := norm_pos_iff.2 h.cf_ne
  have h2 := koebeCovConst_pos
  have h3 : 0 < koebeCovConst * (1 / 4) * ‖cf P‖ := by positivity
  rw [mv, norm_div, norm_neg, div_le_iff₀ (h3.trans_le hb)]
  calc ‖cf P‖ = CT * (koebeCovConst * (1 / 4) * ‖cf P‖) := by
        rw [CT]
        field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hb CT_pos.le

end IGBlueprint.Lib.N11_1FinRail
