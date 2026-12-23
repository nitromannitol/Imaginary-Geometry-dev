import IGBlueprint.Lib.N46_2FinCam
import IGBlueprint.Lib.N34_5FinPrjRec
import IGBlueprint.Lib.N2_3Obs

/-!
# Node 46.2: the section pinned outside the domain

`pinIx`: the number of the pin window. `good_pin`: the pin window is a disk compactly inside the given window, off zero.
`pinned_add`: the pinned section follows a test function supported in the domain. `measurable_pinnedAt`: the pinned
section is a measurable function of the domain and the field.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real ENNReal

namespace IGBlueprint.Lib.N46_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N34_5FinPrj (winA meas_winA)

/-! ### The pin window -/

theorem basis_spec : DenseRange pinBasis ∧ ∀ i, ratPoint (pinBasis i).1 ∧ ∃ r : ℚ, (pinBasis i).2 = r := by
  refine Classical.epsilon_spec (p := fun q : ℕ → ℂ × ℝ => DenseRange q ∧ ∀ i, ratPoint (q i).1 ∧ ∃ r : ℚ, (q i).2 = r) ?_
  let e : ℚ × ℚ × ℚ → ℂ × ℝ := fun q => ((q.1 : ℂ) + (q.2.1 : ℂ) * Complex.I, (q.2.2 : ℝ))
  have he : DenseRange e := by
    have h1 : DenseRange fun q : ℚ × ℚ × ℚ => ((q.1 : ℝ), (q.2.1 : ℝ), (q.2.2 : ℝ)) :=
      Rat.denseRange_cast.prodMap (Rat.denseRange_cast.prodMap Rat.denseRange_cast)
    let f : ℝ × ℝ × ℝ → ℂ × ℝ := fun q => ((q.1 : ℂ) + (q.2.1 : ℂ) * Complex.I, q.2.2)
    have hf : Continuous f := by fun_prop
    have hs : Function.Surjective f := fun z => ⟨(z.1.re, z.1.im, z.2), Prod.ext (Complex.re_add_im _) rfl⟩
    have h2 := hs.denseRange.comp h1 hf
    convert h2 using 1
    funext q; simp [e, f]
  obtain ⟨u, hu⟩ := exists_surjective_nat (ℚ × ℚ × ℚ)
  refine ⟨fun n => e (u n), by show Dense (range (e ∘ u)); rw [hu.range_comp]; exact he, fun i => ⟨⟨_, _, rfl⟩, _, rfl⟩⟩

/-- The disks which may be the pin window of `B`. -/
def Pins (B : Window) : Set ℕ := {i | 0 < (pinBasis i).2 ∧ insideCompactly (ballWin (pinBasis i).1 (pinBasis i).2) B ∧
  (0 : ℂ) ∉ closure (points (ballWin (pinBasis i).1 (pinBasis i).2))}

def pinIx (B : Window) : ℕ := sInf (Pins B)

def disk (i : ℕ) : Window := ballWin (pinBasis i).1 (pinBasis i).2

theorem pin_eq (B : Window) : pinWindow B = disk (pinIx B) := rfl

theorem points_disk (i : ℕ) : points (disk i) = Metric.ball (pinBasis i).1 (pinBasis i).2 := Metric.isOpen_ball.interior_eq

theorem pins_nonempty {B : Window} (h : (points B).Nonempty) : (Pins B).Nonempty := by
  obtain ⟨z, hz, hz0⟩ : ∃ z ∈ points B, z ≠ 0 := by
    by_contra hc
    push Not at hc
    obtain ⟨w, hw⟩ := h
    have h1 : points B = {0} := Subset.antisymm hc (singleton_subset_iff.2 (hc w hw ▸ hw))
    have h2 : IsOpen ({0} : Set ℂ) := h1 ▸ B.isOpen
    exact not_isOpen_singleton (0 : ℂ) h2
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 (B.isOpen.inter isOpen_compl_singleton) z ⟨hz, hz0⟩
  have hO : IsOpen (Metric.ball z (ε / 4) ×ˢ Ioo (0 : ℝ) (ε / 4)) := Metric.isOpen_ball.prod isOpen_Ioo
  obtain ⟨i, h1, h2, h3⟩ := basis_spec.1.exists_mem_open hO ⟨(z, ε / 8), Metric.mem_ball_self (by linarith), by
    constructor <;> linarith⟩
  have hs : closure (points (ballWin (pinBasis i).1 (pinBasis i).2)) ⊆ Metric.ball z ε := by
    have h4 : points (ballWin (pinBasis i).1 (pinBasis i).2) = _ := points_disk i
    rw [h4]
    refine Metric.closure_ball_subset_closedBall.trans fun w hw => ?_
    have h5 : dist w (pinBasis i).1 ≤ (pinBasis i).2 := hw
    have h6 : dist (pinBasis i).1 z < ε / 4 := h1
    have := dist_triangle w (pinBasis i).1 z
    exact Metric.mem_ball.2 (by linarith)
  refine ⟨i, h2, ⟨?_, fun w hw => (hb (hs hw)).1⟩, fun h0 => (hb (hs h0)).2 rfl⟩
  exact (Metric.isBounded_ball.subset (subset_closure.trans hs)).isCompact_closure

theorem good_pin {B : Window} (h : (points B).Nonempty) : pinIx B ∈ Pins B := Nat.sInf_mem (pins_nonempty h)

theorem disk_nonempty {i : ℕ} (h : 0 < (pinBasis i).2) : (points (disk i)).Nonempty := by
  rw [points_disk]; exact ⟨_, Metric.mem_ball_self h⟩

theorem measurable_pins (i : ℕ) : MeasurableSet {B : Window | i ∈ Pins B} := by
  by_cases h : 0 < (pinBasis i).2 ∧ IsCompact (closure (points (disk i))) ∧ (0 : ℂ) ∉ closure (points (disk i))
  · have e : {B : Window | i ∈ Pins B} = {B : Window | closure (points (disk i)) ⊆ points B} := by
      ext B; exact ⟨fun hB => hB.2.1.2, fun hB => ⟨h.1, ⟨h.2.1, hB⟩, h.2.2⟩⟩
    rw [e]; exact N2_3.measurableSet_subset_window h.2.1
  · have e : {B : Window | i ∈ Pins B} = ∅ := by
      ext B; exact ⟨fun hB => h ⟨hB.1, hB.2.1.1, hB.2.2⟩, fun hB => hB.elim⟩
    rw [e]; exact MeasurableSet.empty

theorem measurable_pinIx : Measurable pinIx := by
  refine measurable_to_countable' fun n => ?_
  have e : pinIx ⁻¹' {n} = ({B | n ∈ Pins B} ∩ ⋂ m : ℕ, ⋂ _ : m < n, {B | m ∈ Pins B}ᶜ) ∪
      ((⋂ m : ℕ, {B | m ∈ Pins B}ᶜ) ∩ {_B | n = 0}) := by
    ext B
    simp only [mem_preimage, mem_singleton_iff, mem_union, mem_inter_iff, mem_iInter, mem_compl_iff, mem_ofPred_eq]
    constructor
    · rintro rfl
      by_cases h : (Pins B).Nonempty
      · exact Or.inl ⟨Nat.sInf_mem h, fun m hm => Nat.notMem_of_lt_sInf hm⟩
      · rw [not_nonempty_iff_eq_empty] at h
        exact Or.inr ⟨fun m => by rw [h]; exact id, by unfold pinIx; rw [h, Nat.sInf_empty]⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact le_antisymm (Nat.sInf_le h1) (not_lt.1 fun h => h2 _ h (Nat.sInf_mem ⟨_, h1⟩))
      · have : Pins B = ∅ := eq_empty_of_forall_notMem h1
        unfold pinIx; rw [this, Nat.sInf_empty, h2]
  rw [e]
  exact ((measurable_pins n).inter (MeasurableSet.iInter fun m => MeasurableSet.iInter fun _ => (measurable_pins m).compl)).union
    ((MeasurableSet.iInter fun m => (measurable_pins m).compl).inter (MeasurableSet.const _))

/-! ### The pinned section -/

variable {r : ℝ}

/-- The test on the plane which reads the pin. -/
def pinTest (i : ℕ) : PlaneTest := asTest ⊤ (unitTest (disk i))

/-- The integer which brings the value at the pin into `[0, r)`. -/
def pinInt (r : ℝ) (i : ℕ) (h : PlaneField) : ℤ := -⌊h (pinTest i) / r⌋

theorem read_pin {i : ℕ} (hi : 0 < (pinBasis i).2) (h : PlaneField) (c : ℝ) :
    restrictField (disk i) (shift h c) (unitTest (disk i)) = h (pinTest i) + c := by
  rw [N25_2.restrictField_shift, N25_2Pin.shift_apply, N25_2Pin.mass_unitTest (disk_nonempty hi), mul_one,
    N2_3R.restrictField_apply le_top]
  rfl

theorem pinInt_spec (hr : 0 < r) {i : ℕ} (hi : 0 < (pinBasis i).2) (h : PlaneField) (j : ℤ) :
    restrictField (disk i) (shift h (j * r)) (unitTest (disk i)) ∈ Ico 0 r ↔ j = pinInt r i h := by
  rw [read_pin hi]
  set c := h (pinTest i)
  have e : c + j * r ∈ Ico 0 r ↔ ⌊c / r⌋ = -j := by
    rw [Int.floor_eq_iff, mem_Ico, le_div_iff₀ hr, div_lt_iff₀ hr]
    push_cast
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  rw [e]
  show _ ↔ j = -⌊c / r⌋
  constructor <;> intro h1 <;> omega

/-- The section pinned at the disk `i`. -/
def pinnedAt (r : ℝ) (i : ℕ) (h : PlaneField) : PlaneField := shift h (pinInt r i h * r)

theorem index_eq (hr : 0 < r) {B : Window} (hB : (points B).Nonempty) (g : WPField r) :
    exteriorIndex g B = pinInt r (pinIx B) g.rep := by
  have hi := (good_pin hB).1
  have h := Classical.epsilon_spec (p := fun j : ℤ => restrictField (disk (pinIx B)) (shift g.rep (j * r))
    (unitTest (disk (pinIx B))) ∈ Ico 0 r) ⟨_, (pinInt_spec hr hi _ _).2 rfl⟩
  exact (pinInt_spec hr hi _ _).1 h

theorem pinned_eq (hr : 0 < r) {U : Window} (hU : (points (out U)).Nonempty) (g : WPField r) :
    pinned U g = pinnedAt r (pinIx (out U)) g.rep := by
  unfold pinned pinnedAt; rw [index_eq hr hU]

theorem pinnedAt_shift (hr : 0 < r) (i : ℕ) (hi : 0 < (pinBasis i).2) (h : PlaneField) (k : ℤ) :
    pinnedAt r i (shift h (k * r)) = pinnedAt r i h := by
  have h1 := (pinInt_spec hr hi h (k + pinInt r i (shift h (k * r)))).1 (by
    have := (pinInt_spec hr hi (shift h (k * r)) _).2 rfl
    rw [N25_2Pin.shift_shift] at this
    have e : ((k + pinInt r i (shift h (k * r)) : ℤ) : ℝ) * r = k * r + pinInt r i (shift h (k * r)) * r := by
      push_cast; ring
    rw [e]; exact this)
  unfold pinnedAt
  rw [N25_2Pin.shift_shift, ← h1]
  congr 1; push_cast; ring

theorem pinTest_coe (i : ℕ) (z : ℂ) : pinTest i z = unitTest (disk i) z := by
  unfold pinTest
  rw [N2_3R.asTest_eq le_top]
  simp [N2_3R.incl, TestFunction.monoCLM_apply]

/-- The pin does not see a test function which vanishes on the disk. -/
theorem pinTest_reg {i : ℕ} {ψ : PlaneTest} (h : ∀ z ∈ points (disk i), ψ z = 0) : regular ⊤ ψ (pinTest i) = 0 := by
  rw [N34_5FinPrj.reg_test]
  refine integral_eq_zero_of_ae (ae_of_all _ fun z => ?_)
  show ψ z * pinTest i z = 0
  by_cases hz : z ∈ points (disk i)
  · rw [h z hz, zero_mul]
  · rw [pinTest_coe, image_eq_zero_of_notMem_tsupport fun h1 => hz ((unitTest (disk i)).tsupport_subset h1), mul_zero]

theorem pinnedAt_reg {i : ℕ} {ψ : PlaneTest} (h : ∀ z ∈ points (disk i), ψ z = 0) (k : PlaneField) :
    pinnedAt r i (k + regular ⊤ ψ) = pinnedAt r i k + regular ⊤ ψ := by
  have e : pinInt r i (k + regular ⊤ ψ) = pinInt r i k := by
    unfold pinInt
    have : (k + regular ⊤ ψ) (pinTest i) = k (pinTest i) + regular ⊤ ψ (pinTest i) := rfl
    rw [this, pinTest_reg h, add_zero]
  unfold pinnedAt
  rw [e, shift_add_reg]

theorem pinnedAt_add (hr : 0 < r) {i : ℕ} (hi : 0 < (pinBasis i).2) {ψ : PlaneTest} (h : ∀ z ∈ points (disk i), ψ z = 0)
    (g : WPField r) : pinnedAt r i (add ψ g).rep = pinnedAt r i g.rep + regular ⊤ ψ := by
  obtain ⟨k, hk⟩ := rep_add hr ψ g
  rw [hk, pinnedAt_shift hr i hi, pinnedAt_reg h]

theorem points_out (U : Window) : points (out U) = (closure (points U))ᶜ := by
  show interior (points U)ᶜ = _
  rw [interior_compl]

theorem out_eq (U : Window) : out U = winA U := by
  refine SetLike.coe_injective ?_
  show points (out U) = points (winA U)
  rw [points_out]
  exact (isClosed_closure.isOpen_compl.interior_eq).symm

theorem measurable_out : Measurable out := by
  rw [show out = winA from funext out_eq]; exact meas_winA

theorem off_disk {U : Window} (hU : (points (out U)).Nonempty) {ψ : PlaneTest} (hψ : tsupport ψ ⊆ points U) :
    ∀ z ∈ points (disk (pinIx (out U))), ψ z = 0 := fun z hz => by
  have h1 := (good_pin hU).2.1.2 (subset_closure hz)
  rw [points_out] at h1
  exact image_eq_zero_of_notMem_tsupport fun h2 => h1 (subset_closure (hψ h2))

/-- **The pinned section follows a test function supported in the domain.** -/
theorem pinned_add (hr : 0 < r) {U : Window} (hU : (points (out U)).Nonempty) {ψ : PlaneTest} (hψ : tsupport ψ ⊆ points U)
    (g : WPField r) : pinned U (add ψ g) = pinned U g + regular ⊤ ψ := by
  rw [pinned_eq hr hU, pinned_eq hr hU, pinnedAt_add hr (good_pin hU).1 (off_disk hU hψ)]

theorem measurable_pinnedAt (i : ℕ) : Measurable (pinnedAt r i) := by
  have h : Measurable fun h : PlaneField => ((pinInt r i h : ℤ) : ℝ) * r :=
    ((measurable_from_top (f := fun n : ℤ => (n : ℝ))).comp
      ((LQGMetric.measurable_distOn_apply (pinTest i)).div_const r).floor.neg).mul_const r
  exact N25_1Fin.measurable_shift.comp (measurable_id.prodMk h)

/-- The pinned section as a function of the domain and the field. -/
def pinnedOf (r : ℝ) (q : Window × PlaneField) : PlaneField := pinnedAt r (pinIx (out q.1)) q.2

theorem measurable_pinnedOf : Measurable (pinnedOf r) := by
  have h : Measurable fun q : ℕ × PlaneField => pinnedAt r q.1 q.2 := measurable_from_prod_countable_right measurable_pinnedAt
  exact h.comp (((measurable_pinIx.comp measurable_out).comp measurable_fst).prodMk measurable_snd)

/-- The value of a pinned section on a test of mass zero. -/
theorem pinned_mass (U : Window) (g : WPField r) {φ : PlaneTest} (h : mass φ = 0) : pinned U g φ = g.rep φ := by
  unfold pinned; rw [N25_2Pin.shift_apply, h, mul_zero, add_zero]

end IGBlueprint.Lib.N46_2Fin
