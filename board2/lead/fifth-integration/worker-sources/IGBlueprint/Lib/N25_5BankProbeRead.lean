import IGBlueprint.Lib.N25_5BankProbe
import IGBlueprint.Lib.N4_6TestCode
import IGBlueprint.DiskWindow

/-! The normalized probe varies jointly measurably with its center and
radius. A compact bank interval has a common strip of such probes whose
radii are proportional to their heights above the bank. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Metric
open IGBlueprint QuantumZipper LQGMetric
open LQGMetric.GM
open scoped Classical

namespace IGBlueprint.Lib.N25_5BankProbeRead

open N25_5BankRectangle N25_5BankProbe

/-- The strip immediately above a compact segment of the real bank. -/
def bankStrip (u η : ℝ) : Set ℂ := {z | |z.re| ≤ u ∧ 0 < z.im ∧ z.im ≤ η}

theorem measurableSet_bankStrip (u η : ℝ) : MeasurableSet (bankStrip u η) :=
  (measurableSet_le Complex.continuous_re.abs.measurable measurable_const).inter
    ((measurableSet_lt measurable_const Complex.measurable_im).inter
      (measurableSet_le Complex.measurable_im measurable_const))

/-- A suitable open rectangle for a probe with center z and radius z.im/2. -/
def probeRect (ρ : ℝ) (z : ℂ) : Set ℂ := {w | |w.re| < ρ ∧ 0 < w.im ∧ w.im < 2*z.im}

theorem isOpen_probeRect (ρ : ℝ) (z : ℂ) : IsOpen (probeRect ρ z) :=
  (isOpen_lt Complex.continuous_re.abs continuous_const).inter
    ((isOpen_lt continuous_const Complex.continuous_im).inter (isOpen_lt Complex.continuous_im continuous_const))

theorem probeRect_subset_bankRect (ρ : ℝ) (z : ℂ) : probeRect ρ z ⊆ bankRect (-ρ) ρ (2*z.im) := by
  intro w hw
  change w.re ∈ Ioc (-ρ) ρ ∧ w.im ∈ Ioc 0 (2*z.im)
  exact ⟨⟨(abs_lt.1 hw.1).1,(abs_lt.1 hw.1).2.le⟩,⟨hw.2.1,hw.2.2.le⟩⟩

/-- Uniform geometric clearance of the shrinking probes, along any fixed
compact bank interval in a smaller disk. -/
theorem bank_probe_geometry {r u ρ η s : ℝ} (hu : 0 ≤ u) (hρ : u+η < ρ)
    (hη : 0 < η) (hs : ρ+2*η < s) (hsr : s < r) {z : ℂ} (hz : z ∈ bankStrip u η) :
    0 < z.im/2 ∧ closedBall z (z.im/2) ⊆ probeRect ρ z ∧
      probeRect ρ z ⊆ points (hCap r) ∧ bankRect (-ρ) ρ (2*z.im) ⊆ ball 0 s := by
  have hρ0 : 0 < ρ := by linarith
  have hRect : bankRect (-ρ) ρ (2*z.im) ⊆ ball 0 s := by
    intro w hw
    change w.re ∈ Ioc (-ρ) ρ ∧ w.im ∈ Ioc 0 (2*z.im) at hw
    rw [mem_ball,dist_zero_right]
    have h1 := Complex.norm_le_abs_re_add_abs_im w
    have h2 : |w.re| ≤ ρ := abs_le.2 ⟨hw.1.1.le,hw.1.2⟩
    have h3 : |w.im| ≤ 2*η := by rw [abs_of_nonneg hw.2.1.le]; linarith [hw.2.2,hz.2.2]
    linarith
  have hO : probeRect ρ z ⊆ points (hCap r) := by
    intro w hw
    change w ∈ interior (halfDisk r)
    have hD : IsOpen (halfDisk r) := isOpen_H.inter isOpen_ball
    rw [hD.interior_eq]
    exact ⟨hw.2.1,ball_subset_ball hsr.le (hRect (probeRect_subset_bankRect ρ z hw))⟩
  refine ⟨half_pos hz.2.1,?_,hO,hRect⟩
  intro w hw
  have hd : ‖w-z‖ ≤ z.im/2 := by simpa only [mem_closedBall,dist_eq_norm] using hw
  have hr := (Complex.abs_re_le_norm (w-z)).trans hd
  have hi := (Complex.abs_im_le_norm (w-z)).trans hd
  change |w.re-z.re| ≤ z.im/2 at hr
  change |w.im-z.im| ≤ z.im/2 at hi
  have hr' := (abs_sub_abs_le_abs_sub w.re z.re).trans hr
  exact ⟨by linarith [hz.1,hz.2.2,hr'],by linarith [(abs_le.1 hi).1,hz.2.1],by linarith [(abs_le.1 hi).2,hz.2.1]⟩

/-- A normalized probe family, extended by a zero test outside its
clearance set. -/
def localProbe {V : Window} (Q : Set ℂ) (δ : ℂ → ℝ)
    (hδ : ∀ z ∈ Q, 0 < δ z) (hB : ∀ z ∈ Q, closedBall z (δ z) ⊆ points V) (z : ℂ) : Test V :=
  if hz : z ∈ Q then meanTest z (hδ z hz) (hB z hz) else 0

/-- Joint measurability of the field pairing against a probe with
measurable variable center and radius. -/
theorem measurable_localProbe_read {V : Window} {Q : Set ℂ} {δ : ℂ → ℝ}
    (hQ : MeasurableSet Q) (hm : Measurable δ)
    (hδ : ∀ z ∈ Q, 0 < δ z) (hB : ∀ z ∈ Q, closedBall z (δ z) ⊆ points V) :
    Measurable fun p : ℂ × Fld V => p.2 (localProbe Q δ hδ hB p.1) := by
  let T := localProbe Q δ hδ hB
  have hEval (w : ℂ) : Measurable fun z => T z w := by
    have h (z : ℂ) : T z w = if z ∈ Q then
        ((δ z)^2*(∫ y, radProf 1 y))⁻¹*radProf 1 ((w-z)/(δ z:ℂ)) else 0 := by
      unfold T localProbe
      split_ifs with hz
      · exact congrFun (meanTest_fun z (hδ z hz) (hB z hz)) w
      · rfl
    simp_rw [h]
    exact Measurable.ite hQ (((hm.pow_const 2).mul_const _).inv.mul
      ((contDiff_radProf 1).continuous.measurable.comp
        ((measurable_const.sub measurable_id).div (Complex.continuous_ofReal.measurable.comp hm)))) measurable_const
  obtain ⟨E,hEm,hE⟩ := N4_6TestCode.exists_test_pairing_version hEval
  have he : (fun p : ℂ × Fld V => p.2 (T p.1)) = E := by
    funext p
    exact (hE p.1 p.2 (T p.1) (fun _ => rfl)).symm
  exact he.symm ▸ hEm

end IGBlueprint.Lib.N25_5BankProbeRead
