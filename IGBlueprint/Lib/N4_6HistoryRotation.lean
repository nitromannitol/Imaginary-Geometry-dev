import IGBlueprint.Lib.N4_6HistoryInverse
import IGBlueprint.Lib.N4_6ReflectAccess
import IGBlueprint.Lib.N4_6ChartPrefix

/-! The opening disk value, hence the rotation of the receiving component,
is determined by the stopped history. It is the Borel limit along a fixed
sequence of interior post-stop points. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Metric Complex
open scoped NNReal ENNReal Classical ComplexConjugate

namespace IGBlueprint.Lib.N4_6HistoryRotation

open IGBlueprint InteractingSLE IGBlueprint.Lib.N4_6ClearArc
open IGBlueprint.Lib.N4_6HistoryInverse IGBlueprint.Lib.N4_6HistoryRead
open IGBlueprint.Lib.N4_6PostPhys IGBlueprint.Lib.N4_6ReflectAccess
open InteractingSLE.LocalExt
open QuantumZipper (Hbar)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

/-- A finite physical inverse chart, with zero default off its compact
spherical image. -/
def bankInverse (C : Cap) (A : BankView) (z : Sph) : ℂ :=
  if z ∈ A.neighborhood C then value (InverseOn A.f (closure (onSphere C.inside)) z) else 0

theorem measurable_bankInverse {C : Cap} (hC : C.valid) {A : BankView} {v : ℝ} {s : Side}
    (hA : A.good C v s) : Measurable (bankInverse C A) := by
  let K := A.neighborhood C
  have hK : IsCompact K := isClosed_closure.isCompact.image_of_continuousOn hA.2.1
  have hF (z : Sph) (hz : z ∈ K) : InverseOn A.f (closure (onSphere C.inside)) z ≠ pole :=
    fun he => hC.2.2.2.2.2.2.2 (he ▸ (inverse_spec hA hz).1)
  have hc : ContinuousOn (value ∘ InverseOn A.f (closure (onSphere C.inside))) K := by
    intro z hz
    exact ContinuousAt.comp_continuousWithinAt (g := value) (N4_5.continuousAt_value (hF z hz)) ((continuousOn_inverse hA) z hz)
  exact hc.measurable_piecewise continuousOn_const hK.isClosed.measurableSet

/-- The physical inverse map evaluated from the stopped-history chart. -/
def histBankPoint {nL nR : ℕ} (C : Cap) (A : BankView) (y : DrivingHist nL nR) (z : ℂ) : ℂ :=
  bankInverse C A (pt (histInv y z))

theorem measurable_histBankPoint {C : Cap} (hC : C.valid) {A : BankView} {v : ℝ} {s : Side}
    (hA : A.good C v s) (nL nR : ℕ) : Measurable fun p : DrivingHist nL nR × ℂ => histBankPoint C A p.1 p.2 :=
  (measurable_bankInverse hC hA).comp (IGBlueprint.Lib.PathMeasurable.measurable_pt.comp measurable_histInv)

/-- The recorded chart agrees with the actual selected zip chart throughout
the open half-plane. Thus on a valid receiving image their physical inverses
are the same. -/
theorem histBankPoint_eq {nL nR : ℕ} {C : Cap} {A : BankView} {a : Stage} {t : ℝ≥0}
    {y : DrivingHist nL nR} (he : histChart y = N37_3.lchart a.toDrive.realDriver t)
    {z : ℂ} (hz : z ∈ QuantumZipper.H) (hZip : a.zipChart t (pt z) = pt (a.unzip t z))
    (hm : a.zipChart t (pt z) ∈ A.neighborhood C) :
    histBankPoint C A y z = postPhys C A a t z := by
  unfold histBankPoint histInv
  rw [if_pos hz,he]
  change bankInverse C A (pt (a.unzip t z)) = _
  rw [← hZip,bankInverse,if_pos hm]
  rfl

/-- The fixed sequence used to read the boundary value at the opening. -/
def openingProbe (n : ℕ) : ℂ := ((1 / ((n : ℝ)+1) : ℝ) : ℂ)*I

theorem openingProbe_mem (n : ℕ) : openingProbe n ∈ QuantumZipper.H := by
  change 0 < (openingProbe n).im
  unfold openingProbe
  rw [Complex.mul_im]
  simp only [ofReal_re,I_im,ofReal_im,I_re,mul_one,mul_zero,add_zero]
  positivity

theorem openingProbe_tendsto : Tendsto openingProbe atTop (𝓝[QuantumZipper.H] (0 : ℂ)) := by
  apply tendsto_nhdsWithin_iff.2
  refine ⟨?_,Eventually.of_forall openingProbe_mem⟩
  have h : Tendsto (fun n : ℕ => 1/((n : ℝ)+1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have h' : Tendsto (fun n : ℕ => ((1/((n : ℝ)+1) : ℝ) : ℂ)) atTop (𝓝 (0 : ℂ)) := by
    simpa only [Function.comp_def,ofReal_zero] using (continuous_ofReal.continuousAt (x := (0 : ℝ))).tendsto.comp h
  unfold openingProbe
  simpa only [zero_mul] using h'.mul_const Complex.I

/-- Read the opening disk value from the stopped prefix and history chart. -/
def histOpening {nL nR : ℕ} (C : Cap) (A : BankView) (Φ : Curve → ℂ → ℂ) (y : DrivingHist nL nR) : ℂ :=
  limUnder atTop fun n => Φ (histPrefix y) (histBankPoint C A y (openingProbe n))

theorem measurable_histOpening {nL nR : ℕ} {C : Cap} (hC : C.valid) {A : BankView} {v : ℝ} {s : Side}
    (hA : A.good C v s) {Φ : Curve → ℂ → ℂ} (hΦ : Measurable fun p : Curve × ℂ => Φ p.1 p.2) :
    Measurable (histOpening (nL := nL) (nR := nR) C A Φ) := by
  refine (StronglyMeasurable.limUnder fun n => ?_).measurable
  exact (hΦ.comp ((measurable_histPrefix nL nR).prodMk
    ((measurable_histBankPoint hC hA nL nR).comp (measurable_id.prodMk measurable_const)))).stronglyMeasurable

/-- On an actual alive stop, a genuine reflected access reads the exact same
boundary value as the measurable history limit. -/
theorem histOpening_eq {nL nR : ℕ} {C : Cap} {A : BankView} {v : ℝ} {s : Side}
    (hA : A.good C v s) {Φ : Curve → ℂ → ℂ} {a : Stage} {t : ℝ≥0} {y : DrivingHist nL nR}
    (hprefix : histPrefix y = a.segment t) (hchart : histChart y = N37_3.lchart a.toDrive.realDriver t)
    (hg : a.generated) (hW : Continuous a.W) (h0 : a.W 0 = 0) (ht0 : 0 < t) (ht : (t : ℝ≥0∞) < a.life)
    {r : ℝ} (hr : 0 < r)
    (hm : ∀ z ∈ ball (0 : ℂ) r ∩ QuantumZipper.H, a.zipChart t (pt z) ∈ A.neighborhood C)
    {g : ℂ} (hlim : Tendsto (Φ (a.segment t) ∘ postPhys C A a t) (𝓝[QuantumZipper.H] (0 : ℂ)) (𝓝 g)) :
    histOpening C A Φ y = g := by
  have hZ := zipChart_geom hg hW h0 ht0 ht
  apply Tendsto.limUnder_eq
  refine (hlim.comp openingProbe_tendsto).congr' ?_
  have hev := openingProbe_tendsto.eventually (nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) hr))
  filter_upwards [hev] with n hn
  have hnH := openingProbe_mem n
  change Φ (a.segment t) (postPhys C A a t (openingProbe n)) = Φ (histPrefix y) (histBankPoint C A y (openingProbe n))
  rw [hprefix,histBankPoint_eq hchart hnH (hZ.2.2.1 _ hnH) (hm _ ⟨hn,hnH⟩)]

end IGBlueprint.Lib.N4_6HistoryRotation
