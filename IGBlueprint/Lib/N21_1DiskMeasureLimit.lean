import IGBlueprint.Lib.N21_1DiskPredRead

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N21_1Pair

/-- A convergence-in-probability statement for measurable real reads is
preserved in both directions under a measurable pushforward. -/
theorem disk_tendstoInMeasure_map_iff {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y]
    {P : Measure Ω} {X : Ω → Y} (hX : Measurable X) {f : ℕ → Y → ℝ} {g : Y → ℝ}
    (hf : ∀ n,Measurable (f n)) (hg : Measurable g) :
    TendstoInMeasure (P.map X) f atTop g ↔ TendstoInMeasure P (fun n => f n ∘ X) atTop (g ∘ X) := by
  unfold TendstoInMeasure
  have he (ε : ℝ≥0∞) (n : ℕ) : (P.map X) {y | ε≤edist (f n y) (g y)}=
      P {ω | ε≤edist ((f n ∘ X) ω) ((g ∘ X) ω)} := by
    rw [Measure.map_apply hX (measurableSet_le measurable_const ((hf n).edist hg))]
    rfl
  simp_rw [he]

/-- Exact radial predictable sums at a measurable finite record stop
have measurable representatives on the continuous radial sample law. -/
theorem ae_disk_raw_sum_eq_read {P : Measure Radial} {a : CircleWord} {q b : ℝ}
    (hc : ∀ᵐ r ∂P,r∈IGBlueprint.Lib.RadTransfer.Cont) (σ : Radial → ℝ≥0) (φ : DiskTest) (n : ℕ) :
    predictableSum (fun r t => against (r.poisson t) φ) (fun t r => r.innovation a q b t) (fun r => (σ r:ℝ≥0∞)) n
       =ᵐ[P] fun r => diskPredRead a q b (fun r => (σ r:ℝ≥0∞)) φ n (encodeRadial r) := by
  filter_upwards [hc] with r hr
  exact (diskPredRead_encode a q b (fun r => (σ r:ℝ≥0∞)) φ n hr).symm

end IGBlueprint.Lib.N21_1Pair
