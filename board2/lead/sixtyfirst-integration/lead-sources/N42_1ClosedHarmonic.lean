import IGBlueprint.Lib.N42_1Announced
import IGBlueprint.Lib.N42_1HarmonicLimit
import IGBlueprint.Lib.N42_1ClosedMean
import IGBlueprint.Lib.N4_5CompactMeanLimit

/-! The conditional field mean at the closed horizon is harmonic off
the entire actual stopped trace. The earlier master fields converge
on every tested coordinate by the increasing-record martingale theorem.
This retains the cut-off components as well as the active component. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N42_1ClosedHarmonic

open N42_1Announced N42_1HarmonicLimit N2_2Integrand N4_1 N4_5L
open InteractingSLE InteractingSLE.LocalSets LQGMetric

theorem stopped_open {a : Stage} (ha : a.generated) {s : ℝ≥0∞} (hs : s ≤ a.life) :
    IsOpen (stoppedDomain a s) ∧ stoppedDomain a s ⊆ H := by
  by_cases ht : s = ⊤
  · rw [stoppedDomain,if_pos ht]
    exact ⟨(N4_5K.offTr a.path).isOpen,N4_5K.offTr_sub a.path⟩
  · rw [stoppedDomain,if_neg ht,N4_5ZP.offAt_eq]
    refine ⟨QuantumZipper.isOpen_H.sdiff ?_,sdiff_subset⟩
    exact (isCompact_Icc.image_of_continuousOn (ha.1.2.1.mono fun t ht =>
      (ENNReal.coe_le_coe.2 ht.2).trans (ENNReal.coe_toNNReal_le_self.trans hs))).isClosed

theorem stopped_subset {a : Stage} (ha : a.generated) {s t : ℝ≥0∞} (ht : t ≤ s) :
    stoppedDomain a s ⊆ offAt a t := by
  by_cases htop : s = ⊤
  · rw [stoppedDomain,if_pos htop]
    exact N4_5CompactMeanLimit.subset_offAt ha (fun _ h => h) t
  · rw [stoppedDomain,if_neg htop]
    exact N4_5ZO.offAt_anti ht htop

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {q : ℝ} {P : Measure Ω}
  {F : Filtration ℝ≥0 mΩ} {w : Word} {X : Ω → Stage} {B : ℝ≥0 → Ω → ℝ} {h : Ω → HField}

/-- All earlier stopped mean distributions converge on each fixed test to
the exact stochastic-integral reader at the announced closed horizon. -/
theorem tested_mean_limit (hq : 0 < q) (hw : w.ordered)
    (hC : SignedCoupling q w P F X B h) [IsProbabilityMeasure P]
    (r : RecordedDrive w X) {τ : ℕ → Ω → ℝ≥0∞}
    (hτ : ∀ n, IsStoppingTime (driveInfo P w X r) (τ n))
    (hτζ : ∀ n, ∀ᵐ ω ∂P, τ n ω < (X ω).life)
    (hmono : Monotone τ) {σ : Ω → ℝ≥0∞}
    (hσ : IsStoppingTime (driveInfo P w X r) σ) (hle : ∀ n, τ n ≤ σ)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun n => τ n ω) atTop (𝓝 (σ ω)))
    {Mn : ℕ → Ω → HField} {M : Ω → HField}
    (hmn : ∀ n φ, (fun ω => Mn n ω φ) =ᵐ[P]
      fun ω => meanD w q φ - ilimF hC (isStoppingTime_filt hC r (hτ n)) φ ω)
    (hm : ∀ φ, (fun ω => M ω φ) =ᵐ[P]
      fun ω => meanD w q φ - ilimF hC (isStoppingTime_filt hC r hσ) φ ω)
    (φ : HTest) :
    ∀ᵐ ω ∂P, Tendsto (fun n => Mn n ω φ) atTop (𝓝 (M ω φ)) := by
  let G := ⨆ n, (hτ n).measurableSpace
  letI := mΩ
  have hG : G ≤ hσ.measurableSpace := iSup_le fun n => (hτ n).measurableSpace_mono hσ (hle n)
  have ha (t : ℝ) := aesm_terminal_record (A := ⟨w,id,fun _ => 0⟩) hq hC r hτ hτζ hmono hσ hle hlim (t • φ) (t • φ)
  have hc := ambient_reference_cond_mean hq hw hC r hσ hG φ (fun t => (ha t).1) (fun t => (ha t).2)
  have hcn := fun n => condExp_centred hC hq hw r (hτ n) (hτζ n) φ
  have ht := tendsto_ae_condExp (μ := P) (ℱ := stopFilt hτ (fun n => hmono (Nat.le_succ n)))
    (fun ω => (h ω - meanD w q) φ)
  filter_upwards [ht,hc,hm φ,ae_all_iff.2 hcn,ae_all_iff.2 fun n => hmn n φ] with ω ht hc hm hcn hmn
  change Tendsto (fun n => P[fun ω => (h ω - meanD w q) φ | (hτ n).measurableSpace] ω)
    atTop (𝓝 (P[fun ω => (h ω - meanD w q) φ | G] ω)) at ht
  have hz : Tendsto (fun n => meanD w q φ +
      P[fun ω => (h ω - meanD w q) φ | (hτ n).measurableSpace] ω) atTop
      (𝓝 (meanD w q φ + P[fun ω => (h ω - meanD w q) φ | G] ω)) :=
    tendsto_const_nhds.add ht
  have he : meanD w q φ + P[fun ω => (h ω - meanD w q) φ | G] ω = M ω φ := by
    rw [hc,hm]
    ring
  rw [he] at hz
  exact hz.congr (fun n => by rw [hcn n,hmn n]; ring)

/-- Harmonicity persists across the finite lifetime or an infinite hold,
including every component separated from the active hull. -/
theorem ae_harmonic_closed (hq : 0 < q) (hw : w.ordered)
    (hC : SignedCoupling q w P F X B h) [IsProbabilityMeasure P]
    (r : RecordedDrive w X) {τ : ℕ → Ω → ℝ≥0∞}
    (hτ : ∀ n, IsStoppingTime (driveInfo P w X r) (τ n))
    (hτζ : ∀ n, ∀ᵐ ω ∂P, τ n ω < (X ω).life)
    (hmono : Monotone τ) {σ : Ω → ℝ≥0∞}
    (hσ : IsStoppingTime (driveInfo P w X r) σ) (hle : ∀ n, τ n ≤ σ)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun n => τ n ω) atTop (𝓝 (σ ω)))
    (hσζ : ∀ᵐ ω ∂P, σ ω ≤ (X ω).life)
    (hgen : ∀ᵐ ω ∂P, (X ω).generated)
    {M : Ω → HField}
    (hm : ∀ φ, (fun ω => M ω φ) =ᵐ[P]
      fun ω => meanD w q φ - ilimF hC (isStoppingTime_filt hC r hσ) φ ω) :
    ∀ᵐ ω ∂P, IsHarmonicDistOn (M ω) (stoppedDomain (X ω) (σ ω)) := by
  have hex (n : ℕ) := exists_master hC hq hw r (hτ n) (hτζ n)
  choose Mn hMn hmn hχ using hex
  have hharm (n : ℕ) := ae_isHarmonicDistOn_master hC hq hw r (hτ n) (hτζ n) (hmn n)
  refine ae_harmonic_tested_limit (Mn := Mn) (On := fun n ω => offAt (X ω) (τ n ω)) ?_ ?_
    (tested_mean_limit hq hw hC r hτ hτζ hmono hσ hle hlim hmn hm)
  · filter_upwards [hgen,hσζ] with ω hg hs
    exact stopped_open hg hs
  · intro n
    filter_upwards [hgen,hτζ n,hharm n] with ω hg ht hh
    exact ⟨(N4_5M.offAt_open hg.1 ht).1,stopped_subset hg (hle n ω),hh⟩

end IGBlueprint.Lib.N42_1ClosedHarmonic

#print axioms IGBlueprint.Lib.N42_1ClosedHarmonic.stopped_open
#print axioms IGBlueprint.Lib.N42_1ClosedHarmonic.stopped_subset
#print axioms IGBlueprint.Lib.N42_1ClosedHarmonic.tested_mean_limit
#print axioms IGBlueprint.Lib.N42_1ClosedHarmonic.ae_harmonic_closed
