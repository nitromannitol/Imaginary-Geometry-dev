import IGBlueprint.Lib.N72_7FinKsiDefs
import IGBlueprint.Lib.N38_3FinFul
import IGBlueprint.Lib.N38_3FinGrm
import IGBlueprint.Lib.N62_8FinDetTest
import IGBlueprint.Lib.N73_1FinKer
import IGBlueprint.Lib.ExtYuOneLim
import IGBlueprint.Lib.N7_4FinL

/-!
# Node 72.7, `SideP`: the parts of `CutP`

Let `w` be the driver of the path of `Wc` and `T` the gap to its mark (`T = 0` when the path is at a new point of the right line). `Meets`: at every start `s` of an interval without
zeros of `T`, all points left of the driver and close to it are swallowed at once. `SurvP`: the estimate for two gaps with fixed starts; the weight `Fl` is a local martingale, of degree
`K / 4 > 1`. `GridP`: from this estimate to `Meets`, by a sum over small cells of time. `MeetP`: from `Meets` to the path (not random). `cutP_of`: these parts give `CutP`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open InteractingSLE.MartChar.RealFlow
open QuantumZipper.RS (CPath canonBM)
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_7Fin.Ksi

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.ExtMillerWu (Pth cD cT cDr)
open IGBlueprint.Lib.N38_3Fin (Pair)
open IGBlueprint.Lib.N72_7Fin.Fkr (Wc cp ExtremeP)

/-- The conclusion of `CutP` for one path. -/
def Cuts (X : Curve) : Prop := ∀ Q v₀ v₁ : ℝ, ExtremeP X Q v₀ v₁ → (∀ s ∈ Ico (0 : ℝ) v₀, X.run s ≠ realPt Q) →
  ∃ s ∈ Ico (0 : ℝ) v₀, ∃ t ∈ Ioc v₀ v₁, X.run s = X.run t

/-- **At the start `s` of an interval `(s, t]` without zeros of `T`, some point left of the driver is swallowed up to `t`** (for all such `t`, so at once). -/
def Meets (w T : ℝ → ℝ) : Prop := ∀ s t : ℝ, 0 ≤ s → s < t → T s = 0 → (∀ r ∈ Ioc s t, T r ≠ 0) → ∃ y > 0, ¬ Alive (fun r => -(w (s + r) - w s)) y (t - s)

/-- `Meets` holds for the driver and the gap of `Wc`, almost surely. -/
def LeaveP : Prop := ∀ K : ℝ, 4 < K → Pair K (crit K) fun w T => Meets (fun s => w s.toNNReal) fun s => T s.toNNReal

/-- The weight of two gaps. -/
def Fl (K u z : ℝ) : ℝ := u ^ (1 - 4 / K) * z ^ (4 / K) * (u + z) ^ ((K - 4) / 4)

/-- The gap `U` of a point left of the driver and the gap `T` to the mark, with the starts `u`, `z` and the noise `b`, both positive up to `t`. -/
structure Gaps (K u z : ℝ) (b : ℝ≥0 → ℝ) (t : ℝ) (U T : ℝ → ℝ) : Prop where
  cU : ContinuousOn U (Icc 0 t)
  cT : ContinuousOn T (Icc 0 t)
  pos : ∀ s ∈ Icc 0 t, 0 < U s ∧ 0 < T s
  eT : ∀ s ∈ Icc 0 t, T s = z + (∫ r in (0 : ℝ)..s, (crit K + 2) / T r) - √K * b s.toNNReal
  eU : ∀ s ∈ Icc 0 t, U s = u + (∫ r in (0 : ℝ)..s, (2 / U r - crit K / T r)) + √K * b s.toNNReal

/-- **Part 1** (one estimate, fixed starts): both gaps stay positive up to `t` and are at least `η` there with probability at most `Fl K u z / Fl K η η`. -/
def SurvP : Prop := ∀ K : ℝ, 4 < K → ∀ ν : Measure CPath, IsBrownianReal canonBM ν → ∀ u z η t : ℝ, 0 < u → 0 < z → 0 < η → 0 ≤ t →
  ν {f | ∃ U T : ℝ → ℝ, Gaps K u z (fun r => canonBM r f) t U T ∧ η ≤ U t ∧ η ≤ T t} ≤ ENNReal.ofReal (Fl K u z / Fl K η η)

/-- **Part 2** (Markov property at fixed times, sum over cells). -/
def GridP : Prop := SurvP → LeaveP

/-- **Part 3** (not random): from the driver to the path. -/
def MeetP : Prop := ∀ (a : Stage) (T V : ℝ → ℝ), a ∈ StrongMarkov.GoodSt → Pth (fun s => a.W s.toNNReal) T V → Meets (fun s => a.W s.toNNReal) T → Cuts a.path

/-- **An almost sure property of the paths of the stages holds for the chord**, measurable or not. -/
theorem chordal_of {κ ρ : ℝ} {μ : Measure CPath} (hμ : IsBrownianReal canonBM μ) {Y : CPath → Stage} (hY : Measurable Y)
    (hlaw : stageLaw κ ⟨[], [(0, ρ)]⟩ = μ.map Y) (hgood : ∀ᵐ f ∂μ, Y f ∈ StrongMarkov.GoodSt) {p : Curve → Prop} (h : ∀ᵐ f ∂μ, p (Y f).path) :
    ∀ᵐ c ∂chordal κ ⟨[], [(0, ρ)]⟩, p c := by
  have hP : IsProbabilityMeasure μ := hμ.toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure
  have : StandardBorelSpace CPath := N73_1Fin.borel_cpath
  have : StandardBorelSpace Curve := N56_3Fin.borel_curve
  have hlawc : chordal κ ⟨[], [(0, ρ)]⟩ = μ.map fun f => Curve.ofRaw (PathMeasurable.raw (Y f)) := by
    show (stageLaw κ ⟨[], [(0, ρ)]⟩).map Stage.path = _
    rw [hlaw]
    have h1 : ∀ᵐ x ∂μ.map Y, x ∈ PathMeasurable.good := by
      rw [ae_map_iff (p := fun x : Stage => x ∈ PathMeasurable.good) hY.aemeasurable PathMeasurable.measurableSet_good]
      exact hgood.mono fun f h => PathMeasurable.good_of_generated h.1
    rw [Measure.map_congr (h1.mono fun x hx => PathMeasurable.path_eq_raw hx),
      Measure.map_map PathMeasurable.measurable_path' hY]
    rfl
  rw [hlawc]
  refine N62_8Fin.ae_map_std (PathMeasurable.measurable_path'.comp hY) ?_
  filter_upwards [h, hgood] with f h1 h2
  rw [PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated h2.1)] at h1
  exact h1

/-- **`CutP` from its parts.** -/
theorem cutP_of (h1 : SurvP) (h2 : GridP) (h3 : MeetP) : CutP := by
  intro K hK
  have hk : 0 < K := by linarith
  have hρ := crit_gt hK
  obtain ⟨μ, hμ⟩ := ExtYuOne.exists_bm
  obtain ⟨Y, hY, hlaw, hae⟩ := N38_3Fin.exists_stage hk hρ hμ
  have h4 : ∀ᵐ f ∂μ, Cuts (Y f).path := by
    filter_upwards [hae, h2 h1 K hK μ hμ, N38_3Fin.germStep K (crit K) hK hρ μ hμ] with f a1 a2 a3
    obtain ⟨-, -, -, ⟨V, hV⟩, -⟩ := a3
    refine h3 (Y f) (fun s => cT K (crit K) f s.toNNReal) V a1.1 ?_ ?_
    · rw [a1.2]; exact hV
    · rw [a1.2]; exact a2
  exact (N7_4Fin.ae_chordal hk (wc_legal hK).1).1 (chordal_of hμ hY hlaw (hae.mono fun _ h => h.1) h4)

end IGBlueprint.Lib.N72_7Fin.Ksi
