import IGBlueprint.Lib.N37_3Uniq
import IGBlueprint.Lib.N37_3Cut

/-!
# Node 37.3: consistency of the cap graphs

For a valid `(d, v)` with reference mean `u₀ = d.word.mean d.k`, let `G₀` be the graph of the mean
`u₀` (`exists_graph_u0'`). For a smooth cut-off `w` with compact support vanishing on `ℝ`, the cap
graph is `h ↦ G₀ (h − regular hWin (v − u₀ − w))`.

* `restrict_sub_regular_eq`: subtracting regular fields of functions that agree on a window does
  not change the restriction to the window.
* `cap_agree`: if two cut-offs agree on the middle cap of a nest, then almost surely under the law
  of mean `v` the two cap graphs have equal edges at the inner cap, and hence (`agree_of_edge`) the
  same exit time, trace, driver and marks up to that exit.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N37_3Ed

open IGBlueprint IGBlueprint.RootData IGBlueprint.Lib.N37_3Kl

/-- Subtracting regular fields of functions that agree on a window keeps the restriction. -/
theorem restrict_sub_regular_eq {V : Window} (hV : V ≤ hWin) {g₁ g₂ : ℂ → ℝ}
    (hg₁ : LocallyIntegrableOn g₁ (points hWin)) (hg₂ : LocallyIntegrableOn g₂ (points hWin))
    (heq : ∀ z ∈ points V, g₁ z = g₂ z) (h : HField) :
    restrictField V (h - regular hWin g₁) = restrictField V (h - regular hWin g₂) := by
  refine N25_2.fld_ext fun φ => ?_
  rw [N37_3.restrictField_apply hV, N37_3.restrictField_apply hV]
  simp only [ContinuousLinearMap.sub_apply]
  rw [N25_2.regular_apply hg₁, N25_2.regular_apply hg₂]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  have hψ : (asTest hWin φ) z = φ z := by
    rw [N37_3.asTest_eq hV]
    simp [N37_3.incl, TestFunction.monoCLM_apply, hV]
  show g₁ z * (asTest hWin φ) z = g₂ z * (asTest hWin φ) z
  rw [hψ]
  by_cases hz : z ∈ tsupport (φ : ℂ → ℝ)
  · rw [heq z (φ.tsupport_subset hz)]
  · rw [image_eq_zero_of_notMem_tsupport hz, mul_zero, mul_zero]

theorem locInt_of_harmonic {u : ℂ → ℝ} (hu : Harmonic H u) :
    LocallyIntegrableOn u (points hWin) :=
  ContinuousOn.locallyIntegrableOn (fun z hz => (hu z hz).1.continuousAt.continuousWithinAt)
    QuantumZipper.isOpen_H.measurableSet

/-- A smooth cut-off with compact support vanishing on the real line. -/
def Cutoff (w : ℂ → ℝ) : Prop :=
  ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) w ∧ HasCompactSupport w ∧ ∀ x : ℝ, w x = 0

/-- The field shifted by the cap correction of the cut-off `w`. -/
def capShift (d : RootData) (v w : ℂ → ℝ) (h : HField) : HField :=
  h - regular hWin (v - d.word.mean d.k - w)

theorem locInt_corr {d : RootData} {v : ℂ → ℝ} (hd : d.valid v) {w : ℂ → ℝ} (hw : Cutoff w) :
    LocallyIntegrableOn (v - d.word.mean d.k - w) (points hWin) :=
  ((locInt_of_harmonic hd.2.2.2.2.2.2.1).sub (N37_3.locInt_mean d.k d.word)).sub
    (hw.1.continuous.locallyIntegrable.locallyIntegrableOn _)

/-- Almost sure properties of the mean `u₀` hold for the shifted field under the mean `v`. -/
theorem ae_capShift {d : RootData} {v : ℂ → ℝ} (hd : d.valid v) {w : ℂ → ℝ} (hw : Cutoff w)
    {p : HField → Prop} (hp : ∀ᵐ h ∂gffLaw hWin (d.word.mean d.k), p h) :
    ∀ᵐ h ∂gffLaw hWin v, p (capShift d v w h) :=
  N37_3.ae_cap_of_ae (locInt_of_harmonic hd.2.2.2.2.2.2.1) (N37_3.locInt_mean d.k d.word)
    hw.1 hw.2.1 hw.2.2 hp

/-- **Consistency of two cap graphs** whose cut-offs agree on the middle cap of a nest. -/
theorem cap_agree {d : RootData} {v : ℂ → ℝ} (hd : d.valid v) {G : HField → Stage}
    (hc : ∀ g, AllCont (G g)) (htr : ∀ᵐ h ∂gffLaw hWin (d.word.mean d.k), d.trace (G h))
    (hloc : ∀ N : Nest, N.valid → N.outer.flat ⊆ d.I → ∃ f, atOpening N d.k d.word f ∧
      ∀ᵐ h ∂gffLaw hWin (d.word.mean d.k),
        d.edge (G h) N.inner = f (restrictField N.middle.inside h))
    {w₁ w₂ : ℂ → ℝ} (hw₁ : Cutoff w₁) (hw₂ : Cutoff w₂) {N : Nest} (hN : N.valid)
    (hNI : N.outer.flat ⊆ d.I) (heq : ∀ z ∈ points N.middle.inside, w₁ z = w₂ z) :
    ∀ᵐ h ∂gffLaw hWin v,
      d.trace (G (capShift d v w₁ h)) ∧ d.trace (G (capShift d v w₂ h)) ∧
      exit (G (capShift d v w₁ h)) N.inner = exit (G (capShift d v w₂ h)) N.inner ∧
      ((exit (G (capShift d v w₁ h)) N.inner : ℝ≥0) : ℝ≥0∞) < (G (capShift d v w₁ h)).life ∧
      ((exit (G (capShift d v w₁ h)) N.inner : ℝ≥0) : ℝ≥0∞) < (G (capShift d v w₂ h)).life ∧
      ∀ t ≤ exit (G (capShift d v w₁ h)) N.inner,
        (G (capShift d v w₁ h)).η t = (G (capShift d v w₂ h)).η t ∧
        (G (capShift d v w₁ h)).W t = (G (capShift d v w₂ h)).W t ∧
        ∀ e i, (G (capShift d v w₁ h)).V e i t = (G (capShift d v w₂ h)).V e i t := by
  obtain ⟨f, -, hf⟩ := hloc N hN hNI
  have hin := inner_flat_subset hN hNI
  have hV := N37_3.inside_le_hWin hN.2.1
  filter_upwards [ae_capShift hd hw₁ htr, ae_capShift hd hw₂ htr, ae_capShift hd hw₁ hf,
    ae_capShift hd hw₂ hf] with h ht₁ ht₂ he₁ he₂
  have hres : restrictField N.middle.inside (capShift d v w₁ h) =
      restrictField N.middle.inside (capShift d v w₂ h) :=
    restrict_sub_regular_eq hV (locInt_corr hd hw₁) (locInt_corr hd hw₂)
      (fun z hz => by simp only [Pi.sub_apply, heq z hz]) h
  have hedge : d.edge (G (capShift d v w₁ h)) N.inner = d.edge (G (capShift d v w₂ h)) N.inner := by
    rw [he₁, he₂, hres]
  exact ⟨ht₁, ht₂, agree_of_edge ht₁ ht₂ (hc _) (hc _) hN.1 hin hedge⟩

end IGBlueprint.Lib.N37_3Ed
