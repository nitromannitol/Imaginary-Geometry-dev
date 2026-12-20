import IGBlueprint.Lib.N4_1ConditionalTerminalCovRead
import IGBlueprint.Lib.N4_5ZO

/-! Actual covariance of the complement of the closed stopped trace,
including thresholds at the original lifetime. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1
open N2_2Integrand N4_5ZO N4_5L
variable {Ω : Type} [mΩ : MeasurableSpace Ω] {q : ℝ} {P : Measure Ω}
  {F : Filtration ℝ≥0 mΩ} {X : Ω → Stage} {B : ℝ≥0 → Ω → ℝ} {h : Ω → HField}
  {N : Nest} {A : Launch}

/-- The trace covariance is left continuous also when the limiting
capacity is the finite lifetime. -/
theorem greenCov_closed_left {a : Stage} (ha : a.generated) {t₀ : ℝ≥0∞}
    (hfin : t₀ ≠ ⊤) (ht : t₀ ≤ a.life) {t : ℕ → ℝ≥0∞}
    (hmono : Monotone t) (hle : ∀ n, t n ≤ t₀)
    (hlim : Tendsto t atTop (𝓝 t₀)) (φ : HTest) :
    Tendsto (fun n => greenCov (offAt a (t n)) φ φ) atTop
      (𝓝 (greenCov (offAt a t₀) φ φ)) := by
  by_cases hex : ∃ n, t n = t₀
  · obtain ⟨n,hn⟩ := hex
    refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨n,fun m hm => ?_⟩)
    change greenCov (offAt a t₀) φ φ = greenCov (offAt a (t m)) φ φ
    rw [le_antisymm (hle m) (hn ▸ hmono hm)]
  · push Not at hex
    let s := t₀.toNNReal
    have hs : (s:ℝ≥0∞) = t₀ := ENNReal.coe_toNNReal hfin
    have hsle : (s:ℝ≥0∞) ≤ a.life := by rw [hs]; exact ht
    have hlt (n : ℕ) : t n < (s:ℝ≥0∞) := by rw [hs]; exact lt_of_le_of_ne (hle n) (hex n)
    have hlim' : Tendsto t atTop (𝓝 (s:ℝ≥0∞)) := by rw [hs]; exact hlim
    have h := N4_5Q.traceCov (kill a s) (generated_kill ha hsle) t hmono hlt hlim' φ
    have e1 : ∀ n, offAt (kill a s) (t n) = offAt a (t n) :=
      fun n => offAt_kill a s (hlt n).le
    have e2 : QuantumZipper.zeroGFFTestCov (N4_5K.offTr (kill a s).path) φ φ =
        greenCov (offAt a t₀) φ φ := by
      show QuantumZipper.zeroGFFTestCov _ φ φ = QuantumZipper.zeroGFFTestCov _ φ φ
      rw [offTr_kill ha hsle,hs]
    simp only [e1] at h
    rw [e2] at h
    exact h

/-- The actual terminal bracket is the Green covariance on the entire
open complement of the closed stopped trace. -/
theorem vcov_eq_terminal_greenCov (hC : SignedCoupling q A.word P F X B h)
    (hgen : ∀ᵐ ω ∂P, (X ω).generated)
    {τ : ℕ → Ω → ℝ≥0∞} {σ : Ω → ℝ≥0∞}
    (hτζ : ∀ n, ∀ᵐ ω ∂P, τ n ω < (X ω).life)
    (hσ : ∀ᵐ ω ∂P, σ ω ≠ ⊤ ∧ σ ω ≤ (X ω).life)
    (hmono : Monotone τ) (hle : ∀ n, τ n ≤ σ)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun n => τ n ω) atTop (𝓝 (σ ω))) (φ ψ : HTest) :
    ∀ᵐ ω ∂P, vcov P X σ φ ψ ω = greenCov (offAt (X ω) (σ ω)) φ ψ := by
  have hself (ξ : HTest) : ∀ᵐ ω ∂P, vcov P X σ ξ ξ ω = greenCov (offAt (X ω) (σ ω)) ξ ξ := by
    filter_upwards [hgen,hσ,hlim,ae_all_iff.2 (fun n => vcov_eq_greenCov hC (hτζ n) ξ ξ)]
      with ω hg hs hl he
    have hV := vcov_tendsto_stop hC (fun n m hnm => hmono hnm ω) (fun n => hle n ω) hl ξ ξ
    have hG := greenCov_closed_left hg hs.1 hs.2 (fun n m hnm => hmono hnm ω) (fun n => hle n ω) hl ξ
    exact tendsto_nhds_unique (hV.congr fun n => he n) hG
  filter_upwards [hself φ,hself ψ,hself (φ+ψ),hgen,hσ] with ω hφ hψ hsum hg hs
  let W := offAt (X ω) (σ ω)
  have hW : IsOpen W := by
    let s := (σ ω).toNNReal
    have es : (s:ℝ≥0∞) = σ ω := ENNReal.coe_toNNReal hs.1
    have hle' : (s:ℝ≥0∞) ≤ (X ω).life := by rw [es]; exact hs.2
    have e := offTr_kill hg hle'
    rw [es] at e
    change IsOpen (offAt (X ω) (σ ω))
    rw [← e]
    exact (N4_5K.offTr (kill (X ω) s).path).isOpen
  have hWH : W ⊆ H := sdiff_subset
  have hv : vcov P X σ (φ+ψ) (φ+ψ) ω =
      vcov P X σ φ φ ω + vcov P X σ ψ ψ ω + 2*vcov P X σ φ ψ ω := by
    rw [vcov_add_left hC,vcov_add_right hC,vcov_add_right hC]
    rw [vcov_comm σ ψ φ]
    ring
  have hgreen : greenCov W (φ+ψ) (φ+ψ) = greenCov W φ φ + greenCov W ψ ψ+2*greenCov W φ ψ := by
    change QuantumZipper.zeroGFFTestCov W (⇑(φ+ψ : HTest)) (⇑(φ+ψ : HTest)) =
      QuantumZipper.zeroGFFTestCov W φ φ+QuantumZipper.zeroGFFTestCov W ψ ψ+
        2*QuantumZipper.zeroGFFTestCov W φ ψ
    rw [InteractingSLE.LocalExt.zeroGFFTestCov_add_left hW hWH (φ+ψ) φ ψ,
      InteractingSLE.LocalExt.zeroGFFTestCov_add_right hW hWH φ φ ψ,
      InteractingSLE.LocalExt.zeroGFFTestCov_add_right hW hWH ψ φ ψ,
      InteractingSLE.LocalExt.zeroGFFTestCov_comm hW hWH ψ φ]
    ring
  change vcov P X σ φ φ ω = greenCov W φ φ at hφ
  change vcov P X σ ψ ψ ω = greenCov W ψ ψ at hψ
  change vcov P X σ (φ+ψ) (φ+ψ) ω = greenCov W (φ+ψ) (φ+ψ) at hsum
  rw [hv,hgreen,hφ,hψ] at hsum
  linarith

end IGBlueprint.Lib.N4_1
