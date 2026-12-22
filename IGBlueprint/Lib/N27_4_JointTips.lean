import IGBlueprint.Lib.N27_4_HullDense
import IGBlueprint.Lib.N27_4_LinkFacts

/-! The joint map at the two tips (Node 27.4, card 146). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE

theorem joint_tips {a b : Stage} (ha : InnerStage a) (hb : InnerStage b)
    {u v : ℚ} (hs : ActiveCapSep a b u v) :
    let s := (u : ℝ).toNNReal
    let t := (v : ℝ).toNNReal
    let K := jointSet a b s t
    let D := H \ fillH K
    let g := ConformalImage.mapOut (fillH K)
    let x := hullTip K (a.η s)
    let y := hullTip K (b.η t)
    x ≠ y ∧ Tendsto g (𝓝[D] (a.η s)) (𝓝 (x : ℂ)) ∧
      Tendsto g (𝓝[D] (b.η t)) (𝓝 (y : ℂ)) ∧
      ∃ ψ : ℂ → ℂ, ContinuousOn ψ QuantumZipper.Hbar ∧ BijOn ψ H D ∧
        (∀ z ∈ H, g (ψ z) = z) ∧ ψ (x : ℂ) = a.η s ∧ ψ (y : ℂ) = b.η t := by
  intro s t K D g x y
  obtain ⟨hga, hWa, h0a, hla, hsa, -, -⟩ := id ha
  obtain ⟨hgb, hWb, h0b, hlb, hsb, -, -⟩ := id hb
  have ca := N2_5.continuous_eta_of_generated hga
  have cb := N2_5.continuous_eta_of_generated hgb
  have hK : IsCompact K := (isCompact_Icc.image ca).union (isCompact_Icc.image cb)
  have hD : InteractingSLE.activeDomain a.η s b.η t = D :=
    InteractingSLE.Supp7.activeDomain_eq_H_diff_fillH hK.isClosed
  have hh : IsHPHull (fillH K) :=
    Restart.isHPHull_fillH_prefixSet ca.continuousOn cb.continuousOn
      (by rw [hga.1.1, Complex.zero_im]) (by rw [hgb.1.1, Complex.zero_im])
  obtain ⟨u₁, u₂, ψ, _, h1, h2, h3, h4, h5, h6, _, _, h7, h8, _, _⟩ :=
    exists_twoSlit_retChart_both hga hWa h0a hla hgb hWb h0b hlb hsa hsb hs
  have c1 : a.η s ∈ closure D := by
    rw [← hD]
    exact hs.2.2.2.2.2.2.1
  have c2 : b.η t ∈ closure D := by
    rw [← hD]
    exact hs.2.2.2.2.2.2.2
  have h2' : Tendsto g (𝓝[D] (a.η s)) (𝓝 (u₁ : ℂ)) := by
    rw [← hD]
    exact h2
  have h3' : Tendsto g (𝓝[D] (b.η t)) (𝓝 (u₂ : ℂ)) := by
    rw [← hD]
    exact h3
  have h5' : BijOn ψ H D := by
    rw [← hD]
    exact h5
  have e1 : x = u₁ := hull_tip_limit hh c1 h2'
  have e2 : y = u₂ := hull_tip_limit hh c2 h3'
  rw [e1, e2]
  exact ⟨h1, h2', h3', ψ, h4, h5', h6, h7, h8⟩

end IGBlueprint.Lib.N27_4
