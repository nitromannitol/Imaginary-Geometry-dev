import IGBlueprint.Lib.N1_1DilClock

/-! A canonical law for the log gap at unit clock time, independent of
the positive mark and of the measurable good sets used in the construction. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N1_1
open IGBlueprint

theorem logGap_univ {c : Curve} {E : Set Curve} (hc : c ∈ E) (x : ℝ) (t : ℝ≥0∞) :
    logGap E x c t = logGap univ x c t := by
  have he : WE E c = WE univ c := by simp [WE,drvE,hc]
  simp only [logGap, sInvT, sT, sDen, gapR, VE, he]

theorem unit_log_law {G : ℝ → Measure Curve}
    (hdil : ∀ x, 0 ≤ x → ∀ a : ℝ, 0 < a → inChart (dilation a) (G x) = G (a * x))
    (hgood : ∀ y, 0 ≤ y → ∀ᵐ c ∂G y, GoodD c)
    {x : ℝ} (hx : 0 < x)
    (hm : AEMeasurable (fun c => logGap univ x c 1) (G x)) :
    (G x).map (fun c => logGap univ x c 1) =
      (G 1).map (fun c => logGap univ 1 c 1) := by
  let k : ℝ≥0 := ⟨x,hx.le⟩
  have hk : 0 < k := hx
  have hkx : (k : ℝ) = x := rfl
  have hscale : inChart (dilation k) (G 1) = G x := by
    simpa only [hkx,mul_one] using hdil 1 zero_le_one x hx
  have hmeas : AEMeasurable (fun c : Curve => c.map (dilation k)) (G 1) :=
    N17_2Chart.aemeasurable_map isCompact_univ
      (continuous_dilation' (k := (k : ℝ)) (ne_of_gt hk)).continuousOn
      (Eventually.of_forall fun c => subset_univ _)
  have hgood' : ∀ᵐ c ∂G 1, GoodD (c.map (dilation k)) := by
    apply ae_of_ae_map hmeas
    rw [show (G 1).map (fun c => c.map (dilation k)) = G x from hscale]
    exact hgood _ hx.le
  have hh : ∀ᵐ c ∂G 1, c ∈ (univ : Set Curve) ∧ GoodD c ∧
      c.map (dilation k) ∈ (univ : Set Curve) ∧ GoodD (c.map (dilation k)) := by
    filter_upwards [hgood 1 zero_le_one,hgood'] with c h g
    exact ⟨mem_univ _, h, mem_univ _, g⟩
  have haux : AEMeasurable (fun c => logGap univ (k * (1 : ℝ)) c 1) (G x) := by
    simpa only [hkx,mul_one] using hm
  simpa only [hkx,mul_one] using map_logGap_eq (x := 1) (Φ := fun f => f 1) hk hscale hh haux

end IGBlueprint.Lib.N1_1
