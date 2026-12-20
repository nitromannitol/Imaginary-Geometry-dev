import IGBlueprint.Lib.N4_1AmbientNormalizedActive
import IGBlueprint.Lib.N4_1AmbientCommonLoss

/-! Equality of the actual truncated loss times for the normalized
reference and original stages, with no assumption on hull area. -/
set_option autoImplicit false
noncomputable section
open Set Complex QuantumZipper InteractingSLE ConformalImage Zhan.Retarget
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1
open N2_2Green N2_2Adapt
variable {Ω : Type} {W V : ℝ≥0 → Ω → ℝ} {σ : Ω → ℝ≥0} {s : ℝ≥0 → Ω → ℝ≥0}
    {a l r : ℝ} {K : Set ℂ} {φ : ℂ → ℂ}

theorem ambient_actual_alive_iff (ω : Ω) (hV : Continuous (V · ω))
    (hsm : StrictMono (s · ω))
    (p : ProtectedChartGeometry (Ito.rpath (W · ω)) (σ ω) a l r K φ) (hφ : IsMapOut K φ)
    (d : ℝ) (hclock : ∀ t≤σ ω, (s t ω:ℝ)=p.s (p.C t))
    (hVp : ∀ u ≤ s (σ ω) ω, V u ω=p.U u-d)
    {z : ℂ} (hz : z∈H) (hzK : Sec7.targetChange a z∉K)
    {t : ℝ≥0} (ht : t≤σ ω) :
    (t:ℝ≥0∞)<swallowTime (Ito.rpath (W · ω)) z ↔
      (s t ω:ℝ≥0∞)<swallowTime (Ito.rpath (V · ω)) (φ (Sec7.targetChange a z)-(d:ℂ)) := by
  have hy : φ (Sec7.targetChange a z)∈H :=
    hφ.1.2.mapsTo ⟨Sec7.targetChange_mem_H p.pull.pos hz,hzK⟩
  have hy' : φ (Sec7.targetChange a z)-(d:ℂ)∈H := by
    change 0<(φ (Sec7.targetChange a z)-(d:ℂ)).im
    simpa using (show 0<(φ (Sec7.targetChange a z)).im from hy)
  have hc := hclock t ht
  have he : EqOn (Ito.rpath (V · ω)) (fun u => p.U u-d) (Icc 0 (p.s (p.C t))) := by
    rw [←hc]
    intro u hu
    change V u.toNNReal ω=p.U u-d
    rw [hVp _ ((Real.toNNReal_le_iff_le_coe.2 hu.2).trans (hsm.monotone ht)),Real.coe_toNNReal _ hu.1]
  have h := ambient_normalized_active_iff (hV.comp continuous_real_toNNReal) p hφ d ht he hz hzK
  rw [←hc] at h
  have h' (U : ℝ → ℝ) (r : ℝ≥0) (x : ℂ) (hx : x∈H) :
      x∈H\fwdHull U r ↔ (r:ℝ≥0∞)<swallowTime U x := by
    constructor
    · intro hr
      exact not_le.1 (fun hn => hr.2 ⟨hx,by rwa [ENNReal.ofReal_coe_nnreal]⟩)
    · intro hr
      exact mem_compl_hull hx (by rwa [ENNReal.ofReal_coe_nnreal])
  exact (h' _ _ _ hz).symm.trans (h.trans (h' _ _ _ hy'))

end IGBlueprint.Lib.N4_1
