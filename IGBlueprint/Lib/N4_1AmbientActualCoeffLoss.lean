import IGBlueprint.Lib.N4_1AmbientActualCoeffBound

/-! The genuine discrepancy vanishes once its spatial point is lost
in either coordinate chart, and also after the common observation. -/
set_option autoImplicit false
noncomputable section
open Set Complex QuantumZipper InteractingSLE ConformalImage Zhan.Retarget
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1
open N2_2Green N2_2Adapt Classical
variable {Ω : Type} [MeasurableSpace Ω] {W V D : ℝ≥0 → Ω → ℝ}
    {s : ℝ≥0 → Ω → ℝ≥0} {σ : Ω → ℝ≥0}
    {a l r : ℝ} {K : Set ℂ} {φ : ℂ → ℂ}

theorem ambient_actual_coeff_lost (ω : Ω) (hV : Continuous (V · ω))
    (hsm : StrictMono (s · ω))
    (p : ProtectedChartGeometry (Ito.rpath (W · ω)) (σ ω) a l r K φ)
    (hφ : IsMapOut K φ) (d : ℝ)
    (hclock : ∀ t ≤ σ ω, (s t ω:ℝ)=p.s (p.C t))
    (hVp : ∀ u ≤ s (σ ω) ω, V u ω=p.U u-d)
    {z : ℂ} (hz : z∈H) (hzK : Sec7.targetChange a z∉K)
    {u : ℝ} (hu : 0≤u) (hlost : swallowTime (Ito.rpath (W · ω)) z≤ENNReal.ofReal u) :
    ambientDiscrepancy W V D s σ (H∩(Sec7.targetChange a) ⁻¹' Kᶜ)
      (fun z => φ (Sec7.targetChange a z)-(d:ℂ)) ω z u=0 := by
  let t := u.toNNReal
  have htU : (t:ℝ)=u := Real.coe_toNNReal _ hu
  have htime : ENNReal.ofReal u<(σ ω:ℝ≥0∞) ↔ t<σ ω := by
    rw [ENNReal.ofReal,ENNReal.coe_lt_coe]
  have htime' : ENNReal.ofReal (s t ω:ℝ)<(s (σ ω) ω:ℝ≥0∞) ↔ t<σ ω := by
    rw [ENNReal.ofReal_coe_nnreal,ENNReal.coe_lt_coe,hsm.lt_iff_lt]
  by_cases ht : t<σ ω
  · have h1 := htime.2 ht
    have h2 : ENNReal.ofReal (s u.toNNReal ω:ℝ)<(s (σ ω) ω:ℝ≥0∞) := htime'.2 ht
    have hyH : φ (Sec7.targetChange a z)∈H :=
      hφ.1.2.mapsTo ⟨Sec7.targetChange_mem_H p.pull.pos hz,hzK⟩
    have hψH : φ (Sec7.targetChange a z)-(d:ℂ)∈H := by
      change 0<(φ (Sec7.targetChange a z)-(d:ℂ)).im
      simpa using (show 0<(φ (Sec7.targetChange a z)).im from hyH)
    have hc := hclock t ht.le
    have hp : EqOn (Ito.rpath (V · ω)) (fun v => p.U v-d) (Icc 0 (s t ω:ℝ)) := by
      intro v hv
      change V v.toNNReal ω=p.U v-d
      rw [hVp _ ((Real.toNNReal_le_iff_le_coe.2 hv.2).trans (hsm.monotone ht.le)),Real.coe_toNNReal _ hv.1]
    have hpk : pk (Ito.rpath (V · ω)) (s t ω) (φ (Sec7.targetChange a z)-(d:ℂ))=
        pk p.U (s t ω) (φ (Sec7.targetChange a z)) :=
      (ambient_pk_closed_congr (hV.comp continuous_real_toNNReal)
        (p.Ucont.sub continuous_const) hψH (s t ω).coe_nonneg le_rfl hp).trans
        (ambient_pk_translate p.U d hyH (s t ω).coe_nonneg)
    have hysw : swallowTime p.U (φ (Sec7.targetChange a z))≤ENNReal.ofReal (p.s (p.C t)) := by
      by_contra hn
      have hy := mem_compl_hull hyH (lt_of_not_ge hn)
      have hx := (p.ambient_active_iff hφ ht.le hz hzK).2 hy
      exact hx.2 ⟨hz,by rwa [htU]⟩
    unfold ambientDiscrepancy ambientProtectedCoeff pkW
    rw [if_pos (show z∈H∩(Sec7.targetChange a) ⁻¹' Kᶜ from ⟨hz,hzK⟩)]
    simp only [mem_univ,true_and,h1,h2,ite_true,ENNReal.ofReal_lt_top,hz,hψH,max_eq_left hu,
      max_eq_left (s t ω).coe_nonneg]
    change -pk (Ito.rpath (W · ω)) u z+pk (Ito.rpath (V · ω)) (max (s t ω:ℝ) 0) _*D t ω=0
    rw [max_eq_left (s t ω).coe_nonneg]
    rw [pk_eq_zero_of_le hlost,hpk,hc,pk_eq_zero_of_le hysw]
    simp
  · have h1 := (not_congr htime).2 ht
    have h2 := (not_congr htime').2 ht
    unfold ambientDiscrepancy ambientProtectedCoeff
    rw [if_pos (show z∈H∩(Sec7.targetChange a) ⁻¹' Kᶜ from ⟨hz,hzK⟩),
      if_neg (fun h => h1 h.2),if_neg (fun h => h2 h.2)]
    simp

end IGBlueprint.Lib.N4_1
