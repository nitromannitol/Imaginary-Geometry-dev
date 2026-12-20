import IGBlueprint.Lib.N22_1RelativeForcePatch
import IGBlueprint.Lib.N22_1RelativeGapEq

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal Real
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib N21_3

/-- With reciprocal integrability through the actual exit, the force
equations on the strict prefix extend to the exit by continuity. -/
theorem force_close_stop {e : PlaneRay} {s : ℝ} {T : ℝ≥0}
    (hX : Continuous e.X) (hV : Continuous e.V)
    (hn : noCollisionTime (fun t=>e.X (s+t)) T)
    (hForce : ∀ t : ℝ≥0,t<T→e.V (s+t)-e.V s=cotInt (fun u=>e.X (s+u)) t) :
    ∀ t : ℝ≥0,t≤T→e.V (s+t)-e.V s=cotInt (fun u=>e.X (s+u)) t := by
  have hXc : Continuous (fun u : ℝ≥0=>e.X (s+u)) :=
    hX.comp (continuous_const.add NNReal.continuous_coe)
  have hi := GapContraction.intervalIntegrable_cot hXc hn
  have hIc : ContinuousOn (fun u : ℝ=>∫ v in (0:ℝ)..u,Real.cot (e.X (s+(v.toNNReal:ℝ≥0))/2))
      (Icc 0 (T:ℝ)) := by
    exact (uIcc_of_le (show (0:ℝ)≤(T:ℝ) from T.2)) ▸ intervalIntegral.continuousOn_primitive_interval' hi left_mem_uIcc
  have hf : ContinuousOn (fun u : ℝ=>e.V (s+u)-e.V s-
      (∫ v in (0:ℝ)..u,Real.cot (e.X (s+(v.toNNReal:ℝ≥0))/2))) (Icc 0 (T:ℝ)) :=
    ((hV.comp (continuous_const.add continuous_id)).sub continuous_const).continuousOn.sub hIc
  intro t ht
  rcases lt_or_eq_of_le ht with hlt|heq
  · exact hForce t hlt
  · subst t
    by_cases hT:T=0
    · subst T
      simp [cotInt]
    have hTpos : 0<(T:ℝ) := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hT)
    let f (u : ℝ) := e.V (s+u)-e.V s-
      (∫ v in (0:ℝ)..u,Real.cot (e.X (s+(v.toNNReal:ℝ≥0))/2))
    have hWithin : Tendsto (fun u : ℝ=>u) (𝓝[<] (T:ℝ)) (𝓝[Icc 0 (T:ℝ)] (T:ℝ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within (fun u : ℝ=>u)
        (tendsto_id.mono_left nhdsWithin_le_nhds)
        (by filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hTpos)] with u hu h0
            exact ⟨h0.le,hu.le⟩)
    have hlim : Tendsto f (𝓝[<] (T:ℝ)) (𝓝 (f T)) :=
      (show Tendsto f (𝓝[Icc 0 (T:ℝ)] (T:ℝ)) (𝓝 (f T)) from hf _ ⟨T.2,le_rfl⟩).comp hWithin
    have hzero : Tendsto f (𝓝[<] (T:ℝ)) (𝓝 0) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hTpos)] with u hu h0
      have hh := hForce u.toNNReal (by apply NNReal.coe_lt_coe.1; rw [Real.coe_toNNReal _ h0.le];exact hu)
      have he : (u.toNNReal:ℝ)=u := Real.coe_toNNReal _ h0.le
      change 0=e.V (s+u)-e.V s-(∫ v in (0:ℝ)..u,Real.cot (e.X (s+(v.toNNReal:ℝ≥0))/2))
      unfold cotInt at hh
      rw [he] at hh
      exact (sub_eq_zero.2 hh).symm
    have hEq := tendsto_nhds_unique hlim hzero
    exact sub_eq_zero.1 hEq

end IGBlueprint.Lib.N22_1
