import IGBlueprint.Lib.N28_2ActualEarlyFlank
import IGBlueprint.Lib.N28_2ActualOpeningEarly

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal

namespace IGBlueprint.Lib.N28_2

/-- The exact canonical charged-side event of the actual opening
gives genuine small positive capacity times and arbitrarily
small nonzero opening-coordinate real hits. The physical
post-closure horizon can be any live time beyond the return. -/
theorem actual_opening_charged_hit {a : PlaneRay} {s T : ℝ} (hsT : s<T) {o : Opening}
    (hT : 0<o.time (a.inward s))
    (hc : ContinuousOn (fun t : ℝ≥0=>o.inv ((a.inward s).tip t)) (Icc 0 (o.time (a.inward s))))
    (h0 : o.inv ((a.inward s).tip 0)=0)
    (hNo : ∀ t∈Ioc (0:ℝ≥0) (o.time (a.inward s)),
      ∃ v∈Ioc (0:ℝ≥0) t,o.inv ((a.inward s).tip v)≠o.inv ((a.inward s).tip 0))
    {e : Side}
    (hEarly : ∀ ε : ℝ,0<ε → ∃ t∈Ioo (0:ℝ) (min 1 ε),
      (o.cut (a.inward s)).run t∈e.physicalRay) :
    ∀ δ>0,∀ ε>0,∃ t∈Ioc s T,∃ q∈e.ray,t<s+δ ∧ |q|<ε ∧
        o.inv ((a.inward s).tip (t-s).toNNReal)=(q:ℂ) := by
  let τ := o.time (a.inward s)
  let c := fun t : ℝ≥0=>o.inv ((a.inward s).tip t)
  have hEarly' := actual_opening_early hT hc hNo hEarly
  intro δ hδ ε hε
  have hNear : ∀ᶠ t in 𝓝[Icc (0:ℝ≥0) τ] 0,‖c t‖<ε := by
    have h := Metric.tendsto_nhds.1 (hc 0 ⟨le_rfl,hT.le⟩).tendsto ε hε
    simpa [c,h0,dist_zero_right] using h
  obtain ⟨r,hr,hSmall⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hNear)
  let d := min r (min δ (T-s))
  have hd : 0<d := lt_min hr (lt_min hδ (sub_pos.2 hsT))
  obtain ⟨v,hv,hvD,hvHit⟩ := hEarly' d hd
  obtain ⟨q,hq,hqE⟩ := hvHit
  have hqEq : c v=(q:ℂ) := OnePoint.coe_injective hqE.symm
  have hvSmall : ‖c v‖<ε := hSmall v
    (by rw [dist_zero_right];exact hvD.trans_le (min_le_left _ _))
    ⟨hv.1.le,hv.2⟩
  let t := s+(v:ℝ)
  have ht : t∈Ioc s T := ⟨by dsimp [t];exact lt_add_of_pos_right _ (by exact_mod_cast hv.1),
    by dsimp [t];linarith [hvD.trans_le ((min_le_right r _).trans (min_le_right δ (T-s)))]⟩
  have hV : (t-s).toNNReal=v := by dsimp [t];rw [add_sub_cancel_left,Real.toNNReal_coe]
  refine ⟨t,ht,q,hq,?_,?_,?_⟩
  · dsimp [t]
    linarith [hvD.trans_le ((min_le_right r _).trans (min_le_left δ (T-s)))]
  · rw [hqEq,Complex.norm_real,Real.norm_eq_abs] at hvSmall
    exact hvSmall
  · rw [hV]
    exact hqEq

end IGBlueprint.Lib.N28_2
