import IGBlueprint.Lib.N28_2RawEarly

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal

namespace IGBlueprint.Lib.N28_2
open IGBlueprint

/-- On an actual radial opening a canonical early boundary hit
occurs at an arbitrarily early positive capacity time. The reading
uses the continuous raw opening clock and its nonconstant initial
stretch, so it remains valid through later returns. -/
theorem actual_opening_early {r : Radial} {o : Opening} {e : Side}
    (hT : 0<o.time r)
    (hc : ContinuousOn (fun t : ℝ≥0 => o.inv (r.tip t)) (Icc 0 (o.time r)))
    (hNo : ∀ t∈Ioc (0:ℝ≥0) (o.time r),∃ u∈Ioc (0:ℝ≥0) t,o.inv (r.tip u)≠o.inv (r.tip 0))
    (hEarly : ∀ ε : ℝ,0<ε → ∃ t∈Ioo (0:ℝ) (min 1 ε),(o.cut r).run t∈e.physicalRay) :
    ∀ ε : ℝ,0<ε → ∃ t∈Ioc (0:ℝ≥0) (o.time r), (t:ℝ)<ε ∧ pt (o.inv (r.tip t))∈e.physicalRay := by
  let τ := o.time r
  let clock (t : unitInterval) := ((τ:ℝ)*t).toNNReal
  have hClock (t : unitInterval) : clock t∈Icc (0:ℝ≥0) τ := by
    refine ⟨zero_le,?_⟩
    exact Real.toNNReal_le_iff_le_coe.2 (mul_le_of_le_one_right (by positivity) t.2.2)
  have hClockc : Continuous clock := continuous_real_toNNReal.comp (continuous_const.mul continuous_subtype_val)
  let q : RawCurve := ⟨fun t => pt (o.inv (r.tip (clock t))),
    OnePoint.continuous_coe.comp (hc.comp_continuous hClockc hClock)⟩
  have hq : o.cut r=Curve.ofRaw q := N17_2Chart.ofFun_eq fun _=>rfl
  have hcCo (t : unitInterval) : (clock t:ℝ)=(τ:ℝ)*t := Real.coe_toNNReal _ (by positivity)
  have hclock : ∀ t : unitInterval,0<t → 0<Curve.clock q t := by
    apply clock_pos_of_no_initial_pause
    intro t ht
    have htClock : 0<clock t := Real.toNNReal_pos.2 (mul_pos (by exact_mod_cast hT) ht)
    obtain ⟨u,hu,hne⟩ := hNo (clock t) ⟨htClock,(hClock t).2⟩
    let v : unitInterval := ⟨(u:ℝ)/(τ:ℝ),⟨div_nonneg (by positivity) (by positivity),
      (div_le_one (by exact_mod_cast hT)).2 (by exact_mod_cast hu.2.trans (hClock t).2)⟩⟩
    have hv : clock v=u := by
      apply NNReal.eq
      rw [hcCo]
      change (τ:ℝ)*((u:ℝ)/(τ:ℝ))=u
      field_simp
    refine ⟨v,?_,?_⟩
    · change (u:ℝ)/(τ:ℝ)≤t
      apply (div_le_iff₀ (by exact_mod_cast hT)).2
      rw [mul_comm,← hcCo]
      exact_mod_cast hu.2
    · intro he
      apply hne
      have he' := OnePoint.coe_injective he
      change o.inv (r.tip (clock v))=o.inv (r.tip (clock 0)) at he'
      have h0 : clock 0=0 := by dsimp [clock];simp
      rwa [hv,h0] at he'
  rw [hq] at hEarly
  intro ε hε
  obtain ⟨v,hv,hvε,hvE⟩ := raw_early_of_canonical hclock hEarly (ε/τ) (div_pos hε (by exact_mod_cast hT))
  refine ⟨clock v,⟨Real.toNNReal_pos.2 (mul_pos (by exact_mod_cast hT) hv),(hClock v).2⟩,?_,hvE⟩
  rw [hcCo,mul_comm]
  exact (lt_div_iff₀ (by exact_mod_cast hT)).1 hvε

end IGBlueprint.Lib.N28_2
