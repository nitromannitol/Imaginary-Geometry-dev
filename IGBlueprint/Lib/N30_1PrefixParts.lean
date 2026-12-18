import IGBlueprint.Lib.N30_1RecordedBlocks

/-! The stopped prefix is a genuine raw curve even at the initial
seed. The finite simple projected blocks of a compact logarithmic
traversal transfer to canonical parts of that entire prefix. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped unitInterval

namespace IGBlueprint.Lib.N30_1PrefixParts

/-- The usual unit-time representative of a stopped traversal
starting at its seed as time tends to minus infinity. -/
def prefixParam (η : ℝ → ℂ) (z : ℂ) (T : ℝ) (t : ℝ) : ℂ :=
  if t ≤ 0 then z else η (T+Real.log t)

/-- The finite prefix representative is continuous on the closed
unit interval, including its seed. -/
theorem continuousOn_prefixParam {η : ℝ → ℂ} {z : ℂ} {T : ℝ}
    (hη : ContinuousOn η (Iic T)) (hlim : Tendsto η atBot (𝓝 z)) :
    ContinuousOn (prefixParam η z T) (Icc 0 1) := by
  let η' := η ∘ min T
  have hη' : Continuous η' := continuousOn_univ.1
    (hη.comp (continuous_const.min continuous_id).continuousOn (fun t _ => mem_Iic.2 (min_le_left T t)))
  have hlim' : Tendsto η' atBot (𝓝 z) := hlim.congr' (by
    filter_upwards [eventually_le_atBot T] with t ht
    exact (congrArg η (min_eq_right ht)).symm)
  have hEq : EqOn (prefixParam η' z T) (prefixParam η z T) (Icc 0 1) := by
    intro t ht
    unfold prefixParam
    split_ifs with h
    · rfl
    · have hT : T+Real.log t ≤ T := by linarith [Real.log_nonpos ht.1 ht.2]
      change η (min T (T+Real.log t)) = η (T+Real.log t)
      rw [min_eq_right hT]
  refine ContinuousOn.congr ?_ hEq.symm
  intro t ht
  rcases ht.1.lt_or_eq with h | h
  · have hcont : ContinuousAt (fun u : ℝ => η' (T+Real.log u)) t :=
      hη'.continuousAt.comp (continuousAt_const.add (Real.continuousAt_log h.ne'))
    refine (hcont.congr ?_).continuousWithinAt
    filter_upwards [lt_mem_nhds h] with u hu
    simp only [prefixParam,not_le.2 hu,ite_false]
  · subst h
    refine ContinuousWithinAt.mono ?_ Icc_subset_Ici_self
    rw [← continuousWithinAt_Ioi_iff_Ici]
    have h0 : prefixParam η' z T 0 = z := by simp [prefixParam]
    rw [ContinuousWithinAt,h0]
    have hlog : Tendsto (fun t : ℝ => T+Real.log t) (𝓝[>] 0) atBot :=
      tendsto_atBot_add_const_left _ _ Real.tendsto_log_nhdsGT_zero
    refine (hlim'.comp hlog).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp only [prefixParam,not_le.2 (show (0 : ℝ) < t from ht),ite_false,Function.comp_apply]

/-- The raw stopped-prefix representative. -/
def prefixRaw (η : ℝ → ℂ) (z : ℂ) (T : ℝ)
    (hη : ContinuousOn η (Iic T)) (hlim : Tendsto η atBot (𝓝 z)) : RawCurve :=
  ⟨fun t => pt (prefixParam η z T t),
    OnePoint.continuous_coe.comp (continuousOn_prefixParam hη hlim).domRestrict⟩

/-- The raw prefix reads exactly the seed and the past traversal. -/
theorem range_prefixRaw {η : ℝ → ℂ} {z : ℂ} {T : ℝ}
    (hη : ContinuousOn η (Iic T)) (hlim : Tendsto η atBot (𝓝 z)) :
    range (prefixRaw η z T hη hlim) = pt '' (insert z (η '' Iic T)) := by
  ext p
  constructor
  · rintro ⟨t,rfl⟩
    by_cases ht : (t : ℝ) ≤ 0
    · exact ⟨z,Or.inl rfl,by simp [prefixRaw,prefixParam,ht]⟩
    · refine ⟨η (T+Real.log t),Or.inr ⟨T+Real.log t,?_ ,rfl⟩,?_⟩
      · change T+Real.log (t : ℝ) ≤ T
        linarith [Real.log_nonpos t.2.1 t.2.2]
      · simp [prefixRaw,prefixParam,ht]
  · rintro ⟨_,(rfl | ⟨t,ht,rfl⟩),rfl⟩
    · exact ⟨0,by simp [prefixRaw,prefixParam]⟩
    · let q : unitInterval := ⟨Real.exp (t-T),(Real.exp_pos _).le,
        Real.exp_le_one_iff.2 (sub_nonpos.2 ht)⟩
      refine ⟨q,?_⟩
      change pt (prefixParam η z T (Real.exp (t-T))) = pt (η t)
      rw [prefixParam,ite_eq_right (Real.exp_pos _).not_ge,Real.log_exp]
      congr 2
      ring

/-- The positive time subclock of the full prefix retains the exact
canonical parts covering a compact projected logarithmic traversal. -/
theorem exists_recorded_parts_of_prefix {η w : ℝ → ℂ} {z : ℂ} {s T : ℝ}
    (hη : ContinuousOn η (Iic T)) (hlim : Tendsto η atBot (𝓝 z))
    (hst : s < T) (hwc : ContinuousOn w (Icc s T)) (hwi : InjOn w (Icc s T))
    (heta : ∀ t ∈ Icc s T, η t = Complex.exp (w t)+z) :
    let c := Curve.ofRaw (prefixRaw η z T hη hlim)
    ∃ S : Set (ℝ × ℝ), S.Finite ∧
      (∀ i ∈ S, 0 ≤ i.1 ∧ i.1 < i.2 ∧ i.2 ≤ 1 ∧ (c.part i.1 i.2).Simple) ∧
      pt '' (η '' Icc s T) = ⋃ i ∈ S, (c.part i.1 i.2).trace := by
  let q (u : unitInterval) : ℝ := s+(T-s)*(u : ℝ)
  have hqm (u : unitInterval) : q u ∈ Icc s T := by
    change s ≤ s+(T-s)*(u : ℝ) ∧ s+(T-s)*(u : ℝ) ≤ T
    constructor <;> nlinarith [u.2.1,u.2.2]
  have hqc : Continuous q := continuous_const.add (continuous_const.mul continuous_subtype_val)
  have hqmono : StrictMono q := fun u v h => by
    dsimp [q]
    linarith [mul_lt_mul_of_pos_left (show (u : ℝ) < (v : ℝ) from h) (sub_pos.2 hst)]
  let φ (u : unitInterval) : unitInterval := ⟨Real.exp (q u-T),
    (Real.exp_pos _).le,Real.exp_le_one_iff.2 (sub_nonpos.2 (hqm u).2)⟩
  have hφc : Continuous φ := ((Real.continuous_exp.comp (hqc.sub continuous_const))).subtype_mk _
  have hφmono : StrictMono φ := fun u v h => Real.exp_lt_exp.2 (sub_lt_sub_right (hqmono h) _)
  have hwc' : Continuous (w ∘ q) := continuousOn_univ.1
    (hwc.comp hqc.continuousOn (fun u _ => hqm u))
  have hwi' : Function.Injective (w ∘ q) := fun u v h => hqmono.injective (hwi (hqm u) (hqm v) h)
  let p := prefixRaw η z T hη hlim
  have hp (u : unitInterval) : p (φ u) = pt (Complex.exp ((w ∘ q) u)+z) := by
    change pt (prefixParam η z T (Real.exp (q u-T))) = _
    rw [prefixParam,ite_eq_right (Real.exp_pos _).not_ge,Real.log_exp]
    rw [show T+(q u-T) = q u by ring,heta _ (hqm u)]
    rfl
  obtain ⟨S,hS,hvalid,hTrace⟩ := N30_1RecordedBlocks.exists_recorded_translated_exp_parts_on_clock
    hwc' hwi' hφc hφmono hp
  have hφ0 : (φ 0 : ℝ) = Real.exp (s-T) := by simp [φ,q]
  have hφ1 : φ 1 = 1 := by
    apply Subtype.ext
    change Real.exp (s+(T-s)*1-T) = 1
    rw [show s+(T-s)*1-T = 0 by ring,Real.exp_zero]
  have htrace : p '' Icc (φ 0) (φ 1) = pt '' (η '' Icc s T) := by
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨u,hu,rfl⟩
      have hu0 : 0 < (u : ℝ) := (Real.exp_pos (s-T)).trans_le (hφ0 ▸ hu.1)
      change pt (prefixParam η z T u) ∈ pt '' (η '' Icc s T)
      rw [prefixParam,if_neg hu0.not_ge]
      refine ⟨η (T+Real.log u),⟨T+Real.log u,⟨?_ ,?_⟩,rfl⟩,rfl⟩
      · have he : Real.exp (s-T) ≤ (u : ℝ) := hφ0 ▸ hu.1
        have h := Real.strictMonoOn_log.monotoneOn (show Real.exp (s-T) ∈ Ioi (0 : ℝ) from Real.exp_pos _)
          hu0 he
        rw [Real.log_exp] at h
        linarith
      · linarith [Real.log_nonpos u.2.1 u.2.2]
    · rintro _ ⟨_,⟨t,ht,rfl⟩,rfl⟩
      let u : unitInterval := ⟨Real.exp (t-T),(Real.exp_pos _).le,
        Real.exp_le_one_iff.2 (sub_nonpos.2 ht.2)⟩
      refine ⟨u,⟨?_ ,?_⟩,?_⟩
      · change (φ 0 : ℝ) ≤ Real.exp (t-T)
        rw [hφ0]
        exact Real.exp_le_exp.2 (sub_le_sub_right ht.1 _)
      · rw [hφ1]; exact unitInterval.le_one'
      · change pt (prefixParam η z T (Real.exp (t-T))) = pt (η t)
        rw [prefixParam,ite_eq_right (Real.exp_pos _).not_ge,Real.log_exp]
        congr 2
        ring
  exact ⟨S,hS,hvalid,htrace.symm.trans hTrace⟩

end IGBlueprint.Lib.N30_1PrefixParts
