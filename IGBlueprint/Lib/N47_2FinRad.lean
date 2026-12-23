import IGBlueprint.Lib.N47_2FinDefs
import IGBlueprint.Lib.CurvePartClock
import IGBlueprint.Lib.N17_1FinCut
import IGBlueprint.Lib.N35_4FinRad
import IGBlueprint.Lib.N20_1Interior
import IGBlueprint.Lib.N1_1Pass

/-!
# Node 47.2: the prefixes of a radial path

`arc_eq`: the prefix `r.arc t` is `r.path.part 0 (clk r t)` for a continuous monotone clock, and `prefixStep` proves `PrefixStep`:
every cut of a curve between two radial prefixes of it is a radial prefix.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N47_2Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N4_3Rep IGBlueprint.Lib.CurveBorel
open IGBlueprint.Lib.N5_2 (rawOf ofFun_congr ofFun_comp run_Phi)

local notation "I" => unitInterval

/-- **The prefix of `ofFun F` up to the clock time of `U`.** -/
theorem part_Phi0 {F : ℝ → Sph} (hF : ContinuousOn F I) (hL : 0 < Curve.clock (rawOf F) 1) (U : I) :
    (Curve.ofFun F).part 0 (Phi (rawOf F) U) = Curve.ofFun fun x => F (U * x) := by
  set s : ℝ := (Phi (rawOf F) U : ℝ) with hs
  have hw : ∀ x ∈ I, (U : ℝ) * x ∈ I := fun x hx => unitInterval.mul_mem U.2 hx
  let w : ℝ → I := fun x => projIcc 0 1 zero_le_one ((U : ℝ) * x)
  have hwe : ∀ x ∈ I, ((w x : I) : ℝ) = U * x := fun x hx => by
    show ((projIcc (0 : ℝ) 1 zero_le_one _ : I) : ℝ) = _
    rw [projIcc_of_mem _ (hw x hx)]
  have hwU : ∀ x ∈ I, w x ≤ U := fun x hx => by
    show ((w x : I) : ℝ) ≤ U
    rw [hwe x hx]; exact mul_le_of_le_one_right U.2.1 hx.2
  rcases (show 0 ≤ s from (Phi (rawOf F) U).2.1).eq_or_lt with h0 | h0
  · refine ofFun_congr fun x hx => ?_
    have h1 : Phi (rawOf F) 0 = Phi (rawOf F) U := by
      rw [Phi_zero _ hL]; exact Subtype.ext h0
    have h2 := N1_1.const_of_Phi_eq hL (show (0 : I) ≤ U from U.2.1) h1 (t := w x) ⟨(w x).2.1, hwU x hx⟩
    have h3 := run_Phi hF hL 0
    rw [Phi_zero _ hL] at h3
    have h4 : F (U * x) = F 0 := by
      have a1 := N1_2.ofFun_spec hF (w x)
      have a2 := N1_2.ofFun_spec hF 0
      rw [← hwe x hx, ← a1]
      exact h2.trans a2
    rw [h4, ← h0, sub_self, zero_mul, add_zero]
    exact h3
  · have hc : Continuous fun x => (Phi (rawOf F) (w x) : ℝ) / s :=
      (continuous_subtype_val.comp ((Phi_continuous _).comp (continuous_projIcc.comp
        (continuous_const.mul continuous_id)))).div_const _
    have e1 : Curve.ofFun (fun x => F (U * x)) =
        Curve.ofFun ((fun x => (Curve.ofFun F).run (0 + (s - 0) * x)) ∘ fun x => (Phi (rawOf F) (w x) : ℝ) / s) := by
      refine ofFun_congr fun x hx => ?_
      show F _ = (Curve.ofFun F).run (0 + (s - 0) * ((Phi (rawOf F) (w x) : ℝ) / s))
      rw [zero_add, sub_zero, mul_div_cancel₀ _ h0.ne', run_Phi hF hL, hwe x hx]
    rw [e1, ofFun_comp]
    · rfl
    · exact ((N17_2Window.continuous_run _).comp (continuous_const.add (continuous_const.mul continuous_id))).continuousOn
    · intro x hx
      exact ⟨div_nonneg (Phi (rawOf F) (w x)).2.1 h0.le, (div_le_one h0).2 (Phi_mono _ (hwU x hx))⟩
    · exact hc.continuousOn
    · intro x hx y hy hxy
      refine div_le_div_of_nonneg_right (Phi_mono (rawOf F) ?_) h0.le
      show ((w x : I) : ℝ) ≤ w y
      rw [hwe x hx, hwe y hy]; exact mul_le_mul_of_nonneg_left hxy U.2.1
    · have : w 0 = 0 := Subtype.ext (by rw [hwe 0 ⟨le_rfl, zero_le_one⟩, mul_zero]; rfl)
      show (Phi (rawOf F) (w 0) : ℝ) / s = 0
      rw [this, Phi_zero _ hL]; simp
    · have : w 1 = U := Subtype.ext (by rw [hwe 1 ⟨zero_le_one, le_rfl⟩, mul_one])
      show (Phi (rawOf F) (w 1) : ℝ) / s = 1
      rw [this]; exact div_self h0.ne'

variable {r : Radial}

theorem Whole.fine (h : Whole r) : N35_4FinRad.Fine r := ⟨h.life, h.valid, h.lim, h.cont⟩

theorem Whole.gen (h : Whole r) (t : ℝ≥0) : diskGenerated r.W t := h.valid.2 t (h.fine.lt t)

theorem Whole.tip_cont (h : Whole r) : Continuous r.tip := h.fine.tip_cont

theorem Whole.tip_mem (h : Whole r) (t : ℝ≥0) : ‖r.tip t‖ ≤ 1 := by
  have := h.fine.tip_mem t
  rwa [show closure D = Metric.closedBall (0 : ℂ) 1 from closure_ball _ one_ne_zero, mem_closedBall_zero_iff] at this

/-- **The tip rests on no interval of times.** -/
theorem Whole.moves (h : Whole r) {s t : ℝ≥0} (hst : s < t) : ∃ x ∈ Icc s t, r.tip x ≠ r.tip s := by
  by_contra hno
  push Not at hno
  have h1 : r.tip '' Icc 0 t = r.tip '' Icc 0 s := by
    apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      rcases le_total x s with h2 | h2
      · exact ⟨x, ⟨hx.1, h2⟩, rfl⟩
      · exact ⟨s, ⟨zero_le, le_rfl⟩, (hno x ⟨h2, hx.2⟩).symm⟩
    · exact image_mono (Icc_subset_Icc_right hst.le)
  have h2 : radialDomain r.W t = radialDomain r.W s := by
    rw [(h.gen t).2.2.2.2.2, (h.gen s).2.2.2.2.2]
    show connectedComponentIn (D \ r.tip '' Icc 0 t) 0 = connectedComponentIn (D \ r.tip '' Icc 0 s) 0
    rw [h1]
  refine N20_1.radialDomain_ne_D (RadSew.continuous_shiftW h.cont s) (tsub_pos_of_lt hst) ?_
  apply Subset.antisymm
  · exact fun z hz => RadSew.radialDomain_subset_D hz
  · intro z hz
    have h3 := (h.gen s).2.2.1.mapsTo hz
    have h4 := (h.gen s).2.2.2.1.1 hz
    rw [← h2, show t = s + (t - s) from (add_tsub_cancel_of_le hst.le).symm, RadSew.mem_radialDomain_add_iff] at h3
    rw [← h4]; exact h3.2

/-! ### The two parametrizations -/

/-- The compactified path. -/
def pathF (r : Radial) (u : ℝ) : Sph := if u < 1 then pt (r.tip (u/(1-u)).toNNReal) else pt 0

theorem path_def (r : Radial) : r.path = Curve.ofFun (pathF r) := rfl

theorem Whole.cont_path (h : Whole r) : ContinuousOn (pathF r) I := by
  have hpη : Continuous fun t => pt (r.tip t) := OnePoint.continuous_coe.comp h.tip_cont
  intro u hu
  rcases hu.2.lt_or_eq with h1 | h1
  · have hev : pathF r =ᶠ[𝓝 u] fun v => pt (r.tip (v/(1-v)).toNNReal) := by
      filter_upwards [Iio_mem_nhds h1] with v hv
      simp [pathF, show v < 1 from hv]
    refine (ContinuousAt.congr ?_ hev.symm).continuousWithinAt
    have hr : ContinuousAt (fun v : ℝ => v/(1-v)) u :=
      continuousAt_id.div (continuousAt_const.sub continuousAt_id) (sub_ne_zero.2 (ne_of_gt h1))
    exact hpη.continuousAt.comp (continuous_real_toNNReal.continuousAt.comp hr)
  · subst h1
    have hsub : I ⊆ Iic (1:ℝ) := fun x hx => hx.2
    refine ContinuousWithinAt.mono ?_ hsub
    rw [← continuousWithinAt_Iio_iff_Iic]
    show Tendsto (pathF r) (𝓝[<] 1) (𝓝 (pathF r 1))
    have hf1 : pathF r 1 = pt 0 := by simp [pathF]
    rw [hf1]
    have hev : pathF r =ᶠ[𝓝[<] 1] fun v => pt (r.tip (v/(1-v)).toNNReal) :=
      eventually_nhdsWithin_of_forall fun v hv => by simp [pathF, show v < 1 from hv]
    refine Tendsto.congr' hev.symm ?_
    have hr : Tendsto (fun v : ℝ => (v/(1-v)).toNNReal) (𝓝[<] 1) atTop :=
      tendsto_real_toNNReal_atTop.comp N1_2.tendsto_ratio
    exact ((OnePoint.continuous_coe.tendsto (0:ℂ)).comp h.lim).comp hr

/-- The prefix on the linear clock. -/
def arcF (r : Radial) (t : ℝ≥0) (v : ℝ) : Sph := pt (r.tip ((t:ℝ)*v).toNNReal)

theorem arc_def (r : Radial) (t : ℝ≥0) : r.arc t = Curve.ofFun (arcF r t) := rfl

theorem Whole.cont_arc (h : Whole r) (t : ℝ≥0) : ContinuousOn (arcF r t) I :=
  (OnePoint.continuous_coe.comp (h.tip_cont.comp (continuous_real_toNNReal.comp
    (continuous_const.mul continuous_id)))).continuousOn

theorem Whole.arc_trace (h : Whole r) (t : ℝ≥0) : (r.arc t).trace = pt '' r.trace t := by
  rw [arc_def, N5_2.trace_ofFun (h.cont_arc t)]
  apply Subset.antisymm
  · rintro _ ⟨v, hv, rfl⟩
    refine ⟨_, ⟨_, ⟨zero_le, ?_⟩, rfl⟩, rfl⟩
    rw [Real.toNNReal_le_iff_le_coe]
    exact mul_le_of_le_one_right t.2 hv.2
  · rintro _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩
    rcases (zero_le : 0 ≤ t).eq_or_lt with h0 | h0
    · have : s = 0 := le_antisymm (hs.2.trans h0.symm.le) zero_le
      subst this
      exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [arcF]⟩
    · have h1 : (0 : ℝ) < t := h0
      refine ⟨s/t, ⟨by positivity, (div_le_one h1).2 hs.2⟩, ?_⟩
      show pt (r.tip ((t:ℝ)*(s/t)).toNNReal) = _
      rw [mul_div_cancel₀ _ h1.ne', Real.toNNReal_coe]

theorem Whole.arc_ne (h : Whole r) {t : ℝ≥0} (ht : 0 < t) : 0 < Curve.clock (rawOf (arcF r t)) 1 := by
  obtain ⟨x, hx, hne⟩ := h.moves ht
  have h1 : (0 : ℝ) < t := ht
  refine N16_1Fin.clock_of_ne (h.cont_arc t) (s := x/t) (t := 0) ⟨div_nonneg x.2 t.2, (div_le_one h1).2 hx.2⟩ N16_1Fin.mem_I0 ?_
  intro he
  have h2 := OnePoint.coe_injective he
  rw [mul_div_cancel₀ _ h1.ne', Real.toNNReal_coe, mul_zero, Real.toNNReal_zero] at h2
  exact hne h2

/-- The clock of the prefix `v` inside the prefix `t`. -/
def clk (r : Radial) (t : ℝ≥0) (x : ℝ) : ℝ := (Phi (rawOf (arcF r t)) (projIcc 0 1 zero_le_one x) : ℝ)

theorem clk_mem (t : ℝ≥0) (x : ℝ) : clk r t x ∈ I := (Phi _ _).2

theorem continuous_clk (t : ℝ≥0) : Continuous (clk r t) :=
  continuous_subtype_val.comp ((Phi_continuous _).comp continuous_projIcc)

theorem Whole.arc_part (h : Whole r) {v t : ℝ≥0} (ht : 0 < t) (hv : v ≤ t) :
    r.arc v = (r.arc t).part 0 (clk r t (v/t)) := by
  have h1 : (0 : ℝ) < t := ht
  have hm : (v/t : ℝ) ∈ I := ⟨div_nonneg v.2 t.2, (div_le_one h1).2 hv⟩
  have h2 := part_Phi0 (h.cont_arc t) (h.arc_ne ht) ⟨v/t, hm⟩
  rw [arc_def r t]
  unfold clk
  rw [projIcc_of_mem _ hm, h2, arc_def]
  refine ofFun_congr fun x _ => ?_
  show pt (r.tip ((v:ℝ)*x).toNNReal) = pt (r.tip ((t:ℝ)*((v/t : ℝ)*x)).toNNReal)
  rw [← mul_assoc, mul_div_cancel₀ _ h1.ne']

theorem Whole.arc_run (h : Whole r) {v t : ℝ≥0} (ht : 0 < t) (hv : v ≤ t) :
    (r.arc t).run (clk r t (v/t)) = pt (r.tip v) := by
  have h1 : (0 : ℝ) < t := ht
  have hm : (v/t : ℝ) ∈ I := ⟨div_nonneg v.2 t.2, (div_le_one h1).2 hv⟩
  have h2 := run_Phi (h.cont_arc t) (h.arc_ne ht) ⟨v/t, hm⟩
  unfold clk
  rw [projIcc_of_mem _ hm, arc_def, h2]
  show pt (r.tip ((t:ℝ)*(v/t : ℝ)).toNNReal) = _
  rw [mul_div_cancel₀ _ h1.ne', Real.toNNReal_coe]

theorem Whole.arc_finish (h : Whole r) (t : ℝ≥0) : (r.arc t).finish = pt (r.tip t) := by
  show (Curve.ofRaw _).finish = _
  rw [finish_ofRaw]
  refine (N1_2.ofFun_spec (h.cont_arc t) 1).trans ?_
  simp [arcF]

theorem Whole.arc_start (h : Whole r) (t : ℝ≥0) : (r.arc t).start = pt (r.tip 0) := by
  rw [arc_def, N4_3Rep.start_ofFun (h.cont_arc t)]
  simp [arcF]

theorem Whole.arc_prefix (h : Whole r) {v t : ℝ≥0} (hv : v ≤ t) : (r.arc v).Prefix (r.arc t) := by
  rcases (zero_le : 0 ≤ t).eq_or_lt with h0 | h0
  · have : v = t := le_antisymm hv (h0 ▸ zero_le)
    subst this
    exact ⟨1, ⟨zero_le_one, le_rfl⟩, N1_1.part_zero_one _⟩
  · exact ⟨_, clk_mem t _, (h.arc_part h0 hv).symm⟩

theorem clk_mono (t : ℝ≥0) : Monotone (clk r t) := fun _ _ h => Phi_mono _ (monotone_projIcc _ h)

theorem Whole.clk_one (h : Whole r) {t : ℝ≥0} (ht : 0 < t) : clk r t 1 = 1 := by
  unfold clk
  rw [projIcc_of_mem _ (⟨zero_le_one, le_rfl⟩ : (1 : ℝ) ∈ I)]
  exact congrArg Subtype.val (Phi_one _ (h.arc_ne ht))

theorem Whole.clk_lt (h : Whole r) {s t : ℝ≥0} (hst : s < t) : clk r t (s/t) < 1 := by
  have ht : 0 < t := lt_of_le_of_lt zero_le hst
  have h1 : (0 : ℝ) < t := ht
  refine lt_of_le_of_ne (clk_mem t _).2 fun he => ?_
  obtain ⟨x, hx, hne⟩ := h.moves hst
  refine hne ?_
  have h2 : clk r t (x/t) = 1 := by
    refine le_antisymm (clk_mem t _).2 (he ▸ clk_mono t ?_)
    exact div_le_div_of_nonneg_right (NNReal.coe_le_coe.2 hx.1) h1.le
  have h3 := h.arc_run ht hx.2
  have h4 := h.arc_run ht hst.le
  rw [h2, ← he, h4] at h3
  exact (OnePoint.coe_injective h3).symm

/-- **`PrefixStep`.** -/
theorem prefixStep : PrefixStep := by
  intro r c τ s t h hτ he hst
  have ht : 0 < t := lt_of_le_of_lt zero_le hst
  have h1 : (0 : ℝ) < t := ht
  have hτ0 : 0 < τ := by
    refine lt_of_le_of_ne hτ.1 fun h0 => ?_
    obtain ⟨x, hx, hne⟩ := h.moves ht
    refine hne ?_
    have key : ∀ v ≤ t, pt (r.tip v) = c.run 0 := fun v hv => by
      rw [← h.arc_run ht hv, he, ← h0, N17_1Fin.part_run _ N16_1Fin.mem_I0 (clk_mem t _), zero_mul]
    exact OnePoint.coe_injective ((key x hx.2).trans (key 0 ht.le).symm)
  refine ⟨τ * clk r t (s/t), ⟨mul_nonneg hτ.1 (clk_mem t _).1, mul_lt_of_lt_one_right hτ0 (h.clk_lt hst)⟩, ?_⟩
  intro ρ hρ
  have h2 : ρ/τ ∈ Ioo (clk r t (s/t)) (clk r t 1) := by
    rw [h.clk_one ht]
    exact ⟨(lt_div_iff₀ hτ0).2 (by rw [mul_comm]; exact hρ.1), (div_lt_one hτ0).2 hρ.2⟩
  have h3 : (s/t : ℝ) ≤ 1 := (div_le_one h1).2 hst.le
  obtain ⟨x, hx, hxe⟩ := intermediate_value_Ioo h3 (continuous_clk t).continuousOn h2
  have hx0 : 0 ≤ x := (div_nonneg s.2 t.2).trans hx.1.le
  obtain ⟨v, hv⟩ : ∃ v : ℝ≥0, (v : ℝ) = t*x := ⟨(t*x).toNNReal, Real.coe_toNNReal _ (mul_nonneg t.coe_nonneg hx0)⟩
  refine ⟨v, ⟨?_, ?_⟩, ?_⟩
  · rw [← NNReal.coe_lt_coe, hv, mul_comm]; exact (div_lt_iff₀ h1).1 hx.1
  · rw [← NNReal.coe_lt_coe, hv]; exact mul_lt_of_lt_one_right h1 hx.2
  · have h5 := h.arc_part (v := v) ht (by
      rw [← NNReal.coe_le_coe, hv]; exact mul_le_of_le_one_right h1.le hx.2.le)
    rw [hv, mul_div_cancel_left₀ _ h1.ne'] at h5
    rw [h5, hxe, he, N1_1.part_part _ hτ ⟨div_nonneg ((mul_nonneg hτ.1 (clk_mem t _).1).trans hρ.1.le) hτ.1, h2.2.le.trans (clk_mem t _).2⟩,
      mul_div_cancel₀ _ hτ0.ne']

end IGBlueprint.Lib.N47_2Fin
