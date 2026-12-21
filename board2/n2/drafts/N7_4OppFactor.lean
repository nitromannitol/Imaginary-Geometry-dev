import IGBlueprint.Lib.N7_4TwoWallOrderB
import IGBlueprint.Lib.N6_6

/-!
# Node 7.4, Module 30 (board draft): Conformal Factorization of `Profile.factor k s.opp`
# and Exact Reduction of `UpExchangeAt k` to Opposite-Side Repelling Profiles

Proves strictly from exact `N7_2At k` and `N7_3At k` (standard axioms only, zero `sorry`):
1. **`incident_eq_dil_of_free`**: for a simple `halfChord` `U` avoiding `s'.ray` and any
   `x ∈ s'.ray`, `incident U x` and `incident U s'.sign` share the same pocket domain and
   differ by a positive dilation `dilation b` on `closure half`.
2. **`sideD_eq_of_free`** & **`sideRatio_eq_of_free`**: `0 < sideD U x` and exact formulas
   in terms of the single chart `qU := incident U s'.sign` (independent of `x`).
3. **`sideD_map_incident`** & **`sideRatio_map_incident`**: conformal chain rule under
   `M = M'.map qU.chart`:
   - `sideD (M'.map qU.chart) x = sideD U x * sideD M' (qU.realInv x)`
   - `sideRatio (M'.map qU.chart) x y = sideRatio M' (qU.realInv x) (qU.realInv y)`.
4. **`factor_opp_map_incident`**:
   `p.factor k s.opp (M'.map qU.chart) = oppFactorScale p k s U * (p.afterUp s qU u_rem).factor k s.opp M'`
   with `0 < oppFactorScale p k s U` depending ONLY on `U`, independent of `M'`.
5. **`Profile.absOpp p s`**: replaces `p.wall s.opp` by `(p.wall s.opp).change abs` (keeping
   `p.wall s` unchanged, preserving `valid`, `endsOK`, `reference`, and `protectedWord`), so
   `∀ r ≥ 0, avoid k < (ambientWord (p.absOpp s) k s).cum s.opp r`.
6. **`upExchange_of_oppPos`**: via `N7_2At k` + Bayes reweighting (`weight`), reduces
   `UpExchangeAt k` for ALL valid `endsOK` profiles `p` to `UpExchangeOppPosAt k` (profiles
   satisfying `∀ r ≥ 0, avoid k < (ambientWord p k s).cum s.opp r`, where the ambient upward
   pass a.s. avoids `s.opp.physicalRay`!).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical BigOperators

namespace IGBlueprint.Lib.N7_4

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N3_2

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel

/-! ### 1. Incident pocket dilation equivalence and `sideD` / `sideRatio` chain rule -/

/-- For a simple `halfChord` `U` avoiding `s'.ray` and any `x ∈ s'.ray`, `incident U x` and
`incident U s'.sign` have the same pocket domain and differ by a positive dilation on `closure half`. -/
theorem incident_eq_dil_of_free {U : Curve} {s' : Side} {x : ℝ}
    (hUs : U.Simple) (hUh : halfChord U) (hUfree : Disjoint U.realTrace s'.ray)
    (hx : x ∈ s'.ray) :
    let qU := incident U s'.sign
    let qx := incident U x
    N9_8.ispec U x qx ∧ qx.ofChord U ∧ qx.side = s' ∧ qx.base = s'.physicalRay ∧
    ∃ b : ℝ, 0 < b ∧ EqOn qx.chart (qU.chart ∘ dilation b) (closure half) := by
  intro qU qx
  have hx_off : realPt x ∉ U.trace := fun hm => disjoint_left.1 hUfree hm hx
  have hspecx : N9_8.ispec U x qx :=
    N9_8.incident_spec (N6_6Pocket.exists_ispec hUs hUh.1 hUh.2.1 hUh.2.2 hx_off)
  have hqx : qx.ofChord U := hspecx.1
  have hqx_side : qx.side = s' := N6_6.side_eq_of_sign (N6_6.ispec_sign hspecx) hx
  have hqx_fl := N14_1.first_last hUs hUh.1 hUh.2.1 hqx (hqx_side ▸ hUfree)
  have hqx_base : qx.base = s'.physicalRay := N14_1.base_eq' hUs hUh.1 hUh.2.1 hUfree hqx hqx_side
  have hqx_bank : bank qx.chart s'.opp = U.openTrace := by
    have hb := hqx.2.2.2.2.2.2.2.1; rw [hqx_side] at hb
    simpa [Pocket.arc, hqx_fl.1, hqx_fl.2, N1_1.part_zero_one] using hb
  obtain ⟨-, hqU, hqU_side, hqU_f, hqU_l, -, -, hqU_base, hqU_bank⟩ :=
    incident_side_of_free hUs hUh hUfree
  have hqU_sc : StripChart qU.chart (onSphere qU.dom) (pt 0) pole := by
    have := hqU.2.2.2.2.1; rwa [hqU_f, hqU_l, hUh.1, hUh.2.1] at this
  have hqx_sc : StripChart qx.chart (onSphere qx.dom) (pt 0) pole := by
    have := hqx.2.2.2.2.1; rwa [hqx_fl.1, hqx_fl.2, hUh.1, hUh.2.1] at this
  have hdom_eq : onSphere qx.dom = onSphere qU.dom := by
    cases s' with
    | left =>
      have hB1 : IsBetween (alongRay .left) U (onSphere qx.dom) qx.chart :=
        ⟨by rw [alongRay_start, alongRay_finish]; exact hqx_sc,
         hUh.1.trans (alongRay_start .left).symm, hUh.2.1.trans (alongRay_finish .left).symm,
         by rw [alongRay_openTrace]; exact hqx_base, hqx_bank⟩
      have hB2 : IsBetween (alongRay .left) U (onSphere qU.dom) qU.chart :=
        ⟨by rw [alongRay_start, alongRay_finish]; exact hqU_sc,
         hUh.1.trans (alongRay_start .left).symm, hUh.2.1.trans (alongRay_finish .left).symm,
         by rw [alongRay_openTrace]; exact hqU_base, hqU_bank⟩
      exact isBetween_unique (alongRay_start .left) (alongRay_finish .left) hB2 hB1
    | right =>
      have hB1 : IsBetween U (alongRay .right) (onSphere qx.dom) qx.chart :=
        ⟨by rw [hUh.1, hUh.2.1]; exact hqx_sc,
         (alongRay_start .right).trans hUh.1.symm, (alongRay_finish .right).trans hUh.2.1.symm,
         hqx_bank, by rw [alongRay_openTrace]; exact hqx_base⟩
      have hB2 : IsBetween U (alongRay .right) (onSphere qU.dom) qU.chart :=
        ⟨by rw [hUh.1, hUh.2.1]; exact hqU_sc,
         (alongRay_start .right).trans hUh.1.symm, (alongRay_finish .right).trans hUh.2.1.symm,
         hqU_bank, by rw [alongRay_openTrace]; exact hqU_base⟩
      exact isBetween_unique hUh.1 hUh.2.1 hB2 hB1
  have hqx_sc' : StripChart qx.chart (onSphere qU.dom) (pt 0) pole := hdom_eq ▸ hqx_sc
  exact ⟨hspecx, hqx, hqx_side, hqx_base,
    N17_2Chart.stripChart_unique (ChartChoice.pole_not_mem hqU_sc) hqx_sc' hqU_sc⟩

/-- Real-inverse formula under positive dilation `qx.chart = qU.chart ∘ dilation b`. -/
theorem realInv_eq_inv_mul_of_dil {U : Curve} {s' : Side} {qU qx : Pocket} {b : ℝ}
    (hqU : qU.ofChord U) (hqU_side : qU.side = s') (hqU_base : qU.base = s'.physicalRay)
    (hqU_ent : qU.entry = pt 0) (hqU_ext : qU.exit = pole)
    (hqx : qx.ofChord U) (hb : 0 < b)
    (hdil : EqOn qx.chart (qU.chart ∘ dilation b) (closure half)) :
    ∀ t ∈ s'.ray, qx.realInv t = b⁻¹ * qU.realInv t := by
  intro t ht
  obtain ⟨-, -, hri_spec, -⟩ := atReal_realInv_props hqU hqU_side hqU_base hqU_ent hqU_ext
  set u := qU.realInv t
  have hu_ray : u ∈ s'.ray := (hri_spec t ht).1
  have hqU_u : qU.chart (realPt u) = realPt t := by
    have h1 := (atReal_realInv_props hqU hqU_side hqU_base hqU_ent hqU_ext).1 u hu_ray
    rw [h1.2, (hri_spec t ht).2]
  have hqx_eq : qx.chart (realPt (b⁻¹ * u)) = realPt t := by
    rw [hdil (N9_8.realPt_mem_closure_half (b⁻¹ * u)), Function.comp_apply,
      show dilation b (realPt (b⁻¹ * u)) = realPt u by
        unfold dilation realPt pt; simp [Complex.ofReal_mul, ← mul_assoc, mul_inv_cancel₀ hb.ne']]
    exact hqU_u
  have hinv := N6_6Branch.inverse_at hqx (N9_8.realPt_mem_closure_half (b⁻¹ * u))
  rw [hqx_eq] at hinv
  unfold Pocket.realInv
  rw [hinv]; simp [realPt, pt, value]

/-- `sideD U x` is strictly positive and expressible directly through `qU := incident U s'.sign`. -/
theorem sideD_eq_of_free {U : Curve} {s' : Side} {x : ℝ}
    (hUs : U.Simple) (hUh : halfChord U) (hUfree : Disjoint U.realTrace s'.ray)
    (hx : x ∈ s'.ray) :
    let qU := incident U s'.sign
    0 < sideD U x ∧ sideD U x = |x * deriv qU.realInv x / qU.realInv x| := by
  intro qU
  obtain ⟨-, hqU, hqU_side, -, -, hqU0, hqU1, hqU_base, -⟩ :=
    incident_side_of_free hUs hUh hUfree
  obtain ⟨hspecx, hqx, -, hqx_base, b, hb, hdil⟩ := incident_eq_dil_of_free hUs hUh hUfree hx
  have hopen_ray : IsOpen s'.ray := isOpen_lt continuous_const (continuous_const.mul continuous_id)
  have hev : (incident U x).realInv =ᶠ[𝓝 x] fun t => b⁻¹ * qU.realInv t :=
    Filter.eventually_of_mem (hopen_ray.mem_nhds hx)
      (realInv_eq_inv_mul_of_dil hqU hqU_side hqU_base hqU0 hqU1 hqx hb hdil)
  obtain ⟨dU, hdU0, hdU⟩ := N6_6.realInv_hasDerivAt hqU (by rw [hqU_base]; exact ⟨x, hx, rfl⟩)
  have hdx : HasDerivAt (incident U x).realInv (b⁻¹ * dU) x :=
    (hdU.const_mul b⁻¹).congr_of_eventuallyEq hev
  have hri_x : (incident U x).realInv x = b⁻¹ * qU.realInv x :=
    realInv_eq_inv_mul_of_dil hqU hqU_side hqU_base hqU0 hqU1 hqx hb hdil x hx
  have hqU_ne : qU.realInv x ≠ 0 := by
    have hmem := ((atReal_realInv_props hqU hqU_side hqU_base hqU0 hqU1).2.2.1 x hx).1
    intro h0; rw [h0] at hmem; simp [Side.ray] at hmem
  have hx0 : x ≠ 0 := fun h0 => by rw [h0] at hx; simp [Side.ray] at hx
  have hsd_eq : sideD U x = |x * deriv qU.realInv x / qU.realInv x| := by
    unfold sideD
    rw [hdx.deriv, hdU.deriv, hri_x]
    congr 1
    field_simp [hb.ne', hqU_ne]
  refine ⟨?_, hsd_eq⟩
  rw [hsd_eq, hdU.deriv]
  exact abs_pos.2 (div_ne_zero (mul_ne_zero hx0 hdU0) hqU_ne)

/-- `sideRatio U x y` expressed directly through `qU := incident U s'.sign`. -/
theorem sideRatio_eq_of_free {U : Curve} {s' : Side} {x y : ℝ}
    (hUs : U.Simple) (hUh : halfChord U) (hUfree : Disjoint U.realTrace s'.ray)
    (hx : x ∈ s'.ray) (hy : y ∈ s'.ray) :
    let qU := incident U s'.sign
    sideRatio U x y = |qU.realInv x / qU.realInv y| := by
  intro qU
  obtain ⟨-, hqU, hqU_side, -, -, hqU0, hqU1, hqU_base, -⟩ :=
    incident_side_of_free hUs hUh hUfree
  obtain ⟨-, hqy, -, -, b, hb, hdil⟩ := incident_eq_dil_of_free hUs hUh hUfree hy
  unfold sideRatio
  rw [realInv_eq_inv_mul_of_dil hqU hqU_side hqU_base hqU0 hqU1 hqy hb hdil x hx,
    realInv_eq_inv_mul_of_dil hqU hqU_side hqU_base hqU0 hqU1 hqy hb hdil y hy]
  congr 1
  exact mul_div_mul_left _ _ (inv_ne_zero hb.ne')

/-- Pushing a curve `M'` avoiding `s'.ray` through `qU.chart` (where `qU = incident U s'.sign`
for `U` avoiding `s'.ray`) produces a simple `halfChord` avoiding `s'.ray`, with exact
conformal chain rule for `sideD` and `sideRatio`! -/
theorem sideD_sideRatio_map_incident {U M' : Curve} {s' : Side}
    (hUs : U.Simple) (hUh : halfChord U) (hUfree : Disjoint U.realTrace s'.ray)
    (hM's : M'.Simple) (hM'h : halfChord M') (hM'free : Disjoint M'.realTrace s'.ray) :
    let qU := incident U s'.sign
    let M := M'.map qU.chart
    M.Simple ∧ halfChord M ∧ Disjoint M.realTrace s'.ray ∧
    (∀ x ∈ s'.ray, sideD M x = sideD U x * sideD M' (qU.realInv x)) ∧
    (∀ x ∈ s'.ray, ∀ y ∈ s'.ray, sideRatio M x y = sideRatio M' (qU.realInv x) (qU.realInv y)) := by
  intro qU M
  obtain ⟨-, hqU, hqU_side, hqU_f, hqU_l, hqU0, hqU1, hqU_base, -⟩ :=
    incident_side_of_free hUs hUh hUfree
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  have hqU_sc : StripChart qU.chart (onSphere qU.dom) (pt 0) pole := by
    have := hqU.2.2.2.2.1; rwa [hqU_f, hqU_l, hUh.1, hUh.2.1] at this
  have hqU_pc := hqU.2.2.2.2.1.1.1.2
  have hqU_pi := hqU.2.2.2.2.1.2
  obtain ⟨hMs, hMst, hMfn, -⟩ := map_ends_and_openTrace hK hM'h.2.2 hqU_pc hqU_pi hM's
  have hMtr : M.trace ⊆ closure half := by
    rw [N17_2Chart.map_eq hK hM'h.2.2 hqU_pc, N4_1.trace_ofRaw]
    rintro _ ⟨u, rfl⟩
    exact closure_mono (fun _ ⟨w, hw, hwe⟩ => hwe ▸ ⟨w, (N9_8.dom_subset hqU hw).1, rfl⟩)
      (ChartChoice.chart_mem_closure hqU.2.2.2.2.1 (hM'h.2.2 (N17_2Chart.rep_mem_trace _ u)))
  have hMh : halfChord M := ⟨by rw [hMst, hM'h.1]; exact hqU0, by rw [hMfn, hM'h.2.1]; exact hqU1, hMtr⟩
  have hbank_s' : bank qU.chart s' = s'.physicalRay := by
    have hb := hqU_base; unfold Pocket.base at hb; rwa [hqU_side] at hb
  have hMfree : Disjoint M.realTrace s'.ray := by
    refine disjoint_left.2 fun x hxM hxr => ?_
    rw [N17_2Chart.map_eq hK hM'h.2.2 hqU_pc, N4_1.trace_ofRaw] at hxM
    obtain ⟨u, hu⟩ := hxM
    obtain ⟨_, ⟨t, htr, rfl⟩, hte⟩ := hbank_s'.symm ▸ ⟨x, hxr, rfl⟩
    have heq : M'.rep u = realPt t :=
      hqU_pi (hM'h.2.2 (N17_2Chart.rep_mem_trace _ u)) (N9_8.realPt_mem_closure_half t) (hu.trans hte.symm)
    exact disjoint_left.1 hM'free (heq ▸ N17_2Chart.rep_mem_trace _ u) htr
  have hqU_sub : onSphere qU.dom ⊆ half := fun _ ⟨w, hw, hwe⟩ =>
    hwe ▸ N17_2Chart.mem_half.2 (N9_8.dom_subset hqU hw).1
  obtain ⟨a, ha, hchart_eq⟩ := stripChart_incident_push_dil hqU_sc hqU_sub hbank_s'
    hM's hM'h hM'free hMs hMh hMfree
  set qM' := incident M' s'.sign
  set qM := incident M s'.sign
  obtain ⟨-, hqM', hqM'_side, -, -, hqM'0, hqM'1, hqM'_base, -⟩ :=
    incident_side_of_free hM's hM'h hM'free
  obtain ⟨-, hqM, hqM_side, -, -, hqM0, hqM1, hqM_base, -⟩ :=
    incident_side_of_free hMs hMh hMfree
  have hqU_props := atReal_realInv_props hqU hqU_side hqU_base hqU0 hqU1
  have hqM'_props := atReal_realInv_props hqM' hqM'_side hqM'_base hqM'0 hqM'1
  have hrealInv_comp : ∀ t ∈ s'.ray, qM.realInv t = a * qM'.realInv (qU.realInv t) := by
    intro t ht
    set u := qU.realInv t
    have hu : u ∈ s'.ray := (hqU_props.2.2.1 t ht).1
    set v := qM'.realInv u
    have hv : v ∈ s'.ray := (hqM'_props.2.2.1 u hu).1
    have hqM'_v : qM'.chart (realPt v) = realPt u := by
      rw [(hqM'_props.1 v hv).2, (hqM'_props.2.2.1 u hu).2]
    have hqU_u : qU.chart (realPt u) = realPt t := by
      rw [(hqU_props.1 u hu).2, (hqU_props.2.2.1 t ht).2]
    have hqM_av : qM.chart (realPt (a * v)) = realPt t := by
      have h1 := hchart_eq (N9_8.realPt_mem_closure_half v)
      simp only [Function.comp_apply, dilation, realPt, pt] at h1
      have h2 : ((a : ℂ) * (v : ℂ)) = ((a * v : ℝ) : ℂ) := by push_cast; rfl
      rw [h2] at h1
      rw [← h1]
      change qU.chart (qM'.chart (realPt v)) = realPt t
      rw [hqM'_v, hqU_u]
    have hinv := N6_6Branch.inverse_at hqM (N9_8.realPt_mem_closure_half (a * v))
    rw [hqM_av] at hinv
    unfold Pocket.realInv
    rw [hinv]; simp [realPt, pt, value]
  refine ⟨hMs, hMh, hMfree, ?_, ?_⟩
  · intro x hx
    set x' := qU.realInv x
    have hx' : x' ∈ s'.ray := (hqU_props.2.2.1 x hx).1
    have hx'_ne : x' ≠ 0 := fun h0 => by rw [h0] at hx'; simp [Side.ray] at hx'
    have hqM'_ne : qM'.realInv x' ≠ 0 := by
      have hm := (hqM'_props.2.2.1 x' hx').1
      intro h0; rw [h0] at hm; simp [Side.ray] at hm
    obtain ⟨dU, -, hdU⟩ := N6_6.realInv_hasDerivAt hqU (by rw [hqU_base]; exact ⟨x, hx, rfl⟩)
    obtain ⟨dM', -, hdM'⟩ := N6_6.realInv_hasDerivAt hqM' (by rw [hqM'_base]; exact ⟨x', hx', rfl⟩)
    have hopen_ray : IsOpen s'.ray := isOpen_lt continuous_const (continuous_const.mul continuous_id)
    have hev : qM.realInv =ᶠ[𝓝 x] fun t => a * qM'.realInv (qU.realInv t) :=
      Filter.eventually_of_mem (hopen_ray.mem_nhds hx) hrealInv_comp
    have hdM : HasDerivAt qM.realInv (a * (dM' * dU)) x :=
      ((hdM'.comp x hdU).const_mul a).congr_of_eventuallyEq hev
    rw [(sideD_eq_of_free hMs hMh hMfree hx).2, (sideD_eq_of_free hUs hUh hUfree hx).2,
      (sideD_eq_of_free hM's hM'h hM'free hx').2, hdM.deriv, hdU.deriv, hdM'.deriv,
      hrealInv_comp x hx, ← abs_mul]
    congr 1
    field_simp [ha.ne', hx'_ne, hqM'_ne]
  · intro x hx y hy
    rw [sideRatio_eq_of_free hMs hMh hMfree hx hy,
      sideRatio_eq_of_free hM's hM'h hM'free (hqU_props.2.2.1 x hx).1 (hqU_props.2.2.1 y hy).1,
      hrealInv_comp x hx, hrealInv_comp y hy]
    congr 1
    exact mul_div_mul_left _ _ ha.ne'

/-! ### 2. Conformal factorization of `Profile.factor k s.opp` under `qU.chart` -/

/-- The purely `U`-dependent positive scale factor appearing when pulling `p.factor k s.opp`
back through `(incident U s.opp.sign).chart`. -/
def oppFactorScale (p : Profile) (k : ℝ) (s : Side) (U : Curve) : ℝ :=
  let u := p.wall s.opp
  if p.required s.opp then
    ∏ i : u.Idx, sideD U (s.opp.sign * u.pos i) ^
      (hExponent k (u.diff i) - hExponent k (u.protectedDiff i))
  else 1

theorem oppFactorScale_pos {p : Profile} {k : ℝ} {s : Side} {U : Curve}
    (hp : p.valid) (hUs : U.Simple) (hUh : halfChord U) (hUfree : Disjoint U.realTrace s.opp.ray) :
    0 < oppFactorScale p k s U := by
  unfold oppFactorScale
  split_ifs with hreq
  · refine Finset.prod_pos fun i _ => Real.rpow_pos_of_pos ?_ _
    have hx : s.opp.sign * (p.wall s.opp).pos i ∈ s.opp.ray := by
      show 0 < s.opp.sign * (s.opp.sign * (p.wall s.opp).pos i)
      rw [← mul_assoc, N4_5G.sign_sq, one_mul]; exact (hp.1 s.opp).2 i
    exact (sideD_eq_of_free hUs hUh hUfree hx).1
  · exact one_pos

theorem Wall.protectedDiff_inSide {u : Wall} {q : Pocket} {s' : Side} {U : Curve}
    (hu : u.valid) (hq : q.ofChord U) (hside : q.side = s') (hbase : q.base = s'.physicalRay)
    (hent : q.entry = pt 0) (hext : q.exit = pole) (i : (u.inSide q).Idx) :
    (u.inSide q).protectedDiff i = u.protectedDiff ⟨i.1, by simpa [Wall.inSide] using i.2⟩ := by
  set j : u.Idx := ⟨i.1, by simpa [Wall.inSide] using i.2⟩
  obtain ⟨hat_mem, hat_mono, hri_spec, -⟩ := atReal_realInv_props hq hside hbase hent hext
  have hval_eq := (inSide_valid_and_val hu hq hside hbase hent hext).2
  have hj_pos : 0 < u.pos j := hu.2 j
  have hsr : s'.sign * u.pos j ∈ s'.ray := by
    show 0 < s'.sign * (s'.sign * u.pos j); rw [← mul_assoc, N4_5G.sign_sq, one_mul]; exact hj_pos
  set r := q.realInv (s'.sign * u.pos j)
  have hr_ray : r ∈ s'.ray := (hri_spec _ hsr).1
  have hpos_i : (u.inSide q).pos i = |r| := by
    simp [Wall.inSide, Wall.pos, hside, List.get_eq_getElem, j, r]
  have hval_i : (u.inSide q).val ((u.inSide q).pos i) = u.val (u.pos j) := by
    rw [hpos_i, hval_eq r hr_ray, (hri_spec _ hsr).2, abs_mul,
      show |s'.sign| = 1 by cases s' <;> simp [Side.sign], one_mul, abs_of_pos hj_pos]
  have hdiff_i : (u.inSide q).diff i = u.diff j := by
    simp [Wall.inSide, Wall.diff, List.get_eq_getElem, j]
  have hu_v : (u.inSide q).valid := (inSide_valid_and_val hu hq hside hbase hent hext).1
  have hprior_i : (u.inSide q).prior ((u.inSide q).pos i) = u.prior (u.pos j) := by
    have h1 := wall_val_sub_prior_at_pos hu_v i
    have h2 := wall_val_sub_prior_at_pos hu j
    linarith [hval_i, hdiff_i]
  unfold Wall.protectedDiff
  rw [hval_i, hprior_i]

/-- Exact conformal factorization of `p.factor k s.opp (M'.map qU.chart)` into a `U`-only
positive scale factor times `(p.afterUp s qU u_rem).factor k s.opp M'`! -/
theorem factor_opp_map_incident {p : Profile} {k : ℝ} {s : Side} {U M' : Curve} {u_rem : Wall}
    (hp : p.valid) (hUs : U.Simple) (hUh : halfChord U) (hUfree : Disjoint U.realTrace s.opp.ray)
    (hM's : M'.Simple) (hM'h : halfChord M') (hM'free : Disjoint M'.realTrace s.opp.ray) :
    let qU := incident U s.opp.sign
    p.factor k s.opp (M'.map qU.chart) =
      oppFactorScale p k s U * (p.afterUp s qU u_rem).factor k s.opp M' := by
  intro qU
  obtain ⟨-, hqU, hqU_side, -, -, hqU0, hqU1, hqU_base, -⟩ :=
    incident_side_of_free hUs hUh hUfree
  obtain ⟨-, -, -, hsd, hsr⟩ := sideD_sideRatio_map_incident hUs hUh hUfree hM's hM'h hM'free
  have hqU_props := atReal_realInv_props hqU hqU_side hqU_base hqU0 hqU1
  have hreq_eq : (p.afterUp s qU u_rem).required s.opp ↔ p.required s.opp :=
    Profile.afterUp_required_iff
  have hwall_eq : (p.afterUp s qU u_rem).wall s.opp = (p.wall s.opp).inSide qU := by
    have hne : s.opp ≠ s := by cases s <;> decide
    simp [Profile.afterUp, hne]
  unfold Profile.factor oppFactorScale
  by_cases hreq : p.required s.opp
  · rw [if_pos hreq, if_pos (hreq_eq.2 hreq)]
    set u := p.wall s.opp
    set u' := (p.afterUp s qU u_rem).wall s.opp
    have hu'_eq : u' = u.inSide qU := hwall_eq
    have hpos_sign : ∀ i : u.Idx,
        s.opp.sign * (u.inSide qU).pos ⟨i.1, by simpa [Wall.inSide] using i.2⟩ =
          qU.realInv (s.opp.sign * u.pos i) := fun i => by
      have hx : s.opp.sign * u.pos i ∈ s.opp.ray := by
        show 0 < s.opp.sign * (s.opp.sign * u.pos i)
        rw [← mul_assoc, N4_5G.sign_sq, one_mul]; exact (hp.1 s.opp).2 i
      have hr := (hqU_props.2.2.1 _ hx).1
      simp only [Wall.inSide, Wall.pos, hqU_side, List.get_eq_getElem, List.getElem_map]
      cases hs : s.opp with
      | right =>
        have hpos : 0 < qU.realInv (Side.right.sign * u.pos i) := by
          simpa [Side.ray, Side.sign, hs] using hr
        simp [Side.sign, abs_of_pos hpos]
      | left =>
        have hneg : qU.realInv (Side.left.sign * u.pos i) < 0 := by
          have : 0 < (-1 : ℝ) * qU.realInv (Side.left.sign * u.pos i) := by
            simpa [Side.ray, Side.sign, hs] using hr
          linarith
        simp [Side.sign, abs_of_neg hneg]
    -- Rewrite the `u'` products via the index equivalence `u'.Idx ≃ u.Idx`!
    have hlen : u'.steps.length = u.steps.length := by simp [hu'_eq, Wall.inSide]
    let e : u'.Idx ≃ u.Idx := finCongr hlen
    have hprod1 : (∏ i : u.Idx, sideD (M'.map qU.chart) (s.opp.sign * u.pos i) ^
          (hExponent k (u.diff i) - hExponent k (u.protectedDiff i))) =
        (∏ i : u.Idx, sideD U (s.opp.sign * u.pos i) ^
          (hExponent k (u.diff i) - hExponent k (u.protectedDiff i))) *
        (∏ i : u'.Idx, sideD M' (s.opp.sign * u'.pos i) ^
          (hExponent k (u'.diff i) - hExponent k (u'.protectedDiff i))) := by
      rw [← Finset.prod_equiv e (fun _ => by simp) (fun i _ => ?_), ← Finset.prod_mul_distrib]
      · refine Finset.prod_congr rfl fun i _ => ?_
        have hx : s.opp.sign * u.pos i ∈ s.opp.ray := by
          show 0 < s.opp.sign * (s.opp.sign * u.pos i)
          rw [← mul_assoc, N4_5G.sign_sq, one_mul]; exact (hp.1 s.opp).2 i
        have hsdU := (sideD_eq_of_free hUs hUh hUfree hx).1
        have hsdM' := (sideD_eq_of_free hM's hM'h hM'free (hqU_props.2.2.1 _ hx).1).1
        rw [hsd _ hx, Real.mul_rpow hsdU.le hsdM'.le]
      · have hdi : u'.diff i = u.diff (e i) := by
          subst hu'_eq; simp [Wall.inSide, Wall.diff, List.get_eq_getElem, e]
        have hpi : u'.protectedDiff i = u.protectedDiff (e i) := by
          subst hu'_eq; exact Wall.protectedDiff_inSide (hp.1 s.opp) hqU hqU_side hqU_base hqU0 hqU1 i
        have hxi : s.opp.sign * u'.pos i = qU.realInv (s.opp.sign * u.pos (e i)) := by
          subst hu'_eq; exact hpos_sign (e i)
        rw [hdi, hpi, hxi]
    have hprod2 : (∏ i : u.Idx, ∏ j : u.Idx, if i < j then
          (1 - sideRatio (M'.map qU.chart) (s.opp.sign * u.pos i) (s.opp.sign * u.pos j)) ^
            ((u.diff i * u.diff j - u.protectedDiff i * u.protectedDiff j) / (2 * k)) else 1) =
        (∏ i : u'.Idx, ∏ j : u'.Idx, if i < j then
          (1 - sideRatio M' (s.opp.sign * u'.pos i) (s.opp.sign * u'.pos j)) ^
            ((u'.diff i * u'.diff j - u'.protectedDiff i * u'.protectedDiff j) / (2 * k)) else 1) := by
      refine (Finset.prod_equiv e (fun _ => by simp) fun i _ =>
        Finset.prod_equiv e (fun _ => by simp) fun j _ => ?_).symm
      have hlt_iff : i < j ↔ e i < e j := Iff.rfl
      have hdi : u'.diff i = u.diff (e i) := by
        subst hu'_eq; simp [Wall.inSide, Wall.diff, List.get_eq_getElem, e]
      have hdj : u'.diff j = u.diff (e j) := by
        subst hu'_eq; simp [Wall.inSide, Wall.diff, List.get_eq_getElem, e]
      have hpi : u'.protectedDiff i = u.protectedDiff (e i) := by
        subst hu'_eq; exact Wall.protectedDiff_inSide (hp.1 s.opp) hqU hqU_side hqU_base hqU0 hqU1 i
      have hpj : u'.protectedDiff j = u.protectedDiff (e j) := by
        subst hu'_eq; exact Wall.protectedDiff_inSide (hp.1 s.opp) hqU hqU_side hqU_base hqU0 hqU1 j
      have hxi : s.opp.sign * u'.pos i = qU.realInv (s.opp.sign * u.pos (e i)) := by
        subst hu'_eq; exact hpos_sign (e i)
      have hxj : s.opp.sign * u'.pos j = qU.realInv (s.opp.sign * u.pos (e j)) := by
        subst hu'_eq; exact hpos_sign (e j)
      have hxr_i : s.opp.sign * u.pos (e i) ∈ s.opp.ray := by
        show 0 < s.opp.sign * (s.opp.sign * u.pos (e i))
        rw [← mul_assoc, N4_5G.sign_sq, one_mul]; exact (hp.1 s.opp).2 (e i)
      have hxr_j : s.opp.sign * u.pos (e j) ∈ s.opp.ray := by
        show 0 < s.opp.sign * (s.opp.sign * u.pos (e j))
        rw [← mul_assoc, N4_5G.sign_sq, one_mul]; exact (hp.1 s.opp).2 (e j)
      simp only [hlt_iff, hdi, hdj, hpi, hpj, hxi, hxj, hsr _ hxr_i _ hxr_j]
    rw [hprod1, hprod2, mul_assoc]
  · rw [if_neg hreq, if_neg (fun h => hreq (hreq_eq.1 h)), one_mul]

/-! ### 3. Opposite-wall absolute-value profile `Profile.absOpp p s` -/

/-- Profile obtained from `p` by replacing `p.wall s.opp` with `(p.wall s.opp).change abs`
(keeping `p.wall s`, `p.one`, and `p.r` unchanged). -/
def Profile.absOpp (p : Profile) (s : Side) : Profile :=
  ⟨fun d => if d = s.opp then (p.wall s.opp).change abs else p.wall d, p.one, p.r⟩

theorem Profile.absOpp_required (p : Profile) (s d : Side) :
    (p.absOpp s).required d ↔ p.required d := Iff.rfl

theorem Profile.absOpp_wall_side (p : Profile) (s : Side) :
    (p.absOpp s).wall s = p.wall s := by
  have hne : s ≠ s.opp := by cases s <;> decide
  simp [Profile.absOpp, hne]

theorem Profile.absOpp_wall_opp (p : Profile) (s : Side) :
    (p.absOpp s).wall s.opp = (p.wall s.opp).change abs := by
  simp [Profile.absOpp]

theorem Profile.absOpp_valid {p : Profile} (hp : p.valid) (s : Side) :
    (p.absOpp s).valid := by
  refine ⟨fun d => ?_, hp.2⟩
  by_cases hd : d = s.opp
  · rw [hd, Profile.absOpp_wall_opp]; exact Wall.valid_change (hp.1 s.opp) abs
  · simp [Profile.absOpp, hd, hp.1 d]

theorem Profile.absOpp_endsOK {p : Profile} (hp : p.valid) (he : p.endsOK) (s : Side) :
    (p.absOpp s).endsOK := by
  intro d hd
  by_cases hdo : d = s.opp
  · rw [hdo, Profile.absOpp_wall_opp]
    have hv := Wall.valid_change (hp.1 s.opp) abs
    have hbot : ((p.wall s.opp).change abs).bottom = |(p.wall s.opp).bottom| := rfl
    have htop : ((p.wall s.opp).change abs).top = |(p.wall s.opp).top| := by
      -- For large `r`, `val r = top`!
      let M : ℝ := 1 + ∑ i : (p.wall s.opp).Idx, (p.wall s.opp).pos i
      have hM0 : 0 ≤ M := by
        dsimp [M]; linarith [Finset.sum_nonneg fun i _ => ((hp.1 s.opp).2 i).le]
      have hM_gt : ∀ i : (p.wall s.opp).Idx, (p.wall s.opp).pos i ≤ M := fun i => by
        have hle : (p.wall s.opp).pos i ≤ ∑ j : (p.wall s.opp).Idx, (p.wall s.opp).pos j :=
          Finset.single_le_sum (fun j _ => ((hp.1 s.opp).2 j).le) (Finset.mem_univ i)
        dsimp [M]; linarith
      have hval1 : ((p.wall s.opp).change abs).val M = ((p.wall s.opp).change abs).top := by
        unfold Wall.val Wall.top
        congr 1; refine Finset.sum_congr rfl fun i _ => ?_
        have hpi : ((p.wall s.opp).change abs).pos i ≤ M := by
          simpa [Wall.change, Wall.pos, List.get_eq_getElem] using hM_gt ⟨i.1, by simpa [Wall.change] using i.2⟩
        simp [hpi]
      have hval2 : (p.wall s.opp).val M = (p.wall s.opp).top := by
        unfold Wall.val Wall.top
        congr 1; refine Finset.sum_congr rfl fun i _ => by simp [hM_gt i]
      rw [← hval1, Wall.val_change_eq (hp.1 s.opp) hM0, hval2]
    exact ⟨hbot ▸ abs_nonneg _, htop ▸ abs_nonneg _⟩
  · have hwall : (p.absOpp s).wall d = p.wall d := by simp [Profile.absOpp, hdo]
    rw [hwall]; exact he d hd

theorem Profile.absOpp_ambient_cum_opp_gt_avoid {p : Profile} {k : ℝ} {s : Side}
    (hk : ordinary k) (hp : p.valid) (r : ℝ) (hr : 0 ≤ r) :
    avoid k < (ambientWord (p.absOpp s) k s).cum s.opp r := by
  have hp' := p.absOpp_valid hp s
  rw [ambientWord_cum_opp hp' k s hr]
  by_cases hreq : p.required s.opp
  · rw [Profile.actual_cum_required hp' k hreq hr, Profile.absOpp_wall_opp,
      Wall.val_change_eq (hp.1 s.opp) hr]
    linarith [abs_nonneg ((p.wall s.opp).val r), hk.1]
  · rw [Profile.actual_cum_free k hreq hr]
    have hne : (p.absOpp s).one ≠ none := by
      intro hnone; exact hreq (Or.inl hnone)
    have hr_gt : -2 < p.r := hp.2 hne
    unfold avoid; linarith

theorem Wall.change_abs_change_abs {u : Wall} (hu : u.valid) :
    (u.change abs).change (fun x => avoid k + |x|) = u.change (fun x => avoid k + |x|) := by
  unfold Wall.change
  congr 1
  · simp [abs_abs]
  · rw [List.map_map]
    refine List.map_congr_left fun m hm => ?_
    obtain ⟨i, hi⟩ : ∃ i : u.Idx, u.steps.get i = m := by
      rw [List.mem_iff_get] at hm; exact hm
    have hpos : 0 ≤ m.1 := (hi ▸ hu.2 i).le
    have hv : (u.change abs).val m.1 = |u.val m.1| := Wall.val_change_eq hu hpos
    have hp : (u.change abs).prior m.1 = |u.prior m.1| := by
      have h1 := wall_val_sub_prior_at_pos (Wall.valid_change hu abs) ⟨i.1, by simpa [Wall.change] using i.2⟩
      have hpos_eq : (u.change abs).pos ⟨i.1, by simpa [Wall.change] using i.2⟩ = m.1 := by
        simpa [Wall.change, Wall.pos, List.get_eq_getElem] using congrArg Prod.fst hi
      have hdiff_eq : (u.change abs).diff ⟨i.1, by simpa [Wall.change] using i.2⟩ =
          |u.val m.1| - |u.prior m.1| := by
        simpa [Wall.change, Wall.diff, List.get_eq_getElem, hi]
      rw [hpos_eq, hv, hdiff_eq] at h1
      linarith
    simp only [Function.comp_apply, hv, hp, abs_abs]

theorem Profile.absOpp_protectedWord {p : Profile} (hp : p.valid) (k : ℝ) (s : Side) :
    (p.absOpp s).protectedWord k = p.protectedWord k := by
  unfold Profile.protectedWord Profile.wordFor Profile.wallWeights
  congr 1
  · by_cases hL : Side.left = s.opp
    · rw [← hL]; simp only [Profile.absOpp, ↓reduceIte, hL]
      split_ifs
      · congr 1; exact Wall.change_abs_change_abs (hp.1 .left)
      · rfl
    · simp [Profile.absOpp, hL]
  · by_cases hR : Side.right = s.opp
    · rw [← hR]; simp only [Profile.absOpp, ↓reduceIte, hR]
      split_ifs
      · congr 1; exact Wall.change_abs_change_abs (hp.1 .right)
      · rfl
    · simp [Profile.absOpp, hR]

theorem Profile.absOpp_reference {p : Profile} (hp : p.valid) (k : ℝ) (s : Side) :
    (p.absOpp s).reference k = p.reference k := by
  unfold Profile.reference; rw [p.absOpp_protectedWord hp k s]

theorem Profile.absOpp_factor_side (p : Profile) (k : ℝ) (s : Side) (c : Curve) :
    (p.absOpp s).factor k s c = p.factor k s c := by
  unfold Profile.factor; simp [Profile.absOpp_wall_side, Profile.absOpp_required]

theorem Profile.absOpp_factor_opp {p : Profile} (hp : p.valid) (k : ℝ) (s : Side) (c : Curve) :
    (p.absOpp s).factor k s.opp c = 1 := by
  unfold Profile.factor
  split_ifs with hreq
  · have hpd : ∀ i : ((p.absOpp s).wall s.opp).Idx,
        ((p.absOpp s).wall s.opp).protectedDiff i = ((p.absOpp s).wall s.opp).diff i := fun i => by
      have hu' : ((p.absOpp s).wall s.opp).valid := (p.absOpp_valid hp s).1 s.opp
      have hpos : 0 ≤ ((p.absOpp s).wall s.opp).pos i := (hu'.2 i).le
      have hval_nn : 0 ≤ ((p.absOpp s).wall s.opp).val (((p.absOpp s).wall s.opp).pos i) := by
        rw [Profile.absOpp_wall_opp, Wall.val_change_eq (hp.1 s.opp) hpos]; exact abs_nonneg _
      have hpr_nn : 0 ≤ ((p.absOpp s).wall s.opp).prior (((p.absOpp s).wall s.opp).pos i) := by
        have h1 := wall_val_sub_prior_at_pos hu' i
        have hd_eq : ((p.absOpp s).wall s.opp).diff i =
            |(p.wall s.opp).val ((p.wall s.opp).pos ⟨i.1, by simpa [Profile.absOpp, Wall.change] using i.2⟩)| -
            |(p.wall s.opp).prior ((p.wall s.opp).pos ⟨i.1, by simpa [Profile.absOpp, Wall.change] using i.2⟩)| := by
          simp [Profile.absOpp, Wall.change, Wall.diff, Wall.pos, List.get_eq_getElem]
        have hv_eq : ((p.absOpp s).wall s.opp).val (((p.absOpp s).wall s.opp).pos i) =
            |(p.wall s.opp).val ((p.wall s.opp).pos ⟨i.1, by simpa [Profile.absOpp, Wall.change] using i.2⟩)| := by
          rw [Profile.absOpp_wall_opp, Wall.val_change_eq (hp.1 s.opp) hpos]
          simp [Wall.change, Wall.pos, List.get_eq_getElem]
        linarith [abs_nonneg ((p.wall s.opp).prior ((p.wall s.opp).pos ⟨i.1, by simpa [Profile.absOpp, Wall.change] using i.2⟩))]
      unfold Wall.protectedDiff
      rw [abs_of_nonneg hval_nn, abs_of_nonneg hpr_nn, wall_val_sub_prior_at_pos hu' i]
    have h1 : (∏ i : ((p.absOpp s).wall s.opp).Idx,
        sideD c (s.opp.sign * ((p.absOpp s).wall s.opp).pos i) ^
          (hExponent k (((p.absOpp s).wall s.opp).diff i) -
            hExponent k (((p.absOpp s).wall s.opp).protectedDiff i))) = 1 :=
      Finset.prod_eq_one fun i _ => by rw [hpd i, sub_self, Real.rpow_zero]
    have h2 : (∏ i : ((p.absOpp s).wall s.opp).Idx, ∏ j : ((p.absOpp s).wall s.opp).Idx,
        if i < j then
          (1 - sideRatio c (s.opp.sign * ((p.absOpp s).wall s.opp).pos i)
              (s.opp.sign * ((p.absOpp s).wall s.opp).pos j)) ^
            ((((p.absOpp s).wall s.opp).diff i * ((p.absOpp s).wall s.opp).diff j -
              ((p.absOpp s).wall s.opp).protectedDiff i * ((p.absOpp s).wall s.opp).protectedDiff j) / (2 * k))
        else 1) = 1 :=
      Finset.prod_eq_one fun i _ => Finset.prod_eq_one fun j _ => by
        split_ifs
        · rw [hpd i, hpd j, sub_self, zero_div, Real.rpow_zero]
        · rfl
    rw [h1, h2, mul_one]
  · rfl

theorem Profile.density_eq_absOpp_mul_factor_opp {p : Profile} (hp : p.valid) (k : ℝ) (s : Side) (c : Curve) :
    p.density k c = (p.absOpp s).density k c * p.factor k s.opp c := by
  unfold Profile.density
  cases s with
  | left =>
    have h1 := p.absOpp_factor_side k .left c
    have h2 := p.absOpp_factor_opp hp k .left c
    simp only [Side.opp] at h2 ⊢
    rw [h1, h2, mul_one]
  | right =>
    have h1 := p.absOpp_factor_side k .right c
    have h2 := p.absOpp_factor_opp hp k .right c
    simp only [Side.opp] at h2 ⊢
    rw [h1, h2, one_mul, mul_comm]

theorem Profile.absOpp_afterUp {p : Profile} {s : Side} {U : Curve} {qU : Pocket} {u_rem : Wall}
    (hp : p.valid) (hqU : qU.ofChord U) (hqU_side : qU.side = s.opp)
    (hqU_base : qU.base = s.opp.physicalRay) (hqU0 : qU.entry = pt 0) (hqU1 : qU.exit = pole) :
    (p.absOpp s).afterUp s qU u_rem = (p.afterUp s qU u_rem).absOpp s := by
  unfold Profile.afterUp Profile.absOpp
  congr 1
  funext d
  by_cases hds : d = s
  · have hne : d ≠ s.opp := by rw [hds]; cases s <;> decide
    simp [hds, hne]
  · have hdo : d = s.opp := by cases s <;> cases d <;> simp_all [Side.opp]
    subst hdo
    simp only [hds, ↓reduceIte]
    -- `((p.wall s.opp).change abs).inSide qU = ((p.wall s.opp).inSide qU).change abs`!
    unfold Wall.inSide Wall.change
    congr 1
    rw [List.map_map, List.map_map]
    refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
    simp only [List.getElem_map, Function.comp_apply]
    have hi : i < (p.wall s.opp).steps.length := by simpa using hi1
    let idx : (p.wall s.opp).Idx := ⟨i, hi⟩
    have hpos_i : (p.wall s.opp).pos idx = (p.wall s.opp).steps[i].1 := by simp [Wall.pos, idx]
    have hpd := Wall.protectedDiff_inSide (hp.1 s.opp) hqU hqU_side hqU_base hqU0 hqU1
      ⟨i, by simpa [Wall.inSide] using hi⟩
    unfold Wall.protectedDiff at hpd
    have hpos_in : ((p.wall s.opp).inSide qU).pos ⟨i, by simpa [Wall.inSide] using hi⟩ =
        |qU.realInv (qU.side.sign * (p.wall s.opp).steps[i].1)| := by
      simp [Wall.inSide, Wall.pos, List.get_eq_getElem]
    rw [hpos_in, hpos_i] at hpd
    exact Prod.ext rfl hpd.symm

/-! ### 4. Borel measurability of `Profile.factor k s'` on `isMiddle` and `ordinaryLaw` reweighting -/

/-- Rational-`sSup` Borel proxy for `|(incident c s'.sign).realInv (s'.sign * r)|`. -/
def realInvRatProxy (s' : Side) (r : ℝ) (c : Curve) : ℝ :=
  sSup {q : ℝ | ∃ n : ℚ, (n : ℝ) = q ∧ 0 < (n : ℝ) ∧ wallRealCoord s' (n : ℝ) c ≤ r}

theorem measurable_realInvRatProxy (s' : Side) (r : ℝ) : Measurable (realInvRatProxy s' r) := by
  have heq : realInvRatProxy s' r =
      fun c => ((inSideCode s' (⟨0, [(r, 0)]⟩, c)).steps.getD 0 (0, 0)).1 := by
    funext c; rfl
  rw [heq]
  exact measurable_fst.comp ((N42_1ListCode.measurable_getD (0, 0) 0).comp
    (measurable_wall_steps.comp ((measurable_inSideCode s').comp (measurable_const.prodMk measurable_id))))

/-- Jointly Borel proxy for `sideD c (s'.sign * r)` via difference quotients of `realInvRatProxy`. -/
def sideDProxy (s' : Side) (r : ℝ) (c : Curve) : ℝ :=
  limUnder atTop fun n : ℕ =>
    |r * (realInvRatProxy s' (r + 1 / ((n : ℝ) + 1)) c - realInvRatProxy s' r c) /
      ((1 / ((n : ℝ) + 1)) * realInvRatProxy s' r c)|

theorem measurable_sideDProxy (s' : Side) (r : ℝ) : Measurable (sideDProxy s' r) := by
  have hfn : ∀ n : ℕ, Measurable (fun c : Curve =>
      |r * (realInvRatProxy s' (r + 1 / ((n : ℝ) + 1)) c - realInvRatProxy s' r c) /
        ((1 / ((n : ℝ) + 1)) * realInvRatProxy s' r c)|) := fun n =>
    ((measurable_const.mul ((measurable_realInvRatProxy s' _).sub
      (measurable_realInvRatProxy s' _))).div
      (measurable_const.mul (measurable_realInvRatProxy s' _))).abs
  exact measurable_limUnder hfn

theorem sideDProxy_eq {s' : Side} {r : ℝ} {c : Curve} (hr : 0 < r)
    (hcs : c.Simple) (hch : halfChord c) (hcfree : Disjoint c.realTrace s'.ray) :
    sideDProxy s' r c = sideD c (s'.sign * r) := by
  set q := incident c s'.sign
  obtain ⟨-, hq, hq_side, -, -, hq0, hq1, hq_base, -⟩ := incident_side_of_free hcs hch hcfree
  have hx : s'.sign * r ∈ s'.ray := by
    show 0 < s'.sign * (s'.sign * r); rw [← mul_assoc, N4_5G.sign_sq, one_mul]; exact hr
  obtain ⟨dq, -, hdq⟩ := N6_6.realInv_hasDerivAt hq (by rw [hq_base]; exact ⟨_, hx, rfl⟩)
  have hq_props := atReal_realInv_props hq hq_side hq_base hq0 hq1
  have hri_eq : ∀ t : ℝ, 0 < t → realInvRatProxy s' t c = s'.sign * q.realInv (s'.sign * t) := fun t ht => by
    rw [realInvRatProxy_eq ht hcs hch hcfree]
    have ht_ray : s'.sign * t ∈ s'.ray := by
      show 0 < s'.sign * (s'.sign * t); rw [← mul_assoc, N4_5G.sign_sq, one_mul]; exact ht
    have hmem := (hq_props.2.2.1 _ ht_ray).1
    cases s' with
    | right =>
      have hpos : 0 < q.realInv (1 * t) := by simpa [Side.ray, Side.sign] using hmem
      simp [Side.sign, abs_of_pos hpos]
    | left =>
      have hneg : q.realInv ((-1) * t) < 0 := by
        have : 0 < (-1 : ℝ) * q.realInv ((-1) * t) := hmem; linarith
      simp [Side.sign, abs_of_neg hneg]
  have hdiff : HasDerivAt (fun t : ℝ => realInvRatProxy s' t c) dq r := by
    have h1 : HasDerivAt (fun t : ℝ => s'.sign * q.realInv (s'.sign * t)) (s'.sign * (dq * s'.sign)) r := by
      have hmul : HasDerivAt (fun t : ℝ => s'.sign * t) s'.sign r := by
        simpa using (hasDerivAt_id r).const_mul s'.sign
      exact (hdq.comp r hmul).const_mul s'.sign
    have hcoef : s'.sign * (dq * s'.sign) = dq := by
      rw [mul_comm dq s'.sign, ← mul_assoc, N4_5G.sign_sq, one_mul]
    rw [hcoef] at h1
    exact h1.congr_of_eventuallyEq (Filter.eventually_of_mem (Ioi_mem_nhds hr) hri_eq)
  have hslope : Tendsto (fun n : ℕ =>
      (realInvRatProxy s' (r + 1 / ((n : ℝ) + 1)) c - realInvRatProxy s' r c) / (1 / ((n : ℝ) + 1)))
      atTop (𝓝 dq) := by
    have ht0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        tendsto_one_div_add_atTop_nhds_zero_nat
        (Filter.Eventually.of_forall fun n => by positivity)
    have hs := hdiff.tendsto_slope_zero.comp ht0
    simpa [Function.comp_apply, slope_def_field] using hs
  have hval_r : realInvRatProxy s' r c = s'.sign * q.realInv (s'.sign * r) := hri_eq r hr
  have hq_ne : q.realInv (s'.sign * r) ≠ 0 := by
    have hm := (hq_props.2.2.1 _ hx).1; intro h0; rw [h0] at hm; simp [Side.ray] at hm
  have hrp_ne : realInvRatProxy s' r c ≠ 0 := by
    rw [hval_r]; exact mul_ne_zero (by cases s' <;> simp [Side.sign]) hq_ne
  have htend : Tendsto (fun n : ℕ =>
      |r * (realInvRatProxy s' (r + 1 / ((n : ℝ) + 1)) c - realInvRatProxy s' r c) /
        ((1 / ((n : ℝ) + 1)) * realInvRatProxy s' r c)|)
      atTop (𝓝 |r * dq / realInvRatProxy s' r c|) := by
    have heq : (fun n : ℕ =>
        |r * (realInvRatProxy s' (r + 1 / ((n : ℝ) + 1)) c - realInvRatProxy s' r c) /
          ((1 / ((n : ℝ) + 1)) * realInvRatProxy s' r c)|) =
        fun n => |(r / realInvRatProxy s' r c) *
          ((realInvRatProxy s' (r + 1 / ((n : ℝ) + 1)) c - realInvRatProxy s' r c) / (1 / ((n : ℝ) + 1)))| := by
      funext n; congr 1; ring
    rw [heq]
    have hlim : Tendsto (fun n : ℕ => |(r / realInvRatProxy s' r c) *
        ((realInvRatProxy s' (r + 1 / ((n : ℝ) + 1)) c - realInvRatProxy s' r c) / (1 / ((n : ℝ) + 1)))|)
        atTop (𝓝 |(r / realInvRatProxy s' r c) * dq|) :=
      (continuous_abs.tendsto _).comp (tendsto_const_nhds.mul hslope)
    simpa [div_mul_eq_mul_div] using hlim
  rw [sideDProxy, htend.limUnder_eq, (sideD_eq_of_free hcs hch hcfree hx).2, hdq.deriv, hval_r]
  have habs_s : |s'.sign| = 1 := by cases s' <;> simp [Side.sign]
  rw [abs_div, abs_mul, abs_div, abs_mul, abs_mul, habs_s, one_mul, mul_comm |r| |dq|, mul_comm |r| |dq|]
  simp only [abs_mul, habs_s, one_mul]

/-- Jointly Borel proxy agreeing with `p.factor k s' c` for every simple `halfChord` `c` avoiding `s'.ray`. -/
def factorProxy (p : Profile) (k : ℝ) (s' : Side) (c : Curve) : ℝ :=
  let u := p.wall s'
  if p.required s' then
    (∏ i : u.Idx, sideDProxy s' (u.pos i) c ^ (hExponent k (u.diff i) - hExponent k (u.protectedDiff i))) *
    ∏ i : u.Idx, ∏ j : u.Idx, if i < j then
      (1 - realInvRatProxy s' (u.pos i) c / realInvRatProxy s' (u.pos j) c) ^
        ((u.diff i * u.diff j - u.protectedDiff i * u.protectedDiff j) / (2 * k))
      else 1
  else 1

theorem measurable_factorProxy (p : Profile) (k : ℝ) (s' : Side) :
    Measurable (factorProxy p k s') := by
  unfold factorProxy
  split_ifs
  · refine Measurable.mul
      (Finset.measurable_prod _ fun i _ => (measurable_sideDProxy s' _).pow_const _)
      (Finset.measurable_prod _ fun i _ => Finset.measurable_prod _ fun j _ => ?_)
    split_ifs
    · exact (measurable_const.sub ((measurable_realInvRatProxy s' _).div
        (measurable_realInvRatProxy s' _))).pow_const _
    · exact measurable_const
  · exact measurable_const

theorem factorProxy_eq {p : Profile} {k : ℝ} {s' : Side} {c : Curve} (hp : p.valid)
    (hcs : c.Simple) (hch : halfChord c) (hcfree : Disjoint c.realTrace s'.ray) :
    factorProxy p k s' c = p.factor k s' c := by
  unfold factorProxy Profile.factor
  split_ifs with hreq
  · congr 1
    · refine Finset.prod_congr rfl fun i _ => ?_
      rw [sideDProxy_eq ((hp.1 s').2 i) hcs hch hcfree]
    · refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
      split_ifs
      · have hpi := (hp.1 s').2 i
        have hpj := (hp.1 s').2 j
        have hxi : s'.sign * (p.wall s').pos i ∈ s'.ray := by
          show 0 < s'.sign * (s'.sign * (p.wall s').pos i)
          rw [← mul_assoc, N4_5G.sign_sq, one_mul]; exact hpi
        have hxj : s'.sign * (p.wall s').pos j ∈ s'.ray := by
          show 0 < s'.sign * (s'.sign * (p.wall s').pos j)
          rw [← mul_assoc, N4_5G.sign_sq, one_mul]; exact hpj
        rw [sideRatio_eq_of_free hcs hch hcfree hxi hxj,
          realInvRatProxy_eq hpi hcs hch hcfree, realInvRatProxy_eq hpj hcs hch hcfree, abs_div]
      · rfl
  · rfl

/-- Exact reweighting identity from `N7_2At k`:
`p.ordinaryLaw k = normalize (weight ((p.absOpp s).ordinaryLaw k) (p.factor k s.opp))`! -/
theorem ordinaryLaw_eq_normalize_weight_opp {k : ℝ} {p : Profile} {s : Side}
    (hk : ordinary k) (hp : p.valid) (he : p.endsOK) (h72 : N7_2At k) :
    p.ordinaryLaw k = normalize (weight ((p.absOpp s).ordinaryLaw k) (p.factor k s.opp)) ∧
    (∀ᵐ c ∂(p.absOpp s).ordinaryLaw k, 0 < p.factor k s.opp c) ∧
    0 < weight ((p.absOpp s).ordinaryLaw k) (p.factor k s.opp) univ ∧
    weight ((p.absOpp s).ordinaryLaw k) (p.factor k s.opp) univ < ⊤ := by
  have hp' := p.absOpp_valid hp s
  have he' := p.absOpp_endsOK hp he s
  obtain ⟨-, href_p, hw_pos_p, -, hend_p⟩ := h72 p hp
  obtain ⟨hw_lt_p, hm_pos_p, a_p, ha_p, hprop_p⟩ := hend_p he
  obtain ⟨-, href_p', hw_pos_p', -, hend_p'⟩ := h72 (p.absOpp s) hp'
  obtain ⟨hw_lt_p', hm_pos_p', a_p', ha_p', hprop_p'⟩ := hend_p' he'
  have hQ_p : p.ordinaryLaw k = normalize (p.weighted k) := by
    unfold Profile.ordinaryLaw normalize
    rw [← hprop_p, Measure.smul_apply, smul_eq_mul, ENNReal.mul_inv (Or.inl (by positivity))
      (Or.inl ENNReal.coe_ne_top), smul_smul, mul_assoc, mul_comm ((a_p : ℝ≥0∞)⁻¹), ← mul_assoc,
      ENNReal.mul_inv_cancel (by positivity) ENNReal.coe_ne_top, one_mul]
  have hQ_p' : (p.absOpp s).ordinaryLaw k = normalize ((p.absOpp s).weighted k) := by
    unfold Profile.ordinaryLaw normalize
    rw [← hprop_p', Measure.smul_apply, smul_eq_mul, ENNReal.mul_inv (Or.inl (by positivity))
      (Or.inl ENNReal.coe_ne_top), smul_smul, mul_assoc, mul_comm ((a_p' : ℝ≥0∞)⁻¹), ← mul_assoc,
      ENNReal.mul_inv_cancel (by positivity) ENNReal.coe_ne_top, one_mul]
  have hf_ae_m : AEMeasurable (fun c => ENNReal.ofReal (p.factor k s.opp c)) ((p.absOpp s).reference k) := by
    refine (ENNReal.measurable_ofReal.comp (measurable_factorProxy p k s.opp)).aemeasurable.congr ?_
    filter_upwards [href_p'] with c ⟨hmid, -⟩
    by_cases hreq : p.required s.opp
    · have hfree : Disjoint c.realTrace s.opp.ray :=
        disjoint_left.2 fun x hx hxr => disjoint_left.1 (hmid.2.2.2 s.opp hreq) hx ⟨x, hxr, rfl⟩
      rw [factorProxy_eq hp hmid.2.1 hmid.1 hfree]
    · simp [factorProxy, Profile.factor, hreq]
  have hdens'_ae_m : AEMeasurable (fun c => ENNReal.ofReal ((p.absOpp s).density k c)) ((p.absOpp s).reference k) := by
    refine (ENNReal.measurable_ofReal.comp
      ((measurable_factorProxy (p.absOpp s) k .left).mul (measurable_factorProxy (p.absOpp s) k .right))).aemeasurable.congr ?_
    filter_upwards [href_p'] with c ⟨hmid, -⟩
    have hL : factorProxy (p.absOpp s) k .left c = (p.absOpp s).factor k .left c := by
      by_cases hreq : (p.absOpp s).required .left
      · exact factorProxy_eq hp' hmid.2.1 hmid.1
          (disjoint_left.2 fun x hx hxr => disjoint_left.1 (hmid.2.2.2 .left hreq) hx ⟨x, hxr, rfl⟩)
      · simp [factorProxy, Profile.factor, hreq]
    have hR : factorProxy (p.absOpp s) k .right c = (p.absOpp s).factor k .right c := by
      by_cases hreq : (p.absOpp s).required .right
      · exact factorProxy_eq hp' hmid.2.1 hmid.1
          (disjoint_left.2 fun x hx hxr => disjoint_left.1 (hmid.2.2.2 .right hreq) hx ⟨x, hxr, rfl⟩)
      · simp [factorProxy, Profile.factor, hreq]
    rw [hL, hR]; rfl
  have hfac_pos_ref : ∀ᵐ c ∂(p.absOpp s).reference k, 0 < p.factor k s.opp c := by
    have href_p'' : ∀ᵐ c ∂(p.absOpp s).reference k, p.isMiddle c ∧ 0 < p.density k c := by
      rwa [p.absOpp_reference hp k s]
    filter_upwards [href_p', href_p''] with c ⟨-, hd'⟩ ⟨-, hd⟩
    rw [p.density_eq_absOpp_mul_factor_opp hp k s c] at hd
    exact pos_of_mul_pos_right hd hd'.le
  have hfac_pos_ord : ∀ᵐ c ∂(p.absOpp s).ordinaryLaw k, 0 < p.factor k s.opp c := by
    rw [hQ_p']
    have hac : normalize ((p.absOpp s).weighted k) ≪ (p.absOpp s).reference k :=
      (withDensity_absolutelyContinuous _ _).smul _
    exact hac hfac_pos_ref
  -- Express `p.weighted k` as `weight ((p.absOpp s).weighted k) (p.factor k s.opp)`!
  have hw_eq : p.weighted k = weight ((p.absOpp s).weighted k) (p.factor k s.opp) := by
    unfold Profile.weighted weight
    rw [← p.absOpp_reference hp k s, withDensity_mul₀ hdens'_ae_m hf_ae_m]
    refine withDensity_congr_ae ?_
    filter_upwards [href_p', hfac_pos_ref] with c ⟨-, hd'⟩ hfp
    rw [p.density_eq_absOpp_mul_factor_opp hp k s c, ENNReal.ofReal_mul hd'.le]
  set Z' := (p.absOpp s).weighted k univ
  have hZ'_pos : 0 < Z' := hw_pos_p'
  have hZ'_lt : Z' < ⊤ := hw_lt_p'
  have hwt_ord : weight ((p.absOpp s).ordinaryLaw k) (p.factor k s.opp) = Z'⁻¹ • p.weighted k := by
    rw [hQ_p', hw_eq]
    unfold normalize weight
    rw [withDensity_smul]
  have hwt_pos : 0 < weight ((p.absOpp s).ordinaryLaw k) (p.factor k s.opp) univ := by
    rw [hwt_ord, Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_pos (ENNReal.inv_ne_zero.2 hZ'_lt.ne) hw_pos_p.ne'
  have hwt_lt : weight ((p.absOpp s).ordinaryLaw k) (p.factor k s.opp) univ < ⊤ := by
    rw [hwt_ord, Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.2 hZ'_pos) hw_lt_p
  have hnorm_eq : p.ordinaryLaw k = normalize (weight ((p.absOpp s).ordinaryLaw k) (p.factor k s.opp)) := by
    rw [hQ_p, hwt_ord]
    unfold normalize
    rw [Measure.smul_apply, smul_eq_mul,
      ENNReal.mul_inv (Or.inl (ENNReal.inv_ne_zero.2 hZ'_lt.ne)) (Or.inl (ENNReal.inv_lt_top.2 hZ'_pos).ne),
      smul_smul, mul_assoc, mul_comm (Z'⁻¹)⁻¹, ← mul_assoc,
      ENNReal.mul_inv_cancel (ENNReal.inv_ne_zero.2 hZ'_lt.ne) (ENNReal.inv_lt_top.2 hZ'_pos).ne, one_mul]
  exact ⟨hnorm_eq, hfac_pos_ord, hwt_pos, hwt_lt⟩

/-! ### 5. Exact reduction of `UpExchangeAt k` to opposite-side repelling profiles -/

/-- Restricted version of `UpExchangeAt k` for profiles `p` whose opposite side is strictly
repelling for the ambient shifted field (`∀ r ≥ 0, avoid k < (ambientWord p k s).cum s.opp r`). -/
def UpExchangeOppPosAt (k : ℝ) : Prop :=
  ∀ (p : Profile) (s : Side), p.valid → p.endsOK → p.required s →
    (∀ r : ℝ, 0 ≤ r → avoid k < (ambientWord p k s).cum s.opp r) →
    let u_rem := physRemaining s (p.wall s)
    ∀ (J_up : Measure (Curve × Curve)), IsProbabilityMeasure J_up →
      J_up.map Prod.fst = p.ordinaryLaw k →
      Given J_up Prod.fst Prod.snd (fun M => (bufferedWalks k s (p.wall s) M).map Prod.fst) →
      let qU := fun U : Curve => incident U s.opp.sign
      (∀ᵐ U ∂J_up.map Prod.snd,
        U.Simple ∧ halfChord U ∧ Disjoint U.realTrace s.opp.ray ∧
        (u_rem U).valid ∧ (∀ i, (u_rem U).diff i ≠ 0) ∧
        (∀ x : ℝ, 0 ≤ x → (u_rem U).val x ≤ 0) ∧
        physDescribes s (p.wall s) U (u_rem U) ∧
        (p.afterUp s (qU U) (u_rem U)).valid ∧ (p.afterUp s (qU U) (u_rem U)).endsOK) ∧
      Given J_up Prod.snd Prod.fst
        (fun U => inChart (qU U).chart ((p.afterUp s (qU U) (u_rem U)).ordinaryLaw k))

/-- **Exact Bayes reweighting reduction**: `UpExchangeOppPosAt k → UpExchangeAt k`!
Uses `N7_2At k` and `factor_opp_map_incident` to reduce arbitrary valid `endsOK` profiles `p`
to `p.absOpp s` (whose opposite side is strictly repelling for `ambientWord`). -/
theorem upExchange_of_oppPos {k : ℝ} (hk : ordinary k) (h72 : N7_2At k) (h73 : N7_3At k)
    (hOpp : UpExchangeOppPosAt k) : UpExchangeAt k := by
  intro p s hp he hs u_rem J_up hJ_up hJ_fst hJ_given qU
  set p' := p.absOpp s
  have hp' := p.absOpp_valid hp s
  have he' := p.absOpp_endsOK hp he s
  have hs' : p'.required s := hs
  have hrep' : ∀ r : ℝ, 0 ≤ r → avoid k < (ambientWord p' k s).cum s.opp r :=
    p.absOpp_ambient_cum_opp_gt_avoid hk hp
  -- Construct the joint law `J'` on `(M, U)` for `p'` using the Borel Markov kernel `upWalkCode`!
  let K : Kernel Curve Curve :=
    { toFun := fun M => upWalkCode k hk.1 s (p.wall s, M)
      measurable' := (measurable_upWalkCode k hk.1 s).comp (measurable_const.prodMk measurable_id) }
  haveI : IsMarkovKernel K := ⟨fun M => isProbabilityMeasure_upWalkCode k hk.1 s (p.wall s, M)⟩
  haveI : IsProbabilityMeasure (p'.ordinaryLaw k) := (ordinaryLaw_of_n7_2 he' (h72 p' hp')).2.2.1
  haveI : IsProbabilityMeasure (p.ordinaryLaw k) := (ordinaryLaw_of_n7_2 he (h72 p hp)).2.2.1
  set J' : Measure (Curve × Curve) := (p'.ordinaryLaw k) ⊗ₘ K
  have hJ'_fst : J'.map Prod.fst = p'.ordinaryLaw k := Measure.map_fst_compProd
  have hJ'_given : Given J' Prod.fst Prod.snd (fun M => (bufferedWalks k s (p'.wall s) M).map Prod.fst) := by
    have h1 := given_compProd (p'.ordinaryLaw k) K
    refine N20_0.given_kernel_congr h1 ?_
    rw [hJ'_fst]
    filter_upwards [(ordinaryLaw_of_n7_2 he' (h72 p' hp')).2.2.2.1] with M hmid
    have hfree : Disjoint M.realTrace s.ray :=
      disjoint_left.2 fun x hx hxr => disjoint_left.1 (hmid.2.2.2 s hs') hx ⟨x, hxr, rfl⟩
    rw [Profile.absOpp_wall_side]
    exact upWalkCode_eq hk (hp.1 s) h73 hmid.2.1 hmid.1 hfree
  obtain ⟨hU'_ae, hG'_rev⟩ := hOpp p' s hp' he' hs' hrep' J' inferInstance hJ'_fst hJ'_given
  -- Reweight `J'` by `M ↦ factorProxy p k s.opp M`!
  let w : Curve → ℝ≥0∞ := fun M => ENNReal.ofReal (factorProxy p k s.opp M)
  have hwm : Measurable w := ENNReal.measurable_ofReal.comp (measurable_factorProxy p k s.opp)
  obtain ⟨hord_rw, hfac_pos', hwt_pos', hwt_lt'⟩ := ordinaryLaw_eq_normalize_weight_opp hk hp he h72
  have hw_ae_eq : ∀ᵐ M ∂p'.ordinaryLaw k, w M = ENNReal.ofReal (p.factor k s.opp M) := by
    filter_upwards [(ordinaryLaw_of_n7_2 he' (h72 p' hp')).2.2.2.1] with M hmid
    by_cases hreq : p.required s.opp
    · have hfree : Disjoint M.realTrace s.opp.ray :=
        disjoint_left.2 fun x hx hxr => disjoint_left.1 (hmid.2.2.2 s.opp hreq) hx ⟨x, hxr, rfl⟩
      rw [show w M = ENNReal.ofReal (factorProxy p k s.opp M) from rfl,
        factorProxy_eq hp hmid.2.1 hmid.1 hfree]
    · simp [w, factorProxy, Profile.factor, hreq]
  -- `J_up = normalize (J'.withDensity (w ∘ Prod.fst))`!
  set Jw : Measure (Curve × Curve) := J'.withDensity (w ∘ Prod.fst)
  have hJw_fst : Jw.map Prod.fst = weight (p'.ordinaryLaw k) (p.factor k s.opp) := by
    ext A hA
    rw [Measure.map_apply measurable_fst hA, withDensity_apply _ (measurable_fst hA),
      ← lintegral_indicator (measurable_fst hA), Measure.lintegral_compProd
        ((hwm.comp measurable_fst).indicator (measurable_fst hA)),
      weight, withDensity_apply _ hA, ← lintegral_indicator hA]
    refine lintegral_congr_ae ?_
    filter_upwards [hw_ae_eq] with M hM
    by_cases hMA : M ∈ A
    · simp only [Set.indicator, mem_preimage, hMA, ↓reduceIte, Function.comp_apply, lintegral_const,
        measure_univ, mul_one, hM]
    · simp only [Set.indicator, mem_preimage, hMA, ↓reduceIte, lintegral_zero]
  have hJw_univ : Jw univ = weight (p'.ordinaryLaw k) (p.factor k s.opp) univ := by
    rw [← hJw_fst, Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ]
  have hJw_pos : 0 < Jw univ := hJw_univ ▸ hwt_pos'
  have hJw_lt : Jw univ < ⊤ := hJw_univ ▸ hwt_lt'
  have hJ_eq : J_up = normalize Jw := by
    have hK_eq_p : ∀ᵐ M ∂p.ordinaryLaw k, K M = (bufferedWalks k s (p.wall s) M).map Prod.fst := by
      filter_upwards [(ordinaryLaw_of_n7_2 he (h72 p hp)).2.2.2.1] with M hmid
      have hfree : Disjoint M.realTrace s.ray :=
        disjoint_left.2 fun x hx hxr => disjoint_left.1 (hmid.2.2.2 s hs) hx ⟨x, hxr, rfl⟩
      exact upWalkCode_eq hk (hp.1 s) h73 hmid.2.1 hmid.1 hfree
    have hJ_comp : J_up = (p.ordinaryLaw k) ⊗ₘ K := by
      have hG_K := N20_0.given_kernel_congr hJ_given (hJ_fst.symm ▸ hK_eq_p.symm)
      refine Measure.ext_prod fun A B hA hB => ?_
      rw [Measure.compProd_apply_prod hA hB]
      have h1 := hG_K.2.2.2.2 A B hA hB
      rw [hJ_fst] at h1
      simpa [Set.prod_eq] using h1
    have hnorm_comp : normalize Jw = (p.ordinaryLaw k) ⊗ₘ K := by
      ext S hS
      rw [Measure.compProd_apply hS, hord_rw]
      unfold normalize
      rw [Measure.smul_apply, smul_eq_mul, withDensity_apply _ hS,
        ← lintegral_indicator hS, Measure.lintegral_compProd
          ((hwm.comp measurable_fst).indicator hS),
        hJw_univ, Measure.smul_apply, smul_eq_mul, weight,
        lintegral_smul_measure, smul_eq_mul,
        Measure.lintegral_withDensity_eq_lintegral_mul₀
          (hwm.aemeasurable.congr hw_ae_eq)
          (Kernel.measurable_coe K hS).aemeasurable]
      congr 1
      refine lintegral_congr_ae ?_
      filter_upwards [hw_ae_eq] with M hM
      rw [← hM]
      have hsec : ∫⁻ U, S.indicator (w ∘ Prod.fst) (M, U) ∂K M = w M * K M (Prod.mk M ⁻¹' S) := by
        have hind : (fun U => S.indicator (w ∘ Prod.fst) (M, U)) = (Prod.mk M ⁻¹' S).indicator (fun _ => w M) := by
          funext U; by_cases h : (M, U) ∈ S <;> simp [Set.indicator, h]
        rw [hind, lintegral_indicator (measurable_prodMk_left hS), setLIntegral_const]
      rw [hsec]
    rw [hJ_comp, hnorm_comp]
  -- Absolute continuity `J_up ≪ J'` immediately gives the a.e. regularity of `U` under `J_up`!
  have hac_J : J_up ≪ J' := by
    rw [hJ_eq]; exact (withDensity_absolutelyContinuous _ _).smul _
  have hac_U : J_up.map Prod.snd ≪ J'.map Prod.snd := hac_J.map measurable_snd
  have hU_ae_clean : ∀ᵐ U ∂J_up.map Prod.snd,
      U.Simple ∧ halfChord U ∧ Disjoint U.realTrace s.opp.ray ∧
      (u_rem U).valid ∧ (∀ i, (u_rem U).diff i ≠ 0) ∧
      (∀ x : ℝ, 0 ≤ x → (u_rem U).val x ≤ 0) ∧
      physDescribes s (p.wall s) U (u_rem U) ∧
      (p.afterUp s (qU U) (u_rem U)).valid ∧ (p.afterUp s (qU U) (u_rem U)).endsOK := by
    filter_upwards [hac_U hU'_ae] with U ⟨hUs, hUh, hUfree, huv, hud, hunp, hdesc, -, hp'1_e⟩
    obtain ⟨-, hqU, hqU_side, -, -, -, -, -, -⟩ := incident_side_of_free hUs hUh hUfree
    have hdesc' : physDescribes s (p.wall s) U (u_rem U) := by
      simpa [p', Profile.absOpp_wall_side] using hdesc
    have huv' : (u_rem U).valid := by simpa [p', Profile.absOpp_wall_side] using huv
    have hud' : ∀ i, (u_rem U).diff i ≠ 0 := by simpa [p', Profile.absOpp_wall_side] using hud
    have hunp' : ∀ x : ℝ, 0 ≤ x → (u_rem U).val x ≤ 0 := by
      simpa [p', Profile.absOpp_wall_side] using hunp
    have hp1_v : (p.afterUp s (qU U) (u_rem U)).valid :=
      Profile.afterUp_valid hp huv' hUs hUh hUfree hqU hqU_side
    have hp1_e : (p.afterUp s (qU U) (u_rem U)).endsOK := by
      intro d hd
      rw [Profile.afterUp_required_iff] at hd
      by_cases hds : d = s
      · rw [hds]
        have he_s := hp'1_e s ((Profile.afterUp_required_iff).2 hs')
        simpa [Profile.afterUp, p', Profile.absOpp_wall_side] using he_s
      · have hdo : d = s.opp := by cases s <;> cases d <;> simp_all [Side.opp]
        subst hdo
        have hwall : (p.afterUp s (qU U) (u_rem U)).wall s.opp = (p.wall s.opp).inSide (qU U) := by
          simp [Profile.afterUp, hds]
        rw [hwall]
        -- `inSide` preserves `bottom` and `top`!
        refine ⟨(he s.opp hd).1, ?_⟩
        unfold Wall.top Wall.inSide Wall.diff
        have hsum : (∑ i : Fin ((p.wall s.opp).steps.map fun m => (|(qU U).realInv ((qU U).side.sign * m.1)|, m.2)).length,
            (((p.wall s.opp).steps.map fun m => (|(qU U).realInv ((qU U).side.sign * m.1)|, m.2)).get i).2) =
            ∑ i : (p.wall s.opp).Idx, (p.wall s.opp).diff i := by
          refine Fintype.sum_equiv (finCongr (by simp)) _ _ fun i => ?_
          simp [Wall.diff, List.get_eq_getElem]
        rw [hsum]; exact (he s.opp hd).2
    exact ⟨hUs, hUh, hUfree, huv', hud', hunp', hdesc', hp1_v, hp1_e⟩
  refine ⟨hU_ae_clean, ?_⟩
  -- Step 2: Disintegrate `Jw = J'.withDensity (w ∘ Prod.fst)` along `Prod.snd` using `hG'_rev`!
  set μ_U : Curve → Measure Curve := fun U =>
    inChart (qU U).chart ((p'.afterUp s (qU U) (physRemaining s (p'.wall s) U)).ordinaryLaw k)
  set ν_U : Curve → Measure Curve := fun U =>
    inChart (qU U).chart ((p.afterUp s (qU U) (u_rem U)).ordinaryLaw k)
  -- For `J'.map Prod.snd`-a.e. `U`, `normalize ((μ_U U).withDensity w) = ν_U U` AND `0 < (μ_U U).withDensity w univ < ⊤`!
  have hfiber_rw : ∀ᵐ U ∂J'.map Prod.snd,
      (μ_U U).withDensity w univ =
        ENNReal.ofReal (oppFactorScale p k s U) *
          weight ((p'.afterUp s (qU U) (u_rem U)).ordinaryLaw k) ((p.afterUp s (qU U) (u_rem U)).factor k s.opp) univ ∧
      normalize ((μ_U U).withDensity w) = ν_U U ∧
      0 < (μ_U U).withDensity w univ ∧ (μ_U U).withDensity w univ < ⊤ := by
    filter_upwards [hU'_ae] with U ⟨hUs, hUh, hUfree, huv, -, -, -, hp'1_v, hp'1_e⟩
    obtain ⟨-, hqU, hqU_side, -, -, hqU0, hqU1, hqU_base, -⟩ :=
      incident_side_of_free hUs hUh hUfree
    have huv' : (u_rem U).valid := by simpa [p', Profile.absOpp_wall_side] using huv
    have hp1_v : (p.afterUp s (qU U) (u_rem U)).valid :=
      Profile.afterUp_valid hp huv' hUs hUh hUfree hqU hqU_side
    have hp1_e : (p.afterUp s (qU U) (u_rem U)).endsOK := by
      intro d hd; rw [Profile.afterUp_required_iff] at hd
      by_cases hds : d = s
      · rw [hds]; simpa [Profile.afterUp, p', Profile.absOpp_wall_side] using hp'1_e s ((Profile.afterUp_required_iff).2 hs')
      · have hdo : d = s.opp := by cases s <;> cases d <;> simp_all [Side.opp]
        subst hdo
        have hwall : (p.afterUp s (qU U) (u_rem U)).wall s.opp = (p.wall s.opp).inSide (qU U) := by
          simp [Profile.afterUp, hds]
        rw [hwall]; refine ⟨(he s.opp hd).1, ?_⟩
        unfold Wall.top Wall.inSide Wall.diff
        have hsum : (∑ i : Fin ((p.wall s.opp).steps.map fun m => (|(qU U).realInv ((qU U).side.sign * m.1)|, m.2)).length,
            (((p.wall s.opp).steps.map fun m => (|(qU U).realInv ((qU U).side.sign * m.1)|, m.2)).get i).2) =
            ∑ i : (p.wall s.opp).Idx, (p.wall s.opp).diff i :=
          Fintype.sum_equiv (finCongr (by simp)) _ _ fun i => by simp [Wall.diff, List.get_eq_getElem]
        rw [hsum]; exact (he s.opp hd).2
    have habs_after : p'.afterUp s (qU U) (u_rem U) = (p.afterUp s (qU U) (u_rem U)).absOpp s :=
      p.absOpp_afterUp hp hqU hqU_side hqU_base hqU0 hqU1
    have hrem_eq : physRemaining s (p'.wall s) U = u_rem U := by simp [p', Profile.absOpp_wall_side, u_rem]
    set p1 := p.afterUp s (qU U) (u_rem U)
    set p1' := p'.afterUp s (qU U) (u_rem U)
    obtain ⟨hord1_rw, -, hwt1_pos, hwt1_lt⟩ := ordinaryLaw_eq_normalize_weight_opp hk hp1_v hp1_e h72
    rw [← habs_after] at hord1_rw hwt1_pos hwt1_lt
    have hscale_pos : 0 < oppFactorScale p k s U := oppFactorScale_pos hp hUs hUh hUfree
    have hae_map : AEMeasurable (fun c : Curve => c.map (qU U).chart) (p1'.ordinaryLaw k) := by
      have hord_w := Profile.wordFor_ordered hp'1_v k id
      have h1 := N14_1.aemeasurable_map_chordal hk.1 hord_w hqU.2.2.2.2.1.1.1.2
      exact h1.mono_ac ((Measure.restrict_absolutelyContinuous).smul _)
    -- Compute `(μ_U U).withDensity w` by pulling back along `c ↦ c.map (qU U).chart`!
    have hwd_eq : (μ_U U).withDensity w =
        ENNReal.ofReal (oppFactorScale p k s U) •
          inChart (qU U).chart (weight (p1'.ordinaryLaw k) (p1.factor k s.opp)) := by
      have hμU_eq : μ_U U = inChart (qU U).chart (p1'.ordinaryLaw k) := by simp [μ_U, p1', hrem_eq]
      rw [hμU_eq]
      let g := hae_map.mk (fun c : Curve => c.map (qU U).chart)
      have hgm : Measurable g := hae_map.measurable_mk
      have hgae : (fun c : Curve => c.map (qU U).chart) =ᵐ[p1'.ordinaryLaw k] g := hae_map.ae_eq_mk
      have hmap1 : inChart (qU U).chart (p1'.ordinaryLaw k) = (p1'.ordinaryLaw k).map g :=
        Measure.map_congr hgae
      have hmap2 : inChart (qU U).chart (weight (p1'.ordinaryLaw k) (p1.factor k s.opp)) =
          (weight (p1'.ordinaryLaw k) (p1.factor k s.opp)).map g :=
        Measure.map_congr (withDensity_absolutelyContinuous _ _ hgae)
      rw [hmap1, hmap2]
      ext A hA
      rw [withDensity_apply _ hA, Measure.smul_apply, smul_eq_mul, Measure.map_apply hgm hA,
        setLIntegral_map hA hwm hgm, weight, withDensity_apply _ (hgm hA),
        ← lintegral_const_mul'' _ ((ENNReal.measurable_ofReal.comp
          (measurable_factorProxy p1 k s.opp)).aemeasurable.congr (by
            filter_upwards [(ordinaryLaw_of_n7_2 hp'1_e (h72 p1' hp'1_v)).2.2.2.1] with c hmid
            by_cases hreq : p1.required s.opp
            · exact congrArg ENNReal.ofReal (factorProxy_eq hp1_v hmid.2.1 hmid.1
                (disjoint_left.2 fun x hx hxr => disjoint_left.1 (hmid.2.2.2 s.opp hreq) hx ⟨x, hxr, rfl⟩))
            · simp [factorProxy, Profile.factor, hreq])).restrict]
      refine setLIntegral_congr_fun (hgm hA) ?_
      filter_upwards [(ordinaryLaw_of_n7_2 hp'1_e (h72 p1' hp'1_v)).2.2.2.1, hgae] with c hmid hcg _
      rw [← hcg]
      by_cases hreq : p.required s.opp
      · have hfree : Disjoint c.realTrace s.opp.ray :=
          disjoint_left.2 fun x hx hxr => disjoint_left.1 (hmid.2.2.2 s.opp ((Profile.afterUp_required_iff).2 hreq)) hx ⟨x, hxr, rfl⟩
        obtain ⟨hMs, hMh, hMfree, -, -⟩ := sideD_sideRatio_map_incident hUs hUh hUfree hmid.2.1 hmid.1 hfree
        have hfac_eq := factor_opp_map_incident (u_rem := u_rem U) hp hUs hUh hUfree hmid.2.1 hmid.1 hfree
        have hprox : factorProxy p k s.opp (c.map (qU U).chart) = p.factor k s.opp (c.map (qU U).chart) :=
          factorProxy_eq hp hMs hMh hMfree
        change ENNReal.ofReal (factorProxy p k s.opp (c.map (qU U).chart)) = _
        rw [hprox, hfac_eq, ENNReal.ofReal_mul hscale_pos.le]
      · have hreq1 : ¬ p1.required s.opp := fun h => hreq ((Profile.afterUp_required_iff).1 h)
        simp [w, factorProxy, Profile.factor, oppFactorScale, hreq, hreq1]
    have hZ_eq : (μ_U U).withDensity w univ =
        ENNReal.ofReal (oppFactorScale p k s U) *
          weight (p1'.ordinaryLaw k) (p1.factor k s.opp) univ := by
      rw [hwd_eq, Measure.smul_apply, smul_eq_mul, inChart,
        Measure.map_apply_of_aemeasurable
          (hae_map.mono_ac (withDensity_absolutelyContinuous _ _)) MeasurableSet.univ, preimage_univ]
    have hZ_pos : 0 < (μ_U U).withDensity w univ := by
      rw [hZ_eq]
      exact ENNReal.mul_pos (ENNReal.ofReal_pos.2 hscale_pos).ne' hwt1_pos.ne'
    have hZ_lt : (μ_U U).withDensity w univ < ⊤ := by
      rw [hZ_eq]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hwt1_lt
    have hnorm : normalize ((μ_U U).withDensity w) = ν_U U := by
      rw [hwd_eq, hZ_eq]
      unfold normalize
      rw [ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.2 hscale_pos).ne') (Or.inl ENNReal.ofReal_lt_top.ne),
        smul_smul, mul_assoc, mul_comm (ENNReal.ofReal (oppFactorScale p k s U))⁻¹, ← mul_assoc,
        ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.2 hscale_pos).ne' ENNReal.ofReal_lt_top.ne, one_mul]
      change _ = inChart (qU U).chart (p1.ordinaryLaw k)
      rw [hord1_rw]
      unfold normalize inChart
      rw [Measure.map_smul]
    exact ⟨hZ_eq, hnorm, hZ_pos, hZ_lt⟩
  -- Finally verify `Given J_up Prod.snd Prod.fst ν_U` directly from the defining integral identity!
  haveI : IsProbabilityMeasure (J_up.map Prod.snd) :=
    (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).2 hJ_up
  have hprob_ν : ∀ᵐ U ∂J_up.map Prod.snd, IsProbabilityMeasure (ν_U U) := by
    filter_upwards [hU_ae_clean] with U ⟨hUs, hUh, hUfree, -, -, -, -, hp1_v, hp1_e⟩
    obtain ⟨-, hqU, -, -, -, -, -, -, -⟩ := incident_side_of_free hUs hUh hUfree
    haveI := (ordinaryLaw_of_n7_2 hp1_e (h72 _ hp1_v)).2.2.1
    have hae_m := (N14_1.aemeasurable_map_chordal hk.1 (Profile.wordFor_ordered hp1_v k id)
      hqU.2.2.2.2.1.1.1.2).mono_ac (Measure.restrict_absolutelyContinuous.smul _)
    exact (Measure.isProbabilityMeasure_map_iff hae_m).2 inferInstance
  -- Measurability of `U ↦ (μ_U U).withDensity w` and `ν_U` via `hG'_rev`:
  have hμU_am : AEMeasurable μ_U (J'.map Prod.snd) := hG'_rev.2.2.1
  have hwd_am : ∀ (A : Set Curve), MeasurableSet A →
      AEMeasurable (fun U => (μ_U U).withDensity w A) (J'.map Prod.snd) := fun A hA => by
    -- Express `(μ_U U).withDensity w A` via `lintegral_simpleFunc` or `Measure.aemeasurable_lintegral`!
    let K' := hμU_am.mk μ_U
    have hK'm : Measurable K' := hμU_am.measurable_mk
    have hK'ae : μ_U =ᵐ[J'.map Prod.snd] K' := hμU_am.ae_eq_mk
    -- Since `K'` is a measurable map `Curve → Measure Curve` and `K' U` is a prob measure a.e.,
    -- `fun U => ∫⁻ M in A, w M ∂K' U` is measurable!
    have hmeas : Measurable (fun U => ∫⁻ M, A.indicator w M ∂K' U) := by
      have h1 : ∀ f : SimpleFunc Curve ℝ≥0∞, Measurable (fun U => ∫⁻ M, f M ∂K' U) := fun f => by
        simp_rw [SimpleFunc.lintegral_eq_lintegral]
        refine Finset.measurable_sum _ fun y _ =>
          measurable_const.mul ((Measure.measurable_coe (f.measurableSet_fiber y)).comp hK'm)
      have heq : (fun U => ∫⁻ M, A.indicator w M ∂K' U) =
          fun U => ⨆ n : ℕ, ∫⁻ M, SimpleFunc.eapprox (A.indicator w) n M ∂K' U := by
        funext U
        exact (lintegral_iSup (fun n => (SimpleFunc.eapprox _ n).measurable)
          (SimpleFunc.monotone_eapprox _) |>.trans (by
            congr 1; funext M; exact SimpleFunc.iSup_eapprox_apply (hwm.indicator hA) M)).symm
      rw [heq]
      exact Measurable.iSup fun n => h1 (SimpleFunc.eapprox (A.indicator w) n)
    refine hmeas.aemeasurable.congr ?_
    filter_upwards [hK'ae] with U hU
    rw [withDensity_apply _ hA, ← lintegral_indicator hA, hU]
  have hν_am : AEMeasurable ν_U (J_up.map Prod.snd) := by
    rw [Measure.aemeasurable_measure_iff]
    intro A hA
    have h1 := (hwd_am A hA).mono_ac hac_U
    have h2 := (hwd_am univ MeasurableSet.univ).mono_ac hac_U
    refine (h2.inv.mul h1).congr ?_
    filter_upwards [hac_U hfiber_rw] with U ⟨-, hnorm, -, -⟩
    rw [← hnorm, normalize, Measure.smul_apply, smul_eq_mul]
  -- Integral identity for `Jw` and `J_up = normalize Jw`!
  have hJw_snd_dens : Jw.map Prod.snd = (J'.map Prod.snd).withDensity (fun U => (μ_U U).withDensity w univ) := by
    ext B hB
    rw [Measure.map_apply measurable_snd hB, withDensity_apply _ (measurable_snd hB),
      withDensity_apply _ hB]
    -- Use `hG'_rev` (`J' = (J'.map Prod.snd) ⊗ₘ μ_U` up to swap) via `lintegral_map` / `SimpleFunc.eapprox`!
    have h1 : ∀ f : SimpleFunc Curve ℝ≥0∞,
        ∫⁻ q in Prod.snd ⁻¹' B, f q.1 ∂J' = ∫⁻ U in B, ∫⁻ M, f M ∂μ_U U ∂J'.map Prod.snd := fun f => by
      have heq1 : ∫⁻ q in Prod.snd ⁻¹' B, f q.1 ∂J' =
          ∑ y ∈ f.range, y * J' ((Prod.snd ⁻¹' B) ∩ (Prod.fst ⁻¹' (f ⁻¹' {y}))) := by
        rw [← lintegral_indicator (measurable_snd hB)]
        have hind : (Prod.snd ⁻¹' B).indicator (fun q : Curve × Curve => f q.1) =
            fun q => ∑ y ∈ f.range, y * ((Prod.snd ⁻¹' B) ∩ (Prod.fst ⁻¹' (f ⁻¹' {y}))).indicator 1 q := by
          funext q; by_cases hqB : q.2 ∈ B
          · simp only [Set.indicator, mem_preimage, hqB, ↓reduceIte, mem_inter_iff, true_and, mem_singleton_iff]
            rw [Finset.sum_eq_single (f q.1)]
            · simp
            · intro b _ hb; simp [Ne.symm hb]
            · intro hnm; exact absurd (f.mem_range_self q.1) hnm
          · simp [Set.indicator, hqB]
        rw [hind, lintegral_finset_sum _ fun y _ => measurable_const.mul
          (measurable_const.indicator ((measurable_snd hB).inter (measurable_fst (f.measurableSet_fiber y))))]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [lintegral_const_mul _ (measurable_const.indicator _),
          lintegral_indicator_one ((measurable_snd hB).inter (measurable_fst (f.measurableSet_fiber y)))]
      rw [heq1]
      have heq2 : ∫⁻ U in B, ∫⁻ M, f M ∂μ_U U ∂J'.map Prod.snd =
          ∑ y ∈ f.range, y * ∫⁻ U in B, μ_U U (f ⁻¹' {y}) ∂J'.map Prod.snd := by
        have hstep : ∀ U, ∫⁻ M, f M ∂μ_U U = ∑ y ∈ f.range, y * μ_U U (f ⁻¹' {y}) := fun U =>
          SimpleFunc.lintegral_eq_lintegral _ _
        simp_rw [hstep]
        rw [lintegral_finset_sum' _ fun y _ =>
          ((Measure.measurable_coe (f.measurableSet_fiber y)).comp_aemeasurable hμU_am).const_mul y |>.restrict]
        refine Finset.sum_congr rfl fun y _ =>
          lintegral_const_mul'' y (((Measure.measurable_coe (f.measurableSet_fiber y)).comp_aemeasurable hμU_am).restrict)
      rw [heq2]
      refine Finset.sum_congr rfl fun y _ => ?_
      congr 1
      have hG := hG'_rev.2.2.2.2 B (f ⁻¹' {y}) hB (f.measurableSet_fiber y)
      simpa [Set.inter_comm] using hG
    have hsup1 : ∫⁻ q in Prod.snd ⁻¹' B, w q.1 ∂J' =
        ⨆ n : ℕ, ∫⁻ q in Prod.snd ⁻¹' B, SimpleFunc.eapprox w n q.1 ∂J' := by
      rw [← lintegral_iSup (fun n => (SimpleFunc.eapprox w n).measurable.comp measurable_fst)
        (fun a b hab q => SimpleFunc.monotone_eapprox w hab q.1)]
      congr 1; funext q; exact (SimpleFunc.iSup_eapprox_apply hwm q.1).symm
    have hsup2 : ∫⁻ U in B, (μ_U U).withDensity w univ ∂J'.map Prod.snd =
        ⨆ n : ℕ, ∫⁻ U in B, ∫⁻ M, SimpleFunc.eapprox w n M ∂μ_U U ∂J'.map Prod.snd := by
      have hm_n : ∀ n : ℕ, AEMeasurable (fun U => ∫⁻ M, SimpleFunc.eapprox w n M ∂μ_U U) (J'.map Prod.snd) := fun n => by
        simp_rw [SimpleFunc.lintegral_eq_lintegral]
        exact Finset.aemeasurable_sum _ fun y _ =>
          ((Measure.measurable_coe ((SimpleFunc.eapprox w n).measurableSet_fiber y)).comp_aemeasurable hμU_am).const_mul y
      rw [← lintegral_iSup' (fun n => (hm_n n).restrict)
        (Filter.Eventually.of_forall fun U a b hab => lintegral_mono fun M => SimpleFunc.monotone_eapprox w hab M)]
      refine setLIntegral_congr_fun hB (Filter.Eventually.of_forall fun U _ => ?_)
      rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
        ← lintegral_iSup (fun n => (SimpleFunc.eapprox w n).measurable) (SimpleFunc.monotone_eapprox w)]
      congr 1; funext M; exact (SimpleFunc.iSup_eapprox_apply hwm M).symm
    rw [hsup1, hsup2]
    exact iSup_congr h1
  refine ⟨measurable_snd.aemeasurable, measurable_fst.aemeasurable, hν_am, hprob_ν, fun B A hB hA => ?_⟩
  rw [hJ_eq]
  unfold normalize
  rw [Measure.smul_apply, smul_eq_mul, Measure.map_smul, setLIntegral_smul_measure, smul_eq_mul]
  congr 1
  -- Show `Jw (Prod.snd ⁻¹' B ∩ Prod.fst ⁻¹' A) = ∫⁻ U in B, ν_U U A ∂Jw.map Prod.snd`!
  rw [withDensity_apply _ ((measurable_snd hB).inter (measurable_fst hA)),
    hJw_snd_dens, setLIntegral_withDensity_eq_setLIntegral_mul₀
      (hwd_am univ MeasurableSet.univ)
      ((Measure.measurable_coe hA).comp_aemeasurable (hν_am.mono_ac (by
        rw [hJ_eq]; unfold normalize; exact (Measure.map_smul _ _ _).symm ▸ Measure.AbsolutelyContinuous.rfl.smul _))) hB]
  -- Wait: rewrite `ν_U U A * (μ_U U).withDensity w univ = (μ_U U).withDensity w A` using `hfiber_rw`!
  have hRHS : ∫⁻ U in B, (μ_U U).withDensity w univ * ν_U U A ∂J'.map Prod.snd =
      ∫⁻ U in B, (μ_U U).withDensity w A ∂J'.map Prod.snd := by
    refine setLIntegral_congr_fun hB ?_
    filter_upwards [hfiber_rw] with U ⟨-, hnorm, hZp, hZl⟩ _
    rw [← hnorm, normalize, Measure.smul_apply, smul_eq_mul, ← mul_assoc,
      ENNReal.mul_inv_cancel hZp.ne' hZl.ne, one_mul]
  rw [hRHS]
  -- Now prove `∫⁻ q in (Prod.snd ⁻¹' B ∩ Prod.fst ⁻¹' A), w q.1 ∂J' = ∫⁻ U in B, (μ_U U).withDensity w A ∂J'.map Prod.snd`
  -- by the exact same `SimpleFunc.eapprox (A.indicator w)` monotone convergence!
  have h1 : ∀ f : SimpleFunc Curve ℝ≥0∞,
      ∫⁻ q in Prod.snd ⁻¹' B, f q.1 ∂J' = ∫⁻ U in B, ∫⁻ M, f M ∂μ_U U ∂J'.map Prod.snd := fun f => by
    have heq1 : ∫⁻ q in Prod.snd ⁻¹' B, f q.1 ∂J' =
        ∑ y ∈ f.range, y * J' ((Prod.snd ⁻¹' B) ∩ (Prod.fst ⁻¹' (f ⁻¹' {y}))) := by
      rw [← lintegral_indicator (measurable_snd hB)]
      have hind : (Prod.snd ⁻¹' B).indicator (fun q : Curve × Curve => f q.1) =
          fun q => ∑ y ∈ f.range, y * ((Prod.snd ⁻¹' B) ∩ (Prod.fst ⁻¹' (f ⁻¹' {y}))).indicator 1 q := by
        funext q; by_cases hqB : q.2 ∈ B
        · simp only [Set.indicator, mem_preimage, hqB, ↓reduceIte, mem_inter_iff, true_and, mem_singleton_iff]
          rw [Finset.sum_eq_single (f q.1)]
          · simp
          · intro b _ hb; simp [Ne.symm hb]
          · intro hnm; exact absurd (f.mem_range_self q.1) hnm
        · simp [Set.indicator, hqB]
      rw [hind, lintegral_finset_sum _ fun y _ => measurable_const.mul
        (measurable_const.indicator ((measurable_snd hB).inter (measurable_fst (f.measurableSet_fiber y))))]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [lintegral_const_mul _ (measurable_const.indicator _),
        lintegral_indicator_one ((measurable_snd hB).inter (measurable_fst (f.measurableSet_fiber y)))]
    rw [heq1]
    have heq2 : ∫⁻ U in B, ∫⁻ M, f M ∂μ_U U ∂J'.map Prod.snd =
        ∑ y ∈ f.range, y * ∫⁻ U in B, μ_U U (f ⁻¹' {y}) ∂J'.map Prod.snd := by
      have hstep : ∀ U, ∫⁻ M, f M ∂μ_U U = ∑ y ∈ f.range, y * μ_U U (f ⁻¹' {y}) := fun U =>
        SimpleFunc.lintegral_eq_lintegral _ _
      simp_rw [hstep]
      rw [lintegral_finset_sum' _ fun y _ =>
        ((Measure.measurable_coe (f.measurableSet_fiber y)).comp_aemeasurable hμU_am).const_mul y |>.restrict]
      refine Finset.sum_congr rfl fun y _ =>
        lintegral_const_mul'' y (((Measure.measurable_coe (f.measurableSet_fiber y)).comp_aemeasurable hμU_am).restrict)
    rw [heq2]
    refine Finset.sum_congr rfl fun y _ => ?_
    congr 1
    simpa [Set.inter_comm] using hG'_rev.2.2.2.2 B (f ⁻¹' {y}) hB (f.measurableSet_fiber y)
  have hLHS : ∫⁻ q in (Prod.snd ⁻¹' B) ∩ (Prod.fst ⁻¹' A), w q.1 ∂J' =
      ∫⁻ q in Prod.snd ⁻¹' B, A.indicator w q.1 ∂J' := by
    rw [← lintegral_indicator ((measurable_snd hB).inter (measurable_fst hA)),
      ← lintegral_indicator (measurable_snd hB)]
    congr 1; funext q
    by_cases hqB : q.2 ∈ B <;> by_cases hqA : q.1 ∈ A <;> simp [Set.indicator, hqB, hqA]
  rw [hLHS]
  have hsup1 : ∫⁻ q in Prod.snd ⁻¹' B, A.indicator w q.1 ∂J' =
      ⨆ n : ℕ, ∫⁻ q in Prod.snd ⁻¹' B, SimpleFunc.eapprox (A.indicator w) n q.1 ∂J' := by
    rw [← lintegral_iSup (fun n => (SimpleFunc.eapprox (A.indicator w) n).measurable.comp measurable_fst)
      (fun a b hab q => SimpleFunc.monotone_eapprox (A.indicator w) hab q.1)]
    congr 1; funext q; exact (SimpleFunc.iSup_eapprox_apply (hwm.indicator hA) q.1).symm
  have hsup2 : ∫⁻ U in B, (μ_U U).withDensity w A ∂J'.map Prod.snd =
      ⨆ n : ℕ, ∫⁻ U in B, ∫⁻ M, SimpleFunc.eapprox (A.indicator w) n M ∂μ_U U ∂J'.map Prod.snd := by
    have hm_n : ∀ n : ℕ, AEMeasurable (fun U => ∫⁻ M, SimpleFunc.eapprox (A.indicator w) n M ∂μ_U U) (J'.map Prod.snd) := fun n => by
      simp_rw [SimpleFunc.lintegral_eq_lintegral]
      exact Finset.aemeasurable_sum _ fun y _ =>
        ((Measure.measurable_coe ((SimpleFunc.eapprox (A.indicator w) n).measurableSet_fiber y)).comp_aemeasurable hμU_am).const_mul y
    rw [← lintegral_iSup' (fun n => (hm_n n).restrict)
      (Filter.Eventually.of_forall fun U a b hab => lintegral_mono fun M => SimpleFunc.monotone_eapprox (A.indicator w) hab M)]
    refine setLIntegral_congr_fun hB (Filter.Eventually.of_forall fun U _ => ?_)
    rw [withDensity_apply _ hA, ← lintegral_indicator hA,
      ← lintegral_iSup (fun n => (SimpleFunc.eapprox (A.indicator w) n).measurable)
        (SimpleFunc.monotone_eapprox (A.indicator w))]
    congr 1; funext M; exact (SimpleFunc.iSup_eapprox_apply (hwm.indicator hA) M).symm
  rw [hsup1, hsup2]
  exact iSup_congr h1

end IGBlueprint.Lib.N7_4
