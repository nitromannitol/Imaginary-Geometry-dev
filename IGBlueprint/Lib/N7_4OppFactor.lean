import IGBlueprint.Lib.N7_4AmbientWord
import IGBlueprint.Lib.N7_4TwoSideUp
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
  have hqU_sc : StripChart qU.chart (onSphere qU.dom) (pt 0) pole :=
    incident_stripChart_free hUs hUh hUfree
  have hqx_sc : StripChart qx.chart (onSphere qx.dom) (pt 0) pole := by
    have h := hqx.2.2.2.2.1
    rw [hqx_fl.1, hqx_fl.2] at h
    exact ⟨⟨h.1.1, h.1.2.1.trans hUh.1, h.1.2.2.trans hUh.2.1⟩, h.2⟩
  have hqx_bb : bank qx.chart s' = s'.physicalRay := by
    have h := hqx_base; unfold Pocket.base at h; rwa [hqx_side] at h
  have hqU_bb : bank qU.chart s' = s'.physicalRay :=
    incident_image_base hUs hUh hUfree
  have hdom_eq : onSphere qx.dom = onSphere qU.dom := by
    cases s' with
    | left =>
      have hB1 : IsBetween (alongRay .left) U (onSphere qx.dom) qx.chart :=
        ⟨by rw [alongRay_start, alongRay_finish]; exact hqx_sc,
         hUh.1.trans (alongRay_start .left).symm, hUh.2.1.trans (alongRay_finish .left).symm,
         by rw [alongRay_openTrace]; exact hqx_bb, hqx_bank⟩
      have hB2 : IsBetween (alongRay .left) U (onSphere qU.dom) qU.chart :=
        ⟨by rw [alongRay_start, alongRay_finish]; exact hqU_sc,
         hUh.1.trans (alongRay_start .left).symm, hUh.2.1.trans (alongRay_finish .left).symm,
         by rw [alongRay_openTrace]; exact hqU_bb, hqU_bank⟩
      exact isBetween_unique (alongRay_start .left) (alongRay_finish .left) hB2 hB1
    | right =>
      have hB1 : IsBetween U (alongRay .right) (onSphere qx.dom) qx.chart :=
        ⟨by rw [hUh.1, hUh.2.1]; exact hqx_sc,
         (alongRay_start .right).trans hUh.1.symm, (alongRay_finish .right).trans hUh.2.1.symm,
         hqx_bank, by rw [alongRay_openTrace]; exact hqx_bb⟩
      have hB2 : IsBetween U (alongRay .right) (onSphere qU.dom) qU.chart :=
        ⟨by rw [hUh.1, hUh.2.1]; exact hqU_sc,
         (alongRay_start .right).trans hUh.1.symm, (alongRay_finish .right).trans hUh.2.1.symm,
         hqU_bank, by rw [alongRay_openTrace]; exact hqU_bb⟩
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
      N61_1.dilation_realPt, mul_inv_cancel_left₀ hb.ne']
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
    show |x * deriv (incident U x).realInv x / (incident U x).realInv x| = _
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
  show |(incident U y).realInv x / (incident U y).realInv y| = _
  rw [realInv_eq_inv_mul_of_dil hqU hqU_side hqU_base hqU0 hqU1 hqy hb hdil x hx,
    realInv_eq_inv_mul_of_dil hqU hqU_side hqU_base hqU0 hqU1 hqy hb hdil y hy]
  congr 1
  exact mul_div_mul_left _ _ (inv_ne_zero hb.ne')

/-- Reading the free ray in the pocket of `U` lands on the ray and is inverted by the chart. -/
theorem incident_realInv_spec {U : Curve} {d : Side} (hU : FreeChord d U) {x : ℝ}
    (hx : x ∈ d.ray) :
    (incident U d.sign).realInv x ∈ d.ray ∧
      (incident U d.sign).chart (realPt ((incident U d.sign).realInv x)) = realPt x ∧
      (incident U d.sign).atReal ((incident U d.sign).realInv x) = x := by
  obtain ⟨-, hq, hqs, -, -, h0, h1, hbase, -⟩ := incident_side_of_free hU.1 hU.2.1 hU.2.2
  obtain ⟨hat, -, hinv, -⟩ := atReal_realInv_props hq hqs hbase h0 h1
  have h2 := hinv x hx
  refine ⟨h2.1, ?_, h2.2⟩
  rw [(hat _ h2.1).2, h2.2]

/-- Reading the free ray in composed pockets. -/
theorem realInv_map_incident {U M' : Curve} {d : Side} {a : ℝ} (hU : FreeChord d U)
    (hM' : FreeChord d M')
    (hM : FreeChord d (M'.map (incident U d.sign).chart))
    (hch : EqOn ((incident U d.sign).chart ∘ (incident M' d.sign).chart)
      ((incident (M'.map (incident U d.sign).chart) d.sign).chart ∘ dilation a) (closure half))
    {x : ℝ} (hx : x ∈ d.ray) :
    (incident (M'.map (incident U d.sign).chart) d.sign).realInv x =
      a * (incident M' d.sign).realInv ((incident U d.sign).realInv x) := by
  have hu := incident_realInv_spec hU hx
  have hv := incident_realInv_spec hM' hu.1
  have h1 : (incident U d.sign).chart ((incident M' d.sign).chart
      (realPt ((incident M' d.sign).realInv ((incident U d.sign).realInv x)))) =
      (incident (M'.map (incident U d.sign).chart) d.sign).chart (dilation a
        (realPt ((incident M' d.sign).realInv ((incident U d.sign).realInv x)))) :=
    hch (N9_8.realPt_mem_closure_half _)
  rw [hv.2.1, hu.2.1, N61_1.dilation_realPt] at h1
  obtain ⟨-, hqM, -⟩ := incident_side_of_free hM.1 hM.2.1 hM.2.2
  have hinv := N6_6Branch.inverse_at hqM (N9_8.realPt_mem_closure_half
    (a * (incident M' d.sign).realInv ((incident U d.sign).realInv x)))
  rw [← h1] at hinv
  unfold Pocket.realInv at hinv ⊢
  rw [hinv]
  simp [realPt, pt, value]

/-- Pushing a chord `M'` off the ray `d` through the pocket chart of `U` gives a chord off the
ray, and the boundary derivatives and ratios obey the chain rule. -/
theorem sideD_sideRatio_map_incident {U M' : Curve} {d : Side} (hU : FreeChord d U)
    (hM' : FreeChord d M') :
    FreeChord d (M'.map (incident U d.sign).chart) ∧
    (∀ x ∈ d.ray, sideD (M'.map (incident U d.sign).chart) x =
      sideD U x * sideD M' ((incident U d.sign).realInv x)) ∧
    (∀ x ∈ d.ray, ∀ y ∈ d.ray, sideRatio (M'.map (incident U d.sign).chart) x y =
      sideRatio M' ((incident U d.sign).realInv x) ((incident U d.sign).realInv y)) := by
  obtain ⟨hMs, hMh, hMf, a, ha, hch⟩ := stripChart_incident_push_dil
    (incident_stripChart_free hU.1 hU.2.1 hU.2.2) (incident_dom_subset hU)
    (incident_image_base hU.1 hU.2.1 hU.2.2) hM'.1 hM'.2.1 hM'.2.2
  have hM : FreeChord d (M'.map (incident U d.sign).chart) := ⟨hMs, hMh, hMf⟩
  have hcomp : ∀ x ∈ d.ray, (incident (M'.map (incident U d.sign).chart) d.sign).realInv x =
      a * (incident M' d.sign).realInv ((incident U d.sign).realInv x) :=
    fun x hx => realInv_map_incident hU hM' hM hch hx
  refine ⟨hM, fun x hx => ?_, fun x hx y hy => ?_⟩
  · have hu := incident_realInv_spec hU hx
    have hv := incident_realInv_spec hM' hu.1
    have hne : ∀ {y : ℝ}, y ∈ d.ray → y ≠ 0 := fun {y} hy h0 => by
      rw [h0] at hy; simp [Side.ray] at hy
    obtain ⟨-, hqU, -, -, -, -, -, hUbase, -⟩ := incident_side_of_free hU.1 hU.2.1 hU.2.2
    obtain ⟨-, hqM', -, -, -, -, -, hMbase, -⟩ := incident_side_of_free hM'.1 hM'.2.1 hM'.2.2
    obtain ⟨dU, -, hdU⟩ := N6_6.realInv_hasDerivAt hqU (by rw [hUbase]; exact ⟨x, hx, rfl⟩)
    obtain ⟨dM', -, hdM'⟩ := N6_6.realInv_hasDerivAt hqM'
      (by rw [hMbase]; exact ⟨(incident U d.sign).realInv x, hu.1, rfl⟩)
    have hopen_ray : IsOpen d.ray := isOpen_lt continuous_const (continuous_const.mul continuous_id)
    have hdM : HasDerivAt (incident (M'.map (incident U d.sign).chart) d.sign).realInv
        (a * (dM' * dU)) x :=
      ((hdM'.comp x hdU).const_mul a).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hopen_ray.mem_nhds hx) hcomp)
    rw [(sideD_eq_of_free hM.1 hM.2.1 hM.2.2 hx).2, (sideD_eq_of_free hU.1 hU.2.1 hU.2.2 hx).2,
      (sideD_eq_of_free hM'.1 hM'.2.1 hM'.2.2 hu.1).2, hdM.deriv, hdU.deriv, hdM'.deriv,
      hcomp x hx, ← abs_mul]
    have h1 := hne hu.1
    have h2 := hne hv.1
    have h3 := ha.ne'
    refine congrArg abs ?_
    field_simp
  · rw [sideRatio_eq_of_free hM.1 hM.2.1 hM.2.2 hx hy,
      sideRatio_eq_of_free hM'.1 hM'.2.1 hM'.2.2 (incident_realInv_spec hU hx).1
        (incident_realInv_spec hU hy).1, hcomp x hx, hcomp y hy]
    exact congrArg abs (mul_div_mul_left _ _ ha.ne')

/-! ### 2. Walls read in a pocket and walls changed by a function -/

theorem get_map_cast {α β : Type} (f : α → β) (l : List α) (i : Fin (l.map f).length) :
    (l.map f).get i = f (l.get (i.cast (List.length_map f))) := by simp

theorem Wall.inSide_len (u : Wall) (q : Pocket) :
    (u.inSide q).steps.length = u.steps.length := by simp [Wall.inSide]

theorem Wall.inSide_pos (u : Wall) (q : Pocket) (i : (u.inSide q).Idx) :
    (u.inSide q).pos i =
      |q.realInv (q.side.sign * u.pos (i.cast (Wall.inSide_len u q)))| := by
  exact congrArg Prod.fst (get_map_cast
    (fun m : ℝ × ℝ => (|q.realInv (q.side.sign * m.1)|, m.2)) u.steps i)

theorem Wall.inSide_diff (u : Wall) (q : Pocket) (i : (u.inSide q).Idx) :
    (u.inSide q).diff i = u.diff (i.cast (Wall.inSide_len u q)) := by
  have h := congrArg Prod.snd (get_map_cast
    (fun m : ℝ × ℝ => (|q.realInv (q.side.sign * m.1)|, m.2)) u.steps i)
  exact h

theorem inSide_val_pos {u : Wall} {U : Curve} {d : Side} (hu : u.valid) (hU : FreeChord d U)
    (i : (u.inSide (incident U d.sign)).Idx) :
    (u.inSide (incident U d.sign)).val ((u.inSide (incident U d.sign)).pos i) =
      u.val (u.pos (i.cast (Wall.inSide_len u _))) := by
  have hj := hu.2 (i.cast (Wall.inSide_len u (incident U d.sign)))
  have hx := incident_realInv_spec hU (sign_mul_mem_ray d hj)
  have h := inSide_val_of_free hu hU.1 hU.2.1 hU.2.2 _ hx.1
  obtain ⟨-, -, hside, -⟩ := incident_side_of_free hU.1 hU.2.1 hU.2.2
  rw [Wall.inSide_pos, hside, h, hx.2.2, abs_sign_mul d hj]

theorem inSide_prior_pos {u : Wall} {U : Curve} {d : Side} (hu : u.valid) (hU : FreeChord d U)
    (i : (u.inSide (incident U d.sign)).Idx) :
    (u.inSide (incident U d.sign)).prior ((u.inSide (incident U d.sign)).pos i) =
      u.prior (u.pos (i.cast (Wall.inSide_len u _))) := by
  have h1 := Wall.val_prior_step (inSide_valid_of_free hu hU.1 hU.2.1 hU.2.2) i
  have h2 := Wall.val_prior_step hu (i.cast (Wall.inSide_len u (incident U d.sign)))
  rw [inSide_val_pos hu hU i, Wall.inSide_diff] at h1
  linarith

theorem Wall.protectedDiff_inSide {u : Wall} {U : Curve} {d : Side} (hu : u.valid)
    (hU : FreeChord d U) (i : (u.inSide (incident U d.sign)).Idx) :
    (u.inSide (incident U d.sign)).protectedDiff i =
      u.protectedDiff (i.cast (Wall.inSide_len u _)) := by
  unfold Wall.protectedDiff
  rw [inSide_val_pos hu hU i, inSide_prior_pos hu hU i]

theorem Wall.change_len (u : Wall) (f : ℝ → ℝ) :
    (u.change f).steps.length = u.steps.length := by simp [Wall.change]

theorem Wall.diff_change (u : Wall) (f : ℝ → ℝ) (i : (u.change f).Idx) :
    (u.change f).diff i = f (u.val (u.pos (i.cast (Wall.change_len u f)))) -
      f (u.prior (u.pos (i.cast (Wall.change_len u f)))) := by
  exact congrArg Prod.snd (get_map_cast
    (fun x : ℝ × ℝ => (x.1, f (u.val x.1) - f (u.prior x.1))) u.steps i)

theorem Wall.prior_change_pos {u : Wall} (hu : u.valid) (f : ℝ → ℝ) (j : u.Idx) :
    (u.change f).prior (u.pos j) = f (u.prior (u.pos j)) := by
  have h1 := Wall.val_prior_step (Wall.valid_change hu f) (j.cast (Wall.change_len u f).symm)
  rw [Wall.pos_change, Wall.diff_change, Wall.val_change_eq hu] at h1
  have h2 : f (u.val (u.pos j)) = (u.change f).prior (u.pos j) +
      (f (u.val (u.pos j)) - f (u.prior (u.pos j))) := h1
  linarith

theorem Wall.protectedDiff_change_abs {u : Wall} (hu : u.valid) (i : (u.change abs).Idx) :
    (u.change abs).protectedDiff i = (u.change abs).diff i := by
  unfold Wall.protectedDiff
  rw [Wall.diff_change, Wall.pos_change, Wall.val_change_eq hu, Wall.prior_change_pos hu,
    abs_abs, abs_abs]

/-- Reading a wall in a pocket commutes with changing its values. -/
theorem change_inSide {u : Wall} {U : Curve} {d : Side} (hu : u.valid) (hU : FreeChord d U)
    (f : ℝ → ℝ) :
    (u.change f).inSide (incident U d.sign) = (u.inSide (incident U d.sign)).change f := by
  set q := incident U d.sign with hq
  show (⟨f u.bottom, (u.steps.map fun x : ℝ × ℝ => (x.1, f (u.val x.1) - f (u.prior x.1))).map
      fun m : ℝ × ℝ => (|q.realInv (q.side.sign * m.1)|, m.2)⟩ : Wall) =
    ⟨f u.bottom, (u.steps.map fun m : ℝ × ℝ => (|q.realInv (q.side.sign * m.1)|, m.2)).map
      fun x : ℝ × ℝ => (x.1, f ((u.inSide q).val x.1) - f ((u.inSide q).prior x.1))⟩
  rw [List.map_map, List.map_map]
  refine congrArg (Wall.mk (f u.bottom)) (List.map_congr_left fun m hm => Prod.ext rfl ?_)
  obtain ⟨j, rfl⟩ := List.get_of_mem hm
  have h1 := inSide_val_pos hu hU (j.cast (Wall.inSide_len u q).symm)
  have h2 := inSide_prior_pos hu hU (j.cast (Wall.inSide_len u q).symm)
  rw [Wall.inSide_pos] at h1 h2
  have h1' : (u.inSide q).val |q.realInv (q.side.sign * (u.steps.get j).1)| =
      u.val (u.steps.get j).1 := h1
  have h2' : (u.inSide q).prior |q.realInv (q.side.sign * (u.steps.get j).1)| =
      u.prior (u.steps.get j).1 := h2
  show f (u.val (u.steps.get j).1) - f (u.prior (u.steps.get j).1) =
    f ((u.inSide q).val |q.realInv (q.side.sign * (u.steps.get j).1)|) -
      f ((u.inSide q).prior |q.realInv (q.side.sign * (u.steps.get j).1)|)
  rw [h1', h2']

theorem change_abs_protect {u : Wall} (hu : u.valid) (a : ℝ) :
    (u.change abs).change (fun x => a + |x|) = u.change (fun x => a + |x|) := by
  show (⟨a + |(|u.bottom|)|, (u.steps.map fun x : ℝ × ℝ => (x.1, |u.val x.1| - |u.prior x.1|)).map
      fun x : ℝ × ℝ => (x.1, (a + |(u.change abs).val x.1|) - (a + |(u.change abs).prior x.1|))⟩ :
        Wall) =
    ⟨a + |u.bottom|, u.steps.map fun x : ℝ × ℝ => (x.1, (a + |u.val x.1|) - (a + |u.prior x.1|))⟩
  rw [abs_abs, List.map_map]
  refine congrArg (Wall.mk (a + |u.bottom|)) (List.map_congr_left fun m hm => Prod.ext rfl ?_)
  obtain ⟨j, rfl⟩ := List.get_of_mem hm
  have h1 : (u.change abs).val (u.steps.get j).1 = |u.val (u.steps.get j).1| :=
    Wall.val_change_eq hu abs _
  have h2 : (u.change abs).prior (u.steps.get j).1 = |u.prior (u.steps.get j).1| :=
    Wall.prior_change_pos hu abs j
  show (a + |(u.change abs).val (u.steps.get j).1|) - (a + |(u.change abs).prior (u.steps.get j).1|) =
    (a + |u.val (u.steps.get j).1|) - (a + |u.prior (u.steps.get j).1|)
  rw [h1, h2, abs_abs, abs_abs]

/-! ### 3. The boundary factor of one wall under a pocket chart -/

/-- The value of `Profile.factor` on a required side, as a function of the wall alone. -/
def wallFactor (u : Wall) (k : ℝ) (d : Side) (c : Curve) : ℝ :=
  (∏ i : u.Idx, sideD c (d.sign * u.pos i) ^
    (hExponent k (u.diff i) - hExponent k (u.protectedDiff i))) *
  ∏ i : u.Idx, ∏ j : u.Idx, if i < j then
    (1 - sideRatio c (d.sign * u.pos i) (d.sign * u.pos j)) ^
      ((u.diff i * u.diff j - u.protectedDiff i * u.protectedDiff j) / (2 * k)) else 1

theorem factor_of_required {p : Profile} {d : Side} (h : p.required d) (k : ℝ) (c : Curve) :
    p.factor k d c = wallFactor (p.wall d) k d c := by
  unfold Profile.factor
  exact if_pos h

theorem factor_of_free {p : Profile} {d : Side} (h : ¬ p.required d) (k : ℝ) (c : Curve) :
    p.factor k d c = 1 := by
  unfold Profile.factor
  exact if_neg h

theorem wallFactor_eq_one {u : Wall} (h : ∀ i, u.protectedDiff i = u.diff i) (k : ℝ) (d : Side)
    (c : Curve) : wallFactor u k d c = 1 := by
  simp only [wallFactor, h, sub_self, Real.rpow_zero, zero_div, Finset.prod_const_one, ite_self,
    mul_one]

/-- The scale of the first factor. It depends on `U` alone. -/
def wallScale (u : Wall) (k : ℝ) (d : Side) (U : Curve) : ℝ :=
  ∏ i : u.Idx, sideD U (d.sign * u.pos i) ^
    (hExponent k (u.diff i) - hExponent k (u.protectedDiff i))

theorem wallScale_pos {u : Wall} (hu : u.valid) {k : ℝ} {d : Side} {U : Curve}
    (hU : FreeChord d U) : 0 < wallScale u k d U :=
  Finset.prod_pos fun i _ => Real.rpow_pos_of_pos
    (sideD_eq_of_free hU.1 hU.2.1 hU.2.2 (sign_mul_mem_ray d (hu.2 i))).1 _

theorem wallFactor_map {u : Wall} (hu : u.valid) (k : ℝ) {d : Side} {U M' : Curve}
    (hU : FreeChord d U) (hM' : FreeChord d M') :
    wallFactor u k d (M'.map (incident U d.sign).chart) =
      wallScale u k d U * wallFactor (u.inSide (incident U d.sign)) k d M' := by
  obtain ⟨-, hsd, hsr⟩ := sideD_sideRatio_map_incident hU hM'
  obtain ⟨-, -, hside, -⟩ := incident_side_of_free hU.1 hU.2.1 hU.2.2
  have hx : ∀ i : u.Idx, d.sign * u.pos i ∈ d.ray := fun i => sign_mul_mem_ray d (hu.2 i)
  let e : (u.inSide (incident U d.sign)).Idx ≃ u.Idx := finCongr (Wall.inSide_len u _)
  have hpos : ∀ i, d.sign * (u.inSide (incident U d.sign)).pos i =
      (incident U d.sign).realInv (d.sign * u.pos (e i)) := fun i => by
    rw [Wall.inSide_pos, hside]
    exact (sign_mul_abs (incident_realInv_spec hU (hx (e i))).1).2
  have hdiff : ∀ i, (u.inSide (incident U d.sign)).diff i = u.diff (e i) :=
    fun i => Wall.inSide_diff u _ i
  have hprot : ∀ i, (u.inSide (incident U d.sign)).protectedDiff i = u.protectedDiff (e i) :=
    fun i => Wall.protectedDiff_inSide hu hU i
  have h1 : (∏ i : (u.inSide (incident U d.sign)).Idx,
      sideD M' (d.sign * (u.inSide (incident U d.sign)).pos i) ^
        (hExponent k ((u.inSide (incident U d.sign)).diff i) -
          hExponent k ((u.inSide (incident U d.sign)).protectedDiff i))) =
      ∏ i : u.Idx, sideD M' ((incident U d.sign).realInv (d.sign * u.pos i)) ^
        (hExponent k (u.diff i) - hExponent k (u.protectedDiff i)) :=
    Fintype.prod_equiv e _ _ fun i => by simp only [hpos, hdiff, hprot]
  have h2 : (∏ i : (u.inSide (incident U d.sign)).Idx, ∏ j : (u.inSide (incident U d.sign)).Idx,
      if i < j then
        (1 - sideRatio M' (d.sign * (u.inSide (incident U d.sign)).pos i)
          (d.sign * (u.inSide (incident U d.sign)).pos j)) ^
          (((u.inSide (incident U d.sign)).diff i * (u.inSide (incident U d.sign)).diff j -
            (u.inSide (incident U d.sign)).protectedDiff i *
              (u.inSide (incident U d.sign)).protectedDiff j) / (2 * k)) else 1) =
      ∏ i : u.Idx, ∏ j : u.Idx, if i < j then
        (1 - sideRatio M' ((incident U d.sign).realInv (d.sign * u.pos i))
          ((incident U d.sign).realInv (d.sign * u.pos j))) ^
          ((u.diff i * u.diff j - u.protectedDiff i * u.protectedDiff j) / (2 * k)) else 1 :=
    Fintype.prod_equiv e _ _ fun i => Fintype.prod_equiv e _ _ fun j => by
      have hlt : (e i < e j) = (i < j) := rfl
      simp only [hpos, hdiff, hprot, hlt]
  unfold wallFactor wallScale
  rw [h1, h2, ← mul_assoc]
  refine congrArg₂ (fun a b : ℝ => a * b)
    ((Finset.prod_congr rfl fun i _ => ?_).trans Finset.prod_mul_distrib)
    (Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_)
  · rw [hsd _ (hx i), Real.mul_rpow (sideD_eq_of_free hU.1 hU.2.1 hU.2.2 (hx i)).1.le
      (sideD_eq_of_free hM'.1 hM'.2.1 hM'.2.2 (incident_realInv_spec hU (hx i)).1).1.le]
  · rw [hsr _ (hx i) _ (hx j)]

/-! ### 4. The profile whose opposite wall is replaced by its absolute value -/

/-- `p` with `p.wall s.opp` replaced by its absolute value. -/
def _root_.IGBlueprint.Profile.absOpp (p : Profile) (s : Side) : Profile :=
  ⟨fun d => if d = s.opp then (p.wall s.opp).change abs else p.wall d, p.one, p.r⟩

theorem absOpp_wall_ne (p : Profile) {s d : Side} (hd : d ≠ s.opp) :
    (p.absOpp s).wall d = p.wall d := if_neg hd

theorem absOpp_wall_side (p : Profile) (s : Side) : (p.absOpp s).wall s = p.wall s :=
  absOpp_wall_ne p (by cases s <;> decide)

theorem absOpp_wall_opp (p : Profile) (s : Side) :
    (p.absOpp s).wall s.opp = (p.wall s.opp).change abs := if_pos rfl

theorem absOpp_valid {p : Profile} (hp : p.valid) (s : Side) : (p.absOpp s).valid := by
  refine ⟨fun d => ?_, hp.2⟩
  by_cases hd : d = s.opp
  · rw [hd, absOpp_wall_opp]; exact Wall.valid_change (hp.1 s.opp) abs
  · rw [absOpp_wall_ne p hd]; exact hp.1 d

theorem change_abs_endsOK {u : Wall} (hu : u.valid) : (u.change abs).endsOK := by
  refine ⟨abs_nonneg u.bottom, ?_⟩
  have h : ∀ v : Wall, v.valid → v.top = v.val (∑ i : v.Idx, v.pos i) := fun v hv => by
    unfold Wall.val Wall.top
    refine congrArg (v.bottom + ·) (Finset.sum_congr rfl fun i _ => (if_pos ?_).symm)
    exact Finset.single_le_sum (fun j _ => (hv.2 j).le) (Finset.mem_univ i)
  rw [h _ (Wall.valid_change hu abs), Wall.val_change_eq hu]
  exact abs_nonneg _

theorem absOpp_endsOK {p : Profile} (hp : p.valid) (he : p.endsOK) (s : Side) :
    (p.absOpp s).endsOK := by
  intro d hd
  by_cases hdo : d = s.opp
  · rw [hdo, absOpp_wall_opp]; exact change_abs_endsOK (hp.1 s.opp)
  · rw [absOpp_wall_ne p hdo]; exact he d hd

theorem absOpp_ambient_cum_opp_gt_avoid {p : Profile} {k : ℝ} {s : Side}
    (hk : ordinary k) (hp : p.valid) (r : ℝ) (hr : 0 ≤ r) :
    avoid k < (ambientWord (p.absOpp s) k s).cum s.opp r := by
  have hp' := absOpp_valid hp s
  rw [ambientWord_cum_opp hp' k s hr]
  by_cases hreq : (p.absOpp s).required s.opp
  · rw [Profile.actual_cum_required hp' k hreq hr, absOpp_wall_opp, Wall.val_change_eq (hp.1 s.opp)]
    linarith [abs_nonneg ((p.wall s.opp).val r), hk.1]
  · rw [Profile.actual_cum_free k hreq hr]
    have hr_gt : -2 < (p.absOpp s).r := hp'.2 fun hnone => hreq (Or.inl hnone)
    unfold avoid; linarith

theorem absOpp_protectedWord {p : Profile} (hp : p.valid) (k : ℝ) (s : Side) :
    (p.absOpp s).protectedWord k = p.protectedWord k := by
  have h : ∀ d, (p.absOpp s).wallWeights k abs d = p.wallWeights k abs d := fun d => by
    have hw : ((p.absOpp s).wall d).change (fun x => avoid k + |x|) =
        (p.wall d).change (fun x => avoid k + |x|) := by
      by_cases hd : d = s.opp
      · rw [hd, absOpp_wall_opp]; exact change_abs_protect (hp.1 s.opp) (avoid k)
      · rw [absOpp_wall_ne p hd]
    show (if p.required d then (((p.absOpp s).wall d).change fun x => avoid k + |x|).marks d
      else [(0, p.r)]) = if p.required d then ((p.wall d).change fun x => avoid k + |x|).marks d
      else [(0, p.r)]
    rw [hw]
  show Word.mk ((p.absOpp s).wallWeights k abs .left) ((p.absOpp s).wallWeights k abs .right) =
    Word.mk (p.wallWeights k abs .left) (p.wallWeights k abs .right)
  rw [h, h]

theorem absOpp_reference {p : Profile} (hp : p.valid) (k : ℝ) (s : Side) :
    (p.absOpp s).reference k = p.reference k := by
  unfold Profile.reference; rw [absOpp_protectedWord hp k s]

theorem absOpp_factor_side (p : Profile) (k : ℝ) (s : Side) (c : Curve) :
    (p.absOpp s).factor k s c = p.factor k s c := by
  by_cases h : p.required s
  · rw [factor_of_required h, factor_of_required (p := p.absOpp s) h, absOpp_wall_side]
  · rw [factor_of_free h, factor_of_free (p := p.absOpp s) h]

theorem absOpp_factor_opp {p : Profile} (hp : p.valid) (k : ℝ) (s : Side) (c : Curve) :
    (p.absOpp s).factor k s.opp c = 1 := by
  by_cases h : p.required s.opp
  · rw [factor_of_required (p := p.absOpp s) h, absOpp_wall_opp]
    exact wallFactor_eq_one (Wall.protectedDiff_change_abs (hp.1 s.opp)) k s.opp c
  · exact factor_of_free (p := p.absOpp s) h k c

theorem density_eq_absOpp_mul {p : Profile} (hp : p.valid) (k : ℝ) (s : Side) (c : Curve) :
    p.density k c = (p.absOpp s).density k c * p.factor k s.opp c := by
  have h1 := absOpp_factor_side p k s c
  have h2 := absOpp_factor_opp hp k s c
  unfold Profile.density
  cases s with
  | left =>
    have h2' : (p.absOpp .left).factor k .right c = 1 := h2
    show p.factor k .left c * p.factor k .right c = _ * p.factor k .right c
    rw [h1, h2', mul_one]
  | right =>
    have h2' : (p.absOpp .right).factor k .left c = 1 := h2
    show p.factor k .left c * p.factor k .right c = _ * p.factor k .left c
    rw [h1, h2', one_mul, mul_comm]

theorem absOpp_afterUp {p : Profile} {s : Side} {U : Curve} (hp : p.valid)
    (hU : FreeChord s.opp U) (w : Wall) :
    (p.absOpp s).afterUp s (incident U s.opp.sign) w =
      (p.afterUp s (incident U s.opp.sign) w).absOpp s := by
  have h : ∀ d, ((p.absOpp s).afterUp s (incident U s.opp.sign) w).wall d =
      ((p.afterUp s (incident U s.opp.sign) w).absOpp s).wall d := fun d => by
    by_cases hd : d = s.opp
    · rw [hd, Profile.afterUp_wall_opp, absOpp_wall_opp, absOpp_wall_opp, Profile.afterUp_wall_opp]
      by_cases hreq : p.required s.opp
      · rw [if_pos (show (p.absOpp s).required s.opp from hreq), if_pos hreq]
        exact change_inSide (hp.1 s.opp) hU abs
      · rw [if_neg (show ¬ (p.absOpp s).required s.opp from hreq), if_neg hreq]
        show (⟨0, []⟩ : Wall) = ⟨|0|, []⟩
        rw [abs_zero]
    · have hds : d = s := by cases s <;> cases d <;> simp_all [Side.opp]
      rw [hds, Profile.afterUp_wall_self, absOpp_wall_side, Profile.afterUp_wall_self]
  exact congrArg (fun w => Profile.mk w p.one p.r) (funext h)

/-! ### 5. Borel versions of the boundary factor -/

/-- The reading of the wall coordinate `r` in the pocket of `c`, as a supremum over rationals. -/
def realInvRatProxy (s' : Side) (r : ℝ) (c : Curve) : ℝ :=
  sSup {q : ℝ | ∃ n : ℚ, (n : ℝ) = q ∧ 0 < (n : ℝ) ∧ wallRealCoord s' (n : ℝ) c ≤ r}

theorem measurable_realInvRatProxy (s' : Side) (r : ℝ) : Measurable (realInvRatProxy s' r) := by
  have heq : realInvRatProxy s' r =
      fun c => ((inSideCode s' (⟨0, [(r, 0)]⟩, c)).steps.getD 0 (0, 0)).1 := by
    funext c; rfl
  rw [heq]
  exact measurable_fst.comp ((N42_1ListCode.measurable_getD (0, 0) 0).comp
    (measurable_wall_steps.comp ((measurable_inSideCode s').comp (measurable_const.prodMk measurable_id))))

theorem realInvRatProxy_free {d : Side} {r : ℝ} {c : Curve} (hr : 0 < r) (hc : FreeChord d c) :
    realInvRatProxy d r c = d.sign * (incident c d.sign).realInv (d.sign * r) := by
  refine Eq.trans (realInvRatProxy_eq hr hc.1 hc.2.1 hc.2.2) ?_
  exact N14_1.abs_of_ray (incident_realInv_spec hc (sign_mul_mem_ray d hr)).1

/-- The boundary derivative as a limit of difference quotients. -/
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

theorem sideDProxy_eq {d : Side} {r : ℝ} {c : Curve} (hr : 0 < r) (hc : FreeChord d c) :
    sideDProxy d r c = sideD c (d.sign * r) := by
  have hx := sign_mul_mem_ray d hr
  obtain ⟨-, hq, -, -, -, -, -, hbase, -⟩ := incident_side_of_free hc.1 hc.2.1 hc.2.2
  obtain ⟨dq, -, hdq⟩ := N6_6.realInv_hasDerivAt hq (by rw [hbase]; exact ⟨_, hx, rfl⟩)
  have hq_ne : (incident c d.sign).realInv (d.sign * r) ≠ 0 := by
    have hm := (incident_realInv_spec hc hx).1
    intro h0; rw [h0] at hm; simp [Side.ray] at hm
  have hdiff : HasDerivAt (fun t : ℝ => realInvRatProxy d t c) dq r := by
    have hmul : HasDerivAt (fun t : ℝ => d.sign * t) d.sign r := by
      simpa using (hasDerivAt_id r).const_mul d.sign
    have h1 : HasDerivAt (fun t : ℝ => d.sign * (incident c d.sign).realInv (d.sign * t))
        (d.sign * (dq * d.sign)) r := (hdq.comp r hmul).const_mul d.sign
    have hcoef : d.sign * (dq * d.sign) = dq := by
      rw [mul_comm dq d.sign, ← mul_assoc, N4_5G.sign_sq, one_mul]
    rw [hcoef] at h1
    exact h1.congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioi_mem_nhds hr) fun t ht => realInvRatProxy_free ht hc)
  have ht0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      tendsto_one_div_add_atTop_nhds_zero_nat (Filter.Eventually.of_forall fun n => ?_)
    have h : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    exact h.ne'
  have hslope : Tendsto (fun n : ℕ => (1 / ((n : ℝ) + 1))⁻¹ *
      (realInvRatProxy d (r + 1 / ((n : ℝ) + 1)) c - realInvRatProxy d r c)) atTop (𝓝 dq) :=
    hdiff.tendsto_slope_zero.comp ht0
  have hP := realInvRatProxy_free hr hc
  have htend : Tendsto (fun n : ℕ =>
      |r * (realInvRatProxy d (r + 1 / ((n : ℝ) + 1)) c - realInvRatProxy d r c) /
        ((1 / ((n : ℝ) + 1)) * realInvRatProxy d r c)|)
      atTop (𝓝 |r / realInvRatProxy d r c * dq|) := by
    refine ((continuous_abs.tendsto _).comp (hslope.const_mul (r / realInvRatProxy d r c))).congr
      fun n => ?_
    show |r / realInvRatProxy d r c * ((1 / ((n : ℝ) + 1))⁻¹ *
      (realInvRatProxy d (r + 1 / ((n : ℝ) + 1)) c - realInvRatProxy d r c))| = _
    refine congrArg abs ?_
    rw [div_mul_eq_div_div]
    ring
  rw [sideDProxy, htend.limUnder_eq, (sideD_eq_of_free hc.1 hc.2.1 hc.2.2 hx).2, hdq.deriv, hP]
  simp only [abs_div, abs_mul, N14_1.abs_sign, one_mul]
  ring

/-- A Borel version of `Profile.factor`. -/
def factorProxy (p : Profile) (k : ℝ) (d : Side) (c : Curve) : ℝ :=
  if p.required d then
    (∏ i : (p.wall d).Idx, sideDProxy d ((p.wall d).pos i) c ^
      (hExponent k ((p.wall d).diff i) - hExponent k ((p.wall d).protectedDiff i))) *
    ∏ i : (p.wall d).Idx, ∏ j : (p.wall d).Idx, if i < j then
      (1 - |realInvRatProxy d ((p.wall d).pos i) c / realInvRatProxy d ((p.wall d).pos j) c|) ^
        (((p.wall d).diff i * (p.wall d).diff j -
          (p.wall d).protectedDiff i * (p.wall d).protectedDiff j) / (2 * k))
      else 1
  else 1

theorem measurable_factorProxy (p : Profile) (k : ℝ) (d : Side) :
    Measurable (factorProxy p k d) := by
  by_cases h : p.required d
  · have e : factorProxy p k d = fun c =>
        (∏ i : (p.wall d).Idx, sideDProxy d ((p.wall d).pos i) c ^
          (hExponent k ((p.wall d).diff i) - hExponent k ((p.wall d).protectedDiff i))) *
        ∏ i : (p.wall d).Idx, ∏ j : (p.wall d).Idx, if i < j then
          (1 - |realInvRatProxy d ((p.wall d).pos i) c / realInvRatProxy d ((p.wall d).pos j) c|) ^
            (((p.wall d).diff i * (p.wall d).diff j -
              (p.wall d).protectedDiff i * (p.wall d).protectedDiff j) / (2 * k))
          else 1 := funext fun c => if_pos h
    rw [e]
    have h1 : Measurable fun c : Curve => ∏ i : (p.wall d).Idx, sideDProxy d ((p.wall d).pos i) c ^
        (hExponent k ((p.wall d).diff i) - hExponent k ((p.wall d).protectedDiff i)) :=
      Finset.measurable_prod (M := ℝ) _ fun i _ => (measurable_sideDProxy d _).pow_const _
    have h2 : Measurable fun c : Curve => ∏ i : (p.wall d).Idx, ∏ j : (p.wall d).Idx,
        if i < j then
          (1 - |realInvRatProxy d ((p.wall d).pos i) c / realInvRatProxy d ((p.wall d).pos j) c|) ^
            (((p.wall d).diff i * (p.wall d).diff j -
              (p.wall d).protectedDiff i * (p.wall d).protectedDiff j) / (2 * k))
          else (1 : ℝ) := by
      refine Finset.measurable_prod (M := ℝ) _ fun i _ =>
        Finset.measurable_prod (M := ℝ) _ fun j _ => ?_
      by_cases hij : i < j
      · simp only [if_pos hij]
        exact (measurable_const.sub ((measurable_realInvRatProxy d _).div
          (measurable_realInvRatProxy d _)).abs).pow_const _
      · simp only [if_neg hij]
        exact measurable_const
    exact h1.mul h2
  · have e : factorProxy p k d = fun _ => 1 := funext fun c => if_neg h
    rw [e]; exact measurable_const

theorem factorProxy_eq {p : Profile} {k : ℝ} {d : Side} {c : Curve} (hp : p.valid)
    (hc : p.required d → FreeChord d c) : factorProxy p k d c = p.factor k d c := by
  by_cases h : p.required d
  · rw [factor_of_required h]
    refine Eq.trans (if_pos h) ?_
    have hF := hc h
    refine congrArg₂ (fun a b : ℝ => a * b) (Finset.prod_congr rfl fun i _ => ?_)
      (Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_)
    · rw [sideDProxy_eq ((hp.1 d).2 i) hF]
    · have hi := (hp.1 d).2 i
      have hj := (hp.1 d).2 j
      rw [sideRatio_eq_of_free hF.1 hF.2.1 hF.2.2 (sign_mul_mem_ray d hi) (sign_mul_mem_ray d hj),
        realInvRatProxy_free hi hF, realInvRatProxy_free hj hF,
        mul_div_mul_left _ _ (N4_5G.sign_ne d)]
  · rw [factor_of_free h]; exact if_neg h

/-- The Borel density of the reweighting. -/
def oppWeight (p : Profile) (k : ℝ) (s : Side) (c : Curve) : ℝ≥0∞ :=
  ENNReal.ofReal (factorProxy p k s.opp c)

theorem measurable_oppWeight (p : Profile) (k : ℝ) (s : Side) : Measurable (oppWeight p k s) :=
  ENNReal.measurable_ofReal.comp (measurable_factorProxy p k s.opp)

theorem factorProxy_of_middle {p : Profile} {k : ℝ} {c : Curve} (hp : p.valid)
    (hc : p.isMiddle c) (d : Side) : factorProxy p k d c = p.factor k d c :=
  factorProxy_eq hp fun h => freeChord_of_middle hc h

/-- The law of `p` is the law of `p.absOpp s` weighted by the opposite factor, up to a constant. -/
theorem ordinaryLaw_absOpp_withDensity {k : ℝ} {p : Profile} (s : Side) (hp : p.valid)
    (he : p.endsOK) (h72 : N7_2At k) :
    ∃ Z : ℝ≥0∞, Z ≠ 0 ∧ Z ≠ ⊤ ∧
      ((p.absOpp s).ordinaryLaw k).withDensity (oppWeight p k s) = Z • p.ordinaryLaw k := by
  have hp' := absOpp_valid hp s
  have he' := absOpp_endsOK hp he s
  obtain ⟨-, hae, hpos, -, hend⟩ := h72 p hp
  obtain ⟨-, hae', hpos', -, hend'⟩ := h72 (p.absOpp s) hp'
  have hlt := (hend he).1
  have hlt' := (hend' he').1
  have hQ : p.ordinaryLaw k = (p.weighted k univ)⁻¹ • p.weighted k :=
    (ordinaryLaw_of_n7_2 he (h72 p hp)).2.2.1
  have hQ' : (p.absOpp s).ordinaryLaw k =
      ((p.absOpp s).weighted k univ)⁻¹ • (p.absOpp s).weighted k :=
    (ordinaryLaw_of_n7_2 he' (h72 _ hp')).2.2.1
  rw [absOpp_reference hp k s] at hae'
  have hd' : AEMeasurable (fun c => ENNReal.ofReal ((p.absOpp s).density k c)) (p.reference k) := by
    refine ((measurable_factorProxy (p.absOpp s) k .left).mul
      (measurable_factorProxy (p.absOpp s) k .right)).ennreal_ofReal.aemeasurable.congr ?_
    filter_upwards [hae'] with c hc
    show ENNReal.ofReal (factorProxy _ k .left c * factorProxy _ k .right c) = _
    rw [factorProxy_of_middle hp' hc.1, factorProxy_of_middle hp' hc.1]
    rfl
  have hw : ((p.absOpp s).weighted k).withDensity (oppWeight p k s) = p.weighted k := by
    unfold Profile.weighted weight
    rw [absOpp_reference hp k s,
      ← withDensity_mul₀ hd' (measurable_oppWeight p k s).aemeasurable]
    refine withDensity_congr_ae ?_
    filter_upwards [hae, hae'] with c hc hc'
    show ENNReal.ofReal ((p.absOpp s).density k c) * oppWeight p k s c = _
    rw [oppWeight, factorProxy_of_middle hp hc.1, ← ENNReal.ofReal_mul hc'.2.le,
      ← density_eq_absOpp_mul hp k s c]
  refine ⟨((p.absOpp s).weighted k univ)⁻¹ * p.weighted k univ,
    mul_ne_zero (ENNReal.inv_ne_zero.2 hlt'.ne) hpos.ne',
    ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 hpos'.ne') hlt.ne, ?_⟩
  rw [hQ', withDensity_smul_measure, hw, hQ, smul_smul, mul_assoc,
    ENNReal.mul_inv_cancel hpos.ne' hlt.ne, mul_one]

/-! ### 6. Reweighting a disintegration -/

/-- A disintegration over the second coordinate survives a weight in the first coordinate. -/
theorem given_of_withDensity {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] [Nonempty X]
    {J J' : Measure (X × Y)} [IsFiniteMeasure J'] {W : X → ℝ≥0∞} (hW : Measurable W)
    {Z : ℝ≥0∞} (hZ0 : Z ≠ 0) (hZt : Z ≠ ⊤)
    (hJ : J'.withDensity (fun q => W q.1) = Z • J) {ν ν' : Y → Measure X}
    (hG : Given J' Prod.snd Prod.fst ν')
    (hν : ∀ᵐ y ∂J'.map Prod.snd, IsProbabilityMeasure (ν y) ∧
      ∃ z : ℝ≥0∞, z ≠ 0 ∧ z ≠ ⊤ ∧ (ν' y).withDensity W = z • ν y) :
    Given J Prod.snd Prod.fst ν := by
  obtain ⟨κ, hκM, hκν, hpair⟩ := N1_1.map_pair_eq_compProd hG
  haveI := hκM
  have hsw : Measurable fun q : X × Y => (q.2, q.1) := measurable_snd.prodMk measurable_fst
  have hW1 : Measurable fun q : X × Y => W q.1 := hW.comp measurable_fst
  let h : Y → ℝ≥0∞ := fun y => ∫⁻ x, W x ∂κ y
  have hhm : Measurable h := hW.lintegral_kernel
  let ν₁ : Y → Measure X := fun y => (h y)⁻¹ • (κ y).withDensity W
  have hν₁B : ∀ B, MeasurableSet B → ∀ y, ν₁ y B = (h y)⁻¹ * ∫⁻ x in B, W x ∂κ y := fun B hB y => by
    show ((h y)⁻¹ • (κ y).withDensity W) B = _
    rw [Measure.smul_apply, smul_eq_mul, withDensity_apply _ hB]
  have hIm : ∀ B, MeasurableSet B → Measurable fun y => ∫⁻ x in B, W x ∂κ y := fun B hB => by
    have h1 : Measurable fun y => ∫⁻ x, B.indicator W x ∂κ y := (hW.indicator hB).lintegral_kernel
    simpa only [lintegral_indicator hB] using h1
  have hν₁Bm : ∀ B, MeasurableSet B → Measurable fun y => ν₁ y B := fun B hB => by
    simp only [hν₁B B hB]
    exact hhm.inv.mul (hIm B hB)
  have hν₁m : Measurable ν₁ := Measure.measurable_of_measurable_coe _ hν₁Bm
  have hgood : ∀ᵐ y ∂J'.map Prod.snd,
      h y ≠ 0 ∧ h y ≠ ⊤ ∧ ν₁ y = ν y ∧ IsProbabilityMeasure (ν y) := by
    filter_upwards [hκν, hν] with y hy ⟨hP, z, hz0, hzt, hz⟩
    haveI := hP
    have hz' : (κ y).withDensity W = z • ν y := by rw [hy]; exact hz
    have hhz : h y = z := by
      have h1 : (κ y).withDensity W univ = (z • ν y) univ := by rw [hz']
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, Measure.smul_apply,
        measure_univ, smul_eq_mul, mul_one] at h1
      exact h1
    refine ⟨hhz ▸ hz0, hhz ▸ hzt, ?_, hP⟩
    show (h y)⁻¹ • (κ y).withDensity W = ν y
    rw [hhz, hz', smul_smul, ENNReal.inv_mul_cancel hz0 hzt, one_smul]
  have key : ∀ g : Y × X → ℝ≥0∞, Measurable g →
      Z * ∫⁻ q, g (q.2, q.1) ∂J = ∫⁻ y, ∫⁻ x, W x * g (y, x) ∂κ y ∂J'.map Prod.snd := fun g hg => by
    have hgW : Measurable fun r : Y × X => W r.2 * g r := (hW.comp measurable_snd).mul hg
    have hg1 : Measurable fun q : X × Y => g (q.2, q.1) := hg.comp hsw
    calc Z * ∫⁻ q, g (q.2, q.1) ∂J = ∫⁻ q, g (q.2, q.1) ∂(Z • J) := by
          rw [lintegral_smul_measure, smul_eq_mul]
      _ = ∫⁻ q, W q.1 * g (q.2, q.1) ∂J' := by
          rw [← hJ, lintegral_withDensity_eq_lintegral_mul _ hW1 hg1]; rfl
      _ = ∫⁻ r, W r.2 * g r ∂(J'.map fun q => (q.2, q.1)) := (lintegral_map hgW hsw).symm
      _ = _ := by rw [hpair, Measure.lintegral_compProd hgW]
  have hac : J ≪ J' := by
    have h1 : Z • J ≪ J' := hJ ▸ withDensity_absolutelyContinuous _ _
    exact (Measure.absolutelyContinuous_smul hZ0).trans h1
  have hgoodJ := (hac.map measurable_snd).ae_le hgood
  refine N20_0.given_kernel_congr (K := ν₁) ⟨measurable_snd.aemeasurable,
    measurable_fst.aemeasurable, hν₁m.aemeasurable, ?_, fun A B hA hB => ?_⟩ ?_
  · filter_upwards [hgoodJ] with y hy
    rw [hy.2.2.1]; exact hy.2.2.2
  · refine (ENNReal.mul_right_inj hZ0 hZt).1 ?_
    have hS : MeasurableSet {q : X × Y | q.2 ∈ A ∧ q.1 ∈ B} :=
      (measurable_snd hA).inter (measurable_fst hB)
    have e1 : J {q : X × Y | q.2 ∈ A ∧ q.1 ∈ B} =
        ∫⁻ q, (A ×ˢ B).indicator (fun _ => (1 : ℝ≥0∞)) (q.2, q.1) ∂J := by
      rw [← lintegral_indicator_one hS]
      refine lintegral_congr fun q => ?_
      by_cases hq : q.2 ∈ A ∧ q.1 ∈ B
      · rw [indicator_of_mem (show q ∈ {q : X × Y | q.2 ∈ A ∧ q.1 ∈ B} from hq),
          indicator_of_mem (show (q.2, q.1) ∈ A ×ˢ B from hq)]; rfl
      · rw [indicator_of_notMem (show q ∉ {q : X × Y | q.2 ∈ A ∧ q.1 ∈ B} from hq),
          indicator_of_notMem (show (q.2, q.1) ∉ A ×ˢ B from hq)]
    have e2 : ∫⁻ q in Prod.snd ⁻¹' A, ν₁ q.2 B ∂J =
        ∫⁻ q : X × Y, A.indicator (fun y => ν₁ y B) q.2 ∂J := by
      rw [← lintegral_indicator (measurable_snd hA)]
      rfl
    have k1 := key ((A ×ˢ B).indicator fun _ => 1) (measurable_const.indicator (hA.prod hB))
    have k2 := key (fun r => A.indicator (fun y => ν₁ y B) r.1)
      (((hν₁Bm B hB).indicator hA).comp measurable_fst)
    rw [e1, e2, k1]
    refine Eq.trans (lintegral_congr_ae ?_) k2.symm
    filter_upwards [hgood] with y hy
    by_cases hyA : y ∈ A
    · have a1 : ∫⁻ x, W x * (A ×ˢ B).indicator (fun _ => 1) (y, x) ∂κ y = ∫⁻ x in B, W x ∂κ y := by
        rw [← lintegral_indicator hB]
        refine lintegral_congr fun x => ?_
        by_cases hx : x ∈ B
        · rw [indicator_of_mem (show (y, x) ∈ A ×ˢ B from ⟨hyA, hx⟩), indicator_of_mem hx, mul_one]
        · rw [indicator_of_notMem (show (y, x) ∉ A ×ˢ B from fun h => hx h.2),
            indicator_of_notMem hx, mul_zero]
      rw [a1]
      show _ = ∫⁻ x, W x * A.indicator (fun y => ν₁ y B) y ∂κ y
      rw [lintegral_mul_const _ hW, indicator_of_mem hyA, hν₁B B hB]
      show _ = h y * _
      rw [← mul_assoc, ENNReal.mul_inv_cancel hy.1 hy.2.1, one_mul]
    · have a1 : ∀ x, W x * (A ×ˢ B).indicator (fun _ => 1) (y, x) = 0 := fun x => by
        rw [indicator_of_notMem (show (y, x) ∉ A ×ˢ B from fun h => hyA h.1), mul_zero]
      have a2 : ∀ x, W x * A.indicator (fun y => ν₁ y B) (y, x).1 = 0 := fun x => by
        rw [indicator_of_notMem (show (y, x).1 ∉ A from hyA), mul_zero]
      simp only [a1, a2]
  · filter_upwards [hgoodJ] with y hy using hy.2.2.1

theorem withDensity_compProd_fst {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} [SFinite μ] {κ : Kernel X Y} [IsSFiniteKernel κ] {W : X → ℝ≥0∞}
    (hW : Measurable W) :
    (μ ⊗ₘ κ).withDensity (fun q => W q.1) = (μ.withDensity W) ⊗ₘ κ := by
  have hW1 : Measurable fun q : X × Y => W q.1 := hW.comp measurable_fst
  refine Measure.ext fun S hS => ?_
  rw [withDensity_apply _ hS, ← lintegral_indicator hS,
    Measure.lintegral_compProd (hW1.indicator hS), Measure.compProd_apply hS,
    lintegral_withDensity_eq_lintegral_mul _ hW (Kernel.measurable_kernel_prodMk_left hS)]
  refine lintegral_congr fun x => ?_
  have h1 : (fun y => S.indicator (fun q : X × Y => W q.1) (x, y)) =
      (Prod.mk x ⁻¹' S).indicator fun _ => W x := by
    funext y
    by_cases h : (x, y) ∈ S
    · rw [indicator_of_mem h, indicator_of_mem (show y ∈ Prod.mk x ⁻¹' S from h)]
    · rw [indicator_of_notMem h, indicator_of_notMem (show y ∉ Prod.mk x ⁻¹' S from h)]
  rw [h1, lintegral_indicator (measurable_prodMk_left hS), setLIntegral_const]
  rfl

theorem withDensity_map_eq {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X}
    {T : X → Y} (hT : Measurable T) {W : Y → ℝ≥0∞} (hW : Measurable W) :
    (μ.map T).withDensity W = (μ.withDensity fun x => W (T x)).map T := by
  refine Measure.ext fun A hA => ?_
  rw [withDensity_apply _ hA, setLIntegral_map hA hW hT, Measure.map_apply hT hA,
    withDensity_apply _ (hT hA)]

/-! ### 7. Reduction of the exchange to a repelling opposite side -/

/-- The scale of the opposite factor in the pocket of `U`. -/
def oppFactorScale (p : Profile) (k : ℝ) (s : Side) (U : Curve) : ℝ :=
  if p.required s.opp then wallScale (p.wall s.opp) k s.opp U else 1

theorem oppFactorScale_pos {p : Profile} {k : ℝ} {s : Side} {U : Curve} (hp : p.valid)
    (hU : FreeChord s.opp U) : 0 < oppFactorScale p k s U := by
  unfold oppFactorScale
  split_ifs
  · exact wallScale_pos (hp.1 s.opp) hU
  · exact one_pos

theorem factor_opp_map_incident {p : Profile} (k : ℝ) {s : Side} {U M' : Curve} (w : Wall)
    (hp : p.valid) (hU : FreeChord s.opp U) (hM' : p.required s.opp → FreeChord s.opp M') :
    p.factor k s.opp (M'.map (incident U s.opp.sign).chart) =
      oppFactorScale p k s U *
        (p.afterUp s (incident U s.opp.sign) w).factor k s.opp M' := by
  by_cases h : p.required s.opp
  · rw [factor_of_required h, factor_of_required (p := p.afterUp s (incident U s.opp.sign) w) h,
      Profile.afterUp_wall_opp, if_pos h, oppFactorScale, if_pos h]
    exact wallFactor_map (hp.1 s.opp) k hU (hM' h)
  · rw [factor_of_free h, factor_of_free (p := p.afterUp s (incident U s.opp.sign) w) h,
      oppFactorScale, if_neg h, one_mul]

/-- The upward exchange for profiles whose opposite side repels the ambient pass. -/
def UpExchangeOppPosAt (k : ℝ) : Prop :=
  ∀ (p : Profile) (s : Side), p.valid → p.endsOK → p.required s →
    (∀ r : ℝ, 0 ≤ r → avoid k < (ambientWord p k s).cum s.opp r) →
    ∀ (J_up : Measure (Curve × Curve)), IsProbabilityMeasure J_up →
      J_up.map Prod.fst = p.ordinaryLaw k →
      Given J_up Prod.fst Prod.snd (fun M => (bufferedWalks k s (p.wall s) M).map Prod.fst) →
      Given J_up Prod.snd Prod.fst (fun U => inChart (incident U s.opp.sign).chart
        ((p.afterUp s (incident U s.opp.sign) (physRemaining s (p.wall s) U)).ordinaryLaw k))

/-- The middle law read in the pocket of `U`, weighted by the opposite factor. -/
theorem pocket_reweight {k : ℝ} {p : Profile} {s : Side} {U : Curve} (hp : p.valid)
    (he : p.endsOK) (hs : p.required s) (h72 : N7_2At k) (hUp : UpProps s (p.wall s) U) :
    IsProbabilityMeasure (inChart (incident U s.opp.sign).chart
      ((p.afterUp s (incident U s.opp.sign) (physRemaining s (p.wall s) U)).ordinaryLaw k)) ∧
    ∃ z : ℝ≥0∞, z ≠ 0 ∧ z ≠ ⊤ ∧
      (inChart (incident U s.opp.sign).chart
        (((p.absOpp s).afterUp s (incident U s.opp.sign)
          (physRemaining s ((p.absOpp s).wall s) U)).ordinaryLaw k)).withDensity
            (oppWeight p k s) =
      z • inChart (incident U s.opp.sign).chart
        ((p.afterUp s (incident U s.opp.sign) (physRemaining s (p.wall s) U)).ordinaryLaw k) := by
  have hU := hUp.1
  obtain ⟨hv₁, he₁⟩ := afterUp_good hp he hs hUp
  rw [absOpp_wall_side, absOpp_afterUp hp hU]
  generalize hq₁ : p.afterUp s (incident U s.opp.sign) (physRemaining s (p.wall s) U) = p₁
    at hv₁ he₁ ⊢
  have hreq₁ : p.required s.opp → p₁.required s.opp := fun h => by rw [← hq₁]; exact h
  obtain ⟨-, -, -, hP₁, hmid₁⟩ := ordinaryLaw_of_n7_2 he₁ (h72 p₁ hv₁)
  obtain ⟨-, -, -, hP₁', hmid₁'⟩ :=
    ordinaryLaw_of_n7_2 (absOpp_endsOK hv₁ he₁ s) (h72 _ (absOpp_valid hv₁ s))
  haveI := hP₁
  haveI := hP₁'
  have hT : Measurable fun c : Curve => pocketTransport s U c :=
    (measurable_pocketTransport s).comp measurable_prodMk_left
  have hin : ∀ μ : Measure Curve, (∀ᵐ c ∂μ, halfChord c) →
      inChart (incident U s.opp.sign).chart μ = μ.map fun c => pocketTransport s U c :=
    fun μ hμ => Measure.map_congr (hμ.mono fun c hc =>
      (pocketTransport_eq hU.1 hU.2.1 hU.2.2 hc).symm)
  rw [hin _ (hmid₁.mono fun c hc => hc.1), hin _ (hmid₁'.mono fun c hc => hc.1)]
  obtain ⟨Z, hZ0, hZt, hZ⟩ := ordinaryLaw_absOpp_withDensity s hv₁ he₁ h72
  have hS := oppFactorScale_pos (k := k) hp hU
  refine ⟨(Measure.isProbabilityMeasure_map_iff hT.aemeasurable).2 inferInstance,
    ENNReal.ofReal (oppFactorScale p k s U) * Z,
    mul_ne_zero (ENNReal.ofReal_pos.2 hS).ne' hZ0,
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hZt, ?_⟩
  have hW : (fun c => oppWeight p k s (pocketTransport s U c)) =ᵐ[(p₁.absOpp s).ordinaryLaw k]
      ENNReal.ofReal (oppFactorScale p k s U) • oppWeight p₁ k s := by
    filter_upwards [hmid₁'] with c hc
    have hfree : p.required s.opp → FreeChord s.opp c := fun h =>
      freeChord_of_middle hc (show (p₁.absOpp s).required s.opp from hreq₁ h)
    have hfree₁ : p₁.required s.opp → FreeChord s.opp c := fun h =>
      freeChord_of_middle hc (show (p₁.absOpp s).required s.opp from h)
    have h1 := factor_opp_map_incident k (physRemaining s (p.wall s) U) hp hU hfree
    rw [hq₁] at h1
    show ENNReal.ofReal (factorProxy p k s.opp (pocketTransport s U c)) =
      ENNReal.ofReal (oppFactorScale p k s U) * ENNReal.ofReal (factorProxy p₁ k s.opp c)
    rw [pocketTransport_eq hU.1 hU.2.1 hU.2.2 hc.1,
      factorProxy_eq hp fun h => (sideD_sideRatio_map_incident hU (hfree h)).1,
      factorProxy_eq hv₁ hfree₁, h1, ENNReal.ofReal_mul hS.le]
  rw [withDensity_map_eq hT (measurable_oppWeight p k s), withDensity_congr_ae hW,
    withDensity_smul _ (measurable_oppWeight p₁ k s), hZ, smul_smul,
    Measure.map_smul _ hT.aemeasurable]

/-- The upward exchange with a repelling opposite side gives the upward exchange. -/
theorem upExchange_of_oppPos {k : ℝ} (hk : ordinary k) (h72 : N7_2At k) (h73 : N7_3At k)
    (hOpp : UpExchangeOppPosAt k) : UpExchangeAt k := by
  intro p s hp he hs u_rem J hJP hJfst hJG qU
  haveI := hJP
  have hp' := absOpp_valid hp s
  have he' := absOpp_endsOK hp he s
  have hs' : (p.absOpp s).required s := hs
  have hu := hp.1 s
  have hsamp : Sampler sampleStage := (h73 s (p.wall s) hu).1
  let K : Kernel Curve Curve :=
    ⟨fun M => upWalkCode k hk.1 s (p.wall s, M),
      (measurable_upWalkCode hk.1 s hsamp).comp measurable_prodMk_left⟩
  haveI : IsMarkovKernel K := ⟨fun M => isProbabilityMeasure_upWalkCode hk.1 s hsamp _⟩
  obtain ⟨-, -, -, hP, hmid⟩ := ordinaryLaw_of_n7_2 he (h72 p hp)
  obtain ⟨-, -, -, hP', hmid'⟩ := ordinaryLaw_of_n7_2 he' (h72 _ hp')
  haveI := hP
  haveI := hP'
  have hf : ∀ᵐ M ∂p.ordinaryLaw k, FreeChord s M := hmid.mono fun M h => freeChord_of_middle h hs
  have hf' : ∀ᵐ M ∂(p.absOpp s).ordinaryLaw k, FreeChord s M :=
    hmid'.mono fun M h => freeChord_of_middle h hs'
  have hK : ∀ M, FreeChord s M → K M = (bufferedWalks k s (p.wall s) M).map Prod.fst :=
    fun M hM => upWalkCode_eq hk hu h73 hM.1 hM.2.1 hM.2.2
  have hup : ∀ μ : Measure Curve, IsProbabilityMeasure μ → (∀ᵐ M ∂μ, FreeChord s M) →
      ∀ᵐ U ∂(μ ⊗ₘ K).map Prod.snd, UpProps s (p.wall s) U := fun μ hμ hμf => by
    haveI := hμ
    have hset := measurableSet_upProps s (p.wall s)
    refine (ae_map_iff measurable_snd.aemeasurable hset).2 ?_
    refine Measure.ae_compProd_of_ae_ae (measurable_snd hset) ?_
    filter_upwards [hμf] with M hM
    show ∀ᵐ U ∂K M, UpProps s (p.wall s) U
    rw [hK M hM]
    exact (ae_map_iff measurable_fst.aemeasurable hset).2 (bufferedWalks_upProps hk hu h73 hM)
  have hJK : J = p.ordinaryLaw k ⊗ₘ K := by
    have h1 : Given (p.ordinaryLaw k ⊗ₘ K) Prod.fst Prod.snd
        (fun M => (bufferedWalks k s (p.wall s) M).map Prod.fst) := by
      refine N20_0.given_kernel_congr given_of_compProd ?_
      have h2 : (p.ordinaryLaw k ⊗ₘ K).map Prod.fst = p.ordinaryLaw k := Measure.fst_compProd _ _
      rw [h2]
      exact hf.mono hK
    exact joint_eq_of_fst_and_given
      (hJfst.trans (Measure.fst_compProd (p.ordinaryLaw k) K).symm) hJG h1
  have hue := he s hs
  refine ⟨?_, ?_⟩
  · rw [hJK]
    filter_upwards [hup _ hP hf] with U h
    exact ⟨h.1.1, h.1.2.1, h.1.2.2, h.2.1.1, h.2.2.1 hue, h.2.2.2.1 hue, h.2.2.2.2.1, h.2.2.2.2.2⟩
  · have hfst' : ((p.absOpp s).ordinaryLaw k ⊗ₘ K).map Prod.fst = (p.absOpp s).ordinaryLaw k :=
      Measure.fst_compProd _ _
    have hG' := hOpp (p.absOpp s) s hp' he' hs'
      (fun r hr => absOpp_ambient_cum_opp_gt_avoid hk hp r hr)
      ((p.absOpp s).ordinaryLaw k ⊗ₘ K) inferInstance hfst' (by
        refine N20_0.given_kernel_congr given_of_compProd ?_
        rw [hfst', absOpp_wall_side]
        exact hf'.mono hK)
    obtain ⟨Z, hZ0, hZt, hZ⟩ := ordinaryLaw_absOpp_withDensity s hp he h72
    refine given_of_withDensity (measurable_oppWeight p k s) hZ0 hZt ?_ hG' ?_
    · rw [withDensity_compProd_fst (measurable_oppWeight p k s), hZ, hJK,
        Measure.compProd_smul_left]
    · exact (hup _ hP' hf').mono fun U h => pocket_reweight hp he hs h72 h

end IGBlueprint.Lib.N7_4
