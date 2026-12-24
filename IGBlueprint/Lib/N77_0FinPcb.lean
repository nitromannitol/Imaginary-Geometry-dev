import IGBlueprint.Lib.N77_0FinPca

/-!
# Node 77.0: `Pieces`, part 2: the observation of a good curve

From `77.0/PiecesCheck.lean` of the other group, with its text, names and name space.
-/

set_option autoImplicit false
noncomputable section Nc_Pieces3
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal Real

namespace IGBlueprint.QConst
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N77_5RayCode IGBlueprint.Lib.N77_5RayMeas
open IGBlueprint.Lib.N36_2Fin (NC)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] IGBlueprint.curveTopology

local instance : BorelSpace Sph := ⟨rfl⟩

/-! ### The other end of a good curve -/

theorem invert_invert' (x : Sph) : invert (invert x) = x := by
  induction x using OnePoint.rec with
  | infty =>
    exact (congrArg invert IGBlueprint.Lib.SphereTopology.invert_pole).trans
      IGBlueprint.Lib.SphereTopology.invert_pt_zero
  | coe w =>
    show invert (invert (pt w)) = pt w
    by_cases h : w = 0
    · rw [h, IGBlueprint.Lib.SphereTopology.invert_pt_zero,
        IGBlueprint.Lib.SphereTopology.invert_pole]
    · rw [IGBlueprint.Lib.SphereTopology.invert_pt_of_ne h,
        IGBlueprint.Lib.SphereTopology.invert_pt_of_ne (inv_ne_zero h), inv_inv]

/-- Both ends of the curve are good. -/
structure GoodCurve (A : Curve) : Prop where
  proper : A ∈ properCurves
  ahead : stubGeometry A
  behind : stubGeometry (invertedReverse A)

theorem GoodCurve.proper' {A : Curve} (g : GoodCurve A) : invertedReverse A ∈ properCurves :=
  proper_invertedReverse g.proper

/-- The argument of the curve. -/
def argOf (A : Curve) : ℝ → ℝ := Classical.epsilon A.argLift

theorem argOf_spec {A : Curve} (hA : A ∈ properCurves) : A.argLift (argOf A) :=
  Classical.epsilon_spec (exists_argLift hA)

/-- The argument along the ray. -/
def rayArg (A : Curve) (r : ℝ) : ℝ := argOf A ((coordinateRay A).capTime A r)

theorem rayArg_lift {A : Curve} (hA : A ∈ properCurves) (h : stubGeometry A) :
    IsLift (coordinateRay A).η (rayArg A) := ray_lift hA h

theorem value_run {A : Curve} (hA : A ∈ properCurves) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    pt (value (A.run t)) = A.run t := by
  have h := ((argOf_spec hA).2 t ht).1
  revert h
  induction A.run t using OnePoint.rec with
  | infty => exact fun h => absurd rfl h
  | coe z => exact fun _ => rfl

theorem two_ends {A : Curve} (hA : A ∈ properCurves) :
    ∃ e : unitInterval ≃o unitInterval,
      (∀ t : unitInterval, (invertedReverse A).run (e t) = invert (A.run (1 - t))) ∧
      ∃ k : ℤ, ∀ x ∈ Ioo (0:ℝ) 1,
        argOf (invertedReverse A) (isoR e x) + argOf A (1 - x) = k * fullTurn := by
  obtain ⟨e, he⟩ := invertedReverse_run (proper_ne hA)
  refine ⟨e, he, ?_⟩
  have hB := proper_invertedReverse hA
  have hθA := argOf_spec hA
  have hθB := argOf_spec hB
  set h : ℝ → ℝ := fun x => argOf (invertedReverse A) (isoR e x) + argOf A (1 - x) with hh
  have hIoo : ∀ x ∈ Ioo (0:ℝ) 1, isoR e x ∈ Ioo (0:ℝ) 1 ∧ 1 - x ∈ Ioo (0:ℝ) 1 := by
    intro x hx
    have h1 := iso_mem_Ioo e (t := ⟨x, hx.1.le, hx.2.le⟩) hx
    have h2 : isoR e x = e ⟨x, hx.1.le, hx.2.le⟩ := isoR_coe e ⟨x, hx.1.le, hx.2.le⟩
    exact ⟨h2 ▸ h1, by linarith [hx.2], by linarith [hx.1]⟩
  have hint : ∀ x ∈ Ioo (0:ℝ) 1, ∃ n : ℤ, h x = n * fullTurn := by
    intro x hx
    have hx' : x ∈ unitInterval := Ioo_subset_Icc_self hx
    have h2 : isoR e x = e ⟨x, hx'⟩ := isoR_coe e ⟨x, hx'⟩
    obtain ⟨hne, hv⟩ := value_ne hθA (hIoo x hx).2
    obtain ⟨-, hv'⟩ := value_ne hθB (hIoo x hx).1
    set w := value (A.run (1 - x)) with hw
    have hB' : value ((invertedReverse A).run (isoR e x)) = w⁻¹ := by
      rw [h2, he ⟨x, hx'⟩]
      change value (invert (A.run (1 - x))) = w⁻¹
      rw [← value_run hA (hIoo x hx).2, ← hw, invert_pt, if_neg hne]
      rfl
    rw [hB'] at hv'
    have hnw : (‖w‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.2 hne).ne'
    have h1 : cis (h x) = 1 := by
      have e2 : cis (h x) = cis (argOf (invertedReverse A) (isoR e x)) * cis (argOf A (1 - x)) := by
        unfold cis
        rw [← Complex.exp_add, hh]
        congr 1
        push_cast
        ring
      have e1 : ((‖w‖ : ℂ) * cis (argOf A (1 - x))) *
          ((‖w⁻¹‖ : ℂ) * cis (argOf (invertedReverse A) (isoR e x))) = 1 := by
        rw [← hv, ← hv']
        exact mul_inv_cancel₀ hne
      rw [norm_inv, Complex.ofReal_inv] at e1
      rw [e2, ← e1]
      field_simp
    unfold cis at h1
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h1
    refine ⟨n, ?_⟩
    have := congrArg Complex.im hn
    simpa [fullTurn] using this
  have hcont : ContinuousOn h (Ioo (0:ℝ) 1) := by
    have hiso : Continuous (isoR e) := by
      unfold isoR
      exact continuous_subtype_val.comp (e.toHomeomorph.continuous.comp continuous_projIcc)
    exact (hθB.1.comp hiso.continuousOn fun x hx => (hIoo x hx).1).add
      (hθA.1.comp (continuousOn_const.sub continuousOn_id) fun x hx => (hIoo x hx).2)
  have hhalf : (1/2 : ℝ) ∈ Ioo (0:ℝ) 1 := by norm_num
  obtain ⟨k, hk⟩ := hint _ hhalf
  refine ⟨k, fun x hx => ?_⟩
  obtain ⟨n, hn⟩ := hint x hx
  by_contra hne
  have hnk : n ≠ k := fun e' => hne (show h x = k * fullTurn by rw [hn, e'])
  have hsub : uIcc (1/2 : ℝ) x ⊆ Ioo (0:ℝ) 1 := ordConnected_Ioo.uIcc_subset hhalf hx
  have hivt := intermediate_value_uIcc (hcont.mono hsub)
  obtain ⟨y, hy, m, hm⟩ : ∃ y, h y ∈ uIcc (h (1/2)) (h x) ∧ ∃ m : ℤ, h y = m * fullTurn + π := by
    have hT := fullTurn_pos
    have hπ : fullTurn = 2 * π := rfl
    have hπ0 := Real.pi_pos
    have key : (k:ℝ) * fullTurn + π ∈ uIcc (h (1/2)) (h x) ∨
        (n:ℝ) * fullTurn + π ∈ uIcc (h (1/2)) (h x) := by
      rw [hk, hn]
      rcases lt_or_gt_of_ne hnk with hlt | hlt
      · right
        have : (n:ℝ) + 1 ≤ k := by exact_mod_cast hlt
        rw [mem_uIcc]
        right
        exact ⟨by linarith, by nlinarith⟩
      · left
        have : (k:ℝ) + 1 ≤ n := by exact_mod_cast hlt
        rw [mem_uIcc]
        left
        exact ⟨by linarith, by nlinarith⟩
    rcases key with h1 | h1
    · obtain ⟨y, -, hy⟩ := hivt h1
      exact ⟨y, hy ▸ h1, k, hy⟩
    · obtain ⟨y, -, hy⟩ := hivt h1
      exact ⟨y, hy ▸ h1, n, hy⟩
  obtain ⟨z, hz, hzy⟩ := hivt hy
  obtain ⟨j, hj⟩ := hint z (hsub hz)
  have h1 : (j:ℝ) * fullTurn = m * fullTurn + π := by rw [← hj, hzy, hm]
  have h2 : ((2 * (j - m) : ℤ) : ℝ) = ((1:ℤ):ℝ) := by
    have hπ : fullTurn = 2 * π := rfl
    rw [hπ] at h1
    have : ((2:ℝ) * (j - m) - 1) * π = 0 := by linear_combination h1
    rcases mul_eq_zero.1 this with h3 | h3
    · push_cast
      linear_combination h3
    · exact absurd h3 Real.pi_ne_zero
  have h3 : 2 * (j - m) = 1 := by exact_mod_cast h2
  omega

/-- The curve time at which the stub of the other end at level `t` starts. -/
def tau (A : Curve) (t : ℝ) : ℝ :=
  sSup {u | u ∈ unitInterval ∧ A.part u 1 = invertedReverse (orderedPrefix (invertedReverse A) t)}

theorem part_reverse {A : Curve} (hA : A ∈ properCurves) (e : unitInterval ≃o unitInterval)
    (he : ∀ t : unitInterval, (invertedReverse A).run (e t) = invert (A.run (1 - t)))
    {c : ℝ} (hc : c ∈ Ioo (0:ℝ) 1) :
    A.part (1 - isoR e.symm c) 1 = invertedReverse ((invertedReverse A).part 0 c) := by
  set B := invertedReverse A with hB
  have hr : Continuous A.run := N17_2Window.continuous_run A
  have hrB : Continuous B.run := N17_2Window.continuous_run B
  set x := isoR e.symm c with hx
  have hx0 : x ∈ Ioo (0:ℝ) 1 := by
    have h1 := iso_mem_Ioo e.symm (t := ⟨c, hc.1.le, hc.2.le⟩) hc
    have h2 : x = e.symm ⟨c, hc.1.le, hc.2.le⟩ := isoR_coe e.symm ⟨c, hc.1.le, hc.2.le⟩
    exact h2 ▸ h1
  have hrun : ∀ y ∈ unitInterval, B.run y = invert (A.run (1 - isoR e.symm y)) := by
    intro y hy
    have h1 := he (e.symm ⟨y, hy⟩)
    rw [e.apply_symm_apply] at h1
    rw [show isoR e.symm y = e.symm ⟨y, hy⟩ from isoR_coe e.symm ⟨y, hy⟩]
    exact h1
  have hcu : ∀ s ∈ unitInterval, c * s ∈ unitInterval := fun s hs =>
    ⟨mul_nonneg hc.1.le hs.1, mul_le_one₀ hc.2.le hs.1 hs.2⟩
  have h1 : B.part 0 c = Curve.ofFun (fun s => B.run (c * s)) := by
    unfold Curve.part
    congr 1
    funext s
    rw [sub_zero, zero_add]
  have hc1 : Continuous fun s => B.run (c * s) := hrB.comp (continuous_const.mul continuous_id)
  have hc2 : Continuous fun s => B.run (c * (1 - s)) :=
    hrB.comp (continuous_const.mul (continuous_const.sub continuous_id))
  have h2 : invertedReverse (B.part 0 c) = Curve.ofFun (fun s => invert (B.run (c * (1 - s)))) := by
    unfold invertedReverse
    rw [h1, N27_5.ofFun_reverse hc1.continuousOn]
    exact N27_5.map_ofFun_on hc2.continuousOn isCompact_univ
      Lib.SphereTopology.continuous_invert.continuousOn (mapsTo_univ _ _)
  have h3 : A.part (1 - x) 1 = Curve.ofFun (fun s => A.run ((1 - x) + x * s)) := by
    unfold Curve.part
    congr 1
    funext s
    rw [sub_sub_cancel]
  set ρ : ℝ → ℝ := fun s => (x - isoR e.symm (c * (1 - s))) / x with hρ
  have hle : ∀ s ∈ unitInterval, isoR e.symm (c * (1 - s)) ≤ x := by
    intro s hs
    refine isoR_mono e.symm ?_
    have := mul_le_of_le_one_right hc.1.le (show 1 - s ≤ 1 by linarith [hs.1])
    exact this
  have hρmap : ∀ s ∈ unitInterval, ρ s ∈ unitInterval := fun s hs =>
    ⟨div_nonneg (sub_nonneg.2 (hle s hs)) hx0.1.le,
      (div_le_one hx0.1).2 (by have := (isoR_mem e.symm (c * (1 - s))).1; linarith)⟩
  have hiso : Continuous (isoR e.symm) := by
    unfold isoR
    exact continuous_subtype_val.comp (e.symm.toHomeomorph.continuous.comp continuous_projIcc)
  have hρc : Continuous ρ := (continuous_const.sub (hiso.comp
    (continuous_const.mul (continuous_const.sub continuous_id)))).div_const _
  have hρm : MonotoneOn ρ unitInterval := fun a _ b _ hab =>
    div_le_div_of_nonneg_right (sub_le_sub_left (isoR_mono e.symm
      (mul_le_mul_of_nonneg_left (sub_le_sub_left hab 1) hc.1.le)) x) hx0.1.le
  have hρ0 : ρ 0 = 0 := by simp only [hρ, sub_zero, mul_one, ← hx, sub_self, zero_div]
  have hρ1 : ρ 1 = 1 := by
    simp only [hρ, sub_self, mul_zero, isoR_zero, sub_zero, div_self hx0.1.ne']
  have hF : Continuous fun s => A.run ((1 - x) + x * s) :=
    hr.comp (continuous_const.add (continuous_const.mul continuous_id))
  have h4 := IGBlueprint.Lib.StrongMarkov.ofFun_comp' hF.continuousOn hρmap hρc.continuousOn hρm hρ0 hρ1
  rw [h2, h3, ← h4]
  refine IGBlueprint.Lib.N17_2Chart.ofFun_congr fun u => ?_
  obtain ⟨s, hs⟩ := u
  change A.run ((1 - x) + x * ρ s) = invert (B.run (c * (1 - s)))
  have hs' : 1 - s ∈ unitInterval := ⟨by linarith [hs.2], by linarith [hs.1]⟩
  rw [hrun _ (hcu _ hs'), invert_invert']
  congr 1
  simp only [hρ]
  rw [mul_div_cancel₀ _ hx0.1.ne']
  ring

theorem tau_spec {A : Curve} (g : GoodCurve A) (e : unitInterval ≃o unitInterval)
    (he : ∀ t : unitInterval, (invertedReverse A).run (e t) = invert (A.run (1 - t))) (t : ℝ) :
    tau A t = 1 - isoR e.symm ((coordinateRay (invertedReverse A)).capTime (invertedReverse A) t) ∧
    tau A t ∈ Ioo (0:ℝ) 1 ∧
    A.run (tau A t) = invert (pt ((coordinateRay (invertedReverse A)).η t)) ∧
    (singleTip (invertedReverse A) t → outerTime A t = tau A t) := by
  set B := invertedReverse A with hB
  have hBp : B ∈ properCurves := g.proper'
  set c := (coordinateRay B).capTime B t with hc
  have hcI : c ∈ Ioo (0:ℝ) 1 := N77_5RayMeas.capTime_mem g.behind t
  set x := isoR e.symm c with hx
  have hxc : x = e.symm ⟨c, hcI.1.le, hcI.2.le⟩ := isoR_coe e.symm ⟨c, hcI.1.le, hcI.2.le⟩
  have hx0 : x ∈ Ioo (0:ℝ) 1 := by
    have h1 := iso_mem_Ioo e.symm (t := ⟨c, hcI.1.le, hcI.2.le⟩) hcI
    exact hxc ▸ h1
  have hrun : A.run (1 - x) = invert (pt ((coordinateRay B).η t)) := by
    have h1 := he (e.symm ⟨c, hcI.1.le, hcI.2.le⟩)
    rw [e.apply_symm_apply, ← hxc] at h1
    change B.run c = _ at h1
    rw [run_cap hBp g.behind t] at h1
    rw [h1, invert_invert']
  have hpart : A.part (1 - x) 1 = invertedReverse (orderedPrefix B t) := by
    rw [← part_cap hBp g.behind t, ← hc]
    exact part_reverse g.proper e he hcI
  have hτI : 1 - x ∈ Ico (0:ℝ) 1 := ⟨by linarith [hx0.2], by linarith [hx0.1]⟩
  have htau : tau A t = 1 - x := by
    have hset : {u | u ∈ unitInterval ∧ A.part u 1 = invertedReverse (orderedPrefix B t)} =
        {1 - x} := by
      refine Subset.antisymm (fun u hu => ?_)
        (singleton_subset_iff.2 ⟨⟨hτI.1, hτI.2.le⟩, hpart⟩)
      have hu1 : u ≠ 1 := by
        rintro rfl
        have h1 := congrArg Curve.start (hu.2.trans hpart.symm)
        rw [N31_6.start_part, N31_6.start_part, hrun, show A.run 1 = pole from g.proper.2.1,
          invert_pt, if_neg (eta_ne hBp g.behind t)] at h1
        exact OnePoint.coe_ne_infty _ h1.symm
      exact part_right_inj (nc_of_proper g.proper) ⟨hu.1.1, lt_of_le_of_ne hu.1.2 hu1⟩ hτI
        (hu.2.trans hpart.symm)
    unfold tau
    rw [← hB, hset, csSup_singleton]
  refine ⟨htau, htau ▸ ⟨by linarith [hx0.2], by linarith [hx0.1]⟩, htau ▸ hrun, fun hs => ?_⟩
  have htimes : A.times (invert (pt ((coordinateRay B).η t))) = {1 - x} := by
    refine Subset.antisymm (fun u hu => ?_) (singleton_subset_iff.2 ⟨⟨hτI.1, hτI.2.le⟩, hrun⟩)
    have hu' : 1 - u ∈ unitInterval := ⟨by linarith [hu.1.2], by linarith [hu.1.1]⟩
    have h1 := he ⟨1 - u, hu'⟩
    change B.run (e ⟨1 - u, hu'⟩) = invert (A.run (1 - (1 - u))) at h1
    rw [sub_sub_cancel, hu.2, invert_invert'] at h1
    have h2 : ((e ⟨1 - u, hu'⟩ : unitInterval) : ℝ) ∈ B.times (pt ((coordinateRay B).η t)) :=
      ⟨(e _).2, h1⟩
    rw [show B.times (pt ((coordinateRay B).η t)) = {c} from hs] at h2
    have h3 : e ⟨1 - u, hu'⟩ = ⟨c, hcI.1.le, hcI.2.le⟩ := Subtype.ext h2
    have h4 := congrArg (fun z => ((e.symm z : unitInterval) : ℝ)) h3
    simp only [e.symm_apply_apply] at h4
    rw [← hxc] at h4
    exact show u = 1 - x by linarith
  rw [htau]
  unfold outerTime Curve.firstTime
  rw [← hB]
  have hS : {s ∈ unitInterval | A.run s ∈ ({invert (pt ((coordinateRay B).η t))} : Set Sph)} =
      {1 - x} := htimes
  rw [hS]
  refine le_antisymm (csInf_le ⟨1 - x, ?_⟩ (mem_insert_of_mem _ rfl))
    (le_csInf (insert_nonempty _ _) ?_)
  · rintro y (rfl | rfl)
    · exact hτI.2.le
    · exact le_rfl
  · rintro y (rfl | rfl)
    · exact hτI.2.le
    · exact le_rfl

theorem tau_set {A : Curve} (g : GoodCurve A) (t : ℝ) :
    {u | u ∈ unitInterval ∧ A.part u 1 = invertedReverse (orderedPrefix (invertedReverse A) t)} =
      {tau A t} := by
  obtain ⟨e, he, -⟩ := two_ends g.proper
  obtain ⟨h1, h2, h3, -⟩ := tau_spec g e he t
  have hBp : invertedReverse A ∈ properCurves := g.proper'
  have hpart : A.part (tau A t) 1 = invertedReverse (orderedPrefix (invertedReverse A) t) := by
    rw [← part_cap hBp g.behind t, h1]
    exact part_reverse g.proper e he (N77_5RayMeas.capTime_mem g.behind t)
  refine Subset.antisymm (fun u hu => ?_)
    (singleton_subset_iff.2 ⟨⟨h2.1.le, h2.2.le⟩, hpart⟩)
  have hu1 : u ≠ 1 := by
    rintro rfl
    have h4 := congrArg Curve.start (hu.2.trans hpart.symm)
    rw [N31_6.start_part, N31_6.start_part, h3, show A.run 1 = pole from g.proper.2.1,
      invert_pt, if_neg (eta_ne hBp g.behind t)] at h4
    exact OnePoint.coe_ne_infty _ h4.symm
  exact part_right_inj (nc_of_proper g.proper) ⟨hu.1.1, lt_of_le_of_ne hu.1.2 hu1⟩ ⟨h2.1.le, h2.2⟩
    (hu.2.trans hpart.symm)

/-! ### The observation -/

/-- The two stubs, and the winding of the curve from the first to the start of the second. -/
def obs (s t : ℝ) (A : Curve) : Obs :=
  (orderedPrefix A s, orderedPrefix (invertedReverse A) t,
    ⌊(wind A (capMap s A) (tau A t) + (value (orderedPrefix (invertedReverse A) t).finish).arg +
      (value (orderedPrefix A s).finish).arg)/fullTurn⌋)

/-- The retained pair read from the observation. -/
def readPair (_ _ : ℝ) (o : Obs) : Obs :=
  (o.1, o.2.1, o.2.2 - if (value o.2.1.finish).arg = π then 1 else 0)

theorem finish_stub {A : Curve} (h : stubGeometry A) (s : ℝ) :
    value (orderedPrefix A s).finish = (coordinateRay A).η s := by
  rw [show (orderedPrefix A s).finish = pt ((coordinateRay A).η s) from
    N27_1.PrefixState.finish_prefixTo h.2.1 s]
  rfl

theorem obs_good {A : Curve} (g : GoodCurve A) :
    ∃ k : ℤ, ∀ s t : ℝ,
      (obs s t A).2.2 = k - turns (coordinateRay A).η (rayArg A) s -
        turns (coordinateRay (invertedReverse A)).η (rayArg (invertedReverse A)) t ∧
      (singleEnds A s t → retainedPair A s t = readPair s t (obs s t A)) := by
  obtain ⟨e, he, k, hk⟩ := two_ends g.proper
  refine ⟨k, fun s t => ?_⟩
  set B := invertedReverse A with hB
  have hBp : B ∈ properCurves := g.proper'
  obtain ⟨htau, hτI, hrun, houter⟩ := tau_spec g e he t
  set c := (coordinateRay B).capTime B t with hc
  have hcI : c ∈ Ioo (0:ℝ) 1 := N77_5RayMeas.capTime_mem g.behind t
  set x := isoR e.symm c with hx
  have hxc : x = e.symm ⟨c, hcI.1.le, hcI.2.le⟩ := isoR_coe e.symm ⟨c, hcI.1.le, hcI.2.le⟩
  have hx0 : x ∈ Ioo (0:ℝ) 1 := by
    have h1 := iso_mem_Ioo e.symm (t := ⟨c, hcI.1.le, hcI.2.le⟩) hcI
    exact hxc ▸ h1
  have hex : isoR e x = c := by
    rw [hxc, isoR_coe, e.apply_symm_apply]
  have hθτ : argOf A (tau A t) = k * fullTurn - rayArg B t := by
    have h1 := hk x hx0
    rw [hex] at h1
    rw [htau]
    change argOf A (1 - x) = k * fullTurn - argOf B c
    linarith
  have hwind : wind A (capMap s A) (tau A t) = argOf A (tau A t) - rayArg A s := by
    rw [capMap_eq g.proper g.ahead]
    exact wind_eq (argOf_spec g.proper) (N77_5RayMeas.capTime_mem g.ahead s) hτI
  have h1 := turns_spec (rayArg_lift g.proper g.ahead) s (eta_ne g.proper g.ahead s)
  have h2 := turns_spec (rayArg_lift hBp g.behind) t (eta_ne hBp g.behind t)
  set n := turns (coordinateRay A).η (rayArg A) s with hn
  set m := turns (coordinateRay B).η (rayArg B) t with hm
  have hT := fullTurn_pos.ne'
  have hthird : (obs s t A).2.2 = k - n - m := by
    change ⌊(wind A (capMap s A) (tau A t) + (value (orderedPrefix B t).finish).arg +
      (value (orderedPrefix A s).finish).arg)/fullTurn⌋ = k - n - m
    rw [hwind, hθτ, finish_stub g.behind, finish_stub g.ahead]
    have : (k * fullTurn - rayArg B t - rayArg A s + ((coordinateRay B).η t).arg +
        ((coordinateRay A).η s).arg)/fullTurn = ((k - n - m : ℤ) : ℝ) := by
      rw [div_eq_iff hT]
      push_cast
      linear_combination -h1 - h2
    rw [this, Int.floor_intCast]
  refine ⟨hthird, fun hs => ?_⟩
  refine Prod.ext rfl (Prod.ext rfl ?_)
  change middleTurns A ((coordinateRay A).capTime A s) (outerTime A t) =
    (obs s t A).2.2 - if (value (orderedPrefix B t).finish).arg = π then 1 else 0
  rw [hthird, houter hs.2.1, finish_stub g.behind]
  set ζ := (coordinateRay B).η t with hζ
  have hζ0 : ζ ≠ 0 := eta_ne hBp g.behind t
  have hv1 : value (A.run (tau A t)) = ζ⁻¹ := by
    rw [hrun, invert_pt, if_neg hζ0]
    rfl
  have hv2 : value (A.run ((coordinateRay A).capTime A s)) = (coordinateRay A).η s := by
    rw [run_cap g.proper g.ahead s]
    rfl
  change ⌊(argOf A (tau A t) - rayArg A s - (value (A.run (tau A t))).arg +
    (value (A.run ((coordinateRay A).capTime A s))).arg)/fullTurn⌋ = _
  rw [hθτ, hv1, hv2]
  have hfl : (k * fullTurn - rayArg B t - rayArg A s - (ζ⁻¹).arg +
      ((coordinateRay A).η s).arg)/fullTurn =
      ((k - n - m : ℤ) : ℝ) + (-(ζ.arg + (ζ⁻¹).arg)/fullTurn) := by
    rw [div_eq_iff hT, add_mul, div_mul_cancel₀ _ hT]
    push_cast
    linear_combination -h1 - h2
  rw [hfl, Int.floor_intCast_add]
  have hπ : fullTurn = 2 * π := rfl
  rw [Complex.arg_inv]
  split_ifs with h3
  · rw [h3, hπ, show -(π + π)/(2*π) = ((-1 : ℤ) : ℝ) by
      have := Real.pi_ne_zero
      push_cast; field_simp; ring, Int.floor_intCast]
    ring
  · rw [add_neg_cancel, neg_zero, zero_div, Int.floor_zero]
    ring

end IGBlueprint.QConst
end Nc_Pieces3
