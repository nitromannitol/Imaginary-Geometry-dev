import IGBlueprint.Lib.N77_0FinDef
import IGBlueprint.Lib.N77_5RayMeas
import IGBlueprint.Lib.N77_5RayOuter
import IGBlueprint.Lib.N81_3FinRec
import IGBlueprint.Lib.N38_6FinAsm
import IGBlueprint.Lib.N5_2FinU
import IGBlueprint.Lib.N36_2FinLnk
import IGBlueprint.Lib.N27_5Germ
import IGBlueprint.Lib.N27_5TravelRuns
import IGBlueprint.Lib.N22_1CurveParts
import IGBlueprint.Lib.N29_1V
import IGBlueprint.Lib.N29_1B
import IGBlueprint.Lib.N75_0FinTime
import IGBlueprint.Lib.N77_2FinOne
import IGBlueprint.Lib.N77_2FinPas
import IGBlueprint.Lib.N77_2FinPth
import IGBlueprint.Lib.N77_2FinFree
import IGBlueprint.Lib.N1_1LiftMeas
import IGBlueprint.Lib.N17_2Ends

/-!
# Node 77.0: `Pieces`, part 1: curves, turns, the maps of a ray code

From `77.0/PiecesCheck.lean` of the other group, with its text, names and name space.
-/

set_option autoImplicit false
noncomputable section Nc_Pieces1
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal Real

namespace IGBlueprint.QConst
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N77_5RayCode IGBlueprint.Lib.N77_5RayMeas
open IGBlueprint.Lib.N36_2Fin (NC)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] IGBlueprint.curveTopology

local instance : BorelSpace Sph := ⟨rfl⟩

/-! ### Curves -/

/-- A monotone self map of a segment which keeps `F` forces `F` to be constant between a point and its image. -/
theorem const_of_invariant {F : ℝ → Sph} {lo hi : ℝ} (hF : ContinuousOn F (Icc lo hi))
    {ψ : ℝ → ℝ} (hm : Monotone ψ) (hmaps : MapsTo ψ (Icc lo hi) (Icc lo hi))
    (hinv : ∀ y ∈ Icc lo hi, F (ψ y) = F y) {a : ℝ} (ha : a ∈ Icc lo hi) :
    ∀ x ∈ uIcc a (ψ a), F x = F a := by
  have hmem : ∀ n, ψ^[n] a ∈ Icc lo hi := fun n => (hmaps.iterate n) ha
  have hsub : uIcc a (ψ a) ⊆ Icc lo hi := ordConnected_Icc.uIcc_subset ha (hmaps ha)
  obtain ⟨p, hp⟩ : ∃ p, Tendsto (fun n => ψ^[n] a) atTop (𝓝 p) := by
    rcases le_total a (ψ a) with h | h
    · exact ⟨_, tendsto_atTop_ciSup (hm.monotone_iterate_of_le_map h)
        ⟨hi, by rintro _ ⟨n, rfl⟩; exact (hmem n).2⟩⟩
    · exact ⟨_, tendsto_atTop_ciInf (hm.antitone_iterate_of_map_le h)
        ⟨lo, by rintro _ ⟨n, rfl⟩; exact (hmem n).1⟩⟩
  have hpI : p ∈ Icc lo hi := isClosed_Icc.mem_of_tendsto hp (Eventually.of_forall hmem)
  have key : ∀ x ∈ uIcc a (ψ a), F x = F p := by
    intro x hx
    have hxI := hsub hx
    have hxn : ∀ n, F (ψ^[n] x) = F x := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih => rw [Function.iterate_succ_apply', hinv _ ((hmaps.iterate n) hxI), ih]
    have hb : ∀ n, ψ^[n] x ∈ uIcc (ψ^[n] a) (ψ^[n+1] a) := by
      intro n
      rw [Function.iterate_succ_apply]
      exact (hm.iterate n).mapsTo_uIcc hx
    have hp1 : Tendsto (fun n => ψ^[n+1] a) atTop (𝓝 p) := hp.comp (tendsto_add_atTop_nat 1)
    have hxp : Tendsto (fun n => ψ^[n] x) atTop (𝓝 p) := by
      have h1 := hp.min hp1
      have h2 := hp.max hp1
      rw [min_self] at h1
      rw [max_self] at h2
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le h1 h2 (fun n => (hb n).1) fun n => (hb n).2
    have hlim : Tendsto (fun n => F (ψ^[n] x)) atTop (𝓝 (F p)) :=
      (hF p hpI).tendsto.comp (tendsto_nhdsWithin_iff.2
        ⟨hxp, Eventually.of_forall fun n => (hmaps.iterate n) hxI⟩)
    exact tendsto_nhds_unique (tendsto_const_nhds.congr fun n => (hxn n).symm) hlim
  intro x hx
  rw [key x hx, key a left_mem_uIcc]

theorem ofFun_eq_iso {G G' : ℝ → Sph} (hG : ContinuousOn G unitInterval)
    (hG' : ContinuousOn G' unitInterval) (n : NC G) (n' : NC G') (h : Curve.ofFun G = Curve.ofFun G') :
    ∃ φ : unitInterval ≃o unitInterval, ∀ t : unitInterval, G' t = G (φ t) := by
  obtain ⟨e, he⟩ := N36_2Fin.run_iso hG n
  obtain ⟨e', he'⟩ := N36_2Fin.run_iso hG' n'
  refine ⟨e'.trans e.symm, fun t => ?_⟩
  have h1 := he (e.symm (e' t))
  rw [e.apply_symm_apply] at h1
  rw [← he' t, ← h]
  exact h1

theorem iso_zero (φ : unitInterval ≃o unitInterval) : φ 0 = 0 := by
  refine le_antisymm ?_ unitInterval.nonneg'
  have := φ.monotone (unitInterval.nonneg' (t := φ.symm 0))
  rwa [φ.apply_symm_apply] at this

theorem iso_one (φ : unitInterval ≃o unitInterval) : φ 1 = 1 := by
  refine le_antisymm unitInterval.le_one' ?_
  have := φ.monotone (unitInterval.le_one' (t := φ.symm 1))
  rwa [φ.apply_symm_apply] at this

/-- An order isomorphism of the unit interval as a monotone map of the line. -/
def isoR (φ : unitInterval ≃o unitInterval) (r : ℝ) : ℝ := (φ (projIcc 0 1 zero_le_one r) : ℝ)

theorem isoR_mono (φ : unitInterval ≃o unitInterval) : Monotone (isoR φ) := fun _ _ h =>
  Subtype.coe_le_coe.2 (φ.monotone (monotone_projIcc _ h))

theorem isoR_mem (φ : unitInterval ≃o unitInterval) (r : ℝ) : isoR φ r ∈ unitInterval := (φ _).2

theorem isoR_coe (φ : unitInterval ≃o unitInterval) (t : unitInterval) : isoR φ t = φ t := by
  rw [isoR, projIcc_val]

theorem isoR_zero (φ : unitInterval ≃o unitInterval) : isoR φ 0 = 0 := by
  have := isoR_coe φ 0
  rw [iso_zero] at this
  exact this

theorem isoR_one (φ : unitInterval ≃o unitInterval) : isoR φ 1 = 1 := by
  have := isoR_coe φ 1
  rw [iso_one] at this
  exact this

theorem nc_affine {F : ℝ → Sph} (n : NC F) {u v : ℝ} (hu : 0 ≤ u) (hv : v ≤ 1) (h : u < v) :
    NC fun s => F (u + (v - u) * s) := by
  intro a ha b hb hab
  have hd : 0 < v - u := sub_pos.2 h
  have h1 : u + (v-u)*a ∈ unitInterval := ⟨by nlinarith [ha.1], by nlinarith [ha.2]⟩
  have h2 : u + (v-u)*b ∈ unitInterval := ⟨by nlinarith [hb.1], by nlinarith [hb.2]⟩
  obtain ⟨t, ht, hne⟩ := n _ h1 _ h2 (by nlinarith)
  refine ⟨(t - u)/(v-u), ⟨(le_div_iff₀ hd).2 (by nlinarith [ht.1]),
    (div_le_iff₀ hd).2 (by nlinarith [ht.2])⟩, ?_⟩
  have e : u + (v-u)*((t-u)/(v-u)) = t := by field_simp; ring
  show F (u + (v-u)*((t-u)/(v-u))) ≠ F (u + (v-u)*a)
  rw [e]
  exact hne

/-- Initial pieces of a curve determine their end times. -/
theorem part_left_inj {A : Curve} (n : NC A.run) {c c' : ℝ} (hc : c ∈ Ioc (0:ℝ) 1)
    (hc' : c' ∈ Ioc (0:ℝ) 1) (h : A.part 0 c = A.part 0 c') : c = c' := by
  by_contra hne
  wlog hlt : c < c' generalizing c c'
  · exact this hc' hc h.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hne))
  have hr : Continuous A.run := N17_2Window.continuous_run A
  have hG : ∀ d : ℝ, ContinuousOn (fun s => A.run (0 + (d - 0) * s)) unitInterval := fun d =>
    (hr.comp (by fun_prop)).continuousOn
  obtain ⟨φ, hφ⟩ := ofFun_eq_iso (hG c) (hG c') (nc_affine n le_rfl hc.2 hc.1)
    (nc_affine n le_rfl hc'.2 hc'.1) h
  have hc0 : 0 < c' := hc'.1
  set ψ : ℝ → ℝ := fun y => c * isoR φ (y / c') with hψ
  have hm : Monotone ψ := fun a b hab =>
    mul_le_mul_of_nonneg_left (isoR_mono φ (div_le_div_of_nonneg_right hab hc0.le)) hc.1.le
  have hmaps : MapsTo ψ (Icc 0 c') (Icc 0 c') := fun y _ =>
    ⟨mul_nonneg hc.1.le (isoR_mem φ _).1,
      (mul_le_of_le_one_right hc.1.le (isoR_mem φ _).2).trans hlt.le⟩
  have hinv : ∀ y ∈ Icc 0 c', A.run (ψ y) = A.run y := by
    intro y hy
    have ht : y / c' ∈ unitInterval := ⟨div_nonneg hy.1 hc0.le, (div_le_one hc0).2 hy.2⟩
    have h1 := hφ ⟨y / c', ht⟩
    have h2 : isoR φ (y / c') = φ ⟨y / c', ht⟩ := isoR_coe φ ⟨y / c', ht⟩
    have e1 : (0:ℝ) + (c' - 0) * (y / c') = y := by rw [sub_zero, zero_add, mul_div_cancel₀ _ hc0.ne']
    have e2 : (0:ℝ) + (c - 0) * (φ ⟨y / c', ht⟩ : ℝ) = ψ y := by
      rw [sub_zero, zero_add, ← h2]
    change A.run (0 + (c' - 0) * (y / c')) = A.run (0 + (c - 0) * (φ ⟨y / c', ht⟩ : ℝ)) at h1
    rw [e1, e2] at h1
    exact h1.symm
  have ha : c' ∈ Icc 0 c' := ⟨hc0.le, le_rfl⟩
  have key := const_of_invariant hr.continuousOn hm hmaps hinv ha
  have e : ψ c' = c := by simp only [hψ, div_self hc0.ne', isoR_one, mul_one]
  rw [e] at key
  obtain ⟨t, ht, htne⟩ := n c ⟨hc.1.le, hc.2⟩ c' ⟨hc0.le, hc'.2⟩ hlt
  apply htne
  rw [key t (by rw [uIcc_of_ge hlt.le]; exact ht), key c (by rw [uIcc_of_ge hlt.le]; exact ⟨le_rfl, hlt.le⟩)]

/-- Final pieces of a curve determine their start times. -/
theorem part_right_inj {A : Curve} (n : NC A.run) {u u' : ℝ} (hu : u ∈ Ico (0:ℝ) 1)
    (hu' : u' ∈ Ico (0:ℝ) 1) (h : A.part u 1 = A.part u' 1) : u = u' := by
  by_contra hne
  wlog hlt : u < u' generalizing u u'
  · exact this hu' hu h.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hne))
  have hr : Continuous A.run := N17_2Window.continuous_run A
  have hG : ∀ d : ℝ, ContinuousOn (fun s => A.run (d + (1 - d) * s)) unitInterval := fun d =>
    (hr.comp (by fun_prop)).continuousOn
  obtain ⟨φ, hφ⟩ := ofFun_eq_iso (hG u) (hG u') (nc_affine n hu.1 le_rfl hu.2)
    (nc_affine n hu'.1 le_rfl hu'.2) h
  have h1u : 0 < 1 - u := sub_pos.2 hu.2
  have h1u' : 0 < 1 - u' := sub_pos.2 hu'.2
  set ψ : ℝ → ℝ := fun y => u' + (1 - u') * isoR φ.symm ((y - u) / (1 - u)) with hψ
  have hm : Monotone ψ := fun a b hab => by
    have := isoR_mono φ.symm (div_le_div_of_nonneg_right (sub_le_sub_right hab u) h1u.le)
    exact add_le_add_right (mul_le_mul_of_nonneg_left this h1u'.le) u'
  have hmaps : MapsTo ψ (Icc u 1) (Icc u 1) := by
    intro y _
    have h01 := isoR_mem φ.symm ((y - u) / (1 - u))
    have h2 : 0 ≤ (1 - u') * isoR φ.symm ((y - u) / (1 - u)) := mul_nonneg h1u'.le h01.1
    have h3 : (1 - u') * isoR φ.symm ((y - u) / (1 - u)) ≤ 1 - u' :=
      mul_le_of_le_one_right h1u'.le h01.2
    exact ⟨by simp only [hψ]; linarith, by simp only [hψ]; linarith⟩
  have hinv : ∀ y ∈ Icc u 1, A.run (ψ y) = A.run y := by
    intro y hy
    have ht : (y - u) / (1 - u) ∈ unitInterval :=
      ⟨div_nonneg (sub_nonneg.2 hy.1) h1u.le, (div_le_one h1u).2 (by linarith [hy.2])⟩
    have h1 := hφ (φ.symm ⟨_, ht⟩)
    rw [φ.apply_symm_apply] at h1
    have h2 : isoR φ.symm ((y - u) / (1 - u)) = φ.symm ⟨_, ht⟩ := isoR_coe φ.symm ⟨_, ht⟩
    have e1 : u + (1 - u) * ((y - u) / (1 - u)) = y := by rw [mul_div_cancel₀ _ h1u.ne']; ring
    have e2 : u' + (1 - u') * (φ.symm ⟨_, ht⟩ : ℝ) = ψ y := by rw [← h2]
    change A.run (u' + (1 - u') * (φ.symm ⟨_, ht⟩ : ℝ)) = A.run (u + (1 - u) * ((y - u) / (1 - u))) at h1
    rwa [e1, e2] at h1
  have ha : u ∈ Icc u 1 := ⟨le_rfl, hu.2.le⟩
  have key := const_of_invariant hr.continuousOn hm hmaps hinv ha
  have e : ψ u = u' := by simp only [hψ, sub_self, zero_div, isoR_zero, mul_zero, add_zero]
  rw [e] at key
  obtain ⟨t, ht, htne⟩ := n u ⟨hu.1, hu.2.le⟩ u' ⟨hu'.1, hu'.2.le⟩ hlt
  apply htne
  exact key t (by rw [uIcc_of_le hlt.le]; exact ht)

/-! ### The ray of a good curve -/

theorem nc_of_proper {A : Curve} (h : A ∈ properCurves) : NC A.run :=
  N36_2Fin.rep_nc (N77_5RayMeas.proper_ne h)

theorem part_cap {A : Curve} (hA : A ∈ properCurves) (h : stubGeometry A) (s : ℝ) :
    A.part 0 ((coordinateRay A).capTime A s) = orderedPrefix A s := by
  obtain ⟨u, hu, e⟩ := prefix_nonempty h s
  have key : ∀ w ∈ {t ∈ unitInterval | A.part 0 t = (coordinateRay A).prefixTo s}, w ∈ Ioc (0:ℝ) 1 :=
    fun w hw => ⟨(N77_5RayMeas.capTime_mem h s).1.trans_le
      (csInf_le ⟨0, fun t ht => ht.1.1⟩ hw), hw.1.2⟩
  have hS : {t ∈ unitInterval | A.part 0 t = (coordinateRay A).prefixTo s} = {u} := by
    refine Subset.antisymm (fun v hv => ?_) (singleton_subset_iff.2 ⟨hu, e⟩)
    exact part_left_inj (nc_of_proper hA) (key v hv) (key u ⟨hu, e⟩) (hv.2.trans e.symm)
  have hc : (coordinateRay A).capTime A s = u := by rw [PlaneRay.capTime, hS, csInf_singleton]
  rw [hc]; exact e

theorem run_cap {A : Curve} (hA : A ∈ properCurves) (h : stubGeometry A) (s : ℝ) :
    A.run ((coordinateRay A).capTime A s) = pt ((coordinateRay A).η s) := by
  rw [← N31_6.finish_part A 0, part_cap hA h s]
  exact N27_1.PrefixState.finish_prefixTo h.2.1 s

theorem eta_ne {A : Curve} (hA : A ∈ properCurves) (h : stubGeometry A) (s : ℝ) :
    (coordinateRay A).η s ≠ 0 := by
  intro h0
  have h1 := run_cap hA h s
  rw [h0] at h1
  have h2 : A.run ((coordinateRay A).capTime A s) ∈ A.openTrace :=
    ⟨_, N77_5RayMeas.capTime_mem h s, rfl⟩
  exact hA.2.2.le_bot ⟨h2, by rw [h1]; exact Or.inl rfl⟩

theorem cap_onto {A : Curve} (h : stubGeometry A) {u : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) :
    ∃ s, (coordinateRay A).capTime A s = u := by
  have hc := h.2.2.2.2.1
  have hbot := h.2.2.2.2.2.1
  have htop := h.2.2.2.2.2.2.1
  obtain ⟨a, ha⟩ := (hbot.eventually (gt_mem_nhds hu.1)).exists
  obtain ⟨b, hb⟩ := (htop.eventually (lt_mem_nhds hu.2)).exists
  exact intermediate_value_univ a b hc ⟨ha.le, hb.le⟩

/-- The tip at level `s` is visited once by the ray. -/
def Once (η : ℝ → ℂ) (s : ℝ) := ∀ s', η s' = η s → s' = s

theorem singleTip_iff {A : Curve} (hA : A ∈ properCurves) (h : stubGeometry A) (s : ℝ) :
    singleTip A s ↔ Once (coordinateRay A).η s := by
  have hm : StrictMono ((coordinateRay A).capTime A) := h.2.2.2.1
  show A.times (pt ((coordinateRay A).η s)) = {(coordinateRay A).capTime A s} ↔
    ∀ s', (coordinateRay A).η s' = (coordinateRay A).η s → s' = s
  constructor
  · intro ht s' hs'
    have : (coordinateRay A).capTime A s' ∈ A.times (pt ((coordinateRay A).η s)) :=
      ⟨Ioo_subset_Icc_self (N77_5RayMeas.capTime_mem h s'), by rw [run_cap hA h s', hs']⟩
    rw [ht] at this
    exact hm.injective this
  · intro ho
    refine Subset.antisymm (fun t ht => ?_) (singleton_subset_iff.2
      ⟨Ioo_subset_Icc_self (N77_5RayMeas.capTime_mem h s), run_cap hA h s⟩)
    have h0 : t ≠ 0 := by
      rintro rfl
      have := ht.2
      rw [show A.run 0 = pt 0 from hA.1] at this
      exact eta_ne hA h s (OnePoint.coe_injective this).symm
    have h1 : t ≠ 1 := by
      rintro rfl
      have := ht.2
      rw [show A.run 1 = pole from hA.2.1] at this
      exact OnePoint.coe_ne_infty _ this.symm
    obtain ⟨s', rfl⟩ := cap_onto h ⟨lt_of_le_of_ne ht.1.1 h0.symm, lt_of_le_of_ne ht.1.2 h1⟩
    have := ht.2
    rw [run_cap hA h s'] at this
    rw [ho s' (OnePoint.coe_injective this)]
    rfl

/-! ### Arguments along a path -/

/-- `φ` is a continuous argument of the path `γ`. -/
def IsLift (γ : ℝ → ℂ) (φ : ℝ → ℝ) := Continuous φ ∧ ∀ s, γ s = ‖γ s‖ * cis (φ s)

theorem cis_arg (z : ℂ) : z = ‖z‖ * cis z.arg := by
  unfold cis
  exact (Complex.norm_mul_exp_arg_mul_I z).symm

/-- The whole turns between the lift and the principal argument. -/
def turns (γ : ℝ → ℂ) (φ : ℝ → ℝ) (s : ℝ) : ℤ := ⌊(φ s - (γ s).arg) / fullTurn⌋

theorem fullTurn_pos : 0 < fullTurn := by unfold fullTurn; positivity

theorem turns_spec {γ : ℝ → ℂ} {φ : ℝ → ℝ} (h : IsLift γ φ) (s : ℝ) (hs : γ s ≠ 0) :
    φ s - (γ s).arg = turns γ φ s * fullTurn := by
  have h1 : (‖γ s‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.2 hs).ne'
  have h2 : cis (φ s) = cis (γ s).arg :=
    mul_left_cancel₀ h1 ((h.2 s).symm.trans (cis_arg _))
  unfold cis at h2
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h2
  have h3 : φ s = (γ s).arg + n * fullTurn := by
    have := congrArg Complex.im hn
    simpa [fullTurn] using this
  have h4 : (φ s - (γ s).arg) / fullTurn = n := by
    rw [h3, add_sub_cancel_left, mul_div_cancel_right₀ _ fullTurn_pos.ne']
  unfold turns
  rw [h4, Int.floor_intCast, h3]
  ring

/-- The variation of the argument, read on finer and finer steps. -/
def vary (γ : ℝ → ℂ) (t u : ℝ) : ℝ :=
  limsup (fun n : ℕ => ∑ k ∈ Finset.range n,
    (γ (node t u n (k + 1)) / γ (node t u n k)).arg) atTop

theorem vary_eq {γ : ℝ → ℂ} {φ : ℝ → ℝ} (h : IsLift γ φ) (t u : ℝ) (hne : ∀ r ∈ uIcc t u, γ r ≠ 0) :
    vary γ t u = φ u - φ t := by
  have huc := isCompact_uIcc.uniformContinuousOn_of_continuous (s := uIcc t u) h.1.continuousOn
  obtain ⟨δ, hδ, hδθ⟩ := Metric.uniformContinuousOn_iff.1 huc π Real.pi_pos
  have hmem : ∀ n k : ℕ, n ≠ 0 → k ≤ n → node t u n k ∈ uIcc t u := by
    intro n k hn hk
    have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hr0 : (0 : ℝ) ≤ k / n := by positivity
    have hr1 : (k : ℝ) / n ≤ 1 := by
      rw [div_le_one hn']; exact_mod_cast hk
    rw [← segment_eq_uIcc]
    refine ⟨1 - (k : ℝ) / n, (k : ℝ) / n, by linarith, hr0, by ring, ?_⟩
    unfold node
    simp only [smul_eq_mul]
    ring
  have hev : ∀ᶠ n : ℕ in atTop, (∑ k ∈ Finset.range n,
      (γ (node t u n (k + 1)) / γ (node t u n k)).arg) = φ u - φ t := by
    obtain ⟨N, hN⟩ := exists_nat_gt (|u - t| / δ)
    filter_upwards [eventually_gt_atTop N] with n hn
    have hn0 : n ≠ 0 := by omega
    have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn0
    have hstep : |u - t| / n < δ := by
      rw [div_lt_iff₀ hn']
      rw [div_lt_iff₀ hδ] at hN
      have : (N : ℝ) < n := by exact_mod_cast hn
      nlinarith
    have hterm : ∀ k ∈ Finset.range n,
        (γ (node t u n (k + 1)) / γ (node t u n k)).arg = φ (node t u n (k + 1)) - φ (node t u n k) := by
      intro k hk
      have hk' := Finset.mem_range.1 hk
      have ha := hmem n k hn0 hk'.le
      have hb := hmem n (k + 1) hn0 hk'
      have hd : dist (node t u n (k + 1)) (node t u n k) < δ := by
        have : node t u n (k + 1) - node t u n k = (u - t) / n := by
          unfold node; push_cast; ring
        rw [Real.dist_eq, this, abs_div, Nat.abs_cast]
        exact hstep
      have hθd := hδθ _ hb _ ha hd
      rw [Real.dist_eq, abs_lt] at hθd
      set a := node t u n k
      set b := node t u n (k + 1)
      have hr : 0 < ‖γ b‖ / ‖γ a‖ := div_pos (norm_pos_iff.2 (hne b hb)) (norm_pos_iff.2 (hne a ha))
      have hq : γ b / γ a = ((‖γ b‖ / ‖γ a‖ : ℝ) : ℂ) *
          (Complex.cos ((φ b - φ a : ℝ) : ℂ) + Complex.sin ((φ b - φ a : ℝ) : ℂ) * Complex.I) := by
        rw [← Complex.exp_mul_I]
        conv_lhs => rw [h.2 b, h.2 a]
        unfold cis
        rw [Complex.ofReal_div, Complex.ofReal_sub, sub_mul, Complex.exp_sub, mul_div_mul_comm]
      rw [hq, Complex.arg_real_mul _ hr, Complex.arg_cos_add_sin_mul_I ⟨hθd.1, hθd.2.le⟩]
    rw [Finset.sum_congr rfl hterm, Finset.sum_range_sub (fun k => φ (node t u n k))]
    have h1 : node t u n n = u := by
      unfold node
      rw [mul_div_cancel₀ _ hn'.ne']
      ring
    have h0 : node t u n 0 = t := by
      unfold node; simp
    rw [h1, h0]
  unfold vary
  rw [limsup_congr hev, limsup_const]

/-- The change of the number of turns from level `s` to level `q`. -/
def delta (γ : ℝ → ℂ) (s q : ℝ) : ℤ := ⌊(vary γ s q - (γ q).arg + (γ s).arg) / fullTurn⌋

theorem delta_eq {γ : ℝ → ℂ} {φ : ℝ → ℝ} (h : IsLift γ φ) (hne : ∀ r, γ r ≠ 0) (s q : ℝ) :
    delta γ s q = turns γ φ q - turns γ φ s := by
  have h1 := turns_spec h s (hne s)
  have h2 := turns_spec h q (hne q)
  unfold delta
  rw [vary_eq h s q fun r _ => hne r]
  have e : (φ q - φ s - (γ q).arg + (γ s).arg) / fullTurn = ((turns γ φ q - turns γ φ s : ℤ) : ℝ) := by
    rw [div_eq_iff fullTurn_pos.ne']
    push_cast
    linear_combination h2 - h1
  rw [e, Int.floor_intCast]

theorem ray_lift {A : Curve} (hA : A ∈ properCurves) (h : stubGeometry A) :
    IsLift (coordinateRay A).η fun s => Classical.epsilon A.argLift ((coordinateRay A).capTime A s) := by
  have hθ : A.argLift (Classical.epsilon A.argLift) := Classical.epsilon_spec (exists_argLift hA)
  refine ⟨hθ.1.comp_continuous h.2.2.2.2.1 (N77_5RayMeas.capTime_mem h), fun s => ?_⟩
  have h1 := (value_ne hθ (N77_5RayMeas.capTime_mem h s)).2
  rw [run_cap hA h s] at h1
  exact h1

end IGBlueprint.QConst
end Nc_Pieces1
set_option autoImplicit false
noncomputable section Nc_Pieces2
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal Real

namespace IGBlueprint.QConst
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N77_5RayCode IGBlueprint.Lib.N77_5RayMeas
open IGBlueprint.Lib.N36_2Fin (NC)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] IGBlueprint.curveTopology

local instance : BorelSpace Sph := ⟨rfl⟩

/-- Paths in coordinates up to the level `Q`: the clock is the capacity and `0` is not met again. -/
def Good (Q : ℝ) : Set N77_5RayCode.Ends :=
  {η | (∀ r : ℚ, (r:ℝ) ≤ Q → cap (piece r η) = r) ∧ ∀ t ≤ Q, η.1 t ≠ 0}

theorem measurableSet_good (Q : ℝ) : MeasurableSet (Good Q) := by
  have h1 : MeasurableSet {η : N77_5RayCode.Ends | ∀ r : ℚ, (r:ℝ) ≤ Q → cap (piece r η) = r} := by
    have e : {η : N77_5RayCode.Ends | ∀ r : ℚ, (r:ℝ) ≤ Q → cap (piece r η) = r} =
        ⋂ r : ℚ, ⋂ _ : (r:ℝ) ≤ Q, {η : N77_5RayCode.Ends | cap (piece r η) = r} := by ext; simp
    rw [e]
    exact MeasurableSet.iInter fun r => MeasurableSet.iInter fun _ =>
      (measurable_cap.comp (measurable_piece r)) (measurableSet_singleton _)
  have h2 : MeasurableSet {η : N77_5RayCode.Ends | ∀ t ≤ Q, η.1 t ≠ 0} := by
    have e : {η : N77_5RayCode.Ends | ∀ t ≤ Q, η.1 t ≠ 0} = ⋂ N : ℕ,
        (fun η : N77_5RayCode.Ends => η.1) ⁻¹' {f : C(ℝ, ℂ) | MapsTo f (Icc (Q - N) Q) {0}ᶜ} := by
      ext η
      simp only [mem_setOf_eq, mem_iInter, mem_preimage]
      constructor
      · intro h N t ht
        exact h t ht.2
      · intro h t ht
        obtain ⟨N, hN⟩ := exists_nat_ge (Q - t)
        exact h N ⟨by linarith, ht⟩
    rw [e]
    exact MeasurableSet.iInter fun N => measurable_subtype_coe
      (ContinuousMap.isOpen_setOf_mapsTo isCompact_Icc isOpen_compl_singleton).measurableSet
  exact h1.inter h2

theorem pref_ofRaw (s : ℝ) (η : N77_5RayCode.Ends) : pref s η.1 = Curve.ofRaw (prefRaw η s) := dif_pos η.2

theorem initial_images {f g : RawCurve} (h : matchCost f g = 0) (u : unitInterval) :
    ∃ v : unitInterval, f '' Iic u = g '' Iic v := by
  have hex : ∀ n : ℕ, ∃ e : unitInterval ≃o unitInterval, costOf f g e < 1/((n:ℝ)+1) := by
    intro n
    obtain ⟨e, he⟩ := exists_costOf_lt f g (ε := 1/((n:ℝ)+1)) (by positivity)
    exact ⟨e, by rwa [h, zero_add] at he⟩
  choose e he using hex
  obtain ⟨v, -, φ, hφ, hv⟩ := isCompact_univ.tendsto_subseq
    (x := fun n => e n u) (fun _ => mem_univ _)
  have key : ∀ (ψ : ℕ → ℕ), Tendsto ψ atTop atTop → ∀ (a : ℕ → unitInterval) (a0 : unitInterval),
      Tendsto a atTop (𝓝 a0) → Tendsto (fun n => g (e (ψ n) (a n))) atTop (𝓝 (f a0)) := by
    intro ψ hψ a a0 ha
    refine ((f.continuous.tendsto a0).comp ha).congr_dist ?_
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_)
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hψ)
    exact (CurveBorel.dist_le_sdist _ _).trans ((le_costOf f g _ _).trans (he _).le)
  refine ⟨v, Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨t, ht, rfl⟩
    obtain ⟨w, -, χ, hχ, hw⟩ := isCompact_univ.tendsto_subseq
      (x := fun n => e (φ n) t) (fun _ => mem_univ _)
    have hwv : w ≤ v := le_of_tendsto_of_tendsto' hw (hv.comp hχ.tendsto_atTop)
      fun n => (e _).monotone ht
    refine ⟨w, hwv, ?_⟩
    have h1 := key (fun n => φ (χ n)) (hφ.tendsto_atTop.comp hχ.tendsto_atTop) (fun _ => t) t
      tendsto_const_nhds
    exact tendsto_nhds_unique ((g.continuous.tendsto w).comp hw) h1
  · rintro _ ⟨s, hs, rfl⟩
    set s' : ℕ → unitInterval := fun n => min s (e (φ n) u) with hs'
    have hs1 : Tendsto s' atTop (𝓝 s) := by
      have := (tendsto_const_nhds (x := s)).min hv
      rwa [min_eq_left (show s ≤ v from hs)] at this
    set t : ℕ → unitInterval := fun n => (e (φ n)).symm (s' n) with ht
    have htu : ∀ n, t n ≤ u := by
      intro n
      have := (e (φ n)).symm.monotone (min_le_right s (e (φ n) u))
      rwa [OrderIso.symm_apply_apply] at this
    obtain ⟨t0, -, χ, hχ, ht0⟩ := isCompact_univ.tendsto_subseq (x := t) (fun _ => mem_univ _)
    refine ⟨t0, le_of_tendsto' ht0 fun n => htu _, ?_⟩
    have h1 := key (fun n => φ (χ n)) (hφ.tendsto_atTop.comp hχ.tendsto_atTop) (t ∘ χ) t0 ht0
    have h2 : (fun n => g (e (φ (χ n)) ((t ∘ χ) n))) = fun n => g (s' (χ n)) := by
      funext n
      simp [ht, OrderIso.apply_symm_apply]
    rw [h2] at h1
    exact tendsto_nhds_unique h1 ((g.continuous.tendsto s).comp (hs1.comp hχ.tendsto_atTop))

theorem agree {η ζ : N77_5RayCode.Ends} {Q q : ℝ} (hη : η ∈ Good Q) (hζ : ζ ∈ Good Q) (hq : q ≤ Q)
    (h : pref q η.1 = pref q ζ.1) : ∀ s ≤ q, η.1 s = ζ.1 s := by
  rw [pref_ofRaw, pref_ofRaw] at h
  have hm : ∀ (ξ : N77_5RayCode.Ends), ξ ∈ Good Q → ∀ r : ℚ, (r:ℝ) ≤ Q → piece r ξ ∈ N23_1.ExteriorHull ∧
      N23_1.hullCapacity (piece r ξ) = r := by
    intro ξ hξ r hr
    have h0 : ξ.1 r ≠ 0 := hξ.2 r hr
    have hmem := piece_mem (η := ξ) (q := r) ⟨r, le_rfl, h0⟩
    exact ⟨hmem, (cap_eq hmem).symm.trans (hξ.1 r hr)⟩
  have himg : ∀ (ξ : N77_5RayCode.Ends) (u : unitInterval), 0 < (u:ℝ) →
      prefRaw ξ q '' Iic u = pt '' initial ξ.1 (q + Real.log u) := by
    intro ξ u hu
    have hv : ∀ v : unitInterval, prefRaw ξ q v = pt (run ξ.1 q v) := fun _ => rfl
    apply Subset.antisymm
    · rintro _ ⟨v, hv', rfl⟩
      rw [hv]
      refine ⟨_, ?_, rfl⟩
      unfold run
      split_ifs with h0
      · exact mem_insert _ _
      · have hv0 : 0 < (v:ℝ) := lt_of_le_of_ne v.2.1 (Ne.symm h0)
        refine mem_insert_of_mem _ ⟨_, ?_, rfl⟩
        have : Real.log v ≤ Real.log u := Real.log_le_log hv0 (Subtype.coe_le_coe.2 hv')
        exact add_le_add_right this q
    · rintro _ ⟨z, (rfl | ⟨t, ht, rfl⟩), rfl⟩
      · refine ⟨0, u.2.1, ?_⟩
        rw [hv]
        unfold run
        rw [if_pos (show ((0:unitInterval):ℝ) = 0 from rfl)]
      · have hle : Real.exp (t - q) ≤ u := by
          rw [← Real.exp_log hu]
          have h1 : t ≤ q + Real.log u := ht
          exact Real.exp_le_exp.2 (by linarith)
        refine ⟨⟨Real.exp (t - q), (Real.exp_pos _).le, hle.trans u.2.2⟩, hle, ?_⟩
        rw [hv]
        unfold run
        rw [if_neg (show (Real.exp (t - q) : ℝ) ≠ 0 from (Real.exp_pos _).ne'), Real.log_exp,
          add_sub_cancel]
  have hmc := matchCost_eq_zero_of_ofRaw_eq h
  have hsame : ∀ p : ℚ, (p:ℝ) ≤ q → initial η.1 p = initial ζ.1 p := by
    intro p hp
    have hpQ : (p:ℝ) ≤ Q := hp.trans hq
    set u : unitInterval := ⟨Real.exp (p - q), (Real.exp_pos _).le,
      Real.exp_le_one_iff.2 (by linarith)⟩ with hu
    have hu0 : 0 < (u:ℝ) := Real.exp_pos _
    have hup : q + Real.log u = p := by
      change q + Real.log (Real.exp (p - q)) = p
      rw [Real.log_exp, add_sub_cancel]
    obtain ⟨v, hv⟩ := initial_images hmc u
    rw [himg η u hu0, hup] at hv
    have hv0 : 0 < (v:ℝ) := by
      refine lt_of_le_of_ne v.2.1 fun h0 => ?_
      have : pt (η.1 p) ∈ prefRaw ζ q '' Iic v := by
        rw [← hv]
        exact ⟨_, mem_insert_of_mem _ ⟨p, self_mem_Iic, rfl⟩, rfl⟩
      obtain ⟨w, hw, hwz⟩ := this
      have hw0 : (w:ℝ) = 0 := le_antisymm (h0 ▸ (Subtype.coe_le_coe.2 hw)) w.2.1
      change pt (run ζ.1 q w) = pt (η.1 p) at hwz
      unfold run at hwz
      rw [if_pos hw0] at hwz
      exact hη.2 p hpQ (OnePoint.coe_injective hwz).symm
    rw [himg ζ v hv0] at hv
    set σ := q + Real.log v with hσ
    have hσQ : σ ≤ Q := by
      have : Real.log v ≤ 0 := Real.log_nonpos v.2.1 v.2.2
      linarith
    have hK : initial η.1 p = initial ζ.1 σ := OnePoint.coe_injective.image_injective hv
    have hσp : σ = p := by
      obtain ⟨hmem, hc⟩ := hm η hη p hpQ
      refine le_antisymm ?_ ?_
      · by_contra hlt
        obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (not_le.1 hlt)
        obtain ⟨hmr, hcr⟩ := hm ζ hζ r (hr2.le.trans hσQ)
        have hsub : (piece r ζ : Set ℂ) ⊆ piece p η := by
          change initial ζ.1 r ⊆ initial η.1 p
          rw [hK]
          exact insert_subset_insert (image_mono (Iic_subset_Iic.2 hr2.le))
        have := capacity_mono hmr hmem hsub
        rw [hc, hcr] at this
        exact absurd hr1 (not_lt.2 this)
      · by_contra hlt
        obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (not_le.1 hlt)
        obtain ⟨hmr, hcr⟩ := hm ζ hζ r (hr2.le.trans hpQ)
        have hsub : (piece p η : Set ℂ) ⊆ piece r ζ := by
          change initial η.1 p ⊆ initial ζ.1 r
          rw [hK]
          exact insert_subset_insert (image_mono (Iic_subset_Iic.2 hr1.le))
        have := capacity_mono hmem hmr hsub
        rw [hc, hcr] at this
        exact absurd hr2 (not_lt.2 this)
    rw [hK, hσp]
  have hlt : ∀ s < q, η.1 s = ζ.1 s := by
    intro s hs
    refine eq_of_forall_dist_le fun ε hε => ?_
    obtain ⟨d1, hd1, h1⟩ := Metric.continuousAt_iff.1 (η.1.continuous.continuousAt (x := s))
      (ε / 2) (by positivity)
    obtain ⟨d2, hd2, h2⟩ := Metric.continuousAt_iff.1 (ζ.1.continuous.continuousAt (x := s))
      (ε / 2) (by positivity)
    have hd : 0 < min d1 d2 := lt_min hd1 hd2
    obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (show s - min d1 d2 < s by linarith)
    obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (show s < min (s + min d1 d2) q from lt_min (by linarith) hs)
    have hbq : (b:ℝ) ≤ q := hb2.le.trans (min_le_right _ _)
    have hbd : (b:ℝ) < s + min d1 d2 := hb2.trans_le (min_le_left _ _)
    have haq : (a:ℝ) ≤ q := by linarith
    have hne : ¬ initial η.1 b ⊆ initial η.1 a := by
      intro hsub
      have h3 := capacity_mono (hm η hη b (hbq.trans hq)).1 (hm η hη a (haq.trans hq)).1 hsub
      rw [(hm η hη b (hbq.trans hq)).2, (hm η hη a (haq.trans hq)).2] at h3
      have : (b : ℝ) ≤ a := h3
      linarith
    obtain ⟨z, hzb, hza⟩ := not_subset.1 hne
    have hfind : ∀ ξ : N77_5RayCode.Ends, z ∈ initial ξ.1 b → z ∉ initial ξ.1 a →
        ∃ t : ℝ, (a : ℝ) < t ∧ t ≤ b ∧ ξ.1 t = z := by
      intro ξ hb ha
      rcases hb with rfl | ⟨t, ht, rfl⟩
      · exact absurd (mem_insert _ _) ha
      · exact ⟨t, not_le.1 fun hle => ha (mem_insert_of_mem _ ⟨t, hle, rfl⟩), ht, rfl⟩
    obtain ⟨t, hta, htb, htz⟩ := hfind η hzb hza
    obtain ⟨t', hta', htb', htz'⟩ := hfind ζ (hsame b hbq ▸ hzb) (hsame a haq ▸ hza)
    have hclose : ∀ r : ℝ, (a : ℝ) < r → r ≤ b → dist r s < min d1 d2 := by
      intro r hr1 hr2
      rw [Real.dist_eq, abs_sub_lt_iff]
      constructor <;> linarith
    have e1 := h1 (lt_of_lt_of_le (hclose t hta htb) (min_le_left _ _))
    have e2 := h2 (lt_of_lt_of_le (hclose t' hta' htb') (min_le_right _ _))
    rw [htz, dist_comm] at e1
    rw [htz'] at e2
    calc dist (η.1 s) (ζ.1 s) ≤ dist (η.1 s) z + dist z (ζ.1 s) := dist_triangle _ _ _
      _ ≤ ε := by linarith
  intro s hs
  have : closure (Iio q) ⊆ {x | η.1 x = ζ.1 x} :=
    closure_minimal (fun x hx => hlt x hx) (isClosed_eq η.1.continuous ζ.1.continuous)
  rw [closure_Iio] at this
  exact this hs

/-- A map which depends on a Borel map only factors through it. -/
theorem factor {X Y Z : Type*} [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace Y]
    [StandardBorelSpace Y] [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z]
    (g : X → Y) (f : X → Z) (hg : Measurable g) (hf : Measurable f)
    (h : ∀ a b, g a = g b → f a = f b) : ∃ Φ : Y → Z, Measurable Φ ∧ ∀ x, Φ (g x) = f x := by
  letI := upgradeStandardBorel Y
  have hc : Measurable[MeasurableSpace.comap g inferInstance] f := by
    intro B hB
    have h1 : AnalyticSet (g '' (f ⁻¹' B)) := (hf hB).analyticSet_image hg
    have h2 : AnalyticSet (g '' (f ⁻¹' Bᶜ)) := (hf hB.compl).analyticSet_image hg
    have hd : Disjoint (g '' (f ⁻¹' B)) (g '' (f ⁻¹' Bᶜ)) := by
      rw [disjoint_left]
      rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, e⟩
      exact hb (by rw [h b a e]; exact ha)
    obtain ⟨U, hU1, hU2, hU⟩ := h1.measurablySeparable h2 hd
    refine ⟨U, hU, Subset.antisymm (fun x hx => ?_) fun x hx => hU1 ⟨x, hx, rfl⟩⟩
    by_contra hb
    exact disjoint_left.1 hU2 ⟨x, hb, rfl⟩ hx
  obtain ⟨Φ, hΦ, e⟩ := hc.exists_eq_measurable_comp
  exact ⟨Φ, hΦ, fun x => (congrFun e x).symm⟩

theorem pref_congr (s : ℝ) (η ζ : N77_5RayCode.Ends) (h : ∀ r ≤ s, η.1 r = ζ.1 r) : pref s η.1 = pref s ζ.1 := by
  rw [pref_ofRaw, pref_ofRaw]
  refine congrArg Curve.ofRaw (ContinuousMap.ext fun u => ?_)
  change pt (run η.1 s u) = pt (run ζ.1 s u)
  unfold run
  split_ifs
  · rfl
  · rw [h]
    have : Real.log u ≤ 0 := Real.log_nonpos u.2.1 u.2.2
    linarith

theorem delta_congr {γ γ' : ℝ → ℂ} {s q : ℝ} (hs : s ≤ q) (h : ∀ r ≤ q, γ r = γ' r) :
    delta γ s q = delta γ' s q := by
  have hn : ∀ n k : ℕ, k ≤ n → n ≠ 0 → node s q n k ≤ q := by
    intro n k hk hn
    have hn' : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
    have h1 : (k:ℝ) / n ≤ 1 := by rw [div_le_one hn']; exact_mod_cast hk
    have e : node s q n k = s + (k:ℝ)/n * (q - s) := by unfold node; ring
    rw [e]
    have := mul_le_mul_of_nonneg_right h1 (sub_nonneg.2 hs)
    linarith
  have hv : vary γ s q = vary γ' s q := by
    unfold vary
    congr 1
    funext n
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' := Finset.mem_range.1 hk
    rw [h _ (hn n (k+1) hk' (by omega)), h _ (hn n k hk'.le (by omega))]
  unfold delta
  rw [hv, h q le_rfl, h s hs]

theorem measurable_delta (s q : ℝ) : Measurable fun η : C(ℝ, ℂ) => delta η s q := by
  have he : ∀ r : ℝ, Measurable fun η : C(ℝ, ℂ) => η r := fun r =>
    (continuous_eval_const r).measurable
  have hv : Measurable fun η : C(ℝ, ℂ) => vary η s q := by
    unfold vary
    exact Measurable.limsup fun n => Finset.measurable_sum _ fun k _ =>
      Complex.measurable_arg.comp ((he _).div (he _))
  unfold delta
  exact Int.measurable_floor.comp (((hv.sub (Complex.measurable_arg.comp (he q))).add
    (Complex.measurable_arg.comp (he s))).div_const _)

/-- The piece of level `-m` of two rays and the integer determine those of every earlier level. -/
theorem nest_factor (m : ℕ) (s t : ℝ) (hs : s ≤ -(m:ℝ)) (ht : t ≤ -(m:ℝ)) :
    ∃ Φ : Curve × Curve × ℤ → Curve × Curve × ℤ, Measurable Φ ∧
      ∀ η ζ : N77_5RayCode.Ends, η ∈ Good (-(m:ℝ)) → ζ ∈ Good (-(m:ℝ)) → ∀ k : ℤ,
        Φ (pref (-(m:ℝ)) η.1, pref (-(m:ℝ)) ζ.1, k) =
          (pref s η.1, pref t ζ.1, k + delta η.1 s (-(m:ℝ)) + delta ζ.1 t (-(m:ℝ))) := by
  haveI : StandardBorelSpace N77_5RayCode.Ends := measurableSet_ends.standardBorel
  haveI : StandardBorelSpace (Good (-(m:ℝ))) := (measurableSet_good _).standardBorel
  have hv : Measurable fun η : Good (-(m:ℝ)) => η.1.1 :=
    measurable_subtype_coe.comp measurable_subtype_coe
  have hp : ∀ r : ℝ, Measurable fun η : Good (-(m:ℝ)) => pref r η.1.1 := fun r =>
    (measurable_pref r).comp hv
  have hdl : ∀ r : ℝ, Measurable fun η : Good (-(m:ℝ)) => delta η.1.1 r (-(m:ℝ)) := fun r =>
    (measurable_delta r _).comp hv
  obtain ⟨Φ, hΦ, e⟩ := factor (X := Good (-(m:ℝ)) × Good (-(m:ℝ)) × ℤ)
    (fun x => (pref (-(m:ℝ)) x.1.1.1, pref (-(m:ℝ)) x.2.1.1.1, x.2.2))
    (fun x => (pref s x.1.1.1, pref t x.2.1.1.1,
      x.2.2 + delta x.1.1.1 s (-(m:ℝ)) + delta x.2.1.1.1 t (-(m:ℝ))))
    (((hp _).comp measurable_fst).prodMk
      (((hp _).comp (measurable_fst.comp measurable_snd)).prodMk (measurable_snd.comp measurable_snd)))
    (((hp _).comp measurable_fst).prodMk
      (((hp _).comp (measurable_fst.comp measurable_snd)).prodMk
        (((measurable_snd.comp measurable_snd).add ((hdl _).comp measurable_fst)).add
          ((hdl _).comp (measurable_fst.comp measurable_snd)))))
    (fun a b hab => by
      simp only [Prod.mk.injEq] at hab ⊢
      obtain ⟨h1, h2, h3⟩ := hab
      have a1 := agree a.1.2 b.1.2 le_rfl h1
      have a2 := agree a.2.1.2 b.2.1.2 le_rfl h2
      exact ⟨pref_congr s _ _ fun r hr => a1 r (hr.trans hs),
        pref_congr t _ _ fun r hr => a2 r (hr.trans ht),
        by rw [h3, delta_congr hs a1, delta_congr ht a2]⟩)
  exact ⟨Φ, hΦ, fun η ζ hη hζ k => e (⟨η, hη⟩, ⟨ζ, hζ⟩, k)⟩

end IGBlueprint.QConst
end Nc_Pieces2
