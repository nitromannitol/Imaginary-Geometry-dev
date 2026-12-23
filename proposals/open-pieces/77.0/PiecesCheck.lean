import IGBlueprint.S81EndsData
import IGBlueprint.Lib.N77_5PairRoot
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

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.QConst
abbrev Obs := Curve × Curve × ℤ
abbrev level (O : ℝ → ℝ → Curve → Obs) (m : ℕ) (A : Curve) : Obs := O (-(m : ℝ)) (-(m : ℝ)) A

def Stubs (O : ℝ → ℝ → Curve → Obs) : Prop :=
  ∀ s t A, (O s t A).1 = orderedPrefix A s ∧ (O s t A).2.1 = orderedPrefix (invertedReverse A) t

def Nest (p : PairParameters) (j : ℝ × ℝ) (O : ℝ → ℝ → Curve → Obs)
    (Φ : ℕ → ℝ → ℝ → Obs → Obs) (T : ℝ → ℝ → Obs → Obs) : Prop :=
  (∀ m s t, Measurable (Φ m s t)) ∧ (∀ s t, Measurable (T s t)) ∧
  (∀ P, fixedEnds p j P → ∀ᵐ x ∂P,
    (∀ s t : ℚ, singleEnds x.1 s t → retainedPair x.1 s t = T s t (O s t x.1)) ∧
    ∀ (m : ℕ) (s t : ℚ), (s : ℝ) ≤ -(m : ℝ) → (t : ℝ) ≤ -(m : ℝ) →
      O s t x.1 = Φ m s t (level O m x.1)) ∧
  ∀ᵐ x ∂twoCanonicalEnds p j, ∀ m m' : ℕ, m ≤ m' →
    stubWithInteger p m' x = Φ m (-(m' : ℝ)) (-(m' : ℝ)) (stubWithInteger p m x)

def Selection (p : PairParameters) (j : ℝ × ℝ) (O : ℝ → ℝ → Curve → Obs) : Prop :=
  ∀ P, fixedEnds p j P → ∀ m : ℕ,
    ∃ σ τ : ℕ → Obs → ℚ, (∀ n, Measurable (σ n)) ∧ (∀ n, Measurable (τ n)) ∧
      (∀ n o, (σ n o : ℝ) ≤ -(n : ℝ) ∧ (τ n o : ℝ) ≤ -(n : ℝ)) ∧
      ∀ᵐ x ∂P, ∀ᶠ n in atTop,
        singleEnds x.1 (σ n (level O m x.1)) (τ n (level O m x.1))

def Measurability (p : PairParameters) (j : ℝ × ℝ) (O : ℝ → ℝ → Curve → Obs) : Prop :=
  ∀ m : ℕ,
    (∀ P, fixedEnds p j P → AEMeasurable (fun x => tailStubObservation m x.1) P ∧
      AEMeasurable (fun x => level O m x.1) P) ∧
    (∀ β : ℝ, AEMeasurable (fun a : PlaneRay => a.prefixTo (-(m : ℝ)))
      (wpLaw p.q p.ρ (-β/Real.sqrt p.q))) ∧
    AEMeasurable (stubWithInteger p m) (twoCanonicalEnds p j)

def Pieces : Prop := ∀ (p : PairParameters), p.good → ∀ j : ℝ × ℝ,
  ∃ O Φ T, Stubs O ∧ Nest p j O Φ T ∧ Selection p j O ∧ Measurability p j O


end IGBlueprint.QConst
end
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
set_option autoImplicit false
noncomputable section Nc_Pieces4
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal Real

namespace IGBlueprint.QConst
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N77_5RayCode IGBlueprint.Lib.N77_5RayMeas
open IGBlueprint.Lib.N36_2Fin (NC)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] IGBlueprint.curveTopology

local instance : BorelSpace Sph := ⟨rfl⟩

theorem good_ae (p : PairParameters) (hp : p.good) (j : ℝ × ℝ) (P : Measure DirectedPair)
    (hP : fixedEnds p j P) : ∀ᵐ x ∂P, GoodCurve x.1 :=
  (IGBlueprint.Root775.geometry_ae p hp P hP.1).mono fun _ h => ⟨h.1, h.2.1, h.2.2⟩

/-! ### `Nest` -/

open Classical in
def nestMap (m : ℕ) (s t : ℝ) : Obs → Obs :=
  if h : s ≤ -(m:ℝ) ∧ t ≤ -(m:ℝ) then Classical.choose (nest_factor m s t h.1 h.2) else id

theorem nestMap_meas (m : ℕ) (s t : ℝ) : Measurable (nestMap m s t) := by
  unfold nestMap
  split_ifs with h
  · exact (Classical.choose_spec (nest_factor m s t h.1 h.2)).1
  · exact measurable_id

theorem nestMap_spec (m : ℕ) (s t : ℝ) (hs : s ≤ -(m:ℝ)) (ht : t ≤ -(m:ℝ)) (η ζ : N77_5RayCode.Ends)
    (hη : η ∈ Good (-(m:ℝ))) (hζ : ζ ∈ Good (-(m:ℝ))) (k : ℤ) :
    nestMap m s t (pref (-(m:ℝ)) η.1, pref (-(m:ℝ)) ζ.1, k) =
      (pref s η.1, pref t ζ.1, k + delta η.1 s (-(m:ℝ)) + delta ζ.1 t (-(m:ℝ))) := by
  unfold nestMap
  rw [dif_pos (⟨hs, ht⟩ : s ≤ -(m:ℝ) ∧ t ≤ -(m:ℝ))]
  exact (Classical.choose_spec (nest_factor m s t hs ht)).2 η ζ hη hζ k

theorem code_of_good {A : Curve} (hA : A ∈ properCurves) (h : stubGeometry A) (Q : ℝ) :
    ∃ η : N77_5RayCode.Ends, η ∈ Good Q ∧ ⇑η.1 = (coordinateRay A).η ∧
      ∀ s, pref s η.1 = orderedPrefix A s := by
  have he : ⇑(rayη A) = (coordinateRay A).η := rayη_eq hA h
  set η : N77_5RayCode.Ends := ⟨rayη A, rayη_mem hA h⟩ with hη
  have hc : η ∈ Clocked := clocked_of_generated h.2.1 η he
  refine ⟨η, ⟨fun r _ => (hc r).2, fun t _ => ?_⟩, he, fun s => ?_⟩
  · change rayη A t ≠ 0
    rw [he]
    exact eta_ne hA h t
  · exact pref_eq s _ _ (rayη_mem hA h) he

/-- A ray of the stationary law which is good. -/
structure GoodRay (a : PlaneRay) : Prop where
  gen : a.generated
  far : Tendsto a.η atTop (Bornology.cobounded ℂ)
  ne : ∀ t, a.η t ≠ 0

def GoodRay.code {a : PlaneRay} (h : GoodRay a) : N77_5RayCode.Ends :=
  ⟨⟨a.η, continuous_of_generated h.gen⟩, (h.gen 0).1, h.far⟩

theorem GoodRay.code_good {a : PlaneRay} (h : GoodRay a) (Q : ℝ) : h.code ∈ Good Q :=
  ⟨fun r _ => ((clocked_of_generated h.gen h.code rfl) r).2, fun t _ => h.ne t⟩

theorem GoodRay.pref {a : PlaneRay} (h : GoodRay a) (s : ℝ) :
    N77_5RayMeas.pref s h.code.1 = a.prefixTo s :=
  pref_eq s _ _ h.code.2 rfl

def phase (p : PairParameters) (a : PlaneRay) (t : ℝ) : ℝ :=
  circlePhase p a t + angleCorrection p a t

theorem GoodRay.lift {a : PlaneRay} (h : GoodRay a) (p : PairParameters) (hρ : -2 < p.ρ) :
    IsLift a.η (phase p a) := by
  have e : phase p a = fun t => (a.tipLog t).im := by
    funext t
    have h1 : (a.tipLog t).im = (N29_1.drvLog a t).im + a.U t := by
      rw [N29_1.tipLog_eq_drvLog]
      simp
    have h2 : p.ρ + 2 ≠ 0 := by linarith
    rw [h1, ← N75_0Fin.reciprocalCorrection_eq]
    simp only [phase, circlePhase, angleCorrection, PlaneRay.reciprocalCenter,
      PlaneRay.reciprocalU]
    ring
  have hc : Continuous fun t => a.tipLog t := N29_1.continuous_tipLog h.gen h.ne
  rw [e]
  refine ⟨Complex.continuous_im.comp hc, fun s => ?_⟩
  have h1 : Complex.exp (a.tipLog s) = a.η s := by
    refine N29_1.exp_tipLog ?_ (h.ne s)
    exact ((h.gen s).2.2.2 s le_rfl).2.1
  rw [← h1, Complex.norm_exp]
  unfold cis
  rw [Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im]

theorem stub_int {a b : PlaneRay} (ha : GoodRay a) (hb : GoodRay b) (p : PairParameters)
    (hρ : -2 < p.ρ) (n : ℕ) (k : ℤ) :
    stubWithInteger p n ((a, b), k) = (a.prefixTo (-(n:ℝ)), b.prefixTo (-(n:ℝ)),
      k - turns a.η (phase p a) (-(n:ℝ)) - turns b.η (phase p b) (-(n:ℝ))) := by
  have h1 := turns_spec (ha.lift p hρ) (-(n:ℝ)) (ha.ne _)
  have h2 := turns_spec (hb.lift p hρ) (-(n:ℝ)) (hb.ne _)
  refine Prod.ext rfl (Prod.ext rfl ?_)
  set t := (-(n:ℝ)) with ht
  set u := turns a.η (phase p a) t with hu
  set v := turns b.η (phase p b) t with hv
  change ⌊(fullTurn * k - circlePhase p a t - circlePhase p b t - angleCorrection p a t -
    angleCorrection p b t + (a.η t).arg + (b.η t).arg)/fullTurn⌋ = k - u - v
  have : (fullTurn * k - circlePhase p a t - circlePhase p b t - angleCorrection p a t -
      angleCorrection p b t + (a.η t).arg + (b.η t).arg)/fullTurn = ((k - u - v : ℤ) : ℝ) := by
    rw [div_eq_iff fullTurn_pos.ne']
    unfold phase at h1 h2
    push_cast
    linear_combination -h1 - h2
  rw [this, Int.floor_intCast]

theorem params (p : PairParameters) (hp : p.good) : 0 < p.q ∧ -2 < p.ρ := by
  have hq : 0 < p.q := hp.1.1
  refine ⟨hq, ?_⟩
  have hl : 0 < lam p.q := div_pos Real.pi_pos (Real.sqrt_pos.2 hq)
  have hr : 0 < p.r := hp.2.1.trans hp.2.2
  have e : p.ρ = p.r / lam p.q - 2 := by
    unfold PairParameters.ρ PairParameters.left PairParameters.right
    ring
  rw [e]
  linarith [div_pos hr hl]

theorem rays_ae (p : PairParameters) (hp : p.good) (j : ℝ × ℝ) :
    ∀ᵐ x ∂twoCanonicalEnds p j, GoodRay x.1.1 ∧ GoodRay x.1.2 := by
  obtain ⟨hq, hρ⟩ := params p hp
  have h : ∀ μ : ℝ, ∀ᵐ e ∂wpLaw p.q p.ρ μ, GoodRay e := fun μ =>
    (N38_6Fin.wp_reg μ hq hρ).mono fun e h => ⟨h.1, h.2.1, h.2.2⟩
  have : ∀ μ : ℝ, IsProbabilityMeasure (wpLaw p.q p.ρ μ) := fun μ => (N38_6Fin.wp_law' μ hq hρ).1
  unfold twoCanonicalEnds
  set μ1 := wpLaw p.q p.ρ (-j.1/Real.sqrt p.q) with hμ1
  set μ2 := wpLaw p.q p.ρ (-j.2/Real.sqrt p.q) with hμ2
  have h1 : ∀ᵐ x ∂(μ1.prod μ2).prod integerReference, GoodRay x.1.1 :=
    (Measure.quasiMeasurePreserving_fst.comp Measure.quasiMeasurePreserving_fst).ae (h _)
  have h2 : ∀ᵐ x ∂(μ1.prod μ2).prod integerReference, GoodRay x.1.2 :=
    (Measure.quasiMeasurePreserving_snd.comp Measure.quasiMeasurePreserving_fst).ae (h _)
  filter_upwards [h1, h2] with x a b using ⟨a, b⟩

theorem nest_holds (p : PairParameters) (hp : p.good) (j : ℝ × ℝ) :
    Nest p j obs nestMap readPair := by
  obtain ⟨hq, hρ⟩ := params p hp
  refine ⟨fun m s t => nestMap_meas m s t, fun s t => ?_, fun P hP => ?_, ?_⟩
  · unfold readPair
    have hv : Measurable fun o : Obs => (value o.2.1.finish).arg :=
      Complex.measurable_arg.comp (N1_1.measurable_value.comp
        (N17_2Ends.continuous_finish.measurable.comp (measurable_fst.comp measurable_snd)))
    exact measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
      ((measurable_snd.comp measurable_snd).sub (Measurable.ite
        (hv (measurableSet_singleton π)) measurable_const measurable_const)))
  · filter_upwards [good_ae p hp j P hP] with x g
    obtain ⟨k, hk⟩ := obs_good g
    refine ⟨fun s t hs => (hk s t).2 hs, fun m s t hs ht => ?_⟩
    obtain ⟨η, hη, he, hpη⟩ := code_of_good g.proper g.ahead (-(m:ℝ))
    obtain ⟨ζ, hζ, hf, hpζ⟩ := code_of_good g.proper' g.behind (-(m:ℝ))
    have hL1 : IsLift η.1 (rayArg x.1) := he ▸ rayArg_lift g.proper g.ahead
    have hL2 : IsLift ζ.1 (rayArg (invertedReverse x.1)) := hf ▸ rayArg_lift g.proper' g.behind
    have n1 : ∀ r, η.1 r ≠ 0 := fun r => he ▸ eta_ne g.proper g.ahead r
    have n2 : ∀ r, ζ.1 r ≠ 0 := fun r => hf ▸ eta_ne g.proper' g.behind r
    have hlev : level obs m x.1 = (pref (-(m:ℝ)) η.1, pref (-(m:ℝ)) ζ.1,
        k - turns η.1 (rayArg x.1) (-(m:ℝ)) -
          turns ζ.1 (rayArg (invertedReverse x.1)) (-(m:ℝ))) := by
      refine Prod.ext (hpη _).symm (Prod.ext (hpζ _).symm ?_)
      change (obs (-(m:ℝ)) (-(m:ℝ)) x.1).2.2 = _
      rw [(hk _ _).1, he, hf]
    rw [hlev, nestMap_spec m s t hs ht η ζ hη hζ]
    refine Prod.ext (hpη _).symm (Prod.ext (hpζ _).symm ?_)
    change (obs s t x.1).2.2 = _
    rw [(hk _ _).1, delta_eq hL1 n1, delta_eq hL2 n2, he, hf]
    ring
  · filter_upwards [rays_ae p hp j] with x hx
    intro m m' hm
    obtain ⟨⟨a, b⟩, k⟩ := x
    obtain ⟨ha, hb⟩ := hx
    have hm' : -(m':ℝ) ≤ -(m:ℝ) := neg_le_neg (by exact_mod_cast hm)
    rw [stub_int ha hb p hρ, stub_int ha hb p hρ, ← ha.pref, ← hb.pref, ← ha.pref, ← hb.pref,
      nestMap_spec m _ _ hm' hm' _ _ (ha.code_good _) (hb.code_good _)]
    refine Prod.ext rfl (Prod.ext rfl ?_)
    have d1 := delta_eq (ha.lift p hρ) ha.ne (-(m':ℝ)) (-(m:ℝ))
    have d2 := delta_eq (hb.lift p hρ) hb.ne (-(m':ℝ)) (-(m:ℝ))
    change _ = _ - _ - _ + delta a.η _ _ + delta b.η _ _
    rw [d1, d2]
    ring

/-! ### `Selection` -/

/-- Times at which the tip is met once fill an open dense set. -/
def Loose (η : ℝ → ℂ) := ∃ U : Set ℝ, IsOpen U ∧ Dense U ∧ ∀ s ∈ U, Once η s

theorem loose_ahead {A : Curve} (g : GoodCurve A) {a : Passage}
    (h : IGBlueprint.Lib.N77_2Fin.Cuts a.pos) (hA : a.lifts A) : Loose (coordinateRay A).η := by
  obtain ⟨e, c, -, hR, hη, hpath⟩ := IGBlueprint.Lib.N77_2Fin.stub_of_lift h hA
  have hf := h.line
  have hfar : Tendsto e.η atTop (Bornology.cobounded ℂ) := by
    rw [← tendsto_norm_atTop_iff_cobounded]
    have h1 : Tendsto (fun t => (a.pos (c t)).re) atTop atTop := hf.hi.comp c.tendsto_atTop
    refine (Real.tendsto_exp_atTop.comp h1).congr fun t => ?_
    rw [hη, Complex.norm_exp]
    rfl
  have G : GoodRay e := ⟨hR.gen, hfar, hR.ne⟩
  have heq : e.η = (coordinateRay A).η := by
    have h1 : (coordinateRay A).path = A := g.ahead.1
    have h2 : G.code = ⟨rayη A, rayη_mem g.proper g.ahead⟩ := by
      refine eq_of_path_eq (clocked_of_generated G.gen G.code rfl)
        (clocked_of_generated g.ahead.2.1 _ (rayη_eq g.proper g.ahead)) ?_
      rw [← path_eq e G.code rfl, ← path_eq (coordinateRay A) _ (rayη_eq g.proper g.ahead),
        hpath, h1]
    have h3 : ⇑G.code.1 = ⇑(rayη A) := by rw [h2]
    exact h3.trans (rayη_eq g.proper g.ahead)
  set Ω : Set ℝ := {u | ∀ n : ℤ, n ≠ 0 → a.pos u ∉ range (deck n ∘ a.pos)} with hΩ
  have hclosed : ∀ n : ℤ, IsClosed (range (deck n ∘ a.pos)) := by
    intro n
    have hp := IGBlueprint.Lib.N77_2Fin.proper_deck hf n
    have : IsClosedEmbedding (deck n ∘ a.pos) := by
      refine Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap hp.cont hp.inj ?_
      refine IsProperMap.isClosedMap (isProperMap_iff_tendsto_cocompact.2 ⟨hp.cont, ?_⟩)
      rw [cocompact_eq_atBot_atTop, tendsto_sup, ← Metric.cobounded_eq_cocompact,
        ← tendsto_norm_atTop_iff_cobounded, ← tendsto_norm_atTop_iff_cobounded]
      exact ⟨hp.tendsto_norm_atBot, hp.tendsto_norm_atTop⟩
    exact this.isClosed_range
  have hopen : IsOpen Ω := by
    refine isOpen_iff_mem_nhds.2 fun u0 hu0 => ?_
    obtain ⟨M, hM⟩ := IGBlueprint.Lib.N77_2Fin.local_finite hf (a.pos u0)
    have h1 : ∀ᶠ u in 𝓝 u0, a.pos u ∈ Metric.ball (a.pos u0) 1 :=
      hf.cont.continuousAt (Metric.ball_mem_nhds _ one_pos)
    have h2 : ∀ᶠ u in 𝓝 u0, ∀ n ∈ Finset.Icc (-(M:ℤ)) M, n ≠ 0 →
        a.pos u ∉ range (deck n ∘ a.pos) := by
      refine (Finset.eventually_all _).2 fun n _ => ?_
      by_cases hn : n = 0
      · exact Eventually.of_forall fun _ h => absurd hn h
      · have h3 := hf.cont.continuousAt.preimage_mem_nhds
          ((hclosed n).isOpen_compl.mem_nhds (hu0 n hn))
        exact Filter.mem_of_superset h3 fun _ h _ => h
    filter_upwards [h1, h2] with u a1 a2
    intro n hn hmem
    obtain ⟨v, hv⟩ := hmem
    have h3 : n.natAbs ≤ M := hM n v (by
      change deck n (a.pos v) = a.pos u at hv
      rw [hv]; exact a1)
    exact a2 n (Finset.mem_Icc.2 (by omega)) hn ⟨v, hv⟩
  refine ⟨c ⁻¹' Ω, hopen.preimage c.continuous, dense_of_exists_between fun x y hxy => ?_,
    fun s hs s' hs' => ?_⟩
  · obtain ⟨u, hu, hu'⟩ := h.thin (c x) (c y) (c.strictMono hxy)
    refine ⟨c.symm u, show c (c.symm u) ∈ Ω by rw [c.apply_symm_apply]; exact hu', ?_, ?_⟩
    · have := c.symm.strictMono hu.1
      rwa [c.symm_apply_apply] at this
    · have := c.symm.strictMono hu.2
      rwa [c.symm_apply_apply] at this
  · rw [← heq, hη, hη] at hs'
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 hs'
    have h1 : a.pos (c s) = deck (-n) (a.pos (c s')) := by
      unfold deck
      rw [hn]
      unfold fullTurn
      push_cast
      ring
    by_cases h0 : n = 0
    · rw [h0] at hn
      simp at hn
      exact c.injective (hf.inj hn)
    · exact absurd ⟨c s', h1.symm⟩ (hs (-n) (neg_ne_zero.2 h0))

theorem loose_behind {A : Curve} (g : GoodCurve A) (h : Loose (coordinateRay A).η) :
    Loose (coordinateRay (invertedReverse A)).η := by
  obtain ⟨U, hU, hUd, hUo⟩ := h
  set B := invertedReverse A with hB
  obtain ⟨e, he, -, -⟩ := two_ends g.proper
  have hBp : B ∈ properCurves := g.proper'
  have hcI : ∀ t, (coordinateRay B).capTime B t ∈ Ioo (0:ℝ) 1 := fun t =>
    N77_5RayMeas.capTime_mem g.behind t
  set x : ℝ → ℝ := fun t => isoR e.symm ((coordinateRay B).capTime B t) with hx
  have hxI : ∀ t, x t ∈ Ioo (0:ℝ) 1 := by
    intro t
    have h1 := iso_mem_Ioo e.symm (t := ⟨_, (hcI t).1.le, (hcI t).2.le⟩) (hcI t)
    have h2 : x t = e.symm ⟨_, (hcI t).1.le, (hcI t).2.le⟩ :=
      isoR_coe e.symm ⟨_, (hcI t).1.le, (hcI t).2.le⟩
    exact h2 ▸ h1
  have hex : ∀ t, ∃ s, (coordinateRay A).capTime A s = 1 - x t := fun t =>
    cap_onto g.ahead ⟨by linarith [(hxI t).2], by linarith [(hxI t).1]⟩
  choose γ hγ using hex
  have hA : StrictMono ((coordinateRay A).capTime A) := g.ahead.2.2.2.1
  have hBm : StrictMono ((coordinateRay B).capTime B) := g.behind.2.2.2.1
  have hxm : StrictMono x := by
    intro a b hab
    have h1 := hBm hab
    have h2 : (⟨_, (hcI a).1.le, (hcI a).2.le⟩ : unitInterval) < ⟨_, (hcI b).1.le, (hcI b).2.le⟩ :=
      h1
    have h3 := e.symm.strictMono h2
    have ea : x a = e.symm ⟨_, (hcI a).1.le, (hcI a).2.le⟩ :=
      isoR_coe e.symm ⟨_, (hcI a).1.le, (hcI a).2.le⟩
    have eb : x b = e.symm ⟨_, (hcI b).1.le, (hcI b).2.le⟩ :=
      isoR_coe e.symm ⟨_, (hcI b).1.le, (hcI b).2.le⟩
    rw [ea, eb]
    exact h3
  have hanti : StrictAnti γ := by
    intro a b hab
    have : (coordinateRay A).capTime A (γ b) < (coordinateRay A).capTime A (γ a) := by
      rw [hγ, hγ]
      linarith [hxm hab]
    exact hA.lt_iff_lt.1 this
  have hsurj : Function.Surjective γ := by
    intro s
    have hu := N77_5RayMeas.capTime_mem g.ahead s
    set u := (coordinateRay A).capTime A s with huu
    have hu' : 1 - u ∈ Ioo (0:ℝ) 1 := ⟨by linarith [hu.2], by linarith [hu.1]⟩
    set w : unitInterval := ⟨1 - u, hu'.1.le, hu'.2.le⟩ with hw
    have hy := iso_mem_Ioo e (t := w) hu'
    obtain ⟨t, ht⟩ := cap_onto g.behind hy
    refine ⟨t, hA.injective ?_⟩
    have h1 : x t = 1 - u := by
      change isoR e.symm ((coordinateRay B).capTime B t) = 1 - u
      rw [ht, isoR_coe e.symm (e w), e.symm_apply_apply]
    rw [hγ, h1, ← huu]
    ring
  have hcont : Continuous γ := by
    have h1 : Continuous fun t => -γ t := by
      refine Monotone.continuous_of_surjective (fun a b hab => neg_le_neg (hanti.antitone hab))
        fun y => ?_
      obtain ⟨t, ht⟩ := hsurj (-y)
      exact ⟨t, by rw [ht, neg_neg]⟩
    exact (continuous_neg.comp h1).congr fun t => neg_neg _
  have hrel : ∀ t, (coordinateRay A).η (γ t) = ((coordinateRay B).η t)⁻¹ := by
    intro t
    obtain ⟨h1, -, h2, -⟩ := tau_spec g e he t
    have h3 := run_cap g.proper g.ahead (γ t)
    rw [hγ] at h3
    have h4 : A.run (1 - x t) = invert (pt ((coordinateRay B).η t)) := by
      rw [show 1 - x t = tau A t from h1.symm]
      exact h2
    rw [h4, invert_pt, if_neg (eta_ne hBp g.behind t)] at h3
    exact (OnePoint.coe_injective h3).symm
  refine ⟨γ ⁻¹' U, hU.preimage hcont, dense_of_exists_between fun a b hab => ?_,
    fun t ht t' ht' => ?_⟩
  · obtain ⟨u, hu, h1, h2⟩ := hUd.exists_between (hanti hab)
    obtain ⟨t, rfl⟩ := hsurj u
    exact ⟨t, hu, hanti.lt_iff_gt.1 h2, hanti.lt_iff_gt.1 h1⟩
  · refine hanti.injective (hUo _ ht _ ?_)
    rw [hrel, hrel, ht']

/-- Being met once before the level `-m` is read from the piece at that level. -/
theorem single_set (m : ℕ) (r : ℝ) (hr : r ≤ -(m:ℝ)) : ∃ G : Set Curve, MeasurableSet G ∧
    ∀ η : N77_5RayCode.Ends, η ∈ Good (-(m:ℝ)) →
      (pref (-(m:ℝ)) η.1 ∈ G ↔ ∀ s ≤ -(m:ℝ), η.1 s = η.1 r → s = r) := by
  haveI : StandardBorelSpace N77_5RayCode.Ends := measurableSet_ends.standardBorel
  haveI : StandardBorelSpace (Good (-(m:ℝ))) := (measurableSet_good _).standardBorel
  have hW : MeasurableSet {η : N77_5RayCode.Ends | ∀ s ≤ -(m:ℝ), η.1 s = η.1 r → s = r} := by
    have e : {η : N77_5RayCode.Ends | ∀ s ≤ -(m:ℝ), η.1 s = η.1 r → s = r}ᶜ = ⋃ N : ℕ,
        {η : N77_5RayCode.Ends | ∃ s ∈ Icc (-(N:ℝ)) (-(m:ℝ)) ∩ {s | 1/((N:ℝ)+1) ≤ |s - r|}, η.1 s = η.1 r} := by
      ext η
      simp only [mem_compl_iff, mem_setOf_eq, mem_iUnion]
      constructor
      · intro h
        push_neg at h
        obtain ⟨s, hs, h1, h2⟩ := h
        have h3 : 0 < |s - r| := abs_pos.2 (sub_ne_zero.2 h2)
        obtain ⟨N1, hN1⟩ := exists_nat_one_div_lt h3
        obtain ⟨N2, hN2⟩ := exists_nat_ge (-s)
        refine ⟨max N1 N2, s, ⟨⟨?_, hs⟩, ?_⟩, h1⟩
        · have : (N2:ℝ) ≤ (max N1 N2 : ℕ) := by exact_mod_cast le_max_right _ _
          linarith
        · refine le_trans ?_ hN1.le
          apply one_div_le_one_div_of_le (by positivity)
          have : (N1:ℝ) ≤ (max N1 N2 : ℕ) := by exact_mod_cast le_max_left _ _
          linarith
      · rintro ⟨N, s, ⟨hs, h1⟩, h2⟩ h
        have h3 := h s hs.2 h2
        rw [mem_setOf_eq, h3, sub_self, abs_zero] at h1
        exact absurd h1 (not_le.2 (by positivity))
    refine MeasurableSet.of_compl ?_
    rw [e]
    refine MeasurableSet.iUnion fun N => IsClosed.measurableSet ?_
    set K : Set ℝ := Icc (-(N:ℝ)) (-(m:ℝ)) ∩ {s | 1/((N:ℝ)+1) ≤ |s - r|} with hK
    have hKc : IsCompact K := isCompact_Icc.inter_right
      (isClosed_le continuous_const (continuous_id.sub continuous_const).abs)
    haveI : CompactSpace K := isCompact_iff_compactSpace.1 hKc
    have he : Continuous fun q : N77_5RayCode.Ends × K => q.1.1 q.2.1 :=
      continuous_eval.comp ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))
    have hr' : Continuous fun q : N77_5RayCode.Ends × K => q.1.1 r :=
      (continuous_eval_const r).comp (continuous_subtype_val.comp continuous_fst)
    have e2 : {η : N77_5RayCode.Ends | ∃ s ∈ K, η.1 s = η.1 r} = Prod.fst '' {q : N77_5RayCode.Ends × K | q.1.1 q.2.1 = q.1.1 r} := by
      ext η
      constructor
      · rintro ⟨s, hs, h⟩
        exact ⟨(η, ⟨s, hs⟩), h, rfl⟩
      · rintro ⟨q, h, rfl⟩
        exact ⟨q.2.1, q.2.2, h⟩
    rw [e2]
    exact isClosedMap_fst_of_compactSpace _ (isClosed_eq he hr')
  have hv : Measurable fun η : Good (-(m:ℝ)) => η.1.1 :=
    measurable_subtype_coe.comp measurable_subtype_coe
  obtain ⟨Φ, hΦ, e⟩ := factor (X := Good (-(m:ℝ))) (Y := Curve) (Z := Prop)
    (fun η => pref (-(m:ℝ)) η.1.1) (fun η => ∀ s ≤ -(m:ℝ), η.1.1 s = η.1.1 r → s = r)
    ((measurable_pref _).comp hv) (measurableSet_setOf.1 (measurable_subtype_coe hW))
    (fun a b hab => by
      have h1 := agree a.2 b.2 le_rfl hab
      refine propext (forall₂_congr fun s hs => ?_)
      rw [h1 s hs, h1 r hr])
  refine ⟨{c | Φ c}, measurableSet_setOf.2 hΦ, fun η hη => ?_⟩
  change Φ (pref (-(m:ℝ)) η.1) ↔ _
  rw [e ⟨η, hη⟩]

theorem choose_times (m : ℕ) (G : ℚ → Set Curve) (hG : ∀ r, MeasurableSet (G r)) :
    ∃ σ : ℕ → Curve → ℚ, (∀ n, Measurable (σ n)) ∧ (∀ n c, (σ n c : ℝ) ≤ -(n:ℝ)) ∧
      ∀ (n : ℕ) c, (∃ r : ℚ, (r:ℝ) ≤ -(n:ℝ) ∧ (r:ℝ) ≤ -(m:ℝ) ∧ c ∈ G r) →
        (σ n c : ℝ) ≤ -(m:ℝ) ∧ c ∈ G (σ n c) := by
  classical
  set d : ℕ → ℚ := Denumerable.ofNat ℚ with hd
  have hsurj : ∀ q, ∃ k, d k = q := fun q =>
    ⟨(Denumerable.eqv ℚ) q, by rw [hd]; exact (Denumerable.eqv ℚ).symm_apply_apply q⟩
  set Q : ℕ → Curve → ℚ → Prop := fun n c r =>
    (r:ℝ) ≤ -(n:ℝ) ∧ (r:ℝ) ≤ -(m:ℝ) ∧ c ∈ G r with hQ
  set R : ℕ → Curve → ℕ → Prop := fun n c k =>
    Q n c (d k) ∨ ((¬ ∃ r, Q n c r) ∧ d k = -((n:ℚ) + m)) with hR
  have hex : ∀ n c, ∃ k, R n c k := by
    intro n c
    by_cases h : ∃ r, Q n c r
    · obtain ⟨r, hr⟩ := h
      obtain ⟨k, hk⟩ := hsurj r
      exact ⟨k, Or.inl (hk.symm ▸ hr)⟩
    · obtain ⟨k, hk⟩ := hsurj (-((n:ℚ) + m))
      exact ⟨k, Or.inr ⟨h, hk⟩⟩
  have hQm : ∀ n r, MeasurableSet {c | Q n c r} := by
    intro n r
    exact (MeasurableSet.const _).inter ((MeasurableSet.const _).inter (hG r))
  have hRm : ∀ n k, MeasurableSet {c | R n c k} := by
    intro n k
    have h1 : MeasurableSet {c | ∃ r, Q n c r} := by
      have e : {c | ∃ r, Q n c r} = ⋃ r, {c | Q n c r} := by ext; simp
      rw [e]
      exact MeasurableSet.iUnion (hQm n)
    exact (hQm n _).union (h1.compl.inter (MeasurableSet.const _))
  refine ⟨fun n c => d (Nat.find (hex n c)), fun n => ?_, fun n c => ?_, fun n c h => ?_⟩
  · exact (measurable_of_countable d).comp (measurable_find (hex n) (hRm n))
  · change (d (Nat.find (hex n c)) : ℝ) ≤ -(n:ℝ)
    rcases Nat.find_spec (hex n c) with h | h
    · exact h.1
    · rw [h.2]
      push_cast
      have : (0:ℝ) ≤ m := Nat.cast_nonneg m
      linarith
  · rcases Nat.find_spec (hex n c) with h' | h'
    · exact h'.2
    · exact absurd h h'.1

/-- A good path does not come back after time `-m` to what it does long before. -/
theorem far {η : ℝ → ℂ} (hc : Continuous η) (h0 : Tendsto η atBot (𝓝 0))
    (h1 : Tendsto η atTop (Bornology.cobounded ℂ)) (hne : ∀ t, η t ≠ 0) (m : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ r ≤ -(n:ℝ), ∀ s, m ≤ s → η s ≠ η r := by
  obtain ⟨T, hT⟩ : ∃ T, ∀ s ≥ T, 1 ≤ ‖η s‖ :=
    eventually_atTop.1 ((tendsto_norm_atTop_iff_cobounded.2 h1).eventually_ge_atTop 1)
  obtain ⟨δ, hδ, hδ'⟩ : ∃ δ > 0, ∀ s, m ≤ s → δ ≤ ‖η s‖ := by
    rcases (Icc m T).eq_empty_or_nonempty with h | h
    · refine ⟨1, one_pos, fun s hs => hT s ?_⟩
      by_contra hlt
      exact eq_empty_iff_forall_notMem.1 h s ⟨hs, (not_le.1 hlt).le⟩
    · obtain ⟨z, -, hz⟩ := isCompact_Icc.exists_isMinOn h hc.norm.continuousOn
      refine ⟨min 1 ‖η z‖, lt_min one_pos (norm_pos_iff.2 (hne z)), fun s hs => ?_⟩
      rcases le_total s T with h | h
      · exact (min_le_right _ _).trans (hz ⟨hs, h⟩)
      · exact (min_le_left _ _).trans (hT s h)
  have h2 : ∀ᶠ r in atBot, ‖η r‖ < δ :=
    (tendsto_zero_iff_norm_tendsto_zero.1 h0).eventually (gt_mem_nhds hδ)
  obtain ⟨R, hR⟩ := eventually_atBot.1 h2
  obtain ⟨N, hN⟩ := exists_nat_ge (-R)
  filter_upwards [eventually_ge_atTop N] with n hn r hr s hs heq
  have : (N:ℝ) ≤ n := by exact_mod_cast hn
  have h3 := hR r (by linarith)
  rw [← heq] at h3
  exact absurd h3 (not_lt.2 (hδ' s hs))

theorem once_chosen {A : Curve} (hA : A ∈ properCurves) (h : stubGeometry A)
    (hl : Loose (coordinateRay A).η) (m : ℕ) (G : ℚ → Set Curve)
    (hG : ∀ r : ℚ, (r:ℝ) ≤ -(m:ℝ) → ∀ η : N77_5RayCode.Ends, η ∈ Good (-(m:ℝ)) →
      (pref (-(m:ℝ)) η.1 ∈ G r ↔ ∀ s ≤ -(m:ℝ), η.1 s = η.1 r → s = r))
    (σ : ℕ → Curve → ℚ) (hσ : ∀ n c, (σ n c : ℝ) ≤ -(n:ℝ))
    (hσ' : ∀ (n : ℕ) c, (∃ r : ℚ, (r:ℝ) ≤ -(n:ℝ) ∧ (r:ℝ) ≤ -(m:ℝ) ∧ c ∈ G r) →
        (σ n c : ℝ) ≤ -(m:ℝ) ∧ c ∈ G (σ n c)) :
    ∀ᶠ n in atTop, singleTip A (σ n (orderedPrefix A (-(m:ℝ)))) := by
  obtain ⟨η, hη, he, hpη⟩ := code_of_good hA h (-(m:ℝ))
  obtain ⟨U, hU, hUd, hUo⟩ := hl
  have h0 : Tendsto η.1 atBot (𝓝 0) := η.2.1
  filter_upwards [far η.1.continuous h0 η.2.2 (fun t => he ▸ eta_ne hA h t) (-(m:ℝ))] with n hn
  have hcp : pref (-(m:ℝ)) η.1 = orderedPrefix A (-(m:ℝ)) := hpη _
  generalize orderedPrefix A (-(m:ℝ)) = c at hcp ⊢
  have hex : ∃ r : ℚ, (r:ℝ) ≤ -(n:ℝ) ∧ (r:ℝ) ≤ -(m:ℝ) ∧ c ∈ G r := by
    obtain ⟨u, hu, -, hu'⟩ := hUd.exists_between
      (show min (-(n:ℝ)) (-(m:ℝ)) - 1 < min (-(n:ℝ)) (-(m:ℝ)) by linarith)
    obtain ⟨r, hr⟩ := Rat.denseRange_cast.exists_mem_open
      (hU.inter (isOpen_Iio (a := min (-(n:ℝ)) (-(m:ℝ))))) ⟨u, hu, hu'⟩
    have hr1 : (r:ℝ) ≤ -(n:ℝ) := (lt_of_lt_of_le hr.2 (min_le_left _ _)).le
    have hr2 : (r:ℝ) ≤ -(m:ℝ) := (lt_of_lt_of_le hr.2 (min_le_right _ _)).le
    refine ⟨r, hr1, hr2, ?_⟩
    rw [← hcp, hG r hr2 η hη]
    intro s _ hs
    rw [he] at hs
    exact hUo _ hr.1 s hs
  obtain ⟨h1, h2⟩ := hσ' n c hex
  have h3 : ∀ s ≤ -(m:ℝ), η.1 s = η.1 (σ n c) → s = σ n c :=
    (hG (σ n c) h1 η hη).1 (by rw [hcp]; exact h2)
  rw [singleTip_iff hA h]
  intro s hs
  rw [← he] at hs
  by_cases hsm : s ≤ -(m:ℝ)
  · exact h3 s hsm hs
  · exact absurd hs (hn _ (hσ n c) s (not_le.1 hsm).le)

theorem selection_holds (p : PairParameters) (hp : p.good) (j : ℝ × ℝ) : Selection p j obs := by
  intro P hP m
  have hsel : ∀ r : ℚ, ∃ G : Set Curve, MeasurableSet G ∧ ((r:ℝ) ≤ -(m:ℝ) →
      ∀ η : N77_5RayCode.Ends, η ∈ Good (-(m:ℝ)) →
        (pref (-(m:ℝ)) η.1 ∈ G ↔ ∀ s ≤ -(m:ℝ), η.1 s = η.1 r → s = r)) := by
    intro r
    by_cases hr : (r:ℝ) ≤ -(m:ℝ)
    · obtain ⟨G, h1, h2⟩ := single_set m r hr
      exact ⟨G, h1, fun _ => h2⟩
    · exact ⟨∅, MeasurableSet.empty, fun h => absurd h hr⟩
  choose G hGm hG using hsel
  obtain ⟨σ, hσm, hσ, hσ'⟩ := choose_times m G hGm
  refine ⟨fun n o => σ n o.1, fun n o => σ n o.2.1, fun n => (hσm n).comp measurable_fst,
    fun n => (hσm n).comp (measurable_fst.comp measurable_snd),
    fun n o => ⟨hσ n _, hσ n _⟩, ?_⟩
  filter_upwards [good_ae p hp j P hP, IGBlueprint.Lib.N77_2Fin.ae_ordered hP.1.2.2.1] with x g hx
  obtain ⟨B', hB'⟩ := hx
  have hc := IGBlueprint.Lib.N77_2Fin.cuts_of_ordered hB'
  have hl := loose_ahead g hc.1 hB'.1
  have hl' := loose_behind g hl
  have h1 := once_chosen g.proper g.ahead hl m G hG σ hσ hσ'
  have h2 := once_chosen g.proper' g.behind hl' m G hG σ hσ hσ'
  set s : ℕ → ℝ := fun n => σ n (orderedPrefix x.1 (-(m:ℝ))) with hs
  set t : ℕ → ℝ := fun n => σ n (orderedPrefix (invertedReverse x.1) (-(m:ℝ))) with ht
  have hbot : ∀ u : ℕ → ℝ, (∀ n : ℕ, u n ≤ -(n:ℝ)) → Tendsto u atTop atBot := fun u hu =>
    tendsto_atBot_mono hu (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
  have hs' : Tendsto s atTop atBot := hbot s fun n => hσ n _
  have ht' : Tendsto t atTop atBot := hbot t fun n => hσ n _
  have hcA : Tendsto (fun n => (coordinateRay x.1).capTime x.1 (s n)) atTop (𝓝 0) :=
    g.ahead.2.2.2.2.2.1.comp hs'
  have hcB : Tendsto (fun n => (coordinateRay (invertedReverse x.1)).capTime (invertedReverse x.1)
      (t n)) atTop (𝓝 0) := g.behind.2.2.2.2.2.1.comp ht'
  obtain ⟨e, he, -, -⟩ := two_ends g.proper
  have hiso : Continuous (isoR e.symm) := by
    unfold isoR
    exact continuous_subtype_val.comp (e.symm.toHomeomorph.continuous.comp continuous_projIcc)
  have htau : Tendsto (fun n => 1 - isoR e.symm ((coordinateRay (invertedReverse x.1)).capTime
      (invertedReverse x.1) (t n))) atTop (𝓝 1) := by
    have h3 : Tendsto (isoR e.symm) (𝓝 0) (𝓝 0) := by
      have := hiso.tendsto 0
      rwa [isoR_zero] at this
    have := (tendsto_const_nhds (x := (1:ℝ))).sub (h3.comp hcB)
    rwa [sub_zero] at this
  filter_upwards [h1, h2, hcA.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num)),
    htau.eventually (lt_mem_nhds (show (1:ℝ)/2 < 1 by norm_num))] with n a1 a2 a3 a4
  refine ⟨a1, a2, ?_⟩
  have h4 := tau_spec g e he (t n)
  change (coordinateRay x.1).capTime x.1 (s n) < outerTime x.1 (t n)
  rw [h4.2.2.2 a2, h4.1]
  exact a3.trans a4

/-! ### `Measurability` -/

theorem aemeasurable_tau (p : PairParameters) (hp : p.good) (j : ℝ × ℝ) (P : Measure DirectedPair)
    (hP : fixedEnds p j P) (t : ℝ) : AEMeasurable (fun x : DirectedPair => tau x.1 t) P := by
  haveI : IsProbabilityMeasure P := hP.1.1
  refine NullMeasurable.aemeasurable ?_
  refine measurable_of_Ioi (δ := NullMeasurableSpace DirectedPair P) fun c => ?_
  set F : Curve → Curve := fun A => invertedReverse (prefMap t (invertedReverse A)) with hF
  have hFm : Measurable F := continuous_invertedReverse.measurable.comp
    ((measurable_prefMap t).comp continuous_invertedReverse.measurable)
  set T : Set (DirectedPair × ℝ) := {q | q.2 ∈ unitInterval ∧ q.1.1.part q.2 1 = F q.1.1 ∧ c < q.2}
    with hTdef
  have hT : MeasurableSet T := by
    refine (measurableSet_Icc.preimage measurable_snd).inter (MeasurableSet.inter ?_
      (measurableSet_lt measurable_const measurable_snd))
    have h1 : Measurable fun q : DirectedPair × ℝ => q.1.1.part q.2 1 :=
      CurveMeas.measurable_part.comp
        ((measurable_fst.comp measurable_fst).prodMk (measurable_snd.prodMk measurable_const))
    exact measurableSet_eq_fun h1 (hFm.comp (measurable_fst.comp measurable_fst))
  refine (nullMeasurable_fst P hT).congr ?_
  filter_upwards [good_ae p hp j P hP] with x g
  have hFx : F x.1 = invertedReverse (orderedPrefix (invertedReverse x.1) t) := by
    simp only [hF]
    rw [prefMap_eq g.proper' g.behind]
  obtain ⟨e, he, -, -⟩ := two_ends g.proper
  have hset := tau_set g t
  refine propext ?_
  change x ∈ Prod.fst '' T ↔ c < tau x.1 t
  constructor
  · rintro ⟨q, hq, rfl⟩
    have h1 : q.2 ∈ {u | u ∈ unitInterval ∧ q.1.1.part u 1 =
        invertedReverse (orderedPrefix (invertedReverse q.1.1) t)} := ⟨hq.1, hFx ▸ hq.2.1⟩
    rw [hset] at h1
    rw [← show q.2 = tau q.1.1 t from h1]
    exact hq.2.2
  · intro h
    have h1 : tau x.1 t ∈ {u | u ∈ unitInterval ∧ x.1.part u 1 =
        invertedReverse (orderedPrefix (invertedReverse x.1) t)} := by rw [hset]; rfl
    exact ⟨(x, tau x.1 t), ⟨h1.1, h1.2.trans hFx.symm, h⟩, rfl⟩

theorem measurability_holds (hray : IGBlueprint.Root775.RayWords) (p : PairParameters) (hp : p.good)
    (j : ℝ × ℝ) : Measurability p j obs := by
  obtain ⟨hq, hρ⟩ := params p hp
  intro m
  have hph : ∀ t : ℝ, Measurable fun a : PlaneRay => circlePhase p a t := by
    intro t
    have e : (fun a : PlaneRay => circlePhase p a t) =
        fun a => a.U t - p.ρ * (fullTurn - a.X t)/(p.ρ+2) :=
      funext fun a => N81_3Fin.ph_apply p.ρ a t
    rw [e]
    exact ((measurable_pi_apply t).comp N20_0.measurable_planeU).sub
      (((measurable_const.sub ((measurable_pi_apply t).comp N20_0.measurable_planeX)).const_mul
        p.ρ).div_const _)
  refine ⟨fun P hP => ⟨?_, ?_⟩, fun β => (N81_3Fin.aemeasurable_cutObs _ _ hq hρ).fst.fst, ?_⟩
  · have h := IGBlueprint.Root775.retained_meas hray p hp P hP.1 (-(m:ℚ)) (-(m:ℚ))
    refine h.congr (Eventually.of_forall fun x => ?_)
    simp [tailStubObservation]
  · haveI : IsProbabilityMeasure P := hP.1.1
    have h := IGBlueprint.Root775.geometry_ae p hp P hP.1
    have h1 := N77_5RayMeas.aemeasurable_orderedPrefix P measurable_fst h (-(m:ℝ))
    have h2 := N77_5RayMeas.aemeasurable_orderedPrefix_reverse P measurable_fst h (-(m:ℝ))
    have h3 := N77_5RayMeas.aemeasurable_capMap P measurable_fst (-(m:ℝ))
      (h.mono fun _ a => ⟨a.1, a.2.1⟩)
    have h4 := aemeasurable_tau p hp j P hP (-(m:ℝ))
    set G : DirectedPair × (ℝ × ℝ) × (Curve × Curve) → ℤ := fun y =>
      ⌊(wind y.1.1 y.2.1.1 y.2.1.2 + (value y.2.2.2.finish).arg +
        (value y.2.2.1.finish).arg)/fullTurn⌋ with hGdef
    have hGm : Measurable G := by
      have hw : Measurable fun y : DirectedPair × (ℝ × ℝ) × (Curve × Curve) =>
          wind y.1.1 y.2.1.1 y.2.1.2 :=
        measurable_wind (measurable_fst.comp measurable_fst)
          (measurable_fst.comp (measurable_fst.comp measurable_snd))
          (measurable_snd.comp (measurable_fst.comp measurable_snd))
      have hv : Measurable fun c : Curve => (value c.finish).arg :=
        Complex.measurable_arg.comp
          (N1_1.measurable_value.comp N17_2Ends.continuous_finish.measurable)
      exact Int.measurable_floor.comp (((hw.add (hv.comp
        (measurable_snd.comp (measurable_snd.comp measurable_snd)))).add (hv.comp
        (measurable_fst.comp (measurable_snd.comp measurable_snd)))).div_const _)
    have h5 := hGm.comp_aemeasurable
      (aemeasurable_id.prodMk ((h3.prodMk h4).prodMk (h1.prodMk h2)))
    exact h1.prodMk (h2.prodMk h5)
  · have c := fun μ => N81_3Fin.aemeasurable_cutObs μ (-(m:ℝ)) hq hρ (ρ := p.ρ)
    have : ∀ μ : ℝ, IsProbabilityMeasure (wpLaw p.q p.ρ μ) := fun μ => (N38_6Fin.wp_law' μ hq hρ).1
    unfold twoCanonicalEnds
    set μ1 := wpLaw p.q p.ρ (-j.1/Real.sqrt p.q) with hμ1
    set μ2 := wpLaw p.q p.ρ (-j.2/Real.sqrt p.q) with hμ2
    set R := (μ1.prod μ2).prod integerReference with hR
    have ha : AEMeasurable (fun x : (PlaneRay × PlaneRay) × ℤ =>
        N81_3Fin.cutObs p.ρ (-(m:ℝ)) x.1.1) R :=
      (c _).comp_quasiMeasurePreserving
        (Measure.quasiMeasurePreserving_fst.comp Measure.quasiMeasurePreserving_fst)
    have hb : AEMeasurable (fun x : (PlaneRay × PlaneRay) × ℤ =>
        N81_3Fin.cutObs p.ρ (-(m:ℝ)) x.1.2) R :=
      (c _).comp_quasiMeasurePreserving
        (Measure.quasiMeasurePreserving_snd.comp Measure.quasiMeasurePreserving_fst)
    have hpa : AEMeasurable (fun x : (PlaneRay × PlaneRay) × ℤ => circlePhase p x.1.1 (-(m:ℝ))) R :=
      ((hph _).comp (measurable_fst.comp measurable_fst)).aemeasurable
    have hpb : AEMeasurable (fun x : (PlaneRay × PlaneRay) × ℤ => circlePhase p x.1.2 (-(m:ℝ))) R :=
      ((hph _).comp (measurable_snd.comp measurable_fst)).aemeasurable
    have hk : AEMeasurable (fun x : (PlaneRay × PlaneRay) × ℤ => (x.2 : ℝ)) R :=
      ((measurable_of_countable (fun k : ℤ => (k:ℝ))).comp measurable_snd).aemeasurable
    have hthird := Int.measurable_floor.comp_aemeasurable
      (((((((hk.const_mul fullTurn).sub hpa).sub hpb).sub ha.fst.snd).sub hb.fst.snd).add ha.snd
        |>.add hb.snd).div_const fullTurn)
    exact ha.fst.fst.prodMk (hb.fst.fst.prodMk hthird)

theorem pieces_of (hray : IGBlueprint.Root775.RayWords) : Pieces := fun p hp j =>
  ⟨obs, nestMap, readPair, fun _ _ _ => ⟨rfl, rfl⟩, nest_holds p hp j, selection_holds p hp j,
    measurability_holds hray p hp j⟩

end IGBlueprint.QConst
end Nc_Pieces4

#print axioms IGBlueprint.QConst.pieces_of
