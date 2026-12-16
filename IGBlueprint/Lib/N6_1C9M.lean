import IGBlueprint.Lib.N6_1C9T
import IGBlueprint.Lib.N61_1K

/-!
# Node 2.9, step (M): a measurable curve event on the stopped path

* For a closed set `U`, the first time `firstTime U` is measurable in the curve, and the stopped
  curve `c.through U` is `ofRaw` of a continuous function of `(c.rep, firstTime)`
  (`through_eq`), so `through U` is measurable (`measurable_through`).
* The curve event `Cev U r`: a real point beyond `1 + r` is visited, and the curve ends at the
  pole or in `U`. It is measurable for closed `U` (`measurableSet_Cev`).
* A generated stage of infinite lifetime whose trace visits a real point beyond `1 + r` before
  meeting `U` has its stopped path in `Cev U r` (`through_mem_Cev`).
* Hence the stopped law of the passive word charges `Cev (box r).union r` (`stopped_passive`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N6_1C

open IGBlueprint IGBlueprint.Lib.CurveBorel IGBlueprint.Lib.N61_1 IGBlueprint.Lib.PathMeasurable

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel

local notation "I" => unitInterval

/-! ### Closed events of raw curves -/

theorem continuous_eval' : Continuous fun x : RawCurve × I => x.1 x.2 :=
  continuous_eval

theorem isClosed_proj {F : Set (RawCurve × I)} (hF : IsClosed F) :
    IsClosed {p : RawCurve | ∃ u, (p, u) ∈ F} := by
  have e : {p : RawCurve | ∃ u, (p, u) ∈ F} = Prod.fst '' F := by
    ext p
    simp
  rw [e]
  exact isClosedMap_fst_of_compactSpace F hF

/-! ### The first time in a closed set -/

theorem bdd_first (c : Curve) (U : Set Sph) :
    BddBelow (insert 1 {t ∈ I | c.run t ∈ U}) :=
  ⟨0, fun t ht => by
    rcases ht with rfl | ⟨ht, -⟩
    · exact zero_le_one
    · exact ht.1⟩

theorem firstTime_nonneg (c : Curve) (U : Set Sph) : 0 ≤ c.firstTime U :=
  le_csInf ⟨1, mem_insert _ _⟩ fun t ht => by
    rcases ht with rfl | ⟨ht, -⟩
    · exact zero_le_one
    · exact ht.1

theorem firstTime_le_one (c : Curve) (U : Set Sph) : c.firstTime U ≤ 1 :=
  csInf_le (bdd_first c U) (mem_insert _ _)

theorem rep_not_mem_of_lt (c : Curve) (U : Set Sph) {u : I} (hu : (u : ℝ) < c.firstTime U) :
    c.rep u ∉ U := fun h =>
  not_le.2 hu (csInf_le (bdd_first c U) (mem_insert_of_mem _ ⟨u.2, by
    rw [run_of_mem u.2]; exact h⟩))

theorem firstTime_eq_one {c : Curve} {U : Set Sph} (h : ∀ u : I, c.rep u ∉ U) :
    c.firstTime U = 1 :=
  le_antisymm (firstTime_le_one c U) (le_csInf ⟨1, mem_insert _ _⟩ fun t ht => by
    rcases ht with rfl | ⟨htI, hrun⟩
    · exact le_rfl
    · rw [run_of_mem htI] at hrun
      exact absurd hrun (h _))

theorem exists_first {U : Set Sph} (hU : IsClosed U) (c : Curve) (h : ∃ u : I, c.rep u ∈ U) :
    ∃ u : I, (u : ℝ) = c.firstTime U ∧ c.rep u ∈ U := by
  have hK : IsCompact {u : I | c.rep u ∈ U} := (hU.preimage c.rep.continuous).isCompact
  obtain ⟨u0, hu0, hmin⟩ := hK.exists_isMinOn h continuous_subtype_val.continuousOn
  refine ⟨u0, le_antisymm ?_ (csInf_le (bdd_first c U) (mem_insert_of_mem _ ⟨u0.2, by
    rw [run_of_mem u0.2]; exact hu0⟩)), hu0⟩
  refine le_csInf ⟨1, mem_insert _ _⟩ fun t ht => ?_
  rcases ht with rfl | ⟨htI, hrun⟩
  · exact u0.2.2
  · rw [run_of_mem htI] at hrun
    exact isMinOn_iff.1 hmin ⟨t, htI⟩ hrun

theorem measurable_firstTime {U : Set Sph} (hU : IsClosed U) :
    Measurable fun c : Curve => c.firstTime U := by
  refine measurable_of_Iic fun s => ?_
  rcases lt_or_ge s 0 with hs | hs
  · convert MeasurableSet.empty
    ext c
    simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_le]
    exact hs.trans_le (firstTime_nonneg c U)
  rcases le_or_gt 1 s with hs1 | hs1
  · convert MeasurableSet.univ
    ext c
    simp only [mem_preimage, mem_Iic, mem_univ, iff_true]
    exact (firstTime_le_one c U).trans hs1
  have e : (fun c : Curve => c.firstTime U) ⁻¹' Iic s = Curve.rep ⁻¹'
      {p | ∃ u, (p, u) ∈ {x : RawCurve × I | (x.2 : ℝ) ≤ s ∧ x.1 x.2 ∈ U}} := by
    ext c
    simp only [mem_preimage, mem_Iic, mem_setOf_eq]
    constructor
    · intro h
      by_cases hex : ∃ u : I, c.rep u ∈ U
      · obtain ⟨u, hu, hmem⟩ := exists_first hU c hex
        exact ⟨u, by rw [hu]; exact h, hmem⟩
      · push_neg at hex
        rw [firstTime_eq_one hex] at h
        linarith
    · rintro ⟨u, hu, hmem⟩
      by_contra hlt
      push_neg at hlt
      exact rep_not_mem_of_lt c U (hu.trans_lt hlt) hmem
  rw [e]
  refine CurveRepMeasurable.measurable_rep (isClosed_proj ?_).measurableSet
  exact (isClosed_le (continuous_subtype_val.comp continuous_snd) continuous_const).inter
    (hU.preimage continuous_eval')

/-! ### The stopped curve -/

def tmul (τ s : I) : I := ⟨(τ : ℝ) * s, unitInterval.mul_mem τ.2 s.2⟩

/-- Running a raw curve up to time `τ`. -/
def cut : C((RawCurve × I) × I, Sph) :=
  ⟨fun x => x.1.1 (tmul x.1.2 x.2), continuous_eval'.comp (continuous_fst.fst.prodMk
    (((continuous_subtype_val.comp continuous_fst.snd).mul
      (continuous_subtype_val.comp continuous_snd)).subtype_mk _))⟩

theorem part_eq (c : Curve) (τ : I) : c.part 0 τ = Curve.ofRaw (cut.curry (c.rep, τ)) := by
  have hcont : ContinuousOn (fun s : ℝ => c.run (0 + ((τ : ℝ) - 0) * s)) I := by
    refine (N1_2.continuousOn_run c).comp
      (continuous_const.add (continuous_const.mul continuous_id)).continuousOn fun s hs => ?_
    show 0 + ((τ : ℝ) - 0) * s ∈ I
    rw [zero_add, sub_zero]
    exact unitInterval.mul_mem τ.2 hs
  show Curve.ofRaw _ = _
  congr 1
  ext u
  rw [N1_2.ofFun_spec hcont u]
  show c.run (0 + ((τ : ℝ) - 0) * u) = c.rep (tmul τ u)
  rw [zero_add, sub_zero, run_of_mem (unitInterval.mul_mem τ.2 u.2)]
  rfl

def tau (c : Curve) (U : Set Sph) : I := ⟨c.firstTime U, firstTime_nonneg c U, firstTime_le_one c U⟩

theorem through_eq (c : Curve) (U : Set Sph) :
    c.through U = Curve.ofRaw (cut.curry (c.rep, tau c U)) :=
  part_eq c (tau c U)

theorem measurable_through {U : Set Sph} (hU : IsClosed U) :
    Measurable fun c : Curve => c.through U := by
  rw [show (fun c : Curve => c.through U) = fun c => Curve.ofRaw (cut.curry (c.rep, tau c U)) from
    funext fun c => through_eq c U]
  exact continuous_ofRaw.measurable.comp (cut.curry.continuous.measurable.comp
    (CurveRepMeasurable.measurable_rep.prodMk (measurable_firstTime hU).subtype_mk))

theorem matchCost_through (c : Curve) (U : Set Sph) :
    matchCost (c.through U).rep (cut.curry (c.rep, tau c U)) = 0 := by
  have h : Curve.ofRaw (c.through U).rep = Curve.ofRaw (cut.curry (c.rep, tau c U)) := by
    rw [N1_2.ofRaw_rep (N4_3Rep.hasRep _)]
    exact through_eq c U
  exact matchCost_eq_zero_of_eqvGen (Quot.eqvGen_exact h)

theorem cut_one (p : RawCurve) (τ : I) : cut.curry (p, τ) 1 = p τ := by
  show p (tmul τ 1) = p τ
  congr 1
  exact Subtype.ext (mul_one _)

theorem mem_range_cut (p : RawCurve) {τ v : I} (hv : v ≤ τ) : ∃ s, cut.curry (p, τ) s = p v := by
  have hv' : (v : ℝ) ≤ τ := hv
  rcases eq_or_lt_of_le τ.2.1 with h0 | hpos
  · refine ⟨0, ?_⟩
    show p (tmul τ 0) = p v
    congr 1
    apply Subtype.ext
    show (τ : ℝ) * 0 = v
    linarith [v.2.1]
  · refine ⟨⟨v / τ, div_nonneg v.2.1 τ.2.1, (div_le_one hpos).2 hv'⟩, ?_⟩
    show p (tmul τ _) = p v
    congr 1
    apply Subtype.ext
    show (τ : ℝ) * (v / τ) = v
    exact mul_div_cancel₀ _ hpos.ne'

/-! ### The curve event -/

/-- Compact pieces of the real points beyond `1 + r`. -/
def Kn (r : ℝ) (n : ℕ) : Set Sph := realPt '' Icc (1 + r + 1 / ((n : ℝ) + 1)) n

theorem isCompact_Kn (r : ℝ) (n : ℕ) : IsCompact (Kn r n) :=
  isCompact_Icc.image (show Continuous fun x : ℝ => ((x : ℂ) : OnePoint ℂ) from
    OnePoint.continuous_coe.comp Complex.continuous_ofReal)

theorem exists_Kn {r y : ℝ} (hy : 1 + r < y) : ∃ n : ℕ, realPt y ∈ Kn r n := by
  obtain ⟨n1, hn1⟩ := exists_nat_one_div_lt (sub_pos.2 hy)
  obtain ⟨n2, hn2⟩ := exists_nat_ge y
  refine ⟨max n1 n2, y, ⟨?_, ?_⟩, rfl⟩
  · have h1 : ((n1 : ℕ) : ℝ) ≤ ((max n1 n2 : ℕ) : ℝ) := Nat.cast_le.2 (le_max_left n1 n2)
    have h2 : 1 / (((max n1 n2 : ℕ) : ℝ) + 1) ≤ 1 / ((n1 : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    linarith
  · exact hn2.trans (Nat.cast_le.2 (le_max_right n1 n2))

theorem lt_of_mem_Kn {r : ℝ} {n : ℕ} {p : Sph} (hp : p ∈ Kn r n) :
    ∃ y, 1 + r < y ∧ p = realPt y := by
  obtain ⟨y, hy, rfl⟩ := hp
  have : 0 < 1 / ((n : ℝ) + 1) := by positivity
  exact ⟨y, by linarith [hy.1], rfl⟩

/-- A real point beyond `1 + r` is visited, and the curve ends at the pole or in `U`. -/
def Cev (U : Set Sph) (r : ℝ) : Set Curve :=
  {c | (∃ u : I, ∃ y : ℝ, 1 + r < y ∧ c.rep u = realPt y) ∧ (c.rep 1 = pole ∨ c.rep 1 ∈ U)}

theorem measurableSet_Cev {U : Set Sph} (hU : IsClosed U) (r : ℝ) : MeasurableSet (Cev U r) := by
  have e : Cev U r = Curve.rep ⁻¹' ((⋃ n : ℕ, {p : RawCurve | ∃ u,
      (p, u) ∈ {x : RawCurve × I | x.1 x.2 ∈ Kn r n}}) ∩ {p | p 1 ∈ insert pole U}) := by
    ext c
    simp only [Cev, mem_preimage, mem_inter_iff, mem_iUnion, mem_setOf_eq, mem_insert_iff]
    constructor
    · rintro ⟨⟨u, y, hy, hu⟩, hf⟩
      obtain ⟨n, hn⟩ := exists_Kn hy
      exact ⟨⟨n, u, show c.rep u ∈ Kn r n by rw [hu]; exact hn⟩, hf⟩
    · rintro ⟨⟨n, u, hu⟩, hf⟩
      obtain ⟨y, hy, he⟩ := lt_of_mem_Kn hu
      exact ⟨⟨u, y, hy, he⟩, hf⟩
  rw [e]
  refine CurveRepMeasurable.measurable_rep (MeasurableSet.inter
    (MeasurableSet.iUnion fun n => (isClosed_proj ?_).measurableSet) ?_)
  · exact (isCompact_Kn r n).isClosed.preimage continuous_eval'
  · have hc : IsClosed (insert pole U) := by
      rw [Set.insert_eq]
      exact isClosed_singleton.union hU
    exact (hc.preimage (continuous_eval_const (1 : I))).measurableSet

/-! ### The box -/

theorem isClosed_union_box (r : ℝ) : IsClosed (box r).union := by
  have e : (box r).union = closure half ∩ pt '' Metric.closedBall (1 : ℂ) r := by
    ext p
    constructor
    · rintro ⟨hp, hne, i, hi⟩
      refine ⟨hp, ?_⟩
      cases p using OnePoint.rec with
      | infty => exact absurd rfl hne
      | coe z =>
        refine ⟨z, ?_, rfl⟩
        change ‖z - ((1 : ℝ) : ℂ)‖ ≤ r at hi
        rw [Complex.ofReal_one] at hi
        rw [Metric.mem_closedBall, dist_eq_norm]
        exact hi
    · rintro ⟨hp, z, hz, rfl⟩
      refine ⟨hp, fun h => OnePoint.coe_ne_infty z h, ⟨0, show 0 < 1 from Nat.one_pos⟩, ?_⟩
      change ‖z - ((1 : ℝ) : ℂ)‖ ≤ r
      rw [Complex.ofReal_one, ← dist_eq_norm]
      exact hz
  rw [e]
  exact isClosed_closure.inter ((isCompact_closedBall _ _).image OnePoint.continuous_coe).isClosed

theorem not_mem_union_box {r : ℝ} {z : ℂ} (h : r < ‖z - 1‖) : pt z ∉ (box r).union := by
  rintro ⟨-, -, i, hi⟩
  change ‖z - ((1 : ℝ) : ℂ)‖ ≤ r at hi
  rw [Complex.ofReal_one] at hi
  linarith

/-! ### Stages -/

/-- The points visited before the first visit of `U`. -/
def preIn (p : I → Sph) (U : Set Sph) : Set Sph := {Q | ∃ u, p u = Q ∧ ∀ u' ≤ u, p u' ∉ U}

theorem preIn_subset {p q : RawCurve} (hm : matchCost p q = 0) (U : Set Sph) :
    preIn p U ⊆ preIn q U := by
  rintro Q ⟨u, rfl, hu⟩
  obtain ⟨v, hv, hv'⟩ := exists_mono_match hm u
  refine ⟨v, hv, fun v' hle => ?_⟩
  obtain ⟨u', hu', he⟩ := hv' v' hle
  rw [← he]
  exact hu u' hu'

theorem raw_lt {a : Stage} (hg : a.generated) {u : I} (hu : (u : ℝ) < 1) :
    raw a u = pt (a.η ((u : ℝ) / (1 - u)).toNNReal) := by
  rw [raw_apply, if_pos (good_of_generated hg), Stage.fromTime, if_pos hu]

theorem mem_preIn_raw {a : Stage} (hg : a.generated) {U : Set Sph} {t : ℝ≥0} {y : ℝ}
    (hy : a.η t = y) (hav : ∀ u, u ≤ t → pt (a.η u) ∉ U) : realPt y ∈ preIn (raw a) U := by
  have h1 : (0 : ℝ) < 1 + t := by positivity
  have ht : (0 : ℝ) ≤ t := NNReal.coe_nonneg t
  obtain ⟨u0, hu0⟩ : ∃ u0 : I, (u0 : ℝ) = t / (1 + t) :=
    ⟨⟨t / (1 + t), div_nonneg ht h1.le, (div_le_one h1).2 (by linarith)⟩, rfl⟩
  have hlt0 : (u0 : ℝ) < 1 := by rw [hu0, div_lt_one h1]; linarith
  have key : ∀ u : I, u ≤ u0 → (u : ℝ) < 1 ∧ ((u : ℝ) / (1 - u)).toNNReal ≤ t := by
    intro u hu
    have hu' : (u : ℝ) ≤ u0 := hu
    have hlt : (u : ℝ) < 1 := hu'.trans_lt hlt0
    refine ⟨hlt, (Real.toNNReal_le_iff_le_coe).2 ?_⟩
    rw [div_le_iff₀ (by linarith)]
    have h2 : (u : ℝ) * (1 + t) ≤ t := by
      rw [← le_div_iff₀ h1, ← hu0]; exact hu'
    nlinarith
  have e1 : 1 - (t : ℝ) / (1 + t) = 1 / (1 + t) := by
    rw [eq_div_iff h1.ne', sub_mul, div_mul_cancel₀ _ h1.ne']
    ring
  have e2 : (u0 : ℝ) / (1 - u0) = t := by
    rw [hu0, e1, div_div_eq_mul_div, div_one, div_mul_cancel₀ _ h1.ne']
  refine ⟨u0, ?_, fun u hu => ?_⟩
  · rw [raw_lt hg hlt0, e2, Real.toNNReal_coe, hy]
    rfl
  · obtain ⟨hlt, hle⟩ := key u hu
    rw [raw_lt hg hlt]
    exact hav _ hle

theorem matchCost_raw_path {a : Stage} (hg : a.generated) : matchCost (raw a) a.path.rep = 0 := by
  have hpa : Curve.ofRaw a.path.rep = Curve.ofRaw (raw a) := by
    rw [N1_2.ofRaw_rep (N4_3Rep.hasRep _), path_eq_raw (good_of_generated hg)]
  rw [matchCost_comm]
  exact matchCost_eq_zero_of_eqvGen (Quot.eqvGen_exact hpa)

/-- **The stopped path of a visiting stage lies in the curve event.** -/
theorem through_mem_Cev {a : Stage} (hg : a.generated) (hl : a.life = ⊤) {U : Set Sph}
    (hU : IsClosed U) {r : ℝ} (h : ∃ t : ℝ≥0, ∃ y : ℝ, 1 + r < y ∧ a.η t = y ∧
      ∀ u, u ≤ t → pt (a.η u) ∉ U) : a.path.through U ∈ Cev U r := by
  obtain ⟨t, y, hy, he, hav⟩ := h
  have hm1 := matchCost_raw_path hg
  have hm2 := matchCost_through a.path U
  obtain ⟨v, hv, hv'⟩ := preIn_subset hm1 U (mem_preIn_raw hg he hav)
  have hvτ : v ≤ tau a.path U := by
    by_contra hlt
    push_neg at hlt
    have hlt' : a.path.firstTime U < v := hlt
    have hex : ∃ u : I, a.path.rep u ∈ U := by
      by_contra hno
      push_neg at hno
      rw [firstTime_eq_one hno] at hlt'
      linarith [v.2.2]
    obtain ⟨u, hu, hmem⟩ := exists_first hU a.path hex
    exact hv' u (show (u : ℝ) ≤ v by rw [hu]; exact hlt'.le) hmem
  refine ⟨?_, ?_⟩
  · obtain ⟨s, hs⟩ := mem_range_cut a.path.rep hvτ
    have hmem : realPt y ∈ range ((a.path.through U).rep : I → Sph) := by
      rw [range_rep_eq hm2]
      exact ⟨s, hs.trans hv⟩
    obtain ⟨u, hu⟩ := hmem
    exact ⟨u, y, hy, hu⟩
  · obtain ⟨s, h1, -, hs1⟩ := CurveRepMeasurable.exists_match_point hm2 1
    rw [hs1 rfl, cut_one] at h1
    rw [h1]
    by_cases hex : ∃ u : I, a.path.rep u ∈ U
    · right
      obtain ⟨u, hu, hmem⟩ := exists_first hU a.path hex
      have : u = tau a.path U := Subtype.ext hu
      rw [← this]
      exact hmem
    · left
      push_neg at hex
      have hτ : tau a.path U = 1 := Subtype.ext (firstTime_eq_one hex)
      rw [hτ]
      obtain ⟨s', h2, -, hs2⟩ := CurveRepMeasurable.exists_match_point
        (show matchCost a.path.rep (raw a) = 0 by rw [matchCost_comm]; exact hm1) 1
      rw [hs2 rfl, raw_apply, if_pos (good_of_generated hg)] at h2
      rw [h2]
      show Stage.fromTime a ((1 : I) : ℝ) = pole
      rw [Stage.fromTime, if_neg (show ¬ ((1 : I) : ℝ) < 1 from lt_irrefl (1 : ℝ)),
        Stage.endPoint, if_pos hl]

/-- **The stopped law of the passive word charges the curve event.** -/
theorem stopped_passive
    (h4 : ∀ᵐ a ∂stageLaw 6 wP, ∃ t, a.toDrive.swallows 1 t)
    (h5 : ∀ᵐ a ∂stageLaw 6 wP, ∀ t, a.toDrive.swallows 1 t → a.η t ≠ ((1 : ℝ) : ℂ)) :
    ∃ r : ℝ, r ∈ Ioo 0 1 ∧ Positive ((box r).stopped 6 wP) (Cev (box r).union r) := by
  obtain ⟨r, hr, B, hBm, hBsub, hpos⟩ := passive_positive_of h4 h5
  have hU := isClosed_union_box r
  refine ⟨r, hr, _, measurableSet_Cev hU r, subset_rfl, ?_⟩
  have hp := aemeasurable_path (k := 6) (w := wP) (by norm_num) ready_wP.1
  rw [Boxes.stopped, Measure.map_apply (measurable_through hU) (measurableSet_Cev hU r), chordal,
    Measure.map_apply_of_aemeasurable hp ((measurable_through hU) (measurableSet_Cev hU r))]
  have hS := N2_6.isStageLaw_stageLaw (q := 6) (w := wP) (by norm_num) ready_wP.1
  obtain ⟨e, X, hR, hXa, hmap⟩ := hS
  have hlife := life_eq_top_of_runs hR
  obtain ⟨-, ⟨F, Bp, hEv⟩, hae⟩ := hR
  refine hpos.trans_le ?_
  rw [← hmap, Measure.map_apply_of_aemeasurable hXa hBm]
  refine (measure_mono_ae ?_).trans (Measure.le_map_apply hXa _)
  filter_upwards [hae, hlife, hEv.2.2.2.2.2] with ω h hl h3
  intro hω
  obtain ⟨t, -, y, hy, he, hav⟩ := evG_of_evP h.2 h.1.1 h3.1 hr.1 (hBsub hω)
  exact through_mem_Cev h.2 hl hU ⟨t, y, hy, he, fun u hu => not_mem_union_box (hav u hu)⟩

end IGBlueprint.Lib.N6_1C
