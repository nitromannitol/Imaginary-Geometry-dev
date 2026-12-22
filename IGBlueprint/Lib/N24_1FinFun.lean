import IGBlueprint.Lib.N24_1FinPole
import IGBlueprint.Lib.ChartProc
import IGBlueprint.Lib.BesselHit
import IGBlueprint.Lib.N20_1T
import IGBlueprint.Lib.N30_1PastRadial

/-!
# Node 24.1: the chart as measurable functionals of the stopped driver

The clock `uF`, the frozen chordal driver `dF` and the event `Esc` that the path has not left the
half disk are measurable functionals of the driver up to the time.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Filter Set Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N24_1Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.SW IGBlueprint.Lib.WinDet IGBlueprint.Lib.GapPath
  IGBlueprint.Lib.ChartPath IGBlueprint.Lib.ChartProc
open IGBlueprint.Lib.N20_1T (toC measurable_toC toC_of_continuous tipM measurable_tipM tipM_eq)
open IGBlueprint.Lib.BesselHit (canon continuous_canon measurable_canon)

/-- The driver stopped at a time. -/
def stp (t : ℝ≥0) (g : Angle) : Angle := fun s => g (min t s)

theorem stp_stp {s t : ℝ≥0} (h : s ≤ t) (g : Angle) : stp s (stp t g) = stp s g := by
  funext v
  show g (min t (min s v)) = g (min s v)
  rw [← min_assoc, min_eq_right h]

theorem continuous_stp (t : ℝ≥0) {g : Angle} (hg : Continuous g) : Continuous (stp t g) :=
  hg.comp (continuous_const.min continuous_id)

theorem measurable_stp (t : ℝ≥0) : Measurable (stp t) :=
  measurable_pi_iff.2 fun s => measurable_pi_apply (min t s)

/-- The history of a continuous path. -/
def pst : Filtration ℝ≥0 (inferInstance : MeasurableSpace C(ℝ≥0, ℝ)) where
  seq t := MeasurableSpace.comap (fun g : C(ℝ≥0, ℝ) => stp t g) inferInstance
  mono' s t hst := by
    have e : (fun g : C(ℝ≥0, ℝ) => stp s g) = stp s ∘ fun g : C(ℝ≥0, ℝ) => stp t g :=
      funext fun g => (stp_stp hst g).symm
    show MeasurableSpace.comap _ _ ≤ MeasurableSpace.comap _ _
    rw [e, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_iff_comap_le.1 (measurable_stp s))
  le' t := measurable_iff_comap_le.1
    (measurable_pi_iff.2 fun s => measurable_canon (min t s))

theorem adapted_canon : StronglyAdapted pst canon := fun t => by
  have h1 : Measurable[pst t] fun g : C(ℝ≥0, ℝ) => stp t g := comap_measurable _
  have h2 : Measurable[pst t] fun g : C(ℝ≥0, ℝ) => stp t g t := (measurable_pi_apply t).comp h1
  have e : (fun g : C(ℝ≥0, ℝ) => stp t g t) = canon t := funext fun g => by
    show g (min t t) = g t
    rw [min_self]
  rw [e] at h2
  exact h2.stronglyMeasurable

theorem congr_of_pst {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X] {t : ℝ≥0}
    {f : C(ℝ≥0, ℝ) → X} (hf : Measurable[pst t] f) {g g' : C(ℝ≥0, ℝ)} (h : stp t g = stp t g') :
    f g = f g' := by
  obtain ⟨B, hB, e⟩ := hf (measurableSet_singleton (f g))
  have h1 : g ∈ (fun g : C(ℝ≥0, ℝ) => stp t g) ⁻¹' B := by rw [e]; rfl
  have h2 : g' ∈ (fun g : C(ℝ≥0, ℝ) => stp t g) ⁻¹' B := by
    show stp t g' ∈ B
    rw [← h]; exact h1
  rw [e] at h2
  exact (mem_singleton_iff.1 h2).symm

variable (o : Opening)

/-- The parameters of the canonical chart. -/
def Pr : Prm := ⟨eps o, th0 o, 0⟩

/-- The clock on continuous paths. -/
def uC (t : ℝ≥0) (g : C(ℝ≥0, ℝ)) : ℝ := ut (Pr o) (fun _ => o.z.im) canon t g

/-- The driver on continuous paths. -/
def dC (t : ℝ≥0) (g : C(ℝ≥0, ℝ)) : ℝ :=
  At (Pr o) (fun _ => o.z.im) canon t g * Zt (Pr o) canon t g + Ct (Pr o) (fun _ => o.z.im) canon t g

variable {o}

theorem uC_cont (hR : 0 < o.R) (g : C(ℝ≥0, ℝ)) : Continuous fun t => uC o t g :=
  continuous_ut (p := Pr o) (a0 := fun _ => o.z.im) continuous_canon (eps_pos o) (eps_lt_pi hR) g

theorem uC_meas (hR : 0 < o.R) (t : ℝ≥0) : Measurable[pst t] (uC o t) :=
  measurable_ut (p := Pr o) (a0 := fun _ => o.z.im) adapted_canon continuous_canon measurable_const
    (eps_pos o) (eps_lt_pi hR) t

theorem dC_cont (hR : 0 < o.R) (g : C(ℝ≥0, ℝ)) : Continuous fun t => dC o t g :=
  ((continuous_At (p := Pr o) (a0 := fun _ => o.z.im) continuous_canon (eps_pos o) (eps_lt_pi hR) g).mul
    (continuous_Zt (p := Pr o) continuous_canon (eps_pos o) (eps_lt_pi hR) g)).add
    (continuous_Ct (p := Pr o) (a0 := fun _ => o.z.im) continuous_canon (eps_pos o) (eps_lt_pi hR) g)

theorem dC_meas (hR : 0 < o.R) (t : ℝ≥0) : Measurable[pst t] (dC o t) :=
  ((measurable_At (p := Pr o) (a0 := fun _ => o.z.im) adapted_canon continuous_canon measurable_const
    (eps_pos o) (eps_lt_pi hR) t).mul
    (measurable_Zt (p := Pr o) adapted_canon continuous_canon (eps_pos o) (eps_lt_pi hR) t)).add
    (measurable_Ct (p := Pr o) (a0 := fun _ => o.z.im) adapted_canon continuous_canon measurable_const
    (eps_pos o) (eps_lt_pi hR) t)

variable (o) in
/-- The clock functional. -/
def uF (t : ℝ≥0) (g : Angle) : ℝ := uC o t (toC g)

variable (o) in
/-- The driver functional. -/
def dF (t : ℝ≥0) (g : Angle) : ℝ := dC o t (toC g)

theorem measurable_joint {f : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ} (hc : ∀ g, Continuous fun t => f t g)
    (hm : ∀ t, Measurable (f t)) : Measurable fun p : ℝ≥0 × Angle => f p.1 (toC p.2) := by
  have h1 : Measurable (Function.uncurry f) := measurable_uncurry_of_continuous_of_measurable hc hm
  have h2 : Measurable fun p : ℝ≥0 × Angle => (p.1, toC p.2) :=
    measurable_fst.prodMk (measurable_toC.comp measurable_snd)
  exact h1.comp h2

theorem measurable_uF_uncurry (hR : 0 < o.R) : Measurable fun p : ℝ≥0 × Angle => uF o p.1 p.2 := by
  have hm : ∀ t, Measurable (uC o t) := fun t => Measurable.mono (uC_meas hR t) (pst.le t) le_rfl
  exact measurable_joint (f := uC o) (uC_cont hR) hm

theorem measurable_dF_uncurry (hR : 0 < o.R) : Measurable fun p : ℝ≥0 × Angle => dF o p.1 p.2 := by
  have hm : ∀ t, Measurable (dC o t) := fun t => Measurable.mono (dC_meas hR t) (pst.le t) le_rfl
  exact measurable_joint (f := dC o) (dC_cont hR) hm

theorem uF_stp (hR : 0 < o.R) {t : ℝ≥0} {W : Angle} (hW : Continuous W) :
    uF o t (stp t W) = uF o t W := by
  refine congr_of_pst (uC_meas hR t) ?_
  rw [toC_of_continuous hW, toC_of_continuous (continuous_stp t hW)]
  exact stp_stp le_rfl W

theorem dF_stp (hR : 0 < o.R) {t : ℝ≥0} {W : Angle} (hW : Continuous W) :
    dF o t (stp t W) = dF o t W := by
  refine congr_of_pst (dC_meas hR t) ?_
  rw [toC_of_continuous hW, toC_of_continuous (continuous_stp t hW)]
  exact stp_stp le_rfl W

theorem exists_nnrat_btwn' {a b : ℝ≥0} (h : a < b) : ∃ q : ℚ≥0, a < (q : ℝ≥0) ∧ (q : ℝ≥0) < b := by
  obtain ⟨q, h1, h2⟩ := exists_rat_btwn (NNReal.coe_lt_coe.2 h)
  have hq : (0 : ℚ) ≤ q := by
    have : (0 : ℝ) < q := a.coe_nonneg.trans_lt h1
    exact_mod_cast this.le
  have e : (((q.toNNRat : ℚ≥0) : ℝ≥0) : ℝ) = q := by
    have h3 : ((q.toNNRat : ℚ≥0) : ℚ) = q := Rat.coe_toNNRat q hq
    have h4 : (((q.toNNRat : ℚ≥0) : ℝ≥0) : ℝ) = (((q.toNNRat : ℚ≥0) : ℚ) : ℝ) := by
      push_cast; rfl
    rw [h4, h3]
  exact ⟨q.toNNRat, by rw [← NNReal.coe_lt_coe, e]; exact h1, by rw [← NNReal.coe_lt_coe, e]; exact h2⟩

variable (o) in
/-- The path has not left the half disk through the time. -/
def Esc (t : ℝ≥0) : Set Angle :=
  ⋃ n : ℕ, ⋂ q : ℚ≥0, {g | (q : ℝ≥0) ≤ t → ‖o.inv (tipM (q : ℝ≥0) g)‖ ≤ o.R - 1 / ((n : ℝ) + 1)}

theorem measurable_inv : Measurable o.inv := by
  unfold Opening.inv
  exact ((measurable_id.mul_const _).sub_const _).div (measurable_id.sub_const _)

theorem measurableSet_Esc (t : ℝ≥0) : MeasurableSet (Esc o t) := by
  refine MeasurableSet.iUnion fun n => MeasurableSet.iInter fun q => ?_
  by_cases hq : (q : ℝ≥0) ≤ t
  · have e : {g : Angle | (q : ℝ≥0) ≤ t → ‖o.inv (tipM (q : ℝ≥0) g)‖ ≤ o.R - 1 / ((n : ℝ) + 1)} =
        {g | ‖o.inv (tipM (q : ℝ≥0) g)‖ ≤ o.R - 1 / ((n : ℝ) + 1)} := by
      ext g; exact ⟨fun h => h hq, fun h _ => h⟩
    rw [e]
    exact measurableSet_le (measurable_inv.comp (measurable_tipM _)).norm measurable_const
  · have e : {g : Angle | (q : ℝ≥0) ≤ t → ‖o.inv (tipM (q : ℝ≥0) g)‖ ≤ o.R - 1 / ((n : ℝ) + 1)} =
        univ := eq_univ_of_forall fun g h => absurd h hq
    rw [e]; exact MeasurableSet.univ

namespace Reg

variable {r : Radial} (h : Reg o r) (g : Geo o)
include h

theorem y0_eq : ChartProc.y0 (Pr o) canon (toC r.W) = o.pivot := by
  rw [toC_of_continuous h.cont]
  show th0 o - r.W 0 - 2 * Real.pi * ((0 : ℤ) : ℝ) = _
  rw [h.zero, th0]; push_cast; ring

theorem rp_eq : rp canon (toC r.W) = wp r.W := by
  rw [toC_of_continuous h.cont]; rfl

theorem uF_eq (t : ℝ≥0) : uF o t r.W = Uo o r.W t := by
  unfold uF uC ut
  rw [h.y0_eq, h.rp_eq]; rfl

include g

theorem dF_eq {q μ : ℝ} {B : Angle} (hs : r.solves q μ o.a B) {t : ℝ≥0} (ht : t ≤ o.time r) :
    dF o t r.W = Do o r (Uo o r.W t) := by
  rw [Do_clock h g.z_big g.R_pos hs ⟨t.coe_nonneg, ht⟩]
  unfold dF dC At Zt Ct
  rw [h.y0_eq, h.rp_eq]
  show Ap o.z.im (eps o) o.pivot (wp r.W) t * Zp (eps o) o.pivot (wp r.W) t +
    Cp o.z.im (eps o) o.pivot (wp r.W) t = _
  unfold Wh
  simp

omit g in
theorem tipM_eq' (t : ℝ≥0) : tipM t r.W = radialTip r.W t := tipM_eq h.cont (h.gen t)

omit g in
theorem tipM_stp {s t : ℝ≥0} (hst : s ≤ t) : tipM s (stp t r.W) = radialTip r.W s := by
  have hE : EqOn (stp t r.W) r.W (Icc 0 s) := fun v hv => by
    show r.W (min t v) = r.W v
    rw [min_eq_right (hv.2.trans hst)]
  rw [tipM_eq (continuous_stp t h.cont)
    ((N30_1PastRadial.diskGenerated_congr_past hE).2 (h.gen s)),
    (N30_1PastRadial.radial_congr_past hE).2.2.2]

omit g in
theorem Esc_stp (t : ℝ≥0) : stp t r.W ∈ Esc o t ↔ r.W ∈ Esc o t := by
  unfold Esc
  simp only [mem_iUnion, mem_iInter, mem_ofPred_eq]
  refine exists_congr fun n => forall_congr' fun q => ?_
  refine imp_congr_right fun hq => ?_
  rw [h.tipM_stp hq, h.tipM_eq']

theorem mem_Esc (t : ℝ≥0) : r.W ∈ Esc o t ↔ t < o.time r := by
  obtain ⟨h0, h1, h2, h3⟩ := h.exit_spec g.z_big g.R_pos
  unfold Esc
  simp only [mem_iUnion, mem_iInter, mem_ofPred_eq, h.tipM_eq']
  constructor
  · rintro ⟨n, hn⟩
    by_contra hc
    rw [not_lt] at hc
    have hcont := h.inv_cont_at g.z_big g.R_pos (h3 _ le_rfl)
    have hcl : o.time r ∈ closure ((fun q : ℚ≥0 => (q : ℝ≥0)) '' {q | (q : ℝ≥0) < o.time r}) := by
      rw [mem_closure_iff_nhds]
      intro V hV
      obtain ⟨l, hl, hsub⟩ := exists_Ioc_subset_of_mem_nhds hV ⟨0, h0⟩
      obtain ⟨q, h5, h6⟩ := exists_nnrat_btwn' hl
      exact ⟨q, hsub ⟨h5, h6.le⟩, q, h6, rfl⟩
    have hle : ‖o.inv (radialTip r.W (o.time r))‖ ≤ o.R - 1 / ((n : ℝ) + 1) := by
      refine isClosed_Iic.closure_subset (hcont.continuousWithinAt.mem_closure hcl ?_)
      rintro _ ⟨q, hq, rfl⟩
      exact hn q (hq.le.trans hc)
    rw [h2] at hle
    have : 0 < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  · intro ht
    have hc : ContinuousOn (fun s => ‖o.inv (radialTip r.W s)‖) (Icc 0 t) := fun s hs =>
      (h.inv_cont_at g.z_big g.R_pos (h3 s (hs.2.trans ht.le))).continuousWithinAt
    obtain ⟨s, hs, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 (zero_le : 0 ≤ t)) hc
    have hlt := h1 s (hs.2.trans_lt ht)
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hlt)
    refine ⟨n, fun q hq => ?_⟩
    have := hmax (show (q : ℝ≥0) ∈ Icc 0 t from ⟨zero_le, hq⟩)
    have h5 : ‖o.inv (radialTip r.W (q : ℝ≥0))‖ ≤ ‖o.inv (radialTip r.W s)‖ := this
    linarith

variable (o r) in
/-- The radial time at capacity `s`, stopped at the exit. -/
def _root_.IGBlueprint.Lib.N24_1Fin.τo (s : ℝ≥0) : ℝ≥0 := (So o r (min (s : ℝ) (eo o r))).toNNReal

theorem coe_τo (s : ℝ≥0) : ((τo o r s : ℝ≥0) : ℝ) = So o r (min (s : ℝ) (eo o r)) :=
  Real.coe_toNNReal _ (h.So_mem g ⟨le_min s.coe_nonneg (h.eo_pos g).le, min_le_right _ _⟩).1

theorem τo_le (s : ℝ≥0) : τo o r s ≤ o.time r := by
  rw [← NNReal.coe_le_coe, h.coe_τo g]
  exact (h.So_mem g ⟨le_min s.coe_nonneg (h.eo_pos g).le, min_le_right _ _⟩).2

theorem u_τo (s : ℝ≥0) : Uo o r.W (τo o r s) = min (s : ℝ) (eo o r) := by
  rw [h.coe_τo g]
  exact h.u_So g ⟨le_min s.coe_nonneg (h.eo_pos g).le, min_le_right _ _⟩

theorem τo_mono : Monotone (τo o r) := fun s t hst => by
  have hw := h.win g
  rw [← NNReal.coe_le_coe, h.coe_τo g, h.coe_τo g]
  exact (strictMono_invClock hw.nonneg hw.continuousOn_u hw.strictMonoOn_u hw.u_zero).monotone
    (min_le_min_right _ hst)

theorem τo_lt_iff (s : ℝ≥0) : τo o r s < o.time r ↔ (s : ℝ) < eo o r := by
  have hw := h.win g
  have h1 : (τo o r s : ℝ) ∈ Icc 0 (o.time r : ℝ) := ⟨NNReal.coe_nonneg _, h.τo_le g s⟩
  rw [← NNReal.coe_lt_coe, ← hw.strictMonoOn_u.lt_iff_lt h1 (right_mem_Icc.2 hw.nonneg), h.u_τo g]
  show min (s : ℝ) (eo o r) < eo o r ↔ _
  simp

theorem τo_le_iff (s t : ℝ≥0) : τo o r s ≤ t ↔ ((s : ℝ) ≤ uF o t r.W ∧ r.W ∈ Esc o t) ∨ r.W ∉ Esc o t := by
  have hw := h.win g
  rw [h.mem_Esc g, h.uF_eq]
  by_cases ht : t < o.time r
  · have h1 : (τo o r s : ℝ) ∈ Icc 0 (o.time r : ℝ) := ⟨NNReal.coe_nonneg _, h.τo_le g s⟩
    have h2 : (t : ℝ) ∈ Icc 0 (o.time r : ℝ) := ⟨t.coe_nonneg, ht.le⟩
    have h3 : Uo o r.W t < eo o r := hw.strictMonoOn_u h2 (right_mem_Icc.2 hw.nonneg) ht
    rw [← NNReal.coe_le_coe, ← hw.strictMonoOn_u.le_iff_le h1 h2, h.u_τo g]
    simp only [ht, and_true, not_true_eq_false, or_false, min_le_iff]
    exact ⟨fun h => h.resolve_right (not_le.2 h3), Or.inl⟩
  · simp only [ht, not_false_eq_true, or_true, iff_true]
    exact (h.τo_le g s).trans (not_lt.1 ht)

theorem Do_τo {q μ : ℝ} {B : Angle} (hs : r.solves q μ o.a B) (s : ℝ≥0) :
    Do o r s = dF o (τo o r s) r.W := by
  rw [h.dF_eq g hs (h.τo_le g s), h.u_τo g]
  rcases le_total (s : ℝ) (eo o r) with hse | hse
  · rw [min_eq_left hse]
  · rw [min_eq_right hse]
    have hw := h.win g
    have key : ∀ v, eo o r ≤ v → (o.time r : ℝ) ≤ invClock (Uo o r.W) (o.time r) v := fun v hv => by
      have h1 := (strictMono_invClock hw.nonneg hw.continuousOn_u hw.strictMonoOn_u hw.u_zero).monotone hv
      have h2 : invClock (Uo o r.W) (o.time r) (eo o r) = o.time r :=
        h.So_u g (s := (o.time r : ℝ)) (right_mem_Icc.2 hw.nonneg)
      rwa [h2] at h1
    unfold Do chordDriver
    rw [min_eq_left (key _ hse), min_eq_left (key _ le_rfl)]

end Reg

end IGBlueprint.Lib.N24_1Fin
