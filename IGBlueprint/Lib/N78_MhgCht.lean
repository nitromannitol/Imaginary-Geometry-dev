import IGBlueprint.Lib.N77_3FinSel
import IGBlueprint.Lib.N78_CcdFinCrs
import IGBlueprint.Lib.N79_1RulMat
import IGBlueprint.Lib.N9_3_CapBank

/-!
# Node 78.1, the graph of the flow law: codes of the charts of the chambers

A map `f` of the closed half-plane is a code of the chamber `ch f`. `Cht`: `ch f` is a chamber of the cut and `f` is a chart of it. `Chb`: the same on
codes (`chb_iff`), an event (`chb_meas`). `cht_ex`: each chamber has a code.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal
open IGBlueprint.Lib.N79_1FedBev (all_pos all_le run_meas)
open IGBlueprint.Lib.N78_CcdFin (Lin Fam sd sigma_open ft_meas)
open IGBlueprint.Lib.N77_3Fin (HP Maps ext ext_cont ext_eq)
open IGBlueprint.Lib.N77_3Fin.Sup (Hol hol_meas sem_cht)
open IGBlueprint.Lib.N17_2Chart (mem_half pt_zero_mem pole_mem)

namespace IGBlueprint.Lib.N78_Mhg

attribute [-instance] IGBlueprint.curveTopology instEDistOnePoint instWeakPseudoEMetricSpaceOnePoint instWeakEMetricSpaceOnePoint
attribute [local instance] Piece.GACross.sph_borel IGBlueprint.Lib.CurveBorel.sphMetric IGBlueprint.Lib.CurveBorel.sph_secondCountable

variable {Ω : Type} [MeasurableSpace Ω]

abbrev o0 : HP := ⟨pt 0, pt_zero_mem⟩
abbrev o1 : HP := ⟨pole, pole_mem⟩
def oi : HP := ⟨pt Complex.I, subset_closure (mem_half.2 (by simp))⟩

theorem oi_mem : oi.1 ∈ half := mem_half.2 (by simp)

/-- The chamber of a code. -/
def ch (f : Maps) : Chamber := ⟨ext f '' half, f o0, f o1⟩

/-- `f` is a chart of the chamber `ch f`. -/
def Cht (I : AnnularCut) (A : Curve) (s : Bool) (f : Maps) : Prop :=
  ch f ∈ I.disks A s ∧ StripChart (ext f) (ch f).U (ch f).enter (ch f).leave

theorem mem_disks {I : AnnularCut} {A : Curve} {s : Bool} {D : Chamber} : D ∈ I.disks A s ↔
    IsComp (I.strip \ ((I.pieces A s).1.trace ∪ (I.pieces A s).2.trace)) D.U ∧ D.marked ∧ D.U ⊆ pt '' I.gap A s ∧
      D.enter ∈ (I.pieces A s).1.trace ∩ (I.pieces A s).2.trace ∧
      (D.leave ∈ I.oneEdge ∨ D.leave ∈ (I.pieces A s).1.trace ∩ (I.pieces A s).2.trace ∧
        (I.pieces A s).1.firstTime {D.enter} < (I.pieces A s).1.firstTime {D.leave}) := Iff.rfl

/-- Each chamber has a code. -/
theorem cht_ex {I : AnnularCut} {A : Curve} {s : Bool} {D : Chamber} (hD : D ∈ I.disks A s) :
    ∃ f : Maps, ch f = D ∧ EqOn (ext f) D.chart (closure half) ∧ Cht I A s f := by
  have hC : StripChart D.chart D.U D.enter D.leave := N79_1Rul.chart_strip hD.2.1
  let f : Maps := N77_3Fin.res D.chart hC.1.1.2
  have he : EqOn (ext f) D.chart (closure half) := fun p hp => by rw [ext_eq f hp]; rfl
  have h1 : ch f = D := by
    have a1 : ext f '' half = D.U := by
      rw [← hC.1.1.1.2.2.1.image_eq]; exact image_congr fun p hp => he (subset_closure hp)
    have a2 : f o0 = D.enter := hC.1.2.1
    have a3 : f o1 = D.leave := hC.1.2.2
    unfold ch; rw [a1, a2, a3]
  refine ⟨f, h1, he, h1.symm ▸ hD, ?_⟩
  rw [h1]
  obtain ⟨⟨⟨⟨r1, r2, r3, r4, r5⟩, h3⟩, h4, h5⟩, h6⟩ := hC
  have hh : EqOn (ext f) D.chart half := he.mono subset_closure
  refine ⟨⟨⟨⟨r1, r2, r3.congr hh.symm, r4.congr hh, fun z hz hn => ?_⟩, h3.congr he⟩, (he pt_zero_mem).trans h4, (he pole_mem).trans h5⟩, h6.congr he.symm⟩
  have h7 := r5 z hz (by rwa [← hh hz])
  refine h7.congr_of_eventuallyEq ?_
  filter_upwards [N1_1.isOpen_H.mem_nhds (mem_half.1 hz)] with w hw
  exact congrArg value (hh (mem_half.2 hw))

/-! ### The region off the banks -/

/-- The part of the sphere with positive real part. -/
def Rt : Set Sph := pt '' {z : ℂ | 0 < z.re}

theorem rt_closed : IsClosed Rtᶜ :=
  (OnePoint.isOpenMap_coe _ (isOpen_lt continuous_const Complex.continuous_re)).isClosed_compl

/-- The reflection which exchanges the two edges. -/
def flp (m : ℝ) : Sph → Sph := atInfinity fun z => (m : ℂ) - z

theorem flp_cont (m : ℝ) : Continuous (flp m) := N79_1Rul.cont_atInf (Homeomorph.subLeft (m : ℂ))

theorem pole_rt : pole ∉ Rt := fun ⟨_, _, h⟩ => OnePoint.coe_ne_infty _ h

theorem value_meas : Measurable value := Piece.GACross.measurable_value

theorem flp_meas {m : Ω → ℝ} (hm : Measurable m) {x : Ω → Sph} (hx : Measurable x) : Measurable fun ω => flp (m ω) (x ω) := by
  classical
  have e : (fun ω => flp (m ω) (x ω)) = fun ω => if x ω = pole then pole else pt ((m ω : ℂ) - value (x ω)) := by
    funext ω
    split_ifs with h
    · rw [h]; rfl
    · obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 h
      rw [← hz]; rfl
  rw [e]
  refine Measurable.ite (measurableSet_eq_fun hx measurable_const) measurable_const ?_
  exact Piece.GACross.continuous_pt.measurable.comp ((Complex.measurable_ofReal.comp hm).sub (value_meas.comp hx))

/-- Positive exactly in the strip off the two banks. -/
def gp (m : ℝ) (X Y : Curve) (x : Sph) : ℝ :=
  min (min (infDist x Rtᶜ) (infDist (flp m x) Rtᶜ)) (min (infDist x X.trace) (infDist x Y.trace))

theorem gp_cont (m : ℝ) (X Y : Curve) : Continuous (gp m X Y) :=
  (((continuous_infDist_pt _).min ((continuous_infDist_pt _).comp (flp_cont m))).min ((continuous_infDist_pt _).min (continuous_infDist_pt _)))

theorem trd_meas {X : Ω → Curve} (hX : Measurable X) {x : Ω → Sph} (hx : Measurable x) : Measurable fun ω => infDist (x ω) (X ω).trace :=
  (N77_3Fin.Sup.trace_meas.comp (hX.prodMk hx)).ennreal_toReal

theorem gp_meas {m : Ω → ℝ} (hm : Measurable m) {X Y : Ω → Curve} (hX : Measurable X) (hY : Measurable Y) {x : Ω → Sph} (hx : Measurable x) :
    Measurable fun ω => gp (m ω) (X ω) (Y ω) (x ω) :=
  ((((continuous_infDist_pt _).measurable.comp hx).min ((continuous_infDist_pt _).measurable.comp (flp_meas hm hx))).min
    ((trd_meas hX hx).min (trd_meas hY hx)))

theorem tr_pos {X : Curve} {x : Sph} : 0 < infDist x X.trace ↔ x ∉ X.trace :=
  ((N77_3Fin.Sup.trace_shut X).notMem_iff_infDist_pos ⟨_, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩).symm

theorem rt_pos {x : Sph} : 0 < infDist x Rtᶜ ↔ x ∈ Rt := by
  rw [← rt_closed.notMem_iff_infDist_pos ⟨pole, pole_rt⟩, notMem_compl_iff]

theorem gp_pos {m : ℝ} {X Y : Curve} {x : Sph} : 0 < gp m X Y x ↔ x ∈ (pt '' {z : ℂ | z.re ∈ Ioo 0 m}) \ (X.trace ∪ Y.trace) := by
  unfold gp
  rw [lt_min_iff, lt_min_iff, lt_min_iff, tr_pos, tr_pos, rt_pos, rt_pos, Set.mem_sdiff, mem_union, not_or]
  refine and_congr ⟨?_, ?_⟩ Iff.rfl
  · rintro ⟨⟨z, hz, rfl⟩, ⟨w, hw, e⟩⟩
    have e : w = (m : ℂ) - z := OnePoint.coe_injective e
    have hw : 0 < w.re := hw
    rw [e] at hw
    exact ⟨z, ⟨hz, by simpa using hw⟩, rfl⟩
  · rintro ⟨z, ⟨h1, h2⟩, rfl⟩
    exact ⟨⟨z, h1, rfl⟩, _, by simpa using h2, rfl⟩

/-! ### Charts on codes -/

/-- A code after the rotation of the strip into the half-plane. -/
def tM (f : Maps) : Maps := (⟨atInfinity fun z => z * Complex.I, N79_1Rul.cont_timesI⟩ : C(Sph, Sph)).comp f

theorem tM_ext (f : Maps) (p : Sph) : ext (tM f) p = atInfinity (fun z => z * Complex.I) (ext f p) := rfl

theorem tM_meas : Measurable tM := (ContinuousMap.continuous_postcomp _).measurable

theorem value_t (x : Sph) : value x = value (atInfinity (fun z => z * Complex.I) x) * -Complex.I := by
  by_cases h : x = pole
  · rw [h]; show (0 : ℂ) = 0 * _; ring
  · obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 h
    rw [← hz]; show z = z * Complex.I * -Complex.I
    rw [mul_assoc]; simp

theorem t_half {x : Sph} : atInfinity (fun z => z * Complex.I) x ∈ half ↔ x ∈ Rt := by
  constructor
  · intro h
    by_cases h' : x = pole
    · rw [h'] at h; exact absurd h N17_2Comp.pole_not_mem_half
    · obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 h'
      rw [← hz] at h ⊢
      have h2 := mem_half.1 (show pt (z * Complex.I) ∈ half from h)
      exact ⟨z, by simpa [H] using h2, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    exact mem_half.2 (by simpa [H] using hz)

/-- The conditions of `Cht` on codes. -/
def Chb (m : ℝ) (X Y : Curve) (γ γ' : ℝ → ℂ) (f : Maps) : Prop :=
  (∀ z : {z : HP × HP // z.1 ≠ z.2}, 0 < dist (f z.1.1) (f z.1.2)) ∧ tM f ∈ Hol ∧ (∀ p : {p : HP // p.1 ∈ half}, 0 < gp m X Y (f p.1)) ∧
    (∀ p : {p : HP // p.1 ∉ half}, gp m X Y (f p.1) ≤ 0) ∧ (∀ z : {p : HP // p.1 ∈ half} × ℝ, 0 < dist (f z.1.1) (pt (γ z.2))) ∧
    (∀ z : {p : HP // p.1 ∈ half} × ℝ, 0 < dist (f z.1.1) (pt (γ' z.2))) ∧ (value (f oi) ∈ sd 1 γ ∧ value (f oi) ∈ sd (-1) γ') ∧
    (f o0 ∈ X.trace ∧ f o0 ∈ Y.trace) ∧
    ((f o1 ≠ pole ∧ (value (f o1)).re = m) ∨ (f o1 ∈ X.trace ∧ f o1 ∈ Y.trace) ∧ X.firstTime {f o0} < X.firstTime {f o1})

theorem edge_mem {I : AnnularCut} {x : Sph} : x ∈ I.oneEdge ↔ x ≠ pole ∧ (value x).re = I.modulus := by
  constructor
  · rintro ⟨z, hz, rfl⟩; exact ⟨OnePoint.coe_ne_infty _, hz⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 h1
    rw [← hz] at h2 ⊢; exact ⟨z, h2, rfl⟩

theorem half_conn : IsPreconnected (half : Set Sph) := N6_4Fin.half_conn

theorem chb_iff {I : AnnularCut} {A : Curve} {s : Bool} {X Y : Curve} (h : I.pieces A s = (X, Y)) {γ γ' : ℝ → ℂ} (hγ : Lin γ) (hγ' : Lin γ')
    (hg : I.gap A s = sd 1 γ ∩ sd (-1) γ') (f : Maps) : Cht I A s f ↔ Chb I.modulus X Y γ γ' f := by
  have hcl : ∀ {p : Sph}, p ∈ half → p ∈ closure half := fun h => subset_closure h
  have hoff : ∀ {σ : ℝ}, |σ| = 1 → ∀ {δ : ℝ → ℂ}, Lin δ → ∀ {z}, z ∈ sd σ δ → z ∉ range δ := by
    intro σ hσ δ hδ z hz
    obtain ⟨M, hM⟩ := hδ.side hσ
    rw [(hM (M + 1) (by linarith)).2] at hz
    exact connectedComponentIn_subset _ _ hz
  unfold Cht
  rw [mem_disks, h, hg]
  constructor
  · rintro ⟨⟨hU, -, hG, he, hl⟩, hC⟩
    have hbij := hC.1.1.1.2.2.1
    have hUR : ∀ p : HP, p.1 ∈ half → f p ∈ I.strip \ (X.trace ∪ Y.trace) := fun p hp => by
      obtain ⟨z, hz, e⟩ := hU
      have h1 : f p ∈ (ch f).U := by rw [← ext_eq f (hcl hp)]; exact ⟨p.1, hp, rfl⟩
      rw [e] at h1; exact connectedComponentIn_subset _ _ h1
    have hGp : ∀ p : HP, p.1 ∈ half → ∃ z ∈ sd 1 γ ∩ sd (-1) γ', pt z = f p := fun p hp => by
      rw [← ext_eq f (hcl hp)]; exact hG ⟨p.1, hp, rfl⟩
    refine ⟨fun z => dist_pos.2 fun e => z.2 (Subtype.ext (hC.2 z.1.1.2 z.1.2.2 ?_)), ⟨fun p hp => ?_, ?_⟩, fun p => gp_pos.2 (hUR p.1 p.2), fun p => ?_,
      fun z => dist_pos.2 fun e => ?_, fun z => dist_pos.2 fun e => ?_, ?_, he, hl.imp (fun h => edge_mem.1 h) fun h => h⟩
    · rw [ext_eq f z.1.1.2, ext_eq f z.1.2.2]; exact e
    · obtain ⟨⟨z, hz, e⟩, -⟩ := hUR p hp
      exact t_half.2 ⟨z, hz.1, e⟩
    · have e1 : localCoord (ext (tM f)) = fun z => localCoord (ext f) z * Complex.I := by
        funext z
        have h2 := value_t (ext f (pt z))
        show value (atInfinity (fun z => z * Complex.I) (ext f (pt z))) = value (ext f (pt z)) * Complex.I
        rw [h2, mul_assoc]; simp
      rw [e1]
      refine DifferentiableOn.mul_const (fun z hz => ?_) _
      have hz' : pt z ∈ half := mem_half.2 hz
      refine (hC.1.1.1.2.2.2.2 z hz' ?_).differentiableWithinAt
      rw [ext_eq f (hcl hz')]
      obtain ⟨⟨w, -, e⟩, -⟩ := hUR ⟨pt z, hcl hz'⟩ hz'
      rw [← e]; exact OnePoint.coe_ne_infty _
    · refine not_lt.1 fun h1 => ?_
      have h2 := gp_pos.1 h1
      have h3 : f p.1 ∈ closure (ch f).U := by
        rw [← ext_eq f p.1.2]; exact (ext_cont f).continuousOn.image_closure ⟨p.1.1, p.1.2, rfl⟩
      obtain ⟨y, hy, e⟩ := N77_3Fin.Sup.comp_shut hU h3 h2
      rw [← ext_eq f p.1.2] at e
      exact p.2 (hC.2 p.1.2 (hcl hy) e.symm ▸ hy)
    · obtain ⟨w, hw, e'⟩ := hGp z.1.1 z.1.2
      exact hoff (by simp) hγ hw.1 ⟨z.2, (OnePoint.coe_injective (e'.trans e)).symm⟩
    · obtain ⟨w, hw, e'⟩ := hGp z.1.1 z.1.2
      exact hoff (by simp) hγ' hw.2 ⟨z.2, (OnePoint.coe_injective (e'.trans e)).symm⟩
    · obtain ⟨w, hw, e'⟩ := hGp oi oi_mem
      rw [← e']; exact hw
  · rintro ⟨h1, ⟨h2, h2'⟩, h3, h4, h5, h6, ⟨h7, h7'⟩, h8, h9⟩
    have hinj : InjOn (ext f) (closure half) := fun p hp q hq e => by
      by_contra hn
      have h := h1 ⟨(⟨p, hp⟩, ⟨q, hq⟩), fun e => hn (congrArg Subtype.val e)⟩
      rw [ext_eq f hp, ext_eq f hq] at e
      exact absurd e (dist_pos.1 h)
    have hin : ∀ p ∈ half, ext f p ∈ I.strip \ (X.trace ∪ Y.trace) := fun p hp => by
      rw [ext_eq f (hcl hp)]; exact gp_pos.1 (h3 ⟨⟨p, hcl hp⟩, hp⟩)
    have hsem : N13_1Fin.Sem (ext (tM f)) := by
      refine ⟨(ext_cont _).continuousOn, fun p hp q hq e => hinj (hcl hp) (hcl hq) ?_, fun p hp => ?_, h2'⟩
      · exact (N79_1Rul.timesI.onePointCongr).injective e
      · rw [ext_eq _ (hcl hp)]; exact h2 _ hp
    have hreg := (sem_cht hsem).1.1
    have himg : ext f '' half = atInfinity (fun z => z * Complex.I) ⁻¹' (ext (tM f) '' half) := by
      ext x; constructor
      · rintro ⟨p, hp, rfl⟩; exact ⟨p, hp, rfl⟩
      · rintro ⟨p, hp, e⟩; exact ⟨p, hp, (N79_1Rul.timesI.onePointCongr).injective e⟩
    have ho : IsOpen (ext f '' half) := by rw [himg]; exact hreg.2.1.1.preimage N79_1Rul.cont_timesI
    have hconn : IsConnected (ext f '' half) := N1_2.isRegion_half.2.image _ (ext_cont f).continuousOn
    have hC : StripChart (ext f) (ch f).U (ch f).enter (ch f).leave := by
      refine ⟨⟨⟨⟨N1_2.isRegion_half, ⟨ho, hconn⟩, ⟨mapsTo_image _ _, hinj.mono subset_closure, surjOn_image _ _⟩, (ext_cont f).continuousOn, fun z hz _ => ?_⟩,
        (ext_cont f).continuousOn⟩, ext_eq f pt_zero_mem, ext_eq f pole_mem⟩, hinj⟩
      have e1 : localCoord (ext f) = fun z => localCoord (ext (tM f)) z * -Complex.I := funext fun z => value_t _
      rw [e1]
      exact ((h2' z (mem_half.1 hz)).differentiableAt (N1_1.isOpen_H.mem_nhds (mem_half.1 hz))).mul_const _
    have hsub : ext f '' half ⊆ I.strip \ (X.trace ∪ Y.trace) := by rintro _ ⟨p, hp, rfl⟩; exact hin p hp
    have hcomp : IsComp (I.strip \ (X.trace ∪ Y.trace)) (ext f '' half) := by
      have hx : ext f oi.1 ∈ ext f '' half := ⟨_, oi_mem, rfl⟩
      refine ⟨ext f oi.1, hsub hx, subset_antisymm (hconn.isPreconnected.subset_connectedComponentIn hx hsub) ?_⟩
      have hCs := connectedComponentIn_subset (I.strip \ (X.trace ∪ Y.trace)) (ext f oi.1)
      have hcs : IsClosed (ext f '' closure half) := (N79_1Rul.isCompact_half.image (ext_cont f)).isClosed
      refine isPreconnected_connectedComponentIn.subset_left_of_subset_union ho hcs.isOpen_compl ?_ ?_ ⟨_, mem_connectedComponentIn (hsub hx), hx⟩
      · exact disjoint_left.2 fun p h1 h2 => h2 (image_mono subset_closure h1)
      · intro p hp
        by_cases h : p ∈ ext f '' closure half
        · obtain ⟨y, hy, rfl⟩ := h
          refine .inl ⟨y, ?_, rfl⟩
          by_contra hn
          have h' := h4 ⟨⟨y, hy⟩, hn⟩
          rw [← ext_eq f hy] at h'
          exact absurd (gp_pos.2 (hCs hp)) (not_lt.2 h')
        · exact .inr h
    refine ⟨⟨hcomp, ⟨_, hC⟩, ?_, h8, h9.imp (fun h => edge_mem.2 h) fun h => h⟩, hC⟩
    have hne : ∀ p ∈ half, ext f p ≠ pole := fun p hp e => by
      obtain ⟨⟨z, -, h⟩, -⟩ := hin p hp
      exact OnePoint.coe_ne_infty z (h.trans e)
    have hv : ContinuousOn (fun p => value (ext f p)) half := N9_3.continuousOn_value.comp (ext_cont f).continuousOn fun p hp => hne p hp
    have hpc : IsPreconnected ((fun p => value (ext f p)) '' half) := half_conn.image _ hv
    have key : ∀ {σ : ℝ}, |σ| = 1 → ∀ {δ : ℝ → ℂ}, Lin δ → (∀ z : {p : HP // p.1 ∈ half} × ℝ, 0 < dist (f z.1.1) (pt (δ z.2))) →
        value (f oi) ∈ sd σ δ → (fun p => value (ext f p)) '' half ⊆ sd σ δ := by
      intro σ hσ δ hδ h h'
      obtain ⟨M, hM⟩ := hδ.side hσ
      have hM' := (hM (M + 1) (by linarith)).2
      rw [hM'] at h' ⊢
      rw [connectedComponentIn_eq h']
      refine hpc.subset_connectedComponentIn ⟨oi.1, oi_mem, congrArg value (ext_eq f oi.2)⟩ ?_
      rintro _ ⟨p, hp, rfl⟩ ⟨t, ht⟩
      refine absurd ?_ (dist_pos.1 (h (⟨⟨p, hcl hp⟩, hp⟩, t)))
      show f ⟨p, hcl hp⟩ = pt (δ t)
      rw [← ext_eq f (hcl hp), ht]
      obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 (hne p hp)
      show _ = pt (value (ext f p))
      rw [← hz]; rfl
    rintro _ ⟨p, hp, rfl⟩
    refine ⟨value (ext f p), ⟨key (by simp) hγ h5 h7 ⟨p, hp, rfl⟩, key (by simp) hγ' h6 h7' ⟨p, hp, rfl⟩⟩, ?_⟩
    obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 (hne p hp)
    rw [← hz]; rfl

/-! ### Events -/

theorem at_m {f : Ω → Maps} (hf : Measurable f) (p : HP) : Measurable fun ω => f ω p :=
  (continuous_eval_const p).measurable.comp hf

theorem in_meas {X : Ω → Curve} (hX : Measurable X) {x : Ω → Sph} (hx : Measurable x) : MeasurableSet {ω | x ω ∈ (X ω).trace} := by
  have h : MeasurableSet {ω | 0 < infDist (x ω) (X ω).trace} := measurableSet_lt measurable_const (trd_meas hX hx)
  refine h.compl.congr ?_
  ext ω
  simp only [mem_compl_iff, mem_ofPred_eq, tr_pos, not_not]

theorem edge_meas {m : Ω → ℝ} (hm : Measurable m) {x : Ω → Sph} (hx : Measurable x) : MeasurableSet {ω | x ω ≠ pole ∧ (value (x ω)).re = m ω} :=
  (measurableSet_eq_fun hx measurable_const).compl.inter (measurableSet_eq_fun (Complex.measurable_re.comp (value_meas.comp hx)) hm)

theorem half_open : IsOpen {p : HP | p.1 ∈ half} := N17_2Far.isOpen_half.preimage continuous_subtype_val

theorem chb_meas {m : Ω → ℝ} (hm : Measurable m) {X Y : Ω → Curve} (hX : Measurable X) (hY : Measurable Y) {γ γ' : Ω → ℝ → ℂ} (hγ : Fam γ) (hγ' : Fam γ')
    {f : Ω → Maps} (hf : Measurable f) : MeasurableSet {ω | Chb (m ω) (X ω) (Y ω) (γ ω) (γ' ω) (f ω)} := by
  have s1 : SigmaCompactSpace {z : HP × HP // z.1 ≠ z.2} := sigma_open (isOpen_ne_fun continuous_fst continuous_snd)
  have s2 : SigmaCompactSpace {p : HP // p.1 ∈ half} := sigma_open half_open
  have hv := at_m hf
  have a1 : MeasurableSet {ω | ∀ z : {z : HP × HP // z.1 ≠ z.2}, 0 < dist (f ω z.1.1) (f ω z.1.2)} :=
    all_pos (fun ω => by fun_prop) fun z => (hv _).dist (hv _)
  have a2 : MeasurableSet {ω | tM (f ω) ∈ Hol} := (tM_meas.comp hf) hol_meas
  have a3 : MeasurableSet {ω | ∀ p : {p : HP // p.1 ∈ half}, 0 < gp (m ω) (X ω) (Y ω) (f ω p.1)} :=
    all_pos (fun ω => (gp_cont _ _ _).comp ((f ω).continuous.comp continuous_subtype_val)) fun p => gp_meas hm hX hY (hv _)
  have a4 : MeasurableSet {ω | ∀ p : {p : HP // p.1 ∉ half}, gp (m ω) (X ω) (Y ω) (f ω p.1) ≤ 0} :=
    all_le (fun ω => (gp_cont _ _ _).comp ((f ω).continuous.comp continuous_subtype_val)) fun p => gp_meas hm hX hY (hv _)
  have a5 : ∀ {δ : Ω → ℝ → ℂ}, Fam δ → MeasurableSet {ω | ∀ z : {p : HP // p.1 ∈ half} × ℝ, 0 < dist (f ω z.1.1) (pt (δ ω z.2))} := fun {δ} hδ =>
    all_pos (fun ω => ((f ω).continuous.comp (continuous_subtype_val.comp continuous_fst)).dist
      (Piece.GACross.continuous_pt.comp ((hδ.lin ω).cont.comp continuous_snd))) fun z => (hv _).dist (Piece.GACross.continuous_pt.measurable.comp (hδ.meas z.2))
  have a6 : ∀ {σ : ℝ}, |σ| = 1 → ∀ {δ : Ω → ℝ → ℂ}, Fam δ → MeasurableSet {ω | value (f ω oi) ∈ sd σ (δ ω)} := by
    intro σ hσ δ hδ
    exact (measurable_id.prodMk (value_meas.comp (hv oi))) (hδ.side_meas hσ)
  exact a1.inter (a2.inter (a3.inter (a4.inter ((a5 hγ).inter ((a5 hγ').inter (((a6 (by simp) hγ).inter (a6 (by simp) hγ')).inter
    (((in_meas hX (hv _)).inter (in_meas hY (hv _))).inter ((edge_meas hm (hv _)).union (((in_meas hX (hv _)).inter (in_meas hY (hv _))).inter
      (measurableSet_lt (ft_meas hX (hv _)) (ft_meas hX (hv _))))))))))))

end IGBlueprint.Lib.N78_Mhg
