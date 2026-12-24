import IGBlueprint.Lib.N78_MucTan
import IGBlueprint.Lib.N78_MhgCod
import IGBlueprint.Lib.N78_MucHld

/-!
# Node 78.1: the chart of a pocket on codes

`chb_gen`: `N78_MhgCht.chb_iff` for any two banks and any gap (the same proof). `Pk`: the chart `f` of a pocket; `pk_iff`: on codes; `pk_meas`: an event.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real Classical
open QuantumZipper (H)
open IGBlueprint.Lib.N79_1FedBev (all_pos all_le)
open IGBlueprint.Lib.N77_3Fin (HP Maps ext ext_cont ext_eq)
open IGBlueprint.Lib.N77_3Fin.Sup
open scoped IGBlueprint.Lib.N78_CcdFin
open IGBlueprint.Lib.N78_CcdFin (Lin Fam sd sigma_open Pth Lk ln ln_lin ln_fam lk_meas)
open IGBlueprint.Lib.N78_Mhg
open IGBlueprint.Lib.N17_2Chart (mem_half pt_zero_mem pole_mem)

namespace IGBlueprint.Lib.N78_Muc

attribute [-instance] IGBlueprint.curveTopology instEDistOnePoint instWeakPseudoEMetricSpaceOnePoint instWeakEMetricSpaceOnePoint
attribute [local instance] Piece.GACross.sph_borel IGBlueprint.Lib.CurveBorel.sphMetric IGBlueprint.Lib.CurveBorel.sph_secondCountable

/-- The coded clauses of a chart, for any banks `X`, `Y` and any gap. -/
theorem chb_gen {I : AnnularCut} {X Y : Curve} {Gp : Set ℂ} {γ γ' : ℝ → ℂ} (hγ : Lin γ) (hγ' : Lin γ')
    (hg : Gp = sd 1 γ ∩ sd (-1) γ') (f : Maps) :
    ((IsComp (I.strip \ (X.trace ∪ Y.trace)) (ch f).U ∧ (ch f).marked ∧ (ch f).U ⊆ pt '' Gp ∧ (ch f).enter ∈ X.trace ∩ Y.trace ∧
      ((ch f).leave ∈ I.oneEdge ∨ (ch f).leave ∈ X.trace ∩ Y.trace ∧ X.firstTime {(ch f).enter} < X.firstTime {(ch f).leave})) ∧
      StripChart (ext f) (ch f).U (ch f).enter (ch f).leave) ↔ Chb I.modulus X Y γ γ' f := by
  have hcl : ∀ {p : Sph}, p ∈ half → p ∈ closure half := fun h => subset_closure h
  have hoff : ∀ {σ : ℝ}, |σ| = 1 → ∀ {δ : ℝ → ℂ}, Lin δ → ∀ {z}, z ∈ sd σ δ → z ∉ range δ := by
    intro σ hσ δ hδ z hz
    obtain ⟨M, hM⟩ := hδ.side hσ
    rw [(hM (M + 1) (by linarith)).2] at hz
    exact connectedComponentIn_subset _ _ hz
  rw [hg]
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
        rw [← ext_eq f p.1.2]; exact (N77_3Fin.ext_cont f).continuousOn.image_closure ⟨p.1.1, p.1.2, rfl⟩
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
      refine ⟨(N77_3Fin.ext_cont _).continuousOn, fun p hp q hq e => hinj (hcl hp) (hcl hq) ?_, fun p hp => ?_, h2'⟩
      · exact (N79_1Rul.timesI.onePointCongr).injective e
      · rw [ext_eq _ (hcl hp)]; exact h2 _ hp
    have hreg := (sem_cht hsem).1.1
    have himg : ext f '' half = atInfinity (fun z => z * Complex.I) ⁻¹' (ext (tM f) '' half) := by
      ext x; constructor
      · rintro ⟨p, hp, rfl⟩; exact ⟨p, hp, rfl⟩
      · rintro ⟨p, hp, e⟩; exact ⟨p, hp, (N79_1Rul.timesI.onePointCongr).injective e⟩
    have ho : IsOpen (ext f '' half) := by rw [himg]; exact hreg.2.1.1.preimage N79_1Rul.cont_timesI
    have hconn : IsConnected (ext f '' half) := N1_2.isRegion_half.2.image _ (N77_3Fin.ext_cont f).continuousOn
    have hC : StripChart (ext f) (ch f).U (ch f).enter (ch f).leave := by
      refine ⟨⟨⟨⟨N1_2.isRegion_half, ⟨ho, hconn⟩, ⟨mapsTo_image _ _, hinj.mono subset_closure, surjOn_image _ _⟩, (N77_3Fin.ext_cont f).continuousOn, fun z hz _ => ?_⟩,
        (N77_3Fin.ext_cont f).continuousOn⟩, ext_eq f pt_zero_mem, ext_eq f pole_mem⟩, hinj⟩
      have e1 : localCoord (ext f) = fun z => localCoord (ext (tM f)) z * -Complex.I := funext fun z => value_t _
      rw [e1]
      exact ((h2' z (mem_half.1 hz)).differentiableAt (N1_1.isOpen_H.mem_nhds (mem_half.1 hz))).mul_const _
    have hsub : ext f '' half ⊆ I.strip \ (X.trace ∪ Y.trace) := by rintro _ ⟨p, hp, rfl⟩; exact hin p hp
    have hcomp : IsComp (I.strip \ (X.trace ∪ Y.trace)) (ext f '' half) := by
      have hx : ext f oi.1 ∈ ext f '' half := ⟨_, oi_mem, rfl⟩
      refine ⟨ext f oi.1, hsub hx, subset_antisymm (hconn.isPreconnected.subset_connectedComponentIn hx hsub) ?_⟩
      have hCs := connectedComponentIn_subset (I.strip \ (X.trace ∪ Y.trace)) (ext f oi.1)
      have hcs : IsClosed (ext f '' closure half) := (N79_1Rul.isCompact_half.image (N77_3Fin.ext_cont f)).isClosed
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
    have hv : ContinuousOn (fun p => value (ext f p)) half := N9_3.continuousOn_value.comp (N77_3Fin.ext_cont f).continuousOn fun p hp => hne p hp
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

/-- Each marked chamber has a code (as `N78_MhgCht.cht_ex`). -/
theorem chart_code {D : Chamber} (hD : D.marked) :
    ∃ f : Maps, ch f = D ∧ EqOn (ext f) D.chart (closure half) ∧ StripChart (ext f) (ch f).U (ch f).enter (ch f).leave := by
  have hC : StripChart D.chart D.U D.enter D.leave := N79_1Rul.chart_strip hD
  let f : Maps := N77_3Fin.res D.chart hC.1.1.2
  have he : EqOn (ext f) D.chart (closure half) := fun p hp => by rw [ext_eq f hp]; rfl
  have h1 : ch f = D := by
    have a1 : ext f '' half = D.U := by
      rw [← hC.1.1.1.2.2.1.image_eq]; exact image_congr fun p hp => he (subset_closure hp)
    have a2 : f o0 = D.enter := hC.1.2.1
    have a3 : f o1 = D.leave := hC.1.2.2
    unfold ch; rw [a1, a2, a3]
  refine ⟨f, h1, he, ?_⟩
  rw [h1]
  obtain ⟨⟨⟨⟨r1, r2, r3, r4, r5⟩, h3⟩, h4, h5⟩, h6⟩ := hC
  have hh : EqOn (ext f) D.chart half := he.mono subset_closure
  refine ⟨⟨⟨⟨r1, r2, r3.congr hh.symm, r4.congr hh, fun z hz hn => ?_⟩, h3.congr he⟩, (he pt_zero_mem).trans h4, (he pole_mem).trans h5⟩, h6.congr he.symm⟩
  have h7 := r5 z hz (by rwa [← hh hz])
  refine h7.congr_of_eventuallyEq ?_
  filter_upwards [N1_1.isOpen_H.mem_nhds (mem_half.1 hz)] with w hw
  exact congrArg value (hh (mem_half.2 hw))

/-- The lift which bounds a pocket. -/
def lft (A : Curve) (r : Bool) : Curve := if r then A else AnnularCut.liftShift A (-1)

/-- The sign of the bank side. -/
def sg (r : Bool) : ℝ := if r then 1 else -1

/-- `h` is a chart of a pocket: the clauses of `Pocket` with `h` in the place of the chosen chart. -/
def PkF (I : AnnularCut) (A : Curve) (r : Bool) (D : Chamber) (h : SphereMap) : Prop :=
  IsComp (I.strip \ (lft A r).trace) D.U ∧ D.marked ∧ D.U ⊆ pt '' I.gap A false ∧
    Disjoint (closure D.U) I.oneEdge ∧ D.enter ∈ (lft A r).trace ∩ I.base ∧ D.leave ∈ (lft A r).trace ∩ I.base ∧
    (lft A r).firstTime {D.enter} < (lft A r).firstTime {D.leave} ∧
    ∀ ξ : ℝ, 0 < ξ → h (realPt (sg r * ξ)) ∈ I.base \ (A.trace ∪ (AnnularCut.liftShift A (-1)).trace) ∧ h (realPt (sg r * -ξ)) ∈ (lft A r).trace

theorem pocket_iff' {I : AnnularCut} {A : Curve} {r : Bool} {D : Chamber} : E3.Pocket I A r D ↔ PkF I A r D D.chart := by
  cases r
  · have e : ∀ ξ : ℝ, sg false * ξ = -ξ := fun ξ => by simp [sg]
    simp only [PkF, e, neg_neg]
    exact Iff.rfl
  · have e : ∀ ξ : ℝ, sg true * ξ = ξ := fun ξ => by simp [sg]
    simp only [PkF, e]
    exact Iff.rfl

theorem pk_dil {I : AnnularCut} {A : Curve} {r : Bool} {D : Chamber} {h h' : SphereMap} {a : ℝ} (ha : 0 < a) (hh : EqOn h' (h ∘ dilation a) (closure half))
    (hP : PkF I A r D h) : PkF I A r D h' := by
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8⟩ := hP
  refine ⟨p1, p2, p3, p4, p5, p6, p7, fun ξ hξ => ?_⟩
  have e : ∀ t : ℝ, h' (realPt (sg r * t)) = h (realPt (sg r * (a * t))) := fun t => by
    rw [hh (N9_8.realPt_mem_closure_half _), Function.comp, N6_5.dilation_realPt]; congr 2; ring
  rw [e, e, mul_neg]
  exact p8 _ (mul_pos ha hξ)

/-- The clauses on codes. -/
def Pkb (m : ℝ) (A : Curve) (r : Bool) (γ γ' : ℝ → ℂ) (f : Maps) : Prop :=
  (Chb m (lft A r) (lft A r) γ γ' f ∧ Fre f) ∧ (∀ q : HP, 0 < eg m (f q)) ∧ (f o0 ∈ Zz ∧ f o1 ∈ Zz) ∧
    (∀ ξ : Ioi (0 : ℝ), infDist (ext f (realPt (sg r * ξ))) Zz ≤ 0) ∧ (∀ ξ : Ioi (0 : ℝ), 0 < infDist (ext f (realPt (sg r * ξ))) A.trace) ∧
    (∀ ξ : Ioi (0 : ℝ), 0 < infDist (ext f (realPt (sg r * ξ))) (AnnularCut.liftShift A (-1)).trace) ∧
    ∀ ξ : Ioi (0 : ℝ), infDist (ext f (realPt (sg r * -ξ))) (lft A r).trace ≤ 0

theorem lft_pole {A : Curve} (h : pole ∉ A.trace) (r : Bool) : pole ∉ (lft A r).trace := by
  cases r
  · show pole ∉ (AnnularCut.liftShift A (-1)).trace
    rw [N79_1Rul.shift_trace]
    rintro ⟨q, hq, e⟩
    induction q using OnePoint.rec with
    | infty => exact h hq
    | coe z => exact OnePoint.coe_ne_infty _ e
  · exact h

theorem zz_iff (x : Sph) : infDist x Zz ≤ 0 ↔ x ∈ Zz := by
  rw [← not_lt, ← zz_closed.notMem_iff_infDist_pos ⟨pole, fun ⟨_, _, h⟩ => OnePoint.coe_ne_infty _ h⟩, not_not]

theorem pk_iff {I : AnnularCut} {A : Curve} (hA : pole ∉ A.trace) {β : Pth} (hβ : Lk β A) (r : Bool) (f : Maps) :
    (PkF I A r (ch f) (ext f) ∧ StripChart (ext f) (ch f).U (ch f).enter (ch f).leave) ↔ Pkb I.modulus A r (g1 false β) (g2 false β) f := by
  have hC := chb_gen (I := I) (X := lft A r) (Y := lft A r) (ln_lin β _) (ln_lin β _) (gap_code (I := I) hβ false) f
  rw [union_self, inter_self] at hC
  have bne : ∀ {x : Sph}, x ∈ I.base → x ≠ pole := by rintro _ ⟨z, -, rfl⟩; exact OnePoint.coe_ne_infty _
  have hcU : closure (ch f).U = ext f '' closure half :=
    subset_antisymm (closure_minimal (image_mono subset_closure) (N79_1Rul.isCompact_half.image (N77_3Fin.ext_cont f)).isClosed) (N77_3Fin.ext_cont f).continuousOn.image_closure
  constructor
  · rintro ⟨⟨p1, p2, p3, p4, p5, p6, p7, p8⟩, hS⟩
    have hf : Fre f := by
      rintro ⟨q, hq⟩
      refine dist_pos.2 fun e => ?_
      rw [← ext_eq f hq] at e
      by_cases hh : q ∈ half
      · obtain ⟨z, -, hz⟩ := p1
        have h1 : ext f q ∈ (ch f).U := ⟨q, hh, rfl⟩
        rw [hz] at h1
        obtain ⟨⟨w, -, hw⟩, -⟩ := connectedComponentIn_subset _ _ h1
        exact OnePoint.coe_ne_infty w (hw.trans e)
      · induction q using OnePoint.rec with
        | infty => exact bne p6.2 ((ext_eq f hq).symm.trans e)
        | coe z =>
          have h1 : 0 ≤ z.im := N1_1.mem_closure_half hq
          have h2 : z.im = 0 := le_antisymm (not_lt.1 fun h => hh (mem_half.2 h)) h1
          have h3 : (z : Sph) = realPt z.re := congrArg pt (Complex.ext (by simp) (by simp [h2]))
          rw [h3] at e
          rcases lt_trichotomy (sg r * z.re) 0 with h | h | h
          · have h4 := (p8 (-(sg r * z.re)) (neg_pos.2 h)).2
            rw [neg_neg, ← mul_assoc, show sg r * sg r = 1 by cases r <;> simp [sg], one_mul, e] at h4
            exact lft_pole hA r h4
          · have h5 : z.re = 0 := by cases r <;> simpa [sg] using h
            rw [h5] at e
            have h6 : ext f (realPt 0) = f o0 := by
              rw [show realPt 0 = pt 0 from congrArg pt Complex.ofReal_zero]; exact ext_eq f pt_zero_mem
            exact bne p5.2 (h6.symm.trans e)
          · have h4 := (p8 (sg r * z.re) h).1.1
            rw [← mul_assoc, show sg r * sg r = 1 by cases r <;> simp [sg], one_mul, e] at h4
            exact bne h4 rfl
    refine ⟨⟨hC.1 ⟨⟨p1, p2, p3, p5.1, .inr ⟨p6.1, p7⟩⟩, hS⟩, hf⟩, fun q => ?_, ⟨(base_iff (I := I) (bne p5.2)).1 p5.2, (base_iff (I := I) (bne p6.2)).1 p6.2⟩, fun ξ => ?_,
      fun ξ => tr_pos.2 fun h => (p8 ξ ξ.2).1.2 (.inl h), fun ξ => tr_pos.2 fun h => (p8 ξ ξ.2).1.2 (.inr h), fun ξ => ?_⟩
    · rw [eg_pos (dist_pos.1 (hf q)), ← edge_mem (I := I)]
      refine fun h => disjoint_left.1 p4 ?_ h
      rw [hcU]; exact ⟨q.1, q.2, ext_eq f q.2⟩
    · exact (zz_iff _).2 ((base_iff (I := I) (fre_ne hf _)).1 (p8 ξ ξ.2).1.1)
    · rw [← not_lt, tr_pos, not_not]; exact (p8 ξ ξ.2).2
  · rintro ⟨⟨h1, hf⟩, h2, ⟨h3, h4⟩, h5, h6, h7, h8⟩
    obtain ⟨⟨p1, p2, p3, p5, p6⟩, hS⟩ := hC.2 h1
    have hnE : (ch f).leave ∉ I.oneEdge := fun h => (eg_pos (dist_pos.1 (hf o1))).1 (h2 o1) (edge_mem.1 h)
    obtain ⟨p6, p7⟩ := p6.resolve_left hnE
    refine ⟨⟨p1, p2, p3, disjoint_left.2 fun x hx hx' => ?_, ⟨p5, (base_iff (I := I) (dist_pos.1 (hf o0))).2 h3⟩, ⟨p6, (base_iff (I := I) (dist_pos.1 (hf o1))).2 h4⟩, p7,
      fun ξ hξ => ⟨⟨(base_iff (I := I) (fre_ne hf _)).2 ((zz_iff _).1 (h5 ⟨ξ, hξ⟩)), ?_⟩, ?_⟩⟩, hS⟩
    · rw [hcU] at hx
      obtain ⟨q, hq, rfl⟩ := hx
      rw [ext_eq f hq] at hx'
      exact (eg_pos (dist_pos.1 (hf ⟨q, hq⟩))).1 (h2 ⟨q, hq⟩) (edge_mem.1 hx')
    · rintro (h | h)
      · exact tr_pos.1 (h6 ⟨ξ, hξ⟩) h
      · exact tr_pos.1 (h7 ⟨ξ, hξ⟩) h
    · have := h8 ⟨ξ, hξ⟩
      rwa [← not_lt, tr_pos, not_not] at this

variable {Ω : Type} [MeasurableSpace Ω]

theorem lft_meas {A : Ω → Curve} (hA : Measurable A) (r : Bool) : Measurable fun ω => lft (A ω) r := by
  cases r
  · exact (N61_1.measurable_cmap (N79_1Rul.cont_deck (-1))).comp hA
  · exact hA

theorem pkb_meas {m : Ω → ℝ} (hm : Measurable m) {A : Ω → Curve} (hA : Measurable A) (r : Bool) {β : Ω → Pth} (hβ : Measurable β) {f : Ω → Maps} (hf : Measurable f) :
    Measurable fun ω => Pkb (m ω) (A ω) r (g1 false (β ω)) (g2 false (β ω)) (f ω) := by
  have s1 : SigmaCompactSpace (Ioi (0 : ℝ)) := sigma_open isOpen_Ioi
  have hl := lft_meas hA r
  have hs := lft_meas hA false
  have hc : ∀ (ω : Ω) (g : Ioi (0 : ℝ) → ℝ), Continuous g → Continuous fun ξ => ext (f ω) (realPt (g ξ)) := fun ω g hg => (real_cont (f ω)).comp hg
  have hr : ∀ t : ℝ, Measurable fun ω => ext (f ω) (realPt t) := fun t => real_meas hf measurable_const
  have hz : MeasurableSet Zz := zz_closed.measurableSet
  have a1 : Measurable fun ω => Chb (m ω) (lft (A ω) r) (lft (A ω) r) (g1 false (β ω)) (g2 false (β ω)) (f ω) :=
    measurableSet_setOfPred.1 (chb_meas hm hl hl (ln_fam hβ _) (ln_fam hβ _) hf)
  have a2 := ms (fre_meas hf)
  have a3 := ms (all_pos (F := fun ω (q : HP) => eg (m ω) (f ω q)) (fun ω => (eg_cont _).comp (f ω).continuous) fun q => eg_meas hm (at_m hf q))
  have a4 := (ms ((at_m hf o0) hz)).and (ms ((at_m hf o1) hz))
  have a5 := ms (all_le (F := fun ω (ξ : Ioi (0 : ℝ)) => infDist (ext (f ω) (realPt (sg r * ξ))) Zz)
    (fun ω => (continuous_infDist_pt _).comp (hc ω _ (by fun_prop))) fun ξ => (continuous_infDist_pt _).measurable.comp (hr _))
  have a6 := ms (all_pos (F := fun ω (ξ : Ioi (0 : ℝ)) => infDist (ext (f ω) (realPt (sg r * ξ))) (A ω).trace)
    (fun ω => (continuous_infDist_pt _).comp (hc ω _ (by fun_prop))) fun ξ => trd_meas hA (hr _))
  have a7 := ms (all_pos (F := fun ω (ξ : Ioi (0 : ℝ)) => infDist (ext (f ω) (realPt (sg r * ξ))) (lft (A ω) false).trace)
    (fun ω => (continuous_infDist_pt _).comp (hc ω _ (by fun_prop))) fun ξ => trd_meas hs (hr _))
  have a8 := ms (all_le (F := fun ω (ξ : Ioi (0 : ℝ)) => infDist (ext (f ω) (realPt (sg r * -ξ))) (lft (A ω) r).trace)
    (fun ω => (continuous_infDist_pt _).comp (hc ω _ (by fun_prop))) fun ξ => trd_meas hl (hr _))
  exact (a1.and a2).and (a3.and (a4.and (a5.and (a6.and (a7.and a8)))))

end IGBlueprint.Lib.N78_Muc
