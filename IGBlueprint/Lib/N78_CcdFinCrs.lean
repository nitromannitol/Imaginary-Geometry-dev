import IGBlueprint.Lib.N78_CcdFinOrm
import IGBlueprint.Lib.N78_CcdFinStb
import IGBlueprint.Lib.N78_CcdFinFrn
import IGBlueprint.Lib.N10_9MsFin

/-!
# `CutCoding` of node 78.1: the clauses which read the crossing pair in the plane

`br`: the image of a coded path of the strip under `logPoint`. `Crs`: the clauses `logCrossing`, `receive` and the clause of `append` on the codes
(`crs_iff`); they form an event (`crs_meas`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open IGBlueprint.Piece (PhiC Near ga gb)
open IGBlueprint.Lib.N79_1FedBev (all_le run_meas)

namespace IGBlueprint.Lib.N78_CcdFin

attribute [-instance] IGBlueprint.curveTopology
attribute [local instance] Piece.GACross.sph_borel IGBlueprint.Lib.CurveBorel.sphMetric IGBlueprint.Lib.CurveBorel.sph_secondCountable

/-- The image of a path of the closed strip under the coded log map. -/
def br (L : Lgp) (m : ℝ) (β : Pth) : RawCurve :=
  ⟨fun u => L (pj ((β u).re / m), (β u).im), L.continuous.comp ((continuous_projIcc.comp (by fun_prop)).prodMk (by fun_prop))⟩

theorem br_eq {I : AnnularCut} (hm : 0 < I.modulus) {L : Lgp} (hL : Rd I L) {β : Pth} {B : Curve} (h : Lk β B)
    (hr : ∀ t, max (-(β t).re) ((β t).re - I.modulus) ≤ 0) : B.map (I.logPoint ∘ value) = Curve.ofRaw (br L I.modulus β) := by
  refine N1_2.ofFun_eq_ofRaw fun u => ?_
  show L _ = I.logPoint (value (B.run u))
  rw [h.val u.2, hL]
  congr 1
  have h1 := max_le_iff.1 (hr u)
  have h2 : (β u).re / I.modulus ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg (by linarith [h1.1]) hm.le, (div_le_one hm).2 (by linarith [h1.2])⟩
  rw [show pj ((β u).re / I.modulus) = ⟨_, h2⟩ from projIcc_of_mem _ h2]
  show (((β u).re / I.modulus * I.modulus : ℝ) : ℂ) + ((β u).im : ℂ) * Complex.I = β u
  rw [div_mul_cancel₀ _ hm.ne', Complex.re_add_im]

/-- The point where the piece of colour `s` starts, on the codes. -/
def sp (I : AnnularCut) (L : Lgp) (s : Bool) : Sph := if s then L (0, I.force) else I.stub.finish

/-- The clause of `logCrossing` and of `append` for one colour: `X` the full path, `Y` the outer line. -/
def One' (I : AnnularCut) (X Y : Curve) (p : Sph) (A : Curve) : Prop :=
  A = X.part (X.firstTime {p}) (X.firstTime {q | fr I q = 0}) ∧ A.join (Y.between A.finish pole) = N10_9Fin.aft (X, X.part 0 (X.firstTime {A.start}))

/-- The clause of `receive` for one colour. -/
def Rcv (I : AnnularCut) (ζ : PhiC) (β : Pth) (s : Bool) (c : ℂ) : Prop :=
  Near I.modulus ζ ((I.modulus : ℂ) + ((β 1).im : ℂ) * Complex.I) c ∧ c.im - fullTurn * I.outer.offsets s ∈ I.outer.receivers s

/-- All clauses of the crossing on the codes. -/
def Crs (I : AnnularCut) (x : DirectedPair) (L : Lgp) (ζ : PhiC) (β β' : Pth) (c c' : ℂ) : Prop :=
  Ord I β β' ∧ (Rcv I ζ β false c ∧ Rcv I ζ β' true c') ∧ One' I x.1 (ga I) (sp I L false) (Curve.ofRaw (br L I.modulus β)) ∧
    One' I x.2 (gb I) (sp I L true) (Curve.ofRaw (br L I.modulus β'))

/-- The clauses of `crossProp` in the statement of `CutCoding`. -/
def CrsP (I : AnnularCut) (x B : DirectedPair) : Prop :=
  I.crossing B ∧ pole ∉ B.1.trace ∧ pole ∉ B.2.trace ∧ logCrossing I false x.1 B.1 ∧ logCrossing I true x.2 B.2 ∧
    (let A := B.1.map (I.logPoint ∘ value)
     let A' := B.2.map (I.logPoint ∘ value)
     let C := I.outer.append (A, A')
     C.1 = x.1.after (x.1.through {A.start}) ∧ C.2 = x.2.after (x.2.through {A'.start}))

theorem aft_thr (X : Curve) (K : Set Sph) : X.after (X.through K) = N10_9Fin.aft (X, X.part 0 (X.firstTime K)) :=
  N10_9Fin.after_eq ⟨X.firstTime K, N4_1.firstTime_mem X K, rfl⟩

theorem lk_ex {B : Curve} (hs : B.Simple) (hp : pole ∉ B.trace) : ∃ β, Lk β B := by
  obtain ⟨γ, -, hγ⟩ := N79_1Cross.arc_of_raw (N79_1Cross.injective_raw_rep hs) fun v hv => hp (by
    rw [← N79_1Cross.range_rep]; exact ⟨v, hv⟩)
  refine ⟨γ, fun t => (hγ t).trans ?_⟩
  rw [N79_1Cross.run_projIcc B t t.2, projIcc_val]

theorem rcv_iff {I : AnnularCut} (h : I.marked) {ζ : PhiC} (hz : Ze I ζ) {β : Pth} {B : Curve} (hB : Lk β B) (he : (β 1).re = I.modulus) (s : Bool) :
    B.finish ∈ I.receive s ↔ ∃ c, Rcv I ζ β s c := by
  have h1 : B.finish = pt (β 1) := (hB 1).symm
  have h2 : B.finish ∈ I.oneEdge := by rw [h1]; exact ⟨_, he, rfl⟩
  refine (and_iff_right h2).trans ?_
  rw [h1]
  exact edge_iff h hz (β 1).im fun a => a - fullTurn * I.outer.offsets s ∈ I.outer.receivers s

theorem crs_iff {I : AnnularCut} (h : I.marked) {L : Lgp} (hL : Rd I L) {ζ : PhiC} (hz : Ze I ζ) (x B : DirectedPair) :
    CrsP I x B ↔ ∃ w : (Pth × Pth) × (ℂ × ℂ), Lk w.1.1 B.1 ∧ Lk w.1.2 B.2 ∧ Crs I x L ζ w.1.1 w.1.2 w.2.1 w.2.2 := by
  have hm := h.2.2.2.1
  have hsp : ∀ s, (if s then I.logPoint (I.force * Complex.I) else I.stub.finish) = sp I L s := by
    intro s; cases s
    · rfl
    · exact (rd_base hL I.force).symm
  have hfr := fr_zero h.1
  constructor
  · rintro ⟨⟨h1, h2, h3⟩, h4, h5, ⟨h6, -⟩, ⟨h7, -⟩, h8, h9⟩
    obtain ⟨β, hβ⟩ := lk_ex (h1.1 false).1 h4
    obtain ⟨β', hβ'⟩ := lk_ex (h1.1 true).1 h5
    have hO := (ord_iff hm hβ hβ').1 h1
    obtain ⟨⟨⟨-, -, a1, a2, -⟩, ⟨-, -, b1, b2, -⟩⟩, -⟩ := id hO
    obtain ⟨c, hc⟩ := (rcv_iff h hz hβ a1 false).1 h2
    obtain ⟨c', hc'⟩ := (rcv_iff h hz hβ' b1 true).1 h3
    refine ⟨((β, β'), (c, c')), hβ, hβ', hO, ⟨hc, hc'⟩, ⟨?_, ?_⟩, ?_, ?_⟩
    · rw [← br_eq hm hL hβ a2, hfr, ← hsp false]; exact h6
    · rw [← br_eq hm hL hβ a2, ← aft_thr]; exact h8
    · rw [← br_eq hm hL hβ' b2, hfr, ← hsp true]; exact h7
    · rw [← br_eq hm hL hβ' b2, ← aft_thr]; exact h9
  · rintro ⟨⟨⟨β, β'⟩, ⟨c, c'⟩⟩, hβ, hβ', hO, ⟨hc, hc'⟩, ⟨h6, h8⟩, h7, h9⟩
    dsimp only at hβ hβ' hO hc hc' h6 h7 h8 h9
    obtain ⟨⟨⟨-, a0, a1, a2, -⟩, ⟨-, b0, b1, b2, -⟩⟩, -⟩ := id hO
    rw [← br_eq hm hL hβ a2, ← aft_thr] at h8
    rw [← br_eq hm hL hβ' b2, ← aft_thr] at h9
    rw [← br_eq hm hL hβ a2, hfr, ← hsp false] at h6
    rw [← br_eq hm hL hβ' b2, hfr, ← hsp true] at h7
    refine ⟨⟨(ord_iff hm hβ hβ').2 hO, (rcv_iff h hz hβ a1 false).2 ⟨c, hc⟩, (rcv_iff h hz hβ' b1 true).2 ⟨c', hc'⟩⟩, hβ.off, hβ'.off,
      ⟨h6, ?_⟩, ⟨h7, ?_⟩, h8, h9⟩
    · exact (hβ 0).symm.trans (congrArg pt a0)
    · exact (hβ' 0).symm.trans (congrArg pt b0)

/-! ### Events -/

variable {Ω : Type} [MeasurableSpace Ω]

theorem lk_meas {β : Ω → Pth} (hβ : Measurable β) {B : Ω → Curve} (hB : Measurable B) : MeasurableSet {ω | Lk (β ω) (B ω)} := by
  have e : {ω | Lk (β ω) (B ω)} = {ω | ∀ t : unitInterval, dist (pt (β ω t)) ((B ω).run t) ≤ 0} := by
    ext ω; exact forall_congr' fun t => dist_le_zero.symm
  rw [e]
  refine all_le (fun ω => ?_) fun t => ?_
  · have h1 := N17_2Window.continuous_run (B ω)
    exact (Piece.GACross.continuous_pt.comp (β ω).continuous).dist (h1.comp continuous_subtype_val)
  · exact (Piece.GACross.continuous_pt.measurable.comp (ev_meas hβ t)).dist (run_meas hB measurable_const)

theorem br_meas {L : Ω → Lgp} (hL : Measurable L) {m : Ω → ℝ} (hm : Measurable m) {β : Ω → Pth} (hβ : Measurable β) :
    Measurable fun ω => Curve.ofRaw (br (L ω) (m ω) (β ω)) := by
  have h : Measurable fun ω => br (L ω) (m ω) (β ω) := by
    refine ContinuousMap.measurable_iff_eval.2 fun u => ?_
    have h1 := ev_meas hβ u
    exact lgp_ev hL ((continuous_projIcc.measurable.comp ((Complex.measurable_re.comp h1).div hm)).prodMk (Complex.measurable_im.comp h1))
  exact CurveBorel.continuous_ofRaw.measurable.comp h

/-- The first time at a point, as one function. -/
def ft (z : Curve × Sph) : ℝ := z.1.firstTime {z.2}

theorem ft_m : Measurable ft := N14_1.measurable_firstTime_point

theorem ft_c {Z : Ω → Curve} {q : Ω → Sph} (hZ : Measurable Z) (hq : Measurable q) : Measurable fun ω => ft (Z ω, q ω) := ft_m.comp (hZ.prodMk hq)

theorem ft_meas {Z : Ω → Curve} {q : Ω → Sph} (hZ : Measurable Z) (hq : Measurable q) : Measurable fun ω => (Z ω).firstTime {q ω} := by
  have h := ft_c hZ hq
  unfold ft at h
  exact h

theorem bt_meas {Z : Ω → Curve} {q r : Ω → Sph} (hZ : Measurable Z) (hq : Measurable q) (hr : Measurable r) :
    Measurable fun ω => (Z ω).between (q ω) (r ω) := by
  unfold Curve.between
  exact CurveMeas.measurable_part.comp (hZ.prodMk ((ft_meas hZ hq).prodMk (ft_meas hZ hr)))

theorem one'_meas {I : Ω → AnnularCut} (hI : Measurable I) {X Y A : Ω → Curve} (hX : Measurable X) (hY : Measurable Y) (hA : Measurable A)
    {p : Ω → Sph} (hp : Measurable p) : MeasurableSet {ω | One' (I ω) (X ω) (Y ω) (p ω) (A ω)} := by
  have h1 : Measurable fun ω => (X ω).part ((X ω).firstTime {p ω}) ((X ω).firstTime {q | fr (I ω) q = 0}) :=
    CurveMeas.measurable_part.comp (hX.prodMk ((ft_meas hX hp).prodMk (front_meas hI hX)))
  have h2 : Measurable fun ω => (A ω).join ((Y ω).between (A ω).finish pole) :=
    CurveMeas.measurable_join.comp (hA.prodMk (bt_meas hY (run_meas hA measurable_const) measurable_const))
  have h3 : Measurable fun ω => N10_9Fin.aft (X ω, (X ω).part 0 ((X ω).firstTime {(A ω).start})) :=
    N10_9Fin.measurable_aft.comp (hX.prodMk (CurveMeas.measurable_part.comp (hX.prodMk (measurable_const.prodMk (ft_meas hX (run_meas hA measurable_const))))))
  exact (measurableSet_eq_fun hA h1).inter (measurableSet_eq_fun h2 h3)

theorem rcv_meas {I : Ω → AnnularCut} (hI : Measurable I) {ζ : Ω → PhiC} (hζ : Measurable ζ) {β : Ω → Pth} (hβ : Measurable β) (s : Bool)
    {c : Ω → ℂ} (hc : Measurable c) : MeasurableSet {ω | Rcv (I ω) (ζ ω) (β ω) s (c ω)} := by
  have hm := Piece.measurable_gs.comp hI
  have ho := Piece.measurable_outer_data.comp (Piece.measurable_outer.comp hI)
  have h1 : Measurable fun ω => ((I ω).modulus : ℂ) + (((β ω) 1).im : ℂ) * Complex.I :=
    (Complex.measurable_ofReal.comp hm).add ((Complex.measurable_ofReal.comp (Complex.measurable_im.comp (ev_meas hβ 1))).mul_const _)
  have hoff : Measurable fun ω => ((I ω).outer.offsets s : ℝ) := by
    have h2 : Measurable fun ω => (I ω).outer.offsets s := (measurable_pi_apply s).comp ho.snd.snd.snd.fst
    exact (measurable_from_top (f := fun n : ℤ => (n : ℝ))).comp h2
  have hr : Measurable fun ω => (I ω).outer.receiverEnds s := (measurable_pi_apply s).comp ho.snd.fst
  have h3 : Measurable fun ω => (c ω).im - fullTurn * ((I ω).outer.offsets s : ℝ) := (Complex.measurable_im.comp hc).sub (hoff.const_mul _)
  exact (Piece.measurableSet_Near hm hζ h1 hc).inter ((measurableSet_lt hr.fst h3).inter (measurableSet_lt h3 hr.snd))

theorem crs_meas {I : Ω → AnnularCut} (hI : Measurable I) {x : Ω → DirectedPair} (hx : Measurable x) {L : Ω → Lgp} (hL : Measurable L)
    {ζ : Ω → PhiC} (hζ : Measurable ζ) {β β' : Ω → Pth} (hβ : Measurable β) (hβ' : Measurable β') {c c' : Ω → ℂ} (hc : Measurable c) (hc' : Measurable c') :
    MeasurableSet {ω | Crs (I ω) (x ω) (L ω) (ζ ω) (β ω) (β' ω) (c ω) (c' ω)} := by
  have hm := Piece.measurable_gs.comp hI
  have h0 : Measurable fun ω => sp (I ω) (L ω) false := run_meas (Piece.measurable_gc.comp hI) measurable_const
  have h1 : Measurable fun ω => sp (I ω) (L ω) true := lgp_ev hL (measurable_const.prodMk (Piece.measurable_force.comp hI))
  exact (ord_meas hI hβ hβ').inter (((rcv_meas hI hζ hβ false hc).inter (rcv_meas hI hζ hβ' true hc')).inter
    ((one'_meas hI hx.fst (Piece.measurable_ga.comp hI) (br_meas hL hm hβ) h0).inter (one'_meas hI hx.snd (Piece.measurable_gb.comp hI) (br_meas hL hm hβ') h1)))

end IGBlueprint.Lib.N78_CcdFin
