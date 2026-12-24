import IGBlueprint.Lib.N78_MhgCod
import IGBlueprint.Lib.N80_5FinJnMkn4
import IGBlueprint.Lib.GaMeasurable79

/-!
# Node 78.1, the graph of the flow law: the coded clauses form a projection of a Borel set

`geoB_meas`, `cvb_meas`, `lws_ana`: events, resp. projections. `main_ana`: the cuts, held lines and laws which have codes with `Geo` and `Lws`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open IGBlueprint.Lib.N79_1FedBev (all_pos)
open IGBlueprint.Lib.N77_1Fin (Ana)
open IGBlueprint.E3 (HeldPath)
open scoped IGBlueprint.Lib.N78_CcdFin
open IGBlueprint.Lib.N78_CcdFin (Lin Fam sd sigma_open Pth Lk Ord ln ln_lin ln_fam lk_meas ev_meas lk_ex ord_iff ord_meas bt_meas)
open IGBlueprint.Lib.N77_3Fin (HP Maps ext ext_cont ext_eq)

namespace IGBlueprint.Lib.N78_Mhg

attribute [-instance] IGBlueprint.curveTopology instEDistOnePoint instWeakPseudoEMetricSpaceOnePoint instWeakEMetricSpaceOnePoint
attribute [local instance] Piece.GACross.sph_borel IGBlueprint.Lib.CurveBorel.sphMetric IGBlueprint.Lib.CurveBorel.sph_secondCountable

variable {Ω : Type} [MeasurableSpace Ω]

/-! ### Words -/

theorem wd_meas (p : PairParameters) (s : Bool) {I : Ω → AnnularCut} (hI : Measurable I) {x : Ω → Sph} (hx : Measurable x) {y : Ω → Side → ℝ} (hy : Measurable y) :
    Measurable fun ω => wd p s (I ω) (x ω) (y ω) := by
  classical
  cases s
  · have hst : Measurable fun ω => (I ω).start false := ipt_meas (Piece.measurable_driver.comp hI)
    have h1 : ∀ (σ : Side) (c : ℝ), Measurable fun ω => ([(y ω σ, c)] : Marks) := fun σ c =>
      N7_3Fin.measurable_cons (l := fun _ => []) measurable_const (((measurable_pi_apply σ).comp hy).prodMk measurable_const)
    have h2 : Measurable fun ω => (⟨[(y ω .left, p.right)], [(y ω .right, p.left)]⟩ : Word) := measurable_comap_iff.2 ((h1 _ _).prodMk (h1 _ _))
    have h3 : Measurable fun ω => if x ω = (I ω).start false then (⟨[(y ω .left, p.right)], [(y ω .right, p.left)]⟩ : Word) else p.swap.word :=
      Measurable.ite (measurableSet_eq_fun hx hst) h2 measurable_const
    have e : (fun ω => wd p false (I ω) (x ω) (y ω)) = fun ω =>
        if x ω = (I ω).start false then (⟨[(y ω .left, p.right)], [(y ω .right, p.left)]⟩ : Word) else p.swap.word := funext fun ω => by
      unfold wd; simp only [Bool.false_eq_true, ite_false]
    rw [e]; exact h3
  · exact measurable_const

/-! ### Geometry -/

theorem chb_m {I : Ω → AnnularCut} (hI : Measurable I) {A : Ω → Curve} (hA : Measurable A) {b : Ω → Bc} (hb : Measurable b) (s : Bool) {f : Ω → Maps} (hf : Measurable f) :
    MeasurableSet {ω | Chb (I ω).modulus (bk s (I ω) (A ω) (b ω).2.1 (b ω).2.2).1 (bk s (I ω) (A ω) (b ω).2.1 (b ω).2.2).2 (g1 s (b ω).1.1) (g2 s (b ω).1.1) (f ω)} := by
  have h := bk_meas s hI hA hb.snd.fst hb.snd.snd
  exact chb_meas (Piece.measurable_gs.comp hI) h.fst h.snd (ln_fam hb.fst.fst _) (ln_fam hb.fst.fst _) hf

theorem ptc_meas (s : Bool) {I : Ω → AnnularCut} (hI : Measurable I) {u v : Ω → ℝ} (hu : Measurable u) (hv : Measurable v) {f : Ω → Maps} (hf : Measurable f)
    {y : Ω → Side → ℝ} (hy : Measurable y) : Measurable fun ω => Ptc s (I ω) (u ω) (v ω) (f ω) (y ω) := by
  have hst : Measurable fun ω => (I ω).start false := ipt_meas (Piece.measurable_driver.comp hI)
  have hn : ∀ σ, Measurable fun ω => nb (u ω) (v ω) σ := fun σ => by cases σ <;> assumption
  exact .imp measurable_const (.imp (measurableSet_setOfPred.1 (measurableSet_eq_fun (at_m hf o0) hst)) (.forall fun σ =>
    measurableSet_setOfPred.1 (measurableSet_eq_fun (real_meas hf ((measurable_pi_apply σ).comp hy)) (ipt_meas (hn σ)))))

theorem bit_meas {k : Ω → ℕ → Kc} (hk : Measurable k) (n : ℕ) : Measurable fun ω => (k ω n).1.1 = true :=
  measurableSet_setOfPred.1 (((measurable_pi_apply n).comp hk).fst.fst (measurableSet_singleton true))

theorem geoB_meas (p : PairParameters) (s : Bool) {I : Ω → AnnularCut} (hI : Measurable I) {A : Ω → Curve} (hA : Measurable A) {b : Ω → Bc} (hb : Measurable b)
    {l : Ω → Lc} (hl : Measurable l) {k : Ω → ℕ → Kc} (hk : Measurable k) : Measurable fun ω => GeoB p s (I ω) (A ω) (b ω) (l ω) (k ω) := by
  have hm : Measurable fun ω => (I ω).modulus := Piece.measurable_gs.comp hI
  have hkn : ∀ n, Measurable fun ω => k ω n := fun n => (measurable_pi_apply n).comp hk
  have hf : ∀ n, Measurable fun ω => (k ω n).1.2 := fun n => (hkn n).fst.snd
  have hf0 : Measurable fun ω => (l ω).1.1 := hl.fst.fst
  have P {S : Set Ω} (h : MeasurableSet S) : Measurable fun ω => ω ∈ S := measurableSet_setOfPred.1 h
  have a1 := P (lk_meas hb.fst.fst hA)
  have a2 := P (bas_meas hI hb.fst.fst hb.snd.fst hb.snd.snd)
  have a3 := fun n => (P (chb_m hI hA hb s (hf n))).and (P (edge_meas hm (at_m (hf n) o1))).not
  have a4 := (P (chb_m hI hA hb s hf0)).and (P (edge_meas hm (at_m hf0 o1)))
  have a5 := P (fre_meas hf0)
  have a6 := fun n m => (P (inH_meas (hf m) (at_m (hf n) oi))).not
  have a7 := fun n => ptc_meas s hI hb.snd.fst hb.snd.snd (hf n) (hkn n).snd.fst
  have a8 := ptc_meas s hI hb.snd.fst hb.snd.snd hf0 hl.fst.snd
  have a9 := P (trc_meas p s hI hb.fst.snd hl.snd.snd hf0 (wd_meas p s hI (at_m hf0 o0) hl.fst.snd) hl.snd.fst)
  exact a1.and ((Measurable.imp measurable_const a2).and ((Measurable.forall fun n => (bit_meas hk n).imp (a3 n)).and (a4.and (a5.and
    ((Measurable.forall fun n => .forall fun m => .imp measurable_const ((bit_meas hk n).imp ((bit_meas hk m).imp (a6 n m)))).and
      ((Measurable.forall fun n => (bit_meas hk n).imp (a7 n)).and (a8.and a9)))))))

theorem cvb_meas (s : Bool) {I : Ω → AnnularCut} (hI : Measurable I) {X Y : Ω → Curve} (hX : Measurable X) (hY : Measurable Y) {β : Ω → Pth} (hβ : Measurable β)
    {f : Ω → Maps} (hf : Measurable f) {k : Ω → ℕ → Kc} (hk : Measurable k) (z : ℂ) {γ : Ω → Pth} (hγ : Measurable γ) :
    Measurable fun ω => Cvb s (I ω) (X ω) (Y ω) (β ω) (f ω) (k ω) z (γ ω) := by
  have hm : Measurable fun ω => (I ω).modulus := Piece.measurable_gs.comp hI
  have P {S : Set Ω} (h : MeasurableSet S) : Measurable fun ω => ω ∈ S := measurableSet_setOfPred.1 h
  have a1 := P (measurableSet_lt (measurable_const (a := (0 : ℝ))) (gp_meas hm hX hY (x := fun _ => pt z) measurable_const))
  have a2 := P (inH_meas hf (x := fun _ => pt z) measurable_const)
  have a3 := fun n => P (inH_meas (((measurable_pi_apply n).comp hk).fst.snd) (x := fun _ => pt z) measurable_const)
  have a4 := P (measurableSet_eq_fun (ev_meas hγ 0) (measurable_const (a := z)))
  have a5 : ∀ {σ : ℝ}, |σ| = 1 → ∀ j, Measurable fun ω => γ ω 1 ∈ sd σ (ln (β ω) j) := fun hσ j =>
    P ((measurable_id.prodMk (ev_meas hγ 1)) ((ln_fam hβ j).side_meas hσ))
  have a6 := P (all_pos (F := fun ω t => gp (I ω).modulus (X ω) (Y ω) (pt (γ ω t))) (fun ω => (gp_cont _ _ _).comp (Piece.GACross.continuous_pt.comp (γ ω).continuous))
    fun t => gp_meas hm hX hY (Piece.GACross.continuous_pt.measurable.comp (ev_meas hγ t)))
  exact (a1.not.or (a2.or (.exists fun n => (bit_meas hk n).and (a3 n)))).or (a4.and (((a5 (by simp) _).and (a5 (by simp) _)).not.and a6))

/-! ### Laws -/

theorem xf_meas {k : Ω → Kc} (hk : Measurable k) {B : Ω → Curve} (hB : Measurable B) : Measurable fun ω => Xf (k ω) (B ω) := by
  refine Measurable.ite (hk.fst.fst (measurableSet_singleton true)) ?_ measurable_const
  exact (bt_meas hB (at_m hk.fst.snd o0) (at_m hk.fst.snd o1)).prodMk (uni_meas.comp (hk.snd.snd.prodMk hB))

/-- The ordered partners, jointly. -/
theorem ord_ana (s : Bool) : Ana fun z : (AnnularCut × Curve) × Curve => 0 < z.1.1.modulus ∧ z.1.1.ordered (if s then (z.1.2, z.2) else (z.2, z.1.2)) := by
  have hP : Measurable fun z : (AnnularCut × Curve) × Curve => (if s then (z.1.2, z.2) else (z.2, z.1.2) : DirectedPair) := by
    cases s
    · exact measurable_snd.prodMk measurable_fst.snd
    · exact measurable_fst.snd.prodMk measurable_snd
  have hm : Measurable fun z : (AnnularCut × Curve) × Curve => z.1.1.modulus := Piece.measurable_gs.comp measurable_fst.fst
  have h1 := measurableSet_setOfPred.1 (measurableSet_lt (measurable_const (a := (0 : ℝ))) hm)
  refine ((Ana.of_meas h1).and (Ana.ex (Z := Pth × Pth) (P := fun z : ((AnnularCut × Curve) × Curve) × (Pth × Pth) =>
    (Lk z.2.1 (if s then (z.1.1.2, z.1.2) else (z.1.2, z.1.1.2) : DirectedPair).1 ∧ Lk z.2.2 (if s then (z.1.1.2, z.1.2) else (z.1.2, z.1.1.2) : DirectedPair).2) ∧ Ord z.1.1.1 z.2.1 z.2.2)
    (.of_meas (measurableSet_setOfPred.1 (((lk_meas measurable_snd.fst (hP.comp measurable_fst).fst).inter
      (lk_meas measurable_snd.snd (hP.comp measurable_fst).snd)).inter
        (ord_meas measurable_fst.fst.fst measurable_snd.fst measurable_snd.snd)))))).congr fun z => ?_
  refine and_congr_right fun hm => ?_
  constructor
  · rintro ⟨⟨β, β'⟩, ⟨h1, h2⟩, h3⟩
    exact (ord_iff hm h1 h2).2 h3
  · intro h
    have hp := Root782.ordered_no_pole _ _ h
    obtain ⟨β, h1⟩ := lk_ex (h.1 false).1 hp.1
    obtain ⟨β', h2⟩ := lk_ex (h.1 true).1 hp.2
    exact ⟨(β, β'), ⟨h1, h2⟩, (ord_iff hm h1 h2).1 h⟩

/-- The parameters: the cut, the held line, the law. -/
abbrev Prm := (AnnularCut × Curve) × ProbabilityMeasure Curve

theorem lwsB_meas {p : PairParameters} (hp : p.good) (s : Bool) : Measurable fun z : Prm × (Lc × (ℕ → Kc)) =>
    (∀ n, (z.2.2 n).1.1 = true → Flw p.q (z.1.2 : Measure Curve) (ext (z.2.2 n).1.2) (wd p s z.1.1.1 ((z.2.2 n).1.2 o0) (z.2.2 n).2.1) fun B => uni ((z.2.2 n).2.2, B)) ∧
      iIndepFun (fun n B => Xf (z.2.2 n) B) (z.1.2 : Measure Curve) ∧ Rst p.q z.1.1.1.modulus (z.1.2 : Measure Curve) z.2.1.1.1 z.2.1.2.1 ∧
      ∀ n m, n ≠ m → (z.2.2 n).1.1 = true → (z.2.2 m).1.1 = true →
        ∀ᵐ B ∂(z.1.2 : Measure Curve), (ch (z.2.2 n).1.2).prior (ch (z.2.2 m).1.2) B ∨ (ch (z.2.2 m).1.2).prior (ch (z.2.2 n).1.2) B := by
  have hq : 0 < p.q := hp.1.1
  have hν : Measurable fun z : Prm × (Lc × (ℕ → Kc)) => (z.1.2 : Measure Curve) := measurable_subtype_coe.comp measurable_fst.snd
  have hν' : ∀ z : Prm × (Lc × (ℕ → Kc)), IsProbabilityMeasure (z.1.2 : Measure Curve) := fun z => inferInstance
  have hI : Measurable fun z : Prm × (Lc × (ℕ → Kc)) => z.1.1.1 := measurable_fst.fst.fst
  have hk : Measurable fun z : Prm × (Lc × (ℕ → Kc)) => z.2.2 := measurable_snd.snd
  have hkn : ∀ n, Measurable fun z : Prm × (Lc × (ℕ → Kc)) => z.2.2 n := fun n => (measurable_pi_apply n).comp hk
  have hl : Measurable fun z : Prm × (Lc × (ℕ → Kc)) => z.2.1 := measurable_snd.fst
  have P {S : Set (Prm × (Lc × (ℕ → Kc)))} (h : MeasurableSet S) : Measurable fun z => z ∈ S := measurableSet_setOfPred.1 h
  have i1 : StandardBorelSpace Curve := N56_3Fin.borel_curve
  have i2 : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have a1 := fun n => P (flw_meas hq hν (hkn n).fst.snd (wd_meas p s hI (at_m (hkn n).fst.snd o0) (hkn n).snd.fst)
    (G := fun y : (Prm × (Lc × (ℕ → Kc))) × Curve => uni ((y.1.2.2 n).2.2, y.2)) (uni_meas.comp (((hkn n).snd.snd.comp measurable_fst).prodMk measurable_snd)))
  have a2 := P (indep_meas hν (g := fun n (y : (Prm × (Lc × (ℕ → Kc))) × Curve) => Xf (y.1.2.2 n) y.2) fun n => xf_meas ((hkn n).comp measurable_fst) measurable_snd)
  have a3 := P (rest_meas hq (Piece.measurable_gs.comp hI) hν hl.fst.fst hl.snd.fst)
  have a4 := fun n m => P (before_meas hν (hkn n).fst.snd (hkn m).fst.snd)
  exact (Measurable.forall fun n => (bit_meas hk n).imp (a1 n)).and (a2.and (a3.and
    (.forall fun n => .forall fun m => .imp measurable_const ((bit_meas hk n).imp ((bit_meas hk m).imp (a4 n m))))))

theorem held_ana (s : Bool) : Ana fun z : AnnularCut × Curve => 0 < z.1.modulus ∧ HeldPath z.1 z.2 s := by
  have i1 : StandardBorelSpace Curve := N56_3Fin.borel_curve
  exact (ord_ana s).ex.congr fun z => ⟨fun ⟨B, h, h'⟩ => ⟨h, B, h'⟩, fun ⟨h, B, h'⟩ => ⟨B, h, h'⟩⟩

/-- **The coded clauses form a projection of a Borel set.** -/
theorem main_ana {p : PairParameters} (hp : p.good) (s : Bool) : Ana fun z : Prm => (z.1.1.marked ∧ HeldPath z.1.1 z.1.2 s) ∧
    ∃ c : Bc × (Lc × (ℕ → Kc)), Geo p s z.1.1 z.1.2 c.1 c.2.1 c.2.2 ∧ Lws p s z.1.1 z.1.2 (z.2 : Measure Curve) c.2.1 c.2.2 := by
  have i1 : StandardBorelSpace Curve := N56_3Fin.borel_curve
  have i2 : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have i3 : StandardBorelSpace AnnularCut := inferInstance
  have i4 : CompleteSpace Sph := complete_of_compact
  have i5 : StandardBorelSpace Maps := inferInstance
  have i6 : StandardBorelSpace Pth := inferInstance
  have j1 : StandardBorelSpace Edg := edg_std
  have j2 : StandardBorelSpace (Side → ℝ) := by
    have : Countable Side := Function.Injective.countable (β := Bool) (f := fun s => match s with | .left => false | .right => true)
      fun a b h => by cases a <;> cases b <;> simp_all
    infer_instance
  have j3 : StandardBorelSpace Cde := inferInstance
  have j4 : StandardBorelSpace Bc := inferInstance
  have j5 : StandardBorelSpace Lc := inferInstance
  have j6 : StandardBorelSpace Kc := inferInstance
  have j7 : StandardBorelSpace (ℕ → Kc) := inferInstance
  have hM : Ana fun I : AnnularCut => I.marked := N78_CcdFin.marked_ana IGBlueprint.Piece.rayAnalytic
  have h1 : Ana fun z : Prm × (Bc × (Lc × (ℕ → Kc))) => z.1.1.1.marked ∧ Rdg z.1.1.1 z.2.1.1.2 :=
    (rdg_ana hM).comp (f := fun z : Prm × (Bc × (Lc × (ℕ → Kc))) => (z.1.1.1, z.2.1.1.2)) (by fun_prop)
  have h2 : Ana fun z : Prm × (Bc × (Lc × (ℕ → Kc))) => 0 < z.1.1.1.modulus ∧ HeldPath z.1.1.1 z.1.1.2 s := (held_ana s).comp (f := fun z : Prm × (Bc × (Lc × (ℕ → Kc))) => z.1.1) (by fun_prop)
  have h3 : Ana fun z : Prm × (Bc × (Lc × (ℕ → Kc))) => GeoB p s z.1.1.1 z.1.1.2 z.2.1 z.2.2.1 z.2.2.2 :=
    .of_meas (geoB_meas p s (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop))
  have h4 : Ana fun z : Prm × (Bc × (Lc × (ℕ → Kc))) => CovB s z.1.1.1 z.1.1.2 z.2.1 z.2.2.1 z.2.2.2 := by
    refine Ana.forall fun i => Ana.ex (P := fun y : (Prm × (Bc × (Lc × (ℕ → Kc)))) × Pth => Cvb s y.1.1.1.1 (bk s y.1.1.1.1 y.1.1.1.2 y.1.2.1.2.1 y.1.2.1.2.2).1
      (bk s y.1.1.1.1 y.1.1.1.2 y.1.2.1.2.1 y.1.2.1.2.2).2 y.1.2.1.1.1 y.1.2.2.1.1.1 y.1.2.2.2 (qd i) y.2) (.of_meas ?_)
    have h := bk_meas s (I := fun y : (Prm × (Bc × (Lc × (ℕ → Kc)))) × Pth => y.1.1.1.1) (by fun_prop) (A := fun y => y.1.1.1.2) (by fun_prop)
      (u := fun y => y.1.2.1.2.1) (by fun_prop) (v := fun y => y.1.2.1.2.2) (by fun_prop)
    exact cvb_meas s (by fun_prop) h.fst h.snd (by fun_prop) (by fun_prop) (by fun_prop) _ measurable_snd
  have h5 := (Ana.of_meas (lwsB_meas hp s)).comp (f := fun z : Prm × (Bc × (Lc × (ℕ → Kc))) => (z.1, z.2.2)) (by fun_prop)
  have h6 : Ana fun z : Prm × (Bc × (Lc × (ℕ → Kc))) => ∀ᵐ B ∂(z.1.2 : Measure Curve), 0 < z.1.1.1.modulus ∧ z.1.1.1.ordered (if s then (z.1.1.2, B) else (B, z.1.1.2)) :=
    (N78_Mhg.Ana.ae (ord_ana s)).comp (f := fun z : Prm × (Bc × (Lc × (ℕ → Kc))) => z.1) measurable_fst
  refine ((h1.and h2).and ((h3.and h4).and (h5.and h6))).ex.congr fun z => ?_
  constructor
  · rintro ⟨⟨b, l, k⟩, ⟨⟨a1, a2⟩, -, a3⟩, ⟨a4, a5⟩, ⟨a6, a7, a8, a9⟩, a10⟩
    exact ⟨⟨a1, a3⟩, (b, l, k), (geoB_iff a1 a3).2 ⟨a2, a4, a5⟩, a6, a7, a8, a9, a10.mono fun B h => h.2⟩
  · rintro ⟨⟨a1, a3⟩, ⟨b, l, k⟩, h, ⟨a6, a7, a8, a9, a10⟩⟩
    obtain ⟨a2, a4, a5⟩ := (geoB_iff a1 a3).1 h
    have hm := a1.2.2.2.1
    exact ⟨(b, l, k), ⟨⟨a1, a2⟩, hm, a3⟩, ⟨a4, a5⟩, ⟨a6, a7, a8, a9⟩, a10.mono fun B h => ⟨hm, h⟩⟩

end IGBlueprint.Lib.N78_Mhg
