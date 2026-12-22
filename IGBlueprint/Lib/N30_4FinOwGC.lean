import IGBlueprint.Lib.N30_4FinOwGB
import IGBlueprint.Lib.N24_1FinPlane
import IGBlueprint.Lib.N40_2CorWord
import IGBlueprint.Lib.N30_4FinCap

/-!
# Node 30.4, `PlaneCont`: one radius and one record

`fibre`: for the conditional law at one record, node 24.1 and the version of the cap graphs give the graph property modulo the
period. `rq_iff`: for a regular ray this is the property `Cg` of `N30_4FinOwGA.lean`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N30_4FinOwG
open IGBlueprint IGBlueprint.Lib N22_1Fin N30_4Fin N30_4FinSMe PlaneTurn RMk
open IGBlueprint.Lib.N24_1Fin (ChartOK chartOK_of quotient_reduce k0 geo_of_valid measurable_anchored Surv)

/-- The graph property for the recharted field. -/
def Oq (p : Seed) (w v : ℝ) (z : ℂ) (R x : ℝ) (K : ModField punctured p.r) (r : Radial) : Prop :=
  ∀ a : Fld (hCap (2*R)), reduceField p.r a = (before w v p.ρ z R x).quotient p K → (before w v p.ρ z R x).reads p.q a →
    (before w v p.ρ z R x).cut r = capGraph p.q ((before w v p.ρ z R x).word, R, ⟨hCap (2*R), a⟩)

/-- The word of a legal opening with one mark is legal. -/
theorem op_legal {p : Seed} (hp : p.good) {w v : ℝ} {z : ℂ} {R x : ℝ} (hv : (before w v p.ρ z R x).valid) :
    (before w v p.ρ z R x).word.legal := by
  have g := geo_of_valid hv
  have hs : ∀ (P : Fin 1 → Prop) [DecidablePred P], -2 < ∑ i : Fin 1,
      (if P i then (CircleWord.reciprocal w v p.ρ).ρ i else 0) := by
    intro P _
    rw [Fin.sum_univ_one]
    split_ifs
    · exact hp.2
    · norm_num
  refine ⟨N24_1Fin.word_ordered _ g.z_pos g.marks g.ordered, fun s r _ => ?_⟩
  cases s
  · obtain ⟨n, -, hn⟩ := N40_2Cor.cum_left_open g r
    rw [hn]; exact hs fun i => n ≤ i.val
  · obtain ⟨n, -, hn⟩ := N40_2Cor.cum_right_open g r
    rw [hn]; exact hs fun i => i.val < n

/-- The cut is measurable under the law of a surviving disk pair. -/
theorem cut_aem {p : Seed} (hq : 0 < p.q) {o : Opening} (hv : o.valid) {J : Measure DiskPair}
    (hS : Surv (geo_of_valid hv) p.q p.b p.C J) :
    AEMeasurable (fun y : Radial × ModField punctured p.r => o.cut y.1) (J.map (diskReduction p.r)) := by
  obtain ⟨A⟩ := N24_1Fin.exists_gset (N24_1Fin.ae_gd hq hv (geo_of_valid hv) hS)
  obtain ⟨c, hcm, hc'⟩ := N24_1Fin.exists_cutM A (geo_of_valid hv)
  refine ⟨fun y => c y.1, hcm.comp measurable_fst, ?_⟩
  have h2 : ∀ᵐ y ∂J.map (diskReduction p.r), y.1 ∈ A.G :=
    (ae_map_iff (N24_1Fin.measurable_reduction p.r).aemeasurable (measurable_fst A.meas)).2 A.ae
  filter_upwards [h2] with y hy using (hc' _ hy).symm

/-- **One record.** -/
theorem fibre {p : Seed} (hG : CapVersion p.q (capGraph p.q)) (hp : p.good) (hq : 0 < p.q) {w v : ℝ} {z : ℂ} {R x : ℝ}
    (hv : (before w v p.ρ z R x).valid) {J : Measure (Radial × ModField punctured p.r)}
    (hcut : AEMeasurable (fun y : Radial × ModField punctured p.r => (before w v p.ρ z R x).cut y.1) J)
    (hJ : (before w v p.ρ z R x).planeGraph p J) : ∀ᵐ y ∂J, Oq p w v z R x y.2 y.1 := by
  set o := before w v p.ρ z R x with ho
  obtain ⟨-, h1, ⟨⟨h2, h3⟩, -⟩⟩ := hJ
  have hR : 0 < R := hv.2.1
  have hl : o.word.legal := op_legal hp hv
  have hP := N4_1.isProbabilityMeasure_paired hq hl.1
  have hrm : Measurable (restrictField (hCap (2 * o.R)) : HField → Fld (hCap (2 * o.R))) :=
    N2_3R.measurable_restrictField (N24_1Fin.hCap_le_hWin _)
  have hTm : Measurable fun x : Curve × HField => (x.1.through (outerCircle o.R), restrictField (hCap (2 * o.R)) x.2) :=
    ((N37_3.measurable_through (N24_1Fin.isClosed_outer o.R)).comp measurable_fst).prodMk (hrm.comp measurable_snd)
  have hΦ : AEMeasurable (fun x : Radial × ModField punctured p.r => (o.cut x.1, o.anchored p x.2)) J :=
    hcut.prodMk ((measurable_anchored (chartOK_of p hv rfl) (N21_2.seed_r_pos hp)).comp measurable_snd).aemeasurable
  have hm : MeasurableSet {y : Curve × Fld (hCap (2 * o.R)) | capGraph p.q (o.word, o.R, ⟨hCap (2 * o.R), y.2⟩) = y.1} :=
    measurableSet_eq_fun (hG.1.comp (measurable_const.prodMk (measurable_const.prodMk
      ((N5_3Fin.measurable_mkPatch (hCap (2 * o.R))).comp measurable_snd)))) measurable_fst
  have h4 : ∀ᵐ y ∂o.reference p.q, capGraph p.q (o.word, o.R, ⟨hCap (2 * o.R), y.2⟩) = y.1 :=
    (ae_map_iff hTm.aemeasurable hm).2 (hG.2 o.word hl o.R hR)
  filter_upwards [h1, ae_of_ae_map hΦ (h2.ae_le h4)] with y ⟨_, k, hk, hku⟩ h6 a ha har
  have h7 : o.anchored p y.2 = a :=
    (hku _ (Classical.epsilon_spec (p := fun k => reduceField p.r k = o.quotient p y.2 ∧ o.reads p.q k) ⟨k, hk⟩)).trans
      (hku _ ⟨ha, har⟩).symm
  rw [← h7]
  exact h6.symm

/-! ### The record and the ray -/

/-- The graph property read from the word at the tip. -/
def Rq (p : Seed) (R : ℝ) (a : CircleWord) (y : Radial × ModField punctured p.r) : Prop :=
  Fr a.w (headV a) p.ρ R →
    Oq p a.w (headV a) (Zz a.w (headV a)) R (Xx a.w (headV a) p.ρ R) y.2 y.1

theorem lo_cis {w v w' v' ρ : ℝ} (hw : cis w = cis w') (hv : cis v = cis v') : Lo w v ρ = Lo w' v' ρ := by
  have hz : Zz w v = Zz w' v' := by unfold Zz; rw [hw, hv]
  show (((cis v) * star (Zz w v) - (cis w * star (Zz w v) / Zz w v) * Zz w v) / (cis v - cis w * star (Zz w v) / Zz w v)).re =
    (((cis v') * star (Zz w' v') - (cis w' * star (Zz w' v') / Zz w' v') * Zz w' v') /
      (cis v' - cis w' * star (Zz w' v') / Zz w' v')).re
  rw [hz, hw, hv]

theorem fr_cis {w v w' v' ρ R : ℝ} (hw : cis w = cis w') (hv : cis v = cis v') : Fr w v ρ R ↔ Fr w' v' ρ R := by
  unfold Fr; rw [lo_cis hw hv]

variable {p : Seed} {e : PlaneRay} {s R : ℝ}

theorem cis_turn (e : PlaneRay) (s : ℝ) (n : ℤ) :
    cis (-(e.addIndex n).U s) = cis (-e.U s) ∧ cis (-(e.addIndex n).V s) = cis (-e.V s) := by
  have h1 : ∀ x : ℝ, cis (x - n * fullTurn) = cis x := fun x => by
    unfold cis fullTurn
    rw [show (((x - n * (2 * π) : ℝ)) : ℂ) * Complex.I = (x : ℂ) * Complex.I - n * (2 * π * Complex.I) by push_cast; ring]
    exact Complex.exp_periodic.sub_int_mul_eq n
  constructor
  · rw [← h1 (-e.U s)]; congr 1
    show -(e.U s + (n : ℝ) * fullTurn) = _
    ring
  · rw [← h1 (-e.V s)]; congr 1
    show -(e.U s + (n : ℝ) * fullTurn + e.X s) = -(e.U s + e.X s) - _
    ring

theorem maps_top : Maps p ⊤ 0 R e s := fun _ _ => mem_univ _

/-- The graph property does not depend on full turns. -/
theorem cg_turn (hp : p.good) (hr : Rr e s) (hR : 0 < R) (hR' : 8 * R < 1) (hF : Fr (-e.U s) (-e.V s) p.ρ R)
    (n : ℤ) (k : PlaneField) : Cg p (e.addIndex n) k s R ↔ Cg p e k s R := by
  have key : ∀ i : ℤ, Cg p (e.addIndex (i + 1)) k s R ↔ Cg p (e.addIndex i) k s R := fun i => by
    have hr' := rr_turn hr i
    have hv := valid_far hp hr'.X_mem hR hR' ((fr_cis (cis_turn e s i).1 (cis_turn e s i).2).2 hF)
    have := cg_turn_one hr' hv.1 maps_top k
    rwa [N25_1Fin.addIndex_addIndex] at this
  induction n using Int.induction_on with
  | zero => rw [N26_1Fin.addIndex_zero]
  | succ i ih => exact (key _).trans ih
  | pred i ih => exact ((key _).symm.trans (by rw [sub_add_cancel])).trans ih

/-- The field in the cap is the chart of the recharted field. -/
theorem quotient_rechart (hr : Rr e s) (hv : (e.tipChart p s R).valid) (hr0 : 0 < p.r) (g : WPField p.r) :
    (e.tipChart p s R).quotient p (e.rechart p s g) = reduceField p.r (e.capField p s R 0 0 g.rep) := by
  have hR : 0 < R := hv.2.1
  have hc : ChartOK (e.tipChart p s R) p := chartOK_of p hv rfl
  have hf := hr.tip.1
  rw [N21_2Fin.rechart_eq, quotient_reduce hc hr0]
  have hF := N21_3.isConformalBijection_chart hf
  have hD : (N21_3.puncDisc : Set ℂ) = points punctured := points_punctured.symm
  have h1 := N4_6FieldCompose.pullAdd_comp (U := ⊤) (V := punctured) (W := hCap (2 * R)) (f := localCoord (e.inv s))
    (a := fun u => -e.chartTerm p s (localCoord (e.inv s) u)) (by rw [← hD]; exact hF.1) (by rw [← hD]; exact hF.2.injOn)
    (fun _ _ => mem_univ _) (by rw [← hD]; exact (continuousOn_chart p hf).2.neg) hc.diff hc.inj hc.maps hc.corr g.rep
  refine congrArg (reduceField p.r) (h1.trans ?_)
  unfold PlaneRay.capField
  refine congrArg₂ (fun f g' => pullAdd (hCap (2 * R)) f g' g.rep) ?_ ?_
  · funext u; exact (add_zero _).symm
  · funext u
    show -e.chartTerm p s (localCoord (e.inv s) ((e.tipChart p s R).f u)) + (e.tipChart p s R).correction p.q p.b u =
      0 * p.σ + (e.tipChart p s R).correction p.q p.b u - e.chartTerm p s (e.capMap p s R u)
    rw [zero_mul, zero_add, sub_eq_neg_add]; rfl

/-- **The graph property of the record and of the ray.** -/
theorem rq_iff (hp : p.good) (hr0 : 0 < p.r) (hr : Rr e s) (hR : 0 < R) (hR' : 8 * R < 1) (g : WPField p.r) :
    Rq p R (e.initial p.ρ s) (e.inward s, e.rechart p s g) ↔ (Fr (-e.U s) (-e.V s) p.ρ R → Cg p e g.rep s R) := by
  set n : ℤ := -turn (e.U s) with hn
  set e' := e.addIndex n with he'
  have hU : e.w s = -e'.U s := by
    show -fracTurn (e.U s) = -(e.U s + (n : ℝ) * fullTurn)
    have h1 := turn_spec (e.U s)
    rw [hn]; push_cast; linarith
  have hV : e.v s = -e'.V s := by
    show e.w s - e.X s = -(e'.U s + e.X s)
    rw [hU]; ring
  have hcis := cis_turn e s n
  have hr' : Rr e' s := rr_turn hr n
  show (Fr (e.w s) (e.v s) p.ρ R → Oq p (e.w s) (e.v s) (Zz (e.w s) (e.v s)) R (Xx (e.w s) (e.v s) p.ρ R)
    (e.rechart p s g) (e.inward s)) ↔ _
  rw [hU, hV, fr_cis hcis.1 hcis.2]
  refine imp_congr_right fun hF => ?_
  rw [← cg_turn hp hr hR hR' hF n, ← tz_Zz, ← tx_Xx]
  have hv := (valid_far hp hr'.X_mem hR hR' ((fr_cis hcis.1 hcis.2).2 hF)).1
  have h2 : (before (-e'.U s) (-e'.V s) p.ρ (tz e' s) R (tx e' p s R)).quotient p (e.rechart p s g) =
      reduceField p.r (e'.capField p s R 0 0 g.rep) := quotient_rechart hr' hv hr0 g
  unfold Oq Cg Op
  rw [h2, N26_1Fin.inward_addIndex]

end IGBlueprint.Lib.N30_4FinOwG
