import IGBlueprint.Lib.N30_4FinOwGC
import IGBlueprint.Lib.N30_4FinCurDec
import IGBlueprint.Lib.N30_2FinA1

/-!
# Node 30.4, `OwnGraph`: the plane law statement `PlaneCont`

`ae_of_fibres`: a property which holds almost surely under almost every conditional law holds almost surely, if it is measurable on
the probability space and the law of the pair is almost standard. `planeCont`: by node 24.1 every conditional law at a record stop
has the graph property modulo the period, hence so has the ray and its field.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N30_4FinOwG
open IGBlueprint IGBlueprint.Lib N22_1Fin N30_4Fin N30_4FinSMe PlaneTurn RMk
open IGBlueprint.Lib.N30_2FinA1 (StdOn)
open IGBlueprint.Lib.N21_1Pair (RadialCode encodeRadial decodeRadial measurable_encodeRadial measurable_decodeRadial decodeRadial_encode)

/-! ### From the conditional laws to the joint law -/

theorem ae_of_fibres {Ω X Y Z : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [Nonempty Y] {P : Measure Ω} [IsFiniteMeasure P] (hP : StdAe P) {F : Ω → X} {G : Ω → Y} {K : X → Measure Y}
    (hG : Given P F G K) {g : X → Z} (hg : Measurable g) (hS : StdAe (P.map fun x => (g (F x), G x)))
    {Q : Z → Y → Prop} (hQ : NullMeasurableSet {x | Q (g (F x)) (G x)} P)
    (h : ∀ᵐ z ∂P.map F, ∀ᵐ y ∂K z, Q (g z) y) : ∀ᵐ x ∂P, Q (g (F x)) (G x) := by
  set f : Ω → Z × Y := fun x => (g (F x), G x) with hf
  have hfm : AEMeasurable f P := (hg.comp_aemeasurable hG.1).prodMk hG.2.1
  obtain ⟨A, hAs, hA, hAe⟩ := hQ.compl.exists_measurable_subset_ae_eq
  have hle : P.restrict A ≤ P := Measure.restrict_le_self
  have hac : P.restrict A ≪ P := Measure.absolutelyContinuous_of_le hle
  have h1 : ∀ᵐ x ∂P.restrict A, ¬ Q (f x).1 (f x).2 :=
    (ae_restrict_mem hA).mono fun x hx => hAs hx
  have hP' : StdAe (P.restrict A) := by
    obtain ⟨S, i, j, c, d, hc, hd, h⟩ := hP
    exact ⟨S, i, j, c, d, hc, hd, hac.ae_le h⟩
  have hfm' : AEMeasurable f (P.restrict A) := hfm.mono_ac hac
  have hS' : StdAe ((P.restrict A).map f) := by
    obtain ⟨S, i, j, c, d, hc, hd, h⟩ := hS
    refine ⟨S, i, j, c, d, hc, hd, (Measure.absolutelyContinuous_of_le ?_).ae_le h⟩
    exact Measure.map_mono_of_aemeasurable hle hfm
  have h2 : ∀ᵐ y ∂(P.restrict A).map f, ¬ Q y.1 y.2 := by
    have e : (P.restrict A).map f = (P.restrict A).map (hfm'.mk f) := Measure.map_congr hfm'.ae_eq_mk
    rw [e] at hS' ⊢
    refine ae_map_of_ae' hfm'.measurable_mk hP' hS' (p := fun y => ¬ Q y.1 y.2) ?_
    filter_upwards [h1, hfm'.ae_eq_mk] with x a b
    rwa [← b]
  set M : Set (Z × Y) := toMeasurable ((P.restrict A).map f) {y | Q y.1 y.2} with hM
  have hMm : MeasurableSet M := measurableSet_toMeasurable _ _
  have hM0 : (P.restrict A).map f M = 0 := by
    rw [hM, measure_toMeasurable]
    have h3 := ae_iff.1 h2
    simpa only [not_not] using h3
  have h3 : ∀ᵐ x ∂P, f x ∈ M := by
    have h4 : MeasurableSet {q : X × Y | (g q.1, q.2) ∈ M} := (hg.prodMap measurable_id) hMm
    refine N1_1.ae_of_given hG (E := {q : X × Y | (g q.1, q.2) ∈ M}) h4 ?_
    filter_upwards [h] with z hz
    filter_upwards [hz] with y hy
    exact subset_toMeasurable _ _ hy
  have h4 : ∀ᵐ x ∂P.restrict A, f x ∉ M := by
    rw [Measure.map_apply_of_aemeasurable hfm' hMm] at hM0
    exact measure_eq_zero_iff_ae_notMem.1 hM0
  have h5 : ∀ᵐ x ∂P, x ∉ A := by
    rw [ae_restrict_iff' hA] at h4
    filter_upwards [h3, h4] with x a b hx using b hx a
  filter_upwards [h5, hAe.mem_iff] with x a b
  by_contra hc
  exact a (b.2 hc)

/-! ### Codes of the conditional pair -/

theorem std_word (ρ : ℝ) : StdOn (N20_0.reciprocalSet ρ) := by
  refine StdOn.of_code (B := ℝ × ℝ) StdOn.univ (f := fun a => (a.w, headV a)) (g := fun x => CircleWord.reciprocal x.1 x.2 ρ)
    (measurable_cw.prodMk measurable_headV) (N20_0.measurable_reciprocalWord ρ) (fun _ _ => trivial) fun a ha => ?_
  exact (N20_0.eq_reciprocal_of_mem ha).symm

theorem std_radial : StdOn N21_3.Cset :=
  ⟨RadialCode, inferInstance, inferInstance, encodeRadial, decodeRadial, measurable_encodeRadial,
    measurable_decodeRadial, fun _ hr => decodeRadial_encode hr⟩

theorem std_mod {V : Window} (hV : (points V).Nonempty) {r : ℝ} (hr : 0 < r) : StdOn (univ : Set (ModField V r)) := by
  have : Fact (points V).Nonempty := ⟨hV⟩
  refine StdOn.of_code (N30_2FinA1.std_field V) (f := fun x => x.rep) (g := reduceField r) (N21_2Fin.measurable_rep hr)
    (N21_2Fin.measurable_reduce r) (fun _ _ => trivial) fun x _ => ?_
  exact (N25_2Pin.rep_spec hV hr x).1

/-! ### Regular rays -/

theorem rr_of {e : PlaneRay} (h : e.admissible) (s : ℝ) : Rr e s := by
  have hg : e.generated := fun T => (h.2 T).1
  obtain ⟨hX, htip, -, -⟩ := (hg s).2.2.2 s le_rfl
  refine ⟨N21_3Fin.admissible_cont h, (hg s).1, hX, htip, ?_, fun t _ => ?_⟩
  · intro t _
    have h1 := ((hg (s + t + 1)).2.2.2 s (by linarith [t.coe_nonneg])).2.2.1
    refine (h1.continuousAt ?_).continuousWithinAt
    have h2 : IsOpen {r : ℝ≥0 | s + (r : ℝ) < s + t + 1} :=
      isOpen_lt (continuous_const.add NNReal.continuous_coe) continuous_const
    exact Filter.mem_of_superset (h2.mem_nhds (show s + (t : ℝ) < s + t + 1 by linarith)) fun r (hr : s + (r : ℝ) < s + t + 1) => (show s + (r : ℝ) ≤ s + t + 1 from hr.le)
  · exact (((hg (s + t)).2.2.2 s (by linarith [t.coe_nonneg])).2.2.2 t le_rfl).1

theorem inward_cset {e : PlaneRay} {s : ℝ} (h : Rr e s) : e.inward s ∈ N21_3.Cset := by
  have hW : Continuous (e.inward s).W :=
    continuous_const.sub ((h.cont.1.1.comp (continuous_const.add NNReal.continuous_coe)).sub continuous_const)
  refine ⟨hW, fun i => ?_⟩
  by_cases hi : i = 0
  · have h1 : (e.inward s).V i = fun t => (e.inward s).W t - e.X (s + t) := by
      funext t; exact ite_eq_left hi
    rw [h1]
    exact hW.sub (h.cont.2.comp (continuous_const.add NNReal.continuous_coe))
  · have h1 : (e.inward s).V i = fun _ => 0 := by funext t; exact ite_eq_right hi
    rw [h1]; exact continuous_const

theorem measurable_cis' : Measurable cis := by
  have : Continuous cis := by unfold cis; fun_prop
  exact this.measurable

theorem measurable_lo (ρ : ℝ) : Measurable fun x : ℝ × ℝ => Lo x.1 x.2 ρ := by
  have hw : Measurable fun x : ℝ × ℝ => cis x.1 := measurable_cis'.comp measurable_fst
  have hv : Measurable fun x : ℝ × ℝ => cis x.2 := measurable_cis'.comp measurable_snd
  have hz : Measurable fun x : ℝ × ℝ => Zz x.1 x.2 :=
    Measurable.ite (measurableSet_le measurable_const (hv.add hw).norm) measurable_const measurable_const
  have hs : Measurable fun x : ℝ × ℝ => star (Zz x.1 x.2) := continuous_star.measurable.comp hz
  have hP : Measurable fun x : ℝ × ℝ => cis x.1 * star (Zz x.1 x.2) / Zz x.1 x.2 := (hw.mul hs).div hz
  exact Complex.measurable_re.comp (((hv.mul hs).sub (hP.mul hz)).div (hv.sub hP))

theorem measurableSet_fr (ρ R : ℝ) : MeasurableSet {x : ℝ × ℝ | Fr x.1 x.2 ρ R} :=
  (measurableSet_eq_fun (measurable_lo ρ) measurable_const).union
    (measurableSet_le measurable_const (continuous_abs.measurable.comp (measurable_lo ρ)))

/-- **`PlaneCont`.** -/
theorem planeCont (p : Seed) : PlaneCont p := by
  intro hG hp _ τ hτ
  have hq : 0 < p.q := hp.1
  have hr0 : 0 < p.r := N21_2.seed_r_pos hp
  obtain ⟨hcp, hpre, -, L, hL, hGiv⟩ := N24_1Fin.isEntrance_entrance hp hq
  have hprob : IsProbabilityMeasure (entrance p) := hpre.1
  have hK := hGiv τ (by rw [hcp.1]; exact hτ)
  have hadm : ∀ᵐ x ∂entrance p, x.1.admissible := hpre.2.2.1
  have hgood : ∀ᵐ x ∂entrance p, x.1 ∈ Good := hadm.mono fun x hx =>
    have h := N21_3Fin.admissible_cont hx
    ⟨h.1.1, h.1.2, h.2⟩
  have hStd : StdAe (entrance p) := stdAe_plane hp hgood
  have hrec : ∀ᵐ x ∂entrance p, x.1.record p.ρ (τ x.1) ∈ N20_0.legalPlaneRecord p.ρ :=
    hadm.mono fun x hx => N20_0.record_legalPlaneRecord (fun T => (hx.2 T).1) _ _
  have hτm : AEMeasurable (fun x : PlanePair p => τ x.1) (entrance p) := by
    have h1 := hτ.1
    rw [← hcp.1] at h1
    exact h1.comp_aemeasurable measurable_fst.aemeasurable
  -- the angles at the stop
  have hang : AEMeasurable (fun x : PlanePair p => (-x.1.U (τ x.1), -x.1.V (τ x.1))) (entrance p) := by
    have hm := N20_0.measurable_planeEval (R := fun x : PlanePair p => N20_0.planeContinuous x.1)
      (N20_0.measurable_planeContinuous.comp measurable_fst)
      (fun x => by
        unfold N20_0.planeContinuous
        split_ifs with h
        · exact h
        · exact ⟨⟨continuous_const, continuous_const⟩, continuous_const⟩) hτm.measurable_mk
    refine ⟨_, hm.1.neg.prodMk (hm.1.add hm.2.1).neg, ?_⟩
    filter_upwards [hadm, hτm.ae_eq_mk] with x h1 h2
    have h3 : N20_0.planeContinuous x.1 = x.1 := ite_eq_left (N21_3Fin.admissible_cont h1)
    simp only [Pi.neg_apply, Pi.add_apply, h3, ← h2]
    rfl
  have hrep : AEMeasurable (fun x : PlanePair p => (x.1, x.2.rep, τ x.1)) (entrance p) :=
    measurable_fst.aemeasurable.prodMk (((N21_2Fin.measurable_rep hr0).comp measurable_snd).aemeasurable.prodMk hτm)
  -- one radius
  have key : ∀ j : ℕ, 8 * rad j < 1 → ∀ᵐ x ∂entrance p,
      Fr (-x.1.U (τ x.1)) (-x.1.V (τ x.1)) p.ρ (rad j) → Cg p x.1 x.2.rep (τ x.1) (rad j) := fun j hj => by
    have hR := rad_pos j
    have hne : Nonempty (Radial × ModField punctured p.r) := ⟨default, reduceField p.r 0⟩
    obtain ⟨S, hS, hSe⟩ := exists_cg (p := p) hG.1 ⊤ hR hj
    have hiff : ∀ᵐ x ∂entrance p, Rq p (rad j) (x.1.record p.ρ (τ x.1)).2.2 (x.1.inward (τ x.1), x.1.rechart p (τ x.1) x.2) ↔
        (Fr (-x.1.U (τ x.1)) (-x.1.V (τ x.1)) p.ρ (rad j) → Cg p x.1 x.2.rep (τ x.1) (rad j)) := by
      filter_upwards [hadm] with x hx
      exact rq_iff hp hr0 (rr_of hx _) hR hj x.2
    have hfib := ae_of_fibres (Q := Rq p (rad j)) hStd hK (g := fun z : N20_0.PlaneRecord => z.2.2)
      (measurable_snd.comp measurable_snd) ?_ ?_ ?_
    · filter_upwards [hfib, hiff] with x h1 h2 using h2.1 h1
    · refine ((std_word p.ρ).prod (std_radial.prod (std_mod N24_1Fin.punctured_nonempty hr0))).stdAe ?_
      refine (ae_map_iff (((measurable_snd.comp measurable_snd).comp_aemeasurable hK.1).prodMk hK.2.1)
        ((N20_0.measurableSet_reciprocalSet p.ρ).prod (N21_3.measurableSet_Cset.prod MeasurableSet.univ))).2 ?_
      filter_upwards [hrec, hadm] with x h1 h2
      exact ⟨h1.1, inward_cset (rr_of h2 _), trivial⟩
    · have h1 : NullMeasurableSet {x : PlanePair p | Fr (-x.1.U (τ x.1)) (-x.1.V (τ x.1)) p.ρ (rad j) →
          (x.1, x.2.rep, τ x.1) ∈ S} (entrance p) :=
        ((hang.nullMeasurable (measurableSet_fr p.ρ (rad j))).compl.union (hrep.nullMeasurable hS)).congr
          (Eventually.of_forall fun x => propext imp_iff_not_or.symm)
      refine h1.congr ?_
      filter_upwards [hiff, hadm] with x h2 h3
      refine propext (Iff.trans ?_ h2.symm)
      exact imp_congr_right fun hF => hSe _ _ _ (rr_of h3 _) maps_top hF
    · refine ((ae_map_iff hK.1 (N20_0.measurableSet_legalPlaneRecord p.ρ)).2 hrec).mono fun z hz => ?_
      by_cases hF : Fr z.2.2.w (headV z.2.2) p.ρ (rad j)
      swap
      · exact Eventually.of_forall fun y h => absurd h hF
      have ha := N20_0.eq_reciprocal_of_mem hz.1
      set w := z.2.2.w
      set v := headV z.2.2
      let e₀ : PlaneRay := ⟨fun _ => -w, fun _ => w - v, fun _ => 0⟩
      have hU : -e₀.U 0 = w := neg_neg w
      have hV : -e₀.V 0 = v := by show -(-w + (w - v)) = v; ring
      have hX : e₀.X 0 ∈ Icc 0 fullTurn := by
        have h1 : v + 2 * π - w ∈ Icc 0 (2 * π) := hz.2
        show w - v ∈ Icc 0 (2 * π)
        exact ⟨by linarith [h1.2], by linarith [h1.1]⟩
      have hvu := valid_far (e := e₀) (s := 0) hp hX hR hj (by rw [hU, hV]; exact hF)
      rw [tipChart_eq, tz_Zz, tx_Xx, hU, hV] at hvu
      obtain ⟨hv, hu⟩ := hvu
      have hSv : N24_1Fin.Surv (N24_1Fin.geo_of_valid hv) p.q p.b p.C (L z.2.2) := by
        have h1 := N24_1Fin.surv_of_kernels hq (N24_1Fin.geo_of_valid hv) hv.1 hL
        rw [ha]; exact h1
      refine (fibre hG hp hq hv (cut_aem hq hv hSv) (N24_1Fin.planeGraph_of_surv hp hq hv hu rfl hSv)).mono fun y hy _ => hy
  have hall : ∀ᵐ x ∂entrance p, ∀ j : ℕ, 8 * rad j < 1 →
      Fr (-x.1.U (τ x.1)) (-x.1.V (τ x.1)) p.ρ (rad j) → Cg p x.1 x.2.rep (τ x.1) (rad j) :=
    ae_all_iff.2 fun j => by
      by_cases hj : 8 * rad j < 1
      · exact (key j hj).mono fun x hx _ => hx
      · exact Eventually.of_forall fun x h => absurd h hj
  filter_upwards [hall, hadm] with x h1 h2 k hk
  have hr := rr_of h2 (τ x.1)
  filter_upwards [ev_eight, ev_far (-x.1.U (τ x.1)) (-x.1.V (τ x.1)) p.ρ] with j h3 h4
  refine (op_red (red_cap hr.tip.1 (rad_pos j) h3 maps_top ?_)).1 (h1 j h3 h4)
  rw [hk]
  exact (N25_2Pin.rep_spec ⟨0, mem_univ _⟩ hr0 x.2).1

end IGBlueprint.Lib.N30_4FinOwG
