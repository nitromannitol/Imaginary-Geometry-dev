import IGBlueprint.Lib.P4R1DGlue
import IGBlueprint.Lib.P4R1DSame
import IGBlueprint.Lib.P4R1DRay
import IGBlueprint.Lib.P4R1DGrow
import IGBlueprint.Lib.P4R1DFactor
import IGBlueprint.Lib.P4R1DStd
import IGBlueprint.Lib.N5_2FlowCompletion
import IGBlueprint.Lib.N59_2MapSimple

/-!
# The mean off the traces is known to the record, on a standard Borel space

Proof of `UnionMeanKnownStd`, and from it the law of the union given the pieces alone. Three statements are taken as hypotheses: the law of the union
(`UnionLawMany`), the values of the mean on every side chart (`UnionValuesMany`) and the ends of the
components of the complement of the traces (`OneSidedEndsMany`, the type of `one_sided_ends_many`).
Nothing here proves them, and the statement for every probability space, `UnionMeanKnown`, is not
proved.
-/

set_option autoImplicit false
-- the hypotheses keep the names they have in the theorems
set_option linter.unusedVariables false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric InnerProductSpace
open scoped Classical NNReal ENNReal Real
open IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N27_3Fin
open IGBlueprint.Lib.N62_8Fin

namespace IGBlueprint.Lib.P4R1D

open IGBlueprint IGBlueprint.Lib IGBlueprint.PrintedIV QuantumZipper

/-- The type of `one_sided_ends_many`. -/
def OneSidedEndsMany : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {p q : ℕ}
    (k : ℝ) (hk : flowing k) (b : Steps) (hb : b.valid)
    (h : Ω → HField) (hh : InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes)
    (hlaw : HasLawOn P h b.law)
    (x φ : Fin p → ℝ) (hgap : ∀ i i', NarrowGap (x i) (x i') (φ i) (φ i'))
    (z : Fin q → ℂ) (θ : Fin q → ℝ)
    (η : Fin p → Ω → ℝ≥0 → ℂ) (ζ : Fin p → Ω → ℝ≥0∞) (γ : Fin q → Ω → Ray)
    (hη : ∀ i, InteractingSLE.IsFlowLine k b.value b.changes (x i) (φ i) P h (η i) (ζ i))
    (hγ : ∀ j, RaySample (.proper hWin b.mean) (.flow k 0 0) P (z j) (θ j) h (γ j)),
    ∀ᵐ ω ∂P, ∀ s : Fin p → ℝ≥0∞, (∀ i, s i ≤ ζ i ω) → ∀ t : Fin q → ℝ,
      let A := fun j => Passage.ray hWin (z j) (γ j ω) k (θ j)
      let B := fun i => boundaryPassage k (φ i) (completedTrace (η i ω) (ζ i ω))
      let U := (⋃ i, closure (η i ω '' {u : ℝ≥0 | (u : ℝ≥0∞) ≤ s i}))
        ∪ ⋃ j, closure ((A j).pos '' ((A j).I ∩ Iic (t j)))
      ∀ z₀ ∈ H \ U,
        let V := connectedComponentIn (H \ U) z₀
        ∀ a ∈ closure V ∩ (U ∪ range Complex.ofReal),
          CollarOneSided A (fun j => (A j).I ∩ Iio (t j)) B
            (fun i => {r ∈ (B i).I | (B i).pos r ∈ η i ω '' {u : ℝ≥0 | (u : ℝ≥0∞) < s i}})
            U b.changes V
            (connectedComponentIn (connectedComponentIn (U ∪ range Complex.ofReal) a)ᶜ z₀)

/-- A record of stops as a point of a product, from which it can be read back. -/
def flatRec {N : ℕ} (r : StopRecord N) :
    Fin N → (ℝ≥0∞ × (ℝ≥0∞ × (ℚ≥0 → ℂ))) × (ℝ × (ℚ → ℂ)) × Bool := fun j =>
  Sum.elim (fun u => (u, (0, 0), true)) (fun v => ((0, (0, 0)), v, false)) (r j)

theorem measurable_flatRec {N : ℕ} : Measurable (flatRec (N := N)) := by
  refine measurable_pi_iff.2 fun j => Measurable.comp ?_ (measurable_pi_apply j)
  exact Measurable.sumElim (measurable_id.prodMk measurable_const)
    (measurable_const.prodMk (measurable_id.prodMk measurable_const))

theorem flatRec_injective {N : ℕ} : Function.Injective (flatRec (N := N)) := by
  intro r r' h
  funext j
  have h1 := congrFun h j
  unfold flatRec at h1
  cases hr : r j <;> cases hr' : r' j <;> rw [hr, hr'] at h1 <;>
    simp only [Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq] at h1
  · rw [h1.1]
  · exact absurd h1.2.2 (by simp)
  · exact absurd h1.2.2 (by simp)
  · rw [h1.2.1]

/-- What is used about one flow line, outside a null set. -/
theorem ae_line_facts {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {k x φ : ℝ} (hk : flowing k) {b : Steps} {h : Ω → HField} {η : Ω → ℝ≥0 → ℂ} {ζ : Ω → ℝ≥0∞}
    (hF : InteractingSLE.IsFlowLine k b.value b.changes x φ P h η ζ) :
    ∀ᵐ ω ∂P, ContinuousOn (η ω) {t : ℝ≥0 | (t : ℝ≥0∞) ≤ ζ ω} ∧ η ω 0 = x ∧
      (∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ ζ ω → 0 ≤ (η ω t).im) ∧
      (ζ ω ≠ 0 → N5_2.Regular (η ω) (ζ ω) ∧ InjOn (η ω) {t : ℝ≥0 | (t : ℝ≥0∞) ≤ ζ ω} ∧
        (completedTrace (η ω) (ζ ω)).Simple) := by
  have hk0 : 0 < k := hk.1
  have hwo := N5_2.word_ordered b k x φ
  obtain ⟨h', X, -, -, -, -, -, hae⟩ := N5_2Fin.flow_stage hk0 hF
  -- either the word is ready or the line has no length
  have hsimple : ∀ᵐ ω ∂P, ζ ω ≠ 0 →
      N5_2.Regular (fun t => η ω t - (x : ℂ)) (ζ ω) ∧
        InjOn (fun t => η ω t - (x : ℂ)) {t : ℝ≥0 | (t : ℝ≥0∞) ≤ ζ ω} ∧
        (completedTrace (fun t => η ω t - (x : ℂ)) (ζ ω)).Simple := by
    by_cases hw : (b.word k x φ).ready
    · filter_upwards [N5_2.ae_flow_completion hk hw hF] with ω h1 _
      exact ⟨h1.1, h1.2.1, h1.2.2.2.2.1⟩
    filter_upwards [hae] with ω h2 hne
    obtain ⟨-, -, hl, -, β, hp⟩ := h2
    refine absurd ?_ hw
    refine ⟨hwo, fun hthr => ?_⟩
    have hfp := hp.isForcePath
    have hne' : (X ω).life ≠ 0 := by rw [hl]; exact hne
    refine hfp.not_threshold (t := 0) (by simpa using pos_iff_ne_zero.2 hne') ?_
    have e0 : (X ω).W 0 = 0 := hp.1
    have e1 : (fun i => (X ω).toDrive.left (b.word k x φ) i 0) = (b.word k x φ).xL :=
      funext fun i => hfp.vL_zero i
    have e2 : (fun j => (X ω).toDrive.right (b.word k x φ) j 0) = (b.word k x φ).xR :=
      funext fun j => hfp.vR_zero j
    rw [e0, e1, e2]
    exact hthr
  filter_upwards [hsimple, hae, N5_2.ae_continuousOn hF, N5_2.ae_transient hk0 hwo hF]
    with ω h1 h2 h3 h4
  obtain ⟨-, hg, hl, hη, -⟩ := h2
  have hx : η ω 0 = x := by
    have h00 : (X ω).η 0 = 0 := by
      obtain ⟨⟨h0, -, -⟩, -⟩ := hg
      simpa using h0
    exact sub_eq_zero.1 ((hη 0 (by simp)).symm.trans h00)
  have him : ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ ζ ω → 0 ≤ (η ω t).im := fun t ht => by
    have h5 := hg.2.1 t (hl ▸ ht)
    rw [hη t ht] at h5
    simpa using h5
  refine ⟨h3, hx, him, fun hne => ?_⟩
  obtain ⟨hr, hi, hs⟩ := h1 hne
  refine ⟨⟨h3, h4⟩, fun a ha c hc hac => hi ha hc (by simp only [hac]), ?_⟩
  have e := N5_2.map_translate_ct hr (-x)
  have e' : (fun t => η ω t - (x : ℂ) - ((-x : ℝ) : ℂ)) = η ω :=
    funext fun t => by push_cast; ring
  rw [e'] at e
  rw [← e]
  exact N59_2.map_simple hs (N5_2.continuous_translate _)
    (Homeomorph.addRight _).onePointCongr.injective

/-- Two stopped lines with the same record agree up to the stopping time. -/
theorem eqOn_of_linePast {η η' : ℝ≥0 → ℂ} {s : ℝ≥0∞}
    (hc : ContinuousOn η {t : ℝ≥0 | (t : ℝ≥0∞) ≤ s})
    (hc' : ContinuousOn η' {t : ℝ≥0 | (t : ℝ≥0∞) ≤ s})
    (h : ∀ q : ℚ≥0, η (min ((q : ℝ≥0) : ℝ≥0∞) s).toNNReal
      = η' (min ((q : ℝ≥0) : ℝ≥0∞) s).toNNReal) :
    EqOn η η' {t : ℝ≥0 | (t : ℝ≥0∞) ≤ s} := by
  set D : Set ℝ≥0 := {t | (∃ q : ℚ≥0, (q : ℝ≥0) = t) ∧ (t : ℝ≥0∞) ≤ s} with hD
  have hDs : D ⊆ {t : ℝ≥0 | (t : ℝ≥0∞) ≤ s} := fun t ht => ht.2
  have heq : EqOn η η' D := by
    rintro t ⟨⟨q, rfl⟩, ht⟩
    have h1 := h q
    rwa [min_eq_left ht, ENNReal.toNNReal_coe] at h1
  refine heq.of_subset_closure hc hc' hDs fun t ht => ?_
  refine Metric.mem_closure_iff.2 fun ε hε => ?_
  rcases eq_or_ne t 0 with rfl | ht0
  · exact ⟨0, ⟨⟨0, by simp⟩, by simp⟩, by simpa using hε⟩
  have htpos : (0 : ℝ) < t := by exact_mod_cast pos_iff_ne_zero.2 ht0
  obtain ⟨r, h1, h2⟩ := exists_rat_btwn (max_lt htpos (sub_lt_self (t : ℝ) hε))
  have hr0 : (0 : ℝ) < r := (le_max_left _ _).trans_lt h1
  have hr0' : (0 : ℚ) ≤ r := by exact_mod_cast hr0.le
  set q : ℚ≥0 := ⟨r, hr0'⟩ with hq
  have hqr : ((q : ℝ≥0) : ℝ) = r := by
    rw [hq]
    norm_cast
  have hle : (q : ℝ≥0) ≤ t := by
    rw [← NNReal.coe_le_coe, hqr]
    exact h2.le
  refine ⟨q, ⟨⟨q, rfl⟩, (ENNReal.coe_le_coe.2 hle).trans ht⟩, ?_⟩
  rw [NNReal.dist_eq, hqr, abs_of_pos (sub_pos.2 h2)]
  have h3 := (le_max_right (0 : ℝ) (t - ε)).trans_lt h1
  linarith

/-- The stopped trace of an interior line is compact and has two points. -/
theorem ray_trace_facts {z : ℂ} {a : Ray} {k θ : ℝ} (hf : Fine (around hWin z) a) (T : ℝ) :
    let A := Passage.ray hWin z a k θ
    IsPreconnected (closure (A.pos '' (A.I ∩ Iic T))) ∧
      IsCompact (closure (A.pos '' (A.I ∩ Iic T))) ∧
      (closure (A.pos '' (A.I ∩ Iic T))).Nontrivial := by
  intro A
  obtain ⟨ho, hd, hc⟩ := ray_live (k := k) (θ := θ) hf
  have hoc : (A.I ∩ Iic T).OrdConnected :=
    ⟨fun u hu v hv w hw => ⟨hd v hv.1 hw.2, hw.2.trans hv.2⟩⟩
  refine ⟨(hoc.isPreconnected.image _ (hc.mono inter_subset_left)).closure,
    isCompact_closure_ray hf T, ?_⟩
  have hne : A.I.Nonempty := ⟨_, IGBlueprint.Lib.N25_6Fin.endTime_alive (V := around hWin z)
    (γ := a) 0⟩
  obtain ⟨u₀, hu₀⟩ := hne
  set u := min u₀ T with hu
  have huI : u ∈ A.I := hd u₀ hu₀ (show u ≤ u₀ from min_le_left _ _)
  have hpos : 0 < ‖A.pos u - z‖ := by
    refine norm_pos_iff.2 ?_
    show Complex.exp _ + z - z ≠ 0
    rw [add_sub_cancel_right]
    exact Complex.exp_ne_zero _
  set w := min u (Real.log (‖A.pos u - z‖ / 8)) with hw
  have hwI : w ∈ A.I := hd u huI (show w ≤ u from min_le_left _ _)
  have hwT : w ≤ T := (min_le_left _ _).trans (min_le_right _ _)
  have hsmall : ‖A.pos w - z‖ < ‖A.pos u - z‖ := by
    refine (norm_ray_le (k := k) (θ := θ) hf hwI).trans_lt ?_
    have h1 : Real.exp w ≤ ‖A.pos u - z‖ / 8 := by
      refine (Real.exp_le_exp.2 (min_le_right _ _)).trans_eq (Real.exp_log ?_)
      positivity
    linarith
  refine ⟨A.pos u, subset_closure ⟨u, ⟨huI, show u ≤ T from min_le_right _ _⟩, rfl⟩,
    A.pos w, subset_closure ⟨w, ⟨hwI, hwT⟩, rfl⟩, fun h => ?_⟩
  rw [h] at hsmall
  exact lt_irrefl _ hsmall

/-- **The mean off the traces is known to the record, on a standard Borel space.** -/
theorem union_mean_known_std_of (hLaw : UnionLawMany) (hVal : UnionValuesMany)
    (hCol : OneSidedEndsMany) : UnionMeanKnownStd := by
  intro Ω _ _ p q N P _ k hk b hb h hh hlaw x φ z θ η ζ γ hη hγ ξ σ ρ hσ hρ hσζ hord M hM hharm
    hgreen hnar χ
  have hk0 : 0 < k := hk.1
  have hk4 : k < 4 := hk.2
  set R : Ω → StopRecord N := fun ω j => stopRec η ζ z γ k θ ξ σ ρ j ω with hRd
  have hrec : AEMeasurable R P :=
    (hLaw P k hk b hb h hh hlaw x φ z θ η ζ γ hη hγ ξ σ ρ hσ hρ hσζ hord).1
  have hGm : readSigma P (fun ω => (R ω, M ω)) ≤ ‹MeasurableSpace Ω› :=
    MeasurableSpace.generateFrom_le fun _ hA => hA.1
  have hG : readSigma P R ≤ readSigma P (fun ω => (R ω, M ω)) := by
    refine MeasurableSpace.generateFrom_mono ?_
    rintro A ⟨hA, B, ⟨S, hS, rfl⟩, hAB⟩
    exact ⟨hA, (fun ω => (R ω, M ω)) ⁻¹' (Prod.fst ⁻¹' S), ⟨_, measurable_fst hS, rfl⟩, hAB⟩
  have hvals := hVal (readSigma P (fun ω => (R ω, M ω))) P hGm k hk b hb h hh hlaw x φ z θ η ζ γ hη hγ
    (fun i ω => completedTrace (η i ω) (ζ i ω))
    (fun i => N6_3Line.aemeasurable_completed hk0 (hη i)) (fun _ => ae_of_all _ fun _ => rfl)
    ξ σ ρ hσ hρ hσζ hrec hG M hharm hgreen
  have hcl : ∀ j ω, IsClosed (stopTrace η z γ k θ ξ σ ρ j ω) := fun j ω => by
    unfold stopTrace
    cases ξ j <;> exact isClosed_closure
  have hHo : IsOpen H := isOpen_lt continuous_const Complex.continuous_im
  have hV : ∀ᵐ ω ∂P, IsOpen (manyRest η z γ k θ ξ σ ρ ω) ∧ manyRest η z γ k θ ξ σ ρ ω ⊆ H :=
    ae_of_all _ fun ω => ⟨hHo.sdiff (isClosed_iUnion_of_finite fun j => hcl j ω), sdiff_subset⟩
  have hgr := ae_log_growth hb hlaw hGm hgreen hV
  have hneg := ae_negSob_mean hb hlaw hGm hgreen hV
  -- the stops of the boundary lines and of the interior lines, numbered
  let eL : Fin (Fintype.card {j : Fin N // (ξ j).isLeft}) ≃ {j : Fin N // (ξ j).isLeft} :=
    (Fintype.equivFin _).symm
  let eR : Fin (Fintype.card {j : Fin N // (ξ j).isRight}) ≃ {j : Fin N // (ξ j).isRight} :=
    (Fintype.equivFin _).symm
  let lo := fun a => (ξ (eL a).1).getLeft (eL a).2
  let ro := fun a => (ξ (eR a).1).getRight (eR a).2
  have hlo : ∀ a, ξ (eL a).1 = .inl (lo a) := fun a => (Sum.inl_getLeft _ _).symm
  have hro : ∀ a, ξ (eR a).1 = .inr (ro a) := fun a => (Sum.inr_getRight _ _).symm
  have hcol := hCol P k hk b hb h hh hlaw (fun a => x (lo a)) (fun a => φ (lo a))
    (fun a a' => hnar (lo a) (lo a')) (fun a => z (ro a)) (fun a => θ (ro a))
    (fun a => η (lo a)) (fun a => ζ (lo a)) (fun a => γ (ro a)) (fun a => hη (lo a))
    (fun a => hγ (ro a))
  have hfine : ∀ᵐ ω ∂P, ∀ i, Fine (around hWin (z i)) (γ i ω) := ae_all_iff.2 fun i =>
    N28_2Fin.ae_fine N22_1Fin.n22_1_of N23_1Fin.n23_1 (N26_1Fin.flow_good k hk)
      (show (Seed.flow k 0 0).q < 4 from hk.2) (N43_1Fin.half_fits hb) (hγ i)
  have hline := ae_all_iff.2 fun i => ae_line_facts hk (hη i)
  have hdl := ae_all_iff.2 fun i => ae_line_dim hk0 (by linarith : k < 8) (hη i)
  have hdr := ae_all_iff.2 fun i => ae_ray_dim hk hb (hγ i)
  have hle : ∀ᵐ ω ∂P, ∀ j i, ξ j = .inl i → σ j ω ≤ ζ i ω :=
    ae_all_iff.2 fun j => ae_all_iff.2 fun i => by
      by_cases h : ξ j = .inl i
      · filter_upwards [hσζ j i h] with ω h' _ using h'
      · exact ae_of_all _ fun _ h' => absurd h' h
  have hχ : AEMeasurable (fun ω => M ω χ) P :=
    ((measurable_pi_apply χ).comp (comap_measurable _)).comp_aemeasurable hM
  haveI h1 : StandardBorelSpace ((ℝ≥0∞ × ℝ≥0∞ × (ℚ≥0 → ℂ)) × (ℝ × (ℚ → ℂ)) × Bool) := by
    infer_instance
  haveI : StandardBorelSpace (Fin N → (ℝ≥0∞ × ℝ≥0∞ × (ℚ≥0 → ℂ)) × (ℝ × (ℚ → ℂ)) × Bool) :=
    @StandardBorelSpace.pi_countable (Fin N) _ _ _ (fun _ => h1)
  suffices key : ∃ F₀, Measurable F₀ ∧ ∀ᵐ ω ∂P, M ω χ = F₀ (flatRec (R ω)) by
    obtain ⟨F₀, hF₀, hFR⟩ := key
    exact ⟨fun r => F₀ (flatRec r), hF₀.comp measurable_flatRec, hFR⟩
  have hgood := hharm.and (hgr.and (hneg.and (hvals.and (hfine.and (hline.and (hdl.and
    (hdr.and (hle.and hcol))))))))
  refine factor_of_same (measurable_flatRec.comp_aemeasurable hrec) hχ hgood ?_
  rintro ω ω' ⟨h1, hgr1, hneg1, hval1, hf1, hl1, hdl1, hdr1, hle1, hcol1⟩
    ⟨h1', hgr2, hneg2, hval2, hf2, hl2, hdl2, hdr2, hle2, -⟩ hflat
  obtain ⟨v, hv, hr⟩ := h1
  obtain ⟨v', hv', hr'⟩ := h1'
  obtain ⟨C, hC⟩ := hgr1
  obtain ⟨C', hC'⟩ := hgr2
  have hgv := Exists.intro (p := fun D : ℝ => ∀ w ∈ manyRest η z γ k θ ξ σ ρ ω,
    |v w| ≤ D * (1 + Real.log (1 + ‖w‖)
      + Real.log (1 + 1 / infDist w (manyRest η z γ k θ ξ σ ρ ω)ᶜ))) C (hC v hv hr)
  have hgv' := Exists.intro (p := fun D : ℝ => ∀ w ∈ manyRest η z γ k θ ξ σ ρ ω',
    |v' w| ≤ D * (1 + Real.log (1 + ‖w‖)
      + Real.log (1 + 1 / infDist w (manyRest η z γ k θ ξ σ ρ ω')ᶜ))) C' (hC' v' hv' hr')
  have hj : ∀ j, stopRec η ζ z γ k θ ξ σ ρ j ω = stopRec η ζ z γ k θ ξ σ ρ j ω' :=
    fun j => congrFun (flatRec_injective hflat) j
  -- the stopped lines agree
  have hsameL : ∀ j i, ξ j = .inl i →
      σ j ω' = σ j ω ∧ EqOn (η i ω) (η i ω') {t : ℝ≥0 | (t : ℝ≥0∞) ≤ σ j ω} := by
    intro j i hji
    have h1 := hj j
    unfold stopRec at h1
    rw [hji] at h1
    simp only [Sum.elim_inl, Sum.inl.injEq, Prod.mk.injEq] at h1
    obtain ⟨hs, hp⟩ := h1
    rw [← hs] at hp
    refine ⟨hs.symm, ?_⟩
    have hs1 : σ j ω ≤ ζ i ω := hle1 j i hji
    have hs2 : σ j ω ≤ ζ i ω' := hs ▸ hle2 j i hji
    refine eqOn_of_linePast ((hl1 i).1.mono fun t ht => le_trans ht hs1)
      ((hl2 i).1.mono fun t ht => le_trans ht hs2) fun u => ?_
    have h2 := congrFun (congrArg Prod.snd hp) u
    simp only [linePast] at h2
    rwa [min_eq_left ((min_le_right _ _).trans hs1),
      min_eq_left ((min_le_right _ _).trans hs2)] at h2
  have hsameR : ∀ j i, ξ j = .inr i → ρ j ω' = ρ j ω ∧
      AgreeBefore (Passage.ray hWin (z i) (γ i ω) k (θ i))
        (Passage.ray hWin (z i) (γ i ω') k (θ i)) (ρ j ω) := by
    intro j i hji
    have h1 := hj j
    unfold stopRec at h1
    rw [hji] at h1
    simp only [Sum.elim_inr, Sum.inr.injEq, Prod.mk.injEq] at h1
    obtain ⟨hs, hp⟩ := h1
    rw [← hs] at hp
    exact ⟨hs.symm, agree_of_rayPast (hf1 i) (hf2 i) hp⟩
  have hSL : ∀ j i ω₁, ξ j = .inl i → stopTrace η z γ k θ ξ σ ρ j ω₁
      = closure (η i ω₁ '' {t : ℝ≥0 | (t : ℝ≥0∞) ≤ σ j ω₁}) := fun j i ω₁ hji => by
    unfold stopTrace
    rw [hji]
    rfl
  have hSR : ∀ j i ω₁, ξ j = .inr i → stopTrace η z γ k θ ξ σ ρ j ω₁
      = closure ((Passage.ray hWin (z i) (γ i ω₁) k (θ i)).pos ''
        ((Passage.ray hWin (z i) (γ i ω₁) k (θ i)).I ∩ Iic (ρ j ω₁))) := fun j i ω₁ hji => by
    unfold stopTrace
    rw [hji]
    rfl
  have htr : ∀ j, stopTrace η z γ k θ ξ σ ρ j ω' = stopTrace η z γ k θ ξ σ ρ j ω := by
    intro j
    cases hji : ξ j with
    | inl i =>
      obtain ⟨hs, he⟩ := hsameL j i hji
      rw [hSL j i ω' hji, hSL j i ω hji, hs]
      exact congrArg closure (image_congr he).symm
    | inr i =>
      obtain ⟨hs, ha⟩ := hsameR j i hji
      obtain ⟨o1, d1, c1⟩ := ray_live (k := k) (θ := θ i) (hf1 i)
      obtain ⟨o2, d2, c2⟩ := ray_live (k := k) (θ := θ i) (hf2 i)
      rw [hSR j i ω' hji, hSR j i ω hji, hs]
      exact (trace_of_agree ha o1 d1 c1 o2 d2 c2).symm
  have hVeq : manyRest η z γ k θ ξ σ ρ ω' = manyRest η z γ k θ ξ σ ρ ω := by
    unfold manyRest
    rw [iUnion_congr htr]
  rw [hVeq] at hv' hr' hgv'
  set U := ⋃ j, stopTrace η z γ k θ ξ σ ρ j ω with hUd
  have hUc : IsClosed U := isClosed_iUnion_of_finite fun j => hcl j ω
  have hF : IsClosed (U ∪ range Complex.ofReal) :=
    hUc.union Complex.isometry_ofReal.isClosedEmbedding.isClosed_range
  have hpieces : ∀ j, IsPreconnected (stopTrace η z γ k θ ξ σ ρ j ω) ∧
      ((∃ y : ℝ, (y : ℂ) ∈ stopTrace η z γ k θ ξ σ ρ j ω) ∨
        (IsCompact (stopTrace η z γ k θ ξ σ ρ j ω) ∧
          (stopTrace η z γ k θ ξ σ ρ j ω).Nontrivial)) := by
    intro j
    cases hji : ξ j with
    | inl i =>
      rw [hSL j i ω hji]
      have hoc : {t : ℝ≥0 | (t : ℝ≥0∞) ≤ σ j ω}.OrdConnected :=
        ⟨fun _ _ _ hv _ hw => le_trans (ENNReal.coe_le_coe.2 hw.2) hv⟩
      refine ⟨(hoc.isPreconnected.image _ ((hl1 i).1.mono fun t ht =>
        le_trans ht (hle1 j i hji))).closure, .inl ⟨x i, subset_closure ⟨0, ?_, (hl1 i).2.1⟩⟩⟩
      simp
    | inr i =>
      rw [hSR j i ω hji]
      have h1 := ray_trace_facts (k := k) (θ := θ i) (hf1 i) (ρ j ω)
      exact ⟨h1.1, .inr h1.2⟩
  obtain ⟨hfin, hO⟩ := components_of_traces (S := fun j => stopTrace η z γ k θ ξ σ ρ j ω) hF rfl
    (fun j => (hpieces j).1) (fun j => (hpieces j).2)
  -- the set of the theorem on the ends is the union of the stopped traces
  have hU' : (⋃ a, closure (η (lo a) ω '' {u : ℝ≥0 | (u : ℝ≥0∞) ≤ σ (eL a).1 ω}))
      ∪ (⋃ a, closure ((Passage.ray hWin (z (ro a)) (γ (ro a) ω) k (θ (ro a))).pos ''
        ((Passage.ray hWin (z (ro a)) (γ (ro a) ω) k (θ (ro a))).I ∩ Iic (ρ (eR a).1 ω)))) = U := by
    apply Subset.antisymm
    · refine union_subset (iUnion_subset fun a => ?_) (iUnion_subset fun a => ?_)
      · rw [← hSL _ _ ω (hlo a)]
        exact subset_iUnion (fun j => stopTrace η z γ k θ ξ σ ρ j ω) _
      · rw [← hSR _ _ ω (hro a)]
        exact subset_iUnion (fun j => stopTrace η z γ k θ ξ σ ρ j ω) _
    refine iUnion_subset fun j => ?_
    cases hji : ξ j with
    | inl i =>
      set a := eL.symm ⟨j, by rw [hji]; rfl⟩ with ha
      have h1 : (eL a).1 = j := by rw [ha, eL.apply_symm_apply]
      have h2 : lo a = i := Sum.inl.inj ((hlo a).symm.trans (h1.symm ▸ hji))
      refine Subset.trans ?_ (subset_union_left.trans' (subset_iUnion _ a))
      rw [hSL j i ω hji, h1, h2]
    | inr i =>
      set a := eR.symm ⟨j, by rw [hji]; rfl⟩ with ha
      have h1 : (eR a).1 = j := by rw [ha, eR.apply_symm_apply]
      have h2 : ro a = i := Sum.inr.inj ((hro a).symm.trans (h1.symm ▸ hji))
      refine Subset.trans ?_ (subset_union_right.trans' (subset_iUnion _ a))
      rw [hSR j i ω hji, h1, h2]
  have hends := hcol1 (fun a => σ (eL a).1 ω) (fun a => hle1 _ _ (hlo a)) (fun a => ρ (eR a).1 ω)
  dsimp only at hends
  rw [hU'] at hends
  have heq : EqOn v v' (H \ U) := by
    refine eqOn_of_collar (k := k) (b := b) (M := M ω) (M' := M ω') hUc hfin hO hv hr hgv hv' hr'
      hgv' ?_ ?_ ?_ hends
    · rintro a r ⟨hrI, hrρ⟩
      have hji := hro a
      obtain ⟨hρ', hag⟩ := hsameR _ _ hji
      refine ⟨(hval1.1 _ _ hji) r hrI hrρ, ?_⟩
      have hrI' : r ∈ (Passage.ray hWin (z (ro a)) (γ (ro a) ω') k (θ (ro a))).I := by
        have h1 : r ∈ (Passage.ray hWin (z (ro a)) (γ (ro a) ω) k (θ (ro a))).I
            ∩ Iio (ρ (eR a).1 ω) := ⟨hrI, hrρ⟩
        rw [hag.live] at h1
        exact h1.1
      have h2 := (hval2.1 _ _ hji) r hrI' (by rw [hρ']; exact hrρ)
      rw [hVeq] at h2
      exact banked_of_agree hag hrρ _ _ h2
    · rintro a r ⟨hrI, hrp⟩
      have hji := hlo a
      refine ⟨(hval1.2.1 _ _ hji) r hrI hrp, ?_⟩
      obtain ⟨hs, he⟩ := hsameL _ _ hji
      have hs1 := hle1 _ _ hji
      have hs2 : σ (eL a).1 ω ≤ ζ (lo a) ω' := hs ▸ hle2 _ _ hji
      have hs0 : σ (eL a).1 ω ≠ 0 := by
        obtain ⟨u, hu, -⟩ := hrp
        exact (lt_of_le_of_lt zero_le hu).ne'
      have hz1 : ζ (lo a) ω ≠ 0 := fun h => hs0 (le_zero_iff.1 (h ▸ hs1))
      have hz2 : ζ (lo a) ω' ≠ 0 := fun h => hs0 (le_zero_iff.1 (h ▸ hs2))
      obtain ⟨g1, i1, s1⟩ := (hl1 (lo a)).2.2.2 hz1
      obtain ⟨g2, -, s2⟩ := (hl2 (lo a)).2.2.2 hz2
      have h01 : (η (lo a) ω 0).im = 0 := by rw [(hl1 (lo a)).2.1]; simp
      have h02 : (η (lo a) ω' 0).im = 0 := by rw [(hl2 (lo a)).2.1]; simp
      obtain ⟨r₁, hr₁, -, hmem, htrans⟩ := banked_same_line (k := k) (θ := φ (lo a)) g1 g2 i1 s1
        s2 h01 h02 (hl1 (lo a)).2.2.1 (hl2 (lo a)).2.2.1 hs1 hs2 he hrI hrp
      have h2 := (hval2.2.1 _ _ hji) r₁ hr₁ (by rw [hs]; exact hmem)
      rw [hVeq] at h2
      exact htrans _ _ h2
    · intro y hyU hyJ
      refine ⟨hval1.2.2 y (fun j h => hyU (mem_iUnion.2 ⟨j, h⟩)) hyJ, ?_⟩
      have h2 := hval2.2.2 y (fun j h => hyU (mem_iUnion.2 ⟨j, htr j ▸ h⟩)) hyJ
      rw [hVeq] at h2
      exact h2
  have hdim : ∀ j, dimH (stopTrace η z γ k θ ξ σ ρ j ω ∩ H) ≤ ENNReal.ofReal (1 + k / 8) := by
    intro j
    cases hji : ξ j with
    | inl i =>
      rw [hSL j i ω hji]
      exact hdl1 i _ (hle1 j i hji)
    | inr i =>
      rw [hSR j i ω hji]
      exact hdr1 i _
  have hdimU : dimH (U ∩ H) ≤ ENNReal.ofReal (1 + k / 8) := by
    rw [hUd, iUnion_inter, dimH_iUnion]
    exact iSup_le hdim
  have hMM : M ω = M ω' := by
    refine eq_off_thin hUc hUc (d := 1 + k / 8) (by linarith) hdimU hdimU hneg1 hneg2
      fun ψ hψ => ?_
    rw [union_self] at hψ
    rw [hr ψ hψ, hr' ψ hψ]
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    by_cases hw : w ∈ tsupport ψ
    · simp only [heq (hψ hw)]
    · simp only [image_eq_zero_of_notMem_tsupport hw, mul_zero]
  rw [hMM]

/-- **Law of the union of several stopped flow lines, given the pieces alone**, on a standard Borel
space. -/
theorem union_law_record_std_of (hLaw : UnionLawMany) (hVal : UnionValuesMany)
    (hCol : OneSidedEndsMany) {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] {p q N : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P]
    (k : ℝ) (hk : flowing k) (b : Steps) (hb : b.valid)
    (h : Ω → HField) (hh : InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes)
    (hlaw : HasLawOn P h b.law)
    (x φ : Fin p → ℝ) (z : Fin q → ℂ) (θ : Fin q → ℝ)
    (η : Fin p → Ω → ℝ≥0 → ℂ) (ζ : Fin p → Ω → ℝ≥0∞) (γ : Fin q → Ω → Ray)
    (hη : ∀ i, InteractingSLE.IsFlowLine k b.value b.changes (x i) (φ i) P h (η i) (ζ i))
    (hγ : ∀ i, RaySample (.proper hWin b.mean) (.flow k 0 0) P (z i) (θ i) h (γ i))
    (ξ : Fin N → Fin p ⊕ Fin q) (σ : Fin N → Ω → ℝ≥0∞) (ρ : Fin N → Ω → ℝ)
    (hσ : ∀ j, AEMeasurable (σ j) P) (hρ : ∀ j, AEMeasurable (ρ j) P)
    (hσζ : ∀ j i, ξ j = .inl i → ∀ᵐ ω ∂P, σ j ω ≤ ζ i ω)
    (hord : AdaptedStops P η ζ z γ k θ ξ σ ρ) (hnar : BoundaryNarrow x φ) :
    AEMeasurable (fun ω j => stopRec η ζ z γ k θ ξ σ ρ j ω) P ∧
      ∃ M : Ω → HField, AEMeasurable M P ∧
        (∀ χ : HTest, ∃ F : StopRecord N → ℝ, Measurable F ∧
          ∀ᵐ ω ∂P, M ω χ = F (fun j => stopRec η ζ z γ k θ ξ σ ρ j ω)) ∧
        (∀ᵐ ω ∂P, HarmonicDist (M ω) (manyRest η z γ k θ ξ σ ρ ω)) ∧
        GreenGiven P (readSigma P (fun ω j => stopRec η ζ z γ k θ ξ σ ρ j ω)) h M
          (manyRest η z γ k θ ξ σ ρ) := by
  obtain ⟨hR, M, hM, hharm, hgreen⟩ := hLaw P k hk b hb h hh hlaw x φ z θ η ζ γ hη hγ
    ξ σ ρ hσ hρ hσζ hord
  have hF := union_mean_known_std_of hLaw hVal hCol P k hk b hb h hh hlaw x φ z θ η ζ γ hη hγ
    ξ σ ρ hσ hρ hσζ hord M hM hharm hgreen hnar
  refine ⟨hR, M, hM, hF, hharm, ?_⟩
  rwa [readSigma_record_pair P (fun ω j => stopRec η ζ z γ k θ ξ σ ρ j ω) M hF] at hgreen

end IGBlueprint.Lib.P4R1D
