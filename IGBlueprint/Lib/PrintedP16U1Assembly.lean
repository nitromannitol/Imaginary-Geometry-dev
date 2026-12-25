import IGBlueprint.Lib.PrintedP16Statements
import IGBlueprint.Lib.PrintedP16CurveStop
import IGBlueprint.Lib.N22_1FinRay
import IGBlueprint.Lib.N22_1FinCode
import IGBlueprint.Lib.N26_1FinRead
import IGBlueprint.Lib.N21_3CoherentContinuity

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

/-! # From the curve to the record

A coupling which has the Markov property at stopping times of the curve alone has it at record
stopping times as soon as, at each time, the mark is a Borel function of the unmarked past. -/

namespace IGBlueprint.PrintedIV

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N26_1Fin

variable {p : Seed} {J : Measure (PlanePair p)}

/-- A law of pairs with continuous rays is almost standard. -/
theorem stdAe_plane (hr : 0 < p.r) (h : ∀ᵐ x ∂J, x.1 ∈ Good) : StdAe J := by
  have : StandardBorelSpace (Fld (⊤ : Window)) := LQGMetric.standardBorelSpace_distOn _
  refine ⟨RayPath × Fld (⊤ : Window), inferInstance, inferInstance,
    fun x => (rayCode x.1, x.2.rep), fun s => (rayDecode s.1, reduceField p.r s.2),
    (measurable_rayCode.comp measurable_fst).prodMk
      ((N21_2.measurable_rep hr).comp measurable_snd),
    (measurable_rayDecode.comp measurable_fst).prodMk
      ((N21_2.measurable_reduce p.r).comp measurable_snd), ?_⟩
  filter_upwards [h] with x hx
  exact Prod.ext (rayDecode_rayCode hx) (N21_2.reduce_rep hr x.2)

theorem good_of_admissible {e : PlaneRay} (h : e.admissible) : e ∈ Good :=
  have hg : e.generated := fun T => (h.2 T).1
  have h1 := IGBlueprint.Lib.N20_0.continuous_of_generated hg
  ⟨h1.1, h1.2, IGBlueprint.Lib.N21_3.continuous_X_of_admissible h⟩

theorem measurable_unmarked (t : ℝ) : Measurable fun e : PlaneRay => e.unmarked t :=
  measurable_pi_iff.2 fun s =>
    (continuous_cis.measurable.comp (measurable_rayU _)).prodMk (measurable_rayη _)

/-- The stopped curve and the record are Borel functions of one another, for every law at which
the mark at rational times is a function of the unmarked past. -/
theorem record_factor (hr : 0 < p.r) [IsProbabilityMeasure J]
    (hadm : ∀ᵐ x ∂J, x.1.admissible)
    (hX : ∀ q : ℚ, ∃ f : (ℝ → ℂ × ℂ) → ℝ, Measurable f ∧
      ∀ᵐ x ∂J, x.1.X q = f (x.1.unmarked q))
    {τ : PlaneRay → ℝ} (hτ : AEMeasurable τ (J.map Prod.fst)) :
    AEMeasurable (fun x : PlanePair p => x.1.prefixTo (τ x.1)) J ∧
    (∃ g, Measurable g ∧ ∀ᵐ x ∂J, x.1.prefixTo (τ x.1) = g (x.1.record p.ρ (τ x.1))) ∧
    (∃ g, Measurable g ∧ ∀ᵐ x ∂J, x.1.record p.ρ (τ x.1) = g (x.1.prefixTo (τ x.1))) := by
  have hb1 : StandardBorelSpace (ℂ × ℝ × ℂ) := inferInstance
  have hb2 : StandardBorelSpace (ℚ → ℂ × ℝ × ℂ) := StandardBorelSpace.pi_countable
  have hb3 : StandardBorelSpace (ℝ × (ℚ → ℂ × ℝ × ℂ)) := StandardBorelSpace.prod
  have hgood : ∀ᵐ x ∂J, x.1 ∈ Good := hadm.mono fun _ h => good_of_admissible h
  have hstd : StdAe J := stdAe_plane hr hgood
  have hτ' : AEMeasurable (fun x : PlanePair p => τ x.1) J :=
    hτ.comp_measurable measurable_fst
  have hstarts : ∀ᵐ x ∂J, x.1 ∈ Starts := by
    filter_upwards [hadm, hgood] with x h1 h2
    exact starts_of h2 (h1.2 0).1.1
  have hcont : ∀ᵐ e ∂J.map Prod.fst, e ∈ IGBlueprint.Lib.N20_0.planeCont :=
    (ae_map_iff measurable_fst.aemeasurable IGBlueprint.Lib.N20_0.measurableSet_planeCont).2
      (hgood.mono fun _ h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩)
  let H := fun x : PlanePair p => x.1.record p.ρ (τ x.1)
  have hH : AEMeasurable H J :=
    (IGBlueprint.Lib.N20_0.aemeasurable_plane_record hcont hτ p.ρ).comp_measurable measurable_fst
  have hpre : AEMeasurable (fun x : PlanePair p => x.1.prefixTo (τ x.1)) J := by
    refine ⟨fun x => prefCurve (hτ.mk τ) x.1,
      (measurable_prefCurve hτ.measurable_mk).comp measurable_fst, ?_⟩
    filter_upwards [hstarts, ae_of_ae_map measurable_fst.aemeasurable hτ.ae_eq_mk] with x h1 h2
    rw [prefCurve_eq _ h1, ← h2]
  let c := fun z : ℝ × (ℝ → ℂ × ℝ × ℂ) × CircleWord => (z.1, rationals z.2.1)
  have hc : Measurable c :=
    measurable_fst.prodMk (measurable_rationals.comp (measurable_fst.comp measurable_snd))
  let K := fun x : PlanePair p => c (H x)
  have hK : AEMeasurable K J := hc.comp_aemeasurable hH
  choose f hf hfX using hX
  set E : Set (PlanePair p) :=
    {x | x.1 ∈ Good ∧ x.1.generated ∧ ∀ q : ℚ, x.1.X q = f q (x.1.unmarked q)}
  have hE : ∀ᵐ x ∂J, x ∈ E := by
    filter_upwards [hadm, hgood, ae_all_iff.2 hfX] with x h1 h2 h3
    exact ⟨h2, fun T => (h1.2 T).1, h3⟩
  have hpast : ∀ x ∈ E, ∀ t, Continuous (x.1.past t) := fun x hx t =>
    continuous_past hx.1.1 hx.1.2.2 hx.1.2.1 t
  have h1 : ∀ x ∈ E, ∀ y ∈ E, K x = K y → x.1.prefixTo (τ x.1) = y.1.prefixTo (τ y.1) := by
    intro x hx y hy hxy
    have ht : τ x.1 = τ y.1 := congrArg Prod.fst hxy
    have hr' : rationals (x.1.past (τ x.1)) = rationals (y.1.past (τ y.1)) :=
      congrArg Prod.snd hxy
    have hP : x.1.past (τ x.1) = y.1.past (τ x.1) := by
      rw [← extend_rationals (hpast x hx _), hr', ← ht, extend_rationals (hpast y hy _)]
    have hη : EqOn x.1.η y.1.η (Iic (τ x.1)) := fun s hs => by
      have h := congrArg (fun f : ℝ → ℂ × ℝ × ℂ => (f s).2.2) hP
      simpa only [PlaneRay.past, min_eq_left (show s ≤ τ x.1 from hs)] using h
    rw [← ht]
    exact (prefix_congr (hx.2.1 _) hη).symm
  have h2 : ∀ x ∈ E, ∀ y ∈ E, x.1.prefixTo (τ x.1) = y.1.prefixTo (τ y.1) → K x = K y := by
    intro x hx y hy hxy
    have ht : τ x.1 = τ y.1 :=
      le_antisymm (match_time (hx.2.1 _) (hy.2.1 _) hxy le_rfl).1
        (match_time (hy.2.1 _) (hx.2.1 _) hxy.symm le_rfl).1
    rw [← ht] at hxy
    have hη : EqOn x.1.η y.1.η (Iic (τ x.1)) := fun s hs =>
      (match_time (hx.2.1 _) (hy.2.1 _) hxy hs).2
    have hU : ∀ s ≤ τ x.1, cis (x.1.U s) = cis (y.1.U s) := fun s hs =>
      cis_U_le (hx.2.1 (τ x.1)) (hy.2.1 (τ x.1)) hη hx.1.1 hy.1.1 hs
    have hXq : ∀ q : ℚ, (q : ℝ) < τ x.1 → x.1.X q = y.1.X q := by
      intro q hq
      have hun : x.1.unmarked q = y.1.unmarked q := by
        funext s
        have hs : min s (q : ℝ) ≤ τ x.1 := (min_le_right _ _).trans hq.le
        exact Prod.ext (hU _ hs) (hη hs)
      rw [hx.2.2 q, hy.2.2 q, hun]
    have hXeq : EqOn x.1.X y.1.X (Iic (τ x.1)) := by
      have hcl : IsClosed {s | x.1.X s = y.1.X s} := isClosed_eq hx.1.2.2 hy.1.2.2
      have hsub : closure (Iio (τ x.1) ∩ range ((↑) : ℚ → ℝ)) ⊆ {s | x.1.X s = y.1.X s} := by
        refine closure_minimal ?_ hcl
        rintro s ⟨hs, q, rfl⟩
        exact hXq q hs
      intro s hs
      refine hsub ?_
      have hd : closure (Iio (τ x.1)) ⊆ closure (Iio (τ x.1) ∩ range ((↑) : ℚ → ℝ)) :=
        closure_minimal (Rat.denseRange_cast.open_subset_closure_inter isOpen_Iio)
          isClosed_closure
      rw [closure_Iio] at hd
      exact hd hs
    have hP : x.1.past (τ x.1) = y.1.past (τ x.1) := by
      funext s
      have hs : min s (τ x.1) ≤ τ x.1 := min_le_right _ _
      exact Prod.ext (hU _ hs) (Prod.ext (hXeq hs) (hη hs))
    change (τ x.1, rationals (x.1.past (τ x.1))) = (τ y.1, rationals (y.1.past (τ y.1)))
    rw [← ht, hP]
  refine ⟨hpre, ?_, ?_⟩
  · have : Nonempty Curve := ⟨default⟩
    obtain ⟨g, hg, hgK⟩ := inj_factor (P := J) hstd hK hpre (c := id) (d := id)
      measurable_id measurable_id (ae_of_all _ fun _ => rfl) hE h1
    exact ⟨g ∘ c, hg.comp hc, hgK⟩
  · obtain ⟨g, hg, hgP⟩ := inj_factor (P := J) hstd hpre hK (c := id) (d := id)
      measurable_id measurable_id (ae_of_all _ fun _ => rfl) hE h2
    refine ⟨rebuild p.ρ ∘ g, (measurable_rebuild p.ρ).comp hg, ?_⟩
    filter_upwards [hE, hgP] with x he hge
    change H x = rebuild p.ρ (g (x.1.prefixTo (τ x.1)))
    rw [← hge]
    have hx : extend (rationals (x.1.past (τ x.1))) = x.1.past (τ x.1) :=
      extend_rationals (hpast x he _)
    change (τ x.1, x.1.past (τ x.1), x.1.initial p.ρ (τ x.1))
      = rebuild p.ρ (τ x.1, rationals (x.1.past (τ x.1)))
    have hw : x.1.w (τ x.1) = -(cis (x.1.U (τ x.1))).arg := by
      simp only [PlaneRay.w, fracTurn]
    have hv : x.1.v (τ x.1) = x.1.w (τ x.1) - x.1.X (τ x.1) := rfl
    simp only [rebuild, hx, PlaneRay.initial]
    rw [hv, hw]
    simp only [PlaneRay.past, min_self]

/-- **The Markov property at record stops**, from the one at stops of the curve. -/
theorem plane_of_mark (hr : 0 < p.r) (hJ : CurvePrescription p J)
    (hX : ∀ t : ℝ, ∃ f : (ℝ → ℂ × ℂ) → ℝ, Measurable f ∧
      ∀ᵐ x ∂J, x.1.X t = f (x.1.unmarked t)) :
    PlanePrescription p J := by
  have := hJ.1
  have hadm := hJ.2.2.1
  refine ⟨hJ.1, hJ.2.1, hadm, fun τ hτ => ?_⟩
  have hgood : ∀ᵐ x ∂J, x.1 ∈ Good := hadm.mono fun _ h => good_of_admissible h
  have hstop : ∀ t : ℝ, Known (J.map Prod.fst) (observed fun e : PlaneRay => e.prefixTo t)
      {e | τ e ≤ t} := by
    intro t
    obtain ⟨-, -, ⟨g, hg, hge⟩⟩ := record_factor hr hadm (fun q => hX q) (τ := fun _ => t)
      aemeasurable_const
    obtain ⟨B, ⟨C, hC, rfl⟩, hAB⟩ := hτ.2 t
    have hg' : Measurable fun c : Curve => (g c).2.1 := measurable_fst.comp (measurable_snd.comp hg)
    refine ⟨(fun e : PlaneRay => e.prefixTo t) ⁻¹' ((fun c => (g c).2.1) ⁻¹' C),
      ⟨_, hg' hC, rfl⟩, ?_⟩
    have hgoodm : ∀ᵐ e ∂J.map Prod.fst, e ∈ Good :=
      (ae_map_iff measurable_fst.aemeasurable measurableSet_good).2 hgood
    have hpast : ∀ᵐ e ∂J.map Prod.fst, e.past t = (g (e.prefixTo t)).2.1 :=
      ae_map_of_ae' measurable_fst (stdAe_plane hr hgood) (stdAe_ray hgoodm)
        (p := fun e => e.past t = (g (e.prefixTo t)).2.1)
        (hge.mono fun x h => congrArg (fun z => z.2.1) h)
    filter_upwards [hAB, hpast] with e h1 h2
    rw [h1]
    change e.past t ∈ C ↔ (g (e.prefixTo t)).2.1 ∈ C
    rw [h2]
  obtain ⟨M, hM, hG⟩ := hJ.2.2.2 τ hτ.1 hstop
  refine ⟨M, hM, ?_⟩
  obtain ⟨-, ⟨g, hg, hge⟩, ⟨k, hk, hke⟩⟩ := record_factor hr hadm (fun q => hX q) hτ.1
  have hσ : readSigma J (fun x => x.1.prefixTo (τ x.1))
      = readSigma J (fun x => x.1.record p.ρ (τ x.1)) :=
    IGBlueprint.Lib.N26_1.readSigma_eq_of_mutual_factor k hk (hke.mono fun _ h => h.symm)
      g hg (hge.mono fun _ h => h.symm)
  change ModGreenGiven J (readSigma J (fun x => x.1.record p.ρ (τ x.1))) Prod.snd M
    (fun x => x.1.outside (τ x.1))
  rw [← hσ]
  exact hG

end IGBlueprint.PrintedIV
