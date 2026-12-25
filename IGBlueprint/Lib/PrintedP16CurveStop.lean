import IGBlueprint.Lib.N29_7TerminalSetup
import IGBlueprint.Lib.N21_2Complete
import IGBlueprint.Lib.N26_1GeometricRead

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedIV
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N21_3
  IGBlueprint.Lib.N26_1Fin

/-! # The Markov property at stopping times of the curve alone

The plane prescription conditions on the record of the ray: time, phase of the driver, mark,
curve and initial word. The record at a finite time is, a.s., a Borel function of the curve
stopped at that time, so one may condition on the stopped curve alone. -/

/-- Values of a path at the rationals. -/
def rationals (y : ℝ → ℂ × ℝ × ℂ) : ℚ → ℂ × ℝ × ℂ := fun q => y q

theorem measurable_rationals : Measurable rationals :=
  Measurable.of_eval fun q => measurable_pi_apply (q : ℝ)

private def approx (n : ℕ) (s : ℝ) : ℚ := (⌊((n : ℝ) + 1) * s⌋ : ℚ) / ((n : ℚ) + 1)

private theorem tendsto_approx (s : ℝ) : Tendsto (fun n => (approx n s : ℝ)) atTop (𝓝 s) := by
  have h0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have h1 : Tendsto (fun n : ℕ => s - 1 / ((n : ℝ) + 1)) atTop (𝓝 s) := by
    simpa using tendsto_const_nhds.sub h0
  have hc (n : ℕ) : (approx n s : ℝ) = (⌊((n : ℝ) + 1) * s⌋ : ℝ) / ((n : ℝ) + 1) := by
    simp [approx]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h1 tendsto_const_nhds (fun n => ?_) (fun n => ?_)
  · have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    change s - 1 / ((n : ℝ) + 1) ≤ (approx n s : ℝ)
    rw [hc, le_div_iff₀ hn, sub_mul, div_mul_cancel₀ _ hn.ne']
    have := Int.lt_floor_add_one (((n : ℝ) + 1) * s)
    linarith
  · have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    change (approx n s : ℝ) ≤ s
    rw [hc, div_le_iff₀ hn, mul_comm s]
    exact Int.floor_le _

/-- The path read back from its rational values. -/
def extend (z : ℚ → ℂ × ℝ × ℂ) : ℝ → ℂ × ℝ × ℂ :=
  fun s => limUnder atTop fun n => z (approx n s)

theorem measurable_extend : Measurable extend :=
  Measurable.of_eval fun s =>
    (StronglyMeasurable.limUnder (l := atTop) fun n =>
      (measurable_pi_apply (approx n s)).stronglyMeasurable).measurable

theorem extend_rationals {y : ℝ → ℂ × ℝ × ℂ} (hy : Continuous y) :
    extend (rationals y) = y :=
  funext fun s => ((hy.tendsto s).comp (tendsto_approx s)).limUnder_eq

theorem continuous_past {e : PlaneRay} (hU : Continuous e.U) (hX : Continuous e.X)
    (hη : Continuous e.η) (t : ℝ) : Continuous (e.past t) := by
  have hc : Continuous cis := by unfold cis; fun_prop
  have hm : Continuous fun s : ℝ => min s t := continuous_id.min continuous_const
  exact (hc.comp (hU.comp hm)).prodMk ((hX.comp hm).prodMk (hη.comp hm))

theorem measurable_extend_at :
    Measurable fun z : ℝ × (ℚ → ℂ × ℝ × ℂ) => extend z.2 z.1 := by
  have hn (n : ℕ) : Measurable fun z : ℝ × (ℚ → ℂ × ℝ × ℂ) => z.2 (approx n z.1) := by
    have hq : Measurable fun s : ℝ => approx n s :=
      (measurable_from_top (f := fun k : ℤ => (k : ℚ) / ((n : ℚ) + 1))).comp
        (Int.measurable_floor.comp (measurable_const.mul measurable_id))
    have h2 : Measurable fun w : (ℚ → ℂ × ℝ × ℂ) × ℚ => w.1 w.2 :=
      measurable_from_prod_countable_left fun q => measurable_pi_apply q
    exact h2.comp (measurable_snd.prodMk (hq.comp measurable_fst))
  exact (StronglyMeasurable.limUnder (l := atTop) fun n => (hn n).stronglyMeasurable).measurable

/-- The record rebuilt from a time and the rational values of the past. -/
def rebuild (ρ : ℝ) (z : ℝ × (ℚ → ℂ × ℝ × ℂ)) :=
  let y := extend z.2
  (z.1, y, CircleWord.reciprocal (-(y z.1).1.arg) (-(y z.1).1.arg - (y z.1).2.1) ρ)

theorem measurable_rebuild (ρ : ℝ) : Measurable (rebuild ρ) := by
  have hy : Measurable fun z : ℝ × (ℚ → ℂ × ℝ × ℂ) => extend z.2 :=
    measurable_extend.comp measurable_snd
  have hev := measurable_extend_at
  have hw : Measurable fun z : ℝ × (ℚ → ℂ × ℝ × ℂ) => -(extend z.2 z.1).1.arg :=
    (Complex.measurable_arg.comp (measurable_fst.comp hev)).neg
  exact measurable_fst.prodMk (hy.prodMk ((IGBlueprint.Lib.N20_0.measurable_reciprocalWord ρ).comp
    (hw.prodMk (hw.sub (measurable_fst.comp (measurable_snd.comp hev))))))

/-- On a continuous ray the record at `t` is rebuilt from `t` and the past. -/
theorem record_eq_rebuild (p : Seed) {e : PlaneRay} (he : e ∈ Good) (t : ℝ) :
    e.record p.ρ t = rebuild p.ρ (t, rationals (e.past t)) := by
  have hx : extend (rationals (e.past t)) = e.past t :=
    extend_rationals (continuous_past he.1 he.2.2 he.2.1 t)
  have hw : e.w t = -(cis (e.U t)).arg := by simp only [PlaneRay.w, fracTurn]
  have hv : e.v t = e.w t - e.X t := rfl
  change (t, e.past t, e.initial p.ρ t) = rebuild p.ρ (t, rationals (e.past t))
  simp only [rebuild, hx, PlaneRay.initial]
  rw [hv, hw]
  simp only [PlaneRay.past, min_self]

/-- At a finite time the stopped curve and the record are Borel functions of one another. -/
theorem curve_record_factor (p : Seed) (hp : p.good) {τ : PlaneRay → ℝ}
    (hτ : AEMeasurable τ p.rayLaw) :
    AEMeasurable (fun e : PlaneRay => e.prefixTo (τ e)) p.rayLaw ∧
    (∃ g, Measurable g ∧ ∀ᵐ e ∂p.rayLaw, e.prefixTo (τ e) = g (e.record p.ρ (τ e))) ∧
    (∃ g, Measurable g ∧ ∀ᵐ e ∂p.rayLaw, e.record p.ρ (τ e) = g (e.prefixTo (τ e))) := by
  have := (rayLaw_planeLaw p hp).1
  have hb1 : StandardBorelSpace (ℂ × ℝ × ℂ) := inferInstance
  have hb2 : StandardBorelSpace (ℚ → ℂ × ℝ × ℂ) := StandardBorelSpace.pi_countable
  have hb3 : StandardBorelSpace (ℝ × (ℚ → ℂ × ℝ × ℂ)) := StandardBorelSpace.prod
  have hstarts := ae_rayLaw_starts hp
  have hpass := ae_passive p hp
  have hcont : ∀ᵐ e ∂p.rayLaw, e ∈ IGBlueprint.Lib.N20_0.planeCont :=
    (rayLaw_planeLaw p hp).2.1.mono fun a ha =>
      ⟨IGBlueprint.Lib.N20_0.continuous_of_generated ha.1, ha.2.1⟩
  have hgood : ∀ᵐ e ∂p.rayLaw, e ∈ Good := hstarts.mono fun _ h => h.1.1
  have hstd : StdAe p.rayLaw := stdAe_ray hgood
  let H := fun e : PlaneRay => e.record p.ρ (τ e)
  have hH : AEMeasurable H p.rayLaw :=
    IGBlueprint.Lib.N20_0.aemeasurable_plane_record hcont hτ p.ρ
  have hpre : AEMeasurable (fun e : PlaneRay => e.prefixTo (τ e)) p.rayLaw := by
    refine ⟨prefCurve (hτ.mk τ), measurable_prefCurve hτ.measurable_mk, ?_⟩
    filter_upwards [hstarts, hτ.ae_eq_mk] with e h1 h2
    rw [prefCurve_eq _ h1.1, ← h2]
  let c := fun z : ℝ × (ℝ → ℂ × ℝ × ℂ) × CircleWord => (z.1, rationals z.2.1)
  have hc : Measurable c :=
    measurable_fst.prodMk (measurable_rationals.comp (measurable_fst.comp measurable_snd))
  let K := fun e : PlaneRay => c (H e)
  have hK : AEMeasurable K p.rayLaw := hc.comp_aemeasurable hH
  set E : Set PlaneRay := {e | e ∈ Good ∧ e.generated ∧ ∀ i, PassiveFrom e.U e.X i}
  have hE : ∀ᵐ e ∂p.rayLaw, e ∈ E := by
    filter_upwards [hstarts, hpass] with e h1 h2
    exact ⟨h1.1.1, h1.2.1, h2.2⟩
  have hpast : ∀ e ∈ E, ∀ t, Continuous (e.past t) := fun e he t =>
    continuous_past he.1.1 he.1.2.2 he.1.2.1 t
  have h1 : ∀ x ∈ E, ∀ y ∈ E, K x = K y → x.prefixTo (τ x) = y.prefixTo (τ y) := by
    intro x hx y hy hxy
    have ht : τ x = τ y := congrArg Prod.fst hxy
    have hr : rationals (x.past (τ x)) = rationals (y.past (τ y)) := congrArg Prod.snd hxy
    have hP : x.past (τ x) = y.past (τ x) := by
      rw [← extend_rationals (hpast x hx (τ x)), hr, ← ht, extend_rationals (hpast y hy (τ x))]
    have hη : EqOn x.η y.η (Iic (τ x)) := fun s hs => by
      have h := congrArg (fun f : ℝ → ℂ × ℝ × ℂ => (f s).2.2) hP
      simpa only [PlaneRay.past, min_eq_left (show s ≤ τ x from hs)] using h
    rw [← ht]
    exact (prefix_congr (hx.2.1 (τ x)) hη).symm
  have h2 : ∀ x ∈ E, ∀ y ∈ E, x.prefixTo (τ x) = y.prefixTo (τ y) → K x = K y := by
    intro x hx y hy hxy
    have ht : τ x = τ y :=
      le_antisymm (match_time (hx.2.1 _) (hy.2.1 _) hxy le_rfl).1
        (match_time (hy.2.1 _) (hx.2.1 _) hxy.symm le_rfl).1
    rw [← ht] at hxy
    have hη : EqOn x.η y.η (Iic (τ x)) := fun s hs =>
      (match_time (hx.2.1 _) (hy.2.1 _) hxy hs).2
    have hun : x.unmarked (τ x) = y.unmarked (τ x) := by
      funext s
      have hs : min s (τ x) ≤ τ x := min_le_right _ _
      exact Prod.ext (cis_U_le (hx.2.1 (τ x)) (hy.2.1 (τ x)) hη hx.1.1 hy.1.1 hs) (hη hs)
    have hP : x.past (τ x) = y.past (τ x) := by
      rw [← markMap_unmarked hx.1.1 hx.2.2, ← markMap_unmarked hy.1.1 hy.2.2, hun]
    change (τ x, rationals (x.past (τ x))) = (τ y, rationals (y.past (τ y)))
    rw [← ht, hP]
  refine ⟨hpre, ?_, ?_⟩
  · have : Nonempty Curve := ⟨default⟩
    obtain ⟨g, hg, hgK⟩ := inj_factor (P := p.rayLaw) hstd hK hpre (c := id) (d := id)
      measurable_id measurable_id (ae_of_all _ fun _ => rfl) hE h1
    exact ⟨g ∘ c, hg.comp hc, hgK⟩
  · obtain ⟨g, hg, hgP⟩ := inj_factor (P := p.rayLaw) hstd hpre hK (c := id) (d := id)
      measurable_id measurable_id (ae_of_all _ fun _ => rfl) hE h2
    refine ⟨rebuild p.ρ ∘ g, (measurable_rebuild p.ρ).comp hg, ?_⟩
    filter_upwards [hE, hgP] with e he hge
    change H e = rebuild p.ρ (g (e.prefixTo (τ e)))
    rw [← hge]
    have hx : extend (rationals (e.past (τ e))) = e.past (τ e) :=
      extend_rationals (hpast e he _)
    change (τ e, e.past (τ e), e.initial p.ρ (τ e)) = rebuild p.ρ (τ e, rationals (e.past (τ e)))
    have hw : e.w (τ e) = -(cis (e.U (τ e))).arg := by
      simp only [PlaneRay.w, fracTurn]
    have hv : e.v (τ e) = e.w (τ e) - e.X (τ e) := rfl
    simp only [rebuild, hx, PlaneRay.initial]
    rw [hv, hw]
    simp only [PlaneRay.past, min_self]

/-- A finite stopping time of the curve alone is a record stopping time. -/
theorem recordStop_of_curveStop (p : Seed) (hp : p.good) {τ : PlaneRay → ℝ}
    (hτ : AEMeasurable τ p.rayLaw)
    (hstop : ∀ t, Known p.rayLaw (observed fun e : PlaneRay => e.prefixTo t) {e | τ e ≤ t}) :
    RecordStop p.rayLaw PlaneRay.past τ := by
  refine ⟨hτ, fun t => ?_⟩
  obtain ⟨-, ⟨g, hg, hge⟩, -⟩ := curve_record_factor p hp (τ := fun _ => t) aemeasurable_const
  obtain ⟨B, ⟨C, hC, rfl⟩, hAB⟩ := hstop t
  let f := fun y : ℝ → ℂ × ℝ × ℂ => rebuild p.ρ (t, rationals y)
  have hf : Measurable f :=
    (measurable_rebuild p.ρ).comp (measurable_const.prodMk measurable_rationals)
  refine ⟨(fun e : PlaneRay => e.past t) ⁻¹' ((fun y => g (f y)) ⁻¹' C),
    ⟨_, (hg.comp hf) hC, rfl⟩, ?_⟩
  have hrec : ∀ᵐ e ∂p.rayLaw, e.record p.ρ t = f (e.past t) := by
    filter_upwards [ae_rayLaw_starts hp] with e he
    have hx : extend (rationals (e.past t)) = e.past t :=
      extend_rationals (continuous_past he.1.1.1 he.1.1.2.2 he.1.1.2.1 t)
    have hw : e.w t = -(cis (e.U t)).arg := by simp only [PlaneRay.w, fracTurn]
    have hv : e.v t = e.w t - e.X t := rfl
    change (t, e.past t, e.initial p.ρ t) = rebuild p.ρ (t, rationals (e.past t))
    simp only [rebuild, hx, PlaneRay.initial]
    rw [hv, hw]
    simp only [PlaneRay.past, min_self]
  filter_upwards [hAB, hge, hrec] with e h1 h2 h3
  rw [h1, mem_preimage, mem_preimage, mem_preimage, h2, h3]

/-- The stopped curve and the record read the same completed σ-algebra. -/
theorem readSigma_curve_record (p : Seed) (hp : p.good) (J : Measure (PlanePair p))
    (hJ : J.map Prod.fst = p.rayLaw) {τ : PlaneRay → ℝ} (hτ : AEMeasurable τ p.rayLaw) :
    readSigma J (fun x => x.1.prefixTo (τ x.1)) = readSigma J (fun x => x.1.record p.ρ (τ x.1)) := by
  obtain ⟨-, ⟨g, hg, hge⟩, ⟨k, hk, hke⟩⟩ := curve_record_factor p hp hτ
  rw [← hJ] at hge hke
  have h1 := ae_of_ae_map measurable_fst.aemeasurable hge
  have h2 := ae_of_ae_map measurable_fst.aemeasurable hke
  exact IGBlueprint.Lib.N26_1.readSigma_eq_of_mutual_factor k hk (h2.mono fun _ h => h.symm)
    g hg (h1.mono fun _ h => h.symm)

/-- Theorem 1.6 (and 1.1, 1.4), the Markov property in the whole plane at a finite stopping time
of the curve, conditioning on the curve up to that time alone. The mean is taken on the whole
complement of the stopped curve, the cut-off components included, with one integer. -/
theorem plane_markov_curve (p : Seed) (hp : p.good) (J : Measure (PlanePair p))
    (hJ : PlanePrescription p J) (hJf : J.map Prod.fst = p.rayLaw) {τ : PlaneRay → ℝ}
    (hτ : AEMeasurable τ p.rayLaw)
    (hstop : ∀ t, Known p.rayLaw (observed fun e : PlaneRay => e.prefixTo t) {e | τ e ≤ t}) :
    ∃ M : PlanePair p → PlaneField,
      (∀ᵐ x ∂J, x.1.hasBanks p (τ x.1) ∧
        ∃ n : ℤ, Represents (M x) (x.1.outside (τ x.1))
          (fun z => x.1.mean p (τ x.1) z + n*p.r)) ∧
      ModGreenGiven J (readSigma J (fun x => x.1.prefixTo (τ x.1))) Prod.snd M
        (fun x => x.1.outside (τ x.1)) := by
  have hr := recordStop_of_curveStop p hp hτ hstop
  rw [readSigma_curve_record p hp J hJf hτ]
  exact hJ.2.2.2 τ (by rw [hJf]; exact hr)

/-- There is a coupling of the ray with the whole-plane field with that Markov property at every
finite stopping time of the curve. -/
theorem exists_plane_markov_curve (p : Seed) (hp : p.good) :
    ∃ J : Measure (PlanePair p), Coupling J p.rayLaw (wpField p.r) ∧ PlanePrescription p J ∧
      ∀ τ : PlaneRay → ℝ, AEMeasurable τ p.rayLaw →
        (∀ t, Known p.rayLaw (observed fun e : PlaneRay => e.prefixTo t) {e | τ e ≤ t}) →
        ∃ M : PlanePair p → PlaneField,
          (∀ᵐ x ∂J, x.1.hasBanks p (τ x.1) ∧
            ∃ n : ℤ, Represents (M x) (x.1.outside (τ x.1))
              (fun z => x.1.mean p (τ x.1) z + n*p.r)) ∧
          ModGreenGiven J (readSigma J (fun x => x.1.prefixTo (τ x.1))) Prod.snd M
            (fun x => x.1.outside (τ x.1)) := by
  obtain ⟨J, hc, hJ, -⟩ := IGBlueprint.Lib.N21_2.exists_complete_entrance p hp
  exact ⟨J, hc, hJ, fun τ hτ hstop =>
    plane_markov_curve p hp J hJ hc.1 hτ hstop⟩

end IGBlueprint.PrintedIV
