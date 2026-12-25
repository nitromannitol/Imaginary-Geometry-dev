import IGBlueprint.Lib.PrintedP1Exhaust
import IGBlueprint.Lib.PrintedP1BesideDefs
import IGBlueprint.Lib.PrintedP1StopLifts
import IGBlueprint.Lib.PrintedP1MeanField
import IGBlueprint.Lib.PrintedP1Comap
import IGBlueprint.Lib.PrintedP1SameGeom
import IGBlueprint.Lib.PrintedIV1_1UniqueSame
import IGBlueprint.Lib.N21_2ConditionalGaussian
import IGBlueprint.Lib.N25_2GffLaw
import IGBlueprint.Lib.N26_1FinPlate
import IGBlueprint.Lib.N30_5FinMkCov
import IGBlueprint.Lib.PrintedP1GreenContinua
import IGBlueprint.Lib.PrintedP1GreenClosure

/-!
# The field given the path up to any stopping time, the end time included

The path is stopped in each window of the exhaustion. The records of the stopped lifted paths increase,
the conditional laws of the single windows give the conditional mean at each step, and martingale
convergence gives the law given all of them. The Green forms of the earlier complements converge to the
Green form of the complement of the closure of the whole stopped path, because the earlier stopped paths
are increasing continua. The Green form of a domain does not change when the removed set is replaced by
its closure, so this is also the Green form of the complement of the path itself. Nothing is used about
the path near the boundary of the domain.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedIV.UpTo

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N22_1Fin
open IGBlueprint.Lib.N22_1 (liftRay)
open IGBlueprint.PrintedIV IGBlueprint.PrintedIV.Exhaust

variable {U : Window}

/-! ## The completed record -/

theorem condExp_of_ae_sets {Ω E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {m1 m2 m0 : MeasurableSpace Ω} {μ : @Measure Ω m0} [IsFiniteMeasure μ]
    (h12 : m1 ≤ m2) (h2 : m2 ≤ m0)
    (hs : ∀ s, MeasurableSet[m2] s → ∃ t, MeasurableSet[m1] t ∧ s =ᵐ[μ] t)
    {f : Ω → E} (hf : Integrable f μ) : μ[f|m2] =ᵐ[μ] μ[f|m1] := by
  refine (ae_eq_condExp_of_forall_setIntegral_eq h2 hf
    (fun s _ _ => integrable_condExp.integrableOn) (fun s hs2 _ => ?_)
    (stronglyMeasurable_condExp.mono h12).aestronglyMeasurable).symm
  obtain ⟨t, ht, hst⟩ := hs s hs2
  rw [setIntegral_congr_set hst, setIntegral_condExp (h12.trans h2) hf ht,
    setIntegral_congr_set hst]

theorem comap_le_readSigma {Ω H : Type} [MeasurableSpace Ω] [MeasurableSpace H] (P : Measure Ω)
    {F : Ω → H} (hF : Measurable F) :
    MeasurableSpace.comap F inferInstance ≤ readSigma P F := by
  intro s hs
  obtain ⟨C, hC, rfl⟩ := hs
  exact IGBlueprint.Lib.N22_1Fin.mem_readSigma.2 ⟨hF hC, C, hC, Eventually.of_forall fun _ => Iff.rfl⟩

theorem readSigma_le_of_comp {Ω H H' : Type} [MeasurableSpace Ω] [MeasurableSpace H]
    [MeasurableSpace H'] (P : Measure Ω) {F : Ω → H} {G : Ω → H'} {ψ : H' → H} (hψ : Measurable ψ)
    (h : ∀ᵐ x ∂P, F x = ψ (G x)) : readSigma P F ≤ readSigma P G := by
  intro s hs
  obtain ⟨hsm, C, hC, hsC⟩ := IGBlueprint.Lib.N22_1Fin.mem_readSigma.1 hs
  refine IGBlueprint.Lib.N22_1Fin.mem_readSigma.2 ⟨hsm, ψ ⁻¹' C, hψ hC, ?_⟩
  filter_upwards [h, hsC] with x h1 h2
  show x ∈ s ↔ ψ (G x) ∈ C
  rw [← h1]
  exact h2

/-- The mean of a variable whose conditional law given a record is a centred Gaussian about `M`. -/
theorem condExp_of_chars {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {P : Measure Ω}
    [IsProbabilityMeasure P] {H : Ω → Z} (hH : Measurable H) {X M v : Ω → ℝ} (hX : Measurable X)
    (hXi : Integrable X P) (hv : ∀ x, 0 ≤ v x)
    (hchar : ∀ q : ℚ, P[fun x => cis ((q : ℝ) * X x)|readSigma P H] =ᵐ[P]
      fun x => charGaussian ((q : ℝ) * M x) ((q : ℝ) ^ 2 * v x)) :
    P[X|readSigma P H] =ᵐ[P] M := by
  have hcis : Continuous cis := IGBlueprint.Lib.N22_1Fin.continuous_cis
  have hlaw : ∀ q : ℚ, ∀ᵐ x ∂P, (∫ y, cis ((q : ℝ) * y) ∂condDistrib X H P (H x)) =
      charGaussian ((q : ℝ) * M x) ((q : ℝ) ^ 2 * v x) := fun q => by
    have h := IGBlueprint.Lib.N21_2.condExp_readSigma_condDistrib (P := P) hH hX.aemeasurable
      (f := fun y : ℝ => cis ((q : ℝ) * y))
      (hcis.measurable.comp (measurable_const_mul _))
      (fun y => (IGBlueprint.Lib.N22_1Fin.norm_cis _).le)
    exact h.symm.trans (hchar q)
  have hgauss : ∀ᵐ x ∂P, condDistrib X H P (H x) = gaussianReal (M x) (v x).toNNReal := by
    filter_upwards [ae_all_iff.2 hlaw] with x hx
    have h := IGBlueprint.Lib.N21_2.gaussian_of_rational_chars
      (μ := condDistrib X H P (H x)) (X := id) measurable_id (M x) (v x) (hv x) hx
    rwa [Measure.map_id] at h
  have h1 : P[X|MeasurableSpace.comap H inferInstance] =ᵐ[P] M := by
    refine (condExp_ae_eq_integral_condDistrib' hH hXi).trans ?_
    filter_upwards [hgauss] with x hx
    rw [hx, integral_id_gaussianReal]
  have h12 := comap_le_readSigma P hH
  refine (condExp_of_ae_sets h12 (IGBlueprint.Lib.N21_3.readSigma_le P H) (fun s hs => ?_)
    hXi).trans h1
  obtain ⟨-, C, hC, hsC⟩ := IGBlueprint.Lib.N22_1Fin.mem_readSigma.1 hs
  exact ⟨H ⁻¹' C, ⟨C, hC, rfl⟩, eventuallyEq_set.2 hsC⟩

/-- Martingale convergence for complex variables. -/
theorem tendsto_condExp_complex {Ω : Type} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] (ℱ : Filtration ℕ m0) {f : Ω → ℂ} (hf : Integrable f μ) :
    ∀ᵐ x ∂μ, Tendsto (fun n => (μ[f|ℱ n]) x) atTop (𝓝 ((μ[f|⨆ n, ℱ n]) x)) := by
  have key : ∀ T : ℂ →L[ℝ] ℝ, ∀ᵐ x ∂μ,
      Tendsto (fun n => T ((μ[f|ℱ n]) x)) atTop (𝓝 (T ((μ[f|⨆ n, ℱ n]) x))) := fun T => by
    have h1 : ∀ᵐ x ∂μ, ∀ n, T ((μ[f|ℱ n]) x) = (μ[fun y => T (f y)|ℱ n]) x :=
      ae_all_iff.2 fun n => T.comp_condExp_comm hf
    have h2 : ∀ᵐ x ∂μ, T ((μ[f|⨆ n, ℱ n]) x) = (μ[fun y => T (f y)|⨆ n, ℱ n]) x :=
      T.comp_condExp_comm hf
    filter_upwards [h1, h2, tendsto_ae_condExp (μ := μ) (ℱ := ℱ) (fun y => T (f y))]
      with x a b c
    simp only [a, b]
    exact c
  filter_upwards [key Complex.reCLM, key Complex.imCLM] with x hr hi
  have h := (Complex.continuous_ofReal.tendsto _ |>.comp hr).add
    ((Complex.continuous_ofReal.tendsto _ |>.comp hi).mul_const Complex.I)
  simp only [Function.comp_def, Complex.reCLM_apply, Complex.imCLM_apply,
    Complex.re_add_im] at h
  exact h

/-! ## Stopped paths -/

theorem absolute_absolute (a : PlaneRay) (s t : ℝ) :
    (a.absolute s).absolute t = a.absolute (min s t) := by
  unfold PlaneRay.absolute
  simp only [Function.comp_def, min_assoc]

theorem exitTime_of_eta {e e' : PlaneRay} (h : e.η = e'.η) (V : Window) :
    e.exitTime V = e'.exitTime V := by
  unfold PlaneRay.exitTime
  rw [h]

/-- The exit of a window is a stop of the past. Only the exit itself is asked of the path. -/
theorem recordStop_exit_leaves {P : Measure PlaneRay} {V : Window} (h0V : (0 : ℂ) ∈ points V)
    (hP : ∀ᵐ a ∂P, a ∈ IGBlueprint.Lib.N20_0.planeCont ∧
      (a.η (a.exitTime V) ∉ points V ∧ ∀ s < a.exitTime V, a.η s ∈ points V) ∧
      Tendsto a.η atBot (𝓝 0)) :
    RecordStop P PlaneRay.past fun a => a.exitTime V := by
  refine ⟨IGBlueprint.Lib.N22_1.aemeasurable_exitTime measurable_id (hP.mono fun _ h => h.1) V,
    fun t => ?_⟩
  refine ⟨(fun a : PlaneRay => a.past t) ⁻¹' (⋂ k : ℕ, ⋃ q : ℚ,
      {f | (f (q : ℝ)).2.2 ∈ thickening (1 / ((k : ℝ) + 1)) (points V)ᶜ}),
    MeasurableSpace.measurableSet_comap.2 ⟨_, ?_, rfl⟩, ?_⟩
  · refine MeasurableSet.iInter fun k => MeasurableSet.iUnion fun q => ?_
    exact isOpen_thickening.measurableSet.preimage
      ((measurable_snd.comp measurable_snd).comp (measurable_pi_apply (q : ℝ)))
  filter_upwards [hP] with a ha
  obtain ⟨hc, hs, hz⟩ := ha
  have hη : Continuous a.η := hc.1.2
  show a.exitTime V ≤ t ↔ a.past t ∈ ⋂ k : ℕ, ⋃ q : ℚ,
    {f : ℝ → ℂ × ℝ × ℂ | (f (q : ℝ)).2.2 ∈ thickening (1 / ((k : ℝ) + 1)) (points V)ᶜ}
  have hmem : a.past t ∈ (⋂ k : ℕ, ⋃ q : ℚ,
      {f : ℝ → ℂ × ℝ × ℂ | (f (q : ℝ)).2.2 ∈ thickening (1 / ((k : ℝ) + 1)) (points V)ᶜ}) ↔
      ∀ k : ℕ, ∃ q : ℚ, a.η (min (q : ℝ) t) ∈ thickening (1 / ((k : ℝ) + 1)) (points V)ᶜ := by
    simp only [mem_iInter, mem_iUnion]
    rfl
  rw [hmem]
  constructor
  · intro hT k
    have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    have h1 : ∀ᶠ u in 𝓝 (a.exitTime V), dist (a.η u) (a.η (a.exitTime V)) <
        1 / ((k : ℝ) + 1) := Metric.tendsto_nhds.1 (hη.tendsto _) _ hpos
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 h1
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (sub_lt_self (a.exitTime V) hε)
    refine ⟨q, ?_⟩
    rw [min_eq_left (hq2.le.trans hT)]
    refine mem_thickening_iff.2 ⟨a.η (a.exitTime V), hs.1, hball ?_⟩
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩
  · intro h
    by_contra hT
    rw [not_le] at hT
    have hK : IsCompact (a.trace t) := IGBlueprint.PrintedIV.Same.isCompact_trace_cont hη hz t
    have hKV : a.trace t ⊆ points V := by
      refine insert_subset h0V ?_
      rintro _ ⟨u, hu, rfl⟩
      exact hs.2 u (lt_of_le_of_lt hu hT)
    obtain ⟨δ, hδ, hsub⟩ := hK.exists_thickening_subset_open V.isOpen hKV
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
    obtain ⟨q, hq⟩ := h k
    obtain ⟨w, hw, hd⟩ := mem_thickening_iff.1 hq
    refine hw (hsub (mem_thickening_iff.2 ⟨a.η (min (q : ℝ) t), ?_, ?_⟩))
    · exact Or.inr ⟨min (q : ℝ) t, show min (q : ℝ) t ≤ t from min_le_right _ _, rfl⟩
    · rw [dist_comm]
      exact hd.trans hk

theorem greenGiven_congr {Ω : Type} {G : MeasurableSpace Ω} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {h M M' : Ω → Fld U} {A A' : Ω → Set ℂ} (hM : M =ᵐ[P] M')
    (hA : A =ᵐ[P] A') (hG : GreenGiven P G h M A) : GreenGiven P G h M' A' := by
  obtain ⟨h1, h2, h3⟩ := hG
  refine ⟨h1.congr hM, fun B hB => ?_, fun φ => ?_⟩
  · obtain ⟨S, hS, he⟩ := h2 B hB
    refine ⟨S, hS, ?_⟩
    filter_upwards [he, hM] with x hx hx'
    show M' x ∈ B ↔ x ∈ S
    rw [← hx']
    exact hx
  · filter_upwards [h3 φ, hM, hA] with x hx hx' hx''
    rw [hx, hx', hx'']

/-! ## The theorem -/

/-- At every window the stop and lift of `F` is a lift of the path at its exit from that window:
for each `i` there is a turn number `N` which is a lift in the sense of `LiftAt` at that exit and
for which `(F x i).2` is the lifted path. -/
def ExitLifts (p : Seed) (m : ℂ → ℝ) (W : ℕ → Window) (J : Measure (MaxPair U))
    (F : MaxPair U → ℕ → ℝ × PlaneRay) : Prop :=
  ∀ i, ∃ N : ExitPair U → ℤ,
    LiftAt p m (J.map fun x => (x.1 i, x.2)) (fun e => e.exitTime (W i)) N ∧
    ∀ᵐ x ∂J, (F x i).2 = liftRay ((x.1 i).noLift ((x.1 i).exitTime (W i))) (N (x.1 i, x.2))

lemma absolute_liftRay_noLift (e : PlaneRay) (t : ℝ) (n : ℤ) :
    (liftRay (e.noLift t) n).absolute t = liftRay (e.noLift t) n := by
  have h : ∀ s, min t (min t s) = min t s := fun s => min_eq_right (min_le_left _ _)
  have h1 : ∀ s, min (min t s) t = min s t := fun s => by
    rw [min_eq_left (min_le_left t s), min_comm]
  show (⟨_, _, _⟩ : PlaneRay) = ⟨_, _, _⟩
  congr 1
  · funext s
    show fracTurn (e.U t) + (e.U (min (min t s) t) - e.U t) + (n : ℝ) * fullTurn
      = fracTurn (e.U t) + (e.U (min s t) - e.U t) + (n : ℝ) * fullTurn
    rw [h1]
  · funext s
    show e.X (min t (min t s)) = e.X (min t s)
    rw [h]
  · funext s
    show e.η (min t (min t s)) = e.η (min t s)
    rw [h]

lemma exitLifts_of_end {p : Seed} {m : ℂ → ℝ} {W : ℕ → Window} {J : Measure (MaxPair U)}
    {σ : Ray → WithTop ℝ} {F : MaxPair U → ℕ → ℝ × PlaneRay} (h : ExitLiftsEnd p m W J σ F)
    (hσ : σ = fun _ => ⊤) : ExitLifts p m W J F := fun i =>
  let ⟨N, h1, h2⟩ := h i
  ⟨N, h1, h2.mono fun x hx => hx fun _ => le_top.trans_eq (congrFun hσ x.1).symm⟩

/-- The field given the path up to any stopping time, with the fact that on the event that the
stopping time is past every exit time the lifts are the lifts at the exits of the windows. -/
theorem printed_upTo_lifted_end (p : Seed) (hp : p.good) (_hq : flowing p.q) (U : Window)
    (m : ℂ → ℝ) (hU : properData U m) (W : ℕ → Window) (hW : Exhausts U W) (J : Measure (MaxPair U))
    (hJ : PrintedMaximal p m W J) (σ : Ray → WithTop ℝ) (hσ : UpToBoundary W J σ) :
    ∃ (F : MaxPair U → ℕ → ℝ × PlaneRay) (Mi : ℕ → MaxPair U → Fld U) (M : MaxPair U → Fld U),
      LawUpTo p m W J σ F Mi M ∧ ExitLiftsEnd p m W J σ F := by
  haveI := hJ.1
  have hadm := maximal_adm hJ
  choose τ hτrec hτeq using hσ
  have h0 : ∀ i, (0 : ℂ) ∈ points (W i) := fun i => (hW.1 i).1.1
  have hsub : ∀ i n, i ≤ n → points (W i) ⊆ points (W n) := fun i n h => exhausts_mono hW h
  let pr : ℕ → MaxPair U → ExitPair U := fun i x => (x.1 i, x.2)
  have hpr : ∀ i, Measurable (pr i) := fun i => measurable_piece i
  let Ji : ℕ → Measure (ExitPair U) := fun i => J.map (pr i)
  have hJi : ∀ i, IsProbabilityMeasure (Ji i) := fun i =>
    (Measure.isProbabilityMeasure_map_iff (hpr i).aemeasurable).2 inferInstance
  have hxm : ∀ i, Measurable (fun x : MaxPair U => x.1 i) := fun i =>
    (measurable_pi_apply i).comp measurable_fst
  have hfst : ∀ i, (Ji i).map Prod.fst = J.map (fun x => x.1 i) := fun i => by
    show (J.map _).map Prod.fst = _
    rw [Measure.map_map measurable_fst (hpr i)]; rfl
  have hA : ∀ i, ∀ᵐ y ∂Ji i, Adm p (W i) y.1 := fun i => (hJ.2.2 i).2.1
  have hgood : ∀ i, ∀ᵐ y ∂Ji i, y.1 ∈ IGBlueprint.Lib.N22_1Fin.Good := fun i =>
    (hA i).mono fun y h => h.good
  have hgoodf : ∀ i, ∀ᵐ e ∂(Ji i).map Prod.fst, e ∈ IGBlueprint.Lib.N22_1Fin.Good := fun i => by
    haveI := hJi i
    exact IGBlueprint.Lib.N22_1Fin.ae_map_fst (hgood i) (hgood i)
  -- facts about one admissible path of a later window
  have hfirst : ∀ i n, i ≤ n → ∀ e : PlaneRay, Adm p (W n) e →
      (e.η (e.exitTime (W i)) ∉ points (W i) ∧ ∀ s < e.exitTime (W i), e.η s ∈ points (W i)) ∧
      e.exitTime (W i) ≤ e.exitTime (W n) := by
    intro i n hin e he
    have hl := he.leaves_sub (h0 i) (hsub i n hin)
    have hl' := he.leaves_sub (h0 n) Subset.rfl
    refine ⟨hl, ?_⟩
    by_contra h
    rw [not_le] at h
    exact hl'.1 (hsub i n hin (hl.2 _ h))
  -- the exit stops
  have hexit : ∀ i n, i ≤ n →
      RecordStop ((Ji n).map Prod.fst) PlaneRay.past (fun e => e.exitTime (W i)) := by
    intro i n hin
    haveI := hJi n
    refine recordStop_exit_leaves (h0 i) ?_
    refine IGBlueprint.Lib.N22_1Fin.ae_map_fst
      (p := fun a : PlaneRay => a ∈ IGBlueprint.Lib.N20_0.planeCont ∧
        (a.η (a.exitTime (W i)) ∉ points (W i) ∧ ∀ s < a.exitTime (W i), a.η s ∈ points (W i)) ∧
        Tendsto a.η atBot (𝓝 0)) (hgood n) ((hA n).mono fun y hy => ?_)
    exact ⟨⟨⟨hy.good.1, hy.good.2.1⟩, hy.good.2.2⟩, (hfirst i n hin _ hy).1, hy.tendsto⟩
  have hle : ∀ i, ∀ᵐ y ∂Ji i, τ i y.1 ≤ y.1.exitTime (W i) := by
    intro i
    haveI := hJi i
    have hle' : ∀ᵐ e ∂J.map (fun x => x.1 i), τ i e ≤ e.exitTime (W i) :=
      ae_le_map (hxm i) (hτrec i).1
        (by rw [← hfst]; exact IGBlueprint.Lib.N22_1Fin.aemeasurable_exitTime (hgoodf i) (W i))
        ((hτeq i).mono fun x hx => by
          have h := hx.trans_le (min_le_right _ _)
          exact WithTop.coe_le_coe.1 h)
    rw [← hfst] at hle'
    exact ae_of_ae_map measurable_fst.aemeasurable hle'
  -- the lifts at the stop and at the exit
  have hlift : ∀ i, ∃ N : ExitPair U → ℤ, LiftAt p m (Ji i) (τ i) N := fun i => by
    haveI := hJi i
    exact lift_law p hp U m hU (W i) (hW.1 i).1 (Ji i) (hJ.2.2 i) (τ i)
      (by rw [hfst]; exact hτrec i) (hle i)
  have hliftT : ∀ i, ∃ N : ExitPair U → ℤ,
      LiftAt p m (Ji i) (fun e => e.exitTime (W i)) N := fun i => by
    haveI := hJi i
    exact lift_law p hp U m hU (W i) (hW.1 i).1 (Ji i) (hJ.2.2 i) _ (hexit i i le_rfl)
      (Eventually.of_forall fun _ => le_rfl)
  choose N hN using hlift
  choose NT hNT using hliftT
  let E : ℕ → ExitPair U → PlaneRay := fun i y =>
    liftRay (y.1.noLift (y.1.exitTime (W i))) (NT i y)
  let Fi0 : ℕ → ExitPair U → ℝ × PlaneRay := fun i y =>
    (τ i y.1, liftRay (y.1.noLift (τ i y.1)) (N i y))
  have hsame : ∀ i, ∀ᵐ y ∂Ji i, (Fi0 i y).2 = (E i y).absolute (τ i y.1) := fun i => by
    haveI := hJi i
    exact IGBlueprint.PrintedIV.Same.lift_same_of_law lift_law p hp U m hU (W i) (hW.1 i).1 (Ji i) (hJ.2.2 i) (τ i)
      (by rw [hfst]; exact hτrec i) (hle i) (N i) (NT i) (hN i) (hNT i)
  -- the lift at the exit of a window is read from the lift at the exit of the next one
  have hread : ∀ᵐ x ∂J, ∀ i, (x.1 (i+1)).absolute ((x.1 (i+1)).exitTime (W i)) = x.1 i ∧
      (x.1 (i+1)).exitTime (W i) = (x.1 i).exitTime (W i) := by
    filter_upwards [hadm, hJ.2.1] with x ha hc i
    obtain ⟨h1, h2, -⟩ := read_earlier hW hc ha (Nat.le_succ i)
    exact ⟨by rw [← h2]; exact h1.symm, h2.symm⟩
  have hcompat : ∀ i, ∀ᵐ x ∂J,
      (E (i+1) (pr (i+1) x)).absolute ((x.1 i).exitTime (W i)) = E i (pr i x) := by
    intro i
    haveI := hJi i
    haveI := hJi (i+1)
    have hgm : AEMeasurable (fun e : PlaneRay => e.absolute (e.exitTime (W i)))
        ((Ji (i+1)).map Prod.fst) :=
      IGBlueprint.Lib.N22_1Fin.aemeasurable_absolute (hgoodf (i+1))
        (IGBlueprint.Lib.N22_1Fin.aemeasurable_exitTime (hgoodf (i+1)) (W i))
    let r : ExitPair U → ExitPair U := fun y => (hgm.mk _ y.1, y.2)
    have hr : Measurable r := (hgm.measurable_mk.comp measurable_fst).prodMk measurable_snd
    have hrae : ∀ᵐ y ∂Ji (i+1), r y = (y.1.absolute (y.1.exitTime (W i)), y.2) :=
      (ae_of_ae_map measurable_fst.aemeasurable hgm.ae_eq_mk).mono fun y hy =>
        congrArg (fun z => (z, y.2)) hy.symm
    have hrπ : ∀ᵐ x ∂J, r (pr (i+1) x) = pr i x := by
      filter_upwards [hread, ae_of_ae_map (hpr (i+1)).aemeasurable hrae] with x h1 h2
      beta_reduce at h2
      rw [h2]
      show ((x.1 (i+1)).absolute ((x.1 (i+1)).exitTime (W i)), x.2) = (x.1 i, x.2)
      rw [(h1 i).1]
    have hmap : (Ji (i+1)).map r = Ji i := by
      show (J.map (pr (i+1))).map r = J.map (pr i)
      rw [Measure.map_map hr (hpr (i+1))]
      exact Measure.map_congr hrπ
    have hfacts : ∀ᵐ y ∂Ji (i+1),
        (r y).1.exitTime (W i) = y.1.exitTime (W i) ∧
        (r y).1.noLift (y.1.exitTime (W i)) = y.1.noLift (y.1.exitTime (W i)) ∧
        (r y).1.trace ((r y).1.exitTime (W i)) = y.1.trace (y.1.exitTime (W i)) := by
      filter_upwards [hA (i+1), hrae] with y hy h
      have hf := (hfirst i (i+1) (Nat.le_succ i) _ hy).1
      have h1 : (r y).1.exitTime (W i) = y.1.exitTime (W i) := by
        rw [h]
        exact IGBlueprint.Lib.N22_1.exitTime_absolute_of_first le_rfl hf.1 hf.2
      refine ⟨h1, by rw [h]; exact noLift_absolute _ le_rfl, ?_⟩
      rw [h1, h]
      show insert 0 ((fun s => y.1.η (min (y.1.exitTime (W i)) s)) '' Iic _) = insert 0 (_ '' Iic _)
      congr 1
      refine image_congr fun s hs => ?_
      rw [min_eq_right (show s ≤ y.1.exitTime (W i) from hs)]
    let N2 : ExitPair U → ℤ := fun y => NT i (r y)
    have hN2 : LiftAt p m (Ji (i+1)) (fun e => e.exitTime (W i)) N2 := by
      obtain ⟨hFT, MT, hgrT, hGT⟩ := hNT i
      let FT : ExitPair U → ℝ × PlaneRay := fun y =>
        (y.1.exitTime (W i), liftRay (y.1.noLift (y.1.exitTime (W i))) (NT i y))
      have hFT' : AEMeasurable FT ((Ji (i+1)).map r) := by rw [hmap]; exact hFT
      have heq : ∀ᵐ y ∂Ji (i+1), FT (r y) =
          (y.1.exitTime (W i), liftRay (y.1.noLift (y.1.exitTime (W i))) (N2 y)) :=
        hfacts.mono fun y hy => by
          show ((r y).1.exitTime (W i), liftRay ((r y).1.noLift ((r y).1.exitTime (W i))) _) = _
          rw [hy.1, hy.2.1]
      refine ⟨(hFT'.comp_measurable hr).congr heq, fun y => MT (r y), ?_, ?_⟩
      · have h := ae_of_ae_map (μ := Ji (i+1)) hr.aemeasurable
          (p := fun z : ExitPair U => (liftRay (z.1.noLift (z.1.exitTime (W i))) (NT i z)).grounded
            p m (z.1.exitTime (W i)) (MT z)) (by rw [hmap]; exact hgrT)
        filter_upwards [h, hfacts] with y hy hf
        beta_reduce at hy
        rw [hf.1, hf.2.1] at hy
        exact hy
      · have hG' : GreenGiven ((Ji (i+1)).map r) (readSigma ((Ji (i+1)).map r) FT) Prod.snd MT
            (fun z => points U \ z.1.trace (z.1.exitTime (W i))) := by rw [hmap]; exact hGT
        have h := greenGiven_comap (P := Ji (i+1)) hr hFT' measurable_snd hG'
        rw [IGBlueprint.Lib.N22_1Fin.readSigma_congr heq] at h
        refine greenGiven_congr EventuallyEq.rfl (hfacts.mono fun y hy => ?_) h
        show points U \ (r y).1.trace ((r y).1.exitTime (W i)) = _
        rw [hy.2.2]
    have hle2 : ∀ᵐ y ∂Ji (i+1), y.1.exitTime (W i) ≤ y.1.exitTime (W (i+1)) :=
      (hA (i+1)).mono fun y hy => (hfirst i (i+1) (Nat.le_succ i) _ hy).2
    have hS := IGBlueprint.PrintedIV.Same.lift_same_of_law lift_law p hp U m hU (W (i+1)) (hW.1 (i+1)).1 (Ji (i+1))
      (hJ.2.2 (i+1)) (fun e => e.exitTime (W i)) (hexit i (i+1) (Nat.le_succ i)) hle2 N2 (NT (i+1))
      hN2 (hNT (i+1))
    filter_upwards [ae_of_ae_map (hpr (i+1)).aemeasurable hS,
      ae_of_ae_map (hpr (i+1)).aemeasurable hfacts, hrπ, hread] with x h1 h2 h3 h4
    beta_reduce at h1 h2 h3
    have h7 : (pr (i+1) x).1.exitTime (W i) = (x.1 i).exitTime (W i) := (h4 i).2
    have h5 : N2 (pr (i+1) x) = NT i (pr i x) := by
      show NT i (r (pr (i+1) x)) = _
      rw [h3]
    have h6 : (pr (i+1) x).1.noLift ((pr (i+1) x).1.exitTime (W i)) =
        (x.1 i).noLift ((x.1 i).exitTime (W i)) :=
      h2.2.1.symm.trans ((congrArg (fun y : ExitPair U =>
        y.1.noLift ((pr (i+1) x).1.exitTime (W i))) h3).trans
        (congrArg (fun t => (x.1 i).noLift t) h7))
    rw [h5, h6, h7] at h1
    exact h1.symm
  -- the stops and the lifts in the coupling of the whole path
  have hF0 : ∀ i, AEMeasurable (Fi0 i) (Ji i) := fun i => (hN i).1
  have hM0 : ∀ i, ∃ M : ExitPair U → Fld U,
      (∀ᵐ y ∂Ji i, (Fi0 i y).2.grounded p m (τ i y.1) (M y)) ∧
      GreenGiven (Ji i) (readSigma (Ji i) (Fi0 i)) Prod.snd M
        (fun y => points U \ y.1.trace (τ i y.1)) := fun i => (hN i).2
  choose M0 hgr hG using hM0
  let Φ : ℕ → ExitPair U → ℝ × PlaneRay := fun i => (hF0 i).mk (Fi0 i)
  have hΦ : ∀ i, Measurable (Φ i) := fun i => (hF0 i).measurable_mk
  let Fm : ℕ → MaxPair U → ℝ × PlaneRay := fun i x => Φ i (pr i x)
  have hFm : ∀ i, Measurable (Fm i) := fun i => (hΦ i).comp (hpr i)
  have hFae : ∀ i, ∀ᵐ x ∂J, Fm i x = Fi0 i (pr i x) := fun i =>
    (ae_of_ae_map (hpr i).aemeasurable (hF0 i).ae_eq_mk).mono fun x hx => hx.symm
  let Mi : ℕ → MaxPair U → Fld U := fun i x => M0 i (pr i x)
  let R : ℕ → MaxPair U → Set ℂ := fun i x => (x.1 i).trace (τ i (x.1 i))
  have hGi : ∀ i, GreenGiven J (readSigma J (Fm i)) Prod.snd (Mi i)
      (fun x => points U \ R i x) := fun i => by
    have h := greenGiven_comap (P := J) (hpr i) (hF0 i) (h' := Prod.snd) measurable_snd (hG i)
    rw [IGBlueprint.Lib.N22_1Fin.readSigma_congr (P := J) (F := fun x => Fi0 i (pr i x)) (G := Fm i)
      ((hFae i).mono fun x hx => hx.symm)] at h
    exact h
  -- one path of the coupling
  have hτx : ∀ᵐ x ∂J, ∀ i, (τ i (x.1 i) : WithTop ℝ) =
      min (σ x.1) ((x.1 i).exitTime (W i) : WithTop ℝ) := ae_all_iff.2 fun i => hτeq i
  have hsx : ∀ᵐ x ∂J, ∀ i, (Fi0 i (pr i x)).2 = (E i (pr i x)).absolute (τ i (x.1 i)) :=
    ae_all_iff.2 fun i => ae_of_ae_map (hpr i).aemeasurable (hsame i)
  have hlex : ∀ᵐ x ∂J, ∀ i, τ i (x.1 i) ≤ (x.1 i).exitTime (W i) :=
    ae_all_iff.2 fun i => ae_of_ae_map (hpr i).aemeasurable (hle i)
  have hmono : ∀ᵐ x ∂J, ∀ i, (x.1 i).exitTime (W i) ≤ (x.1 (i+1)).exitTime (W (i+1)) ∧
      τ i (x.1 i) ≤ τ (i+1) (x.1 (i+1)) := by
    filter_upwards [hadm, hJ.2.1, hτx] with x ha hc ht i
    obtain ⟨-, -, h3⟩ := read_earlier hW hc ha (Nat.le_succ i)
    refine ⟨h3, ?_⟩
    have h : (τ i (x.1 i) : WithTop ℝ) ≤ (τ (i+1) (x.1 (i+1)) : WithTop ℝ) := by
      rw [ht i, ht (i+1)]
      exact min_le_min le_rfl (WithTop.coe_le_coe.2 h3)
    exact WithTop.coe_le_coe.1 h
  have hab : ∀ᵐ x ∂J, ∀ i,
      (Fi0 (i+1) (pr (i+1) x)).2.absolute (τ i (x.1 i)) = (Fi0 i (pr i x)).2 := by
    filter_upwards [hsx, hlex, hmono, ae_all_iff.2 hcompat] with x hs hl hm hc i
    rw [hs (i+1), hs i, absolute_absolute, min_eq_right (hm i).2, ← hc i, absolute_absolute,
      min_eq_right (hl i)]
  -- the records increase
  have hback : ∀ i, ∃ ψ : ℝ × PlaneRay → ℝ × PlaneRay, Measurable ψ ∧
      ∀ᵐ x ∂J, Fm i x = ψ (Fm (i+1) x) := by
    intro i
    set ρ : Measure (ℝ × PlaneRay) := J.map (Fm (i+1)) with hρ
    have hg : ∀ᵐ z ∂ρ, z.2 ∈ IGBlueprint.Lib.N22_1Fin.Good := by
      refine (ae_map_iff (hFm (i+1)).aemeasurable
        (IGBlueprint.Lib.N22_1Fin.measurableSet_good.preimage measurable_snd)).2 ?_
      filter_upwards [hFae (i+1), hadm] with x h1 ha
      show (Fm (i+1) x).2 ∈ IGBlueprint.Lib.N22_1Fin.Good
      rw [h1]
      have h := IGBlueprint.PrintedIV.Exhaust.good_noLift (ha (i+1)).good (τ (i+1) (x.1 (i+1)))
      exact ⟨h.1.add continuous_const, h.2.1, h.2.2⟩
    have hg' : ∀ᵐ e ∂ρ.map Prod.snd, e ∈ IGBlueprint.Lib.N22_1Fin.Good :=
      (ae_map_iff measurable_snd.aemeasurable IGBlueprint.Lib.N22_1Fin.measurableSet_good).2 hg
    have h1 : AEMeasurable (fun z : ℝ × PlaneRay => z.2.exitTime (W i)) ρ :=
      (IGBlueprint.Lib.N22_1Fin.aemeasurable_exitTime hg' (W i)).comp_measurable measurable_snd
    have h2 : AEMeasurable (fun z : ℝ × PlaneRay => z.2.absolute (z.2.exitTime (W i))) ρ :=
      (IGBlueprint.Lib.N22_1Fin.aemeasurable_absolute hg'
        (IGBlueprint.Lib.N22_1Fin.aemeasurable_exitTime hg' (W i))).comp_measurable measurable_snd
    refine ⟨fun z => if z.2 ∈ Stays (W i) then z else (h1.mk _ z, h2.mk _ z),
      Measurable.ite (measurable_snd (measurableSet_stays (W i))) measurable_id
        (h1.measurable_mk.prodMk h2.measurable_mk), ?_⟩
    filter_upwards [hadm, hτx, hsx, hlex, hmono, hab, hFae i, hFae (i+1),
      ae_of_ae_map (hFm (i+1)).aemeasurable h1.ae_eq_mk,
      ae_of_ae_map (hFm (i+1)).aemeasurable h2.ae_eq_mk,
      ae_all_iff.2 hcompat, hread] with x ha ht hs hl hm hb hf hf' e1 e2 hc hr
    beta_reduce at e1 e2
    set y := x.1 (i+1) with hy
    set z := Fm (i+1) x with hz
    set T := y.exitTime (W i) with hT
    have hTi : (x.1 i).exitTime (W i) = T := (hr i).2.symm
    have hfy := (hfirst i (i+1) (Nat.le_succ i) y (ha (i+1))).1
    have hz2 : z.2 = (E (i+1) (pr (i+1) x)).absolute (τ (i+1) y) := by rw [hf']; exact hs (i+1)
    have hzη : ∀ u, z.2.η u = y.η (min (τ (i+1) y) u) := fun u => by rw [hf']; rfl
    have hne : (points (W i))ᶜ.Nonempty := by
      rw [nonempty_compl]
      intro h
      have hcpt := (hW.1 i).1.2.2.1
      rw [h, closure_univ] at hcpt
      exact noncompact_univ ℂ hcpt
    have hstay : z.2 ∈ Stays (W i) ↔ τ (i+1) y < T :=
      stays_iff (h0 i) hne (ha (i+1)).continuous_η (ha (i+1)).tendsto hfy.1 hfy.2 hzη
    have hab' : z.2.absolute (τ i (x.1 i)) = (Fm i x).2 := by rw [hf', hf]; exact hb i
    have hFi1 : (Fm i x).1 = τ i (x.1 i) := congrArg Prod.fst hf
    show Fm i x = if z.2 ∈ Stays (W i) then z else (h1.mk _ z, h2.mk _ z)
    split_ifs with h
    · have hlt : τ (i+1) y < T := hstay.1 h
      have htau : τ i (x.1 i) = τ (i+1) y := by
        have h' : (τ (i+1) y : WithTop ℝ) < (T : WithTop ℝ) := WithTop.coe_lt_coe.2 hlt
        have hs' : min (σ x.1) (y.exitTime (W (i+1)) : WithTop ℝ) = (τ (i+1) y : WithTop ℝ) :=
          (ht (i+1)).symm
        have hsT : σ x.1 = (τ (i+1) y : WithTop ℝ) := by
          rcases min_choice (σ x.1) (y.exitTime (W (i+1)) : WithTop ℝ) with h3 | h3
          · rw [h3] at hs'; exact hs'
          · rw [h3] at hs'
            have h4 := (hfirst i (i+1) (Nat.le_succ i) y (ha (i+1))).2
            exact absurd (WithTop.coe_le_coe.1 ((WithTop.coe_le_coe.2 h4).trans_eq hs'))
              (not_le.2 hlt)
        have h5 : (τ i (x.1 i) : WithTop ℝ) = (τ (i+1) y : WithTop ℝ) := by
          rw [ht i, hTi, hsT]
          exact min_eq_left h'.le
        exact WithTop.coe_inj.1 h5
      have hzz : z.2.absolute (τ (i+1) y) = z.2 := by
        rw [hz2, absolute_absolute, min_self]
      refine Prod.ext ?_ ?_
      · exact (hFi1.trans htau).trans (congrArg Prod.fst hf').symm
      · rw [← hab', htau, hzz]
    · have hge : T ≤ τ (i+1) y := not_lt.1 fun h' => h (hstay.2 h')
      have htau : τ i (x.1 i) = T := by
        have h5 : (τ i (x.1 i) : WithTop ℝ) = (T : WithTop ℝ) := by
          have hσT : (T : WithTop ℝ) ≤ σ x.1 :=
            (WithTop.coe_le_coe.2 hge).trans ((ht (i+1)).trans_le (min_le_left _ _))
          rw [ht i, hTi]
          exact min_eq_right hσT
        exact WithTop.coe_inj.1 h5
      have hex : z.2.exitTime (W i) = T := by
        have h6 := IGBlueprint.Lib.N22_1.exitTime_absolute_of_first (V := W i) hge hfy.1 hfy.2
        rw [← h6]
        exact exitTime_of_eta (funext hzη) (W i)
      rw [← e1, ← e2]
      refine Prod.ext ?_ ?_
      · show (Fm i x).1 = z.2.exitTime (W i)
        rw [hFi1, htau, hex]
      · show (Fm i x).2 = z.2.absolute (z.2.exitTime (W i))
        rw [hex, ← hab', htau]
  -- the filtration and the limit record
  have hstep : ∀ i, readSigma J (Fm i) ≤ readSigma J (Fm (i+1)) := fun i => by
    obtain ⟨ψ, hψ, h⟩ := hback i
    exact readSigma_le_of_comp J hψ h
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace (MaxPair U)) :=
    { seq := fun i => readSigma J (Fm i)
      mono' := monotone_nat_of_le_succ hstep
      le' := fun i => IGBlueprint.Lib.N21_3.readSigma_le J (Fm i) }
  set F : MaxPair U → ℕ → ℝ × PlaneRay := fun x i => Fm i x with hFdef
  have hF : Measurable F := Measurable.of_eval hFm
  have hsup : (⨆ i, ℱ i) ≤ readSigma J F := by
    refine iSup_le fun i s hs => ?_
    obtain ⟨hsm, C, hC, hsC⟩ := IGBlueprint.Lib.N22_1Fin.mem_readSigma.1 hs
    exact IGBlueprint.Lib.N22_1Fin.mem_readSigma.2
      ⟨hsm, (fun f => f i) ⁻¹' C, measurable_pi_apply i hC, hsC⟩
  have hcomap : MeasurableSpace.comap F inferInstance ≤ ⨆ i, ℱ i := by
    show MeasurableSpace.comap F MeasurableSpace.pi ≤ _
    unfold MeasurableSpace.pi
    rw [MeasurableSpace.comap_iSup]
    refine iSup_le fun i => le_iSup_of_le i ?_
    rw [MeasurableSpace.comap_comp]
    exact comap_le_readSigma J (hFm i)
  have hsets : ∀ s, MeasurableSet[readSigma J F] s →
      ∃ t, MeasurableSet[⨆ i, ℱ i] t ∧ s =ᵐ[J] t := by
    intro s hs
    obtain ⟨-, C, hC, hsC⟩ := IGBlueprint.Lib.N22_1Fin.mem_readSigma.1 hs
    exact ⟨F ⁻¹' C, hcomap _ ⟨C, hC, rfl⟩, eventuallyEq_set.2 hsC⟩
  have hFle : readSigma J F ≤ (inferInstance : MeasurableSpace (MaxPair U)) :=
    IGBlueprint.Lib.N21_3.readSigma_le J F
  -- the field
  have hml := IGBlueprint.Lib.N22_1Fin.locallyIntegrableOn_of_proper hU
  have hGFF : GFF J Prod.snd m := by
    haveI := hJi 0
    refine IGBlueprint.Lib.N22_1Fin.gff_map hml (hJ.2.2 0).1 inferInstance measurable_snd ?_
    show J.map Prod.snd = (J.map (pr 0)).map Prod.snd
    rw [Measure.map_map measurable_snd (hpr 0)]
    rfl
  have hZ := ((IGBlueprint.Lib.N25_2.gff_iff hml).1 hGFF).2.2
  obtain ⟨M0', hM0m, hM0e⟩ := IGBlueprint.PrintedIV.MeanField.exists_condMeanField hZ
    hU.1.1 hU.1.2 (⨆ i, ℱ i)
  let M : MaxPair U → Fld U := fun x => IGBlueprint.regular U m + M0' x
  have hMm : Measurable[⨆ i, ℱ i] M := by
    letI : MeasurableSpace (MaxPair U) := ⨆ i, ℱ i
    refine LQGMetric.measurable_distOn_iff.2 fun φ => ?_
    exact ((LQGMetric.measurable_distOn_apply φ).comp hM0m).const_add _
  have hsupm : (⨆ i, ℱ i) ≤ (inferInstance : MeasurableSpace (MaxPair U)) := hsup.trans hFle
  have hint : ∀ φ : Test U, Integrable (fun x : MaxPair U => x.2 φ) J := fun φ => by
    have h := ((IGBlueprint.Lib.N30_2ZeroBoundaryIso.memLp_eval hZ φ).integrable one_le_two).add
      (integrable_const (IGBlueprint.regular U m φ))
    refine h.congr (Eventually.of_forall fun x => ?_)
    show (x.2 φ - IGBlueprint.regular U m φ) + IGBlueprint.regular U m φ = _
    ring
  have hev : ∀ φ : Test U, Measurable (fun x : MaxPair U => x.2 φ) := fun φ =>
    (LQGMetric.measurable_distOn_apply φ).comp measurable_snd
  have hRc : ∀ᵐ x ∂J, ∀ i, IsCompact (R i x) := by
    filter_upwards [hadm] with x ha i
    exact IGBlueprint.PrintedIV.Same.isCompact_trace_cont (ha i).continuous_η (ha i).tendsto _
  have hAU : ∀ᵐ x ∂J, ∀ i, IsOpen (points U \ R i x) :=
    hRc.mono fun x hx i => U.isOpen.sdiff (hx i).isClosed
  -- the mean at each step
  have hmean : ∀ i (φ : Test U), J[fun x => x.2 φ|ℱ i] =ᵐ[J] fun x => Mi i x φ := by
    intro i φ
    let v : MaxPair U → ℝ := fun x =>
      if h : IsOpen (points U \ R i x) then greenCov (points U \ R i x) φ φ else 0
    have hv : ∀ x, 0 ≤ v x := fun x => by
      show 0 ≤ dite _ _ _
      split_ifs with h
      · exact IGBlueprint.Lib.N26_1Fin.greenCov_nonneg (A := ⟨_, h⟩) hU.1.2
          (show points U \ R i x ⊆ points U from diff_subset) φ
      · exact le_rfl
    refine condExp_of_chars (hFm i) (hev φ) (hint φ) hv fun q => ?_
    have h := (hGi i).2.2 ((q : ℝ) • φ)
    refine (show _ =ᵐ[J] _ from ?_).trans (h.trans ?_)
    · refine condExp_congr_ae (Eventually.of_forall fun x => ?_)
      show cis ((q : ℝ) * x.2 φ) = cis (x.2 ((q : ℝ) • φ))
      rw [map_smul, smul_eq_mul]
    · filter_upwards [hAU] with x hx
      have hsm : greenCov (points U \ R i x) (((q : ℝ) • φ) : Test U) (((q : ℝ) • φ) : Test U) =
          (q : ℝ) ^ 2 * greenCov (points U \ R i x) φ φ := by
        let A : Window := ⟨_, hx i⟩
        have hle' : A ≤ U := show points U \ R i x ⊆ points U from diff_subset
        show greenCov (points A) (((q : ℝ) • φ) : Test U) (((q : ℝ) • φ) : Test U) =
          (q : ℝ) ^ 2 * greenCov (points A) φ φ
        rw [IGBlueprint.Lib.N26_1Fin.greenCov_smul_left hU.1.2 hle',
          IGBlueprint.Lib.N26_1Fin.greenCov_comm hU.1.2 hle' φ (((q : ℝ) • φ) : Test U),
          IGBlueprint.Lib.N26_1Fin.greenCov_smul_left hU.1.2 hle']
        ring
      show charGaussian (Mi i x ((q : ℝ) • φ)) _ = charGaussian ((q : ℝ) * Mi i x φ) _
      rw [map_smul, smul_eq_mul, hsm]
      congr 1
      show _ = (q : ℝ) ^ 2 * dite _ _ _
      rw [dif_pos (hx i)]
  have hlim : ∀ φ : Test U, ∀ᵐ x ∂J, Tendsto (fun i => Mi i x φ) atTop (𝓝 (M x φ)) := by
    intro φ
    have hMe : (fun x => M x φ) =ᵐ[J] J[fun x => x.2 φ|⨆ i, ℱ i] := by
      have h1 := condExp_sub (hint φ)
        (integrable_const (IGBlueprint.regular U m φ)) (⨆ i, ℱ i) (μ := J)
      rw [condExp_const hsupm] at h1
      filter_upwards [hM0e φ, h1] with x hx hx'
      have h2 : M0' x φ = (J[(fun x : MaxPair U => x.2 φ) -
          fun _ => IGBlueprint.regular U m φ|⨆ i, ℱ i]) x := hx
      show IGBlueprint.regular U m φ + M0' x φ = _
      rw [h2, hx', Pi.sub_apply]
      ring
    filter_upwards [tendsto_ae_condExp (μ := J) (ℱ := ℱ) (fun x : MaxPair U => x.2 φ),
      ae_all_iff.2 fun i => hmean i φ, hMe] with x h1 h2 h3
    rw [h3]
    exact h1.congr h2
  refine ⟨F, Mi, M, ⟨hF.aemeasurable, ?_, hlim, (hMm.mono hsupm le_rfl).aemeasurable,
    fun B hB => ?_, fun φ => ?_⟩, fun i => ⟨NT i, hNT i, ?lifts⟩⟩
  case lifts =>
    filter_upwards [ae_all_iff.2 hFae, hτx, ae_of_ae_map (hpr i).aemeasurable (hsame i)]
      with x hf ht hs hσT
    have e1 : F x i = Fi0 i (pr i x) := hf i
    have hτ : τ i (x.1 i) = (x.1 i).exitTime (W i) := by
      have h := ht i
      rw [min_eq_right (hσT i)] at h
      exact_mod_cast h
    have hs' : (Fi0 i (pr i x)).2 = (E i (pr i x)).absolute (τ i (x.1 i)) := hs
    rw [e1, hs', hτ]
    exact absolute_liftRay_noLift _ _ _
  · have hgr' : ∀ᵐ x ∂J, ∀ i, (Fi0 i (pr i x)).2.grounded p m (τ i (x.1 i)) (Mi i x) :=
      ae_all_iff.2 fun i => ae_of_ae_map (hpr i).aemeasurable (hgr i)
    filter_upwards [ae_all_iff.2 hFae, hτx, hab, hgr'] with x hf ht hb hg i
    have e1 : F x i = (τ i (x.1 i), liftRay ((x.1 i).noLift (τ i (x.1 i))) (N i (pr i x))) := hf i
    have e2 : F x (i+1) = Fi0 (i+1) (pr (i+1) x) := hf (i+1)
    refine ⟨?_, ⟨N i (pr i x), ?_⟩, ?_, ?_⟩
    · rw [e1]; exact ht i
    · rw [e1]
    · rw [e2, e1]; exact hb i
    · rw [e1]; exact hg i
  · exact ⟨M ⁻¹' B, hsup _ (hMm hB), Eventually.of_forall fun _ => Iff.rfl⟩
  -- the law given the whole record
  have htr : ∀ᵐ x ∂J, ∀ i, (F x i).2.trace (F x i).1 = R i x := by
    filter_upwards [ae_all_iff.2 hFae] with x hf i
    show (Fm i x).2.trace (Fm i x).1 = _
    rw [hf i]
    show insert 0 ((fun s => (x.1 i).η (min (τ i (x.1 i)) s)) '' Iic (τ i (x.1 i))) =
      insert 0 ((x.1 i).η '' Iic (τ i (x.1 i)))
    congr 1
    refine image_congr fun s hs => ?_
    rw [min_eq_right (show s ≤ τ i (x.1 i) from hs)]
  have hfm : Integrable (fun x : MaxPair U => cis (x.2 φ)) J :=
    Integrable.of_bound (IGBlueprint.Lib.N22_1Fin.continuous_cis.measurable.comp
      (hev φ)).aestronglyMeasurable 1
      (Eventually.of_forall fun x => (IGBlueprint.Lib.N22_1Fin.norm_cis _).le)
  have hv : ∀ᵐ x ∂J, Tendsto (fun i => greenCov (points U \ R i x) φ φ) atTop
      (𝓝 (greenCov (points U \ ⋃ i, R i x) φ φ)) := by
    filter_upwards [hadm, hJ.2.1, hτx, hlex, hmono, hRc] with x ha hc ht hl hm hR
    have hsame' : ∀ i j, i ≤ j → ∀ s ≤ (x.1 i).exitTime (W i), (x.1 j).η s = (x.1 i).η s := by
      intro i j hij s hs
      obtain ⟨h1, -, -⟩ := read_earlier hW hc ha hij
      conv_rhs => rw [h1]
      show _ = (x.1 j).η (min _ s)
      rw [min_eq_right hs]
    have hτm : Monotone fun i => τ i (x.1 i) := monotone_nat_of_le_succ fun i => (hm i).2
    have hRm : Monotone fun i => R i x := by
      intro i j hij
      refine insert_subset (mem_insert _ _) ?_
      rintro _ ⟨s, hs, rfl⟩
      refine Or.inr ⟨s, le_trans hs (hτm hij), ?_⟩
      exact hsame' i j hij s (le_trans hs (hl i))
    have hpre : ∀ n, IsPreconnected (R n x) := fun n =>
      (trace_isConnected (ha n).tendsto (ha n).continuous_η.continuousOn).isPreconnected
    have hnt : (R 0 x).Nontrivial := by
      have hg := (ha 0).geometricTo_le le_rfl
      have hr : reciprocalDisk ((x.1 0).trace (τ 0 (x.1 0))) (τ 0 (x.1 0))
          ((x.1 0).inv (τ 0 (x.1 0))) := (hg.2.2.2 _ (hl 0)).2.1.1
      obtain ⟨z, hz, hz0⟩ :=
        IGBlueprint.Lib.N21_3.exists_ne_zero_of_reciprocalDisk hr (mem_insert _ _)
      exact ⟨0, mem_insert _ _, z, hz, hz0.symm⟩
    have hopen : IsOpen (points U \ closure (⋃ i, R i x)) := U.isOpen.sdiff isClosed_closure
    let A : ℕ → Window := fun n => ⟨points U \ R n x, U.isOpen.sdiff (hR n).isClosed⟩
    let A' : Window := ⟨points U \ closure (⋃ i, R i x), hopen⟩
    rw [show greenCov (points U \ ⋃ i, R i x) φ φ =
        greenCov (points U \ closure (⋃ i, R i x)) φ φ from
      IGBlueprint.PrintedIV.Holes.greenCov_closure _ _ φ.continuous φ.continuous]
    exact IGBlueprint.PrintedIV.Holes.tendsto_green_continua (U := U) (W := A) (W' := A')
      (V := points U) (R := fun n => R n x)
      (InteractingSLE.GFF.zbAdmissible_mono (show A 0 ≤ U from
        show points U \ R 0 x ⊆ points U from diff_subset) hU.1.2)
      hpre hRm hnt (fun _ => rfl) rfl φ
  refine (condExp_of_ae_sets hsup hFle hsets hfm).trans ?_
  have hstepc : ∀ i, J[fun x => cis (x.2 φ)|ℱ i] =ᵐ[J]
      fun x => charGaussian (Mi i x φ) (greenCov (points U \ R i x) φ φ) := fun i => (hGi i).2.2 φ
  filter_upwards [tendsto_condExp_complex (μ := J) ℱ hfm, ae_all_iff.2 hstepc, hlim φ, hv, htr]
    with x h1 h2 h3 h4 h5
  have hA' : (⋃ i, (F x i).2.trace (F x i).1) = ⋃ i, R i x := iUnion_congr h5
  rw [hA']
  have hc : Continuous fun z : ℝ × ℝ => charGaussian z.1 z.2 := by
    unfold charGaussian
    fun_prop
  exact tendsto_nhds_unique (h1.congr h2) ((hc.tendsto _).comp (h3.prodMk_nhds h4))

/-- The field given the path up to any stopping time, with the fact that at the end time the lifts
are the lifts at the exits of the windows. -/
theorem printed_upTo_lifted (p : Seed) (hp : p.good) (hq : flowing p.q) (U : Window) (m : ℂ → ℝ)
    (hU : properData U m) (W : ℕ → Window) (hW : Exhausts U W) (J : Measure (MaxPair U))
    (hJ : PrintedMaximal p m W J) (σ : Ray → WithTop ℝ) (hσ : UpToBoundary W J σ) :
    ∃ (F : MaxPair U → ℕ → ℝ × PlaneRay) (Mi : ℕ → MaxPair U → Fld U) (M : MaxPair U → Fld U),
      LawUpTo p m W J σ F Mi M ∧ (σ = (fun _ => ⊤) → ExitLifts p m W J F) :=
  let ⟨F, Mi, M, h1, h2⟩ := printed_upTo_lifted_end p hp hq U m hU W hW J hJ σ hσ
  ⟨F, Mi, M, h1, exitLifts_of_end h2⟩

theorem printed_upTo : PrintedUpToStmt := by
  intro p hp hq U m hU W hW J hJ σ hσ
  obtain ⟨F, Mi, M, h, -⟩ := printed_upTo_lifted p hp hq U m hU W hW J hJ σ hσ
  exact ⟨F, Mi, M, h⟩

end IGBlueprint.PrintedIV.UpTo
