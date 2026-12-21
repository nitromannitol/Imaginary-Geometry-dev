import IGBlueprint.Lib.N21_1DiskMedianAt
import IGBlueprint.Lib.N21_1DiskSimultMean
import IGBlueprint.Lib.N21_1DiskRangeBound

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE Complex LQGMetric
open scoped NNReal ENNReal Real Classical Distributions

namespace IGBlueprint.Lib.N21_1Pair

open IGBlueprint.Lib.N2_2Noise (gam)
open IGBlueprint.Lib.N2_2Ito
open IGBlueprint.Lib.N2_2Integrand (filt)
open InteractingSLE.Sec2.Assembly (dyad flr dyad_flr_le tendsto_dyad_flr)

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 mΩ}
  {X : Ω → Radial} {q b : ℝ} {a : CircleWord} {B : ℝ≥0 → Ω → ℝ}

/-- One event of full probability supports the admissible distribution
coordinates of the continuous stochastic mean at every live time. The
uniform compact bounds come from the single terminal distribution, using
the ordered median inequality at dyadic times, and then continuity. -/
theorem ae_diskUniform_rangeSet_bound (hq : 0<q) (ha : a.ordered)
    (hs : RadialSDE q (b/Real.sqrt q) a P F X B) (hLaw : P.map X=radial q (b/Real.sqrt q) a)
    (hc : ∀ ω,Continuous (X ω).W ∧ ∀ i,Continuous ((X ω).V i)) (hBc : ∀ ω,Continuous (B · ω))
    {J : DiskTest → Radial × ℝ≥0 → ℝ} (hJm : ∀ φ,Measurable (J φ))
    (hJc : ∀ φ,∀ᵐ ω ∂P,Continuous fun t => J φ (X ω,t))
    (hJa : ∀ φ (t : ℝ≥0),∃ j : Ω → ℝ,Measurable[filt F P t] j ∧ (fun ω => J φ (X ω,t))=ᵐ[P] j)
    (hJ : ∀ φ (t : ℝ≥0),TendstoInMeasure P (predSum (stoppedProcess B (fun ω => min (t:ℝ≥0∞) (X ω).life))
      (diskIntegrand a.data.length X φ)) atTop (fun ω => J φ (X ω,t)))
    {J' : DiskTest → Ω → ℝ} (hJ'm : ∀ φ,Measurable (J' φ))
    (hJ' : ∀ φ,TendstoInMeasure P (predSum (stoppedProcess B (fun ω => (X ω).life)) (diskIntegrand a.data.length X φ)) atTop (J' φ))
    (hEval : ∀ᵐ p ∂(P.prod gam),∀ n,diskGaussField a.data.length X (fun ω => (X ω).life) J' p (diskGen n)=
      diskGaussValues a.data.length X (fun ω => (X ω).life) J' p n) :
    ∀ᵐ ω ∂P,(∀ t : ℝ≥0,(t:ℝ≥0∞)<(X ω).life → (fun c => -J (comb dWin c) (X ω,t))∈rangeSet dWin) ∧
      ∀ n : ℕ,∃ k : ℕ,∀ t : ℝ≥0,(t:ℝ≥0∞)<(X ω).life → ∀ c : CoordJ,
        tsupport (comb dWin c : ℂ → ℝ) ⊆ exhaustK dWin n →
        |J (comb dWin c) (X ω,t)| ≤ (k:ℝ)*diskCoordNorm n k c := by
  letI : IsProbabilityMeasure P := hs.1
  let H := diskGaussField a.data.length X (fun ω => (X ω).life) J'
  have hHm : Measurable H := measurable_diskGaussField hs.2.1 (IGBlueprint.Lib.OneUnique.measurable_life.comp hs.2.1) _ hJ'm
  obtain ⟨e,he⟩ := exists_surjective_nat CoordJ
  let I := DiskDyadic ×ₗ ℕ
  letI : Countable I := inferInstanceAs (Countable (DiskDyadic × ℕ))
  let t (i : I) : ℝ≥0 := (ofLex i).1.val
  let c (i : I) : CoordJ := e (ofLex i).2
  have ht : Monotone t := fun i j hij => Prod.Lex.monotone_fst_ofLex hij
  have hrep (i : I) := hJa (comb dWin (c i)) (t i)
  choose m hm using hrep
  let M (i : I) (p : Ω × (ℕ → ℝ)) := -m i p.1
  let G (i : I) := MeasurableSpace.comap (Prod.fst : Ω × (ℕ → ℝ) → Ω) (filt F P (t i))
  let L (i : I) : Set (Ω × (ℕ → ℝ)) := {p | (t i:ℝ≥0∞)<(X p.1).life}
  have hG : Monotone G := fun i j hij => MeasurableSpace.comap_mono ((filt F P).mono (ht hij))
  have hGb (i : I) : G i ≤ (inferInstance : MeasurableSpace (Ω × (ℕ → ℝ))) :=
    (MeasurableSpace.comap_mono ((filt F P).le (t i))).trans (show Measurable (Prod.fst : Ω × (ℕ → ℝ) → Ω) from measurable_fst).comap_le
  have hM (i : I) : Measurable[G i] (M i) := (hm i).1.neg.comp (Measurable.of_comap_le le_rfl)
  have hLife : IsStoppingTime (filt F P) (fun ω => (X ω).life) :=
    fun t => Ito.le_usualAugmentation F P t _ (isStoppingTime_radial_life hs.2.2.2.1 t)
  have hL (i : I) : MeasurableSet[G i] (L i) := ⟨{ω | (t i:ℝ≥0∞)<(X ω).life},hLife.measurableSet_gt (t i),rfl⟩
  have hmed (i : I) (A : Set (Ω × (ℕ → ℝ))) (hA : MeasurableSet[G i] A) (hAL : A ⊆ L i) :
      (P.prod gam) A ≤ 2*(P.prod gam) (A∩{p | |M i p|≤|H p (comb dWin (c i))|}) := by
    let K (φ : DiskTest) (ω : Ω) := J φ (X ω,t i)
    have hKm (φ : DiskTest) : Measurable (K φ) := (hJm φ).comp (hs.2.1.prodMk measurable_const)
    have hMe : (-m i)=ᵐ[P] -K (comb dWin (c i)) := (hm i).2.symm.neg
    exact diskGauss_median_at hq ha hs hLaw hc hBc (t i) hKm hJ'm
      (fun φ => hJ φ (t i)) hJ' hEval (comb dWin (c i)) (hm i).1.neg hMe A hA hAL
  have hbound := ae_uniform_diskCoordNorm_bound G hG hGb H hHm c M hM L hL hmed
  have hEq : ∀ᵐ p ∂(P.prod gam),∀ i,M i p=-J (comb dWin (c i)) (X p.1,t i) := by
    apply ae_all_iff.2
    intro i
    have h := (hm i).2.symm.neg
    have hmap : (P.prod gam).map Prod.fst = P := by rw [Measure.map_fst_prod,measure_univ,one_smul]
    exact ae_of_ae_map (μ := P.prod gam) measurable_fst.aemeasurable (hmap.symm ▸ h)
  have hbprod : ∀ᵐ p ∂(P.prod gam),∀ n : ℕ,∃ k : ℕ,∀ i,(t i:ℝ≥0∞)<(X p.1).life →
      tsupport (comb dWin (c i) : ℂ → ℝ) ⊆ exhaustK dWin n →
      |J (comb dWin (c i)) (X p.1,t i)| ≤ (k:ℝ)*diskCoordNorm n k (c i) := by
    filter_upwards [ae_all_iff.2 hbound,hEq] with p hb he n
    obtain ⟨k,hk⟩ := hb n
    refine ⟨k,fun i hl hc => ?_⟩
    have hh := hk i hl hc
    rwa [he i,abs_neg] at hh
  let good (ω : Ω) : Prop := ∀ n : ℕ,∃ k : ℕ,∀ i,(t i:ℝ≥0∞)<(X ω).life →
      tsupport (comb dWin (c i) : ℂ → ℝ) ⊆ exhaustK dWin n →
      |J (comb dWin (c i)) (X ω,t i)| ≤ (k:ℝ)*diskCoordNorm n k (c i)
  have hgood : ∀ᵐ ω ∂P,good ω := by
    have hz := ae_iff.1 (show ∀ᵐ p ∂(P.prod gam),good p.1 from hbprod)
    have heq : {p : Ω × (ℕ → ℝ) | ¬good p.1}={ω | ¬good ω} ×ˢ univ := by ext p; simp
    rw [heq,Measure.prod_prod,measure_univ,mul_one] at hz
    exact ae_iff.2 hz
  have hcAll : ∀ᵐ ω ∂P,∀ c : CoordJ,Continuous fun t => J (comb dWin c) (X ω,t) := ae_all_iff.2 fun c => hJc _
  have hInt (ω : Ω) (φ : DiskTest) := (isIntegrand_radial hq ha hs hLaw hc φ).memLp ω
  have hadd : ∀ᵐ ω ∂P,∀ (j k : ℕ) (x y : CoordJ),
    J (comb dWin (x+y)) (X ω,dyad j k)=J (comb dWin x) (X ω,dyad j k)+J (comb dWin y) (X ω,dyad j k) := by
    refine ae_all_iff.2 fun j => ae_all_iff.2 fun k => ae_all_iff.2 fun x => ae_all_iff.2 fun y => ?_
    have h := ae_diskIlim_add hc hInt (fun φ => hJ φ (dyad j k)) (comb dWin x) (comb dWin y)
    filter_upwards [h] with ω hw
    simpa only [map_add,Pi.add_apply] using hw
  filter_upwards [hgood,hcAll,hadd] with ω hb hco ha
  have hUniform (n : ℕ) : ∃ k : ℕ,∀ t₀ : ℝ≥0,(t₀:ℝ≥0∞)<(X ω).life → ∀ x : CoordJ,
      tsupport (comb dWin x : ℂ → ℝ) ⊆ exhaustK dWin n →
      |J (comb dWin x) (X ω,t₀)| ≤ (k:ℝ)*diskCoordNorm n k x := by
    obtain ⟨k,hk⟩ := hb n
    refine ⟨k,fun t₀ ht₀ x hx => ?_⟩
    obtain ⟨l,hl⟩ := he x
    have hlim := ((hco x).tendsto t₀).comp (tendsto_dyad_flr t₀)
    have hBd (j : ℕ) : |J (comb dWin x) (X ω,dyad j (flr j t₀))| ≤ (k:ℝ)*diskCoordNorm n k x := by
      let i : I := toLex (diskDyadic j (flr j t₀),l)
      have h := hk i ((ENNReal.coe_le_coe.2 (dyad_flr_le j t₀)).trans_lt ht₀) (by simpa [c,i,hl] using hx)
      simpa [c,t,i,diskDyadic,hl] using h
    exact le_of_tendsto hlim.abs (Eventually.of_forall hBd)
  refine ⟨fun t₀ ht₀ => ?_,hUniform⟩
  refine ⟨⟨?_,fun x y h => congrArg (fun φ : DiskTest => -J φ (X ω,t₀)) h⟩,?_⟩
  · intro x y
    have hlim := tendsto_dyad_flr t₀
    have h1 := ((hco (x+y)).tendsto t₀).comp hlim
    have h2 := (((hco x).tendsto t₀).comp hlim).add (((hco y).tendsto t₀).comp hlim)
    have hEq := tendsto_nhds_unique h1 (h2.congr fun j => (ha j (flr j t₀) x y).symm)
    change -J (comb dWin (x+y)) (X ω,t₀) = -J (comb dWin x) (X ω,t₀) + -J (comb dWin y) (X ω,t₀)
    rw [hEq]
    ring
  · apply mem_iInter.2
    intro n
    obtain ⟨k,hk⟩ := hUniform n
    refine mem_iUnion.2 ⟨k,mem_iUnion.2 ⟨k,fun x hx => ?_⟩⟩
    simpa [diskCoordNorm,hx,abs_neg] using hk t₀ ht₀ x hx

/-- The uniform coordinate bound extends to all tests supported in the
same exhaustion compact by continuity and density. -/
theorem disk_coord_bound_all (T : DiskField) (n k : ℕ)
    (hB : ∀ c : CoordJ,tsupport (comb dWin c : ℂ → ℝ) ⊆ exhaustK dWin n →
      |T (comb dWin c)| ≤ (k:ℝ)*diskCoordNorm n k c)
    (ψ : 𝓓^{⊤}_{exhaustK dWin n}(ℂ, ℝ)) :
    |T (iotaK dWin n ψ)| ≤ (k:ℝ)*ContDiffMapSupportedIn.supSeminorm ℝ ℂ ℝ ⊤ (exhaustK dWin n) k ψ := by
  let S : Set 𝓓^{⊤}_{exhaustK dWin n}(ℂ, ℝ) := {ψ |
    |T (iotaK dWin n ψ)| ≤ (k:ℝ)*ContDiffMapSupportedIn.supSeminorm ℝ ℂ ℝ ⊤ (exhaustK dWin n) k ψ}
  have hS : IsClosed S := isClosed_le ((T.continuous.comp (iotaK dWin n).continuous).abs)
    (continuous_const.mul ((ContDiffMapSupportedIn.withSeminorms' ℝ ℂ ℝ ⊤ (exhaustK dWin n)).continuous_seminorm k))
  have hsub : (combSub dWin n : Set _) ⊆ S := by
    rintro ψ ⟨c,hc⟩
    have hs : tsupport (comb dWin c : ℂ → ℝ) ⊆ exhaustK dWin n := by rw [hc]; exact ψ.tsupport_subset
    have he : mkT dWin _ hs=ψ := by ext x; exact DFunLike.congr_fun hc x
    have hh := hB c hs
    rw [hc,diskCoordNorm,dif_pos hs,he] at hh
    exact hh
  apply hS.closure_subset_iff.2 hsub
  rw [(dense_combSub dWin n).closure_eq]
  exact mem_univ _

/-- Coordinate continuity and uniform local seminorm bounds give weak
continuity of the entire distribution process on its live times. -/
theorem disk_mean_weakContinuous {S : Set ℝ≥0} (M : ℝ≥0 → DiskField)
    (hC : ∀ c : CoordJ,ContinuousOn (fun t => M t (comb dWin c)) S)
    (hB : ∀ n : ℕ,∃ k : ℕ,∀ t∈S,∀ c : CoordJ,tsupport (comb dWin c : ℂ → ℝ) ⊆ exhaustK dWin n →
      |M t (comb dWin c)| ≤ (k:ℝ)*diskCoordNorm n k c) (φ : DiskTest) :
    ContinuousOn (fun t => M t φ) S := by
  obtain ⟨n,hn⟩ := exists_exhaustK_superset dWin φ.hasCompactSupport.isCompact φ.tsupport_subset
  let ψ := mkT dWin φ hn
  have hψ : iotaK dWin n ψ=φ := by ext; rfl
  obtain ⟨k,hk⟩ := hB n
  obtain ⟨v,hv,hlim⟩ := mem_closure_iff_seq_limit.1 ((denseRange_denseSeqK dWin n) ψ)
  choose l hl using hv
  have hcont (i : ℕ) : ContinuousOn (fun t => M t (iotaK dWin n (v i))) S := by
    have hEq : iotaK dWin n (v i)=comb dWin (Finsupp.single (n,l i) 1) := by
      rw [← hl i,comb_single]
      rfl
    rw [hEq]
    exact hC _
  have hlim' : Tendsto (fun i => (k:ℝ)*ContDiffMapSupportedIn.supSeminorm ℝ ℂ ℝ ⊤ (exhaustK dWin n) k (ψ-v i)) atTop (𝓝 0) := by
    have hh : Tendsto (fun i => ψ-v i) atTop (𝓝 (ψ-ψ)) := tendsto_const_nhds.sub hlim
    rw [sub_self] at hh
    have hc := (ContDiffMapSupportedIn.withSeminorms' ℝ ℂ ℝ ⊤ (exhaustK dWin n)).continuous_seminorm k
    simpa only [Function.comp_apply,map_zero,mul_zero] using ((hc.tendsto 0).comp hh).const_mul (k:ℝ)
  have hu : TendstoUniformlyOn (fun i t => M t (iotaK dWin n (v i))) (fun t => M t φ) atTop S := by
    refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
    filter_upwards [(tendsto_order.1 hlim').2 ε hε] with i hi t ht
    rw [Real.dist_eq,← hψ,← map_sub,← map_sub]
    exact (disk_coord_bound_all (M t) n k (hk t ht) (ψ-v i)).trans_lt hi
  exact hu.continuousOn (Eventually.of_forall hcont).frequently


/-- The centered stochastic mean is an actual distribution at every
live time on one event of full measure. The same measurable function of
the radial path and time gives the stochastic integral at every augmented
finite stop, on its live restriction, for every disk test. -/
theorem exists_diskSimultMean_weak (hq : 0<q) (ha : a.ordered)
    (hs : RadialSDE q (b/Real.sqrt q) a P F X B) (hLaw : P.map X=radial q (b/Real.sqrt q) a)
    (hc : ∀ ω,Continuous (X ω).W ∧ ∀ i,Continuous ((X ω).V i)) (hBc : ∀ ω,Continuous (B · ω))
    {J' : DiskTest → Ω → ℝ} (hJ'm : ∀ φ,Measurable (J' φ))
    (hJ' : ∀ φ,TendstoInMeasure P (predSum (stoppedProcess B (fun ω => (X ω).life)) (diskIntegrand a.data.length X φ)) atTop (J' φ))
    (hEval : ∀ᵐ p ∂(P.prod gam),∀ n,diskGaussField a.data.length X (fun ω => (X ω).life) J' p (diskGen n)=
      diskGaussValues a.data.length X (fun ω => (X ω).life) J' p n) :
    ∃ (J : DiskTest → Radial × ℝ≥0 → ℝ) (M : Radial × ℝ≥0 → DiskField),
      (∀ φ,Measurable (J φ)) ∧ Measurable M ∧
      (∀ᵐ ω ∂P,∀ c : CoordJ,(Continuous fun t => J (comb dWin c) (X ω,t)) ∧
        ∀ t : ℝ≥0,(t:ℝ≥0∞)<(X ω).life → M (X ω,t) (comb dWin c)=-J (comb dWin c) (X ω,t)) ∧
      (∀ᵐ ω ∂P,∀ φ : DiskTest,ContinuousOn (fun t => M (X ω,t) φ) {t : ℝ≥0 | (t:ℝ≥0∞)<(X ω).life}) ∧
      ∀ (T : Ω → ℝ≥0),IsStoppingTime (filt F P) (fun ω => (T ω:WithTop ℝ≥0)) →
        ∀ φ,TendstoInMeasure P (predSum (stoppedProcess B (fun ω => min (T ω:ℝ≥0∞) (X ω).life))
          (diskIntegrand a.data.length X φ)) atTop (fun ω => J φ (X ω,T ω)) ∧
        (∀ᵐ ω ∂P.restrict {ω | (T ω:ℝ≥0∞)<(X ω).life},M (X ω,T ω) φ=-J φ (X ω,T ω)) := by
  have h := fun φ => exists_diskUniformRead hq ha hs hLaw hc hBc φ
  choose J hj using h
  let M := diskUniformMean J
  have hRangeBound := ae_diskUniform_rangeSet_bound hq ha hs hLaw hc hBc (fun φ => (hj φ).1)
    (fun φ => (hj φ).2.1) (fun φ => (hj φ).2.2.1)
    (fun φ t => (hj φ).2.2.2 (fun _ => t) (isStoppingTime_const _ t)) hJ'm hJ' hEval
  have hC := ae_all_iff.2 (fun c : CoordJ => (hj (comb dWin c)).2.1)
  have hAll : ∀ᵐ ω ∂P,∀ c : CoordJ,(Continuous fun t => J (comb dWin c) (X ω,t)) ∧
      ∀ t : ℝ≥0,(t:ℝ≥0∞)<(X ω).life → M (X ω,t) (comb dWin c)=-J (comb dWin c) (X ω,t) := by
    filter_upwards [hRangeBound,hC] with ω hRB hC c
    exact ⟨hC c,fun t ht => diskUniformMean_eval (hRB.1 t ht) c⟩
  have hWeak : ∀ᵐ ω ∂P,∀ φ : DiskTest,ContinuousOn (fun t => M (X ω,t) φ) {t : ℝ≥0 | (t:ℝ≥0∞)<(X ω).life} := by
    filter_upwards [hRangeBound,hAll] with ω hRB hA φ
    apply disk_mean_weakContinuous (fun t => M (X ω,t)) _ _ φ
    · intro c
      exact ((hA c).1.neg.continuousOn).congr fun t ht => (hA c).2 t ht
    · intro n
      obtain ⟨k,hk⟩ := hRB.2 n
      refine ⟨k,fun t ht c hc => ?_⟩
      rw [(hA c).2 t ht,abs_neg]
      exact hk t ht c hc
  refine ⟨J,M,fun φ => (hj φ).1,measurable_diskUniformMean (fun φ => (hj φ).1),hAll,hWeak,fun T hT φ => ?_⟩
  have hConv (ψ : DiskTest) := (hj ψ).2.2.2 T hT
  refine ⟨hConv φ,?_⟩
  have hLife : IsStoppingTime (filt F P) (fun ω => (X ω).life) :=
    fun t => Ito.le_usualAugmentation F P t _ (isStoppingTime_radial_life hs.2.2.2.1 t)
  have hτ := hT.min hLife
  obtain ⟨I,hI,_,hEvalI⟩ := exists_diskGaussField hq ha hs hLaw hc hBc hτ
  have heq (ψ : DiskTest) : (fun ω => J ψ (X ω,T ω))=ᵐ[P] I ψ :=
    tendstoInMeasure_ae_unique (hConv ψ) (hI ψ).2.2
  have hM (ψ : DiskTest) := ae_diskMeanFromTests hq ha hs hLaw hc hBc hτ (fun φ => (hI φ).1) (fun φ => (hI φ).2.2) hEvalI ψ
  let S : Set Ω := {ω | (T ω:ℝ≥0∞)<(X ω).life}
  have hSm : MeasurableSet S := measurableSet_lt (measurable_coe_nnreal_ennreal.comp (QuantumZipper.StrongMarkov.measurable_of_isStoppingTime hT)) (IGBlueprint.Lib.OneUnique.measurable_life.comp hs.2.1)
  filter_upwards [ae_restrict_of_ae (s := S) hAll,ae_restrict_of_ae (s := S) (ae_all_iff.2 fun c : CoordJ => heq (comb dWin c)),
    ae_restrict_of_ae (s := S) (ae_all_iff.2 fun c : CoordJ => hM (comb dWin c)),
    ae_restrict_of_ae (s := S) (hM φ),ae_restrict_of_ae (s := S) (heq φ),ae_restrict_mem hSm] with ω h0 h1 h2 h3 h4 hS
  have hh : M (X ω,T ω)=diskMeanFromTests I ω := by
    apply injective_pairJ dWin
    funext c
    change M (X ω,T ω) (comb dWin c)=diskMeanFromTests I ω (comb dWin c)
    rw [(h0 c).2 _ hS,h1 c,h2 c]
    rfl
  rw [hh,h3,h4]
  rfl


end IGBlueprint.Lib.N21_1Pair
#print axioms IGBlueprint.Lib.N21_1Pair.ae_diskUniform_rangeSet_bound
#print axioms IGBlueprint.Lib.N21_1Pair.disk_coord_bound_all
#print axioms IGBlueprint.Lib.N21_1Pair.disk_mean_weakContinuous
#print axioms IGBlueprint.Lib.N21_1Pair.exists_diskSimultMean_weak
