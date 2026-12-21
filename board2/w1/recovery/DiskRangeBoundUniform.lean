import IGBlueprint.Lib.N21_1DiskMedianAt
import IGBlueprint.Lib.N21_1DiskRangeBound

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE Complex LQGMetric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair

open IGBlueprint.Lib.N2_2Noise (gam)
open IGBlueprint.Lib.N2_2Ito
open IGBlueprint.Lib.N2_2Integrand (filt)
open InteractingSLE.Sec2.Assembly (dyad flr dyad_flr_le tendsto_dyad_flr)

/-- The countable ordered set of dyadic radial times. -/
abbrev DiskDyadic := ↥(range (fun p : ℕ × ℕ => dyad p.1 p.2))

def diskDyadic (j k : ℕ) : DiskDyadic := ⟨dyad j k,⟨(j,k),rfl⟩⟩

instance : Countable DiskDyadic := (countable_range (fun p : ℕ × ℕ => dyad p.1 p.2)).to_subtype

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

end IGBlueprint.Lib.N21_1Pair
