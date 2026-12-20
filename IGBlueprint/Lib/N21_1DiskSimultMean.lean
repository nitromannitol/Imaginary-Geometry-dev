import IGBlueprint.Lib.N21_1DiskSimultRange
import IGBlueprint.Lib.N21_1DiskMeanVersion

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE LQGMetric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair

open IGBlueprint.Lib.N2_2Noise (gam)
open IGBlueprint.Lib.N2_2Ito
open IGBlueprint.Lib.N2_2Integrand (filt)

/-- The actual common distribution reconstructed from the continuous
coordinate means, without a stop-dependent choice. -/
def diskUniformMean (J : DiskTest → Radial × ℝ≥0 → ℝ) (p : Radial × ℝ≥0) : DiskField :=
  pairJInv dWin (fun c => -J (comb dWin c) p)

theorem measurable_diskUniformMean {J : DiskTest → Radial × ℝ≥0 → ℝ} (hJm : ∀ φ,Measurable (J φ)) :
    Measurable (diskUniformMean J) := (measurable_pairJInv dWin).comp (Measurable.of_eval fun c => (hJm (comb dWin c)).neg)

theorem diskUniformMean_eval {J : DiskTest → Radial × ℝ≥0 → ℝ} {p : Radial × ℝ≥0}
    (h : (fun c => -J (comb dWin c) p)∈rangeSet dWin) (c : CoordJ) :
    diskUniformMean J p (comb dWin c)=-J (comb dWin c) p := by
  rw [← range_pairJ_eq] at h
  obtain ⟨h₀,h₀eq⟩ := h
  unfold diskUniformMean
  rw [← h₀eq,pairJInv_pairJ]
  exact congrFun h₀eq c

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 mΩ}
  {X : Ω → Radial} {q b : ℝ} {a : CircleWord} {B : ℝ≥0 → Ω → ℝ}

/-- The centered stochastic mean is an actual distribution at every
live time on one event of full measure. The same measurable function of
the radial path and time gives the stochastic integral at every augmented
finite stop, on its live restriction, for every disk test. -/
theorem exists_diskSimultMean (hq : 0<q) (ha : a.ordered)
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
      ∀ (T : Ω → ℝ≥0),IsStoppingTime (filt F P) (fun ω => (T ω:WithTop ℝ≥0)) →
        ∀ φ,TendstoInMeasure P (predSum (stoppedProcess B (fun ω => min (T ω:ℝ≥0∞) (X ω).life))
          (diskIntegrand a.data.length X φ)) atTop (fun ω => J φ (X ω,T ω)) ∧
        (∀ᵐ ω ∂P.restrict {ω | (T ω:ℝ≥0∞)<(X ω).life},M (X ω,T ω) φ=-J φ (X ω,T ω)) := by
  have h := fun φ => exists_diskUniformRead hq ha hs hLaw hc hBc φ
  choose J hj using h
  let M := diskUniformMean J
  have hRange := ae_diskUniform_rangeSet hq ha hs hLaw hc hBc (fun φ => (hj φ).1)
    (fun φ => (hj φ).2.1) (fun φ => (hj φ).2.2.1)
    (fun φ t => (hj φ).2.2.2 (fun _ => t) (isStoppingTime_const _ t)) hJ'm hJ' hEval
  have hC := ae_all_iff.2 (fun c : CoordJ => (hj (comb dWin c)).2.1)
  have hAll : ∀ᵐ ω ∂P,∀ c : CoordJ,(Continuous fun t => J (comb dWin c) (X ω,t)) ∧
      ∀ t : ℝ≥0,(t:ℝ≥0∞)<(X ω).life → M (X ω,t) (comb dWin c)=-J (comb dWin c) (X ω,t) := by
    filter_upwards [hRange,hC] with ω hR hC c
    exact ⟨hC c,fun t ht => diskUniformMean_eval (hR t ht) c⟩
  refine ⟨J,M,fun φ => (hj φ).1,measurable_diskUniformMean (fun φ => (hj φ).1),hAll,fun T hT φ => ?_⟩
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
