import IGBlueprint.Lib.N27_5LivePath
import IGBlueprint.Lib.N27_5Deck
import IGBlueprint.Lib.N29_1V
import IGBlueprint.Lib.N23_1StationaryLawLift
import IGBlueprint.Lib.N22_1RayLift
import IGBlueprint.Lib.N22_1AeMapContinuousSigma

/-! The actual whole-plane marked ray has its continuous simple log
lift from the strict generated-path results. Integer shifts and genuine
compact clipping preserve the full logarithmic prefix and its early
normalization, so the proper marginal can use the same facts. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Real

namespace IGBlueprint.Lib.N27_5MarkedLogLaw
open N29_1 N22_1 N20_0

/-- Strict input for the log-tip regularity, using the actual
whole-plane subordinate-ray results instead of the later numbered
ordinary-ray root. -/
theorem ae_marked_logProps {p : Seed} (hp : p.good) (hq : p.q<4) :
    ∀ᵐ e∂p.rayLaw,e∈planeCont ∧ LogProps e ∧ Continuous e.tipLog := by
  have hL := (N24_5.planeLaw_rayLaw hp).2.1
  have hT := (n20_1 p.q p.ρ p.μ hp.1 hp.2).2
  filter_upwards [hL,hT,N23_1.ae_nonzero_rayLaw hp,N23_1.ae_simple_logLift_rayLaw hp hq] with e he ht hn hl
  obtain ⟨l,hlc,hli,hle⟩ := hl
  have hg := he.1
  have hLog : LogProps e := {
    cont := N24_5.continuous_η_of_generated hg
    zero := (hg 0).1
    infty := N24_5.tendsto_cobounded_of_pt ht
    tip := fun t=>((hg t).2.2.2 t le_rfl).2.1
    ne := hn
    lift := fun T=>⟨l,hlc.continuousOn,hli.injOn,fun t _=>hle t⟩ }
  exact ⟨⟨N20_0.continuous_of_generated hg,he.2.1⟩,hLog,continuous_tipLog hg hn⟩

/-- The geometry carried by one actual stopped marked coordinate. -/
def PrefixLogGood (e : PlaneRay) (T : ℝ) : Prop :=
  Continuous e.η ∧ Tendsto e.η atBot (𝓝 0) ∧
  ContinuousOn e.tipLog (Iic T) ∧ InjOn e.tipLog (Iic T) ∧
  (∀ t≤T,Complex.exp (e.tipLog t)=e.η t) ∧
  Tendsto (fun t=>(e.tipLog t).re) atBot atBot

/-- The full marked prefix of any deck translate of a genuine ray
inherits the actual log path, including its absolute deck. -/
theorem prefixLogGood_absolute {e : PlaneRay} (he : LogProps e) (hc : Continuous e.tipLog)
    (j : ℤ) (T : ℝ) : PrefixLogGood ((e.addIndex j).absolute T) T := by
  let R := (e.addIndex j).absolute T
  have hEq (t : ℝ) (ht : t≤T) : R.tipLog t=deck j (e.tipLog t) := by
    unfold R
    rw [tipLog_absolute ht,tipLog_addIndex]
  have hη (t : ℝ) : R.η t=e.η (min T t) := rfl
  have hηc : Continuous R.η := by
    change Continuous (fun t=>e.η (min T t))
    exact he.cont.comp (continuous_const.min continuous_id)
  have hη0 : Tendsto R.η atBot (𝓝 0) := by
    refine he.zero.congr' ?_
    filter_upwards [eventually_le_atBot T] with t ht
    rw [hη,min_eq_right ht]
  have hd : Continuous (deck j) := by unfold deck;fun_prop
  have hci : ContinuousOn R.tipLog (Iic T) := (hd.comp hc).continuousOn.congr hEq
  have hii : InjOn R.tipLog (Iic T) := by
    intro v w hv hw heq
    rw [hEq v hv,hEq w hw,deck,deck] at heq
    exact injective_tipLog he hc (add_right_cancel heq)
  have hExp (t : ℝ) (ht : t≤T) : Complex.exp (R.tipLog t)=R.η t := by
    rw [hEq t ht,exp_deck,exp_tipLog (he.tip t) (he.ne t),hη,min_eq_right ht]
  have hEarly : Tendsto (fun t=>(R.tipLog t).re) atBot atBot := by
    refine (tendsto_re_tipLog_atBot he).congr' ?_
    filter_upwards [eventually_le_atBot T] with t ht
    rw [hEq t ht,re_deck]
  exact ⟨hηc,hη0,hci,hii,hExp,hEarly⟩

/-- The genuine absolute compact-exit lift has the prefix data through
its actual exit time. -/
theorem prefixLogGood_exit {e : PlaneRay} (he : LogProps e) (hc : Continuous e.tipLog)
    (j : ℤ) {V : Window} (hV : 0∈points V) (hB : Bornology.IsBounded (points V)) :
    PrefixLogGood ((e.addIndex j).exitRay V) (((e.addIndex j).exitRay V).exitTime V) := by
  have hT := exitTime_absolute (tipProps_addIndex he.toTipProps j) hV hB
  unfold PlaneRay.exitRay at hT ⊢
  rw [hT]
  exact prefixLogGood_absolute he hc j ((e.addIndex j).exitTime V)

/-- The actual joint proper exit inherits the genuine marked prefix
property through the full lift witness. The probability source is the
same absolute-exit resampling source, so no independent ray is used. -/
theorem ae_proper_marked_prefix_of_witness {p : Seed} (hp : p.good) (hq : p.q<4)
    {U V : Window} (hV : exitWindow V U) {J : Measure (ExitPair U)}
    {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    (ν : Measure Ω) [IsProbabilityMeasure ν] (Φ : Ω→ExitPair U) (g : Ω→PlaneRay)
    (hΦ : Measurable Φ) (hg : Measurable g) (hJ : J≪ν.map Φ) (hgLaw : ν.map g≪p.rayLaw)
    (hMarked : ∀ᵐ x∂ν,(Φ x).1∈planeCont ∧ ∃ j : ℤ,(Φ x).1=((g x).addIndex j).exitRay V) :
    ∀ᵐ y∂J,PrefixLogGood y.1 (y.1.exitTime V) := by
  have hVB : Bornology.IsBounded (points V) := hV.2.2.1.isBounded.subset subset_closure
  have hG := ae_of_ae_map hg.aemeasurable (hgLaw.ae_le (ae_marked_logProps hp hq))
  have hP : ∀ᵐ x∂ν,PrefixLogGood (Φ x).1 ((Φ x).1.exitTime V) := by
    filter_upwards [hG,hMarked] with x hx hm
    obtain ⟨j,hj⟩ := hm.2
    rw [hj]
    exact prefixLogGood_exit hx.2.1 hx.2.2 j hV.1 hVB
  letI : IsProbabilityMeasure (ν.map Φ) := (Measure.isProbabilityMeasure_map_iff hΦ.aemeasurable).2 inferInstance
  exact hJ.ae_le (ae_map_continuous_pair_sigmaFinite hΦ.aemeasurable (hMarked.mono fun _ h=>h.1) hP)

end IGBlueprint.Lib.N27_5MarkedLogLaw

#print axioms IGBlueprint.Lib.N27_5MarkedLogLaw.ae_marked_logProps
#print axioms IGBlueprint.Lib.N27_5MarkedLogLaw.prefixLogGood_absolute
#print axioms IGBlueprint.Lib.N27_5MarkedLogLaw.prefixLogGood_exit
#print axioms IGBlueprint.Lib.N27_5MarkedLogLaw.ae_proper_marked_prefix_of_witness
