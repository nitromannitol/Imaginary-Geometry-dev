import IGBlueprint.Lib.N79_1DkfGiv
import IGBlueprint.Lib.N79_1DkfCrs
import IGBlueprint.Lib.N79_1DkfMea
import IGBlueprint.Lib.N79_1GwgTop
import IGBlueprint.Lib.N79_1PosFin

/-!
# Node 79.1: the root

`n79_1_of`: the frozen text of the node from the statements which are still open in our tree:
* `ForeGapStep` (ours): the second line at a gap;
* `DiscMarkov`: the Markov property of the field in finitely many discs (proved by the other group, not yet pushed);
* `RemainderStep`, `RemainderFullStep`: what is left of a line after the grown cut is the line of that cut (first line: proved by the other group; second line: with them);
* `N78_2`: node 78.2 (proved by the other group, not yet on main).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1Dkf

open IGBlueprint IGBlueprint.AnnularCut
open IGBlueprint.Lib.N79_1Fof (ForeGapStep)

/-- `DiscMarkov` of `GaMarkov79`, for admissible parameters. -/
def DiscMarkovStep : Prop := ∀ p : PairParameters, p.good → QMarkov.DiscMarkov p

/-- `Remainder` of `GaTransport79`, from `linesGiven`. -/
def RemainderStep : Prop := ∀ p : PairParameters, p.good → (∀ J : AnnularCut, J.marked → J.separated → J.linesGiven p) → Root79Transport.Remainder p

/-- `RemainderFull` for the line `b`, from `linesGiven`. -/
def RemainderFullStep (b : Bool) : Prop :=
  ∀ p : PairParameters, p.good → (∀ J : AnnularCut, J.marked → J.separated → J.linesGiven p) → Root79Transport.RemainderFull p b

/-- The text of node 78.2. -/
def N78_2 : Prop := ∀ (I : AnnularCut) (p : PairParameters), p.good → I.marked → I.separated → I.outer.matched p →
  ∀ P Q : Measure DirectedPair, I.twoRules p P → I.twoRules p Q → P = Q

variable {p : PairParameters} {I : AnnularCut}

/-- **The clause `growsAlong`**, from `linesGiven`: on success the first line lands, and the line along which the cut is grown is a piece of it. -/
theorem growsAlong_of (hL : I.linesGiven p) (hI : I.marked) {s : ℝ} (hsm : s ∈ Ioo 0 I.modulus) : I.growsAlong p s := by
  filter_upwards [hL.1.2, hL.2.2.1, (hL.2.2.2.2.2 s hsm).2.1] with h h1 h2 h3 hc
  have hG : I.graphAt p h false (I.experiment p h).1 := by
    rcases h1.1 with h4 | ⟨h4, -⟩
    · exact h4
    · exfalso
      obtain ⟨⟨z, hz, e⟩, -⟩ := hc.2.1
      rw [h4, N7_4.curve_finish_const] at e
      have e' : z = ((if false then I.force else I.driver : ℝ) : ℂ) * Complex.I := OnePoint.coe_injective e
      have hz' : z.re = I.modulus := hz
      rw [e'] at hz'
      simp at hz'
      linarith [hI.2.2.2.1]
  obtain ⟨A, hA, hJ⟩ := h3
  exact growthCut_prefix (start_ne hA) (h2 false A _ hA hG) hJ

/-- **The clause `restarts`**, from `Transport`. -/
theorem restarts_of (hp : p.good) (hL : ∀ J : AnnularCut, J.marked → J.separated → J.linesGiven p) (hT : Root79Transport.Transport p) (hI : I.marked) (hs : I.separated)
    (hmt : I.outer.matched p) {s : ℝ} (hsm : s ∈ Ioo 0 I.modulus) : I.restarts p s := by
  obtain ⟨hF, hg, K, hK, hc⟩ := (hL I hI hs).2.2.2.2.2 s hsm
  have : IsProbabilityMeasure (I.gaussian p) := QLines.gaussian_prob p I hI
  have hstd : StandardBorelSpace (Fld I.window) := LQGMetric.standardBorelSpace_distOn _
  have hmk : ∀ᵐ J ∂(I.gaussian p).map (I.unselectedGrowth p s), J.marked ∧ J.modulus = s := QMeas.cut_ae_of_law hF (hg.mono fun x ⟨A, _, hJ⟩ => ⟨hJ.2.1, hJ.2.2.1⟩)
  refine ⟨⟨K, hK, ?_⟩, fun u hu => ⟨K, hK, ?_⟩⟩
  · filter_upwards [hc, hmk, hT I hI hs hmt s hsm K hK] with J hJ hm ht hsep
    exact (ht hm.1 hm.2 hJ.1 hsep).1
  · have huI : u ∈ Ioo 0 I.modulus := ⟨hu.1, hu.2.trans hsm.2⟩
    filter_upwards [hc, hmk, hT I hI hs hmt s hsm K hK, Root79Transport.ae_given hK ((hL I hI hs).2.2.2.2.2 u huI).2.1] with J hJ hm ht hg2 hsep
    have huJ : u ∈ Ioo 0 J.modulus := by rw [hm.2]; exact hu
    have h3 : ∀ᵐ h' ∂(K J).map (restrictField J.window), J.grownIn p h' u (J.unselectedGrowth p u h') ∧ ∀ s G G', J.grownIn p h' s G → J.grownIn p h' s G' → G = G' := by
      rw [hJ.1.2]
      exact ((hL J hm.1 hsep).2.2.2.2.2 u huJ).2.1.and (growthCut_same hp hm.1 hsep)
    filter_upwards [(ht hm.1 hm.2 hJ.1 hsep).2, ae_of_ae_map hJ.1.1 h3, hg2] with x h4 h5 h6
    exact h5.2 u _ _ (h4 u hu _ h6) h5.1

/-- **The clause on trials**, from the rules at a crossing and 78.2. -/
theorem given_of (hR : ∀ I : AnnularCut, I.marked → I.separated → I.outer.matched p → I.twoRules p (I.selected p)) (h78 : N78_2) (hp : p.good)
    (R : Measure OuterTrial) (hK : OuterTrial.observationKernel p R) :
    Given (normalize (R.restrict {x | x.test = true})) OuterTrial.data OuterTrial.crossing (fun J => J.selected p) := by
  obtain ⟨_, htest, hmatch, ⟨K, hG, hc⟩, _, _⟩ := hK
  set S := R.restrict {x | x.test = true} with hS
  have hmt : MeasurableSet {T : OuterTrial | T.test = true} := by
    have h : Measurable (fun T : OuterTrial => (T.observation, T.data, T.auxiliary, T.crossing, T.full, T.field, T.test)) := comap_measurable _
    exact h.snd.snd.snd.snd.snd.snd (measurableSet_singleton true)
  have hgood : ∀ᵐ x ∂normalize S, x.data.marked ∧ x.data.separated ∧ x.data.outer.matched p := by
    refine Measure.ae_smul_measure ?_ _
    have h1 : ∀ᵐ x ∂S, x.test = true := ae_restrict_mem hmt
    have h2 : ∀ᵐ x ∂S, (x.test = true ↔ x.success) := ae_restrict_of_ae htest
    filter_upwards [h1, h2, hmatch] with x hx hy hz
    have h := hy.1 hx
    exact ⟨h.2.1, h.2.2.1, h.1 ▸ hz⟩
  have hfin : IsFiniteMeasure (normalize S) := ⟨by
    rw [normalize, Measure.smul_apply, smul_eq_mul]
    exact lt_of_le_of_lt (ENNReal.inv_mul_le_one _) ENNReal.one_lt_top⟩
  have hg : ∀ᵐ J ∂(normalize S).map OuterTrial.data, J.marked ∧ J.separated ∧ J.outer.matched p := QMeas.cut_ae_of_law hG.1 hgood
  have heq : K =ᵐ[(normalize S).map OuterTrial.data] fun J => J.selected p := by
    filter_upwards [hg, hc] with J hJ hr
    exact h78 J p hp hJ.1 hJ.2.1 hJ.2.2 _ _ hr (hR J hJ.1 hJ.2.1 hJ.2.2)
  obtain ⟨hF, hGm, hKm, hprob, hrect⟩ := hG
  refine ⟨hF, hGm, hKm.congr heq, ?_, fun A B hA hB => ?_⟩
  · filter_upwards [hprob, heq] with J h1 h2
    rwa [← h2]
  · rw [hrect A B hA hB]
    refine lintegral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [ae_of_ae_map hF heq] with x hx
    rw [hx]

/-- **Node 79.1** in its frozen words, from the statements which are still open. -/
theorem n79_1_of (h0 : ForeGapStep) (hdm : DiscMarkovStep) (hr : RemainderStep) (hf : ∀ b, RemainderFullStep b) (h78 : N78_2)
    (p : PairParameters) (I : AnnularCut) (hp : p.good) (hI : I.marked) (hs : I.separated) (hm : I.outer.matched p) :
    I.twoGraphs p (I.experiment p) ∧
      (∀ A, I.twoGraphs p A → A =ᵐ[I.gaussian p] I.experiment p) ∧
      0 < I.successProbability p ∧
      I.twoRules p (I.selected p) ∧
      (∀ R, I.twoRules p R → R = I.selected p) ∧
      (∀ R : Measure OuterTrial, OuterTrial.observationKernel p R →
        Given (normalize (R.restrict {x | x.test = true})) OuterTrial.data OuterTrial.crossing
          (fun J => J.selected p)) ∧
      AnnularCut.growthMeasurable p ∧
      ∀ s ∈ Ioo 0 I.modulus, I.grows p s (I.unselectedGrowth p s) ∧ I.restarts p s ∧ I.growsAlong p s := by
  have hL : ∀ J : AnnularCut, J.marked → J.separated → J.linesGiven p := linesGiven (lines_true h0) hp (hdm p hp)
  have hR : ∀ I : AnnularCut, I.marked → I.separated → I.outer.matched p → I.twoRules p (I.selected p) := N79_1.crossing_rules p hp hL
  have hT : Root79Transport.Transport p := Root79Transport.transport p (fun I hI hs s hsm => ⟨_, (hL I hI hs).2.2.2.2.2 s hsm⟩) (nested p hp) (drivenLines p hp) (hr p hp hL)
    N79_1Gwg.growGrow (Root79Transport.crossCarries_of p hp hL (N79_1.orderedReceived p hp hL) (hf false p hp hL) (hf true p hp hL) Root79Transport.landingAngle)
  exact ⟨(hL I hI hs).1, fun A hA => graphsUniqueAe hp hI hs hA (hL I hI hs).1, N79_1.crossing_positive p hp hL I hI hs hm, hR I hI hs hm,
    fun R h => h78 I p hp hI hs hm R _ h (hR I hI hs hm), given_of hR h78 hp,
    QMeas.growthMeasurable_of p hp (nested p hp) (fun I hI _ => graphsUnique p I hp hI) (drivenLines p hp) fun I hI hs => ⟨(hL I hI hs).1, (hL I hI hs).2.2.2.2.2⟩,
    fun s hsm => ⟨(hL I hI hs).2.2.2.2.2 s hsm, restarts_of hp hL hT hI hs hm hsm, growsAlong_of (hL I hI hs) hI hsm⟩⟩

end IGBlueprint.Lib.N79_1Dkf
