import IGBlueprint.Lib.N26_1FinShift
import IGBlueprint.Lib.N25_1FinFam
import IGBlueprint.Lib.N22_1Fin
import IGBlueprint.Lib.N29_8PropLaw

/-!
# Node 72.1: one turn of a maximal ray

`maximal_turn`: if the constant `r` of the seed is added to the mean of the field, the law of the maximal ray with its field is the old law with one more turn of the driver and
the field raised by `r`. The mean moves by the same constant everywhere, so no tilt is needed (compare `N26_1Fin.prescription_turn`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_1Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N26_1Fin LQGMetric LQGMetric.MarkovHarm LQGMetric.MarkovZB
  IGBlueprint.Lib.N21_3
open IGBlueprint.Lib.N29_8Prop (gffLaw_shift properData_add)
open IGBlueprint.Lib.N25_1Fin (ExitLaws exitLaws_of)

variable {U V : Window} {p : Seed} {m : ℂ → ℝ} {J : Measure (ExitPair U)}

/-- One turn of the driver, and the field raised by the constant of the seed. -/
def up1 (p : Seed) (x : ExitPair U) : ExitPair U := (x.1.addIndex 1, shift x.2 p.r)

theorem meas_up1 : Measurable (up1 (U := U) p) :=
  ((measurable_addIndex 1).comp measurable_fst).prodMk ((N25_2.measurable_add_fld _).comp measurable_snd)

/-- **A grounded field raised by the constant** is grounded for the turned ray and the raised mean. -/
theorem grounded_up {e : PlaneRay} {s : ℝ} (hK : IsClosed (e.trace s)) (hm : Harmonic (points U) m) (hq : 0 < p.q) {M : Fld U}
    (hM : e.grounded p m s M) : (e.addIndex 1).grounded p (fun w => m w + p.r) s (shift M p.r) := by
  have ho : IsOpen (e.outside s) := hK.isOpen_compl
  refine ⟨hasBanks_addIndex e 1 p hq hM.1 ho, fun ψ hψ φ hφ => ?_⟩
  change plateau (e.trace s) U ψ 1 at hψ
  change tsupport φ ⊆ points U \ e.trace s at hφ
  have h1 := hM.2 ψ hψ φ hφ
  have hmean : ∀ z ∈ e.outside s, (e.addIndex 1).mean p s z = e.mean p s z + p.r := fun z hz => by
    have := mean_addIndex e 1 p hq hM.1 hz
    rwa [Int.cast_one, one_mul] at this
  have h3 : (e.addIndex 1).sourceTerm p s (fun w => m w + p.r) ψ = e.sourceTerm p s m ψ := by
    funext z
    unfold PlaneRay.sourceTerm
    change (e.outside s).indicator _ z = (e.outside s).indicator _ z
    by_cases hz : z ∈ e.outside s
    · rw [indicator_of_mem hz, indicator_of_mem hz]
      refine congrArg Neg.neg (negLap_congr ?_)
      filter_upwards [ho.mem_nhds hz] with w hw
      show ψ w * ((e.addIndex 1).mean p s w - (m w + p.r)) = ψ w * (e.mean p s w - m w)
      rw [hmean w hw]; ring
    · rw [indicator_of_notMem hz, indicator_of_notMem hz]
  rw [N25_2Pin.shift_apply, h1, h3]
  have h7 : against ((fun w => m w + p.r) + ψ * ((e.addIndex 1).mean p s - fun w => m w + p.r)) φ =
      against (m + ψ * (e.mean p s - m)) φ + p.r * mass φ := by
    have i1 : Integrable fun z => (m + ψ * (e.mean p s - m)) z * φ z :=
      integrable_mul_test φ fun z hz => by
        have k1 : ContinuousAt m z := (HarmonicAt.analyticAt (hm z (hφ hz).1)).continuousAt
        have k2 : ContinuousAt (e.mean p s) z := (HarmonicAt.analyticAt (hM.1.1 z (hφ hz).2)).continuousAt
        exact k1.add (hψ.1.continuous.continuousAt.mul (k2.sub k1))
    unfold against mass
    rw [← integral_const_mul, ← integral_add i1 ((φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport).const_mul _)]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    by_cases hz : z ∈ tsupport φ
    · show (m z + p.r + ψ z * ((e.addIndex 1).mean p s z - (m z + p.r))) * φ z = (m z + ψ z * (e.mean p s z - m z)) * φ z + _
      rw [hmean z (hφ hz).2]
      ring
    · simp only [image_eq_zero_of_notMem_tsupport hz, mul_zero, add_zero]
  rw [h7]
  show _ + greenCov (points U \ e.trace s) _ φ + _ = _ + greenCov (points U \ e.trace s) _ φ
  ring

/-- **The raised law has the exit prescription** of the raised mean. -/
theorem prescription_up (hU : properData U m) (hq : 0 < p.q) (hJ : ExitPrescription p m V J) :
    ExitPrescription p (fun w => m w + p.r) V (J.map (up1 p)) := by
  have hadm := ae_adm hJ
  have hgood := ae_good hJ
  have hG := hJ.1
  have hP := hG.1
  set T := up1 (U := U) p with hT
  have hTm : Measurable T := meas_up1
  have hJ'p : IsProbabilityMeasure (J.map T) := (Measure.isProbabilityMeasure_map_iff hTm.aemeasurable).2 hP
  have hg' : ∀ᵐ y ∂J.map T, y.1 ∈ Good :=
    (ae_map_iff hTm.aemeasurable (measurable_fst measurableSet_good)).2 (hgood.mono fun x hx => good_addIndex hx 1)
  have hback : ∀ {q : ExitPair U → Prop}, (∀ᵐ x ∂J, q (T x)) → ∀ᵐ y ∂J.map T, q y :=
    fun h => ae_map_of_ae' hTm (stdAe_pair hgood) (stdAe_pair hg') h
  refine ⟨?_, hback (q := fun y => Adm p V y.1) (hadm.mono fun x hx => adm_addIndex hx 1), fun τ hτ => ?_⟩
  · refine gff_map (h := fun h : Fld U => h) (P := gffLaw U fun w => m w + p.r) (locallyIntegrableOn_of_proper (properData_add hU p.r))
      (N25_2.gff_gffLaw hU.1.2 (locallyIntegrableOn_of_proper (properData_add hU p.r))) hJ'p measurable_snd ?_
    have k1 : Measurable fun h : Fld U => shift h p.r := N25_2.measurable_add_fld _
    rw [Measure.map_map measurable_snd hTm, ← gffLaw_shift hU.1 (N25_2.continuousOn_of_harmonic hU.2.2.2.2),
      ← N22_1Fin.gff_map_eq hU hG, Measure.map_map k1 measurable_snd, Measure.map_id']
    rfl
  · obtain ⟨⟨hm, hk⟩, hle⟩ := hτ
    set σ : PlaneRay → ℝ := fun e => τ (e.addIndex 1) with hσ
    have hfst : (J.map T).map Prod.fst = (J.map Prod.fst).map fun e => e.addIndex 1 := by
      rw [Measure.map_map measurable_fst hTm, Measure.map_map (measurable_addIndex 1) measurable_fst]; rfl
    have hle' : ∀ᵐ x ∂J, σ x.1 ≤ x.1.exitTime V := ae_of_ae_map hTm.aemeasurable hle
    have hstop : exitStop V J σ := by
      refine ⟨⟨?_, fun t => ?_⟩, hle'⟩
      · have h1 := hm
        rw [hfst] at h1
        exact h1.comp_measurable (measurable_addIndex 1)
      · obtain ⟨C, hC, h⟩ := known_iff.1 (hk t)
        rw [hfst] at h
        exact known_iff.2 ⟨(fun e : PlaneRay => e.addIndex 1) ⁻¹' C, measurable_addIndex 1 hC, ae_of_ae_map (measurable_addIndex 1).aemeasurable h⟩
    obtain ⟨M, hMg, hMG⟩ := hJ.2.2 σ hstop
    have h2 := greenGiven_add_const (regular U fun _ => p.r) hMG
    set H : ExitPair U → ℝ × PlaneRay := fun x => (σ x.1, x.1.absolute (σ x.1)) with hH
    have hsig : readSigma J H = readSigma J fun x : ExitPair U => (τ (T x).1, (T x).1.absolute (τ (T x).1)) := by
      refine le_antisymm
        (readSigma_mono (f := fun z : ℝ × PlaneRay => (z.1, z.2.addIndex (-1))) (measurable_fst.prodMk ((measurable_addIndex (-1)).comp measurable_snd))
          (ae_of_all _ fun x => ?_))
        (readSigma_mono (f := fun z : ℝ × PlaneRay => (z.1, z.2.addIndex 1)) (measurable_fst.prodMk ((measurable_addIndex 1).comp measurable_snd))
          (ae_of_all _ fun x => rfl))
      show (σ x.1, ((x.1.absolute (σ x.1)).addIndex 1).addIndex (-1)) = _
      rw [addIndex_neg_cancel]
    rw [hsig] at h2
    obtain ⟨g₀, hg₀, hgM, hgG⟩ := greenGiven_map (P := J) (f := T) hTm (stdAe_pair hgood) (stdAe_pair hg')
      (F' := fun y : ExitPair U => (τ y.1, y.1.absolute (τ y.1))) (aemeasurable_record hg' hm) (ae_of_all _ fun x => rfl) (h' := Prod.snd) measurable_snd
      (fun x => rfl) (A' := fun y => points U \ y.1.trace (τ y.1)) (ae_of_all _ fun x => rfl) h2
    refine ⟨fun y => g₀ (τ y.1, y.1.absolute (τ y.1)), ?_, hgG⟩
    refine hback (q := fun y => y.1.grounded p (fun w => m w + p.r) (τ y.1) (g₀ (τ y.1, y.1.absolute (τ y.1)))) ?_
    filter_upwards [hMg, hgM, hadm] with x h1 h2 h4
    show (x.1.addIndex 1).grounded p _ (τ (x.1.addIndex 1)) (g₀ (τ (x.1.addIndex 1), (x.1.addIndex 1).absolute (τ (x.1.addIndex 1))))
    refine (?_ : (x.1.addIndex 1).grounded p _ (τ (x.1.addIndex 1)) (shift (M x) p.r)) |> fun h => (congrArg _ h2).mp h
    exact grounded_up (isClosed_trace _ _ h4.tendsto h4.continuous_η.continuousOn) hU.2.2.2.2 hq h1

theorem index_back (n k : ℤ) (h : n + k = 0) (γ : Ray) : Ray.addIndex (Ray.addIndex γ n) k = γ := funext fun i => by
  show ((γ i).addIndex n).addIndex k = γ i
  rw [PlaneTurn.addIndex_addIndex, h, N25_1Fin.addIndex_zero']

/-- The turn of a maximal pair has a measurable inverse. -/
def upE (p : Seed) : MaxPair U ≃ᵐ MaxPair U where
  toFun x := (x.1.addIndex 1, shift x.2 p.r)
  invFun x := (x.1.addIndex (-1), shift x.2 (-p.r))
  left_inv x := Prod.ext (index_back 1 (-1) (by norm_num) x.1) (by
    show shift (shift x.2 p.r) (-p.r) = x.2
    rw [N25_2Pin.shift_shift, add_neg_cancel, N25_2Pin.shift_zero])
  right_inv x := Prod.ext (index_back (-1) 1 (by norm_num) x.1) (by
    show shift (shift x.2 (-p.r)) p.r = x.2
    rw [N25_2Pin.shift_shift, neg_add_cancel, N25_2Pin.shift_zero])
  measurable_toFun := ((PlaneTurn.measurable_ray_addIndex 1).comp measurable_fst).prodMk ((N25_2.measurable_add_fld _).comp measurable_snd)
  measurable_invFun := ((PlaneTurn.measurable_ray_addIndex (-1)).comp measurable_fst).prodMk ((N25_2.measurable_add_fld _).comp measurable_snd)

/-- **The maximal ray of the raised field.** -/
theorem maximal_turn (hp : p.good) (hU : properData U m) :
    maximal p U (fun w => m w + p.r) = (maximal p U m).map fun x => (x.1.addIndex 1, shift x.2 p.r) := by
  have hU' := properData_add hU p.r
  have hE : ExitLaws p U m := exitLaws_of N22_1Fin.n22_1_of hp hU
  have hE' : ExitLaws p U (fun w => m w + p.r) := exitLaws_of N22_1Fin.n22_1_of hp hU'
  obtain ⟨h1, -, h3, -⟩ := N22_1Fin.n22_1_of p U _ hp hU'
  have hT : Measurable fun x : MaxPair U => ((x.1.addIndex 1, shift x.2 p.r) : MaxPair U) :=
    ((PlaneTurn.measurable_ray_addIndex 1).comp measurable_fst).prodMk ((N25_2.measurable_add_fld _).comp measurable_snd)
  have hP := hE.max.1
  refine (h3 _ hE.ex).unique hE'.max ⟨(Measure.isProbabilityMeasure_map_iff hT.aemeasurable).2 hP, ?_, fun i => ?_⟩
  · refine ((upE (U := U) p).measurableEmbedding.ae_map_iff (p := fun x => Ray.consistent (exhauster U) x.1)).2 (hE.max.2.1.mono fun x hx i => ?_)
    obtain ⟨⟨a1, a2, a3⟩, a4⟩ := hx i
    exact ⟨⟨a1, a2, congrArg (fun e : PlaneRay => e.addIndex 1) a3⟩, congrArg (fun e : PlaneRay => e.addIndex 1) a4⟩
  · have h4 : exitJoint p (fun w => m w + p.r) (exhauster U i) U = (exitJoint p m (exhauster U i) U).map (up1 p) :=
      (h1 _ (hE.ex.1 i).1).1.unique (hE'.pres _ (hE.ex.1 i).1) (prescription_up hU hp.1 (hE.pres _ (hE.ex.1 i).1))
    have hi : Measurable fun x : MaxPair U => (x.1 i, x.2) := ((measurable_pi_apply i).comp measurable_fst).prodMk measurable_snd
    refine ⟨hi.aemeasurable, ?_⟩
    rw [h4, ← (hE.max.2.2 i).2, Measure.map_map hi hT, Measure.map_map meas_up1 hi]
    rfl

end IGBlueprint.Lib.N72_1Fin
