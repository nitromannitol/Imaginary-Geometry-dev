import IGBlueprint.Lib.N21_1PairCopies
import IGBlueprint.Lib.N24_1DiskSurvival
import IGBlueprint.Lib.N21_1PairCodeFiltration
import IGBlueprint.Lib.N21_1PairCodePast
import IGBlueprint.Lib.N21_1PairMarkovGiven
import IGBlueprint.Lib.N21_1DiskRestartFieldFiber
import IGBlueprint.Lib.N21_2GivenCondDistrib
import IGBlueprint.Lib.GivenOutput
import IGBlueprint.Lib.N24_2_RestLaw
import IGBlueprint.Lib.N21_2GivenChar
import IGBlueprint.Lib.N21_2AeDescendPred
import IGBlueprint.Lib.N25_5BankDenseMoment
import IGBlueprint.Lib.N27_1DiskCongr
import IGBlueprint.Lib.N77_5Cond
import IGBlueprint.Lib.RMkGiven
import IGBlueprint.Lib.N24_2_GivenCode
import IGBlueprint.Lib.N24_2_HistRecord

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N24_2
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N21_1Pair

private theorem given_pull' {Ω Ω' X Y : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace X] [MeasurableSpace Y] {P : Measure Ω} {g : Ω → Ω'} {R : Ω' → X}
    {S : Ω' → Y} {K : X → Measure Y} (hg : AEMeasurable g P) (h : Given (P.map g) R S K) :
    Given P (R ∘ g) (S ∘ g) K := by
  obtain ⟨hR, hS, hK, hp, hrect⟩ := h
  have hmap : (P.map g).map R = P.map (R ∘ g) := AEMeasurable.map_map_of_aemeasurable hR hg
  rw [hmap] at hK hp
  refine ⟨hR.comp_aemeasurable hg, hS.comp_aemeasurable hg, hK, hp, fun A B hA hB => ?_⟩
  have hsA : NullMeasurableSet (R ⁻¹' A) (P.map g) := hR.nullMeasurable hA
  have hsB : NullMeasurableSet (S ⁻¹' B) (P.map g) := hS.nullMeasurable hB
  have hf : AEMeasurable (fun w => K (R w) B) (P.map g) := by
    have hKR : AEMeasurable (K ∘ R) (P.map g) :=
      AEMeasurable.comp_aemeasurable (by rw [hmap]; exact hK) hR
    exact (Measure.measurable_coe hB).comp_aemeasurable hKR
  have h1 : (P.map g) {w | R w ∈ A ∧ S w ∈ B} = P {ω | R (g ω) ∈ A ∧ S (g ω) ∈ B} :=
    Measure.map_apply₀ hg (hsA.inter hsB)
  have h2 : ∫⁻ w in R ⁻¹' A, K (R w) B ∂P.map g
      = ∫⁻ ω in (R ∘ g) ⁻¹' A, K (R (g ω)) B ∂P := by
    have hsA' : NullMeasurableSet ((R ∘ g) ⁻¹' A) P := (hR.comp_aemeasurable hg).nullMeasurable hA
    rw [← lintegral_indicator₀ hsA, ← lintegral_indicator₀ hsA',
      lintegral_map' (hf.indicator₀ hsA) hg]
    rfl
  change P {ω | R (g ω) ∈ A ∧ S (g ω) ∈ B} = ∫⁻ ω in (R ∘ g) ⁻¹' A, K (R (g ω)) B ∂P
  rw [← h1, ← h2]
  exact hrect A B hA hB

def restarted (P : Measure Run) [IsProbabilityMeasure P] (a : CircleWord) (q b : ℝ)
    (s : ℝ≥0) (c : RadialCode) : Measure DiskPair :=
  (condDistrib id (hist s) P c).map (fresh a q b s c)

theorem hist_W_eqOn (s : ℝ≥0) (c : RadialCode) :
    EqOn (decodeRadial (stopRadialCode s c)).W (decodeRadial c).W (Iic s) := by
  intro r hr
  have h := congrFun (congrArg Prod.fst (past_of_stopRadialCode c s)) r
  have h' : (decodeRadial c).W (min s r) = (decodeRadial (stopRadialCode s c)).W r := h
  rw [min_eq_right (show r ≤ s from hr)] at h'
  exact h'.symm

theorem canonical_restart {q b C : ℝ} {a : CircleWord} (hq : 0 < q) (ha : a.legal)
    {L : CircleWord → Measure DiskPair} (hL : DiskKernels q b C L) (s : ℝ≥0)
    [IsProbabilityMeasure ((L a).map pack)] :
    ∀ᵐ c ∂((L a).map pack).map (hist s),
      restarted ((L a).map pack) a q b s c = L ((decodeRadial c).atCut a s) := by
  have hJ := N24_1.diskSurvival_of_diskKernels hq hL ha
  obtain ⟨hpack, hunpack, hhist, hunp, hae⟩ := run_data hq ha hJ
  obtain ⟨hrm, hrec, F, hF, hFr⟩ := hist_record a s
  have hleg := rest_law hq ha hJ s
  obtain ⟨-, -, M, -, hStops⟩ := hL.2 a ha.1
  have hRS : RecordStop (radial q (b/Real.sqrt q) a) Radial.past (fun _ => s) := by
    refine ⟨aemeasurable_const, fun t => ?_⟩
    exact ⟨{_r : Radial | s ≤ t}, @MeasurableSet.const _ (observed _) (s ≤ t),
      ae_of_all _ fun _ => Iff.rfl⟩
  have hG : Given ((L a).restrict {x | (s : ℝ≥0∞) < x.1.life}) (fun x => x.1.record a s)
      (fun x => (x.1.rest s, x.1.rechart (a.strength q) (chi q) b s x.2))
      (fun z => L z.2.2) := (hStops (fun _ => s) hRS).2.2
  have hself : (L a).restrict {x | (s : ℝ≥0∞) < x.1.life} = L a := by
    refine Measure.restrict_eq_self_of_ae_mem ?_
    filter_upwards [hJ.2.2.1] with x hx
    show (s : ℝ≥0∞) < x.1.life
    rw [hx]; exact ENNReal.coe_lt_top
  rw [hself, ← hunp] at hG
  set P := (L a).map pack with hP
  have h3 := given_pull' hunpack.aemeasurable hG
  have h4 : ((fun x : DiskPair => x.1.record a s) ∘ unpack) = recAt a s ∘ hist s :=
    funext fun x => (hrec x).symm
  rw [h4] at h3
  have hr : ∀ᵐ x ∂P, F (recAt a s (hist s x)) = hist s x := by
    filter_upwards [hae] with x hx
    rw [hrec x]
    exact hFr x hx.2
  have h5 := given_code (D := recAt a s) (K := fun z : RMk.Rec => L z.2.2) (hhist s) hrm hF hr h3
  set T : Run → DiskPair := fun x => fresh a q b s (hist s x) x with hT
  have hTx : ((fun x : DiskPair => (x.1.rest s, x.1.rechart (a.strength q) (chi q) b s x.2))
      ∘ unpack) = T := by
    funext x
    have hinv : (decodeRadial (hist s x)).inv s = (decodeRadial x.1).inv s :=
      N27_1.DiskCongr.radialInv_congr (hist_W_eqOn s x.1)
    show (_, _) = (_, _)
    simp only [unpack, Radial.rechart, hinv]
  rw [hTx] at h5
  have hTae : AEMeasurable T P := h5.2.1
  set T' := hTae.mk T with hT'
  have hT'm : Measurable T' := hTae.measurable_mk
  have hTT' : T =ᵐ[P] T' := hTae.ae_eq_mk
  have h7 := RMk.given_congr h5 (Filter.EventuallyEq.rfl) hTT'
  have h6 := N29_2.given_comp_output
    (N21_2.given_condDistrib (P := P) (H := hist s) (F := id)
      (hhist s).aemeasurable measurable_id.aemeasurable) hT'm
  have e1 := N29_2.given_comp_output h7 hpack
  have e2 := N29_2.given_comp_output h6 hpack
  obtain ⟨κ1, hκ1, hae1, hj1⟩ := N1_1.map_pair_eq_compProd e1
  obtain ⟨κ2, hκ2, hae2, hj2⟩ := N1_1.map_pair_eq_compProd e2
  have hk : κ1 =ᵐ[P.map (hist s)] κ2 := Kernel.ae_eq_of_compProd_eq (hj1.symm.trans hj2)
  have hfib : ∀ᵐ c ∂P.map (hist s), ∀ᵐ x ∂condDistrib id (hist s) P c,
      hist s x = c ∧ T x = T' x := by
    set N := toMeasurable P {x | ¬ T x = T' x} with hN
    have hN0 : P N = 0 := by
      rw [measure_toMeasurable]; exact ae_iff.1 hTT'
    have hNm : MeasurableSet N := measurableSet_toMeasurable _ _
    have hSm : MeasurableSet {p : RadialCode × Run | hist s p.2 = p.1 ∧ p.2 ∉ N} :=
      (measurableSet_eq_fun ((hhist s).comp measurable_snd) measurable_fst).inter
        (hNm.compl.preimage measurable_snd)
    have hgm : Measurable (fun x : Run => (hist s x, x)) := (hhist s).prodMk measurable_id
    have hS : ∀ᵐ p ∂P.map (fun x => (hist s x, x)), hist s p.2 = p.1 ∧ p.2 ∉ N := by
      refine (ae_map_iff hgm.aemeasurable hSm).2 ?_
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN0] with x hx using ⟨rfl, hx⟩
    have hstd : (P.map (hist s)) ⊗ₘ condDistrib id (hist s) P = P.map (fun x => (hist s x, x)) :=
      compProd_map_condDistrib (hhist s).aemeasurable measurable_id.aemeasurable
    rw [← hstd] at hS
    filter_upwards [Measure.ae_ae_of_ae_compProd hS] with c hc
    filter_upwards [hc] with x hx
    refine ⟨hx.1, ?_⟩
    by_contra h
    exact hx.2 (subset_toMeasurable P _ h)
  filter_upwards [hleg, hae1, hae2, hk, hfib] with c hc h1c h2c hkc hf
  have h1c' : κ1 c = (L ((decodeRadial c).atCut a s)).map pack := h1c
  have h2c' : κ2 c = ((condDistrib id (hist s) P c).map T').map pack := h2c
  have hcong : (condDistrib id (hist s) P c).map T' = restarted P a q b s c := by
    refine Measure.map_congr ?_
    filter_upwards [hf] with x hx
    rw [← hx.2]
    show fresh a q b s (hist s x) x = fresh a q b s c x
    rw [hx.1]
  have heq : (restarted P a q b s c).map pack = (L ((decodeRadial c).atCut a s)).map pack := by
    rw [← hcong, ← h2c', ← h1c', hkc]
  have hL' : ((L ((decodeRadial c).atCut a s)).map pack).map unpack
      = L ((decodeRadial c).atCut a s) :=
    (run_data hq hc.1 (N24_1.diskSurvival_of_diskKernels hq hL hc.1)).2.2.2.1
  have hfix : ∀ x : Run, unpack (pack (fresh a q b s c x)) = fresh a q b s c x := by
    intro x
    have hcont : Continuous ((decodeRadial x.1).rest s).W ∧
        ∀ i, Continuous (((decodeRadial x.1).rest s).V i) :=
      ⟨(decodeRadial_continuous x.1).1.comp (continuous_const.add continuous_id),
        fun i => ((decodeRadial_continuous x.1).2 i).comp (continuous_const.add continuous_id)⟩
    show (decodeRadial (encodeRadial ((decodeRadial x.1).rest s)), _) = _
    rw [decodeRadial_encode hcont]
    rfl
  have hR' : ((restarted P a q b s c).map pack).map unpack = restarted P a q b s c := by
    unfold restarted
    rw [Measure.map_map hpack (fresh_meas a q b s c),
      Measure.map_map hunpack (hpack.comp (fresh_meas a q b s c))]
    exact congrArg (fun f => Measure.map f (condDistrib id (hist s) P c)) (funext hfix)
  rw [← hR', heq, hL']

end IGBlueprint.Lib.N24_2
