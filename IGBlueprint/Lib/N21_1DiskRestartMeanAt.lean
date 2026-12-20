import IGBlueprint.Lib.N21_1DiskRestartRandomTest
import IGBlueprint.Lib.N21_1DiskRestartTailLimit

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair
open IGBlueprint.Lib.N2_2Ito IGBlueprint.Lib.N2_2Avg
open InteractingSLE.Sec2.Restart

/-- At a live cut, the stochastic tail of the actual pushed test equals
its continuation integral. Localizing by the test's initial Green
energy allows arbitrary path-dependent compact supports. -/
theorem ae_diskRestart_meanAt {Ω : Type} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ}
    {X : Ω → Radial} {B : ℝ≥0 → Ω → ℝ} {q b C : ℝ} (hq : 0<q) (a : CircleWord)
    (had : Adapted F (fun t ω => (X ω).past t))
    (hc : ∀ ω,Continuous (X ω).W ∧ ∀ i,Continuous ((X ω).V i))
    (hCert : MeasurableSet[F 0] {ω | radialValidityEvent a.data.length (X ω)})
    (hY : IsSqMart F P (stoppedProcess B (Radial.life ∘ X)) (clockA (Radial.life ∘ X)))
    (hτ : Measurable (Radial.life ∘ X)) (hYc : ∀ ω,Continuous (fun t => stoppedProcess B (Radial.life ∘ X) t ω))
    {T : Ω → ℝ≥0} (hT : IsStoppingTime F (fun ω => (T ω:WithTop ℝ≥0)))
    (hInt : ∀ ω φ,MemLp (diskIntegrand a.data.length X φ ω) 2 (volume.restrict (Ioi 0)))
    (hE : ∀ ω φ,∫ u in Ioi 0,diskIntegrand a.data.length X φ ω u^2 ≤ greenCov D φ φ)
    {S : Set Ω} (hS : MeasurableSet[F 0] S) (hSa : ∀ᵐ ω ∂P,ω∈S)
    (hGood : ∀ ω∈S,(T ω:ℝ≥0∞)<(X ω).life → radialValidityEvent a.data.length (X ω) ∧
      radialValidityEvent a.data.length ((X ω).rest (T ω)) ∧ (X ω).solves q (b/Real.sqrt q) a (B · ω))
    {R : Ω → DiskField} (hFixed : ∀ φ,TendstoInMeasure P
      (diskRestartTail a.data.length X (stoppedProcess B (Radial.life ∘ X)) T (fun _ => φ)) atTop (fun ω => R ω φ))
    (φ : DiskTest) {f : ℕ → Ω → ℝ} {L : Ω → ℝ} (hfm : ∀ n,Measurable (f n))
    (hf : ∀ n ω,ω∈S → (T ω:ℝ≥0∞)<(X ω).life → f n ω=diskPredRead ((X ω).atCut a (T ω)) q b Radial.life φ n (encodeRadial ((X ω).rest (T ω))))
    (hLim : TendstoInMeasure (P.restrict {ω | (T ω:ℝ≥0∞)<(X ω).life}) f atTop L) :
    ∃ ψ : Ω → DiskTest,(∀ z,Measurable[hT.measurableSpace] (fun ω => ψ ω z)) ∧
      (∀ ω,tsupport (ψ ω)⊆(X ω).dom (T ω) ∧
        (∀ h : DiskField,(X ω).rechart (a.strength q) (chi q) b (T ω) h φ=h (ψ ω)+against (diskRechartShift (X ω) a q b (T ω)) φ) ∧
        against ((X ω).survivorMean a q b C (T ω)) (ψ ω)+against (diskRechartShift (X ω) a q b (T ω)) φ=against (((X ω).atCut a (T ω)).harmonic q C) φ) ∧
      ∀ᵐ ω ∂P.restrict {ω | (T ω:ℝ≥0∞)<(X ω).life},R ω (ψ ω)=L ω := by
  obtain ⟨ψ,hψ,hRead⟩ := exists_diskRestart_randomTest hT had hc a q b C φ
  refine ⟨ψ,hψ,fun ω => ⟨(hRead ω).1,(hRead ω).2.1,(hRead ω).2.2.2.1⟩,?_⟩
  let E : Set Ω := {ω | (T ω:ℝ≥0∞)<(X ω).life}
  have hET : MeasurableSet[hT.measurableSpace] E := by
    have h := measurable_live_atStop hT had
    rwa [restartFiltration_zero] at h
  have hST : MeasurableSet[hT.measurableSpace] S := (hT.le_measurableSpace_of_const_le (i := 0) fun _ => bot_le) _ hS
  have hEn : Measurable[hT.measurableSpace] (fun ω => greenCov D (ψ ω) (ψ ω)) :=
    @measurable_diskTestEnergy Ω hT.measurableSpace ψ hψ
  let G (m : ℕ) := (E∩S)∩{ω | greenCov D (ψ ω) (ψ ω)≤ m}
  have hGm (m : ℕ) : MeasurableSet[hT.measurableSpace] (G m) := (hET.inter hST).inter (measurableSet_le hEn measurable_const)
  have hG (m : ℕ) : MeasurableSet (G m) := hT.measurableSpace_le _ (hGm m)
  let χ (m : ℕ) (ω : Ω) : DiskTest := if ω∈G m then ψ ω else 0
  have hχ (m : ℕ) (z : ℂ) : Measurable[hT.measurableSpace] (fun ω => χ m ω z) := by
    have he : (fun ω => χ m ω z)=(G m).indicator (fun ω => ψ ω z) := by
      funext ω;by_cases hw : ω∈G m <;> simp [χ,hw]
    rw [he];exact (hψ z).indicator (hGm m)
  have hzero : greenCov D (0:DiskTest) (0:DiskTest)=0 := by
    simpa using disk_greenCov_smul_left RadGen.isOpen_D subset_rfl 0 (0:DiskTest) (0:DiskTest)
  have hK (m : ℕ) (ω : Ω) : greenCov D (χ m ω) (χ m ω) ≤ m := by
    by_cases hw : ω∈G m
    · rw [show χ m ω=ψ ω from if_pos hw];exact hw.2
    · rw [show χ m ω=0 from if_neg hw,hzero];positivity
  have hLim' (m : ℕ) : TendstoInMeasure P (diskRestartTail a.data.length X (stoppedProcess B (Radial.life ∘ X)) T (χ m)) atTop ((G m).indicator L) :=
    diskRestart_tail_limit hq a had hc hCert hY hτ hYc hT hInt hE (hχ m) (hK m) (hG m)
      (fun ω hw => if_neg hw) (fun ω hw => hw.1.1)
      (fun ω hw => ⟨(hGood ω hw.1.2 hw.1.1).1,(hGood ω hw.1.2 hw.1.1).2.1,(hGood ω hw.1.2 hw.1.1).2.2,
        fun t => by rw [show χ m ω=ψ ω from if_pos hw];exact (hRead ω).2.2.1 t⟩)
      hfm (fun n ω hw => hf n ω hw.1.2 hw.1.1) hLim
  have hAll (m : ℕ) : (G m).indicator L=ᵐ[P] fun ω => R ω (χ m ω) := by
    obtain ⟨d,A,hA,hAK,hApprox⟩ := @exists_diskTest_boundedApprox Ω hT.measurableSpace (χ m) (hχ m) m (by positivity) (hK m)
    letI : MeasurableSingletonClass (Option (ℕ×ℕ)) := ⟨fun x => by
      cases x with
      | none => exact MeasurableSpace.measurableSet_generateFrom (Or.inl rfl)
      | some x =>
        apply MeasurableSpace.measurableSet_generateFrom
        exact Or.inr ⟨{x},measurableSet_singleton x,by simp⟩⟩
    exact ae_diskRestartTail_mean had hc a hCert hY hτ hYc hT hInt hE (hχ m) (K := (m:ℝ)+1) (by positivity)
      (fun ω => (hK m ω).trans (by linarith)) d A hA hAK hApprox (hLim' m) hFixed
  have hAll' := ae_all_iff.2 hAll
  filter_upwards [ae_restrict_of_ae hAll',ae_restrict_of_ae hSa,ae_restrict_mem (hT.measurableSpace_le _ hET)] with ω hw hSω hEω
  obtain ⟨m,hm⟩ := exists_nat_ge (greenCov D (ψ ω) (ψ ω))
  have hm' : ω∈G m := ⟨⟨hEω,hSω⟩,hm⟩
  have he := hw m
  rw [indicator_of_mem hm',show χ m ω=ψ ω from if_pos hm'] at he
  exact he.symm

end IGBlueprint.Lib.N21_1Pair
