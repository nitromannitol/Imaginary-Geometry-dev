import IGBlueprint.Lib.N21_2AssemblyWindowLaw
import IGBlueprint.Lib.N24_3StrictCutPhysicalField
import IGBlueprint.Lib.N21_2CutPhysicalField
import IGBlueprint.Lib.N21_2GivenCondDistrib
import IGBlueprint.Lib.N21_2StopLiftRead

set_option autoImplicit false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N24_3
open IGBlueprint.Lib.N21_2
open IGBlueprint IGBlueprint.Lib N21_1Pair N21_3 RMk LQGMetric

theorem strict_assembly_window_gaussian (p : Seed) (hp : p.good)
    {L : CircleWord→Measure DiskPair} (hL : DiskKernels p.q p.b p.C L)
    {A : ((ℝ×ℝ)×Radial)×ℝ≥0→DiskField} (hA : Measurable A)
    (hStop : ∀ {w v : ℝ},w-v∈Icc 0 (2*π) →
        ∀ τ : Radial→ℝ≥0,StrictRadialRecordStop (radial p.q (p.b/Real.sqrt p.q) (CircleWord.reciprocal w v p.ρ)) τ →
        let a := CircleWord.reciprocal w v p.ρ
        GreenGiven (L a) (readSigma (L a) (fun x : DiskPair=>x.1.record a (τ x.1))) Prod.snd
          (fun x=>A (((w,v),x.1),τ x.1)) (fun x=>x.1.residual (τ x.1)))
    {E : Set ((ℝ×ℝ)×Radial)} (hE : MeasurableSet E)
    (hAE : ∀ {w v : ℝ},w-v∈Icc 0 (2*π) →
        ∀ᵐ r∂radial p.q (p.b/Real.sqrt p.q) (CircleWord.reciprocal w v p.ρ),((w,v),r)∈E)
    (hSound : ∀ (u : ℝ×ℝ) (r : Radial), (u,r)∈E → r.valid → r.life=⊤ →
        Continuous r.W ∧ (∀ i,Continuous (r.V i)) →
        r.sealedMeans (CircleWord.reciprocal u.1 u.2 p.ρ) p.q p.b p.C (fun t=>A ((u,r),t)) ∧
        ∀ φ : DiskTest,Continuous (fun t=>A ((u,r),t) φ))
    {Q : Measure EntranceSample} [IsProbabilityMeasure Q]
    (hQ : ∀ n,(Q.map (sequenceCut n ∘ Prod.fst)).map Prod.fst=p.rayLaw)
    (hG : ∀ n,Given (Q.map (sequenceCut n ∘ Prod.fst)) (fun x=>x.1.record p.ρ (-(n:ℝ)))
      (fun x=>(x.1.inward (-(n:ℝ)),x.2)) (fun z=>L z.2.2))
    (hTrans : ∀ᵐ x∂Q,∀ n,(x.1 (n+1)).1=(x.1 n).1 ∧
        (x.1 n).2=shift (((sequenceCut n x.1).1.inward (-((n+1:ℕ):ℝ))).rechart p.a p.σ p.b 1 (x.1 (n+1)).2)
          (normalHeight p (((sequenceCut n x.1).1.inward (-((n+1:ℕ):ℝ))).W 1)))
    (hField : ∀ᵐ x∂Q,∀ n,restrictField (entranceWindow n) x.2=sequenceField p n x.1)
    {τ : PlaneRay→ℝ} (hτ : StrictPlaneRecordStop p.rayLaw PlaneRay.past τ)
    (hHm : AEMeasurable (fun x : EntranceSample=>(entranceJoin p x).1.record p.ρ (τ (entranceJoin p x).1)) Q) :
    let e := fun x : EntranceSample=>(entranceJoin p x).1
    let t := τ ∘ e
    let H := fun x : EntranceSample=>(e x).record p.ρ (t x)
    let F := selectedStopLift p t
    let K := condDistrib F H Q
    (∀ᵐ x∂Q,reduceField p.r (F x)=reduceField p.r x.2) ∧
    (∀ᵐ x∂Q,∀ n : ℕ,∃ M : Fld (entranceWindow n),
      (∀ φ : Test (entranceWindow n),(K (H x)).map (fun g=>g (asTest ⊤ φ))=
        gaussianReal (M φ) (greenCov ((e x).outside (t x)) (asTest ⊤ φ) (asTest ⊤ φ)).toNNReal) ∧
      ∀ k : ℤ,(e x).U (t x)-fracTurn ((e x).U (t x))=2*π*(k:ℝ) →
        Represents M ((e x).outside (t x)) (fun z=>(e x).mean p (t x) z+(-k:ℤ)*p.r)) := by
  intro e t H F K
  have hPL := rayLaw_planeLaw p hp
  have hGen (n : ℕ) : ∀ᵐ x∂Q,(sequenceCut n x.1).1.generated := by
    let U := sequenceCut n ∘ (Prod.fst : EntranceSample→EntranceSequence)
    have hUm : Measurable U := (measurable_sequenceCut n).comp measurable_fst
    exact ae_of_ae_map hUm.aemeasurable (ae_of_ae_map measurable_fst.aemeasurable ((hQ n).symm ▸ hPL.2.1.mono fun _ h=>h.1))
  have heEq : ∀ᵐ x∂Q,∀ n,(sequenceCut n x.1).1=e x := by
    filter_upwards [hTrans] with x hx
    intro n
    induction n with
    | zero => rfl
    | succ n ih => exact (congrArg decodePlane (hx n).1).trans ih
  have ht : AEMeasurable t Q := by
    let U := sequenceCut 0 ∘ (Prod.fst : EntranceSample→EntranceSequence)
    have hUm : Measurable U := (measurable_sequenceCut 0).comp measurable_fst
    have h : AEMeasurable τ ((Q.map U).map Prod.fst) := (hQ 0).symm ▸ hτ.1
    exact (h.comp_measurable measurable_fst).comp_measurable hUm
  have hFm : AEMeasurable F Q := aemeasurable_selectedStopLift p hp hQ ht
  have hAbs : ∀ᵐ x∂Q,∀ n,reduceField p.r (cutAbsoluteLift p n x)=reduceField p.r x.2 ∧
      restrictField (physicalExterior (sequenceCut n x.1).1 (-(n:ℝ))) (cutAbsoluteLift p n x)=
        physicalAt p (-(n:ℝ)) (physicalExterior (sequenceCut n x.1).1 (-(n:ℝ))) (sequenceCut n x.1) := by
    filter_upwards [ae_all_iff.2 hGen,hTrans,hField] with x hg ht hf n
    exact cutAbsoluteLift_restrict p hp n x (hg n) (assembly_exterior_eq p hp x.1 x.2 hg ht hf n)
  constructor
  · filter_upwards [hAbs] with x hx
    let n := ⌈-(t x)⌉₊
    let w := ((sequenceCut n x.1).1.inward (-(n:ℝ))).W (t x+n).toNNReal
    obtain ⟨j,hj⟩ := normalTurn_int w
    have hc : normalHeight p w=((-j:ℤ):ℝ)*p.r := by
      rw [normalHeight,hj];push_cast
      field_simp
    change reduceField p.r (shift (cutAbsoluteLift p n x) (normalHeight p w))=reduceField p.r x.2
    rw [← (hx n).1,hc]
    exact (Quot.sound ⟨-j,rfl⟩).symm
  have hKgiven : Given Q H F K := given_condDistrib hHm hFm
  apply ae_all_iff.2
  intro n
  let V := entranceWindow n
  let K' := K.map (restrictField V)
  haveI : IsMarkovKernel K' := Kernel.IsMarkovKernel.map _ (N2_3R.measurable_restrictField le_top)
  have hK' : Given Q H (restrictField V ∘ F) K' := by
    apply given_recode hKgiven (R:=id) (S:=fun z : CutRec×PlaneField=>restrictField V z.2) measurable_id
      ((N2_3R.measurable_restrictField le_top).comp measurable_snd) K'
    exact ae_of_all _ fun z=>(Kernel.map_apply K (N2_3R.measurable_restrictField le_top) z).symm
  let D (m : ℕ) : Set EntranceSample := {x|-((m+n+1:ℕ):ℝ)<t x}
  have hD (m : ℕ) : D m=H ⁻¹' {z : CutRec|-((m+n+1:ℕ):ℝ)<z.1} := rfl
  have hDm (m : ℕ) : NullMeasurableSet (D m) Q := hD m ▸ hHm.nullMeasurableSet_preimage (measurableSet_lt measurable_const measurable_fst)
  have hAll (m : ℕ) : ∀ᵐ x∂Q.restrict (D m),∃ M : Fld V,
      (∀ φ : Test V,(K (H x)).map (fun g=>g (asTest ⊤ φ))=
        gaussianReal (M φ) (greenCov ((e x).outside (t x)) (asTest ⊤ φ) (asTest ⊤ φ)).toNNReal) ∧
      ∀ k : ℤ,(e x).U (t x)-fracTurn ((e x).U (t x))=2*π*(k:ℝ) →
        Represents M ((e x).outside (t x)) (fun z=>(e x).mean p (t x) z+(-k:ℤ)*p.r) := by
    let j := m+n+1
    let s : ℝ := -(j:ℝ)
    let U := sequenceCut j ∘ (Prod.fst : EntranceSample→EntranceSequence)
    have hUm : Measurable U := (measurable_sequenceCut j).comp measurable_fst
    haveI : IsProbabilityMeasure (Q.map U) := (Measure.isProbabilityMeasure_map_iff hUm.aemeasurable).2 inferInstance
    have hV (a : PlaneRay) (ha : a.generated) : points V⊆a.exterior (s+1) := by
      apply (entranceWindow_subset_exterior ha n).trans
      exact plane_exterior_antitone a (by dsimp [s,j];push_cast;linarith [show 0≤(m:ℝ) from Nat.cast_nonneg _])
    obtain ⟨B,hB,hGiven,hLaw⟩ := exists_plane_strict_cut_physical_field p hp s hL hA hStop hE hAE hSound (hQ j) (hG j) hτ V hV
    letI := hB
    have hG' := given_pullback hUm.aemeasurable B hGiven
    let H' (x : EntranceSample) := (e x).record p.ρ (s+(τ (e x)-s).toNNReal)
    let G' (x : EntranceSample) := stoppedPhysical p s V τ (e x,(x.1 j).2)
    have hG'' : Given Q H' G' B := by
      apply RMk.given_congr hG'
      · filter_upwards [heEq] with x hx
        change (sequenceCut j x.1).1.record p.ρ (s+(τ (sequenceCut j x.1).1-s).toNNReal)=_
        rw [hx j]
      · filter_upwards [heEq] with x hx
        change stoppedPhysical p s V τ (sequenceCut j x.1)=_
        change stoppedPhysical p s V τ ((sequenceCut j x.1).1,(x.1 j).2)=_
        rw [hx j]
    have hD' : D m=H' ⁻¹' {z : CutRec|s<z.1} := by
      ext x
      change s<t x ↔ s<s+((t x-s).toNNReal:ℝ)
      rw [Real.coe_toNNReal']
      simp only [lt_add_iff_pos_right,lt_max_iff,lt_irrefl,or_false]
      constructor <;> intro h <;> linarith
    have hT : ∀ᵐ x∂Q.restrict (D m),s+((t x-s).toNNReal:ℝ)=t x := by
      filter_upwards [ae_restrict_mem₀ (hDm m)] with x hx
      change s<t x at hx
      rw [Real.coe_toNNReal _ (sub_nonneg.2 hx.le)]
      ring
    have hF' : G'=ᵐ[Q.restrict (D m)] restrictField V ∘ F := by
      filter_upwards [ae_restrict_of_ae hAbs,ae_restrict_of_ae hTrans,ae_restrict_of_ae heEq,
        ae_restrict_of_ae (ae_all_iff.2 hGen),ae_restrict_mem₀ (hDm m)] with x hx ht he hg hd
      have hV' : points V⊆(sequenceCut j x.1).1.exterior s :=
        (hV _ (hg j)).trans (plane_exterior_antitone _ (by linarith))
      have hExt : V≤physicalExterior (sequenceCut j x.1).1 s := by
        change points V⊆points (physicalExterior (sequenceCut j x.1).1 s)
        rw [points_physicalExterior (hg j)]
        exact hV'
      have hRestr := congrArg (restrictField V) (hx j).2
      rw [restrictField_trans hExt le_top,physicalAt_restrict hExt (hg j) (by rw [points_physicalExterior (hg j)])] at hRestr
      change s<t x at hd
      change stoppedPhysical p s V τ (e x,(x.1 j).2)=restrictField V (selectedStopLift p t x)
      rw [selectedStopLift_eq p hp t x j hd.le hg ht,stopAbsoluteLift,restrict_shift le_top,hRestr]
      unfold stoppedPhysical
      change shift (physicalAt p s V (e x,(x.1 j).2)) (normalHeight p (((e x).inward s).W (τ (e x)-s).toNNReal)) =
        shift (physicalAt p s V ((sequenceCut j x.1).1,(x.1 j).2)) (normalHeight p (((sequenceCut j x.1).1.inward s).W (t x+j).toNNReal))
      rw [he j,show τ (e x)-s=t x+(j:ℝ) by change τ (e x)-(-(j:ℝ))=τ (e x)+(j:ℝ);ring]
    have hGB : Given (Q.restrict (D m)) H (restrictField V ∘ F) B := by
      have hh := given_restrict_record hG'' (A₀:={z : CutRec|s<z.1}) (measurableSet_lt measurable_const measurable_fst)
      rw [← hD'] at hh
      exact RMk.given_congr hh (hT.mono fun x hx=>by dsimp only [H',H,t,Function.comp_apply] at *;rw [hx]) hF'
    have hGK : Given (Q.restrict (D m)) H (restrictField V ∘ F) K' := by
      have hh := given_restrict_record hK' (A₀:={z : CutRec|s<z.1}) (measurableSet_lt measurable_const measurable_fst)
      rwa [← hD m] at hh
    have hKe := given_kernel_unique hGK hGB
    have hQa := ae_of_ae_map hUm.aemeasurable hLaw
    filter_upwards [ae_restrict_of_ae hQa,ae_restrict_of_ae heEq,hT,hKe] with x hx he ht hKx
    change (∀ φ : Test V,(B ((sequenceCut j x.1).1.record p.ρ (s+(τ (sequenceCut j x.1).1-s).toNNReal))).map (fun g=>g φ)=
      gaussianReal (stoppedPhysicalMean p s V τ A (sequenceCut j x.1).1 φ)
        (greenCov ((sequenceCut j x.1).1.outside (s+(τ (sequenceCut j x.1).1-s).toNNReal)) (asTest ⊤ φ) (asTest ⊤ φ)).toNNReal) ∧
      (∀ k : ℤ,(sequenceCut j x.1).1.U (s+(τ (sequenceCut j x.1).1-s).toNNReal)-fracTurn ((sequenceCut j x.1).1.U (s+(τ (sequenceCut j x.1).1-s).toNNReal))=2*π*(k:ℝ) →
        Represents (stoppedPhysicalMean p s V τ A (sequenceCut j x.1).1) ((sequenceCut j x.1).1.outside (s+(τ (sequenceCut j x.1).1-s).toNNReal))
          (fun z=>(sequenceCut j x.1).1.mean p (s+(τ (sequenceCut j x.1).1-s).toNNReal) z+(-k:ℤ)*p.r)) at hx
    rw [he j,show s+((τ (e x)-s).toNNReal:ℝ)=t x from ht] at hx
    refine ⟨stoppedPhysicalMean p s V τ A (e x),fun φ=>?_,hx.2⟩
    have h := hx.1 φ
    rw [← hKx,Kernel.map_apply _ (N2_3R.measurable_restrictField le_top)] at h
    rw [Measure.map_map (measurable_distOn_apply φ) (N2_3R.measurable_restrictField le_top)] at h
    rw [show ((fun g : Fld V=>g φ) ∘ restrictField V)=(fun g : PlaneField=>g (asTest ⊤ φ)) from funext (fun g=>N2_3R.restrictField_apply le_top g φ)] at h
    exact h
  have hU : ⋃ m,D m=univ := by
    ext x
    simp only [mem_iUnion,mem_univ,iff_true]
    obtain ⟨m,hm⟩ := exists_nat_gt (-t x)
    exact ⟨m,by change -((m+n+1:ℕ):ℝ)<t x;push_cast;linarith [show 0≤(n:ℝ) from Nat.cast_nonneg n]⟩
  rw [← Measure.restrict_univ (μ:=Q),← hU,ae_restrict_iUnion_iff]
  exact hAll

end IGBlueprint.Lib.N24_3
