import IGBlueprint.Lib.N21_2AssemblyStep
import IGBlueprint.Lib.N21_2PlaneCutStop
import IGBlueprint.Lib.N21_2GivenExhaust
import IGBlueprint.Marks

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N21_2
open IGBlueprint IGBlueprint.Lib N21_1Pair N21_3 RMk LQGMetric

abbrev EntranceSample := EntranceSequence×PlaneField

def entranceJoin (p : Seed) (x : EntranceSample) : PlanePair p :=
  ((sequenceCut 0 x.1).1,reduceField p.r x.2)

theorem measurable_entranceJoin (p : Seed) : Measurable (entranceJoin p) :=
  (measurable_fst.comp ((measurable_sequenceCut 0).comp measurable_fst)).prodMk
    ((show Measurable (reduceField (U:=⊤) p.r) from fun _ h=>h).comp measurable_snd)

theorem measurable_diskReduction (p : Seed) : Measurable (fun x : DiskPair=>(x.1,reduceField p.r (restrictField punctured x.2))) :=
  measurable_fst.prodMk ((show Measurable (reduceField (U:=punctured) p.r) from fun _ h=>h).comp
    ((N2_3R.measurable_restrictField (U:=dWin) (V:=punctured) (by
      change points punctured⊆points dWin
      rw [points_punctured_disk,points_diskWin]
      exact fun _ h=>h.1)).comp measurable_snd))

/-- The entire assembled field has the prescribed punctured reciprocal
restart at every completed plane record stop, on the assembly space. -/
theorem assembly_restart_on (p : Seed) (hp : p.good)
    {L : CircleWord→Measure DiskPair} (hL : DiskKernels p.q p.b p.C L)
    (hRat : ∀ a : CircleWord,a.ordered→¬a.killed→
      ∃ M : Radial×ℝ≥0→DiskField,Measurable M ∧
      (∀ᵐ r∂radial p.q (p.b/Real.sqrt p.q) a,r.sealedMeans a p.q p.b p.C (fun t=>M (r,t)) ∧
        ∀ φ : DiskTest,ContinuousOn (fun t=>M (r,t) φ) {t : ℝ≥0 | (t:ℝ≥0∞)<r.life}) ∧
      ∀ τ : Radial→ℝ≥0,RationalRecordStop (radial p.q (p.b/Real.sqrt p.q) a) τ→
        let ν := (L a).restrict {x | (τ x.1:ℝ≥0∞)<x.1.life}
        GreenGiven ν (readSigma ν (fun x : DiskPair=>x.1.record a (τ x.1))) Prod.snd (fun x=>M (x.1,τ x.1)) (fun x=>x.1.residual (τ x.1)) ∧
        Given ν (fun x : DiskPair=>x.1.record a (τ x.1)) (fun x=>(x.1.rest (τ x.1),x.1.rechart (a.strength p.q) (chi p.q) p.b (τ x.1) x.2)) (fun z=>L z.2.2))
    {Q : Measure EntranceSample} [IsProbabilityMeasure Q]
    (hQ : ∀ n,(Q.map (sequenceCut n ∘ Prod.fst)).map Prod.fst=p.rayLaw)
    (hG : ∀ n,Given (Q.map (sequenceCut n ∘ Prod.fst)) (fun x=>x.1.record p.ρ (-(n:ℝ)))
      (fun x=>(x.1.inward (-(n:ℝ)),x.2)) (fun z=>L z.2.2))
    (hTrans : ∀ᵐ x∂Q,∀ n,(x.1 (n+1)).1=(x.1 n).1 ∧
        (x.1 n).2=shift (((sequenceCut n x.1).1.inward (-((n+1:ℕ):ℝ))).rechart p.a p.σ p.b 1 (x.1 (n+1)).2)
          (normalHeight p (((sequenceCut n x.1).1.inward (-((n+1:ℕ):ℝ))).W 1)))
    (hField : ∀ᵐ x∂Q,∀ n,restrictField (entranceWindow n) x.2=sequenceField p n x.1)
    {τ : PlaneRay→ℝ} (hτ : RecordStop p.rayLaw PlaneRay.past τ) :
    Given Q (fun x=>(entranceJoin p x).1.record p.ρ (τ (entranceJoin p x).1))
      (fun x=>((entranceJoin p x).1.inward (τ (entranceJoin p x).1),
        (entranceJoin p x).1.rechart p (τ (entranceJoin p x).1) (entranceJoin p x).2))
      (fun z=>(L z.2.2).map (fun x : DiskPair=>(x.1,reduceField p.r (restrictField punctured x.2)))) := by
  let e (x : EntranceSample) := (entranceJoin p x).1
  let f (x : EntranceSample) := (entranceJoin p x).2
  let H (x : EntranceSample) := (e x).record p.ρ (τ (e x))
  let G (x : EntranceSample) := ((e x).inward (τ (e x)),(e x).rechart p (τ (e x)) (f x))
  have hPL := rayLaw_planeLaw p hp
  have hGen (n : ℕ) : ∀ᵐ x∂Q,(sequenceCut n x.1).1.generated := by
    let U := sequenceCut n ∘ (Prod.fst : EntranceSample→EntranceSequence)
    have hUm : Measurable U := (measurable_sequenceCut n).comp measurable_fst
    have hh : ∀ᵐ y∂Q.map U,y.1.generated := ae_of_ae_map measurable_fst.aemeasurable ((hQ n).symm ▸ hPL.2.1.mono fun _ h=>h.1)
    exact ae_of_ae_map hUm.aemeasurable hh
  have heEq : ∀ᵐ x∂Q,∀ n,(sequenceCut n x.1).1=e x := by
    filter_upwards [hTrans] with x hx
    intro n
    induction n with
    | zero => rfl
    | succ n ih => exact (congrArg decodePlane (hx n).1).trans ih
  obtain ⟨K,hK,hKL⟩ := exists_diskKernel_markov p hL
  letI := hK
  let KR : Kernel CutRec _ := (K.comap (fun z : CutRec=>z.2.2) measurable_snd.snd).map (fun x : DiskPair=>(x.1,reduceField p.r (restrictField punctured x.2)))
  haveI : IsMarkovKernel KR := Kernel.IsMarkovKernel.map _ (measurable_diskReduction p)
  let E (n : ℕ) : Set EntranceSample := {x | -(n:ℝ) < τ (e x)}
  have hE : Monotone E := by
    intro n m hnm x hx
    exact lt_of_le_of_lt (neg_le_neg (by exact_mod_cast hnm : (n:ℝ) ≤ m)) hx
  have hU : ⋃ n,E n=univ := by
    ext x
    simp only [mem_iUnion,mem_univ,iff_true]
    obtain ⟨n,hn⟩ := exists_nat_gt (-τ (e x))
    exact ⟨n,by change -(n:ℝ) < τ (e x);linarith⟩
  have hGiv (n : ℕ) : Given (Q.restrict (E n)) H G KR := by
    let U := sequenceCut n ∘ (Prod.fst : EntranceSample→EntranceSequence)
    have hUm : Measurable U := (measurable_sequenceCut n).comp measurable_fst
    letI : IsProbabilityMeasure (Q.map U) := (Measure.isProbabilityMeasure_map_iff hUm.aemeasurable).2 inferInstance
    let s : ℝ := -(n:ℝ)
    obtain ⟨B,hBm,hB,hStop⟩ := exists_plane_cut_stop p hp s hL hRat (hQ n) (hG n) hτ
    let t (x : PlaneRay×DiskField) := s+(τ x.1-s).toNNReal
    have hOrd : ∀ᵐ z∂(Q.map U).map (fun x=>x.1.record p.ρ (t x)),z.2.2.ordered := by
      apply (ae_map_iff hStop.1 (measurable_snd.snd measurableSet_circleOrdered)).2
      have hh := ae_of_ae_map measurable_fst.aemeasurable ((hQ n).symm ▸ hPL.2.1)
      exact hh.mono fun x hx=>initial_ordered ((hx.1 (t x)).2.2.2 (t x) le_rfl).1 p.ρ
    have hRec := given_recode hStop (R:=id) (S:=fun z : CutRec×DiskPair=>(z.2.1,reduceField p.r (restrictField punctured z.2.2))) measurable_id
      ((measurable_diskReduction p).comp measurable_snd) KR (by
        filter_upwards [hOrd] with z hz
        change (L z.2.2).map (fun x : DiskPair=>(x.1,reduceField p.r (restrictField punctured x.2)))=KR z
        rw [Kernel.map_apply _ (measurable_diskReduction p),Kernel.comap_apply, hKL _ hz])
    have hGiven := given_pullback hUm.aemeasurable KR hRec
    let H' (x : EntranceSample) := (e x).record p.ρ (s+(τ (e x)-s).toNNReal)
    let G' (x : EntranceSample) := ((e x).inward (s+(τ (e x)-s).toNNReal),(e x).rechart p (s+(τ (e x)-s).toNNReal) (f x))
    have hB' := ae_of_ae_map hUm.aemeasurable hB
    have hEq : ∀ᵐ x∂Q,reduceField p.r (restrictField (physicalExterior (e x) s) x.2)=
      reduceField p.r (pullAdd (physicalExterior (e x) s) ((e x).jCoord s) ((e x).chartTerm p s) (x.1 n).2) := by
      filter_upwards [ae_all_iff.2 hGen,hTrans,hField,heEq] with x hg ht hf he
      have h := assembly_exterior_eq p hp x.1 x.2 hg ht hf n
      change reduceField p.r (restrictField (physicalExterior (sequenceCut n x.1).1 s) x.2)=
        reduceField p.r (pullAdd (physicalExterior (sequenceCut n x.1).1 s) ((sequenceCut n x.1).1.jCoord s) ((sequenceCut n x.1).1.chartTerm p s) (x.1 n).2) at h
      rwa [he n] at h
    have hGiven' : Given Q H' G' KR := by
      apply RMk.given_congr hGiven
      · filter_upwards [heEq] with x hx
        change (sequenceCut n x.1).1.record p.ρ (s+(τ (sequenceCut n x.1).1-s).toNNReal)=_
        rw [hx n]
      · filter_upwards [hB',heEq,hEq,hGen n] with x hb he hExt hg
        have he' : (e x).generated := (he n) ▸ hg
        change ((sequenceCut n x.1).1.inward (s+(τ (sequenceCut n x.1).1-s).toNNReal),reduceField p.r (restrictField punctured (B (U x))))=_
        change B (U x)=shift (((sequenceCut n x.1).1.inward s).rechart p.a p.σ p.b (τ (sequenceCut n x.1).1-s).toNNReal (x.1 n).2)
          (normalHeight p (((sequenceCut n x.1).1.inward s).W (τ (sequenceCut n x.1).1-s).toNNReal)) at hb
        rw [hb,he n]
        exact Prod.ext rfl (assembly_rechart_step p hp he' s (τ (e x)-s).toNNReal x.2 (x.1 n).2 hExt).symm
    have hE' : E n=H' ⁻¹' {z : CutRec | s < z.1} := by
      ext x
      change s < τ (e x) ↔ s < s+((τ (e x)-s).toNNReal:ℝ)
      rw [Real.coe_toNNReal']
      simp only [lt_add_iff_pos_right,lt_max_iff,lt_irrefl,or_false]
      constructor <;> intro h <;> linarith
    have hh := given_restrict_record hGiven' (A₀:={z : CutRec | s < z.1}) (measurableSet_lt measurable_const measurable_fst)
    rw [← hE'] at hh
    have hm : NullMeasurableSet (E n) Q := hE' ▸ hGiven'.1.nullMeasurableSet_preimage (measurableSet_lt measurable_const measurable_fst)
    have hT : ∀ᵐ x∂Q.restrict (E n),s+((τ (e x)-s).toNNReal:ℝ)=τ (e x) := by
      filter_upwards [ae_restrict_mem₀ hm] with x hx
      change s < τ (e x) at hx
      rw [Real.coe_toNNReal _ (sub_nonneg.2 hx.le)]
      ring
    exact RMk.given_congr hh (hT.mono fun x hx=>by dsimp only [H',H];rw [hx]) (hT.mono fun x hx=>by dsimp only [G',G];rw [hx])
  have hGiven := given_exhaust hE hU hGiv
  have hOrd : ∀ᵐ z∂Q.map H,z.2.2.ordered := by
    apply (ae_map_iff hGiven.1 (measurable_snd.snd measurableSet_circleOrdered)).2
    filter_upwards [hGen 0] with x hx
    exact initial_ordered ((hx (τ (e x))).2.2.2 (τ (e x)) le_rfl).1 p.ρ
  apply N20_0.given_kernel_congr hGiven
  filter_upwards [hOrd] with z hz
  change KR z=(L z.2.2).map (fun x : DiskPair=>(x.1,reduceField p.r (restrictField punctured x.2)))
  rw [Kernel.map_apply _ (measurable_diskReduction p),Kernel.comap_apply,hKL _ hz]

end IGBlueprint.Lib.N21_2
