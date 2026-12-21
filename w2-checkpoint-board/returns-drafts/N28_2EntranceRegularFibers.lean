import IGBlueprint.Lib.N28_2VariableRecordLaw
import IGBlueprint.Lib.N29_1InteriorEvent
import IGBlueprint.Lib.N29_1EntranceRestart
import IGBlueprint.Lib.N21_2AeDescendPred
import IGBlueprint.Lib.N21_2GoodCode
import IGBlueprint.Lib.N23_1AccessAtCut

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N28_2
open IGBlueprint N20_0 N21_2 N21_1Pair N29_1

/-- The original generated plane ray supplies continuous inward records
at every capacity, and the original starting driver is exactly the
actual tip at time zero. -/
theorem inward_record_regular {e : PlaneRay} (he : e.generated) (hX : Continuous e.X) (s : ℝ) :
    let r := e.inward s
    (Continuous r.W ∧ ∀ i,Continuous (r.V i)) ∧ r.valid ∧ r.life=⊤ ∧
      Continuous r.W ∧ r.tip 0=cis (e.w s) := by
  intro r
  obtain ⟨hW,hv,hl⟩ := inward_good_at he s
  have hV (i : ℕ) : Continuous (r.V i) := by
    by_cases hi : i=0
    · subst i
      exact hW.sub (hX.comp (continuous_const.add NNReal.continuous_coe))
    · simp [r,PlaneRay.inward,hi]
  have htip : r.tip 0=cis (e.w s) := by
    rw [Radial.tip,N23_1.radialTip_at_zero (hv.2 0 (hl.symm ▸ ENNReal.coe_lt_top))]
    congr 1
    simp [r,PlaneRay.inward]
  exact ⟨⟨hW,hV⟩,hv,hl,hW,htip⟩

/-- An arbitrary actual inward regularity predicate descends through
the continuous plane code and the radial code. The latter is chosen
at the original stopped record, with no assumptions on an ambient
uncountable-coordinate measurable space. -/
theorem stopped_radial_code_regular {p : Seed} (hp : p.good) {τ : PlaneRay→ℝ}
    (hτ : AEMeasurable τ p.rayLaw) :
    let C := fun e : PlaneRay=>(e.w (τ e),encodeRadial (e.inward (τ e)))
    ∀ᵐ y∂p.rayLaw.map C,let r := decodeRadial y.2
      r.valid ∧ r.life=⊤ ∧ Continuous r.W ∧ r.tip 0=cis y.1 := by
  intro C
  let μ := p.rayLaw.map encodePlane
  haveI : IsProbabilityMeasure p.rayLaw := (N24_5.planeLaw_rayLaw hp).1
  haveI : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff measurable_encodePlane.aemeasurable).2 inferInstance
  have hμ : μ.map decodePlane=p.rayLaw := rayLaw_decode_encode p hp
  let s := hτ.mk τ ∘ decodePlane
  have hs : Measurable s := hτ.measurable_mk.comp measurable_decodePlane
  let f := fun c : PlaneCode=>((decodePlane c).w (s c),encodeRadial ((decodePlane c).inward (s c)))
  have hf : Measurable f := by
    have hrec := measurable_record_of_cont measurable_decodePlane decodePlane_cont hs p.ρ
    exact (RMk.measurable_cw.comp hrec.snd.snd).prodMk (measurable_encodeRadial.comp
      (measurable_inward_of_cont measurable_decodePlane decodePlane_cont hs))
  have hgood : ∀ᵐ c∂μ,(decodePlane c).generated ∧ Continuous (decodePlane c).X :=
    ae_of_ae_map measurable_decodePlane.aemeasurable (hμ.symm ▸ ((N24_5.planeLaw_rayLaw hp).2.1.mono
      fun e he=>⟨he.1,he.2.1⟩))
  have hP : ∀ᵐ c∂μ,let r := decodeRadial (f c).2
      r.valid ∧ r.life=⊤ ∧ Continuous r.W ∧ r.tip 0=cis (f c).1 := by
    filter_upwards [hgood] with c hc
    obtain ⟨hcont,hreg⟩ := inward_record_regular hc.1 hc.2 (s c)
    change let r := decodeRadial (encodeRadial ((decodePlane c).inward (s c))); _
    rw [decodeRadial_encode hcont]
    exact hreg
  have hImage := ae_map_pred_standard hf hP
  have hE : ∀ᵐ e∂p.rayLaw,e∈planeCont := (N24_5.planeLaw_rayLaw hp).2.1.mono fun e he=>
    ⟨continuous_of_generated he.1,he.2.1⟩
  have hC : AEMeasurable C p.rayLaw := (RMk.measurable_cw.comp_aemeasurable
    (aemeasurable_plane_record hE hτ p.ρ).snd.snd).prodMk
    (measurable_encodeRadial.comp_aemeasurable (aemeasurable_plane_inward hE hτ))
  have he : f=ᵐ[μ] C∘decodePlane := by
    filter_upwards [ae_of_ae_map measurable_decodePlane.aemeasurable (hμ.symm ▸ hτ.ae_eq_mk)] with c hc
    simp [f,C,s,←hc]
  have hMap : μ.map f=p.rayLaw.map C := by
    rw [Measure.map_congr he,←AEMeasurable.map_map_of_aemeasurable (hμ.symm ▸ hC)
      measurable_decodePlane.aemeasurable,hμ]
  rwa [hMap] at hImage

/-- Every conditional 24.1 fiber at an actual stopped entrance record
inherits the inward path regularity, including the literal normalized
starting point. This uses only the original measured record and
inward radial observations of the entrance law. -/
theorem entrance_regular_fibers {p : Seed} (hp : p.good) {τ : PlaneRay→ℝ}
    (hτ : RecordStop p.rayLaw PlaneRay.past τ)
    {Q : ExteriorRecord→Measure (Radial×ModField punctured p.r)}
    (hQ : Given (entrance p) (fun x=>x.1.record p.ρ (τ x.1))
      (fun x=>(x.1.inward (τ x.1),x.1.rechart p (τ x.1) x.2)) Q) :
    ∀ᵐ a∂(entrance p).map (fun x=>x.1.record p.ρ (τ x.1)),
      ∀ᵐ y∂Q a,y.1.valid ∧ y.1.life=⊤ ∧ Continuous y.1.W ∧ y.1.tip 0=cis a.2.2.w := by
  let P := entrance p
  let R := fun x : PlanePair p=>x.1.record p.ρ (τ x.1)
  let Y := fun x : PlanePair p=>(x.1.inward (τ x.1),x.1.rechart p (τ x.1) x.2)
  let J := P.map (fun x=>(R x,Y x))
  haveI : IsProbabilityMeasure P := N24_5.isProb_entrance hp
  let E := fun u : ExteriorRecord×(Radial×ModField punctured p.r)=>(u.1.2.2.w,encodeRadial u.2.1)
  have hE : Measurable E := (RMk.measurable_cw.comp measurable_fst.snd.snd).prodMk
    (measurable_encodeRadial.comp measurable_snd.fst)
  let C := fun e : PlaneRay=>(e.w (τ e),encodeRadial (e.inward (τ e)))
  have hEJ : J.map E=p.rayLaw.map C := by
    rw [AEMeasurable.map_map_of_aemeasurable hE.aemeasurable (hQ.1.prodMk hQ.2.1)]
    change P.map (C∘Prod.fst)=_
    have hcm : AEMeasurable C p.rayLaw := by
      have hcont : ∀ᵐ e∂p.rayLaw,e∈planeCont := (N24_5.planeLaw_rayLaw hp).2.1.mono fun e he=>
        ⟨continuous_of_generated he.1,he.2.1⟩
      exact (RMk.measurable_cw.comp_aemeasurable (aemeasurable_plane_record hcont hτ.1 p.ρ).snd.snd).prodMk
        (measurable_encodeRadial.comp_aemeasurable (aemeasurable_plane_inward hcont hτ.1))
    rw [←AEMeasurable.map_map_of_aemeasurable ((N24_5.map_fst_entrance hp).symm ▸ hcm)
      measurable_fst.aemeasurable,N24_5.map_fst_entrance hp]
  have hRead : ∀ᵐ u∂J,let r := decodeRadial (encodeRadial u.2.1)
      r.valid ∧ r.life=⊤ ∧ Continuous r.W ∧ r.tip 0=cis u.1.2.2.w :=
    ae_of_ae_map hE.aemeasurable (hEJ.symm ▸ stopped_radial_code_regular hp hτ.1)
  let A : Set (ExteriorRecord×(Radial×ModField punctured p.r)) :=
    {u | Continuous u.2.1.W ∧ ∀ i,Continuous (u.2.1.V i)}
  have hA : MeasurableSet A := by
    have hflag : Measurable (fun r : Radial=>decide (Continuous r.W ∧ ∀ i,Continuous (r.V i))) :=
      N20_1T.measurable_tuple.snd.snd.snd
    have he : A=(fun u : ExteriorRecord×(Radial×ModField punctured p.r)=>
        decide (Continuous u.2.1.W ∧ ∀ i,Continuous (u.2.1.V i))) ⁻¹' {true} := by
      ext u;simp [A]
    rw [he];exact (hflag.comp measurable_snd.fst) (measurableSet_singleton true)
  have hAfull : ∀ᵐ u∂J,u∈A := by
    apply (ae_map_iff (hQ.1.prodMk hQ.2.1) hA).2
    filter_upwards [ae_of_ae_map measurable_fst.aemeasurable
      ((N24_5.map_fst_entrance hp).symm ▸ (N24_5.planeLaw_rayLaw hp).2.1)] with x hc
    exact (inward_record_regular hc.1 hc.2.1 (τ x.1)).1
  have hGood : ∀ᵐ u∂J,u.2.1.valid ∧ u.2.1.life=⊤ ∧ Continuous u.2.1.W ∧ u.2.1.tip 0=cis u.1.2.2.w := by
    filter_upwards [hRead,hAfull] with u hu hc
    rwa [decodeRadial_encode hc] at hu
  obtain ⟨κ,hκ,hκQ,hJ⟩ := N1_1.map_pair_eq_compProd hQ
  letI := hκ
  have h := Measure.ae_ae_of_ae_compProd (hJ ▸ hGood)
  filter_upwards [h,hκQ] with a ha he
  rwa [he] at ha

end IGBlueprint.Lib.N28_2
