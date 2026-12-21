import IGBlueprint.OutwardAssertions
import IGBlueprint.Lib.N42_1WordField
import IGBlueprint.Lib.N21_2GivenChar
import IGBlueprint.Lib.N21_2ConditionalGaussianAll
import IGBlueprint.Lib.N42_1OutwardCode
import IGBlueprint.Lib.N4_1Proj
import IGBlueprint.Lib.N20_0Given
import IGBlueprint.Lib.N21_2GivenPull
import IGBlueprint.Lib.N21_2FieldSequence
import IGBlueprint.Lib.N21_2Anchor
import IGBlueprint.Lib.N5_2

/-! Before any instruction the retained history is deterministic and
its surviving open set is the original half-plane. The actual unshifted
field and all its scalar Gaussian laws are the prescribed ones. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory LQGMetric
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N42_1InitialLaw

open N42_1WordField N21_2 InteractingSLE

private theorem given_const {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure Y) [IsProbabilityMeasure P] (x : X) :
    Given P (fun _ => x) id (fun _ => P) := by
  refine ⟨measurable_const.aemeasurable,measurable_id.aemeasurable,
    measurable_const.aemeasurable,ae_of_all _ fun _ => inferInstance,?_⟩
  intro A B hA hB
  by_cases hx : x∈A
  · simp [hx,lintegral_const]
  · simp [hx]

/-- The actual initialized field is the original field. -/
theorem initial_field (k : ℝ) (b : Steps) (g : HField) :
    (Outward.initial k b g).state.h = g := by
  change pullAdd hWin (fun z : ℂ => z+0) (fun _ => 0) g = g
  rw [show (fun z : ℂ => z+0)=id from funext fun z=>add_zero z,
    N21_2.pullAdd_id_restrict le_rfl,N21_2.restrictField_self]

/-- No point of the open half-plane lies in the initial singleton trace. -/
theorem initial_open (k : ℝ) (b : Steps) (g : HField) :
    H \ (Outward.initial k b g).state.past.finiteTrace = H := by
  apply sdiff_eq_left.2
  apply Set.disjoint_left.2
  intro z hz htrace
  change pt z ∈ (Curve.ofFun fun _ => realPt 0).trace at htrace
  rw [N5_2.trace_ofFun continuous_const.continuousOn] at htrace
  obtain ⟨t,ht,he⟩ := htrace
  have hz0 : z=0 := N9_2Path.pt_injective he.symm
  change 0 < z.im at hz
  rw [hz0,Complex.zero_im] at hz
  exact (lt_irrefl 0 hz)

/-- All scalar laws of the actual original field, including nonzero mean. -/
theorem initial_scalar {b : Steps} (hb : b.valid) (φ : HTest) :
    b.law.map (fun g => g φ) = gaussianReal (regular hWin b.mean φ) (greenCov H φ φ).toNNReal := by
  have hmi : LocallyIntegrableOn b.mean H :=
    ContinuousOn.locallyIntegrableOn (fun z hz => ((steps_mean_spec hb).1 z hz).1.continuousAt.continuousWithinAt)
      QuantumZipper.isOpen_H.measurableSet
  have hG := N25_2.gff_gffLaw (zbAdmissible_of_subset_H (U:=hWin) subset_rfl) hmi
  let P := b.law
  let X (g : HField) := g φ-∫ z,b.mean z*φ z
  have hX : HasGaussianLaw X P := hG.2.2.gaussian.hasGaussianLaw_eval φ
  have hXm : Measurable X := hG.2.2.measurable φ
  have h0 : ∫ g,X g∂P=0 := hG.2.2.centered φ
  have hv : Var[X;P]=greenCov H φ φ := by
    rw [← covariance_self hXm.aemeasurable]
    exact hG.2.2.covariance_eq φ φ
  have hmap : P.map X=gaussianReal 0 (greenCov H φ φ).toNNReal := by
    rw [hX.map_eq_gaussianReal,h0,hv]
  have he : (fun g : HField => g φ) = (fun v : ℝ => v+∫ z,b.mean z*φ z) ∘ X := by
    funext g
    dsimp [X]
    ring
  rw [he,←Measure.map_map (by fun_prop : Measurable fun v : ℝ => v+∫ z,b.mean z*φ z) hXm,
    hmap,gaussianReal_map_add_const,zero_add,N25_2.regular_apply hmi]

/-- The complete frozen cut law at the deterministic initial record. -/
theorem initial_cutLaw {k : ℝ} (hk : flowing k) {b : Steps} (hb : b.valid) :
    Outward.cutLaw k b (Outward.initial k b) := by
  let P := b.law
  have hmi : LocallyIntegrableOn b.mean H :=
    ContinuousOn.locallyIntegrableOn (fun z hz => ((steps_mean_spec hb).1 z hz).1.continuousAt.continuousWithinAt)
      QuantumZipper.isOpen_H.measurableSet
  haveI : IsProbabilityMeasure P := N25_2.isProbabilityMeasure_gffLaw
    (zbAdmissible_of_subset_H (U:=hWin) subset_rfl) hmi
  let Z := Outward.info ∘ Outward.initial k b
  let z := Z 0
  have hZ : Z = fun _ => z := rfl
  have hZm : Measurable Z := by rw [hZ]; exact measurable_const
  have hA : ∀ g, H \ (Outward.initial k b g).state.past.finiteTrace = H := initial_open k b
  have hY : (fun g : HField => (Z g,(Outward.initial k b g).state.w,(Outward.initial k b g).state.last)) =
      fun _ => (z,b.word k 0 0,(0:ℝ)) := rfl
  have hactive : (fun g : HField => shift (Outward.initial k b g).state.h
      ((Outward.initial k b g).state.last*chi k)) = id := by
    funext g
    rw [initial_field]
    change shift g (0*chi k)=g
    rw [zero_mul,shift_zero_window]
  unfold Outward.cutLaw
  dsimp only
  change Recovers P id Z ∧ _
  refine ⟨⟨measurable_id.aemeasurable,fun _=>z,measurable_const,ae_of_all _ fun g=>congrFun hZ g |>.symm⟩,?_,?_,?_⟩
  · change Given (P.restrict {g : HField | false=false}) _ _ _
    rw [show {g : HField | false=false}=univ by simp,Measure.restrict_univ,hY,hactive]
    -- The conditional word reader is only evaluated at the constant record.
    apply N20_0.given_kernel_congr (given_const P (z,b.word k 0 0,(0:ℝ)))
    let w₀ := b.word k 0 0
    let d := N42_1OutwardCode.encodeWord w₀
    let Code := N42_1OutwardCode.WordCode
    have hcode : MeasurableSet {q : Code | q=d} := by
      have he : {q : Code | q=d} = {q | q.1.1=d.1.1} ∩ {q | q.2.1=d.2.1} ∩
          ⋂ n : ℕ,{q | q.1.2 n=d.1.2 n}∩{q | q.2.2 n=d.2.2 n} := by
        ext q
        simp only [mem_setOf_eq,mem_inter_iff,mem_iInter]
        constructor
        · intro h; subst q; simp
        · rintro ⟨⟨h₁,h₂⟩,hn⟩
          exact Prod.ext (Prod.ext h₁ (funext fun n=>(hn n).1))
            (Prod.ext h₂ (funext fun n=>(hn n).2))
      rw [he]
      exact ((measurableSet_eq_fun measurable_fst.fst measurable_const).inter
        (measurableSet_eq_fun measurable_snd.fst measurable_const)).inter
        (MeasurableSet.iInter fun n=>
          (measurableSet_eq_fun ((measurable_pi_apply n).comp measurable_fst.snd) measurable_const).inter
          (measurableSet_eq_fun ((measurable_pi_apply n).comp measurable_snd.snd) measurable_const))
    have hm : MeasurableSet {w : Word | w=b.word k 0 0} := by
      have he : {w : Word | w=b.word k 0 0} = N42_1OutwardCode.encodeWord ⁻¹' {q : Code | q=d} := by
        ext w
        change w=w₀ ↔ N42_1OutwardCode.encodeWord w=d
        constructor
        · rintro rfl; rfl
        · intro h
          have hd := congrArg N42_1OutwardCode.decodeWord h
          simpa only [d,N42_1OutwardCode.decode_encodeWord] using hd
      rw [he]
      exact N42_1OutwardCode.measurable_encodeWord hcode
    have he : ∀ᵐ x ∂P.map (fun _ : HField => (z,b.word k 0 0,(0:ℝ))), x.2.1=b.word k 0 0 := by
      exact (ae_map_iff measurable_const.aemeasurable (measurable_snd.fst hm)).2
        (ae_of_all _ fun _=>rfl)
    filter_upwards [he] with x hx
    change P=(x.2.1).field k
    rw [hx,initial_word_law hb hk.1]
  · refine ⟨fun _=>regular hWin b.mean,⟨measurable_const.aemeasurable,?_ ,?_⟩,?_⟩
    · intro B hB
      by_cases h : regular hWin b.mean∈B
      · exact ⟨univ,@MeasurableSet.univ HField (readSigma P Z),ae_of_all P fun _=>by simp [h]⟩
      · exact ⟨∅,@MeasurableSet.empty HField (readSigma P Z),ae_of_all P fun _=>by simp [h]⟩
    · intro φ
      let K : Kernel (WordLog × ℕ × ℝ × Curve × Word × Bool × (Sph → Sph)) HField := Kernel.const _ P
      have hGiven : Given P Z id K := by
        rw [hZ]
        exact given_const P z
      have hχ := condExp_readSigma_given hZm hGiven
        ((show Continuous cis by unfold cis;fun_prop).measurable.comp (measurable_distOn_apply φ))
        (fun g => (norm_cis (g φ)).le)
      filter_upwards [hχ] with g hg
      rw [hA g]
      change P[fun g => cis (g φ)|readSigma P Z] g = _
      change P[fun g => cis (g φ)|readSigma P Z] g = ∫ y,cis (y φ) ∂K (Z g) at hg
      rw [hg,show K (Z g)=P from Kernel.const_apply _ _]
      have hv : 0 ≤ greenCov H φ φ := InteractingSLE.LocalSets.zeroGFFTestCov_self_nonneg QuantumZipper.isOpen_H subset_rfl φ
      simpa only [one_mul,one_pow] using
        gaussian_eval_char hv
          (initial_scalar hb φ) (1:ℝ)
    · exact ae_of_all _ fun g=>by
        rw [hA g]
        exact ⟨b.mean,(steps_mean_spec hb).1,fun φ _=>N25_2.regular_apply hmi φ⟩
  · intro n v hv
    refine ⟨(N4_1.measurable_remainder v b.mean).aemeasurable,fun _=>some z,measurable_const,?_⟩
    apply ae_of_all
    intro g
    have hs : ∀ i, tsupport (v i)⊆H \ (Outward.initial k b g).state.past.finiteTrace := by
      rw [hA g]
      exact fun i=>(v i).tsupport_subset
    change some z = if (∀ i, tsupport (v i)⊆H \ (Outward.initial k b g).state.past.finiteTrace) then some (Z g) else none
    rw [if_pos hs,congrFun hZ g]

end IGBlueprint.Lib.N42_1InitialLaw

#print axioms IGBlueprint.Lib.N42_1InitialLaw.initial_field
#print axioms IGBlueprint.Lib.N42_1InitialLaw.initial_open
#print axioms IGBlueprint.Lib.N42_1InitialLaw.initial_scalar
#print axioms IGBlueprint.Lib.N42_1InitialLaw.initial_cutLaw
