import IGBlueprint.Lib.N22_1SharedObservationCoupling
import IGBlueprint.Lib.N22_1StoppedTraceUnique
import IGBlueprint.Lib.N22_1PassiveUnique
import IGBlueprint.Lib.N22_1ExtendAngles
import IGBlueprint.Lib.N21_2PlaneCode
import LQGMetric.Field.StandardBorelRange

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib N20_0 N21_2 N21_3

/-- A common law of the continuous completed center and gap identifies
the actual stopped ray law. In the passive case the separator is
recovered from its own passive geometry and the common driver. -/
theorem ray_law_of_completed_angles {Ω Ξ : Type}
    [MeasurableSpace Ω] [MeasurableSpace Ξ] [StandardBorelSpace Ξ] [Nonempty Ξ]
    {P : Measure Ω} [SigmaFinite P] {Q : Measure Ξ}
    {p : Seed} {V : Window}
    {R : Ω→PlaneRay} {S : Ξ→PlaneRay} (hR : Measurable R) (hS : Measurable S)
    {C X : ℝ→Ω→ℝ} {D Y : ℝ→Ξ→ℝ}
    (hC : ∀ t,Measurable (C t)) (hX : ∀ t,Measurable (X t))
    (hD : ∀ t,Measurable (D t)) (hY : ∀ t,Measurable (Y t))
    (hRc : ∀ᵐ x∂P,Continuous (fun t=>C t x) ∧ Continuous (fun t=>X t x))
    (hSc : ∀ᵐ x∂Q,Continuous (fun t=>D t x) ∧ Continuous (fun t=>Y t x))
    (hRgood : ∀ᵐ x∂P,R x∈planeCont ∧ (R x).stoppedAt V ∧
      (R x).admissibleTo ((R x).exitTime V) ∧ (p.ρ=0→(R x).passiveTo ((R x).exitTime V)))
    (hSgood : ∀ᵐ x∂Q,S x∈planeCont ∧ (S x).stoppedAt V ∧
      (S x).admissibleTo ((S x).exitTime V) ∧ (p.ρ=0→(S x).passiveTo ((S x).exitTime V)))
    (hRpre : ∀ᵐ x∂P,∀ t : ℝ, t ≤(R x).exitTime V→
      extendedDriver p (fun u=>C u x) (fun u=>X u x) t=(R x).U t ∧
      (p.ρ≠0→X t x=(R x).X t))
    (hSpre : ∀ᵐ x∂Q,∀ t : ℝ, t ≤(S x).exitTime V→
      extendedDriver p (fun u=>D u x) (fun u=>Y u x) t=(S x).U t ∧
      (p.ρ≠0→Y t x=(S x).X t))
    (hLaw : P.map (fun x t=>(C t x,X t x))=Q.map (fun x t=>(D t x,Y t x)))
    {s₀ : ℝ} (hvol : Q.map (D s₀)=volume) :
    P.map R=Q.map S := by
  let A (x : Ω) := (encodeRealPath (fun t=>C t x),encodeRealPath (fun t=>X t x))
  let B (x : Ξ) := (encodeRealPath (fun t=>D t x),encodeRealPath (fun t=>Y t x))
  have hA : Measurable A :=
    (measurable_encodeRealPath.comp (Measurable.of_eval hC)).prodMk
      (measurable_encodeRealPath.comp (Measurable.of_eval hX))
  have hB : Measurable B :=
    (measurable_encodeRealPath.comp (Measurable.of_eval hD)).prodMk
      (measurable_encodeRealPath.comp (Measurable.of_eval hY))
  let f (z : ℝ→ℝ×ℝ) := (encodeRealPath (fun t=>(z t).1),encodeRealPath (fun t=>(z t).2))
  have hf : Measurable f :=
    (measurable_encodeRealPath.comp (Measurable.of_eval fun t=>measurable_fst.comp (measurable_pi_apply t))).prodMk
      (measurable_encodeRealPath.comp (Measurable.of_eval fun t=>measurable_snd.comp (measurable_pi_apply t)))
  have hAB : P.map A=Q.map B := by
    have hh := congrArg (fun m : Measure (ℝ→ℝ×ℝ)=>m.map f) hLaw
    rw [Measure.map_map hf (Measurable.of_eval fun t=>(hC t).prodMk (hX t)),
      Measure.map_map hf (Measurable.of_eval fun t=>(hD t).prodMk (hY t))] at hh
    exact hh
  have hEval : Measurable (fun z : RealPathCode×RealPathCode=>decodeRealPath z.1 s₀) :=
    ((measurable_pi_apply s₀).comp measurable_decodeRealPath).comp measurable_fst
  have hmap : (Q.map B).map (fun z=>decodeRealPath z.1 s₀)=volume := by
    rw [Measure.map_map hEval hB,←hvol]
    apply Measure.map_congr
    filter_upwards [hSc] with x hx
    change decodeRealPath (encodeRealPath (fun t=>D t x)) s₀=D s₀ x
    rw [decodeRealPath_encode hx.1]
  haveI : SigmaFinite (Q.map B) := by
    apply SigmaFinite.of_map _ hEval.aemeasurable
    rw [hmap]
    infer_instance
  letI : StandardBorelSpace (ℕ→ℝ) := StandardBorelSpace.pi_countable
  letI : StandardBorelSpace (ℕ→ℕ→ℝ) := StandardBorelSpace.pi_countable
  letI : StandardBorelSpace RealPathCode := StandardBorelSpace.prod
  letI : StandardBorelSpace (RealPathCode×RealPathCode) := StandardBorelSpace.prod
  letI : MeasurableEq (RealPathCode×RealPathCode) := inferInstance
  have hCouple : ∃ L : Measure (Ω×Ξ),L.map Prod.fst=P ∧ L.map Prod.snd=Q ∧
      ∀ᵐ z∂L,A z.1=B z.2 :=
    shared_observation_coupling (P:=P) (Q:=Q) (A:=A) (B:=B) hA hB hAB
  obtain ⟨L,hL₁,hL₂,hSame⟩ := hCouple
  have liftP (f : Ω→Prop) (hf : ∀ᵐ x∂P,f x) : ∀ᵐ z∂L,f z.1 :=
    ae_of_ae_map (measurable_fst : Measurable (Prod.fst : Ω×Ξ→Ω)).aemeasurable
      (hL₁.symm ▸ hf)
  have liftQ (f : Ξ→Prop) (hf : ∀ᵐ x∂Q,f x) : ∀ᵐ z∂L,f z.2 :=
    ae_of_ae_map (measurable_snd : Measurable (Prod.snd : Ω×Ξ→Ξ)).aemeasurable
      (hL₂.symm ▸ hf)
  have hr := liftP _ hRgood
  have hs := liftQ _ hSgood
  have hrc := liftP _ hRc
  have hsc := liftQ _ hSc
  have hrpre := liftP _ hRpre
  have hspre := liftQ _ hSpre
  have he : (R∘Prod.fst)=ᵐ[L] (S∘Prod.snd) := by
    filter_upwards [hSame,hr,hs,hrc,hsc,hrpre,hspre] with z hz hr hs hrc hsc hrpre hspre
    have hc : (fun t=>C t z.1)=fun t=>D t z.2 := by
      have hh := congrArg (fun x : RealPathCode×RealPathCode=>decodeRealPath x.1) hz
      simpa only [A,B,decodeRealPath_encode hrc.1,decodeRealPath_encode hsc.1] using hh
    have hx : (fun t=>X t z.1)=fun t=>Y t z.2 := by
      have hh := congrArg (fun x : RealPathCode×RealPathCode=>decodeRealPath x.2) hz
      simpa only [A,B,decodeRealPath_encode hrc.2,decodeRealPath_encode hsc.2] using hh
    let T := min ((R z.1).exitTime V) ((S z.2).exitTime V)
    have hU : EqOn (R z.1).U (S z.2).U (Iic T) := by
      intro t ht
      rw [←(hrpre t (ht.trans (min_le_left _ _))).1,←(hspre t (ht.trans (min_le_right _ _))).1,hc,hx]
    have hGap : EqOn (R z.1).X (S z.2).X (Iic T) := by
      by_cases hp : p.ρ=0
      · have hRp := hr.2.2.2 hp
        have hSp := hs.2.2.2 hp
        apply passive_separator_unique_to
          ⟨fun a b hab hb=>hRp.1 a b hab (hb.trans (min_le_left _ _)),
            fun a b hab hb=>hRp.2 a b hab (hb.trans (min_le_left _ _))⟩
          ⟨fun a b hab hb=>hSp.1 a b hab (hb.trans (min_le_right _ _)),
            fun a b hab hb=>hSp.2 a b hab (hb.trans (min_le_right _ _))⟩
          hU hr.1.1.1 hs.1.1.1 hr.1.2 hs.1.2
        · exact fun u hu=> (hr.2.2.1.1.2.2.2 u (hu.trans (min_le_left _ _))).1
        · exact fun u hu=> (hs.2.2.1.1.2.2.2 u (hu.trans (min_le_right _ _))).1
      · intro t ht
        rw [←(hrpre t (ht.trans (min_le_left _ _))).2 hp,
          ←(hspre t (ht.trans (min_le_right _ _))).2 hp]
        exact congrFun hx t
    exact stopped_unique_of_shared_prefix hr.2.1 hs.2.1 hr.2.2.1.1 hs.2.2.1.1 hU hGap
  rw [←hL₁,←hL₂,Measure.map_map hR measurable_fst,Measure.map_map hS measurable_snd,Measure.map_congr he]

end IGBlueprint.Lib.N22_1
