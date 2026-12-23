import IGBlueprint.Lib.N72_5FinTph
import IGBlueprint.Lib.N61_2FinMar

/-!
# Node 72.5, `TipStep`: a null set from the Markov property of the radial law

An adapted copy of `N61_2Fin.markovStep` for a radial law with a drift, on the space of codes.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_5Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N61_2Fin
open IGBlueprint.Lib.N35_2Fin (Cls)
open InteractingSLE.Sec2.Assembly (PCode enc)
open IGBlueprint.Lib.N21_1Pair (RadialCode decodeAngle decodeRadial encodeRadial decodeAngle_enc measurable_decodeAngle)

variable {K μ ε : ℝ} {a : CircleWord}

theorem cut_past {r r' : Radial} {t : ℝ≥0} (h : r.past t = r'.past t) (a : CircleWord) :
    r.atCut a t = r'.atCut a t ∧ (∀ s ≤ t, r.W s = r'.W s) ∧ ∀ i, r.V i t = r'.V i t := by
  have e1 : ∀ s ≤ t, r.W s = r'.W s := fun s hs => by
    have := congrFun (congrArg Prod.fst h) s
    change r.W (min t s) = r'.W (min t s) at this
    rwa [min_eq_right hs] at this
  have e2 : ∀ i, r.V i t = r'.V i t := fun i => by
    have := congrFun (congrFun (congrArg (fun p => p.2.1) h) i) t
    change r.V i (min t t) = r'.V i (min t t) at this
    rwa [min_self] at this
  refine ⟨?_, e1, e2⟩
  unfold Radial.atCut; simp only [e1 t le_rfl, e2]

/-- A conditional law which reads only the code. (Copy of `given_cde` for a general space.) -/
theorem given_cde' {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {F : Ω → Pst} (hF : AEMeasurable F P)
    (hd : ∀ᵐ g ∂P, dcd (cde (F g)) = F g) {κ : RadialCode → Measure Ω} (h : Given P (cde ∘ F) id κ) (hκ : Measurable κ)
    (hp : ∀ c, IsProbabilityMeasure (κ c)) : Given P F id (κ ∘ cde) := by
  refine ⟨hF, aemeasurable_id, (hκ.comp measurable_cde).aemeasurable, ae_of_all _ fun x => hp _, fun A B hA hB => ?_⟩
  have h1 := h.2.2.2.2 (dcd ⁻¹' A) B (measurable_dcd hA) hB
  have e1 : P {g | F g ∈ A ∧ id g ∈ B} = P {g | (cde ∘ F) g ∈ dcd ⁻¹' A ∧ id g ∈ B} := by
    refine measure_congr ?_
    filter_upwards [hd] with g hg
    exact propext (by show _ ∧ _ ↔ dcd (cde (F g)) ∈ A ∧ _; rw [hg])
  have e2 : (F ⁻¹' A : Set Ω) =ᵐ[P] (cde ∘ F) ⁻¹' (dcd ⁻¹' A) := by
    filter_upwards [hd] with g hg
    exact propext (by show F g ∈ A ↔ dcd (cde (F g)) ∈ A; rw [hg])
  rw [e1, h1, setLIntegral_congr e2]; rfl

/-- **A null set from the Markov property.** -/
theorem markov_null (hK0 : 0 < K) (hε : 0 < ε) (hc : Cls a ε a) (t : ℝ≥0) {E : Set Radial} (hE : NullMeasurableSet E (radial K μ a))
    {A : Radial → Prop} (hA : ∀ᵐ r ∂radial K μ a, A r)
    (h : ∀ (J : Measure RadialCode) (r₀ : Radial), IsProbabilityMeasure J → (r₀.atCut a t).legal → (∀ᵐ c ∂J, (decodeRadial c).past t = r₀.past t) →
      AEMeasurable (fun c => ((decodeRadial c).rest t).W) J → J.map (fun c => ((decodeRadial c).rest t).W) = (radial K μ (r₀.atCut a t)).map Radial.W →
      (∀ᵐ c ∂J, A (decodeRadial c)) → ∀ᵐ c ∂J, decodeRadial c ∉ E) : ∀ᵐ r ∂radial K μ a, r ∉ E := by
  have hP : IsProbabilityMeasure (radial K μ a) := N24_2Fin.prob_radial hK0 hc.ord
  have hcs : ∀ᵐ r ∂radial K μ a, r ∈ N21_3.Cset := RepDisk.ae_cont hK0 hc.ord
  have hem : Measurable encodeRadial := N21_1Pair.measurable_encodeRadial
  have hdm : Measurable decodeRadial := N21_1Pair.measurable_decodeRadial
  set Q := (radial K μ a).map encodeRadial with hQ
  have hQp : IsProbabilityMeasure Q := (Measure.isProbabilityMeasure_map_iff hem.aemeasurable).2 hP
  have hL : Q.map decodeRadial = radial K μ a := by
    rw [hQ, Measure.map_map hdm hem]
    refine (Measure.map_congr ?_).trans Measure.map_id
    filter_upwards [hcs] with r hr using N21_1Pair.decodeRadial_encode hr
  have hm : AEMeasurable decodeRadial Q := hdm.aemeasurable
  have hne : Nonempty RadialCode := by
    have := Q.nonempty_of_neZero; exact this
  let r := decodeRadial
  have hgd0 := N35_2Fin.ae_good (μ := μ) hK0 hε hc
  have hgd := ae_of_ae_map hm (hL ▸ hgd0)
  -- the code of the rest given the past
  have hG := N21_1Pair.radialMarkov_given_all (μ := μ) hK0 hc.ord (fun _ => t) (N21_2Fin.recordStop_const t)
  rw [Measure.restrict_eq_self_of_ae_mem (by
    filter_upwards [hgd0] with r hr
    show (t : ℝ≥0∞) < r.life
    rw [hr.1.life]; exact ENNReal.coe_lt_top), ← hL] at hG
  have hme : Measurable fun r : Radial => enc r.W := OneStrong.measurable_enc.comp measurable_drv
  have hg1 : Given Q (fun g => (r g).past t) (fun g => enc ((r g).rest t).W) fun p => (radial K μ (recd a t p).2.2).map fun r => enc r.W := by
    have h1 := N73_1Fin.given_map_right (N73_1Fin.given_pull hm hG) hme
    have hrec : ((fun r : Radial => r.record a t) ∘ decodeRadial) =ᵐ[Q] fun g => recd a t ((r g).past t) := by
      filter_upwards [hgd] with g hg
      exact (recd_past ⟨hg.1.contW, hg.1.contV⟩ a t).symm
    have h2 := N27_1Fin.given_congr h1 hrec
    obtain ⟨k1, k2, k3, k4, k5⟩ := h2
    have hψ := measurable_recd a t
    have hpm : AEMeasurable (fun g => (r g).past t) Q := measurable_snd.fst.comp_aemeasurable k1
    have hmap : Q.map (fun g => recd a t ((r g).past t)) = (Q.map fun g => (r g).past t).map (recd a t) :=
      (AEMeasurable.map_map_of_aemeasurable hψ.aemeasurable hpm).symm
    rw [hmap] at k3 k4
    exact ⟨hpm, k2, k3.comp_measurable hψ, ae_of_ae_map hψ.aemeasurable k4, fun A B hA hB => k5 {z | z.2.1 ∈ A} B (measurable_snd.fst hA) hB⟩
  -- the regular conditional law
  have hcF : AEMeasurable (cde ∘ fun g => (r g).past t) Q := measurable_cde.comp_aemeasurable hg1.1
  have hκ' := N22_1Fin.given_condDistrib (P := Q) (F := cde ∘ fun g => (r g).past t) (G := id) hcF aemeasurable_id
  set κ := condDistrib id (cde ∘ fun g => (r g).past t) Q with hκd
  have hκ : Given Q (fun g => (r g).past t) id (κ ∘ cde) :=
    given_cde' hg1.1 (hgd.mono fun g hg => dcd_cde ⟨hg.1.contW, hg.1.contV⟩ t) hκ' κ.measurable fun c => inferInstance
  have hE' : NullMeasurableSet (decodeRadial ⁻¹' E) Q := by
    rw [← hL] at hE; exact hE.preimage ⟨hdm, Measure.AbsolutelyContinuous.rfl⟩
  let R := hg1.2.1.mk
  have hRm : Measurable R := hg1.2.1.measurable_mk
  have hRe : (fun g => enc ((r g).rest t).W) =ᵐ[Q] R := hg1.2.1.ae_eq_mk
  have h1 := N73_1Fin.given_map_right hκ hRm
  have h2 := RMk.given_congr hg1 (Filter.EventuallyEq.rfl) hRe
  have h3 := N27_1Fin.given_unique h1 h2 ⟨PCode, inferInstance, inferInstance, id, id, measurable_id, measurable_id, ae_of_all _ fun _ => rfl⟩
  have h4 := ae_of_ae_map hg1.1 (ae_fib hκ hRe)
  have h5 := ae_of_ae_map hg1.1 (ae_fib hκ hgd)
  have hA' : ∀ᵐ g ∂Q, A (r g) := ae_of_ae_map hm (hL ▸ hA)
  have h7 := ae_of_ae_map hg1.1 (ae_fib hκ hA')
  have hdc : ∀ᵐ g ∂Q, dcd (cde ((r g).past t)) = (r g).past t := hgd.mono fun g hg => dcd_cde ⟨hg.1.contW, hg.1.contV⟩ t
  have h6 : ∀ᵐ ω ∂Q, ∀ᵐ g ∂κ (cde ((r ω).past t)), (r g).past t = (r ω).past t := by
    have k1 := N8_1Fin.given_ae hκ' (p := fun z => cde ((r z.2).past t) = z.1) (ae_of_all _ fun _ => rfl)
    filter_upwards [k1, ae_of_ae_map hg1.1 (ae_fib hκ hdc), hdc] with ω b1 b2 b3
    filter_upwards [b1, b2] with g c1 c2
    rw [← c2, ← b3]; exact congrArg dcd c1
  let N : Measure RadialCode → Prop := fun J => ∀ᵐ c ∂J, c ∉ decodeRadial ⁻¹' E
  have key : ∀ᵐ ω ∂Q, N (κ (cde ((r ω).past t))) := by
    filter_upwards [h3, h4, h5, h6, h7, hgd] with ω a1 a2 a3 a4 a6 a5
    have hae : (fun g => ((r g).rest t).W) =ᵐ[κ (cde ((r ω).past t))] fun g => decodeAngle (R g) := by
      filter_upwards [a2, a3] with g b1 b2
      rw [← b1, decodeAngle_enc]
      exact b2.1.contW.comp (continuous_const.add continuous_id)
    refine h _ (r ω) inferInstance (N24_2Fin.legal_of_cls hε (a5.1.cut t)) a4 ⟨_, measurable_decodeAngle.comp hRm, hae⟩ ?_ a6
    have e3 : (recd a t ((r ω).past t)).2.2 = (r ω).atCut a t := by rw [recd_past ⟨a5.1.contW, a5.1.contV⟩]; rfl
    have a1' : (κ (cde ((r ω).past t))).map R = (radial K μ ((r ω).atCut a t)).map fun r => enc r.W := by rw [← e3]; exact a1
    show (κ (cde ((r ω).past t))).map (fun g => ((r g).rest t).W) = _
    rw [Measure.map_congr hae, show (fun g => decodeAngle (R g)) = decodeAngle ∘ R from rfl, ← Measure.map_map measurable_decodeAngle hRm, a1',
      Measure.map_map measurable_decodeAngle hme]
    refine Measure.map_congr ?_
    filter_upwards [N35_2Fin.ae_good (μ := μ) hK0 hε (a5.1.cut t)] with x hx
    exact decodeAngle_enc hx.1.contW
  have h8 : ∀ᵐ c ∂Q.map hcF.mk, N (κ c) := by
    refine AeFactor.ae_map_of_ae hcF.measurable_mk ?_
    filter_upwards [key, hcF.ae_eq_mk] with ω b1 b2
    rw [← b2]; exact b1
  rw [← Measure.map_congr hcF.ae_eq_mk, ← AEMeasurable.map_map_of_aemeasurable measurable_cde.aemeasurable hg1.1] at h8
  have h9 := null_fib hκ hE' (ae_of_ae_map measurable_cde.aemeasurable h8)
  filter_upwards [ae_of_ae_map hem.aemeasurable h9, hcs] with x hx hx' hxE
  refine hx ?_
  show decodeRadial (encodeRadial x) ∈ E
  rwa [N21_1Pair.decodeRadial_encode hx']

end IGBlueprint.Lib.N72_5Fin
