import IGBlueprint.Lib.N61_2FinAsm
import IGBlueprint.Lib.N61_2FinDrp
import IGBlueprint.Lib.N62_1FinPos
import IGBlueprint.Lib.N73_1FinTwo
import IGBlueprint.Lib.N22_1FinPost
import IGBlueprint.Lib.N27_1FinUni
import IGBlueprint.Lib.N9_4FinPair

/-!
# Node 61.2: `MarkovStep`

The regular conditional law of the field given the radial path up to `t`. The rest of the path has the radial law of the word at `t`; this is the
Markov property of the radial law, read through the uniqueness of conditional laws.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N61_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N35_2Fin (Cls Good ae_good exists_cls)
open IGBlueprint (radialTarget)
open InteractingSLE.Sec2.Assembly (PCode enc)
open IGBlueprint.Lib.N21_1Pair (decodeAngle decodeRadial decodeAngle_enc measurable_decodeAngle)

abbrev Pst := Angle × (ℕ → Angle) × ℝ≥0∞

/-- The record read from the past. -/
def recd (a : CircleWord) (t : ℝ≥0) (p : Pst) : ℝ≥0 × Pst × CircleWord :=
  (t, p, (decodeRadial (enc p.1, (fun i => enc (p.2.1 i)), p.2.2)).atCut a t)

theorem measurable_recd (a : CircleWord) (t : ℝ≥0) : Measurable (recd a t) := by
  have hm := OneStrong.measurable_enc
  have h1 : Measurable fun p : Pst => ((enc p.1, (fun i => enc (p.2.1 i)), p.2.2) : N21_1Pair.RadialCode) :=
    (hm.comp measurable_fst).prodMk ((Measurable.of_eval fun i => hm.comp ((measurable_pi_apply i).comp measurable_snd.fst)).prodMk measurable_snd.snd)
  exact measurable_const.prodMk (measurable_id.prodMk ((N21_1Pair.measurable_cutWord_eval a).comp (h1.prodMk measurable_const)))

theorem recd_past {r : Radial} (hr : Continuous r.W ∧ ∀ i, Continuous (r.V i)) (a : CircleWord) (t : ℝ≥0) : recd a t (r.past t) = r.record a t := by
  have hc : Continuous fun s : ℝ≥0 => min t s := continuous_const.min continuous_id
  have e1 : decodeAngle (enc (r.past t).1) = (r.past t).1 := decodeAngle_enc (hr.1.comp hc)
  have e2 : ∀ i, decodeAngle (enc ((r.past t).2.1 i)) = (r.past t).2.1 i := fun i => decodeAngle_enc ((hr.2 i).comp hc)
  unfold recd Radial.record
  refine Prod.ext rfl (Prod.ext rfl ?_)
  show (⟨decodeAngle (enc (r.past t).1) t, List.ofFn fun i : a.Idx => (decodeAngle (enc ((r.past t).2.1 i.val)) t, a.ρ i, a.turns i)⟩ : CircleWord) = r.atCut a t
  rw [e1]
  simp only [e2]
  show (⟨r.W (min t t), List.ofFn fun i : a.Idx => (r.V i.val (min t t), a.ρ i, a.turns i)⟩ : CircleWord) = _
  rw [min_self]; rfl

variable {K ε : ℝ} {w : Word} {u : ℂ}

/-- **The code of the rest given the past.** -/
theorem given_code (h35 : Open35_3) (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) (hε : 0 < ε) (hc : Cls (w.circular K u) ε (w.circular K u)) (t : ℝ≥0) :
    Given (w.field K) (fun g => (radialTarget K w u g).past t) (fun g => enc ((radialTarget K w u g).rest t).W)
      fun p => (radial K 0 (recd (w.circular K u) t p).2.2).map fun r => enc r.W := by
  have hK0 : 0 < K := by linarith [hK.1]
  obtain ⟨hm, hL⟩ := N51_1Fin.Tre.law_rad h35 hK hw hu
  set a := w.circular K u with ha
  have hgd := ae_good (μ := 0) hK0 hε hc
  have hG := N21_1Pair.radialMarkov_given_all (μ := 0) hK0 hc.ord (fun _ => t) (N21_2Fin.recordStop_const t)
  rw [Measure.restrict_eq_self_of_ae_mem (by
    filter_upwards [hgd] with r hr
    show (t : ℝ≥0∞) < r.life
    rw [hr.1.life]; exact ENNReal.coe_lt_top), ← hL] at hG
  have hme : Measurable fun r : Radial => enc r.W := OneStrong.measurable_enc.comp measurable_drv
  have h1 := N73_1Fin.given_map_right (N73_1Fin.given_pull hm hG) hme
  have hgd' := ae_of_ae_map hm (hL ▸ hgd)
  have hrec : ((fun r : Radial => r.record a t) ∘ radialTarget K w u) =ᵐ[w.field K] fun g => recd a t ((radialTarget K w u g).past t) := by
    filter_upwards [hgd'] with g hg
    exact (recd_past ⟨hg.1.contW, hg.1.contV⟩ a t).symm
  have h2 := N27_1Fin.given_congr h1 hrec
  obtain ⟨k1, k2, k3, k4, k5⟩ := h2
  have hψ := measurable_recd a t
  have hpm : AEMeasurable (fun g => (radialTarget K w u g).past t) (w.field K) := measurable_snd.fst.comp_aemeasurable k1
  have hmap : (w.field K).map (fun g => recd a t ((radialTarget K w u g).past t)) =
      ((w.field K).map fun g => (radialTarget K w u g).past t).map (recd a t) :=
    (AEMeasurable.map_map_of_aemeasurable hψ.aemeasurable hpm).symm
  rw [hmap] at k3 k4
  exact ⟨hpm, k2, k3.comp_measurable hψ, ae_of_ae_map hψ.aemeasurable k4, fun A B hA hB => k5 {z | z.2.1 ∈ A} B (measurable_snd.fst hA) hB⟩

/-- The past as a point of a standard Borel space, and back. -/
def cde (p : Pst) : N21_1Pair.RadialCode := (enc p.1, (fun i => enc (p.2.1 i)), p.2.2)
def dcd (c : N21_1Pair.RadialCode) : Pst := (decodeAngle c.1, (fun i => decodeAngle (c.2.1 i)), c.2.2)

theorem measurable_cde : Measurable cde :=
  (OneStrong.measurable_enc.comp measurable_fst).prodMk
    ((Measurable.of_eval fun i => OneStrong.measurable_enc.comp ((measurable_pi_apply i).comp measurable_snd.fst)).prodMk measurable_snd.snd)

theorem measurable_dcd : Measurable dcd :=
  (measurable_decodeAngle.comp measurable_fst).prodMk
    ((Measurable.of_eval fun i => measurable_decodeAngle.comp ((measurable_pi_apply i).comp measurable_snd.fst)).prodMk measurable_snd.snd)

theorem dcd_cde {r : Radial} (hr : Continuous r.W ∧ ∀ i, Continuous (r.V i)) (t : ℝ≥0) : dcd (cde (r.past t)) = r.past t := by
  have hc : Continuous fun s : ℝ≥0 => min t s := continuous_const.min continuous_id
  exact Prod.ext (decodeAngle_enc (hr.1.comp hc)) (Prod.ext (funext fun i => decodeAngle_enc ((hr.2 i).comp hc)) rfl)

/-- A conditional law which reads only the code. -/
theorem given_cde {P : Measure HField} [IsProbabilityMeasure P] [StandardBorelSpace HField] [Nonempty HField] {F : HField → Pst} (hF : AEMeasurable F P)
    (hd : ∀ᵐ g ∂P, dcd (cde (F g)) = F g) {κ : N21_1Pair.RadialCode → Measure HField} (h : Given P (cde ∘ F) id κ) (hκ : Measurable κ)
    (hp : ∀ c, IsProbabilityMeasure (κ c)) : Given P F id (κ ∘ cde) := by
  refine ⟨hF, aemeasurable_id, (hκ.comp measurable_cde).aemeasurable, ae_of_all _ fun x => hp _, fun A B hA hB => ?_⟩
  have h1 := h.2.2.2.2 (dcd ⁻¹' A) B (measurable_dcd hA) hB
  have e1 : P {g | F g ∈ A ∧ id g ∈ B} = P {g | (cde ∘ F) g ∈ dcd ⁻¹' A ∧ id g ∈ B} := by
    refine measure_congr ?_
    filter_upwards [hd] with g hg
    exact propext (by show _ ∧ _ ↔ dcd (cde (F g)) ∈ A ∧ _; rw [hg])
  have e2 : (F ⁻¹' A : Set HField) =ᵐ[P] (cde ∘ F) ⁻¹' (dcd ⁻¹' A) := by
    filter_upwards [hd] with g hg
    exact propext (by show F g ∈ A ↔ dcd (cde (F g)) ∈ A; rw [hg])
  rw [e1, h1, setLIntegral_congr e2]; rfl

/-- **`MarkovStep`.** -/
theorem markovStep : MarkovStep := by
  intro h35 K w u hK hw hu
  have hK0 : 0 < K := by linarith [hK.1]
  have hprob : IsProbabilityMeasure (w.field K) := N7_1F.isProb_word K w
  have hstd : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have hne : Nonempty HField := ⟨0⟩
  obtain ⟨ε, hε, hc⟩ := exists_cls (N35_3.circular35 K w hK.1 hw u hu).1
  refine ⟨ε, hε, fun t => ?_⟩
  obtain ⟨hm, hL⟩ := N51_1Fin.Tre.law_rad h35 hK hw hu
  set r := radialTarget K w u with hr
  set a := w.circular K u with ha
  have hg1 := given_code h35 hK hw hu hε hc t
  have hgd := ae_of_ae_map hm (hL ▸ ae_good (μ := 0) hK0 hε hc)
  have hcF : AEMeasurable (cde ∘ fun g => (r g).past t) (w.field K) := measurable_cde.comp_aemeasurable hg1.1
  have hκ' := N22_1Fin.given_condDistrib (P := w.field K) (F := cde ∘ fun g => (r g).past t) (G := id) hcF aemeasurable_id
  set κ := condDistrib id (cde ∘ fun g => (r g).past t) (w.field K) with hκd
  have hκ : Given (w.field K) (fun g => (r g).past t) id (κ ∘ cde) :=
    given_cde hg1.1 (hgd.mono fun g hg => dcd_cde ⟨hg.1.contW, hg.1.contV⟩ t) hκ' κ.measurable fun c => inferInstance
  refine ⟨_, hκ, ?_⟩
  -- the code of the rest under the conditional law
  let R := hg1.2.1.mk
  have hRm : Measurable R := hg1.2.1.measurable_mk
  have hRe : (fun g => enc ((r g).rest t).W) =ᵐ[w.field K] R := hg1.2.1.ae_eq_mk
  have h1 := N73_1Fin.given_map_right hκ hRm
  have h2 := RMk.given_congr hg1 (Filter.EventuallyEq.rfl) hRe
  have h3 := N27_1Fin.given_unique h1 h2 ⟨PCode, inferInstance, inferInstance, id, id, measurable_id, measurable_id, ae_of_all _ fun _ => rfl⟩
  have h4 := ae_of_ae_map hg1.1 (ae_fib hκ hRe)
  have h5 := ae_of_ae_map hg1.1 (ae_fib hκ hgd)
  have hdc : ∀ᵐ g ∂w.field K, dcd (cde ((r g).past t)) = (r g).past t := hgd.mono fun g hg => dcd_cde ⟨hg.1.contW, hg.1.contV⟩ t
  have h6 : ∀ᵐ ω ∂w.field K, ∀ᵐ g ∂κ (cde ((r ω).past t)), (r g).past t = (r ω).past t := by
    have k1 := N8_1Fin.given_ae hκ' (p := fun z => cde ((r z.2).past t) = z.1) (ae_of_all _ fun _ => rfl)
    filter_upwards [k1, ae_of_ae_map hg1.1 (ae_fib hκ hdc), hdc] with ω b1 b2 b3
    filter_upwards [b1, b2] with g c1 c2
    rw [← c2, ← b3]; exact congrArg dcd c1
  let Q : Measure HField → Prop := fun J => IsProbabilityMeasure J ∧
    ∃ b, Cls (w.circular K u) ε b ∧ (∀ᵐ g ∂J, (r g).atCut (w.circular K u) t = b) ∧
      (∃ W₀ : Angle, ∀ᵐ g ∂J, Continuous (r g).W ∧ ∀ s ≤ t, (r g).W s = W₀ s) ∧
      HasLawOn J (fun g => ((r g).rest t).W) ((radial K 0 b).map Radial.W)
  have key : ∀ᵐ ω ∂w.field K, Q (κ (cde ((r ω).past t))) := by
    filter_upwards [h3, h4, h5, h6, hgd] with ω a1 a2 a3 a4 a5
    have hcut : ∀ g, (r g).past t = (r ω).past t → (r g).atCut a t = (r ω).atCut a t := fun g hg => by
      have e1 : (r g).W t = (r ω).W t := by
        have := congrFun (congrArg Prod.fst hg) t
        change (r g).W (min t t) = (r ω).W (min t t) at this
        rwa [min_self] at this
      have e2 : ∀ i, (r g).V i t = (r ω).V i t := fun i => by
        have := congrFun (congrFun (congrArg (fun p => p.2.1) hg) i) t
        change (r g).V i (min t t) = (r ω).V i (min t t) at this
        rwa [min_self] at this
      unfold Radial.atCut; simp only [e1, e2]
    refine ⟨inferInstance, (r ω).atCut a t, a5.1.cut t, a4.mono hcut, ⟨(r ω).W, ?_⟩, ?_⟩
    · filter_upwards [a3, a4] with g b1 b2
      refine ⟨b1.1.contW, fun s hs => ?_⟩
      have := congrFun (congrArg Prod.fst b2) s
      change (r g).W (min t s) = (r ω).W (min t s) at this
      rwa [min_eq_right hs] at this
    · have hae : (fun g => ((r g).rest t).W) =ᵐ[κ (cde ((r ω).past t))] fun g => decodeAngle (R g) := by
        filter_upwards [a2, a3] with g b1 b2
        rw [← b1, decodeAngle_enc]
        exact b2.1.contW.comp (continuous_const.add continuous_id)
      refine ⟨⟨_, measurable_decodeAngle.comp hRm, hae⟩, ?_⟩
      have e3 : (recd a t ((r ω).past t)).2.2 = (r ω).atCut a t := by rw [recd_past ⟨a5.1.contW, a5.1.contV⟩]; rfl
      have hme : Measurable fun r : Radial => enc r.W := OneStrong.measurable_enc.comp measurable_drv
      have a1' : (κ (cde ((r ω).past t))).map R = (radial K 0 ((r ω).atCut a t)).map fun r => enc r.W := by rw [← e3]; exact a1
      rw [Measure.map_congr hae, show (fun g => decodeAngle (R g)) = decodeAngle ∘ R from rfl, ← Measure.map_map measurable_decodeAngle hRm, a1',
        Measure.map_map measurable_decodeAngle hme]
      refine Measure.map_congr ?_
      filter_upwards [ae_good (μ := 0) hK0 hε (a5.1.cut t)] with x hx
      exact decodeAngle_enc hx.1.contW
  -- to the law of the past
  have h7 : ∀ᵐ c ∂(w.field K).map hcF.mk, Q (κ c) := by
    refine AeFactor.ae_map_of_ae hcF.measurable_mk ?_
    filter_upwards [key, hcF.ae_eq_mk] with ω b1 b2
    rw [← b2]; exact b1
  rw [← Measure.map_congr hcF.ae_eq_mk, ← AEMeasurable.map_map_of_aemeasurable measurable_cde.aemeasurable hg1.1] at h7
  exact ae_of_ae_map measurable_cde.aemeasurable h7

end IGBlueprint.Lib.N61_2Fin
