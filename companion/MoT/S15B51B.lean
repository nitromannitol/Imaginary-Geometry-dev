import IGBlueprint.Lib.N56_3FinStrand
import IGBlueprint.Lib.N69_3FinJhl
import IGBlueprint.Lib.N77_3FinSecond
import IGBlueprint.Lib.N79_1FstGen
import IGBlueprint.Lib.N80_4FinChn

/-!
# Piece 15.B4, A: conditional independence

`markov_prod`: if the last data `R` are read from `(U, V)` and a noise which is independent of everything else, if `U` is independent of `(V, R)`, and
the first data `L` are independent of `V`, then `L` is independent of `R`. In 15.B4: `U`, `V` are the two sides of the last ray but one, `L` the
sectors of `U`, and `R` the two sectors of `V`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical unitInterval

namespace MoT.S15B51

section Markov

variable {A B C D W : Type} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace D] [MeasurableSpace W]

/-- `L ∈ A`, `U ∈ B`, `V ∈ C` have the joint law `m`, the noise has the law `ν`, and `R = H((U,V), noise)`. -/
theorem markov_prod {m : Measure (A × B × C)} [IsProbabilityMeasure m] {ν : Measure W} [IsProbabilityMeasure ν] {H : (B × C) × W → D}
    (hH : Measurable H) {κ : Measure (C × D)} [IsProbabilityMeasure κ] {η : Measure B} [IsProbabilityMeasure η]
    (h1 : (m.prod ν).map (fun q => (q.1.2.1, q.1.2.2, H (q.1.2, q.2))) = η.prod κ)
    {α : Measure A} [IsProbabilityMeasure α] {β : Measure C} [IsProbabilityMeasure β]
    (h2 : m.map (fun q => (q.1, q.2.2)) = α.prod β) :
    (m.prod ν).map (fun q => (q.1.1, H (q.1.2, q.2))) = α.prod (κ.map Prod.snd) := by
  have mj : Measurable fun q : (A × B × C) × W => (q.1.2.1, q.1.2.2, H (q.1.2, q.2)) := by fun_prop
  have mac : Measurable fun q : A × B × C => (q.1, q.2.2) := by fun_prop
  -- the law of `(U, V)`
  have hβ : m.map (fun q => q.2.2) = β := by
    have := congrArg (Measure.map Prod.snd) h2
    rwa [Measure.map_map measurable_snd mac, Measure.map_snd_prod, measure_univ, one_smul] at this
  have hsndQ : (m.prod ν).map Prod.fst = m := by rw [Measure.map_fst_prod, measure_univ, one_smul]
  have hκ1 : κ.map Prod.fst = β := by
    have h3 := congrArg (Measure.map fun q : B × C × D => q.2.1) h1
    have e : (fun q : B × C × D => q.2.1) = Prod.fst ∘ Prod.snd := rfl
    rw [Measure.map_map (by fun_prop) mj, e, ← Measure.map_map measurable_fst measurable_snd, Measure.map_snd_prod, measure_univ,
      one_smul] at h3
    rw [← h3, ← hβ, ← hsndQ, Measure.map_map (by fun_prop) measurable_fst, hsndQ]
    rfl
  have hUV : m.map Prod.snd = η.prod β := by
    have h3 := congrArg (Measure.map fun q : B × C × D => (q.1, q.2.1)) h1
    rw [Measure.map_map (by fun_prop) mj] at h3
    have h4 : (η.prod κ).map (fun q : B × C × D => (q.1, q.2.1)) = η.prod (κ.map Prod.fst) := by
      have := Measure.map_prod_map η κ (f := id) measurable_id measurable_fst
      rw [Measure.map_id] at this
      exact this.symm
    rw [h4, hκ1] at h3
    rw [← h3, ← hsndQ, Measure.map_map measurable_snd measurable_fst, hsndQ]
    rfl
  -- rectangles
  refine (Measure.prod_eq fun S T hS hT => ?_).symm
  let t : B × C → ℝ≥0∞ := fun x => ν {w | H (x, w) ∈ T}
  have ht : Measurable t := measurable_measure_prodMk_left (hH hT)
  let ψ : C → ℝ≥0∞ := fun c => ∫⁻ b, t (b, c) ∂η
  have hψ : Measurable ψ := ht.lintegral_prod_left'
  -- the probability of an event of `(L, U, V)` together with `R ∈ T`
  have key : ∀ E : Set (A × B × C), MeasurableSet E → (m.prod ν) {q | q.1 ∈ E ∧ H (q.1.2, q.2) ∈ T} = ∫⁻ x in E, t x.2 ∂m := by
    intro E hE
    have hm : MeasurableSet {q : (A × B × C) × W | q.1 ∈ E ∧ H (q.1.2, q.2) ∈ T} :=
      (measurable_fst hE).inter ((hH.comp (by fun_prop : Measurable fun q : (A × B × C) × W => (q.1.2, q.2))) hT)
    rw [Measure.prod_apply hm, ← lintegral_indicator hE]
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ E
    · rw [indicator_of_mem hx]
      show ν {w | x ∈ E ∧ H (x.2, w) ∈ T} = _
      simp only [hx, true_and]; rfl
    · rw [indicator_of_notMem hx]
      show ν {w | x ∈ E ∧ H (x.2, w) ∈ T} = 0
      simp [hx]
  have hκT : ∀ E : Set C, MeasurableSet E → κ (E ×ˢ T) = ∫⁻ c in E, ψ c ∂β := by
    intro E hE
    have h3 : (η.prod κ) (univ ×ˢ (E ×ˢ T)) = κ (E ×ˢ T) := by rw [Measure.prod_prod, measure_univ, one_mul]
    rw [← h3, ← h1, Measure.map_apply mj (MeasurableSet.univ.prod (hE.prod hT))]
    have e : (fun q : (A × B × C) × W => (q.1.2.1, q.1.2.2, H (q.1.2, q.2))) ⁻¹' (univ ×ˢ (E ×ˢ T)) =
        {q | q.1 ∈ {x : A × B × C | x.2.2 ∈ E} ∧ H (q.1.2, q.2) ∈ T} := by ext q; simp
    have hE' : MeasurableSet {x : B × C | x.2 ∈ E} := measurable_snd hE
    rw [e, key {x : A × B × C | x.2.2 ∈ E} ((measurable_snd.comp measurable_snd) hE)]
    have h4 : ∫⁻ x in {x : A × B × C | x.2.2 ∈ E}, t x.2 ∂m = ∫⁻ x in {x : B × C | x.2 ∈ E}, t x ∂m.map Prod.snd := by
      rw [setLIntegral_map hE' ht measurable_snd]; rfl
    rw [h4, hUV, ← lintegral_indicator hE', lintegral_prod_symm' _ (ht.indicator hE'), ← lintegral_indicator hE]
    refine lintegral_congr fun c => ?_
    by_cases hc : c ∈ E
    · rw [indicator_of_mem hc]
      exact lintegral_congr fun b => indicator_of_mem (s := {x : B × C | x.2 ∈ E}) (a := (b, c)) hc t
    · rw [indicator_of_notMem hc]
      exact (lintegral_congr fun b => indicator_of_notMem (s := {x : B × C | x.2 ∈ E}) (a := (b, c)) hc t).trans lintegral_zero
  -- the conditional probability of `R ∈ T` is a function of `V`
  have hae : t =ᵐ[m.map Prod.snd] fun x => ψ x.2 := by
    refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite ht (hψ.comp measurable_snd) fun F hF _ => ?_
    have h3 : ∫⁻ x in F, t x ∂m.map Prod.snd = (η.prod κ) {q | (q.1, q.2.1) ∈ F ∧ q.2.2 ∈ T} := by
      have hm : MeasurableSet {q : B × C × D | (q.1, q.2.1) ∈ F ∧ q.2.2 ∈ T} :=
        ((by fun_prop : Measurable fun q : B × C × D => (q.1, q.2.1)) hF).inter ((measurable_snd.comp measurable_snd) hT)
      rw [← h1, Measure.map_apply mj hm, setLIntegral_map hF ht measurable_snd]
      exact (key _ (measurable_snd hF)).symm
    have hm : MeasurableSet {q : B × C × D | (q.1, q.2.1) ∈ F ∧ q.2.2 ∈ T} :=
      ((by fun_prop : Measurable fun q : B × C × D => (q.1, q.2.1)) hF).inter ((measurable_snd.comp measurable_snd) hT)
    rw [h3, Measure.prod_apply hm, hUV, ← lintegral_indicator hF,
      lintegral_prod (F.indicator fun x => ψ x.2) ((hψ.comp measurable_snd).indicator hF).aemeasurable]
    refine lintegral_congr fun b => ?_
    have hFb : MeasurableSet (Prod.mk b ⁻¹' F) := measurable_prodMk_left hF
    refine (hκT _ hFb).trans ?_
    rw [← lintegral_indicator hFb]
    rfl
  have mr : Measurable fun q : (A × B × C) × W => (q.1.1, H (q.1.2, q.2)) := by fun_prop
  rw [Measure.map_apply mr (hS.prod hT), Measure.map_apply measurable_snd hT]
  have e1 : (fun q : (A × B × C) × W => (q.1.1, H (q.1.2, q.2))) ⁻¹' (S ×ˢ T) = {q | q.1 ∈ {x : A × B × C | x.1 ∈ S} ∧ H (q.1.2, q.2) ∈ T} := rfl
  have hS' : MeasurableSet {x : A × B × C | x.1 ∈ S} := measurable_fst hS
  have hS'' : MeasurableSet {x : A × C | x.1 ∈ S} := measurable_fst hS
  rw [e1, key _ hS']
  have h5 : ∫⁻ x in {x : A × B × C | x.1 ∈ S}, t x.2 ∂m = ∫⁻ x in {x : A × B × C | x.1 ∈ S}, ψ x.2.2 ∂m :=
    lintegral_congr_ae (ae_restrict_of_ae (ae_of_ae_map measurable_snd.aemeasurable hae))
  have h6 : ∫⁻ x in {x : A × B × C | x.1 ∈ S}, ψ x.2.2 ∂m = ∫⁻ x in {x : A × C | x.1 ∈ S}, ψ x.2 ∂α.prod β := by
    rw [← h2]; exact (setLIntegral_map hS'' (hψ.comp measurable_snd) mac).symm
  have h7 : Prod.snd ⁻¹' T = (univ : Set C) ×ˢ T := by ext q; simp
  have h8 : {x : A × C | x.1 ∈ S} = S ×ˢ univ := by ext q; simp
  rw [h5, h6, h7, hκT _ MeasurableSet.univ, h8, ← Measure.prod_restrict,
    lintegral_prod (fun x : A × C => ψ x.2) (hψ.comp measurable_snd).aemeasurable]
  simp [mul_comm]

/-- **The same for random variables**: `L` and `G = (U, V)` on one space, and an independent noise. -/
theorem markov_law {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure W} [IsProbabilityMeasure ν]
    {L : Ω → A} {G : Ω → B × C} (hL : AEMeasurable L P) (hG : AEMeasurable G P) {H : (B × C) × W → D} (hH : Measurable H) {κ : Measure (C × D)}
    [IsProbabilityMeasure κ] {η : Measure B} [IsProbabilityMeasure η]
    (h1 : (P.prod ν).map (fun q => ((G q.1).1, (G q.1).2, H (G q.1, q.2))) = η.prod κ)
    {α : Measure A} [IsProbabilityMeasure α] {β : Measure C} [IsProbabilityMeasure β] (h2 : P.map (fun ω => (L ω, (G ω).2)) = α.prod β) :
    (P.prod ν).map (fun q => (L q.1, H (G q.1, q.2))) = α.prod (κ.map Prod.snd) := by
  have hLG := hL.prodMk hG
  let K := hLG.mk _
  have hK : Measurable K := hLG.measurable_mk
  have e : ∀ᵐ ω ∂P, (L ω, G ω) = K ω := hLG.ae_eq_mk
  have e' : ∀ᵐ q ∂P.prod ν, (L q.1, G q.1) = K q.1 := Measure.quasiMeasurePreserving_fst.ae e
  have pm : IsProbabilityMeasure (P.map K) := (Measure.isProbabilityMeasure_map_iff hK.aemeasurable).2 inferInstance
  have hm : (P.map K).prod ν = (P.prod ν).map (fun q => (K q.1, q.2)) := by
    have := Measure.map_prod_map P ν hK measurable_id
    rw [Measure.map_id] at this; exact this
  have mK : Measurable fun q : Ω × W => (K q.1, q.2) := (hK.comp measurable_fst).prodMk measurable_snd
  have mj : Measurable fun q : (A × B × C) × W => (q.1.2.1, q.1.2.2, H (q.1.2, q.2)) := by fun_prop
  have mr : Measurable fun q : (A × B × C) × W => (q.1.1, H (q.1.2, q.2)) := by fun_prop
  have mac : Measurable fun q : A × B × C => (q.1, q.2.2) := by fun_prop
  have h := markov_prod (m := P.map K) (ν := ν) hH (κ := κ) (η := η) (α := α) (β := β) ?_ ?_
  · rw [← h, hm, Measure.map_map mr mK]
    exact Measure.map_congr (e'.mono fun q h => by simp only [Function.comp_apply, ← h])
  · rw [← h1, hm, Measure.map_map mj mK]
    exact Measure.map_congr (e'.mono fun q h => by simp only [Function.comp_apply, ← h])
  · rw [← h2, Measure.map_map mac hK]
    exact Measure.map_congr (e.mono fun q h => by simp only [Function.comp_apply, ← h])

end Markov

end MoT.S15B51
