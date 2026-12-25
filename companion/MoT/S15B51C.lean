import IGBlueprint.Lib.N79_1Transfer
import MoT.S13FD
import MoT.S13FE

/-!
# Piece 15.B4, B: a fan is a Markov chain of rays (from 13.F)

* `fan_project`: a part of the rays of a fan is a fan.
* `fan_random`: given all other rays, the last ray of a fan depends on its neighbour only: it is a function of this neighbour and an independent noise.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical unitInterval

namespace MoT.S15B51

open MoT.S13F (ray pos raysLaw sideRays sideKernel Beyond pos_mem pos_strictMono measurable_ray measurable_sideRays prob_fan given_curves)

attribute [local instance] LQGMetric.standardBorelSpace_distOn N56_3Fin.borel_curve

theorem measurable_rays {γ T : ℝ} (hγ : γ ∈ Ioo 0 2) {J : Type} {x : J → ℝ} (hx : ∀ i, x i ∈ Ioo 0 T) :
    Measurable fun (h : HField) i => ray γ T (x i) h := measurable_pi_iff.2 fun i => measurable_ray hγ (hx i)

/-- **A part of the rays of a fan is a fan**: `v` are the weights between the chosen rays. -/
theorem fan_project {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {n k : ℕ} {w : Fin (n + 1) → ℝ} (hw : ∀ i, 0 < w i) {v : Fin (k + 1) → ℝ} (ι : Fin k → Fin n)
    (hs : ∑ i, v i = ∑ i, w i) (hp : ∀ i, pos v i = pos w (ι i)) : (fanLaw γ w).map (fun c => c ∘ ι) = fanLaw γ v := by
  have hm : Measurable fun c : Fin n → Curve => c ∘ ι := measurable_pi_iff.2 fun i => measurable_pi_apply (ι i)
  rw [S13F.fanLaw_eq, S13F.fanLaw_eq, hs, show pos v = pos w ∘ ι from funext hp]
  unfold S13F.raysLaw
  rw [Measure.map_map hm (measurable_rays hγ (pos_mem hw))]
  rfl

/-- **The last ray depends on its neighbour only**: it is a Borel function `Ψ` of the neighbour and a noise which is independent of all other rays. -/
theorem fan_random {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {m : ℕ} {w : Fin (m + 3) → ℝ} (hw : ∀ i, 0 < w i) {w' : Fin (m + 2) → ℝ}
    (hs : ∑ i, w' i = ∑ i, w i) (hp : ∀ i, pos w' i = pos w i.castSucc) :
    ∃ Ψ : Curve × I → Curve, Measurable Ψ ∧ fanLaw γ w = ((fanLaw γ w').prod (volume : Measure I)).map fun q =>
      Fin.snoc (α := fun _ => Curve) q.1 (Ψ (q.1 (Fin.last m), q.2)) := by
  set T := ∑ i, w i with hT
  have := prob_fan hγ T
  set Q := (fanData γ T).law with hQ
  set k : Fin (m + 2) := (Fin.last m).castSucc with hk
  have hx := pos_mem hw
  have hlast : pos w k < pos w (Fin.last (m + 1)) := pos_strictMono hw (Fin.castSucc_lt_last _)
  have hX : HasLawOn Q (fun ω => ((), ω)) ((Q.map fun _ => ()).prod Q) := by
    refine ⟨by fun_prop, ?_⟩
    rw [Measure.map_const, measure_univ, one_smul, Measure.dirac_prod]
  have hG := given_curves (x := pos w) hγ (hx k) hx .right hX
  -- the last ray, and its sampler
  let e : ({i // Beyond .right (pos w k) (pos w i)} → Curve) → Curve := fun r => r ⟨Fin.last (m + 1), hlast⟩
  have he : Measurable e := measurable_pi_apply _
  have : IsMarkovKernel (sideKernel γ T (pos w k) (pos w) .right) := Kernel.IsMarkovKernel.map _ (measurable_sideRays hγ hx .right)
  let κ : Kernel Curve Curve := (sideKernel γ T (pos w k) (pos w) .right).map e
  have : IsMarkovKernel κ := Kernel.IsMarkovKernel.map _ he
  obtain ⟨f, hf, hfκ⟩ := Kernel.exists_measurable_map_eq_unitInterval κ
  let F : HField → Unit × Curve × ({i // Beyond (Side.right).opp (pos w k) (pos w i)} → Curve) := fun h =>
    ((), ray γ T (pos w k) h, sideRays γ T (pos w k) (pos w) (Side.right).opp h)
  have hF : Measurable F := measurable_const.prodMk ((measurable_ray hγ (hx k)).prodMk (measurable_sideRays hγ hx _))
  have hray : Measurable (ray γ T (pos w (Fin.last (m + 1)))) := measurable_ray hγ (hx _)
  have joint : Q.map (fun h => (F h, ray γ T (pos w (Fin.last (m + 1))) h)) =
      ((Q.map F).prod (volume : Measure I)).map fun z => (z.1, f z.1.2.1 z.2) := by
    have hfz : Measurable fun z : (Unit × Curve × ({i // Beyond (Side.right).opp (pos w k) (pos w i)} → Curve)) × I => f z.1.2.1 z.2 :=
      hf.comp (by fun_prop : Measurable fun z : (Unit × Curve × ({i // Beyond (Side.right).opp (pos w k) (pos w i)} → Curve)) × I =>
        (z.1.2.1, z.2))
    refine Measure.ext_prod fun {A B} hA hB => ?_
    rw [Measure.map_apply (hF.prodMk hray) (hA.prod hB), Measure.map_apply (measurable_fst.prodMk hfz) (hA.prod hB)]
    refine (hG.2.2.2.2 A (e ⁻¹' B) hA (he hB)).trans ?_
    have hm : MeasurableSet ((fun z : (Unit × Curve × ({i // Beyond (Side.right).opp (pos w k) (pos w i)} → Curve)) × I =>
        (z.1, f z.1.2.1 z.2)) ⁻¹' (A ×ˢ B)) := (measurable_fst.prodMk hfz) (hA.prod hB)
    have hκm : Measurable fun z : Unit × Curve × ({i // Beyond (Side.right).opp (pos w k) (pos w i)} → Curve) => κ z.2.1 B :=
      (κ.measurable_coe hB).comp (by fun_prop)
    rw [Measure.prod_apply hm, lintegral_map (measurable_measure_prodMk_left hm) hF, ← lintegral_indicator (hF hA)]
    refine lintegral_congr fun h => ?_
    have h1 : κ (F h).2.1 B = volume {u : I | f (F h).2.1 u ∈ B} := by
      rw [← hfκ]
      exact Measure.map_apply (f := f (F h).2.1) (hf.comp measurable_prodMk_left) hB
    by_cases hh : F h ∈ A
    · rw [indicator_of_mem (show h ∈ F ⁻¹' A from hh)]
      have h2 : Prod.mk (F h) ⁻¹' ((fun z : (Unit × Curve × ({i // Beyond (Side.right).opp (pos w k) (pos w i)} → Curve)) × I =>
          (z.1, f z.1.2.1 z.2)) ⁻¹' (A ×ˢ B)) = {u : I | f (F h).2.1 u ∈ B} := by ext u; simp [hh]
      rw [h2, ← h1]
      exact (Kernel.map_apply' _ he _ hB).symm
    · rw [indicator_of_notMem (show h ∉ F ⁻¹' A from hh)]
      have h2 : Prod.mk (F h) ⁻¹' ((fun z : (Unit × Curve × ({i // Beyond (Side.right).opp (pos w k) (pos w i)} → Curve)) × I =>
          (z.1, f z.1.2.1 z.2)) ⁻¹' (A ×ˢ B)) = ∅ := by ext u; simp [hh]
      rw [h2, measure_empty]
  -- all rays but the last, read from `F`
  have hlt : ∀ i : Fin (m + 1), i ≠ Fin.last m → Beyond (Side.right).opp (pos w k) (pos w i.castSucc) := fun i hi =>
    pos_strictMono hw (Fin.castSucc_lt_castSucc_iff.2 (Fin.lt_last_iff_ne_last.2 hi))
  let g : Unit × Curve × ({i // Beyond (Side.right).opp (pos w k) (pos w i)} → Curve) → Fin (m + 1) → Curve := fun z i =>
    if hi : i = Fin.last m then z.2.1 else z.2.2 ⟨i.castSucc, hlt i hi⟩
  have hg : Measurable g := measurable_pi_iff.2 fun i => by
    by_cases hi : i = Fin.last m
    · simp only [g, hi, dite_true]; fun_prop
    · simp only [g, hi, dite_false]; exact (measurable_pi_apply _).comp (measurable_snd.comp measurable_snd)
  have hgF : ∀ h i, g (F h) i = ray γ T (pos w i.castSucc) h := fun h i => by
    by_cases hi : i = Fin.last m
    · subst hi; simp [g, F, hk]
    · simp only [g, hi, dite_false]; rfl
  have hglast : ∀ z, g z (Fin.last m) = z.2.1 := fun z => by simp [g]
  have hsn : Measurable fun q : (Fin (m + 1) → Curve) × Curve => Fin.snoc (α := fun _ => Curve) q.1 q.2 := by
    refine measurable_pi_iff.2 fun i => ?_
    induction i using Fin.lastCases with
    | last => simp only [Fin.snoc_last]; exact measurable_snd
    | cast i => simp only [Fin.snoc_castSucc]; exact (measurable_pi_apply i).comp measurable_fst
  refine ⟨Function.uncurry f, hf, ?_⟩
  have e1 : fanLaw γ w' = (Q.map F).map g := by
    rw [Measure.map_map hg hF, S13F.fanLaw_eq, hs]
    unfold S13F.raysLaw
    congr 1
    funext h i
    rw [Function.comp_apply, hgF, hp]
  have e2 : fanLaw γ w = (Q.map (fun h => (F h, ray γ T (pos w (Fin.last (m + 1))) h))).map
      fun q => Fin.snoc (α := fun _ => Curve) (g q.1) q.2 := by
    have h3 : Measurable fun q : (Unit × Curve × ({i // Beyond (Side.right).opp (pos w k) (pos w i)} → Curve)) × Curve =>
      Fin.snoc (α := fun _ => Curve) (g q.1) q.2 := hsn.comp ((hg.comp measurable_fst).prodMk measurable_snd)
    rw [Measure.map_map h3 (hF.prodMk hray), S13F.fanLaw_eq]
    unfold S13F.raysLaw
    congr 1
    funext h i
    induction i using Fin.lastCases with
    | last => simp only [Function.comp_apply, Fin.snoc_last]; rfl
    | cast i => simp only [Function.comp_apply, Fin.snoc_castSucc]; rw [hgF]
  have h3 : Measurable fun q : (Unit × Curve × ({i // Beyond (Side.right).opp (pos w k) (pos w i)} → Curve)) × Curve =>
    Fin.snoc (α := fun _ => Curve) (g q.1) q.2 := hsn.comp ((hg.comp measurable_fst).prodMk measurable_snd)
  have hfz : Measurable fun z : (Unit × Curve × ({i // Beyond (Side.right).opp (pos w k) (pos w i)} → Curve)) × I => (z.1, f z.1.2.1 z.2) :=
    measurable_fst.prodMk (hf.comp (by fun_prop :
      Measurable fun z : (Unit × Curve × ({i // Beyond (Side.right).opp (pos w k) (pos w i)} → Curve)) × I => (z.1.2.1, z.2)))
  have h4 : Measurable fun q : (Fin (m + 1) → Curve) × I =>
      Fin.snoc (α := fun _ => Curve) q.1 (Function.uncurry f (q.1 (Fin.last m), q.2)) :=
    hsn.comp (measurable_fst.prodMk (hf.comp (((measurable_pi_apply _).comp measurable_fst).prodMk measurable_snd)))
  have : IsProbabilityMeasure (Q.map F) := (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).2 inferInstance
  have h5 : ((Q.map F).map g).prod (volume : Measure I) = ((Q.map F).prod (volume : Measure I)).map fun z => (g z.1, z.2) := by
    have := Measure.map_prod_map (Q.map F) (volume : Measure I) hg measurable_id
    rw [Measure.map_id] at this
    exact this
  have h6 : Measurable fun z : (Unit × Curve × ({i // Beyond (Side.right).opp (pos w k) (pos w i)} → Curve)) × I => (g z.1, z.2) :=
    (hg.comp measurable_fst).prodMk measurable_snd
  rw [e2, joint, Measure.map_map h3 hfz, e1, h5, Measure.map_map h4 h6]
  congr 1
  funext z
  simp only [Function.comp_apply, hglast]
  rfl

end MoT.S15B51
