import MoT.Sk11JoinC

/-!
# 13.K, part I: a thick wedge cut along one ray of a fan

* `aux_thick`: above the critical weight the auxiliary law is the wedge law (11.6).
* `cut_ray`: the cut wedge `cutAux γ x (T - x)` from an independent pair of a thick wedge of weight `T` and a fan of weight `T`.
* `ray_cut`: what the hypothesis `Cut γ x (T - x)` says for this pair.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

namespace MoT.S13K

open MoT.Anc MoT.S13F MoT.Sk13

variable {γ : ℝ}

theorem aux_thick (hγ : γ ∈ Ioo 0 2) {w : ℝ} (hw : γ ^ 2 / 2 < w) : auxLaw γ w = wedge γ w :=
  (auxLaw_unique (MoT.Sk11.join_11_6 hγ hw).2.1).symm

theorem rep_thick (hγ : γ ∈ Ioo 0 2) {w : ℝ} (hw : γ ^ 2 / 2 < w) : Represents γ w (rawWedge γ w) :=
  ⟨(measurable_plainBeads γ).aemeasurable, (aux_thick hγ hw).symm⟩

/-- A thick wedge and an independent fan. -/
def pair (γ T : ℝ) : Measure (HField × HField) := (thickField γ T).prod (fanData γ T).law

/-- The wedge with the ray at the position `x`. -/
def withRay (γ T x : ℝ) (ω : HField × HField) : RawChain (Dec hWin 1) := RawChain.single (ω.1, fun _ : Fin 1 => ray γ T x ω.2)

theorem measurable_withRay (hγ : γ ∈ Ioo 0 2) {T x : ℝ} (hx : x ∈ Ioo 0 T) : Measurable (withRay γ T x) := by
  have h1 : Measurable fun ω : HField × HField => (ω.1, fun _ : Fin 1 => ray γ T x ω.2) :=
    measurable_fst.prodMk (measurable_pi_iff.2 fun _ => (measurable_ray hγ hx).comp measurable_snd)
  exact RawChain.measurable_single.comp h1

theorem attach_single (h : HField) (c : ℕ → Fin 1 → Curve) : attach (RawChain.single h, c) = RawChain.single (h, c 0) := by
  funext i
  by_cases hi : i = 0
  · subst hi; rfl
  · simp [attach, RawChain.single, hi]

theorem cut_ray (hγ : γ ∈ Ioo 0 2) {T x : ℝ} (hT : γ ^ 2 / 2 ≤ T) (hx : x ∈ Ioo 0 T) :
    cutAux γ x (T - x) (rawWedge γ T) = (pair γ T).map (withRay γ T x) := by
  have := prob_fan hγ T
  have hg : Measurable fun h : HField => fun _ : Fin 1 => ray γ T x h := measurable_pi_iff.2 fun _ => measurable_ray hγ hx
  have hc : Measurable fun c : Curve => fun _ : Fin 1 => c := measurable_pi_iff.2 fun _ => measurable_id
  have hν : asProb (oneCurve (adjLaw (γ ^ 2) (x - 2) (T - x - 2))) = (fanData γ T).law.map fun h => fun _ : Fin 1 => ray γ T x h := by
    rw [asProb_adjLaw hγ hx.1 (sub_pos.2 hx.2), ← (ray_law hγ hx).2, oneCurve, Measure.map_map hc (measurable_ray hγ hx)]
    rfl
  have he : (Measure.infinitePi fun _ : ℕ => asProb (oneCurve (adjLaw (γ ^ 2) (x - 2) (T - x - 2)))).map (fun c => c 0) =
      asProb (oneCurve (adjLaw (γ ^ 2) (x - 2) (T - x - 2))) := Measure.infinitePi_map_eval _ 0
  have h0 : Measurable fun c : ℕ → Fin 1 → Curve => c 0 := measurable_pi_apply 0
  have hs : Measurable (RawChain.single : HField → RawChain HField) := RawChain.measurable_single
  have hs' : Measurable (RawChain.single : Dec hWin 1 → RawChain (Dec hWin 1)) := RawChain.measurable_single
  unfold cutAux decorate rawWedge pair
  rw [ite_eq_left hT]
  set ν := asProb (oneCurve (adjLaw (γ ^ 2) (x - 2) (T - x - 2))) with hνd
  have e1 : ((thickField γ T).map RawChain.single).prod (Measure.infinitePi fun _ : ℕ => ν) =
      ((thickField γ T).prod (Measure.infinitePi fun _ : ℕ => ν)).map (Prod.map RawChain.single id) := by
    rw [← Measure.map_prod_map _ _ hs measurable_id, Measure.map_id]
  have e2 : (thickField γ T).prod ν = ((thickField γ T).prod (Measure.infinitePi fun _ : ℕ => ν)).map (Prod.map id fun c => c 0) := by
    rw [← Measure.map_prod_map _ _ measurable_id h0, Measure.map_id, he]
  have e3 : (thickField γ T).prod ν = ((thickField γ T).prod (fanData γ T).law).map (Prod.map id fun h => fun _ : Fin 1 => ray γ T x h) := by
    rw [← Measure.map_prod_map _ _ measurable_id hg, Measure.map_id, hν]
  rw [e1, Measure.map_map S15O1.measurable_attach (hs.prodMap measurable_id)]
  have e4 : attach ∘ Prod.map (RawChain.single : HField → RawChain HField) (id : (ℕ → Fin 1 → Curve) → _) =
      (RawChain.single : Dec hWin 1 → _) ∘ Prod.map id fun c => c 0 := funext fun q => attach_single q.1 q.2
  rw [e4, ← Measure.map_map hs' (measurable_id.prodMap h0), ← e2, e3, Measure.map_map hs' (measurable_id.prodMap hg)]
  rfl

/-- **The cut along the ray**: the law of the left part, and the matching. -/
theorem ray_cut (hγ : γ ∈ Ioo 0 2) {T x : ℝ} (hT : γ ^ 2 / 2 < T) (hx : x ∈ Ioo 0 T) (h : Cut γ x (T - x)) :
    HasLawOn (pair γ T) (fun ω => sector γ 0 (withRay γ T x ω)) (auxLaw γ x) ∧
      ∀ᵐ ω ∂pair γ T, ∀ d, IsCut γ (withRay γ T x ω) d → Matches γ (withRay γ T x ω) d := by
  have hr : Represents γ (x + (T - x)) (rawWedge γ T) := by rw [add_sub_cancel]; exact rep_thick hγ hT
  obtain ⟨h1, h2⟩ := h _ hr
  have hm := (measurable_withRay hγ hx).aemeasurable (μ := pair γ T)
  rw [cut_ray hγ hT.le hx] at h1 h2
  refine ⟨?_, (ae_of_ae_map hm h2).mono fun ω h => h.2⟩
  have h3 : AEMeasurable (fun ω => sides γ (withRay γ T x ω)) (pair γ T) := h1.1.comp_aemeasurable hm
  have h4 : (pair γ T).map (fun ω => sides γ (withRay γ T x ω)) = (auxLaw γ x).prod (auxLaw γ (T - x)) := by
    rw [← h1.2]
    exact (AEMeasurable.map_map_of_aemeasurable h1.1 hm).symm
  have : IsProbabilityMeasure (auxLaw γ (T - x)) := by unfold auxLaw cutWedge; infer_instance
  refine ⟨h3.fst, ?_⟩
  have h5 := AEMeasurable.map_map_of_aemeasurable (measurable_fst.aemeasurable (μ := (pair γ T).map fun ω => sides γ (withRay γ T x ω))) h3
  rw [h4, Measure.map_fst_prod, measure_univ, one_smul] at h5
  exact h5.symm

end MoT.S13K
