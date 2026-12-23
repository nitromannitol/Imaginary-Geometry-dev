import IGBlueprint.Lib.N77_2FinCrv
import IGBlueprint.Lib.N77_2FinRay
import IGBlueprint.Lib.N77_2FinPas
import IGBlueprint.Lib.N5_2

/-! The first clause for one line: if the path of a line below its next
translate, then the chosen ray has all the properties of `stubGeometry'`. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N77_2Fin
open IGBlueprint IGBlueprint.Lib

variable {e : PlaneRay}

theorem trace_prefix (hg : e.generated) (s : ℝ) : (e.prefixTo s).trace = pt '' e.trace s := by
  have h1 : e.prefixTo s = Curve.ofFun fun x => pt (N24_5Ray.arcFun e s x) := by
    unfold PlaneRay.prefixTo N24_5Ray.arcFun
    congr 1; funext x
    split_ifs <;> rfl
  have h2 : ContinuousOn (fun x => pt (N24_5Ray.arcFun e s x)) unitInterval :=
    OnePoint.continuous_coe.comp_continuousOn (N24_5Ray.continuousOn_arcFun hg s)
  rw [h1,N5_2.trace_ofFun h2,←N24_5Ray.image_arcFun e s,image_image]

theorem exterior_prefix (hg : e.generated) (s : ℝ) : closedExterior (e.prefixTo s) = closure (e.domain s) := by
  unfold closedExterior
  rw [trace_prefix hg]
  rfl

/-- The future of a generated ray stays in the closed exterior. -/
theorem future_closure (hg : e.generated) {s t : ℝ} (hst : s ≤ t) : pt (e.η t) ∈ closure (e.domain s) := by
  let v : ℝ≥0 := ⟨t-s,sub_nonneg.2 hst⟩
  have hv : s+(v : ℝ) = t := by change s+(t-s) = t; ring
  have h := (N28_1Fin.step_at hg s v).2.1
  change e.inv s (pt (radialTip (e.inward s).W v)) = _ at h
  rw [hv] at h
  rw [←h]
  have hf := (N24_5Ray.atTip_of_generated hg s).1.1
  exact ArcNonconstancy.mapsTo_closure hf (image_closure_subset_closure_image OnePoint.continuous_coe
    ⟨_,N28_1Fin.tip_closure hg s v,rfl⟩)

theorem Kap.tail {κ : ℝ → ℝ} (h : Kap e κ) (hg : e.generated) (s : ℝ) :
    e.path.run '' Icc (κ s) 1 ⊆ closedExterior (e.prefixTo s) := by
  rw [exterior_prefix hg]
  rintro _ ⟨x,hx,rfl⟩
  rcases hx.2.eq_or_lt with h1 | h1
  · rw [h1,h.run1]
    exact subset_closure (mem_connectedComponentIn fun ⟨z,_,hz⟩ => OnePoint.coe_ne_infty z hz)
  · obtain ⟨t,rfl⟩ := h.onto x ⟨(h.mem s).1.trans_le hx.1,h1⟩
    rw [h.run]
    exact future_closure hg (h.mono.le_iff_le.1 hx.1)

/-- A transient generated ray with banks at its fresh tips. -/
structure Banked (e : PlaneRay) : Prop where
  gen : e.generated
  top : Tendsto e.η atTop (Bornology.cobounded ℂ)
  banks : ∀ t, (∀ u < t, e.η u ≠ e.η t) → e.banksAt t

/-- The chosen ray of the path of a banked ray. -/
theorem Banked.chosen (h : Banked e) {A : Curve} (hA : e.path = A) : let E := coordinateRay' A
    E.generated ∧ Tendsto E.η atTop (Bornology.cobounded ℂ) ∧ E.path = A ∧
      ∀ s, A.times (pt (E.η s)) = {capTime' E A s} → E.banksAt s := by
  refine Classical.epsilon_spec (p := fun e : PlaneRay => e.generated ∧
    Tendsto e.η atTop (Bornology.cobounded ℂ) ∧ e.path = A ∧
      ∀ s, A.times (pt (e.η s)) = {capTime' e A s} → e.banksAt s) ⟨e,h.gen,h.top,hA,fun s hs => ?_⟩
  subst hA
  obtain ⟨κ,hκ⟩ := exists_kap h.gen h.top
  refine h.banks s fun u hu he => ?_
  have h1 : κ u ∈ e.path.times (pt (e.η s)) := ⟨⟨(hκ.mem u).1.le,(hκ.mem u).2.le⟩,by rw [hκ.run,he]⟩
  rw [hs,hκ.capTime_eq] at h1
  exact (hκ.mono hu).ne h1

theorem Banked.stub (h : Banked e) {A : Curve} (hA : e.path = A) : stubGeometry' A := by
  obtain ⟨h1,h2,h3,h4⟩ := h.chosen hA
  obtain ⟨κ,hκ⟩ := exists_kap h1 h2
  have hc : capTime' (coordinateRay' A) A = κ := by
    funext t
    have := hκ.capTime_eq t
    rwa [h3] at this
  refine ⟨h3,h1,fun s => ?_,?_,?_,?_,?_,h4⟩
  · rw [hc]; have := hκ.tail h1 s; rwa [h3] at this
  · rw [hc]; exact hκ.mono
  · rw [hc]; exact hκ.cont
  · rw [hc]; exact hκ.bot
  · rw [hc]; exact hκ.top

end IGBlueprint.Lib.N77_2Fin
