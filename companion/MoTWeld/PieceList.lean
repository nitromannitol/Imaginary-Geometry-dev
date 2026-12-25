import MoTWeld.Defs
import MoT.S08S1

/-!
# The components of the complement of the curve, listed measurably

`measurableList`: the components, their charts and the times of their banks can be listed as measurable functions of the curve. Off the closed
half-plane the charts take the value `∞`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint IGBlueprint.Lib MoT.S08S1
open scoped Real Classical

namespace MoT.Weld.SlitPieces

open MoT.Anc MoT.S13C0 MoT.S05M2

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

/-- **The measurable list of the components** with their charts, the times of their banks and the order. The charts are `∞` off the closed
half-plane, because a bead reads them after a random translation of the strip. -/
theorem measurableList :
    ∀ (γ : ℝ) (ν : Measure Curve), IsProbabilityMeasure ν → (∀ᵐ c ∂ν, S13C0.OnceDense c) →
    ∃ E : Curve → ℕ → Option (ℝ × Piece),
      (∀ m, MeasurableSet {c | (E c m).isSome}) ∧ (∀ m, Measurable fun c => ((E c m).map Prod.fst).getD 0) ∧
      (∀ m x, Measurable fun c => (((E c m).map Prod.snd).getD default).F x) ∧
      (∀ m s x, 0 < x → Measurable fun c => (((E c m).map Prod.snd).getD default).u s x) ∧
      (∀ c m x, (E c m).isSome → x ∉ closure half → (((E c m).map Prod.snd).getD default).F x = pole) ∧
      (Measurable fun q : PlaneField × Curve => (Sk16.slitList γ q.1 (E q.2)).out) ∧
      ∀ᵐ c ∂ν, ∀ h : PlaneField, IsSlitCut γ (h, fun _ => c) (Sk16.slitList γ h (E c)) := by
  intro γ ν _ h
  let S : Set Curve := (toMeasurable ν {c | ¬ OnceDense c})ᶜ
  have hS : MeasurableSet S := (measurableSet_toMeasurable _ _).compl
  have hO : ∀ c ∈ S, OnceDense c := fun c hc => by_contra fun h1 => hc (subset_toMeasurable _ _ h1)
  have hSν : ∀ᵐ c ∂ν, c ∈ S := by
    rw [ae_iff]
    have e1 : {c | c ∉ S} = toMeasurable ν {c | ¬ OnceDense c} := by ext c; simp [S]
    rw [e1, measure_toMeasurable]; exact h
  let e : ℕ → ℂ := TopologicalSpace.denseSeq ℂ
  have he : DenseRange e := TopologicalSpace.denseRange_denseSeq ℂ
  choose A g hA hg h1 h2 using fun n => exists_reader e n hS hO
  let E : Curve → ℕ → Option (ℝ × Piece) := fun c m => if c ∈ A m then some ((g m c).2.2 .left 0, mkPiece c (e m) (g m c)) else none
  have evalIn : ∀ {c m}, c ∈ A m → E c m = some ((g m c).2.2 .left 0, mkPiece c (e m) (g m c)) := fun h => ite_eq_left h
  have evalOff : ∀ {c m}, c ∉ A m → E c m = none := fun h => ite_eq_right h
  have hsome : ∀ {c m}, (E c m).isSome → c ∈ A m := fun {c m} h3 => by
    by_contra h4; rw [evalOff h4] at h3; exact absurd h3 (by simp)
  have mv : ∀ m s t, Measurable fun c => (g m c).2.2 s t := fun m s t => (meas_v s t).comp (hg m)
  refine ⟨E, fun m => ?_, fun m => ?_, fun m x => ?_, fun m s x _ => ?_, fun c m x h3 hx => ?_, measurable_pi_iff.2 fun m => ?_, ?_⟩
  · convert hA m using 1
    ext c
    exact ⟨fun h3 => hsome h3, fun h3 => by show (E c m).isSome; rw [evalIn h3]; rfl⟩
  · exact meas_ite (hA m) (mv m .left 0) (measurable_const (a := (0 : ℝ))) (fun c h3 => by rw [evalIn h3]; rfl) fun c h3 => by rw [evalOff h3]; rfl
  · have m1 : Measurable fun c => S08S1.ext (g m c).2.1 x := by
      by_cases hx : x ∈ closure half
      · have e1 : (fun c => S08S1.ext (g m c).2.1 x) = fun c => (g m c).2.1 ⟨x, hx⟩ := funext fun c => S08S1.ext_eq _ ⟨x, hx⟩
        rw [e1]; exact (meas_g ⟨x, hx⟩).comp (hg m)
      · have e1 : (fun c => S08S1.ext (g m c).2.1 x) = fun _ => pole := funext fun c => by unfold S08S1.ext; exact dite_eq_right hx
        rw [e1]; exact measurable_const
    exact meas_ite (hA m) m1 (measurable_const (a := x)) (fun c h3 => by rw [evalIn h3]; rfl) fun c h3 => by rw [evalOff h3]; rfl
  · exact meas_ite (hA m) (mv m s (tm x)) (measurable_const (a := (0 : ℝ))) (fun c h3 => by rw [evalIn h3]; rfl) fun c h3 => by rw [evalOff h3]; rfl
  · rw [evalIn (hsome h3)]
    show S08S1.ext (g m c).2.1 x = pole
    unfold S08S1.ext; exact dite_eq_right hx
  · -- the chart, continued by the identity where there is no piece
    let F : Curve → ℂ → ℂ := fun c => if c ∈ A m then localCoord (S08S1.ext (g m c).2.1) else id
    have hF : ∀ c, Conf (F c) hWin ⊤ := fun c => by
      by_cases h3 : c ∈ A m
      · have hp := (h1 m c h3).2.isPiece
        have hU : pole ∉ (mkPiece c (e m) (g m c)).U := by rintro ⟨z, -, h⟩; exact OnePoint.coe_ne_infty z h
        obtain ⟨-, d1, b1⟩ := chart_fin (hp.2 .left).1 hU
        have e1 : F c = localCoord (S08S1.ext (g m c).2.1) := ite_eq_left h3
        rw [e1]
        exact ⟨d1, b1.injOn, fun _ _ => trivial⟩
      · have e1 : F c = id := ite_eq_right h3
        rw [e1]
        exact ⟨differentiableOn_id, injOn_id _, fun _ _ => trivial⟩
    have mF : ∀ z ∈ points hWin, Measurable fun c => F c z := fun z hz => by
      have hx : pt z ∈ closure half := subset_closure ⟨z, hz, rfl⟩
      refine meas_ite (hA m) (N34_4.OfChordMeas.measurable_value.comp ((meas_g ⟨pt z, hx⟩).comp (hg m))) (measurable_const (a := z))
        (fun c h3 => ?_) fun c h3 => ?_
      · have e1 : F c = localCoord (S08S1.ext (g m c).2.1) := ite_eq_left h3
        rw [e1]; exact congrArg value (S08S1.ext_eq _ ⟨pt z, hx⟩)
      · have e1 : F c = id := ite_eq_right h3
        rw [e1]; rfl
    have m1 := S05M6.measurable_chg_family γ hF mF
    refine meas_ite (measurable_snd (hA m)) (measurable_some.comp (((mv m .left 0).comp measurable_snd).prodMk m1))
      (measurable_const (a := none)) (fun q h3 => ?_) fun q h3 => ?_
    · have h4 : q.2 ∈ A m := h3
      have e1 : F q.2 = localCoord (S08S1.ext (g m q.2).2.1) := ite_eq_left h4
      show (E q.2 m).map (fun x => (x.1, chg γ hWin (localCoord x.2.F) q.1)) = _
      rw [evalIn h4, Function.comp_apply, e1]; rfl
    · have h4 : q.2 ∉ A m := h3
      show (E q.2 m).map (fun x => (x.1, chg γ hWin (localCoord x.2.F) q.1)) = _
      rw [evalOff h4]; rfl
  · filter_upwards [hSν] with c hc h
    have hout : ∀ {m}, ((E c m).map fun x => (x.1, chg γ hWin (localCoord x.2.F) h)).isSome → c ∈ A m := fun {m} h3 =>
      hsome (by simpa using h3)
    have hpc : ∀ {m}, c ∈ A m → ((E c m).map Prod.snd).getD default = mkPiece c (e m) (g m c) := fun h3 => by rw [evalIn h3]; rfl
    refine ⟨fun m l' g' h3 => ?_, fun m m' h3 h4 _ hU => ?_, fun i l h' c' h3 p hp => ?_, fun m m' h3 h4 => ?_⟩
    · have h4 : c ∈ A m := hout (m := m) (by show Option.isSome _; rw [show (E c m).map _ = _ from h3]; rfl)
      refine ⟨0, h, fun _ => c, rfl, ?_, ?_⟩
      · show IsPiece planeRegion _ (((E c m).map Prod.snd).getD default)
        rw [hpc h4]; exact (h1 m c h4).2.isPiece
      · show g' = chg γ hWin (localCoord (((E c m).map Prod.snd).getD default).F) h
        have h5 : (E c m).map (fun x => (x.1, chg γ hWin (localCoord x.2.F) h)) = some (l', g') := h3
        rw [evalIn h4, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h5
        rw [hpc h4, ← h5.2]
    · have a3 := hout h3
      have a4 := hout h4
      have hU' : (((E c m).map Prod.snd).getD default).U = (((E c m').map Prod.snd).getD default).U := hU
      rw [hpc a3, hpc a4] at hU'
      have h5 : points (cpt (off c) (e m)) = points (cpt (off c) (e m')) := image_injective.2 OnePoint.coe_injective hU'
      have k3 := (h1 m c a3).2.lead
      have k4 := (h1 m' c a4).2.lead
      exact (existsUnique_lead he k3.1).unique ⟨k3, mem_cpt k3.1⟩ ⟨k4, h5 ▸ mem_cpt k3.1⟩
    · obtain ⟨rfl, h4⟩ := single_eq h3
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h4
      obtain ⟨z, hz, hU⟩ := (isComp_iff (c := c)).1 hp.1
      obtain ⟨m, ⟨hm, hzm⟩, -⟩ := existsUnique_lead he hz
      have h5 : p.U = pt '' points (cpt (off c) (e m)) := by
        rw [cpt_eq hzm]; exact hU
      obtain ⟨d, hd⟩ := exists_code (hO c hc) hp hm h5
      have h6 := h2 m c hc d hd
      refine ⟨m, ?_, rfl, ?_⟩
      · show ((E c m).map _).isSome
        rw [evalIn h6]; rfl
      · show (((E c m).map Prod.snd).getD default).U = _
        rw [hpc h6, h5]; rfl
    · have a3 := hout h3
      have a4 := hout h4
      have hlab : ∀ {m}, c ∈ A m → lab (fun m => (E c m).map fun x => (x.1, chg γ hWin (localCoord x.2.F) h)) m =
          (((E c m).map Prod.snd).getD default).a .left := fun {m} h5 => by
        rw [hpc h5]; simp only [lab, evalIn h5]; rfl
      show lab (fun m => (E c m).map fun x => (x.1, chg γ hWin (localCoord x.2.F) h)) m <
          lab (fun m => (E c m).map fun x => (x.1, chg γ hWin (localCoord x.2.F) h)) m' ↔ lab _ 0 < lab _ 0 ∨
        ((0 : ℕ) = 0 ∧ (((E c m).map Prod.snd).getD default).a .left < (((E c m').map Prod.snd).getD default).a .left)
      rw [hlab a3, hlab a4]
      simp

end MoT.Weld.SlitPieces
