import IGBlueprint.Lib.N30_4FinOwRc
import IGBlueprint.Lib.N30_4FinOwSDefs
import IGBlueprint.Lib.N30_4FinCurKno

/-!
# Node 30.4: `OwnRight`

`ownRight`: the own past of a ray of a survey is continuous from the right.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N30_4FinOwR
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N30_4Fin IGBlueprint.Lib.N30_4FinCur IGBlueprint.Lib.N30_2Rec
open IGBlueprint.Lib.N25_1Fin (Rg bg_cases around_top)

variable {n : ℕ} {d : Survey n} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → Fld d.b.U} {γ : Ω → Fin n → Ray}
  {i : Fin n}

/-- The stored ray is the history. -/
theorem eN_hist (g : Fin n → Ray) (t : ℝ) :
    (eN g i (oN d g i t) t).2.2.2 = Ray.history (around d.b.U (d.z i)) (g i) t := by
  have h1 : oN d g i t = if d.b.U = ⊤ then Request.index (n := n) ⟨i, .cut t, true⟩ d.b.U d.z g else 0 := by
    unfold oN Request.origin
    by_cases hU : d.b.U = ⊤ <;> simp [hU]
  rw [h1]
  by_cases hU : d.b.U = ⊤
  · rw [ite_eq_left hU]
    unfold Ray.history
    simp only [ite_eq_left (around_top hU (d.z i))]
    rfl
  · rw [ite_eq_right hU]
    unfold Ray.history
    simp only [ite_eq_right (N27_1Q14.around_proper hU (d.z i))]
    rfl

omit [MeasurableSpace Ω] in
theorem own_entry [NeZero n] (t : ℝ) (x : Ω) :
    (entry (ownPast d γ i t x) 0).2.2.2 = Ray.history (around d.b.U (d.z i)) (γ x i) t := by
  rw [show ownPast d γ i t x = [eN (γ x) i (oN d (γ x) i t) t] from pst_eq t x, ← eN_hist]; rfl

/-- The own past and the history know the same events. -/
theorem own_iff [NeZero n] {t : ℝ} {A : Set Ω} : Known P (observed (ownPast d γ i t)) A ↔
    Known P (observed fun x => Ray.history (around d.b.U (d.z i)) (γ x i) t) A := by
  rw [N21_2FinK.known_iff, N21_2FinK.known_iff]
  constructor
  · rintro ⟨C, hC, h⟩
    refine ⟨(fun y : Ray => ([(i, RayCut.cut t, true, y)] : Reports n)) ⁻¹' C,
      (measurable_single (measurable_const.prodMk (measurable_const.prodMk (measurable_const.prodMk measurable_id)))) hC, ?_⟩
    filter_upwards [h] with x hx
    rw [hx, show ownPast d γ i t x = [eN (γ x) i (oN d (γ x) i t) t] from pst_eq t x, mem_preimage, ← eN_hist]
    rfl
  · rintro ⟨C, hC, h⟩
    refine ⟨(fun L : Reports n => (entry L 0).2.2.2) ⁻¹' C,
      (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_entry 0)))) hC, ?_⟩
    filter_upwards [h] with x hx
    rw [hx, mem_preimage, own_entry]

/-- The history grows. -/
theorem hist_mono (hr : ∀ᵐ x ∂P, Rg d.p (around d.b.U (d.z i)) (γ x i)) {v t : ℝ} (hv : v ≤ t) {A : Set Ω}
    (hA : Known P (observed fun x => Ray.history (around d.b.U (d.z i)) (γ x i) v) A) :
    Known P (observed fun x => Ray.history (around d.b.U (d.z i)) (γ x i) t) A := by
  obtain ⟨C, hC, h⟩ := N21_2FinK.known_iff.1 hA
  refine N21_2FinK.known_iff.2 ⟨(fun y : Ray => (rM d.b.U i (y, v, v)).2.2.2) ⁻¹' C,
    (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp ((measurable_rM _ _).comp
      (measurable_id.prodMk measurable_const))))) hC, ?_⟩
  filter_upwards [h, hr] with x hx hg
  rw [hx, mem_preimage, ← eN_hist (d := d) (γ x) t, eN_eq hg hv hv, eN_hist]

/-- **Step `OwnRight` of 30.4.** -/
theorem ownRight (d : Survey n) : OwnRight d := by
  intro _ Ω _ P h γ hs i T hT hK
  refine ⟨hT, fun t => ?_⟩
  have : NeZero n := ⟨i.pos.ne'⟩
  have hr : ∀ᵐ x ∂P, Rg d.p (around d.b.U (d.z i)) (γ x i) := (ae_rays' hs).mono fun x hx => hx i
  have key : ∀ s > t, Known P (observed fun x => Ray.history (around d.b.U (d.z i)) (γ x i) s) {x | T x ≤ t} := fun s hst => by
    have h1 : {x | T x ≤ t} = ⋂ k : ℕ, {x | T x < min (sq t k) s} := by
      ext x
      simp only [mem_ofPred_eq, mem_iInter]
      refine ⟨fun hx k => lt_min (hx.trans_lt (sq_gt t k)) (hx.trans_lt hst), fun hx => ?_⟩
      by_contra hlt
      obtain ⟨k, hk⟩ := (sq_lt (not_le.1 hlt)).exists
      exact absurd ((hx k).trans_le (min_le_left _ _)) (not_lt.2 hk.le)
    rw [h1]
    exact N21_2Fin.known_iInter fun k => hist_mono hr (min_le_right _ _) (own_iff.1 (hK _))
  rw [own_iff]
  obtain ⟨b, p, z, th⟩ := d
  obtain ⟨hp, -, -, hf⟩ := hs
  change p.good at hp
  change RayFamily b p P z th h γ at hf
  rcases bg_cases hf.1 with ⟨-, U, m, hb, h1, h2, h3⟩ | ⟨-, rfl⟩
  · change b = .proper U m at hb
    subst hb
    have hU : U ≠ ⊤ := by
      rcases bg_cases hf.1 with ⟨hU', -⟩ | ⟨-, hb⟩
      · exact hU'
      · exact absurd hb (by simp [Background.proper, Background.plane])
    exact proper_case hp ⟨h1, h3, hU, h2⟩ (hf.2.2.2.1 i) hr key
  · have := hf.2.1
    obtain ⟨e, I, S⟩ := N30_2FinB2.exists_smp hp hf.2.2.1.1 (hf.2.2.2.1 i)
    have h0 : around ⊤ (z i) = ⊤ := around_top rfl _
    change ∀ s > t, Known P (observed fun x => Ray.history (around ⊤ (z i)) (γ x i) s) _ at key
    show Known P (observed fun x => Ray.history (around ⊤ (z i)) (γ x i) t) _
    rw [h0] at key ⊢
    exact plane_case S key

end IGBlueprint.Lib.N30_4FinOwR
