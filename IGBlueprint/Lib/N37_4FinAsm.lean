import IGBlueprint.Lib.N37_4FinPos
import IGBlueprint.Lib.N37_4FinKer
import IGBlueprint.Lib.N29_8FinLens
import IGBlueprint.Lib.N2_3Restrict
import IGBlueprint.Lib.N30_2PatchReplay
import IGBlueprint.Lib.N26_1FinRead

/-!
# Node 37.4: the assembly

`Fibre.system`: in one good fibre the steps give `SlitFace.system`. `n37_4_from`: the frozen statement from the steps.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint IGBlueprint.Lib.N22_1Fin

/-- The response maps on patches. -/
def pick (G : (C : Window) → Fld C → Response) (C : Window) (x : Patch) : Response :=
  if h : x.dom = C then G C (h ▸ x.h) else default

theorem pick_eq (G : (C : Window) → Fld C → Response) {U : Window} (C : Window) (h : Fld U) :
    SlitFace.response (pick G) C h = G C (restrictField C h) := by
  unfold SlitFace.response pick
  rw [dite_eq_left (rfl : (⟨C, restrictField C h⟩ : Patch).dom = C)]

namespace Fibre

variable {p : Seed} {U : Window} {a : Ray} {D₀ : Window → SlitFace} {J : Measure (MaxPair U)}
  {G : (C : Window) → Fld C → Response} (F : Fibre p U a D₀ J G)
include F

omit F in
theorem follows {y : MaxPair U} (h1 : Passes U a y.1 D₀)
    (h2 : ∀ C, Face U a C → Enters U y.1 C → resp U y.1 C = G C (restrictField C y.2))
    (h3 : ∀ C, Face U a C → (Enters U y.1 C ↔
      ∀ V, Face U a V → (D₀ V).inOrder (D₀ C) → (G V (restrictField V y.2)).closed = true)) :
    SlitFace.follows a y.1 D₀ (fun C => SlitFace.response (pick G) C y.2) U := by
  refine ⟨h1.escapes, h1.dense, fun C hC => ⟨?_, fun h => ?_, fun V hV hCV => h1.order C V hC hV hCV⟩⟩
  · simp only [pick_eq]
    exact h3 C hC
  · show Ray.recordsFace U y.1 C (SlitFace.response (pick G) C y.2)
    rw [pick_eq, ← h2 C hC h]
    exact h1.records C hC h

/-- **The geometry of the second ray is read from the parts.** -/
theorem recovers (hstd : StdAe J) (hr : ∀ C, Face U a C → Measurable fun h : Fld U => restrictField C h)
    (hgeo : ∀ᵐ y ∂J, geo U y.1 = Ray.geometry U 0 y.1) {E : Set Ray} (hE : ∀ᵐ y ∂J, y.1 ∈ E)
    (hjoin : ∀ q ∈ E, ∀ q' ∈ E, (∀ C, Face U a C → (Enters U q C ↔ Enters U q' C)) →
      (∀ C, Face U a C → Enters U q C → resp U q C = resp U q' C) → Ray.geometry U 0 q = Ray.geometry U 0 q') :
    Recovers J (fun x C => if IsComp (points U \ Ray.rangeAt U 0 a) (points C) then SlitFace.response (pick G) C x.2 else default)
      (Ray.geometry U 0 ∘ Prod.fst) := by
  have := F.prob
  obtain ⟨e, he⟩ := ((faces_countable U a).insert ⊤).exists_eq_range (insert_nonempty _ _)
  have hm : ∀ C, Measurable fun y : MaxPair U =>
      if IsComp (points U \ Ray.rangeAt U 0 a) (points C) then SlitFace.response (pick G) C y.2 else default := fun C => by
    by_cases hC : Face U a C
    · have h1 : (fun y : MaxPair U => if IsComp (points U \ Ray.rangeAt U 0 a) (points C) then
          SlitFace.response (pick G) C y.2 else default) = fun y => G C (restrictField C y.2) := by
        funext y; rw [ite_eq_left (show IsComp _ _ from hC), pick_eq]
      rw [h1]
      exact (F.readG C hC).comp ((hr C hC).comp measurable_snd)
    · have h1 : (fun y : MaxPair U => if IsComp (points U \ Ray.rangeAt U 0 a) (points C) then
          SlitFace.response (pick G) C y.2 else default) = fun _ => default := by
        funext y; rw [ite_eq_right (show ¬ IsComp _ _ from hC)]
      rw [h1]; exact measurable_const
  let R : MaxPair U → Window → Response := fun x C =>
    if IsComp (points U \ Ray.rangeAt U 0 a) (points C) then SlitFace.response (pick G) C x.2 else default
  have hR : Measurable R := measurable_pi_iff.2 hm
  have hgm : AEMeasurable (fun y : MaxPair U => Ray.geometry U 0 y.1) J :=
    ((measurable_geo U).comp measurable_fst).aemeasurable.congr hgeo
  have hgood : ∀ᵐ y ∂J, y ∈ {y : MaxPair U | y.1 ∈ E ∧
      (∀ C, Face U a C → Enters U y.1 C → resp U y.1 C = G C (restrictField C y.2)) ∧
      ∀ C, Face U a C → (Enters U y.1 C ↔
        ∀ V, Face U a V → (D₀ V).inOrder (D₀ C) → (G V (restrictField V y.2)).closed = true)} := by
    filter_upwards [hE, F.ae_read, F.enters_iff] with y h1 h2 h3 using ⟨h1, h2, h3⟩
  obtain ⟨g, hg, hge⟩ := N26_1Fin.inj_factor hstd (F := fun y n => R y (e n))
    (measurable_pi_iff.2 fun n => hm (e n)).aemeasurable hgm (c := id) (d := id) measurable_id measurable_id
    (ae_of_all _ fun _ => rfl) hgood (fun y hy y' hy' h => by
      have h1 : ∀ C, Face U a C → G C (restrictField C y.2) = G C (restrictField C y'.2) := fun C hC => by
        have h2 : C ∈ range e := he ▸ mem_insert_of_mem _ hC
        obtain ⟨n, rfl⟩ := h2
        have h3 := congrFun h n
        simp only [R] at h3
        rwa [ite_eq_left (show IsComp _ _ from hC), ite_eq_left (show IsComp _ _ from hC), pick_eq, pick_eq] at h3
      have h2 : ∀ C, Face U a C → (Enters U y.1 C ↔ Enters U y'.1 C) := fun C hC => by
        rw [hy.2.2 C hC, hy'.2.2 C hC]
        exact forall_congr' fun V => forall_congr' fun hV => by rw [h1 V hV]
      exact hjoin _ hy.1 _ hy'.1 h2 fun C hC h3 => by
        rw [hy.2.1 C hC h3, hy'.2.1 C hC ((h2 C hC).1 h3), h1 C hC])
  exact ⟨hR.aemeasurable, fun r => g fun n => r (e n), hg.comp (measurable_pi_iff.2 fun n => measurable_pi_apply (e n)),
    hge.mono fun y hy => hy.symm⟩

/-- **The independence of the responses together with the fields.** -/
theorem indep_read (_hr : ∀ C, Face U a C → Measurable fun h : Fld U => restrictField C h) (n : ℕ) (C : Fin n → Window)
    (hC : Function.Injective C) (hf : ∀ i, Face U a (C i)) : iIndepFun (fun i => SlitFace.read (pick G) (C i)) J := by
  have h1 := F.indep n C hC hf
  have h2 := h1.comp (fun i (k : Fld (C i)) => (G (C i) k, (⟨C i, k⟩ : Patch)))
    fun i => (F.readG _ (hf i)).prodMk (N30_2PatchReplay.measurable_patch_mk (C i))
  have e : (fun i => SlitFace.read (U := U) (pick G) (C i)) =
      fun i => (fun k : Fld (C i) => (G (C i) k, (⟨C i, k⟩ : Patch))) ∘ fun y : MaxPair U => restrictField (C i) y.2 := by
    funext i y
    show (SlitFace.response (pick G) (C i) y.2, _) = _
    rw [pick_eq]; rfl
  rw [e]; exact h2

end Fibre

end IGBlueprint.Lib.N37_4Fin
