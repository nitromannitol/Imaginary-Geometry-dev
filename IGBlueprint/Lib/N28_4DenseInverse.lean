import IGBlueprint.Lib.N28_4Defs
import IGBlueprint.S26Inverse

/-!
# Node 28.4: inverse recovery from a dense family in the plane

Node 26.3 for an enumeration of the countable family.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N28_4

theorem denseInverse {Ω ι : Type} [MeasurableSpace Ω] {k θ : ℝ} {b : Background}
    {P : Measure Ω} {h : Ω → Fld b.U} [Countable ι] {z : ι → ℂ} {γ : Ω → ι → Ray}
    (hf : SameField b k P z (fun _ => θ) h γ) (hu : b.U = ⊤) (hd : denseList b.U z) :
    Recovers P (fun x => geometries b.U z (γ x)) h := by
  obtain ⟨hk, hb, hp, hh, hs⟩ := id hf
  have hne : Nonempty ι := by
    obtain ⟨w, hw⟩ := hb.2.1.nonempty
    have h1 := closure_nonempty_iff.1 ⟨w, hd.2 hw⟩
    obtain ⟨_, i, -⟩ := h1
    exact ⟨i⟩
  obtain ⟨e, he⟩ := exists_surjective_nat ι
  obtain ⟨r, hr⟩ := he.hasRightInverse
  have hd' : denseList b.U (z ∘ e) := by
    unfold denseList
    rw [he.range_comp]
    exact hd
  have hf' : SameField b k P (z ∘ e) (fun _ => θ) h (fun x n => γ x (e n)) :=
    ⟨hk, hb, hp, hh, fun n => hs (e n)⟩
  obtain ⟨hZ, f, hfm, hfe⟩ :=
    (n26_3 b k P (z ∘ e) θ h (fun x n => γ x (e n)) hd' hf').1 (Or.inl hu)
  have hback : (fun x => geometries b.U z (γ x))
      = fun x i => geometries b.U (z ∘ e) (fun n => γ x (e n)) (r i) := by
    funext x i
    show Ray.geometry b.U (z i) (γ x i) = Ray.geometry b.U (z (e (r i))) (γ x (e (r i)))
    rw [hr i]
  have hfwd : ∀ x, geometries b.U (z ∘ e) (fun n => γ x (e n))
      = fun n => geometries b.U z (γ x) (e n) := fun x => rfl
  refine ⟨?_, fun v => f (fun n => v (e n)), ?_, ?_⟩
  · rw [hback]
    exact (measurable_pi_iff.2 fun i => measurable_pi_apply (r i)).comp_aemeasurable hZ
  · exact hfm.comp (measurable_pi_iff.2 fun n => measurable_pi_apply (e n))
  · filter_upwards [hfe] with x hx
    rw [← hfwd x]
    exact hx

end IGBlueprint.Lib.N28_4
