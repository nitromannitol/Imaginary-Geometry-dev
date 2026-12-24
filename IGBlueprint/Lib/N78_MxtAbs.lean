import IGBlueprint.Lib.N78_MxtSlt
import IGBlueprint.Lib.N78_MxtStp

/-!
# Node 78.1, `TipStep`: the probability part, free of geometry

`X` the earlier chords, `C` the chord of the lens of the tip, `V` the later chords: independent. `S` the stub, `T` the event that the tip is in the lens, `Y` the
head of `C`. `Mk` lists what the geometry gives: the stub fixes `X` and `Y`, and `X` with a head `Y` fixes the stub of every path whose chord has this head.
Then given the stub the rest of `C` has the slit law, and `V` is fresh.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N78_Mxt

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.StrongMarkov

theorem fac {Ω A B : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace A] [StandardBorelSpace A] [MeasurableSpace B] [StandardBorelSpace B]
    [Nonempty B] {p : Ω → A} (hp : Measurable p) {φ : Ω → B} (hφ : Measurable φ) {E : Set Ω} (hE : MeasurableSet E)
    (h : ∀ x ∈ E, ∀ y ∈ E, p x = p y → φ x = φ y) : ∃ g : A → B, Measurable g ∧ ∀ x ∈ E, φ x = g (p x) := by
  refine AeFactor.exists_factor hp hφ hE (ψ := fun a => if ha : ∃ x ∈ E, p x = a then φ ha.choose else Classical.arbitrary B) fun x hx => ?_
  have ha : ∃ y ∈ E, p y = p x := ⟨x, hx, rfl⟩
  rw [dite_eq_left ha]
  exact h x hx _ ha.choose_spec.1 ha.choose_spec.2.symm

variable {Ω U W : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace U] [StandardBorelSpace U] [MeasurableSpace W]

/-- What the geometry gives, on Borel data. -/
structure Mk (k : ℝ) (w : Word) (M : Measure Ω) (π : Measure W) (X : Ω → U) (C : Ω → Curve) (V : Ω → W) (S Y : Ω → Curve) (T G : Set Ω) : Prop where
  mX : Measurable X
  mC : Measurable C
  mV : Measurable V
  mS : Measurable S
  mY : Measurable Y
  mT : MeasurableSet T
  mG : MeasurableSet G
  aG : ∀ᵐ ω ∂M, ω ∈ G
  law : M.map (fun ω => (X ω, C ω, V ω)) = (M.map X).prod ((chordal k w).prod π)
  hY : ∀ ω ∈ G, ω ∈ T → (Y ω).Prefix (C ω) ∧ Y ω ≠ C ω ∧ 0 < N1_1.Lc (Y ω)
  hT : ∀ ω ∈ G, ∀ ω' ∈ G, ω ∈ T → S ω = S ω' → ω' ∈ T
  g1 : ∀ ω ∈ G, ∀ ω' ∈ G, ω ∈ T → X ω = X ω' → (Y ω).Prefix (C ω') → S ω = S ω'
  g2 : ∀ ω ∈ G, ∀ ω' ∈ G, ω ∈ T → S ω = S ω' → X ω = X ω' ∧ Y ω = Y ω'

namespace Mk

variable {k : ℝ} {w : Word} {M : Measure Ω} [IsProbabilityMeasure M] {π : Measure W} {X : Ω → U} {C : Ω → Curve} {V : Ω → W}
  {S Y : Ω → Curve} {T G : Set Ω} (H : Mk k w M π X C V S Y T G)
include H

theorem exists_code : ∃ D : Set (U × Curve), Code D ∧ (∀ z ∈ D, ∃ ω ∈ G, ω ∈ T ∧ (X ω, Y ω) = z) ∧ ∀ᵐ ω ∂M, ω ∈ T → (X ω, Y ω) ∈ D := by
  have : StandardBorelSpace Curve := N56_3Fin.borel_curve
  have mP : Measurable fun ω => (X ω, Y ω) := H.mX.prodMk H.mY
  have mE := H.mG.inter H.mT
  have h0 : (M.restrict T) (G ∩ T)ᶜ = 0 := by
    rw [measure_eq_zero_iff_ae_notMem, ae_restrict_iff' H.mT]
    filter_upwards [H.aG] with ω h1 h2 h3 using h3 ⟨h1, h2⟩
  have h1 := AeFactor.ae_map_of_image (P := M.restrict T) mP mE h0 (p := fun z => ∃ ω ∈ G, ω ∈ T ∧ (X ω, Y ω) = z) fun ω hω => ⟨ω, hω.1, hω.2, rfl⟩
  set N := toMeasurable ((M.restrict T).map fun ω => (X ω, Y ω)) {z | ¬ ∃ ω ∈ G, ω ∈ T ∧ (X ω, Y ω) = z}
  have mN : MeasurableSet N := measurableSet_toMeasurable _ _
  have hD : ∀ z ∈ Nᶜ, ∃ ω ∈ G, ω ∈ T ∧ (X ω, Y ω) = z := fun z hz => by
    by_contra hn
    exact hz (subset_toMeasurable _ _ hn)
  refine ⟨Nᶜ, ⟨mN.compl, fun z hz => ?_, fun u y y' hy hy' hp => ?_⟩, hD, ?_⟩
  · obtain ⟨ω, h2, h3, rfl⟩ := hD z hz
    exact (H.hY ω h2 h3).2.2
  · obtain ⟨ω, h2, h3, e⟩ := hD _ hy
    obtain ⟨ω', h2', h3', e'⟩ := hD _ hy'
    simp only [Prod.mk.injEq] at e e'
    obtain ⟨e1, rfl⟩ := e
    obtain ⟨e1', rfl⟩ := e'
    exact (H.g2 ω h2 ω' h2' h3 (H.g1 ω h2 ω' h2' h3 (e1.trans e1'.symm) (prefix_trans hp (H.hY ω' h2' h3').1))).2
  · have h2 := ae_iff.1 h1
    rw [← measure_toMeasurable, measure_eq_zero_iff_ae_notMem] at h2
    rw [← ae_restrict_iff' H.mT]
    exact ae_of_ae_map mP.aemeasurable h2

omit [StandardBorelSpace Ω] [StandardBorelSpace U] [IsProbabilityMeasure M] in
/-- The stop reads the head. -/
theorem read {D : Set (U × Curve)} (hD : Code D) {ω : Ω} (hG : ω ∈ G) (hT : ω ∈ T) (h : (X ω, Y ω) ∈ D) :
    (stop D (X ω)).cut (C ω) = Y ω ∧ C ω ∈ (stop D (X ω)).live := by
  obtain ⟨⟨t, ht, e⟩, h2, -⟩ := H.hY ω hG hT
  have h1 : (X ω, (C ω).part 0 t) ∈ D := by rw [e]; exact h
  have e1 : (stop D (X ω)).cut (C ω) = Y ω := by rw [cut_eq, tim_eq hD ht h1, e]
  exact ⟨e1, ⟨t, ht, h1⟩, by rw [e1]; exact h2⟩

omit [StandardBorelSpace Ω] [StandardBorelSpace U] [IsProbabilityMeasure M] in
theorem back {D : Set (U × Curve)} (hD : ∀ z ∈ D, ∃ ω ∈ G, ω ∈ T ∧ (X ω, Y ω) = z) {ω : Ω} (hG : ω ∈ G)
    (h : C ω ∈ (stop D (X ω)).live) : ω ∈ T := by
  obtain ⟨t, ht, h1⟩ := h.1
  obtain ⟨ω', h2, h3, e⟩ := hD _ h1
  simp only [Prod.mk.injEq] at e
  exact H.hT ω' h2 ω hG h3 (H.g1 ω' h2 ω hG h3 e.1 ⟨t, ht, e.2.symm⟩)

end Mk

/-- The laws of cut and tail are one kernel. -/
theorem exists_kap {D : Set (U × Curve)} (hD : Code D) {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered) :
    ∃ κ : Kernel U (Curve × Curve), IsFiniteKernel κ ∧
      ∀ u, κ u = ((chordal k w).restrict (stop D u).live).map fun c => ((stop D u).cut c, (stop D u).tail c) := by
  have := IGBlueprint.Lib.StageLaw.isProbabilityMeasure_chordal hk hw
  have mh : MeasurableSet {z : U × Curve | z.2 ∈ (stop D z.1).hits} := (meas_both hD).1
  have mc := meas_cut hD
  have ml := meas_live mh mc
  have mt : Measurable fun z : U × Curve => z.2.part (tim D z) 1 := by
    have h1 : Measurable fun z : U × Curve => (z.2, tim D z, (1 : ℝ)) := measurable_snd.prodMk ((meas_both hD).2.prodMk measurable_const)
    exact CurveMeas.measurable_part.comp h1
  have mq := mc.prodMk mt
  refine ⟨((Kernel.id ×ₖ Kernel.const U (chordal k w)).restrict ml).map fun z => ((stop D z.1).cut z.2, z.2.part (tim D z) 1),
    Kernel.IsFiniteKernel.map _ _, fun u => ?_⟩
  have mu : Measurable fun c : Curve => (u, c) := measurable_prodMk_left
  rw [Kernel.map_apply _ mq, Kernel.restrict_apply, Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply, Measure.dirac_prod,
    Measure.restrict_map mu ml, Measure.map_map mq mu]
  refine Measure.map_congr ?_
  have h2 := ae_restrict_mem (μ := chordal k w) (measurableSet_live (stop_valid hD u))
  filter_upwards [h2] with c hc
  exact Prod.ext rfl (stop_tail hD hc.1).symm

end IGBlueprint.Lib.N78_Mxt
