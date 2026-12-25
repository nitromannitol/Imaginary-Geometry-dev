import MoT.S07EC

/-!
#, piece 7.5: case 2, one block of the recurrent reverse driver (text 10-reverse, lines 67 to 84)
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real

namespace MoT.S07E

theorem reversed_block_aux {γ w : ℝ} (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) {u : ℝ≥0} (_hu : 0 < u)
    {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ}
    {B U V : ℝ≥0 → Ω → ℝ} {ℓ : Ω → ℝ≥0 → ℝ≥0} {T : Ω → ℝ≥0} (h : Sk07.Block γ w u P 𝓕 B U V ℓ T)
    {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'} {a : Ω' → Stage} {ℓ' : Ω' → ℝ≥0 → ℝ≥0} (ha : Measurable a)
    (hP' : P'.map a = stageLaw (γ ^ 2) (.one .right 0 (w - 2)))
    (hℓ' : ∀ᵐ ω ∂P', Lev.IsClock (Anc8.zeros (a ω)) (ℓ' ω) ∧
      Lev.GapClock (1 / 2 - w / γ ^ 2) (Anc8.zeros (a ω)) (ℓ' ω)) :
    (∀ᵐ ω ∂P, Lev.invL (ℓ ω) u = Lev.invR (ℓ ω) u) ∧
    IdentDistrib (fun ω => (T ω, Sk07.revPath (U · ω) (V · ω) (T ω)))
      (fun ω => (Lev.invR (ℓ' ω) u, Sk07.fwdPath .right (a ω) (Lev.invR (ℓ' ω) u))) P P' := by
  have hγ0 := hγ.1
  have hk : 0 < γ ^ 2 := by positivity
  have hI : w / γ ^ 2 ∈ Ioo (0 : ℝ) (1 / 2) := ⟨div_pos hw hk, by rw [div_lt_iff₀ hk]; linarith⟩
  obtain ⟨𝓖, X, m, hC⟩ := exists_canon hI
  obtain ⟨hz, hrev⟩ := hC.reverse hI u
  have hR := hrev.comp (S07N4.measurable_rebuild γ 1)
  -- the reverse driver
  have hB := (h.driver 0).brown
  obtain ⟨b1, b2⟩ := law_path (S07N4.isBrownianReal_sign hB .right)
  have hrec := rec_of_block h
  have hbc : ∀ᵐ ω ∂P, ((Lev.toC fun t => -Side.right.sign * B t ω : HalfPath) : ℝ≥0 → ℝ) = fun t => -B t ω := by
    filter_upwards [hB.cont] with ω hω
    funext t
    exact (S04L2.toC_apply (f := fun t => -Side.right.sign * B t ω) (continuous_const.mul hω) t).trans (by simp [Side.sign])
  have hpull := hC.pull hI b1 b2 (Y := fun ω => ngap γ (U · ω) (V · ω)) (m := ℓ)
    (by filter_upwards [hrec, hbc] with ω h1 h2; rw [h2]; exact h1.bessel hγ0)
    (by filter_upwards [h.clock] with ω h1; rw [ngap_zero hγ0]; exact h1.2)
  rw [← b2] at hz
  have hz' := ae_of_ae_map b1 hz
  -- the chord
  obtain ⟨β, g1, g2, g3⟩ := exists_stage hγ hw hw' hC
  rw [← hP'] at g1 g2 g3
  have g1' : AEMeasurable (β ∘ a) P' := g1.comp_measurable ha
  have g2' : P'.map (β ∘ a) = wiener := by rw [← AEMeasurable.map_map_of_aemeasurable g1 ha.aemeasurable]; exact g2
  have hbes := hC.bessel.and (hC.time.gaps (by linarith [hI.1]))
  rw [← g2'] at hbes
  have eL : (S07N4.rebuild γ 1 ∘ fwdB X m u) ∘ (fun ω => (Lev.toC fun t => -Side.right.sign * B t ω : HalfPath)) =ᵐ[P]
      fun ω => (T ω, Sk07.revPath (U · ω) (V · ω) (T ω)) := by
    filter_upwards [hrec, hpull, hz', h.label] with ω h1 h2 h3 h4
    have hT : V (T ω) ω = U (T ω) ω := by
      have h5 := h3.2
      rw [← h2.2, ← h4, ← congrFun h2.1 (T ω)] at h5
      have : T ω ∈ {t | ngap γ (U · ω) (V · ω) t = 0} := h5
      rwa [ngap_zero hγ0] at this
    rw [← h1.rebuild_eq hγ0 hT]
    simp only [Function.comp_apply, fwdB]
    rw [← h2.2, ← h4, h2.1]
  have eR : (S07N4.rebuild γ 1 ∘ bwdB X m u) ∘ (β ∘ a) =ᵐ[P']
      fun ω => (Lev.invR (ℓ' ω) u, Sk07.fwdPath .right (a ω) (Lev.invR (ℓ' ω) u)) := by
    filter_upwards [ae_of_ae_map g1' hbes, ae_of_ae_map ha.aemeasurable g3, hℓ'] with ω h1 h2 h3
    have e1 : Anc8.zeros (a ω) = {t | X t (β (a ω)) = 0} := by
      ext t
      show (a ω).V .right 0 t = (a ω).W t ↔ _
      rw [h2.1, h2.2]
      exact chord_gap hγ0 _ t
    have e2 : ℓ' ω = Lev.path m (β (a ω)) := clock_unique (e1 ▸ h3.2) h1.2
    have e3 : Sk07.fwdPath .right (a ω) (Lev.invR (ℓ' ω) u) = fun t =>
        (wP γ (X · (β (a ω))) (min t (Lev.invR (ℓ' ω) u)), oP γ (X · (β (a ω))) (min t (Lev.invR (ℓ' ω) u))) := by
      funext t
      rw [Sk07.fwdPath, h2.1, h2.2]
    rw [e3, e2]
    exact rebuild_chord (x := fun t => X t (β (a ω))) h1.1.1 _
  have mL : AEMeasurable (S07N4.rebuild γ 1 ∘ fwdB X m u) (P.map fun ω => (Lev.toC fun t => -Side.right.sign * B t ω : HalfPath)) := by
    rw [b2]; exact hR.aemeasurable_fst
  have mR : AEMeasurable (S07N4.rebuild γ 1 ∘ bwdB X m u) (P'.map (β ∘ a)) := by rw [g2']; exact hR.aemeasurable_snd
  refine ⟨?_, (mL.comp_aemeasurable b1).congr eL, (mR.comp_aemeasurable g1').congr eR, ?_⟩
  · filter_upwards [hpull, hz'] with ω h1 h2
    rw [h1.2]; exact h2.1
  · rw [← Measure.map_congr eL, ← Measure.map_congr eR, ← AEMeasurable.map_map_of_aemeasurable mL b1,
      ← AEMeasurable.map_map_of_aemeasurable mR g1', b2, g2']
    exact hR.map_eq

open scoped Classical in
/-- **7.5** (lines 67 to 84). For `0 < w < k/2` the inverse local time `T` of a fixed label `u > 0` is almost surely both the left and the right
inverse, and the marked recurrent reverse driver read backwards from `T`, with `T`, has the law of the driver and the force point of the
chord `SLE_k(0; w-2)` stopped at the inverse local time `u` of its own gap, with this time. -/
theorem reversed_block : ∀ {γ w : ℝ} (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) {u : ℝ≥0} (hu : 0 < u)
    {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ}
    {B U V : ℝ≥0 → Ω → ℝ} {ℓ : Ω → ℝ≥0 → ℝ≥0} {T : Ω → ℝ≥0} (h : MoT.Sk07.Block γ w u P 𝓕 B U V ℓ T)
    {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'} {a : Ω' → Stage} {ℓ' : Ω' → ℝ≥0 → ℝ≥0} (ha : Measurable a)
    (hP' : P'.map a = stageLaw (γ ^ 2) (.one .right 0 (w - 2)))
    (hℓ' : ∀ᵐ ω ∂P', Lev.IsClock (Anc8.zeros (a ω)) (ℓ' ω) ∧
      Lev.GapClock (1 / 2 - w / γ ^ 2) (Anc8.zeros (a ω)) (ℓ' ω)),
    (∀ᵐ ω ∂P, Lev.invL (ℓ ω) u = Lev.invR (ℓ ω) u) ∧
    IdentDistrib (fun ω => (T ω, MoT.Sk07.revPath (U · ω) (V · ω) (T ω)))
      (fun ω => (Lev.invR (ℓ' ω) u, MoT.Sk07.fwdPath .right (a ω) (Lev.invR (ℓ' ω) u))) P P' := reversed_block_aux

end MoT.S07E
