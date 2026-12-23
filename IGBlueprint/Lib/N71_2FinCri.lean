import IGBlueprint.Lib.N71_2FinClo

/-!
# Node 71.2: a criterion for the clock

`clk_of`: the path `X` is given on `[0,∞)` by a change of time `τ`, the value of a cut with the survivor of the time `S` is `S + m`, and at almost every
time the point is in one set of area zero.
-/

set_option autoImplicit false
noncomputable section

open Set MeasureTheory Filter Topology

namespace IGBlueprint.Lib.N71_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N36_2Fin (Past Sv)

/-- The data of a path in its capacity time. -/
structure Par (V : Curve → ℝ) (u : Sph) (X : Curve) (τ : ℝ → ℝ) (m : ℝ) : Prop where
  mono : MonotoneOn τ (Ici 0)
  img : τ '' Ici 0 = Ico 0 1
  tips : ∃ (N : Set ℝ) (Z : Set ℂ), volume N = 0 ∧ Z ⊆ H ∧ volume Z = 0 ∧ ∀ S, 0 ≤ S → S ∉ N → X.run (τ S) ∈ pt '' Z
  val : ∀ S, 0 ≤ S → ∀ B, Nc B → u ∉ B.trace → Sv B.trace u = Sv (Past X (τ S)) u → V B = S + m
  cut : ∀ S, 0 ≤ S → ∃ B, Nc B ∧ u ∉ B.trace ∧ Sv B.trace u = Sv (Past X (τ S)) u

theorem Par.strict {V : Curve → ℝ} {u : Sph} {X : Curve} {τ : ℝ → ℝ} {m : ℝ} (h : Par V u X τ m) : StrictMonoOn τ (Ici 0) := by
  intro s hs t ht hst
  refine lt_of_le_of_ne (h.mono hs ht hst.le) fun e => ?_
  obtain ⟨B, h1, h2, h3⟩ := h.cut s hs
  have h4 := h.val s hs B h1 h2 h3
  have h5 := h.val t ht B h1 h2 (h3.trans (by rw [e]))
  linarith

/-- **The clock from the capacity time.** -/
theorem clk_of {V : Curve → ℝ} {u : Sph} {X : Curve} {τ : ℝ → ℝ} {m : ℝ} (h : Par V u X τ m) : Clk V u X := by
  let q : Ici (0 : ℝ) → Ico (0 : ℝ) 1 := fun s => ⟨τ s, h.img ▸ mem_image_of_mem τ s.2⟩
  have hq : StrictMono q := fun s t hst => h.strict s.2 t.2 hst
  have hs : Function.Surjective q := fun r => by
    obtain ⟨s, hs, e⟩ := h.img.ge r.2
    exact ⟨⟨s, hs⟩, Subtype.ext e⟩
  let e := hq.orderIsoOfSurjective q hs
  have he : ∀ s : Ici (0 : ℝ), e.symm (q s) = s := fun s => e.symm_apply_apply s
  classical
  let c : ℝ → ℝ := fun r => if hr : r ∈ Ico (0 : ℝ) 1 then (e.symm ⟨r, hr⟩ : ℝ) + m else 0
  have hc : ∀ r (hr : r ∈ Ico (0 : ℝ) 1), c r = (e.symm ⟨r, hr⟩ : ℝ) + m := fun r hr => dite_eq_left hr
  have hcτ : ∀ s, 0 ≤ s → c (τ s) = s + m := fun s hs => by
    rw [hc _ (q ⟨s, hs⟩).2]
    exact congrArg (fun x : Ici (0 : ℝ) => (x : ℝ) + m) (he ⟨s, hs⟩)
  have hinv : ∀ r ∈ Ico (0 : ℝ) 1, ∃ s, 0 ≤ s ∧ τ s = r := fun r hr => by
    obtain ⟨s, hs, e⟩ := h.img.ge hr
    exact ⟨s, hs, e⟩
  refine ⟨c, ?_, fun a ha b hb hab => ?_, ?_, fun B h1 h2 r hr h3 => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have h1 : Continuous fun r : Ico (0 : ℝ) 1 => (e.symm r : ℝ) + m := (continuous_subtype_val.comp e.symm.continuous).add continuous_const
    exact h1.congr fun r => (hc r r.2).symm
  · rw [hc a ha, hc b hb]
    exact add_le_add_left (Subtype.coe_le_coe.2 (e.symm.monotone (show (⟨a, ha⟩ : Ico (0 : ℝ) 1) ≤ ⟨b, hb⟩ from hab))) m
  · obtain ⟨N, Z, hN, hZH, hZ, ht⟩ := h.tips
    refine ⟨Z, hZH, hZ, measure_mono_null (t := (fun s => s + m) '' N) ?_ ?_⟩
    · rintro _ ⟨r, ⟨hr, hrZ⟩, rfl⟩
      obtain ⟨s, hs, rfl⟩ := hinv r hr
      rw [hcτ s hs]
      exact mem_image_of_mem _ (by_contra fun hn => hrZ (ht s hs hn))
    · rw [image_add_right, measure_preimage_add_right]; exact hN
  · obtain ⟨s, hs, rfl⟩ := hinv r hr
    rw [hcτ s hs]; exact h.val s hs B h1 h2 h3

end IGBlueprint.Lib.N71_2Fin
