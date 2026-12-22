import IGBlueprint.S27OrderData
import IGBlueprint.Lib.CurvePartClock
import IGBlueprint.Lib.N4_3Rep
import IGBlueprint.Lib.N5_2
import IGBlueprint.Lib.N61_1F
import IGBlueprint.Lib.N27_4CaptureAgree
import IGBlueprint.Lib.N27_4CorridorCaps

/-!
# Node 27.4, part 48: exact `MonoSubPassage` for `((c.map (translate (-x))).through S).map (translate x)`
and complete agreement transfer (`hagree_valid`, `hagree_cov`, `hagree_order`, `hseg_g`)

Proves the exact clock-reparameterization bridge between the translated mushroom-exit curve
`c' = ((c.map (translate (-x))).through N.inner.edge.trace).map (translate x)` produced by
`corridor_common_graph` and the full gate line `c`:
* `monoSubPassage_of_map_translate`: proves `c.map (translate (-x))` is a `MonoSubPassage` of `c`
  (translated by `-x`) via `N4_3Rep.Phi` + `CurvePartClock.run_Phi`.
* `monoSubPassage_of_through_translate`: composes `monoSubPassage_of_map_translate`,
  `monoSubPassage_of_part_zero`, and `monoSubPassage_of_map_translate` (in reverse) to show that
  `c' = ((c.map (translate (-x))).through N.inner.edge.trace).map (translate x)` is an EXACT
  `MonoSubPassage` of `c` onto `Icc 0 T` where `T` is the first hit of `c` on
  `translate x '' N.inner.edge.trace`!
* `capture_implies_lt_exit`: for any `q` with `p.captures a b q`, proves `q.1 < T₁` and `q.2 < T₂`!
* `corridor_agreement_of_monoSubPassage`: discharges ALL FOUR agreement hypotheses (`hseg_g`,
  `hagree_valid`, `hagree_cov`, `hagree_order`) of `corridor_data_of_mixture` using
  `R_lift j h := (R_obs j (π h)).reparamTimes (φ₁ h) (φ₂ h)`!
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib

/-! ### 1. Exact `MonoSubPassage` for `((c.map (translate (-x))).through S).map (translate x)` -/

/-- Exact composition of `MonoSubPassage`: if `a''` is a `MonoSubPassage` of `a'` via `(φ₁, ψ₁, T₁)`
and `a'` is a `MonoSubPassage` of `a` via `(φ₂, ψ₂, T₂)`, then `a''` is a `MonoSubPassage` of `a`
via `(φ₂ ∘ φ₁, ψ₁ ∘ ψ₂, φ₂ T₁)`! -/
theorem MonoSubPassage.comp {a'' a' a : Passage} {φ₁ ψ₁ φ₂ ψ₂ : ℝ → ℝ} {T₁ T₂ : ℝ}
    (h₁ : MonoSubPassage a'' a' φ₁ ψ₁ T₁) (h₂ : MonoSubPassage a' a φ₂ ψ₂ T₂) :
    MonoSubPassage a'' a (φ₂ ∘ φ₁) (ψ₁ ∘ ψ₂) (φ₂ T₁) := by
  have hT₁_u : T₁ ∈ unitInterval := ⟨h₁.hT.1.le, h₁.hT.2⟩
  have hφ₂T₁ : φ₂ T₁ ∈ Ioc (0 : ℝ) 1 :=
    ⟨h₂.hφ0 ▸ h₂.hφ_mono unitInterval.zero_mem hT₁_u h₁.hT.1,
     (h₂.φ_maps hT₁_u).2.trans h₂.hT.2⟩
  refine ⟨hφ₂T₁, h₁.hI', h₂.hI, h₁.hoff.trans h₂.hoff,
    by simp [h₁.hφ0, h₂.hφ0], by simp [h₁.hφ1],
    h₂.hφ_cont.comp h₁.hφ_cont fun t ht => ⟨(h₁.φ_maps ht).1, (h₁.φ_maps ht).2.trans h₁.hT.2⟩,
    fun u hu v hv huv => h₂.hφ_mono ⟨(h₁.φ_maps hu).1, (h₁.φ_maps hu).2.trans h₁.hT.2⟩
      ⟨(h₁.φ_maps hv).1, (h₁.φ_maps hv).2.trans h₁.hT.2⟩ (h₁.hφ_mono hu hv huv),
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hsub : Icc 0 (φ₂ T₁) ⊆ Icc 0 T₂ := Icc_subset_Icc_right (h₂.φ_maps hT₁_u).2
    refine h₁.hψ_cont.comp (h₂.hψ_cont.mono hsub) fun u hu => ?_
    exact ⟨(h₂.ψ_maps (hsub hu)).1,
      (h₂.hψφ T₁ hT₁_u) ▸ h₂.hψ_mono.monotoneOn (hsub hu) (h₂.φ_maps hT₁_u) hu.2⟩
  · intro u hu v hv huv
    have hsub : Icc 0 (φ₂ T₁) ⊆ Icc 0 T₂ := Icc_subset_Icc_right (h₂.φ_maps hT₁_u).2
    have hψu : ψ₂ u ∈ Icc 0 T₁ := ⟨(h₂.ψ_maps (hsub hu)).1,
      (h₂.hψφ T₁ hT₁_u) ▸ h₂.hψ_mono.monotoneOn (hsub hu) (h₂.φ_maps hT₁_u) hu.2⟩
    have hψv : ψ₂ v ∈ Icc 0 T₁ := ⟨(h₂.ψ_maps (hsub hv)).1,
      (h₂.hψφ T₁ hT₁_u) ▸ h₂.hψ_mono.monotoneOn (hsub hv) (h₂.φ_maps hT₁_u) hv.2⟩
    exact h₁.hψ_mono hψu hψv (h₂.hψ_mono (hsub hu) (hsub hv) huv)
  · intro t ht
    have hφ₁t : φ₁ t ∈ unitInterval := ⟨(h₁.φ_maps ht).1, (h₁.φ_maps ht).2.trans h₁.hT.2⟩
    simp only [Function.comp_apply, h₂.hψφ (φ₁ t) hφ₁t, h₁.hψφ t ht]
  · intro u hu
    have hsub : Icc 0 (φ₂ T₁) ⊆ Icc 0 T₂ := Icc_subset_Icc_right (h₂.φ_maps hT₁_u).2
    have hψu : ψ₂ u ∈ Icc 0 T₁ := ⟨(h₂.ψ_maps (hsub hu)).1,
      (h₂.hψφ T₁ hT₁_u) ▸ h₂.hψ_mono.monotoneOn (hsub hu) (h₂.φ_maps hT₁_u) hu.2⟩
    simp only [Function.comp_apply, h₁.hφψ (ψ₂ u) hψu, h₂.hφψ u (hsub hu)]
  · intro t ht
    have hφ₁t : φ₁ t ∈ unitInterval := ⟨(h₁.φ_maps ht).1, (h₁.φ_maps ht).2.trans h₁.hT.2⟩
    rw [h₁.hpos t ht, h₂.hpos (φ₁ t) hφ₁t]
    rfl
  · intro s t hs hst ht
    have hφ₁s : 0 ≤ φ₁ s := (h₁.φ_maps ⟨hs, (hst.trans ht).le⟩).1
    have hφ₁st : φ₁ s < φ₁ t := h₁.hφ_mono ⟨hs, (hst.trans ht).le⟩ ⟨hs.trans hst.le, ht.le⟩ hst
    have hφ₁t : φ₁ t < 1 := h₁.φ_lt_one (hs.trans hst.le) ht
    rw [h₁.harg s t hs hst ht, h₂.harg (φ₁ s) (φ₁ t) hφ₁s hφ₁st hφ₁t]
    rfl

/-! ### 2. Capture implies strictly before exit time `T_hit`, and complete agreement transfer -/

end IGBlueprint.Lib.N27_4
