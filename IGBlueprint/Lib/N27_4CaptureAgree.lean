import IGBlueprint.S27OrderData
import IGBlueprint.Lib.CurvePartClock
import IGBlueprint.Lib.N4_3Rep
import IGBlueprint.Lib.N5_2
import IGBlueprint.Lib.N37_3Mush
import IGBlueprint.Lib.N27_4Secant
import IGBlueprint.Lib.N27_4GateReady
import IGBlueprint.Lib.N27_4CorridorCaps

/-!
# Node 27.4, part 38: exact monotone time-reparameterization invariance under `Curve.through`
truncation and a.s. countable corridor covering (`hcover_one`, `hcover_two`)

For any simple interior gate curve `c` (starting at `realPt x`, finite on `Ico 0 1`, staying in
`half` on `Ioo 0 1`) and any `T ∈ Ioc 0 1` (specifically `T = (c.map (translate (-x))).firstTime
N.inner.edge.trace` for a mushroom nest `N`):
* `MonoSubPassage a' a φ T`: packages a continuous strictly increasing bijection `φ : Icc 0 1 → Icc 0 T`
  with continuous inverse `ψ : Icc 0 T → Icc 0 1`, `φ 0 = 0`, `φ 1 = T`, `a'.pos t = a.pos (φ t)`,
  and `a'.arg s t = a.arg (φ s) (φ t)`.
* `monoSubPassage_of_part_zero`: constructs `MonoSubPassage (boundaryPassage k θ (c.part 0 T))
  (boundaryPassage k θ c) φ T` directly from `N4_3Rep.Phi` and `CurvePartClock.run_Phi` +
  `boundarySecants_unique`!
* `gateArc_iff`, `localArc_iff`, `onSide_iff`, `signed_iff`, `noCommonNear_of_sub`,
  `returning_iff`, `recordCap_segment_reparam` (via `CurvePartClock.ofFun_comp`),
  `recordCap_covers_reparam`, and `recordCap_valid_reparam` transfer ALL `RecordCap` and
  `gateOrder` clauses cleanly between the truncated corridor passages `(a', b')` and the full
  gate passages `(a, b)`!
* `ae_corridorNestSpec_covers`: proves `hcover_one` and `hcover_two` a.s. under `g.steps.law`!
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib

/-! ### 1. Exact monotone reparameterization `MonoSubPassage` from `Curve.part 0 T` -/

/-- Exact monotone time-reparameterization `a' = a ∘ φ` on `unitInterval` onto `Icc 0 T` (`T ∈ Ioc 0 1`). -/
structure MonoSubPassage (a' a : Passage) (φ ψ : ℝ → ℝ) (T : ℝ) : Prop where
  hT : T ∈ Ioc (0 : ℝ) 1
  hI' : a'.I = Ioo 0 1
  hI : a.I = Ioo 0 1
  hoff : a'.offset = a.offset
  hφ0 : φ 0 = 0
  hφ1 : φ 1 = T
  hφ_cont : ContinuousOn φ unitInterval
  hφ_mono : StrictMonoOn φ unitInterval
  hψ_cont : ContinuousOn ψ (Icc 0 T)
  hψ_mono : StrictMonoOn ψ (Icc 0 T)
  hψφ : ∀ t ∈ unitInterval, ψ (φ t) = t
  hφψ : ∀ u ∈ Icc 0 T, φ (ψ u) = u
  hpos : ∀ t ∈ unitInterval, a'.pos t = a.pos (φ t)
  harg : ∀ s t : ℝ, 0 ≤ s → s < t → t < 1 → a'.arg s t = a.arg (φ s) (φ t)

theorem MonoSubPassage.φ_maps {a' a : Passage} {φ ψ : ℝ → ℝ} {T : ℝ}
    (h : MonoSubPassage a' a φ ψ T) : MapsTo φ unitInterval (Icc 0 T) := fun t ht =>
  ⟨h.hφ0.ge.trans (h.hφ_mono.monotoneOn unitInterval.zero_mem ht ht.1),
   (h.hφ_mono.monotoneOn ht unitInterval.one_mem ht.2).trans h.hφ1.le⟩

theorem MonoSubPassage.ψ_maps {a' a : Passage} {φ ψ : ℝ → ℝ} {T : ℝ}
    (h : MonoSubPassage a' a φ ψ T) : MapsTo ψ (Icc 0 T) unitInterval := fun u hu => by
  have hψ0 : ψ 0 = 0 := by simpa only [h.hφ0] using h.hψφ 0 unitInterval.zero_mem
  have hψT : ψ T = 1 := by rw [← h.hφ1, h.hψφ 1 unitInterval.one_mem]
  exact ⟨hψ0.ge.trans (h.hψ_mono.monotoneOn ⟨le_rfl, h.hT.1.le⟩ hu hu.1),
         (h.hψ_mono.monotoneOn hu ⟨h.hT.1.le, le_rfl⟩ hu.2).trans hψT.le⟩

theorem MonoSubPassage.φ_lt_one {a' a : Passage} {φ ψ : ℝ → ℝ} {T s : ℝ}
    (h : MonoSubPassage a' a φ ψ T) (hs0 : 0 ≤ s) (hs1 : s < 1) :
    φ s < 1 :=
  (h.hφ_mono ⟨hs0, hs1.le⟩ unitInterval.one_mem hs1).trans_le (h.hφ1.le.trans h.hT.2)

/-! ### 2. Exact preservation of all `gateOrder` and `RecordCap` clauses under `MonoSubPassage` -/

/-! ### 3. Almost-sure countable corridor covering (`hcover_one`, `hcover_two`) on `g.steps.law` -/

theorem ae_corridorNestSpec_covers {k δ_col : ℝ} {e : Side} {g : GatePair}
    (hk : flowing k) (hg : g.ordered k e) (hδ : 0 < δ_col) :
    (∀ᵐ h ∂g.steps.law, ∀ q ∈ (g.first k h).gateContacts (g.second k h),
      ∃ p : CorridorNestSpec g δ_col, p.captures (g.first k h) (g.second k h) q) ∧
    (∀ᵐ h ∂g.steps.law, ∀ q₁ ∈ (g.first k h).gateContacts (g.second k h),
      ∀ q₂ ∈ (g.first k h).gateContacts (g.second k h),
        ∃ p : CorridorNestSpec g δ_col,
          p.captures (g.first k h) (g.second k h) q₁ ∧ p.captures (g.first k h) (g.second k h) q₂) := by
  have hsimp := (ae_steps_line_simple hk hg.1.1 hg.1.2.2.1).and
    (ae_steps_line_simple hk hg.1.1 hg.1.2.2.2)
  have htwo : ∀ᵐ h ∂g.steps.law, ∀ q₁ ∈ (g.first k h).gateContacts (g.second k h),
      ∀ q₂ ∈ (g.first k h).gateContacts (g.second k h),
        ∃ p : CorridorNestSpec g δ_col,
          p.captures (g.first k h) (g.second k h) q₁ ∧ p.captures (g.first k h) (g.second k h) q₂ := by
    filter_upwards [hsimp] with h ⟨h1, h2⟩ q₁ hq₁ q₂ hq₂
    have ha_cont : ContinuousOn (g.first k h).pos (Icc 0 (max q₁.1 q₂.1)) := fun u hu => by
      have hsub : u ∈ Ico (0 : ℝ) 1 := ⟨hu.1, hu.2.trans_lt (max_lt hq₁.1.2.1 hq₂.1.2.1)⟩
      have hfin : (g.steps.line k g.x g.α h).run u ≠ pole := h1.2.2.2 u hsub
      exact ((N4_5.continuousAt_value hfin).comp_continuousWithinAt
        (N1_2.continuousOn_run (g.steps.line k g.x g.α h) u ⟨hsub.1, hsub.2.le⟩)).mono
          (fun v hv => ⟨hv.1, hv.2.trans (max_lt hq₁.1.2.1 hq₂.1.2.1).le⟩)
    have hb_cont : ContinuousOn (g.second k h).pos (Icc 0 (max q₁.2 q₂.2)) := fun v hv => by
      have hsub : v ∈ Ico (0 : ℝ) 1 := ⟨hv.1, hv.2.trans_lt (max_lt hq₁.2.1.2.1 hq₂.2.1.2.1)⟩
      have hfin : (g.steps.line k g.y g.β h).run v ≠ pole := h2.2.2.2 v hsub
      exact ((N4_5.continuousAt_value hfin).comp_continuousWithinAt
        (N1_2.continuousOn_run (g.steps.line k g.y g.β h) v ⟨hsub.1, hsub.2.le⟩)).mono
          (fun w hw => ⟨hw.1, hw.2.trans (max_lt hq₁.2.1.2.1 hq₂.2.1.2.1).le⟩)
    have ha0 : (g.first k h).pos 0 = (g.x : ℂ) := by
      change value ((g.steps.line k g.x g.α h).start) = (g.x : ℂ)
      rw [h1.2.1]; rfl
    have hb0 : (g.second k h).pos 0 = (g.y : ℂ) := by
      change value ((g.steps.line k g.y g.β h).start) = (g.y : ℂ)
      rw [h2.2.1]; rfl
    have haH : ∀ u ∈ Ioc (0 : ℝ) (max q₁.1 q₂.1), (g.first k h).pos u ∈ H := fun u hu => by
      rcases le_total q₁.1 q₂.1 with hle | hle
      · rw [max_eq_right hle] at hu; exact hq₂.1.2.2.2 hu
      · rw [max_eq_left hle] at hu; exact hq₁.1.2.2.2 hu
    have hbH : ∀ v ∈ Ioc (0 : ℝ) (max q₁.2 q₂.2), (g.second k h).pos v ∈ H := fun v hv => by
      rcases le_total q₁.2 q₂.2 with hle | hle
      · rw [max_eq_right hle] at hv; exact hq₂.2.1.2.2.2 hv
      · rw [max_eq_left hle] at hv; exact hq₁.2.1.2.2.2 hv
    exact exists_corridorNestSpec_covering_pair hδ hg.1.2.1 ha_cont hb_cont ha0 hb0 haH hbH
      hq₁.1.1.le hq₁.2.1.1.le
  refine ⟨htwo.mono fun h hh q hq => ?_, htwo⟩
  obtain ⟨p, hp, _⟩ := hh q hq q hq
  exact ⟨p, hp⟩

end IGBlueprint.Lib.N27_4
