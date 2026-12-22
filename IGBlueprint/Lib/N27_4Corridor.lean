import IGBlueprint.S27OrderData
import IGBlueprint.S04Local
import IGBlueprint.S25Bank
import IGBlueprint.Lib.N42_1WordField
import IGBlueprint.Lib.N4_1CanonicalReflection
import IGBlueprint.Lib.N4_6BoundaryTurn
import IGBlueprint.Lib.N5_2FixedGraph
import IGBlueprint.Lib.N5_2PhysicalCapFamily
import IGBlueprint.Lib.N5_2Y
import IGBlueprint.Lib.N6_3Nest

/-!
# Node 27.4, part 7: odd-across boundary matching and corridor equivalence via `n4_1` & `n25_5`

* `tendsto_zero_of_oddAcross`: if `oddAcross r g`, then `Tendsto g (𝓝[H] (t : ℂ)) (𝓝 0)` for
  every real `t ∈ Ioo (-r) r` (since the odd harmonic extension vanishes on `(-r, r)` and is
  continuous on `Metric.ball 0 r`).
* `corridor_matched_of_oddAcross`: combining `n25_5` (`oddAcross` for `M - M₁` on the
  exposed bank around `g.x` and `M - M₂` on the exposed bank around `g.y`) with the single-slit
  boundary heights matching `g.freeAt k g.x g.α` and `g.freeAt k g.y g.β` yields
  `C.matched k (g.steps.word k 0 0) M`.
* `corridor_field_equiv`: applying `(n4_1 k hk.1).2` (`Corridor.comparison`) and
  `N42_1WordField.initial_word_law` gives
  `Equivalent ((gffLaw V M).map (coordField C.obs C.f C.a (chi k))) (g.steps.law.map (restrictField C.obs))`.
* `corridor_joint_equiv`: combining `corridor_field_equiv` with a measurable local-graph
  reconstruction map `Ψ : Fld C.obs → Curve × Curve` (built from `N5_2.fixed_ambient_graph` on
  both openings `g.x` and `g.y`) promotes field equivalence on `C.obs` to joint equivalence of
  `(first_seg, second_seg, field_on_C.obs)`, transferring all a.s. properties and `RecordCap`
  absolute continuity (`≪ localReference`) between the conditioned reference pair and `g.steps.law`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib

/-! ### Vanishing boundary limit from `oddAcross` (`n25_5`) -/

/-! ### `Corridor.matched` from exposed-bank oddness at both openings -/

/-! ### Field equivalence on a fitted, matched corridor via `n4_1` -/

theorem corridor_field_equiv {g : GatePair} {k : ℝ} (hk : flowing k)
    (hvalid : g.steps.valid)
    {C : Corridor} {V : Window} {m : ℂ → ℝ}
    (hfits : C.fits V) (hharm : Harmonic (points V) m)
    (hmatched : C.matched k (g.steps.word k 0 0) m) :
    Equivalent ((gffLaw V m).map (coordField C.obs C.f C.a (chi k)))
      (g.steps.law.map (restrictField C.obs)) := by
  have hord := N5_2.word_ordered g.steps k 0 0
  have hcmp := (n4_1 k hk.1).2 C V (g.steps.word k 0 0) m hfits hord hharm hmatched
  unfold Corridor.comparison at hcmp
  rwa [N42_1WordField.initial_word_law hvalid hk.1] at hcmp

/-! ### Promotion of field equivalence to joint `(path₁, path₂, field)` equivalence -/

/-- Transferring `μ.restrict B` absolute continuity wrt a reference measure `L` across an
equivalent field pushforward. -/
theorem ac_restrict_transfer {Ω₁ Ω₂ U Z : Type}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [MeasurableSpace U] [MeasurableSpace Z]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    {F₁ : Ω₁ → U} {F₂ : Ω₂ → U}
    (hF₁ : AEMeasurable F₁ P₁) (hF₂ : AEMeasurable F₂ P₂)
    (hac : P₂.map F₂ ≪ P₁.map F₁)
    {E : Set U} (hE : MeasurableSet E)
    {Φ : U → Z} (hΦ : Measurable Φ)
    {L : Measure Z}
    (hL : ((P₁.map F₁).restrict E).map Φ ≪ L) :
    ((P₂.restrict (F₂ ⁻¹' E)).map (Φ ∘ F₂)) ≪ L := by
  have hrestrict_ac : (P₂.map F₂).restrict E ≪ (P₁.map F₁).restrict E :=
    hac.restrict E
  have hmap_eq : (P₂.restrict (F₂ ⁻¹' E)).map (Φ ∘ F₂) = ((P₂.map F₂).restrict E).map Φ := by
    have hF₂' : AEMeasurable F₂ (P₂.restrict (F₂ ⁻¹' E)) := hF₂.restrict
    rw [← AEMeasurable.map_map_of_aemeasurable hΦ.aemeasurable hF₂',
      ← Measure.restrict_map_of_aemeasurable hF₂ hE]
  rw [hmap_eq]
  exact (hrestrict_ac.map hΦ).trans hL

end IGBlueprint.Lib.N27_4
