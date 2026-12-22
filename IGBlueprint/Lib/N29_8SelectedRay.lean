import IGBlueprint.Lib.N29_8SelectedGff
import IGBlueprint.Lib.N29_8NameField

/-!
# Node 29.8: the field of a fixed name, once the chart and the turn are read on the ground ray

On the event of a name the pulled field is one measurable function of the ground ray and the
ground field, so the conditional field clause averages to the free field of the two cone heights.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N29_8

open IGBlueprint IGBlueprint.Lib

open private liftMap_diff from IGBlueprint.Lib.N29_8NameUnique

variable {Ω : Type} [MeasurableSpace Ω] {p : Seed} {P : Measure Ω} {θ : Fin 2 → ℝ}
  {h : Ω → PlaneField} {γ : Ω → Fin 2 → Ray}

/-- The sheet coordinate of a tagged lens is injective on the half plane. -/
lemma ae_injOn_project (hp : p.good) (hk : p.q < 4) (hg : conicPair p P θ h γ)
    (hd : θ 1 - θ 0 ∈ Ioo 0 (p.r/p.σ)) (i : ℕ) :
    ∀ᵐ x ∂P, ∀ l, Tag p (θ 0) (γ x 0).ground i l → l.valid ∧ InjOn l.project H := by
  filter_upwards [ae_ground_strip (γ := γ) (h := h) hp hk hg hd
    (fun j => ae_sequence hp hk hg j)] with x hsx l htag
  have hinc := htag.1.1
  have hv : l.valid := hinc.1
  obtain ⟨b, hs⟩ := hsx
  have hsub : points l.dom ⊆
      (sheets p (θ 0) (γ x 0).ground 0).gapRegion (sheets p (θ 0) (γ x 0).ground 1) := by
    obtain ⟨z, -, hz⟩ := hinc.2.1
    rw [hz]
    exact connectedComponentIn_subset _ _
  rw [N29_5.gapRegion_eq (N29_5.deckPair_of_strip hs)] at hsub
  obtain ⟨-, hinj, hmaps, -⟩ := liftMap_diff hv
  exact ⟨hv, (N29_5.exp_injOn_gap (N29_5.deckPair_of_strip hs)).comp hinj
    fun z hz => hsub (hmaps hz)⟩

/-- The field of a fixed name, given the chart and the constant of the turn as measurable
functions of the ground ray. -/
theorem selected_gff_of_ray (hp : p.good) (hk : p.q < 4) (hg : conicPair p P θ h γ)
    (hd : θ 1 - θ 0 ∈ Ioo 0 (p.r/p.σ))
    (hb : ∀ᵐ x ∂P, absoluteBanks p (θ 0) (θ 1) (γ x 0).ground
      ((γ x 0).companion (γ x 1)))
    (hf : Conditional P (fun x => (γ x 0).ground)
      (fun x => (γ x 0).groundField p (h x)) (LensFields p (θ 0) (θ 1)))
    {i : ℕ} {E : Set Ω} {c : Ω → Curve} {Y : Ω → HField} (hY : Measurable Y) (hne : P E ≠ 0)
    (hi : ∀ᵐ x ∂P, x ∈ E ↔ ∃ l, Tag p (θ 0) (γ x 0).ground i l)
    (ho : ∀ᵐ x ∂P, ∀ l, Tag p (θ 0) (γ x 0).ground i l →
        c x = l.transit p (θ 1) ((γ x 0).companion (γ x 1)) ∧
        Y x = l.field p (θ 1) ((γ x 0).groundField p (h x)))
    (R : Ray → SphereMap) (t : Ray → ℝ)
    (hR : ∀ z ∈ closure half, Measurable fun a => R a z) (ht : Measurable t)
    (hRt : ∀ᵐ x ∂P, ∀ l, Tag p (θ 0) (γ x 0).ground i l →
      EqOn (R (γ x 0).ground) l.chart (closure half) ∧ t (γ x 0).ground = l.turn 1 2) :
    GFF (normalize (P.restrict E)) Y (coneHeights p ((θ 1 - θ 0)*p.σ)).mean := by
  have : IsProbabilityMeasure P := hg.2.1
  obtain ⟨Ψ, hΨm, hΨe⟩ := exists_fieldMap p (θ 1)
  let R' : Ray → SphereMap := fun a z => if z ∈ closure half then R a z else pt 0
  have hR' : Measurable R' := by
    refine measurable_pi_iff.2 fun z => ?_
    by_cases hz : z ∈ closure half
    · simpa only [R', if_pos hz] using hR z hz
    · simp only [R', if_neg hz]
      exact measurable_const
  let Φ : Ray × PlaneField → HField := fun q => Ψ (R' q.1, t q.1, q.2)
  have hΦ : Measurable Φ :=
    hΨm.comp ((hR'.comp measurable_fst).prodMk
      ((ht.comp measurable_fst).prodMk measurable_snd))
  refine gff_of_ground hf hne hY (namedRays i) (measurableSet_namedRays i) ?_ Φ hΦ ?_
  · filter_upwards [hi, ae_mem_namedRays hp hk hg hd hb i] with x h1 h2
    exact h1.trans h2
  · filter_upwards [hi, ho, hRt, ae_injOn_project hp hk hg hd i] with x h1 h2 h3 h4 hxE
    obtain ⟨l, htag⟩ := h1.1 hxE
    obtain ⟨hv, hinj⟩ := h4 l htag
    obtain ⟨he, htn⟩ := h3 l htag
    have hΦl : ∀ f, Φ ((γ x 0).ground, f) = l.field p (θ 1) f := by
      intro f
      show Ψ (R' (γ x 0).ground, t (γ x 0).ground, f) = _
      rw [htn]
      refine hΨe l hv hinj _ f fun z hz => ?_
      show (if z ∈ closure half then R (γ x 0).ground z else pt 0) = l.chart z
      rw [if_pos hz]
      exact he hz
    refine ⟨⟨l, htag.1, hΦl⟩, ?_⟩
    rw [hΦl]
    exact (h2 l htag).2

end IGBlueprint.Lib.N29_8
