import IGBlueprint.Lib.N8_2Split

/-!
# Node 8.2, C1: the downward comparison from couplings of the downward noise (rows 15-18)

IG.tex 3263-3298 compares the downward laws of matched records "first for fixed common record and
then by bounded convergence". The downward kernel of a record is the law of a reading `Φ (l, y)` of
the record `l` and the downward noise `y`, with noise law the field of the pass word of `l`
(`N8_2Down.readKernel`). The rows C3-C6 of the trace do not compare the two kernels directly: they
produce a **coupling of the two noise fields** under which the two readings stay `ε`-close except on
mass `ε`. These rows are:

* C3 (row 15): the incident charts of matched upward arcs converge;
* C4 (row 16): the drifts of the extra top mark are dropped by a bounded Girsanov change;
* C5 (row 17): thresholds and relaunches agree (8.1);
* C6 (row 18): the hull displacement is `O(δ)` (`N8_2Hull`).

This module states that premise as `DownCouple k Φ M` and proves the reduction:

* `near_map_of_coupling`: a coupling `J` of `μ` and `ν` gives `Near ρ (J {ρ ≤ dist (f ·.1) (g ·.2)})`
  between the images `μ.map f` and `ν.map g`. The bad set need not be measurable, because only the
  outer measure of `J` is used;
* `downMatch_of_couple`: `DownCouple k Φ M → DownMatch k (readKernel k Φ) M`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N8_2DownCouple

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N8_2Down IGBlueprint.Lib.N8_2Split

section Generic

variable {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- **Images of a coupling are near** within `ρ`, up to the (outer) mass of the pairs whose images
are `ρ`-far. -/
theorem near_map_of_coupling {H : Type} [MeasurableSpace H] {J : Measure (H × H)}
    {μ ν : Measure H} (h1 : J.map Prod.fst = μ) (h2 : J.map Prod.snd = ν) {f g : H → X}
    (hf : Measurable f) (hg : Measurable g) (ρ : ℝ) :
    N8_2Prox.Near ρ (J {p | ρ ≤ dist (f p.1) (g p.2)}) (μ.map f) (ν.map g) := by
  intro B hB
  subst h1
  subst h2
  have hT : MeasurableSet (thickening ρ B) := isOpen_thickening.measurableSet
  rw [Measure.map_apply hf hB, Measure.map_apply measurable_fst (hf hB),
    Measure.map_apply hg hT, Measure.map_apply measurable_snd (hg hT)]
  have hsub : Prod.fst ⁻¹' (f ⁻¹' B) ⊆
      Prod.snd ⁻¹' (g ⁻¹' thickening ρ B) ∪ {p : H × H | ρ ≤ dist (f p.1) (g p.2)} := by
    intro p hp
    by_cases hd : ρ ≤ dist (f p.1) (g p.2)
    · exact Set.mem_union_right _ (show p ∈ {p : H × H | ρ ≤ dist (f p.1) (g p.2)} from hd)
    · have hd' : dist (g p.2) (f p.1) < ρ := by
        rw [dist_comm]
        exact not_le.1 hd
      exact Set.mem_union_left _ (Set.mem_preimage.2 (Set.mem_preimage.2
        (mem_thickening_iff.2 ⟨f p.1, Set.mem_preimage.1 (Set.mem_preimage.1 hp), hd'⟩)))
  exact (measure_mono hsub).trans (measure_union_le _ _)

end Generic

/-- **The downward coupling premise (rows 15-18).** For every `ε`, some tolerance `ρ` and a
measurable set `A` of original records of mass `≥ 1 - ε` are such that every matched pair `l` with
`l.2 ∈ A` carries a coupling of the two downward noise fields under which the readings of the two
records are `ε`-close except on mass `ε`. -/
def DownCouple (k : ℝ) (Φ : UpData × HField → Curve) (M : ℝ → Set (UpData × UpData)) : Prop :=
  ∀ w : Wall, w.valid → w.top < 0 → ∀ ε : ℝ, 0 < ε →
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ A : Set UpData, MeasurableSet A ∧ upLaw k w Aᶜ ≤ ENNReal.ofReal ε ∧
      ∀ l ∈ M ρ, l.2 ∈ A → ∃ J : Measure (HField × HField),
        J.map Prod.fst = (passWord k l.1.2.2.1 l.1.2.2.2).field k ∧
        J.map Prod.snd = (passWord k l.2.2.2.1 l.2.2.2.2).field k ∧
        J {p | ε ≤ dist (Φ (l.1, p.1)) (Φ (l.2, p.2))} ≤ ENNReal.ofReal ε

/-- **`DownMatch` from the downward coupling premise.** -/
theorem downMatch_of_couple {k : ℝ} {Φ : UpData × HField → Curve} (hΦ : Measurable Φ)
    {M : ℝ → Set (UpData × UpData)} (h : DownCouple k Φ M) : DownMatch k (readKernel k Φ) M := by
  intro w hw ht ε hε
  obtain ⟨ρ, hρ, A, hA, hAc, hJ⟩ := h w hw ht ε hε
  refine ⟨ρ, hρ, A, hA, hAc, fun l hl hl2 => ?_⟩
  obtain ⟨J, h1, h2, hbad⟩ := hJ l hl hl2
  have hf : Measurable fun y : HField => Φ (l.1, y) := hΦ.comp (measurable_const.prodMk measurable_id)
  have hg : Measurable fun y : HField => Φ (l.2, y) := hΦ.comp (measurable_const.prodMk measurable_id)
  exact N8_2Prox.near_mono le_rfl hbad (near_map_of_coupling h1 h2 hf hg ε)

end IGBlueprint.Lib.N8_2DownCouple
