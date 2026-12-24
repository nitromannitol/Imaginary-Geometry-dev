import IGBlueprint.Lib.N80_5FinApp
import IGBlueprint.Lib.N80_5FinClkRay
import IGBlueprint.Lib.N80_5FinClkFib
import IGBlueprint.Lib.AeFactor

/-!
# Node 80.5: `Clock`, the times of the level cuts

`clock_of_stubs`: `Clock p s P` as soon as the level cuts are almost surely initial parts of one stub (`StubsAt`), the listed cuts are
marked, over `M`, at their moduli and nested, and their regions exhaust the outer region off `0`.
`clock`: the same on one fibre of a tail coupled entrance law, from 79.1, `Nested`, `DrivenLines`, `GrowthVersion`.
`levelClock`: the piece `LevelClockT p (TailCoupled p)`.

The time of a level is a Borel function of a cut of smaller modulus by Lusin separation (`ae_factor`): the measurability of the
modulus of an initial part is not needed.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal Real Classical

namespace IGBlueprint.Lib.N80_5FinClk

open IGBlueprint IGBlueprint.Lib IGBlueprint.Root80_5 IGBlueprint.Lib.N80_5FinApp
open IGBlueprint.Lib.N80_5FinStb (Fib)
open IGBlueprint.Lib.AeFactor (ae_factor)

variable {p : PairParameters} {M : OuterObservation} {s : ℕ → ℝ} {P : Measure (markedHistory M)}

theorem measurable_time : Measurable fun J : AnnularCut => J.time :=
  (measurable_fst.comp (measurable_snd.comp measurable_snd)).comp (comap_measurable _)

/-- The time of a level, as a Borel function of a cut of smaller modulus. -/
theorem time_known [IsFiniteMeasure P] {K : LevelIndex s → markedHistory M → AnnularCut} (hK : ∀ i, Measurable (K i))
    (h : ∀ᵐ x ∂P, StubsAt M s K x) {i j : LevelIndex s} (hij : i.1.2 ≤ j.1.2) :
    ∃ t : AnnularCut → ℝ, Measurable t ∧ ∀ᵐ x ∂P, (K j x).time = t (K i x) := by
  let ψ : AnnularCut → ℝ := fun J => if hJ : ∃ y, StubsAt M s K y ∧ K i y = J then (K j hJ.choose).time else 0
  have h1 : ∀ᵐ x ∂P, (K j x).time = ψ (K i x) := by
    filter_upwards [h] with x hx
    have hJ : ∃ y, StubsAt M s K y ∧ K i y = K i x := ⟨x, hx, rfl⟩
    show _ = dite _ _ _
    rw [dite_eq_left hJ]
    exact time_det hx hJ.choose_spec.1 hij hJ.choose_spec.2.symm
  obtain ⟨g, hg, -, h2⟩ := ae_factor (P := P) (hK i) (φ := fun x => (K j x).time) (ψ := ψ) (measurable_time.comp (hK j)) h1
  exact ⟨g, hg, h2⟩

/-- **`Clock` from the order of the stubs.** -/
theorem clock_of_stubs [IsFiniteMeasure P] (hm : StrictMono s) (hT : Tendsto s atTop atTop)
    (hgood : ∀ᵐ x ∂P, ∀ n, (x.1 n).marked ∧ (x.1 n).outer = M ∧ (x.1 n).modulus = s n)
    (hnest : ∀ᵐ x ∂P, ∀ n, 0 < n → (x.1 n).stub.Prefix (x.1 0).stub)
    (hU : ∀ᵐ x ∂P, (⋃ n, (x.1 n).region) = M.region \ {pt 0})
    (hst : ∀ K : LevelIndex s → markedHistory M → AnnularCut, (∀ i, IsLevelCut p s P i (K i)) → ∀ᵐ x ∂P, StubsAt M s K x) :
    Clock p s P := by
  intro K hK
  have h := hst K hK
  refine ⟨fun i j hij => time_known (fun i => (hK i).1) h hij, ?_⟩
  filter_upwards [h, hgood, hnest, hU] with x hx h1 h2 h3
  exact ⟨fun i j hij => level_order hx hij, fun i hi => level_first hx (h1 0) hi, level_low hm hT hx h1 h2 h3.symm.subset,
    fun t u ht htu => level_dense hT hx (h1 0) ht htu⟩

/-- **`Clock`** on one fibre of a tail coupled entrance law. -/
theorem clock (F : Fib p M s P) (hU : ∀ᵐ x ∂P, (⋃ n, (x.1 n).region) = M.region \ {pt 0})
    (hp : p.good) (h79 : N79_1) (hN : QMeas.Nested p) (hD : QMeas.DrivenLines p) (hV : GrowthVersion p) : Clock p s P := by
  have := F.prob
  exact clock_of_stubs F.mono F.top (F.good.mono fun x h n => ⟨(h n).1.1, (h n).2.1, (h n).2.2.1⟩)
    (F.nest.mono fun x h n hn => (h 0 n hn).1) hU fun K hK => F.stubs hp h79 hN hD hV hK

/-- **The piece `LevelClockT`** for a tail coupled entrance law. -/
theorem levelClock (p : PairParameters) (hp : p.good) (h79 : N79_1) (hN : QMeas.Nested p) (hD : QMeas.DrivenLines p)
    (hV : GrowthVersion p) : LevelClockT p (TailCoupled p) := by
  intro M _ hMm s μ hsel R hR ζ _ L _ hRL hfib hT
  filter_upwards [fibres hMm hsel hR L hRL hfib hT] with c hc
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  exact clock hc.1 hc.2 hp h79 hN hD hV

end IGBlueprint.Lib.N80_5FinClk
