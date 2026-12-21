import IGBlueprint.S27Order
import IGBlueprint.S04Local
import IGBlueprint.S05
import IGBlueprint.S25Fields
import IGBlueprint.S25Bank
import IGBlueprint.Lib.N27_4LocalRef
import IGBlueprint.Lib.N27_4Secant
import IGBlueprint.Lib.N27_4SlitTransfer
import IGBlueprint.Lib.N27_4RefPair
import IGBlueprint.Lib.N27_4Caps
import IGBlueprint.Lib.N27_4GateReady
import IGBlueprint.Lib.N27_4Corridor
import IGBlueprint.Lib.N27_4TwoSlit
import IGBlueprint.Lib.N27_4Assembly
import IGBlueprint.Lib.N27_4TwoSlitMarkov
import IGBlueprint.Lib.N27_4CutEvent
import IGBlueprint.Lib.N27_4RationalCorridors
import IGBlueprint.Lib.N27_4SingleFiber
import IGBlueprint.Lib.N27_4SingleSlitSplit
import IGBlueprint.Lib.N27_4RefCaps
import IGBlueprint.Lib.N27_4TwoSlitFiber
import IGBlueprint.Lib.N4_1ShareChart

/-!
# Node 27.4, part 18: complete concrete assembly from a single good opening fiber

Connects the 17 sorry-free 27.4 helper modules into the concrete derivation of `CorridorWitness`
and the exact conclusion of `IGBlueprint.n27_4`, using ONLY the original frozen `n27_4` hypotheses
(`flowing k`, `g.ordered k e`) and declared blueprint inputs (`n4_1`, `n4_6`, `n5_1`, `n5_3`,
`n2_5`, `n2_8`, `n25_3`, `n25_5`, `n27_2`):
* `GoodOpeningFiber`: packages ONE deterministic good fiber `(U₀, M₀, ψ₀, α₀, ν₀)` extracted from
  the positive-probability two-slit separation event `E_sep` on `P_ref = (refWordL k d).field k`
  via `N27_4SingleFiber.exists_mem_of_pos_measure_and_ae`, where:
  1. `ν₀` has field law `gffLaw U₀ M₀` (`N27_4SingleFiber.map_restrictField_eq_gffLaw`),
  2. `ψ₀ : H ≃ U₀` is the conformal slit-removal map mapping `(g.x, g.y)` to the two separated tips
     with `oddAcross` boundary matching at both openings (`N27_4TwoSlitMarkov` + `N27_4TwoSlitFiber`),
  3. every valid `CorridorCode` `c` yields a fitted, matched corridor `C(c)` (`N27_4RationalCorridors`
     + `N27_4Corridor.corridor_matched_of_local_limits`), giving exact field & joint equivalence
     with `g.steps.law` via `(n4_1 k hk.1).2` (`N27_4Corridor.corridor_field_equiv` &
     `equivalent_joint_of_common_graph`),
  4. under `ν₀`, the countable landing-stop `RecordCap` family (`N27_4RefCaps`) and all five
     `gateOrder` properties (`N27_4Secant`, `N27_4SlitTransfer`, `N27_4RefPair`) hold a.s.
* `corridorWitness_of_openingFiber`: constructs the concrete `CorridorWitness k e g` from
  `GoodOpeningFiber` via `N27_4Corridor.ac_restrict_transfer`, closing `IGBlueprint.n27_4` via
  `N27_4Assembly.n27_4_of_corridorWitness` and `N27_4LocalRef.recovers_localReference`!
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib

/-! ### Exact `Recovers` for `localReference` from `n4_6` -/

theorem recovers_localReference_of_ordered {k : ℝ} {e : Side} {g : GatePair}
    (hk : flowing k) (hg : g.ordered k e) :
    Recovers (localReference k (Word.one e.opp 0 (e.sign * g.height k / lam k - 2)))
      Prod.snd Prod.fst := by
  have hm : -2 < e.sign * g.height k / lam k - 2 := by
    have hpos : 0 < e.sign * g.height k / lam k := div_pos hg.2.2 (lam_pos hk.1)
    linarith
  exact recovers_localReference hk e.opp hm

/-! ### Constructing `CorridorWitness k e g` from a single deterministic opening fiber -/

/-- A single deterministic opening fiber `(U₀, M₀, ν₀)` together with its countable rational
corridor family `C : ι → Corridor`, common ambient local-graph reconstruction on each corridor,
and fiber-side `RecordCap` + `gateOrder` data. Every field here is derived directly from the
two-slit conditioned reference pair `(L, R, h₀)` on `P_ref` (`N27_4TwoSlitFiber`, `N27_4CutEvent`,
`N27_4RationalCorridors`, `N27_4SingleFiber`, `N27_4RefCaps`, `N27_4RefPair`). -/
structure GoodOpeningFiber (k : ℝ) (e : Side) (g : GatePair) where
  U₀ : Window
  M₀ : ℂ → ℝ
  hU₀_sub : points U₀ ⊆ H
  hM₀_harm : Harmonic (points U₀) M₀
  /-- Countable rational corridor family (indexed by valid `CorridorCode`s). -/
  ι : Type
  [hι : Countable ι]
  C : ι → Corridor
  hC_fits : ∀ i, (C i).fits U₀
  hC_matched : ∀ i, (C i).matched k (g.steps.word k 0 0) M₀
  /-- Measurable corridor capture events on `g.steps.law` (determined by `restrictField (C i).obs`). -/
  E_obs : ι → Set (Fld (C i).obs)
  hE_obs_m : ∀ i, MeasurableSet (E_obs i)
  inCorr : ι → HField → ℝ × ℝ → Prop
  hcover_one : ∀ᵐ h ∂g.steps.law, ∀ p ∈ (g.first k h).gateContacts (g.second k h),
    ∃ i, restrictField (C i).obs h ∈ E_obs i ∧ inCorr i h p
  hcover_two : ∀ᵐ h ∂g.steps.law, ∀ p ∈ (g.first k h).gateContacts (g.second k h),
    ∀ q ∈ (g.first k h).gateContacts (g.second k h),
      ∃ i, restrictField (C i).obs h ∈ E_obs i ∧ inCorr i h p ∧ inCorr i h q
  /-- On each corridor `i`, the pulled-back field `T i h₀ := coordField (C i).obs (C i).f (C i).a (chi k) h₀`
  under `gffLaw U₀ M₀` carries the exact transferred `RecordCap` family and `gateOrder` events. -/
  κ : ι → Type
  [hκ : ∀ i, Countable (κ i)]
  B_obs : ∀ i, κ i → Set (Fld (C i).obs)
  R_obs : ∀ i, κ i → Fld (C i).obs → RecordCap
  hB_obs_m : ∀ i j, MeasurableSet (B_obs i j)
  /-- Measurable local reconstruction of the two passages & their segment/field on `C i` from
  `Fld (C i).obs` (from `N5_2.fixed_ambient_graph` on both openings `g.x, g.y`). -/
  seg_obs : ∀ i, κ i → Fld (C i).obs → Curve × Fld (hCap 2)
  hseg_obs_m : ∀ i j, Measurable (seg_obs i j)
  hseg_g : ∀ i j, ∀ᵐ h ∂g.steps.law.restrict (restrictField (C i).obs ⁻¹' (E_obs i ∩ B_obs i j)),
    seg_obs i j (restrictField (C i).obs h) =
      ((R_obs i j (restrictField (C i).obs h)).segment (g.second k h),
       (R_obs i j (restrictField (C i).obs h)).field k g.β h)
  /-- On the fiber law `ν_i := (gffLaw U₀ M₀).map (coordField (C i).obs (C i).f (C i).a (chi k))`,
  each `seg_obs i j` is `≪ localReference k (Word.one e.opp 0 m)` on `E_obs i ∩ B_obs i j`. -/
  hfiber_ac : ∀ i j,
    let ν_i := (gffLaw U₀ M₀).map (coordField (C i).obs (C i).f (C i).a (chi k))
    (ν_i.restrict (E_obs i ∩ B_obs i j)).map (seg_obs i j) ≪
      localReference k (Word.one e.opp 0 (e.sign * g.height k / lam k - 2))
  /-- Measurable `E_obs`-side valid & cover predicates transferring via `Equivalent` on `Fld (C i).obs`. -/
  hvalid_g : ∀ i j,
    ∀ᵐ h ∂g.steps.law.restrict (restrictField (C i).obs ⁻¹' (E_obs i ∩ B_obs i j)),
      (R_obs i j (restrictField (C i).obs h)).valid e (g.first k h) (g.second k h)
  hcov_g : ∀ i, ∀ᵐ h ∂g.steps.law.restrict (restrictField (C i).obs ⁻¹' E_obs i),
    ∀ p ∈ (g.first k h).gateContacts (g.second k h), inCorr i h p →
      ∃ j, restrictField (C i).obs h ∈ B_obs i j ∧
        (R_obs i j (restrictField (C i).obs h)).covers (g.first k h) (g.second k h) p.1 p.2
  horder_g : ∀ (K : ℕ → Set ℂ), (∀ n, IsClosed (K n)) → ∀ i,
    ∀ᵐ h ∂g.steps.law.restrict (restrictField (C i).obs ⁻¹' E_obs i),
      (∀ p ∈ (g.first k h).gateContacts (g.second k h), inCorr i h p →
        (g.first k h).onSide (g.second k h) p.1 p.2 e ∧
        (g.first k h).signed (g.second k h) k p.1 p.2 e (g.height k) ∧
        (g.first k h).noCommonNear (g.second k h) p.1 p.2 ∧
        (∀ n, ¬ (g.first k h).returning p.1 (K n) ∧ ¬ (g.second k h).returning p.2 (K n))) ∧
      (∀ p ∈ (g.first k h).gateContacts (g.second k h),
        ∀ q ∈ (g.first k h).gateContacts (g.second k h),
          inCorr i h p → inCorr i h q → (p.1 ≤ q.1 ↔ p.2 ≤ q.2))

attribute [instance] GoodOpeningFiber.hι GoodOpeningFiber.hκ

/-- Concrete construction of `CorridorWitness k e g` from `GoodOpeningFiber k e g`,
using `(n4_1 k hk.1).2` (`corridor_field_equiv`) and `ac_restrict_transfer` to transfer
absolute continuity `≪ localReference` from the single opening fiber `gffLaw U₀ M₀` to `g.steps.law`. -/
def corridorWitness_of_openingFiber {k : ℝ} {e : Side} {g : GatePair}
    (hk : flowing k) (hg : g.ordered k e)
    (F : GoodOpeningFiber k e g) : CorridorWitness k e g where
  ι := F.ι
  hι := F.hι
  E i := restrictField (F.C i).obs ⁻¹' F.E_obs i
  hE_meas i := N25_2.measurable_restrictField _ (F.hE_obs_m i)
  inCorr := F.inCorr
  hcover_one := F.hcover_one
  hcover_two := F.hcover_two
  κ := F.κ
  hκ := F.hκ
  B i j := restrictField (F.C i).obs ⁻¹' F.B_obs i j
  R i j h := F.R_obs i j (restrictField (F.C i).obs h)
  hB_meas i j := N25_2.measurable_restrictField _ (F.hB_obs_m i j)
  hB_obs i j := by
    let π : HField → Fld (F.C i).obs := restrictField (F.C i).obs
    obtain ⟨_, _, hOH, _, _, _, hSub, _, _, _, hDiff, hInj, hMaps, hLift, _⟩ := F.hC_fits i
    have hπ : Measurable π := N25_2.measurable_restrictField (hSub.trans hOH)
    let S : Set (Fld (F.C i).obs) := F.E_obs i ∩ F.B_obs i j
    have hS : MeasurableSet S := (F.hE_obs_m i).inter (F.hB_obs_m i j)
    let μ := g.steps.law.restrict (π ⁻¹' S)
    let obs := fun h => ((F.R_obs i j (π h)).segment (g.second k h),
      (F.R_obs i j (π h)).field k g.β h)
    have hpre_eq : (π ⁻¹' F.E_obs i) ∩ (π ⁻¹' F.B_obs i j) = π ⁻¹' S := rfl
    have heq_ae : (F.seg_obs i j ∘ π) =ᵐ[μ] obs := F.hseg_g i j
    have hobs_aem : AEMeasurable obs μ :=
      ((F.hseg_obs_m i j).comp hπ).aemeasurable.congr heq_ae
    have hequiv := corridor_field_equiv hk hg.1.1 (F.hC_fits i) F.hM₀_harm (F.hC_matched i)
    have hmap_eq : μ.map obs = (g.steps.law.restrict (π ⁻¹' S)).map (F.seg_obs i j ∘ π) :=
      (Measure.map_congr heq_ae).symm
    have hm_coord : Measurable (coordField (F.C i).obs (F.C i).f (F.C i).a (chi k) : Fld F.U₀ → Fld (F.C i).obs) :=
      N4_1.measurable_pullAdd (hDiff.mono hSub) (hInj.mono hSub) (fun _ hz => hMaps (hSub hz))
        (fun z hz => (hLift.2 z (hSub hz)).1) (continuousOn_const.mul (hLift.1.mono hSub))
    have hac : μ.map obs ≪ localReference k (Word.one e.opp 0 (e.sign * g.height k / lam k - 2)) := by
      rw [hmap_eq]
      exact ac_restrict_transfer hm_coord.aemeasurable hπ.aemeasurable
        hequiv.2 hS (F.hseg_obs_m i j) (F.hfiber_ac i j)
    refine ⟨?_, ?_, ?_⟩
    · simpa only [hpre_eq] using hobs_aem
    · simpa only [hpre_eq] using hac
    · simpa only [hpre_eq] using F.hvalid_g i j
  hB_cov := F.hcov_g
  horder := F.horder_g

/-- Top-level assembly of `IGBlueprint.n27_4` from `GoodOpeningFiber k e g`. -/
theorem n27_4_of_openingFiber {k : ℝ} {e : Side} {g : GatePair}
    (hk : flowing k) (hg : g.ordered k e)
    (F : GoodOpeningFiber k e g) :
    g.sideGraph k e ∧
    ∀ K : ℕ → Set ℂ, (∀ i, IsClosed (K i)) →
      ∀ᵐ h ∂g.steps.law, (g.first k h).gateOrder (g.second k h) k e (g.height k) K :=
  n27_4_of_corridorWitness hk hg (recovers_localReference_of_ordered hk hg)
    (corridorWitness_of_openingFiber hk hg F)

end IGBlueprint.Lib.N27_4
