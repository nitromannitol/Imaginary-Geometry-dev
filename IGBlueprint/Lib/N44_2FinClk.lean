import IGBlueprint.Lib.N44_2FinKnw
import IGBlueprint.Lib.N44_2FinGrn

/-!
# Node 44.2, step `EdgeStep`: the capacity clock before the exit from a disc

`Sr ρ r`: the last time at which the path has stayed in the closed disc of radius `ρ` and has capacity at most `r`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N44_2Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_4Fin

variable {a : HalfPath} {ρ : ℝ} {r r' t : ℝ≥0}

/-- The path has stayed in the closed disc and its capacity is at most `r`. -/
def Ss (a : HalfPath) (ρ : ℝ) (r : ℝ≥0) : Set ℝ≥0 := {t | (∀ s ≤ t, ‖a.η s‖ ≤ ρ) ∧ a.cap t ≤ r}

def Sr (a : HalfPath) (ρ : ℝ) (r : ℝ≥0) : ℝ≥0 := sSup (Ss a ρ r)

theorem Ss_zero (ha : a.valid) (hρ : 0 ≤ ρ) : 0 ∈ Ss a ρ r := by
  refine ⟨fun s hs => ?_, by rw [cap_zero ha]; exact zero_le⟩
  rw [le_antisymm hs zero_le, ha.2.1, norm_zero]; exact hρ

theorem Ss_bdd (ha : a.valid) : BddAbove (Ss a ρ r) := by
  have h1 := ha.2.2.2.1
  have h2 : ∀ᶠ t in atTop, ρ < ‖a.η t‖ := by
    have h3 : Tendsto (fun t => ‖a.η t‖) atTop atTop := by
      rw [tendsto_norm_atTop_iff_cobounded, Metric.cobounded_eq_cocompact]
      refine (OnePoint.tendsto_nhds_infty (f := fun x : OnePoint ℂ => x) |>.1 tendsto_id |> fun _ => ?_)
      rw [← coclosedCompact_eq_cocompact, ← OnePoint.comap_coe_nhds_infty]
      exact tendsto_comap_iff.2 h1
    exact h3.eventually_gt_atTop ρ
  obtain ⟨T, hT⟩ := eventually_atTop.1 h2
  refine ⟨T, fun t ht => le_of_not_gt fun hc => ?_⟩
  exact absurd (ht.1 T hc.le) (not_le.2 (hT T le_rfl))

theorem Ss_closed (ha : a.valid) : IsClosed (Ss a ρ r) := by
  have e : Ss a ρ r = (⋂ s : ℝ≥0, {t | ‖a.η (min s t)‖ ≤ ρ}) ∩ {t | a.cap t ≤ r} := by
    ext t
    simp only [Ss, mem_ofPred_eq, mem_inter_iff, mem_iInter]
    refine and_congr_left fun _ => ⟨fun h s => h _ (min_le_right _ _), fun h s hs => ?_⟩
    have := h s; rwa [min_eq_left hs] at this
  rw [e]
  refine (isClosed_iInter fun s => ?_).inter (isClosed_le (cap_cont ha) continuous_const)
  exact isClosed_le (ha.1.comp (continuous_const.min continuous_id)).norm continuous_const

theorem Sr_mem (ha : a.valid) (hρ : 0 ≤ ρ) : Sr a ρ r ∈ Ss a ρ r := (Ss_closed ha).csSup_mem ⟨0, Ss_zero ha hρ⟩ (Ss_bdd ha)

theorem le_Sr (ha : a.valid) (hρ : 0 ≤ ρ) : t ≤ Sr a ρ r ↔ (∀ s ≤ t, ‖a.η s‖ ≤ ρ) ∧ a.cap t ≤ r :=
  ⟨fun h => ⟨fun s hs => (Sr_mem ha hρ).1 s (hs.trans h), (cap_mono ha h).trans (Sr_mem ha hρ).2⟩, fun h => le_csSup (Ss_bdd ha) h⟩

theorem Sr_mono (ha : a.valid) (hρ : 0 ≤ ρ) (h : r ≤ r') : Sr a ρ r ≤ Sr a ρ r' :=
  (le_Sr ha hρ).2 ⟨(Sr_mem ha hρ).1, (Sr_mem ha hρ).2.trans h⟩

/-- Before the exit the capacity of the clock moves at most at unit speed. -/
theorem Sr_cap (ha : a.valid) (hρ : 0 ≤ ρ) (h : r ≤ r') : (a.cap (Sr a ρ r') : ℝ) - a.cap (Sr a ρ r) ≤ (r' : ℝ) - r := by
  rcases (Sr_mono ha hρ h).eq_or_lt with h1 | h1
  · rw [h1, sub_self]; exact sub_nonneg.2 (NNReal.coe_le_coe.2 h)
  have h2 : r ≤ a.cap (Sr a ρ r) := by
    by_contra hc
    have h3 : ∀ᶠ t in 𝓝[>] Sr a ρ r, a.cap t < r ∧ t < Sr a ρ r' :=
      ((((cap_cont ha).tendsto _).eventually (gt_mem_nhds (not_le.1 hc))).filter_mono nhdsWithin_le_nhds).and
        (Ioo_mem_nhdsGT h1 |> fun h4 => by filter_upwards [h4] with t ht using ht.2)
    obtain ⟨t, ⟨h4, h5⟩, h6⟩ := (h3.and self_mem_nhdsWithin).exists
    exact absurd ((le_Sr ha hρ).2 ⟨fun s hs => (Sr_mem ha hρ).1 s (hs.trans h5.le), h4.le⟩) (not_le.2 h6)
  have h3 : (a.cap (Sr a ρ r') : ℝ) ≤ r' := NNReal.coe_le_coe.2 (Sr_mem ha hρ).2
  have h4 : (r : ℝ) ≤ a.cap (Sr a ρ r) := NNReal.coe_le_coe.2 h2
  linarith

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {𝒢 : ℕ → MeasurableSpace Ω} {B : ℕ → Set Ω}
  {τ : ℕ → Ω → ℝ≥0} {X : Ω → HalfPath}

section
variable (h : Lab P 𝒢 B τ X)
include h

/-- Staying in the closed disc is known. -/
theorem Lab.cdisc (i : ℕ) (ρ : ℝ) : MeasurableSet[𝒢 i] (B i ∩ {ω | ∀ s ≤ τ i ω, ‖(X ω).η s‖ ≤ ρ}) := by
  have e : B i ∩ {ω | ∀ s ≤ τ i ω, ‖(X ω).η s‖ ≤ ρ} = ⋂ n : ℕ, B i ∩ {ω | ∀ s ≤ τ i ω, ‖(X ω).η s‖ < ρ + 1 / ((n : ℝ) + 1)} := by
    ext ω
    simp only [mem_inter_iff, mem_ofPred_eq, mem_iInter]
    constructor
    · rintro ⟨h1, h2⟩ n; exact ⟨h1, fun s hs => (h2 s hs).trans_lt (lt_add_of_pos_right _ (by positivity))⟩
    · intro h1
      refine ⟨(h1 0).1, fun s hs => le_of_forall_pos_le_add fun ε hε => ?_⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      exact ((h1 n).2 s hs).le.trans (by linarith)
  rw [e]; exact @MeasurableSet.iInter _ _ (𝒢 i) _ _ fun n => h.disc i _

theorem Lab.capLe (i : ℕ) (C : Set ℝ) (hC : MeasurableSet C) : MeasurableSet[𝒢 i] (B i ∩ {ω | ((X ω).cap (τ i ω) : ℝ) ∈ C}) := by
  have h1 := @MeasurableSet.inter _ (𝒢 i) _ _ (h.here i) (h.cap i hC)
  convert h1 using 1
  ext ω
  simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage]
  refine and_congr_right fun hω => ?_
  rw [indicator_of_mem hω]

/-- The event that the `i`-th time is not after the clock time `r`. -/
theorem Lab.leSr (hρ : 0 ≤ ρ) (i : ℕ) (r : ℝ≥0) : MeasurableSet[𝒢 i] (B i ∩ {ω | τ i ω ≤ Sr (X ω) ρ r}) := by
  have e : B i ∩ {ω | τ i ω ≤ Sr (X ω) ρ r} = (B i ∩ {ω | ∀ s ≤ τ i ω, ‖(X ω).η s‖ ≤ ρ}) ∩
      (B i ∩ {ω | ((X ω).cap (τ i ω) : ℝ) ∈ Iic (r : ℝ)}) := by
    ext ω
    simp only [mem_inter_iff, mem_ofPred_eq, le_Sr (h.val ω) hρ, mem_Iic, NNReal.coe_le_coe]
    tauto
  rw [e]
  exact @MeasurableSet.inter _ (𝒢 i) _ _ (h.cdisc i ρ) (h.capLe i _ measurableSet_Iic)

theorem Lab.stpSr (hρ : 0 ≤ ρ) (r : ℝ≥0) : Stp 𝒢 B τ fun ω => Sr (X ω) ρ r := fun i => by
  have e : past B τ (fun ω => Sr (X ω) ρ r) i = B i \ (B i ∩ {ω | τ i ω ≤ Sr (X ω) ρ r}) := by
    ext ω
    simp only [past, mem_inter_iff, mem_ofPred_eq, Set.mem_sdiff, not_and, not_le]
    tauto
  rw [e]
  exact @MeasurableSet.diff _ (𝒢 i) _ _ (h.here i) (h.leSr hρ i r)

end

end IGBlueprint.Lib.N44_2Fin
