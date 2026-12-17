import IGBlueprint.Lib.N4_5MeanAtTime
import IGBlueprint.Lib.N4_5ZP

/-! The tested mean at the end is the limit of the observed means along stops approaching the
censored swallowing time of a connected compact set off the final trace. The event is stated
using only trace avoidance and does not require a selected pocket chart. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace IGBlueprint.Lib.N4_5CompactMeanLimit

open IGBlueprint IGBlueprint.Lib.N4_5L IGBlueprint.Lib.N4_5ZP IGBlueprint.Lib.N4_5MeanAtTime
open IGBlueprint.Lib.N4_5ClosingMean

local notation "QH" => QuantumZipper.H

/-- A subset disjoint from the final trace avoids every finite trace prefix. -/
theorem subset_offAt {a : Stage} (ha : a.generated) {K : Set ℂ}
    (hK : K ⊆ H \ a.path.finiteTrace) (t : ℝ≥0∞) : K ⊆ offAt a t := by
  intro z hz
  refine ⟨(hK hz).1, fun h => (hK hz).2 ?_⟩
  obtain ⟨r, -, rfl⟩ := h.2
  exact N4_5Q.mem_finiteTrace ha r

/-- For a compact connected part of the complement of the final trace, a pre-lifetime hull
avoids all of it whenever it avoids one of its points. -/
theorem disjoint_hull {a : Stage} (ha : a.generated) {K : Set ℂ} (hK : IsPreconnected K)
    (hKT : K ⊆ H \ a.path.finiteTrace) {z₀ : ℂ} (hz₀ : z₀ ∈ K) {t : ℝ≥0}
    (ht : (t : ℝ≥0∞) < closing a z₀) :
    Disjoint K (QuantumZipper.fwdHull (fun s : ℝ => a.W s.toNNReal) t) := by
  have hlt : (t : ℝ≥0∞) < a.life := ht.trans_le (min_le_left _ _)
  obtain ⟨⟨x, hx, hcomp⟩, -⟩ := ha.1.2.2 t hlt
  have hKoff : K ⊆ QH \ a.η '' Icc 0 t := by
    have h := subset_offAt ha hKT (t : ℝ≥0∞)
    rwa [offAt_eq, ENNReal.toNNReal_coe] at h
  have hz : z₀ ∈ QH \ QuantumZipper.fwdHull (fun s : ℝ => a.W s.toNNReal) t := by
    refine ⟨(hKT hz₀).1, fun h => ?_⟩
    exact (ht.trans_le (min_le_right _ _)).not_ge (by simpa only [ENNReal.ofReal_coe_nnreal] using h.2)
  have hz' : z₀ ∈ connectedComponentIn (QH \ a.η '' Icc 0 t) x := by rwa [hcomp]
  have hsub := hK.subset_connectedComponentIn hz₀ hKoff
  rw [← connectedComponentIn_eq hz', hcomp] at hsub
  exact Set.disjoint_left.2 fun z hz hz' => (hsub hz).2 hz'

section Coupling

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {w : Word} {P : Measure Ω}
  {F : Filtration ℝ≥0 mΩ} {X : Ω → Stage} {B : ℝ≥0 → Ω → ℝ} {h : Ω → HField}

/-- For a connected compact set avoiding the completed trace, the conditional mean at the end
is obtained along the swallowing announcement when it closes early, and along the lifetime
announcement otherwise. The assertion is on the trace-avoidance event for the compact set. -/
theorem exists_compact_mean_limit {k : ℝ} (hk : ordinary k) (hw : w.ready)
    (hC : SignedCoupling k w P F X B h) (hXm : Measurable X)
    (hfg : ∀ᵐ ω ∂P, (X ω).toDrive.frozen w ∧ (X ω).generated) (r : RecordedDrive w X)
    {S : ℕ → Ω → ℝ≥0∞} (hS : ∀ n, IsStoppingTime (driveInfo P w X r) (S n))
    (hmono : ∀ n, S n ≤ S (n + 1)) (hSl : ∀ n, ∀ᵐ ω ∂P, S n ω < (X ω).life)
    (hSt : ∀ᵐ ω ∂P, Tendsto (fun n => S n ω) atTop (𝓝 (X ω).life))
    (Φ : HTest) {K : Set ℂ} (hK : IsCompact K) (hKp : IsPreconnected K) (hKH : K ⊆ QH)
    {z₀ : ℂ} (hz₀ : z₀ ∈ K) (hΦ : tsupport Φ ⊆ K) :
    ∃ τ : ℕ → Ω → ℝ≥0∞, (∀ j, IsStoppingTime (driveInfo P w X r) (τ j)) ∧
      (∀ᵐ ω ∂P, (∀ j, τ j ω < closing (X ω) z₀) ∧
        Tendsto (fun j => τ j ω) atTop (𝓝 (closing (X ω) z₀))) ∧
      ∀ᵐ ω ∂P, K ⊆ H \ (X ω).path.finiteTrace →
        Tendsto (fun n => pairAtTime k w Φ (X ω,
          (if closing (X ω) z₀ < (X ω).life then τ n ω else S n ω).toNNReal)) atTop
          (𝓝 (P[fun ω => h ω Φ | ⨆ n, (hS n).measurableSpace] ω)) := by
  have : IsProbabilityMeasure P := hC.1
  obtain ⟨τ, hτ, hτm, σ, hσ, hle, hlim, hσae⟩ :=
    exists_close_stop hC hfg r hS hmono hSl hSt (hKH hz₀)
  have hσm := fun m => hσ.min (hS m)
  have hσml : ∀ m, ∀ᵐ ω ∂P, min (σ ω) (S m ω) < (X ω).life := fun m => by
    filter_upwards [hSl m] with ω hm using (min_le_right _ _).trans_lt hm
  have hσS : ∀ m, (fun ω => min (σ ω) (S m ω)) ≤ S m := fun m ω => min_le_right _ _
  choose A hAm hAe using fun m => exists_avoid_event hC r (hσm m) (hσml m) hK hKH
  let E : ℕ → Set Ω := fun m => {ω | σ ω < S m ω} ∩ A m
  have hE : ∀ m, MeasurableSet[(hσm m).measurableSpace] (E m) := fun m => by
    refine MeasurableSet.inter ?_ (hAm m)
    have h0 : MeasurableSet[hσ.measurableSpace ⊓ (hS m).measurableSpace] {ω | S m ω ≤ σ ω} :=
      MeasurableSpace.measurableSet_inf.2 ⟨(hS m).measurableSet_stopping_time_le hσ,
        (hS m).measurableSet_le_stopping_time hσ⟩
    have h1 : MeasurableSet[(hσm m).measurableSpace] {ω | S m ω ≤ σ ω} := by
      rw [IsStoppingTime.measurableSpace_min hσ (hS m)]
      exact h0
    have e : {ω | σ ω < S m ω} = {ω | S m ω ≤ σ ω}ᶜ := by
      ext ω; simp only [mem_ofPred_eq, mem_compl_iff, not_le]
    rw [e]
    exact h1.compl
  have hW0 : ∀ᵐ ω ∂P, (X ω).W 0 = 0 := hC.2.1.1.2.2.2.2.mono fun _ h => h.1
  have htr := N2_1.ae_reciprocal_transports (X := Stage.toDrive ∘ X) (F := F) (B := B) ⟨hC.1, hC.2.1.1⟩
  have hgeo : ∀ m n, m ≤ n → ∀ᵐ ω ∂P, ω ∈ E m → ∃ C : Set ℂ, IsOpen C ∧
      C ⊆ offAt (X ω) (S n ω) ∧ closure C ∩ offAt (X ω) (min (σ ω) (S m ω)) ⊆ C ∧
      tsupport Φ ⊆ C := fun m n _ => by
    filter_upwards [hAe m, hσae, hfg, hW0, hSl m, hSl n] with ω hA hσω hf h0 hlm hln hω
    obtain ⟨hσS', hωA⟩ := hω
    have emin : min (σ ω) (S m ω) = σ ω := min_eq_left hσS'.le
    have hσl : σ ω < (X ω).life := hσS'.trans hlm
    have hdis : Disjoint K (H ∩ (X ω).track (min (σ ω) (S m ω)).toNNReal) := hA.1 hωA
    rw [emin] at hdis
    have hKs : K ⊆ offAt (X ω) (σ ω) := fun z hz =>
      ⟨hKH hz, fun h' => Set.disjoint_left.1 hdis hz h'⟩
    have hsw : σ ω = QuantumZipper.swallowTime (fun s : ℝ => (X ω).W s.toNNReal) z₀ := by
      rcases min_choice (X ω).life (QuantumZipper.swallowTime (fun s : ℝ => (X ω).W s.toNNReal) z₀) with e | e
      · rw [hσω.1, e] at hσl; exact absurd hσl (lt_irrefl _)
      · rw [hσω.1, e]
    have hzK : z₀ ∈ QuantumZipper.fwdHull (fun s : ℝ => (X ω).W s.toNNReal) ((σ ω).toNNReal : ℝ) := by
      refine ⟨hKH hz₀, ?_⟩
      rw [ENNReal.ofReal_coe_nnreal, ENNReal.coe_toNNReal (ne_top_of_lt hσl), ← hsw]
    obtain ⟨C, hCo, hCs, hCc, hKC⟩ := geo_comp hf.2 hf.1.1 h0 hσl hln hKp hKs hz₀ hzK
    exact ⟨C, hCo, hCs, by rw [emin]; exact hCc, hΦ.trans hKC⟩
  have hend : ∀ m, ∀ᵐ ω ∂P, ω ∈ E m → P[fun ω => h ω Φ | ⨆ n, (hS n).measurableSpace] ω =
      P[fun ω => h ω Φ | (hS m).measurableSpace] ω := fun m =>
    N4_5T.condExp_end_frozen hC hk.1 hw.1 r hS hmono hSl Φ m
      ((hσm m).measurableSpace_mono (hS m) (hσS m) _ (hE m)) fun n hn => by
        filter_upwards [hgeo m n hn, hSl m] with ω hg hl hω
        obtain ⟨C, hCo, hCs, hCc, hΦ⟩ := hg hω
        refine ⟨C, hCo, hCs, fun z hz => hCc ⟨hz.1, N4_5ZO.offAt_anti (min_le_right _ _)
          (ne_top_of_lt hl) hz.2⟩, hΦ⟩
  have hfr : ∀ m, ∀ᵐ ω ∂P, ω ∈ E m → P[fun ω => h ω Φ | (hS m).measurableSpace] ω =
      P[fun ω => h ω Φ | (hσm m).measurableSpace] ω := fun m => by
    obtain ⟨M, hM, hc⟩ := N4_5T.master_green hC hk.1 hw.1 r (hσm m) (hσml m)
    obtain ⟨M', hM', hc'⟩ := N4_5T.master_green hC hk.1 hw.1 r (hS m) (hSl m)
    have h1 := N4_5T.freeze_stop hC r (hσm m) (hS m) (hσS m) (hσml m) (hSl m)
      hM hM' hc hc' Φ (hE m) (hgeo m m le_rfl)
    filter_upwards [h1, N4_5T.condExp_master hC (hσm m) (hσml m) hM hc Φ,
      N4_5T.condExp_master hC (hS m) (hSl m) hM' hc' Φ] with ω a b c hω
    rw [b, c, a hω]
  have hτS (m j : ℕ) := (hτ j).min (hS m)
  have hτSm (m j : ℕ) : (fun ω => min (τ j ω) (S m ω)) ≤ fun ω => min (τ (j + 1) ω) (S m ω) :=
    fun ω => min_le_min_right _ (hτm j ω)
  have hτSl : ∀ m j, ∀ᵐ ω ∂P, min (τ j ω) (S m ω) < (X ω).life := fun m j => by
    filter_upwards [hSl m] with ω hm using (min_le_right _ _).trans_lt hm
  have hτlim : ∀ m, ∀ᵐ ω ∂P, Tendsto
      (fun j => P[fun ω => h ω Φ | (hτS m j).measurableSpace] ω) atTop
      (𝓝 (P[fun ω => h ω Φ | (hσm m).measurableSpace] ω)) := fun m => by
    have hce := N4_5ZO.condExp_iSup_stop hC hk.1 hw.1 (hfg.mono fun _ h => h.2) r
      (hτS m) (hτSm m) (hσm m) (fun j ω => min_le_min_right _ (hle j ω)) (hσml m)
      (Eventually.of_forall fun ω => (hlim ω).min tendsto_const_nhds) Φ
    have hL := tendsto_ae_condExp (μ := P) (ℱ := stopFilt (hτS m) (hτSm m)) (fun ω => h ω Φ)
    filter_upwards [hce, hL] with ω he hL
    exact he ▸ hL
  have hτmeans (m j : ℕ) := N4_5ZN.condExp_stop hC hk.1 hw.1 r (hτS m j) (hτSl m j) Φ
  have hSmeans (j : ℕ) := N4_5ZN.condExp_stop hC hk.1 hw.1 r (hS j) (hSl j) Φ
  have hSlim := tendsto_ae_condExp (μ := P) (ℱ := stopFilt hS hmono) (fun ω => h ω Φ)
  refine ⟨τ, hτ, ?_, ?_⟩
  · filter_upwards [hσae] with ω hω
    exact ⟨by simpa only [closing, ← hω.1] using hω.2, by simpa only [closing, ← hω.1] using hlim ω⟩
  filter_upwards [hσae, hSt, hfg, htr, ae_all_iff.2 hSl, ae_all_iff.2 hAe,
    ae_all_iff.2 hend, ae_all_iff.2 hfr, ae_all_iff.2 hτlim,
    ae_all_iff.2 fun m => ae_all_iff.2 (hτmeans m), ae_all_iff.2 hSmeans, hSlim]
    with ω hσw hStw hf htr hSlw hAw hendw hfrw hlimw hτw hSw hSlimit hKT
  have hσeq : σ ω = closing (X ω) z₀ := hσw.1
  by_cases hcl : closing (X ω) z₀ < (X ω).life
  · have hσl : σ ω < (X ω).life := hσeq.symm ▸ hcl
    obtain ⟨m, hm⟩ := (hStw.eventually (Ioi_mem_nhds hσl)).exists
    have hem : min (σ ω) (S m ω) = σ ω := min_eq_left hm.le
    have hEm : ω ∈ E m := by
      refine ⟨hm, (hAw m).2 ?_⟩
      change Disjoint K (H ∩ (X ω).track (min (σ ω) (S m ω)).toNNReal)
      rw [hem]
      exact Set.disjoint_left.2 fun z hz h' => (subset_offAt hf.2 hKT (σ ω) hz).2 h'
    have he := (hendw m hEm).trans (hfrw m hEm)
    have hlim' := hlimw m
    rw [← he] at hlim'
    refine hlim'.congr fun n => ?_
    have ht : τ n ω < closing (X ω) z₀ := hσeq ▸ hσw.2 n
    have htn : ((τ n ω).toNNReal : ℝ≥0∞) < closing (X ω) z₀ := by
      rwa [ENNReal.coe_toNNReal (ne_top_of_lt ht)]
    have hmin : min (τ n ω) (S m ω) = τ n ω := min_eq_left ((hσw.2 n).trans hm).le
    have hd := (disjoint_hull hf.2 hKp hKT hz₀ htn).mono_left hΦ
    have hd' : Disjoint (tsupport Φ) (QuantumZipper.fwdHull (fun s : ℝ => (X ω).W s.toNNReal)
        ((min (τ n ω) (S m ω)).toNNReal : ℝ)) := by rw [hmin]; exact hd
    have hc : P[fun ω => h ω Φ | (hτS m n).measurableSpace] ω =
        ∫ z, N4_5W.stageMean k w (X ω) (min (τ n ω) (S m ω)).toNNReal z * Φ z := hτw m n hd'
    rw [if_pos hcl, pairAtTime_eq hf.1 htr.2 (htn.trans_le (min_le_left _ _)) Φ hd]
    rw [hmin] at hc
    exact hc
  · have hceq : closing (X ω) z₀ = (X ω).life :=
      le_antisymm (min_le_left _ _) (not_lt.1 hcl)
    refine hSlimit.congr fun n => ?_
    have ht : ((S n ω).toNNReal : ℝ≥0∞) < (X ω).life := by
      rw [ENNReal.coe_toNNReal (ne_top_of_lt (hSlw n))]
      exact hSlw n
    have hd := (disjoint_hull hf.2 hKp hKT hz₀ (hceq.symm ▸ ht)).mono_left hΦ
    rw [if_neg hcl, pairAtTime_eq hf.1 htr.2 ht Φ hd]
    exact hSw n hd

end Coupling

end IGBlueprint.Lib.N4_5CompactMeanLimit
