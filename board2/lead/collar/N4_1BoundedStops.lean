import QuantumZipper.Proofs.ItoLite.OptionalStopping

/-! A continuous adapted control process, constant after a finite
protected stop, admits increasing bounded threshold stops exhausting
the whole protected interval. Bounds hold at the stops themselves. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal
namespace IGBlueprint.Lib.N4_1

theorem exists_exhausting_positive_threshold_stops {Ω : Type} {mΩ : MeasurableSpace Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} {σ : Ω → ℝ≥0}
    (hσ : IsStoppingTime 𝓕 fun ω => (σ ω : WithTop ℝ≥0))
    {X : ℝ≥0 → Ω → ℝ} (hX : Adapted 𝓕 X) (hc : ∀ ω, Continuous (X · ω))
    (hconst : ∀ t ω, X t ω = X (min t (σ ω)) ω)
    {B : ℝ} (hB : ∀ ω, X 0 ω ≤ B) :
    ∃ τ : ℕ → Ω → ℝ≥0,
      (∀ n, IsStoppingTime 𝓕 fun ω => (τ n ω : WithTop ℝ≥0)) ∧
      Monotone τ ∧
      (∀ n ω, τ n ω ≤ σ ω ∧ τ n ω ≤ (n : ℝ≥0)+1) ∧
      (∀ n ω, 0 < σ ω → 0 < τ n ω) ∧
      (∀ n ω t, t ≤ τ n ω → X t ω ≤ B+(n : ℝ)+1) ∧
      ∀ ω, ∀ᶠ n in atTop, τ n ω = σ ω := by
  let N := fun n : ℕ => B+(n : ℝ)+1
  let L := fun n : ℕ => (n : ℝ≥0)+1
  let H := fun n => hittingBtwn X (Ici (N n)) 0 (L n)
  let τ := fun n ω => min (H n ω) (σ ω)
  have hH (n : ℕ) : IsStoppingTime 𝓕 fun ω => (H n ω : WithTop ℝ≥0) :=
    QuantumZipper.ItoLite.isStoppingTime_hittingBtwn_of_isClosed hX hc isClosed_Ici (L n)
  have hN : Monotone N := fun n m hnm => by
    dsimp [N]
    linarith [show (n : ℝ) ≤ m from Nat.cast_le.2 hnm]
  have hL : Monotone L := fun n m hnm => by dsimp [L]; gcongr
  refine ⟨τ,fun n => ?_,?_,fun n ω => ⟨min_le_right _ _,(min_le_left _ _).trans (hittingBtwn_le ω)⟩,?_,?_,?_⟩
  · simpa only [τ,WithTop.coe_min] using (hH n).min hσ
  · intro n m hnm ω
    apply min_le_min_right
    exact (hittingBtwn_apply_mono_right X (Ici (N n)) 0 ω (hL hnm)).trans
      (hittingBtwn_apply_anti X 0 (L m) ω (Ici_subset_Ici.2 (hN hnm)))
  · intro n ω hσpos
    change 0 < min (H n ω) (σ ω)
    refine lt_min ?_ hσpos
    have hN0 : X 0 ω < N n := (hB ω).trans_lt (by dsimp [N]; linarith [show (0:ℝ) ≤ n from Nat.cast_nonneg n])
    by_cases hex : ∃ j ∈ Icc (0 : ℝ≥0) (L n), X j ω ∈ Ici (N n)
    · let E := Icc (0 : ℝ≥0) (L n) ∩ {j | X j ω ∈ Ici (N n)}
      have hEc : IsClosed E := isClosed_Icc.inter (isClosed_Ici.preimage (hc ω))
      have hEn : E.Nonempty := by obtain ⟨j,hj,hj'⟩ := hex; exact ⟨j,hj,hj'⟩
      have hmem := hEc.csInf_mem hEn (OrderBot.bddBelow E)
      have he : H n ω = sInf E := by simp only [H,hittingBtwn,hex,↓reduceIte,E]
      rw [he]
      exact pos_iff_ne_zero.2 (fun h => hN0.not_ge (h ▸ hmem).2)
    · simp only [H,hittingBtwn,if_neg hex,L]
      positivity
  · intro n ω t ht
    by_contra! h
    obtain ⟨u,hu,he⟩ := intermediate_value_Ico (show (0:ℝ≥0) ≤ t from bot_le)
      (hc ω).continuousOn (show N n ∈ Ico (X 0 ω) (X t ω) from ⟨(hB ω).trans (by dsimp [N]; linarith [show (0:ℝ) ≤ n from Nat.cast_nonneg n]),h⟩)
    exact notMem_of_lt_hittingBtwn (hu.2.trans_le (ht.trans (min_le_left _ _))) hu.1 (show N n ≤ X u ω from he.ge)
  · intro ω
    obtain ⟨A,hA⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ≥0) (σ ω))).exists_bound_of_continuousOn (hc ω).continuousOn
    have hr (t : ℝ≥0) : X t ω ≤ A := by
      rw [hconst t ω]
      exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hA (min t (σ ω)) ⟨bot_le,min_le_right _ _⟩)
    obtain ⟨n,hn⟩ := exists_nat_gt (max (A-B) (σ ω : ℝ))
    filter_upwards [eventually_ge_atTop n] with m hm
    have hNm : A < N m := by
      dsimp [N]
      have h₁ := (le_max_left (A-B) (σ ω : ℝ)).trans_lt hn
      linarith [show (n : ℝ) ≤ m from Nat.cast_le.2 hm]
    have hLm : σ ω ≤ L m := by
      rw [← NNReal.coe_le_coe]
      change (σ ω : ℝ) ≤ (m : ℝ)+1
      have h₁ := (le_max_right (A-B) (σ ω : ℝ)).trans_lt hn
      linarith [show (n : ℝ) ≤ m from Nat.cast_le.2 hm]
    have hnone : ¬ ∃ j ∈ Icc (0 : ℝ≥0) (L m), X j ω ∈ Ici (N m) := fun ⟨j,_,hj⟩ =>
      (not_le_of_gt hNm) (hj.trans (hr j))
    have hH' : H m ω = L m := by simp only [H,hittingBtwn,if_neg hnone]
    rw [show τ m ω = min (H m ω) (σ ω) from rfl,hH',min_eq_right hLm]


/-- Earlier exhaustion statement, obtained from the positive-stop version. -/
theorem exists_exhausting_threshold_stops {Ω : Type} {mΩ : MeasurableSpace Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} {σ : Ω → ℝ≥0}
    (hσ : IsStoppingTime 𝓕 fun ω => (σ ω : WithTop ℝ≥0))
    {X : ℝ≥0 → Ω → ℝ} (hX : Adapted 𝓕 X) (hc : ∀ ω, Continuous (X · ω))
    (hconst : ∀ t ω, X t ω = X (min t (σ ω)) ω)
    {B : ℝ} (hB : ∀ ω, X 0 ω ≤ B) :
    ∃ τ : ℕ → Ω → ℝ≥0,
      (∀ n, IsStoppingTime 𝓕 fun ω => (τ n ω : WithTop ℝ≥0)) ∧
      Monotone τ ∧
      (∀ n ω, τ n ω ≤ σ ω ∧ τ n ω ≤ (n : ℝ≥0)+1) ∧
      (∀ n ω t, t ≤ τ n ω → X t ω ≤ B+(n : ℝ)+1) ∧
      ∀ ω, ∀ᶠ n in atTop, τ n ω = σ ω := by
  obtain ⟨τ,hτ,hmono,hle,_,hbound,hend⟩ := exists_exhausting_positive_threshold_stops hσ hX hc hconst hB
  exact ⟨τ,hτ,hmono,hle,hbound,hend⟩

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.exists_exhausting_positive_threshold_stops
#print axioms IGBlueprint.Lib.N4_1.exists_exhausting_threshold_stops
