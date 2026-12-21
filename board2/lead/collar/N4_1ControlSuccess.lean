import QuantumZipper.Proofs.ItoLite.OptionalStopping
import Mathlib.Topology.Order.Real

/-! Success of a bounded control comparison is Borel in the
complete stopped record, and is preserved by any reference
record that agrees up to the local control stop. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal
namespace IGBlueprint.Lib.N4_1

def successfulRecord (σ L : ℝ≥0) (N : ℝ) (Y : ℝ≥0 → ℝ) : Prop :=
  σ<L ∧ ∃ a : ℚ, (a:ℝ)<N ∧ ∀ t : ℚ, Y (t:ℝ).toNNReal≤a

theorem measurableSet_successfulRecord {Ω : Type*} [MeasurableSpace Ω]
    {σ : Ω → ℝ≥0} (hσ : Measurable σ) (L : ℝ≥0) (N : ℝ)
    {Y : Ω → ℝ≥0 → ℝ} (hY : ∀ t, Measurable (Y · t)) :
    MeasurableSet {ω | successfulRecord (σ ω) L N (Y ω)} := by
  have he : {ω | successfulRecord (σ ω) L N (Y ω)} =
      {ω | σ ω<L} ∩ ⋃ a : ℚ, {ω | (a:ℝ)<N} ∩ ⋂ t : ℚ, {ω | Y ω (t:ℝ).toNNReal≤a} := by
    ext ω
    simp [successfulRecord]
  rw [he]
  exact (measurableSet_lt hσ measurable_const).inter (MeasurableSet.iUnion fun a =>
    (MeasurableSet.const _).inter (MeasurableSet.iInter fun t => measurableSet_le (hY _) measurable_const))

theorem successfulRecord_iff {σ L : ℝ≥0} {N : ℝ} {Y : ℝ≥0 → ℝ}
    (hc : Continuous Y) (hstop : ∀ t, Y t=Y (min t σ)) :
    successfulRecord σ L N Y ↔ σ<L ∧ ∀ t≤σ, Y t<N := by
  constructor
  · rintro ⟨hL,a,ha,hYa⟩
    refine ⟨hL,fun t _ => ?_⟩
    have hD : DenseRange (fun r : ℚ => (r:ℝ).toNNReal) :=
      (Function.Surjective.denseRange (fun x : ℝ≥0 => ⟨(x:ℝ),Real.toNNReal_coe⟩)).comp
        Rat.denseRange_cast continuous_real_toNNReal
    have hcl : closure (range fun r : ℚ => (r:ℝ).toNNReal) ⊆ {u | Y u≤a} :=
      closure_minimal (by rintro _ ⟨r,rfl⟩; exact hYa r) (isClosed_le hc continuous_const)
    exact (hcl (hD t)).trans_lt ha
  · rintro ⟨hL,hY⟩
    obtain ⟨u,hu,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 (bot_le : 0≤σ)) hc.continuousOn
    obtain ⟨a,hYa,ha⟩ := exists_rat_btwn (hY u hu.2)
    refine ⟨hL,a,ha,fun r => ?_⟩
    rw [hstop]
    exact (hm ⟨bot_le,min_le_right _ _⟩).trans hYa.le

theorem eventual_successfulRecord {σ : ℝ≥0} {Y : ℝ≥0 → ℝ}
    (hc : Continuous Y) (hY : ∀ t, Y t=Y (min t σ)) (B : ℝ) :
    ∀ᶠ n : ℕ in atTop, successfulRecord σ ((n:ℝ≥0)+1) (B+(n:ℝ)+1) Y := by
  obtain ⟨u,hu,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 (bot_le : 0≤σ)) hc.continuousOn
  obtain ⟨n,hn⟩ := exists_nat_gt (max (Y u-B) (σ:ℝ))
  filter_upwards [eventually_ge_atTop n] with k hk
  apply (successfulRecord_iff hc hY).2
  have hnk : (n:ℝ)≤k := Nat.cast_le.2 hk
  constructor
  · rw [← NNReal.coe_lt_coe]
    push_cast
    linarith [lt_of_le_of_lt (le_max_right (Y u-B) (σ:ℝ)) hn]
  · intro t ht
    exact (hm ⟨bot_le,ht⟩).trans_lt (by linarith [lt_of_le_of_lt (le_max_left (Y u-B) (σ:ℝ)) hn])

def recordControlStop (σ L : ℝ≥0) (N : ℝ) (Y : ℝ≥0 → ℝ) : ℝ≥0 :=
  min (hittingBtwn (fun t (_ : Unit) => Y t) (Ici N) 0 L ()) σ

theorem early_recordControlStop {σ L : ℝ≥0} {N : ℝ} {Y : ℝ≥0 → ℝ} (hc : Continuous Y)
    (h : recordControlStop σ L N Y<σ) :
    recordControlStop σ L N Y=L ∨ N≤Y (recordControlStop σ L N Y) := by
  let H := hittingBtwn (fun t (_ : Unit) => Y t) (Ici N) 0 L ()
  have hH : H<σ := by
    by_contra! hle
    exact h.ne (min_eq_right hle)
  have he : recordControlStop σ L N Y=H := min_eq_left hH.le
  rw [he]
  by_cases hx : ∃ t∈Icc (0:ℝ≥0) L, Y t∈Ici N
  · let E := Icc (0:ℝ≥0) L ∩ {t | Y t∈Ici N}
    have hEc : IsClosed E := isClosed_Icc.inter (isClosed_Ici.preimage hc)
    have hEn : E.Nonempty := by obtain ⟨j,hj,hj'⟩ := hx; exact ⟨j,hj,hj'⟩
    have hmem := hEc.csInf_mem hEn (OrderBot.bddBelow E)
    exact Or.inr (show N≤Y H by
      rw [show H=sInf E by simp only [H,hittingBtwn,hx,↓reduceIte,E]]
      exact hmem.2)
  · exact Or.inl (by simp only [H,hittingBtwn,if_neg hx])

theorem successfulRecord_agrees {σ σ' L : ℝ≥0} {N : ℝ} {Y Z : ℝ≥0 → ℝ}
    (hcY : Continuous Y) (hcZ : Continuous Z)
    (hY : ∀ t, Y t=Y (min t σ)) (hZ : ∀ t, Z t=Z (min t σ'))
    (hσ' : recordControlStop σ L N Y≤σ')
    (he : EqOn Y Z (Icc 0 (recordControlStop σ L N Y)))
    (hfull : recordControlStop σ L N Y=σ → σ'=σ) :
    (successfulRecord σ L N Y ↔ successfulRecord σ' L N Z) ∧
      (successfulRecord σ L N Y → recordControlStop σ L N Y=σ) := by
  let τ := recordControlStop σ L N Y
  have hle : τ≤σ := min_le_right _ _
  by_cases h : τ=σ
  · have hs := hfull h
    have he' : EqOn Y Z (Icc 0 σ) := by
      change EqOn Y Z (Icc 0 τ) at he
      rwa [h] at he
    rw [successfulRecord_iff hcY hY,successfulRecord_iff hcZ hZ,hs]
    exact ⟨and_congr_right fun _ => forall_congr' fun t => imp_congr_right fun ht => by
      rw [he' ⟨bot_le,ht⟩],fun _ => h⟩
  · have hlt := lt_of_le_of_ne hle h
    have hf := early_recordControlStop hcY hlt
    rw [successfulRecord_iff hcY hY,successfulRecord_iff hcZ hZ]
    have hbadY : ¬ (σ<L ∧ ∀ t≤σ, Y t<N) := by
      rintro ⟨h1,h2⟩
      rcases hf with hf|hf
      · exact (not_le_of_gt h1) (hf ▸ hle)
      · exact (h2 τ hle).not_ge hf
    have hbadZ : ¬ (σ'<L ∧ ∀ t≤σ', Z t<N) := by
      rintro ⟨h1,h2⟩
      rcases hf with hf|hf
      · exact (not_le_of_gt h1) (hf ▸ hσ')
      · exact (h2 τ hσ').not_ge ((he ⟨bot_le,le_rfl⟩) ▸ hf)
    exact ⟨iff_of_false hbadY hbadZ,fun hn => (hbadY hn).elim⟩

theorem exact_recordControlStops {Ω : Type} {mΩ : MeasurableSpace Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} {σ : Ω → ℝ≥0}
    (hσ : IsStoppingTime 𝓕 fun ω => (σ ω : WithTop ℝ≥0))
    {X : ℝ≥0 → Ω → ℝ} (hX : Adapted 𝓕 X) (hc : ∀ ω, Continuous (X · ω))
    (hconst : ∀ t ω, X t ω = X (min t (σ ω)) ω)
    {B : ℝ} (hB : ∀ ω, X 0 ω ≤ B) :
    let τ := fun (n : ℕ) (ω : Ω) => recordControlStop (σ ω) ((n:ℝ≥0)+1) (B+(n:ℝ)+1) (X · ω);
      (∀ n, IsStoppingTime 𝓕 fun ω => (τ n ω : WithTop ℝ≥0)) ∧
      Monotone τ ∧
      (∀ n ω, τ n ω ≤ σ ω ∧ τ n ω ≤ (n : ℝ≥0)+1) ∧
      (∀ n ω, 0 < σ ω → 0 < τ n ω) ∧
      (∀ n ω t, t ≤ τ n ω → X t ω ≤ B+(n : ℝ)+1) ∧
      ∀ ω, ∀ᶠ n in atTop, τ n ω = σ ω := by
  let N := fun n : ℕ => B+(n : ℝ)+1
  let L := fun n : ℕ => (n : ℝ≥0)+1
  let H := fun n => hittingBtwn X (Ici (N n)) 0 (L n)
  intro τ
  have hτeq (n : ℕ) (ω : Ω) : τ n ω=min (H n ω) (σ ω) := by
    unfold τ recordControlStop H
    rfl
  have hτdef : τ=(fun n ω => min (H n ω) (σ ω)) := funext fun n => funext (hτeq n)
  rw [hτdef]
  have hH (n : ℕ) : IsStoppingTime 𝓕 fun ω => (H n ω : WithTop ℝ≥0) :=
    QuantumZipper.ItoLite.isStoppingTime_hittingBtwn_of_isClosed hX hc isClosed_Ici (L n)
  have hN : Monotone N := fun n m hnm => by
    dsimp [N]
    linarith [show (n : ℝ) ≤ m from Nat.cast_le.2 hnm]
  have hL : Monotone L := fun n m hnm => by dsimp [L]; gcongr
  refine ⟨fun n => ?_,?_,fun n ω => ⟨min_le_right _ _,(min_le_left _ _).trans (hittingBtwn_le ω)⟩,?_,?_,?_⟩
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
    rw [hH',min_eq_right hLm]



end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.measurableSet_successfulRecord
#print axioms IGBlueprint.Lib.N4_1.successfulRecord_agrees

#print axioms IGBlueprint.Lib.N4_1.eventual_successfulRecord

#print axioms IGBlueprint.Lib.N4_1.exact_recordControlStops
