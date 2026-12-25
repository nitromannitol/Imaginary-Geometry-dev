import MoT.S06P8F
import MoT.S06P2E

/-!
# 6.P8, part G: the completed list of a level is the thinning of the completed list of a lower level

For one path and one chain. The exceptional case (infinite list of the lower level, finite list of the higher one) is excluded by the hypothesis that infinitely many entries of
the completed list reach the higher level.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S06P8

open Anc6 Sk06 S06P2

variable {γ ρ ρ' : ℝ} {Ω : Type} {D : ℝ≥0 → Ω → ℝ} {S : ℕ → Ω → ℝ≥0} {H : ℝ≥0 → Ω → Fld quantumStrip} {pos : ℝ≥0 → Ω → ℝ}
  {ω : Ω} {r : RawChain HField}

theorem ncard_lt (N : ℕ) : {i : ℕ | i < N}.ncard = N := by
  have : {i : ℕ | i < N} = (Finset.range N : Set ℕ) := by ext i; simp
  rw [this, Set.ncard_coe_finset, Finset.card_range]

/-- The places at which an enumeration has an entry are an initial segment. -/
theorem exists_stop {A : Set ℝ≥0} {j : ℕ} (h : nthTime A j = ⊤) : ∃ N, ∀ i, nthTime A i ≠ ⊤ ↔ i < N := by
  have hex : ∃ j, nthTime A j = ⊤ := ⟨j, h⟩
  refine ⟨Nat.find hex, fun i => ⟨fun hi => not_le.1 fun hle => hi (nthTime_top_mono (Nat.find_spec hex) hle), fun hi => Nat.find_min hex hi⟩⟩

theorem full_actual {j : ℕ} {s : ℝ≥0} (h : IsNth (entSet D S H ρ ω) j s) : fullMark γ D S H ρ j (ω, r) = H s ω := by
  have h1 : ent D S H ρ j ω = s := h.nthTime_eq
  unfold fullMark
  rw [ite_eq_left (show ent D S H ρ j (ω, r).1 ≠ ⊤ by rw [show ent D S H ρ j (ω, r).1 = s from h1]; exact WithTop.coe_ne_top)]
  unfold mark cutField
  rw [tm_eq (σ := ent D S H ρ j) h1]

theorem full_rest {N : ℕ} (hN : ∀ i, nthTime (entSet D S H ρ ω) i ≠ ⊤ ↔ i < N) {k : ℕ} (hk : N ≤ k) :
    fullMark γ D S H ρ k (ω, r) = chainMark γ ρ r (k - N) := by
  have h1 : {i | ent D S H ρ i ω ≠ ⊤} = {i | i < N} := by ext i; exact hN i
  unfold fullMark
  rw [ite_eq_right (show ¬ ent D S H ρ k (ω, r).1 ≠ ⊤ from fun h => ((hN k).1 h).not_ge hk)]
  show chainMark γ ρ r (k - {i | ent D S H ρ i ω ≠ ⊤}.ncard) = _
  rw [h1, ncard_lt]

/-- **Thinning of the completed lists.** -/
theorem full_thin (hρ : ρ < ρ') (p : Path γ D S H pos ω) (h : EntOK ρ D S H ω) (h' : EntOK ρ' D S H ω)
    (hr : chainMark γ ρ' r = thinList ρ' (chainMark γ ρ r)) (hri : {j | Up ρ' (chainMark γ ρ r j)}.Infinite)
    (hi : {j | Up ρ' (fullMark γ D S H ρ j (ω, r))}.Infinite) :
    (fun k => fullMark γ D S H ρ' k (ω, r)) = thinList ρ' fun k => fullMark γ D S H ρ k (ω, r) := by
  set M := entSet D S H ρ ω with hM
  set M' := entSet D S H ρ' ω with hM'
  set L : ℕ → Fl := fun k => fullMark γ D S H ρ k (ω, r) with hL
  have hf := h.finite p
  have hf' := h'.finite p
  obtain ⟨C, C1, C2, C3⟩ := gap_nth hρ p h h'
  have hq : ∀ m j s, IsNth M j s → j < m → (Up ρ' (L j) ↔ Up ρ' (H s ω)) := fun m j s hj _ => by
    rw [show L j = H s ω from full_actual hj]
  -- an entry of the higher level comes from an entry of the lower level
  have R1 : ∀ i, nthTime M' i ≠ ⊤ → ∃ m t t', IsNth M m t ∧ IsNth M' i t' ∧ Up ρ' (L m) ∧ Nat.count (fun j => Up ρ' (L j)) m = i ∧
      recenter ρ' (L m) = H t' ω := fun i hne => by
    obtain ⟨t', ht'⟩ := isNth_of_ne_top hf' hne
    obtain ⟨t, htt⟩ := C1 t' ht'.1
    obtain ⟨a1, a2, a3, a4⟩ := C3 t t' htt
    obtain ⟨m, hm⟩ := isNth_of_mem hf a1
    have e : L m = H t ω := full_actual hm
    exact ⟨m, t, t', hm, ht', by rw [e]; exact a2, (a4 m _ hm (hq m)).unique ht', by rw [e]; exact a3⟩
  -- an entry of the lower level which reaches the higher level gives an entry of the higher level
  have R2 : ∀ m, nthTime M m ≠ ⊤ → Up ρ' (L m) → nthTime M' (Nat.count (fun j => Up ρ' (L j)) m) ≠ ⊤ := fun m hm hu => by
    obtain ⟨t, ht⟩ := isNth_of_ne_top hf hm
    rw [show L m = H t ω from full_actual ht] at hu
    obtain ⟨t', htt⟩ := C2 t ht.1 hu
    rw [((C3 t t' htt).2.2.2 m _ ht (hq m)).nthTime_eq]
    exact WithTop.coe_ne_top
  funext k
  by_cases hk : nthTime M' k = ⊤
  · have hstop : ∃ j, nthTime M j = ⊤ := by
      by_contra hno
      refine R2 (Nat.nth (fun j => Up ρ' (L j)) k) (fun h => hno ⟨_, h⟩) (Nat.nth_mem_of_infinite hi k) ?_
      rw [Nat.count_nth_of_infinite hi k]; exact hk
    obtain ⟨j, hj⟩ := hstop
    obtain ⟨N, hN⟩ := exists_stop hj
    set c := Nat.count (fun j => Up ρ' (L j)) N with hc
    have hN' : ∀ i, nthTime M' i ≠ ⊤ ↔ i < c := fun i => by
      constructor
      · intro hne
        obtain ⟨m, t, t', hm, -, hu, hcm, -⟩ := R1 i hne
        rw [← hcm]
        refine Nat.count_strict_mono hu ((hN m).1 ?_)
        rw [hm.nthTime_eq]; exact WithTop.coe_ne_top
      · intro hic
        have := R2 (Nat.nth (fun j => Up ρ' (L j)) i) ((hN _).2 (Nat.nth_lt_of_lt_count hic)) (Nat.nth_mem_of_infinite hi i)
        rwa [Nat.count_nth_of_infinite hi i] at this
    have hck : c ≤ k := not_lt.1 fun h => (hN' k).2 h hk
    have hLN : ∀ i, L (N + i) = chainMark γ ρ r i := fun i => by
      rw [show L (N + i) = _ from full_rest hN (Nat.le_add_right N i), Nat.add_sub_cancel_left]
    set m₂ := Nat.nth (fun j => Up ρ' (chainMark γ ρ r j)) (k - c) with hm₂
    have hq2 : Up ρ' (L (N + m₂)) := by rw [hLN]; exact Nat.nth_mem_of_infinite hri (k - c)
    have hcount : Nat.count (fun j => Up ρ' (L j)) (N + m₂) = k := by
      rw [Nat.count_add]
      simp only [hLN]
      rw [Nat.count_nth_of_infinite hri (k - c), ← hc]; omega
    have hnth : Nat.nth (fun j => Up ρ' (L j)) k = N + m₂ := by
      have := Nat.nth_count (p := fun j => Up ρ' (L j)) hq2
      rwa [hcount] at this
    rw [show fullMark γ D S H ρ' k (ω, r) = _ from full_rest hN' hck, hr]
    show recenter ρ' (chainMark γ ρ r m₂) = recenter ρ' (L (Nat.nth (fun j => Up ρ' (L j)) k))
    rw [hnth, hLN]
  · obtain ⟨m, t, t', hm, ht', hu, hcm, hrec⟩ := R1 k hk
    have hnth : Nat.nth (fun j => Up ρ' (L j)) k = m := by
      have := Nat.nth_count (p := fun j => Up ρ' (L j)) hu
      rwa [hcm] at this
    show _ = recenter ρ' (L (Nat.nth (fun j => Up ρ' (L j)) k))
    rw [hnth, hrec]
    exact full_actual ht'

end MoT.S06P8
