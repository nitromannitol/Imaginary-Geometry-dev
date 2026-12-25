import MoT.S06P7A
import MoT.S06P1BLater
import MoT.S06P2
import MoT.S06P2I

/-!
# P7, part C: the entrance times are stopping times; what is known at a try (text 09-marks 251 to 253)

The `k`-th entrance time is the first hit after an area observation, over all observations of level `1/(n+1)`, which is in a gap after the
gaps of the earlier entries. So it is a stopping time of the legal observations (up to a null set), and `S06P1B.later_stop` applies to it.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S06P7

open Anc6 Sk06 S06P2 S06P6

/-! ## Events known up to a null set -/

section Known

variable {Ω : Type} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

/-- `F` is an event of `m`, up to a null set of `P`. -/
def Kn {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (m : MeasurableSpace Ω) (F : Set Ω) : Prop := ∃ F', MeasurableSet[m] F' ∧ ∀ᵐ ω ∂P, ω ∈ F ↔ ω ∈ F'

variable {F G : Set Ω}

theorem Kn.of (h : MeasurableSet[m] F) : Kn P m F := ⟨F, h, Eventually.of_forall fun _ => Iff.rfl⟩

theorem Kn.congr (h : Kn P m F) (e : ∀ᵐ ω ∂P, ω ∈ G ↔ ω ∈ F) : Kn P m G := by
  obtain ⟨F', h1, h2⟩ := h
  exact ⟨F', h1, by filter_upwards [h2, e] with ω a b using b.trans a⟩

theorem Kn.inter (h : Kn P m F) (h' : Kn P m G) : Kn P m (F ∩ G) := by
  obtain ⟨F', h1, h2⟩ := h
  obtain ⟨G', h3, h4⟩ := h'
  exact ⟨F' ∩ G', MeasurableSet.inter h1 h3, by filter_upwards [h2, h4] with ω a b using and_congr a b⟩

theorem Kn.compl (h : Kn P m F) : Kn P m Fᶜ := by
  obtain ⟨F', h1, h2⟩ := h
  exact ⟨F'ᶜ, MeasurableSet.compl h1, by filter_upwards [h2] with ω a using not_congr a⟩

theorem Kn.all {I : Type} [Countable I] {F : I → Set Ω} (h : ∀ i, Kn P m (F i)) : Kn P m (⋂ i, F i) := by
  choose F' h1 h2 using h
  exact ⟨⋂ i, F' i, MeasurableSet.iInter h1, by
    filter_upwards [ae_all_iff.2 h2] with ω a
    simp only [mem_iInter]; exact forall_congr' a⟩

theorem Kn.null (h : Kn P m F) (hm : m ≤ mΩ) : NullMeasurableSet F P := by
  obtain ⟨F', h1, h2⟩ := h
  exact (hm _ h1).nullMeasurableSet.congr (by filter_upwards [h2] with ω a using propext a.symm)

variable {𝒢 : Filtration ℝ≥0 mΩ}

/-- An event known up to a null set at a stopping time contains, up to a null set, an event which is known. -/
theorem Kn.sub {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime (plus P 𝒢) τ) (h : Kn P hτ.measurableSpace F) :
    ∃ F' ⊆ F, MeasurableSet[hτ.measurableSpace] F' ∧ ∀ᵐ ω ∂P, ω ∈ F ↔ ω ∈ F' := by
  obtain ⟨F₁, h1, h2⟩ := h
  set N := toMeasurable P {ω | ¬ (ω ∈ F ↔ ω ∈ F₁)} with hN
  have h0 : P N = 0 := (measure_toMeasurable _).trans (ae_iff.1 h2)
  have hNt : ∀ t, MeasurableSet[plus P 𝒢 t] N := null_plus (measurableSet_toMeasurable _ _) h0
  have hNm : MeasurableSet[hτ.measurableSpace] N :=
    ⟨le_iSup (fun t => (plus P 𝒢 t : MeasurableSpace Ω)) 0 _ (hNt 0), fun t => MeasurableSet.inter (hNt t) (hτ t)⟩
  have hiff : ∀ ω, ω ∉ N → (ω ∈ F ↔ ω ∈ F₁) := fun ω hω => by
    by_contra hn; exact hω (subset_toMeasurable _ _ hn)
  refine ⟨F₁ \ N, fun ω hω => (hiff ω hω.2).2 hω.1, MeasurableSet.diff h1 hNm, ?_⟩
  filter_upwards [compl_mem_ae_iff.2 h0] with ω hω
  exact (hiff ω hω).trans ⟨fun h => ⟨h, hω⟩, fun h => h.1⟩

/-- A stopping time kept on an event which is known at that time. -/
theorem stop_on {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime (plus P 𝒢) τ) (hF : MeasurableSet[hτ.measurableSpace] F) :
    IsStoppingTime (plus P 𝒢) fun ω => if ω ∈ F then τ ω else ⊤ := fun t => by
  convert hF.2 t using 1
  ext ω
  by_cases h : ω ∈ F
  · simp [h]
  · simp only [h, ite_false, mem_ofPred_eq, mem_inter_iff, false_and, iff_false]
    exact (WithTop.coe_lt_top t).not_ge

theorem finite_known {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime (plus P 𝒢) τ) : MeasurableSet[hτ.measurableSpace] {ω | τ ω ≠ ⊤} :=
  hτ.measurable (measurableSet_singleton (⊤ : WithTop ℝ≥0)).compl

end Known

variable {γ w : ℝ} {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {𝒢 : Filtration ℝ≥0 mΩ} {D : ℝ≥0 → Ω → ℝ}
  {S : ℕ → Ω → ℝ≥0} {H : ℝ≥0 → Ω → Fld quantumStrip} {pos : ℝ≥0 → Ω → ℝ} {r : ℝ}

/-! ## From 6.P1b -/

theorem tg_known (E : Exploration γ w P 𝒢 D S H pos) {σ τ : Ω → WithTop ℝ≥0} (hσ : IsStoppingTime (plus P 𝒢) σ)
    (hτ : IsStoppingTime (plus P 𝒢) τ) : Kn P hτ.measurableSpace
      {ω | ω ∈ Legal D S σ ∧ τ ω ≠ ⊤ ∧ σ ω ≤ τ ω ∧ Together D S ω (tm σ ω) (tm τ ω)} := by
  obtain ⟨f, hf, he⟩ := (S06P1B.later_stop E hσ hτ).1
  have h0 : MeasurableSet ({none} : Set (Option ℝ)) := MeasurableSpace.measurableSet_generateFrom (Or.inl rfl)
  refine ⟨f ⁻¹' {none}ᶜ, hf h0.compl, ?_⟩
  filter_upwards [he] with ω h
  simp only [mem_preimage, mem_compl_iff, mem_singleton_iff, h]
  split_ifs with h' <;> simp [h']

theorem field_known (E : Exploration γ w P 𝒢 D S H pos) {σ τ : Ω → WithTop ℝ≥0} (hσ : IsStoppingTime (plus P 𝒢) σ)
    (hτ : IsStoppingTime (plus P 𝒢) τ) : ∃ g : Ω → Fld quantumStrip, Measurable[hτ.measurableSpace] g ∧ ∀ᵐ ω ∂P,
      (ω ∈ Legal D S σ ∧ ∃ s : ℝ≥0, σ ω ≤ s ∧ s ≤ τ ω ∧ D s ω = 0) → g ω = cutField H σ ω := by
  obtain ⟨g, hg, he⟩ := (S06P1B.later_stop E hσ hτ).2
  refine ⟨fun ω => (g ω).elim 0 id, (S06P1.measurable_elim 0 measurable_id).comp hg, ?_⟩
  filter_upwards [he] with ω h h'
  rw [h, ite_eq_left h']; rfl

/-! ## Hits after observations -/

section Hits

variable {ω : Ω} (p : Path γ D S H pos ω) (q : Entries D S H ω r)
include p q

omit mΩ in
/-- A hit which occurs is in the gap of an entry, not before it. -/
theorem entry_of_hit {σ : Ω → WithTop ℝ≥0} (h : hit D S H r σ ω ≠ ⊤) :
    ∃ j, ent D S H r j ω ≠ ⊤ ∧ ent D S H r j ω ≤ hit D S H r σ ω ∧ Together D S ω (tm (ent D S H r j) ω) (tm (hit D S H r σ) ω) := by
  obtain ⟨-, hL, -, -, h5, -⟩ := p.hit_spec r σ h
  obtain ⟨g, hg⟩ := p.exists_gap hL.2.1 hL.2.2
  obtain ⟨e, he, he', hle⟩ := q.reach p g hg (by rw [h5]; exact le_max_left _ _)
  obtain ⟨j, hj⟩ := exists_nth (q.finite p) he'
  have hj' : ent D S H r j ω = e := hj
  refine ⟨j, by rw [hj']; exact WithTop.coe_ne_top, ?_, by rw [tm_eq hj']; exact p.together g he hg⟩
  rw [hj', ← coe_tm h]; exact WithTop.coe_le_coe.2 hle

omit mΩ in
/-- Every entry is the hit after an observation. -/
theorem hit_of_entry {k : ℕ} (h : ent D S H r k ω ≠ ⊤) :
    ∃ n i : ℕ, hit D S H r (obs D S H γ (1 / ((n : ℝ) + 1)) i) ω = ent D S H r k ω := by
  obtain ⟨δ, hδ, hd⟩ := obs_far p q h 0
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
  obtain ⟨i, t, hi, hB, -⟩ := hd _ (by positivity) hn
  refine ⟨n, i, ?_⟩
  have hm := q.mem p h
  have hL : ω ∈ Legal D S (obs D S H γ (1 / ((n : ℝ) + 1)) i) :=
    ⟨by rw [hi]; exact WithTop.coe_ne_top, by rw [tm_eq hi]; exact tg_left hB.2.2⟩
  have hB1 := hB.2.1
  rw [← coe_tm h] at hB1
  have h1 : hit D S H r (obs D S H γ (1 / ((n : ℝ) + 1)) i) ω ≤ tm (ent D S H r k) ω :=
    hit_le hL (by rw [tm_eq hi]; exact (WithTop.coe_lt_coe.1 hB1).le) (by rw [tm_eq hi]; exact hB.2.2) hm.2.2.1.ge
  have hne := (h1.trans_lt (WithTop.coe_lt_top _)).ne
  obtain ⟨-, -, -, h4, h5, -⟩ := p.hit_spec r _ hne
  rw [← coe_tm h]
  refine h1.antisymm ?_
  rw [← coe_tm hne]
  refine WithTop.coe_le_coe.2 ?_
  by_contra hn
  rw [tm_eq hi] at h4
  have h6 := hm.2.2.2 _ (not_le.1 hn) (p.tg_trans (tg_symm h4) hB.2.2)
  rw [h5] at h6
  exact (le_max_left _ _).not_gt h6

omit mΩ in
theorem ent_legal {k : ℕ} (h : ent D S H r k ω ≠ ⊤) : ω ∈ Legal D S (ent D S H r k) := ⟨h, (q.mem p h).1, (q.mem p h).2.1⟩

end Hits

/-! ## The entrance times are stopping times -/

variable (D S H r) in
/-- The gaps of the entries before the `k`-th have ended at the time `τ`. -/
def Past (k : ℕ) (τ : Ω → WithTop ℝ≥0) : Set Ω :=
  {ω | τ ω ≠ ⊤ ∧ ∀ j < k, ent D S H r j ω ≤ τ ω ∧ ¬ Together D S ω (tm (ent D S H r j) ω) (tm τ ω)}

theorem past_known (E : Exploration γ w P 𝒢 D S H pos) (hq : ∀ᵐ ω ∂P, Entries D S H ω r) {k : ℕ}
    (hs : ∀ j < k, StopAE P 𝒢 (ent D S H r j)) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime (plus P 𝒢) τ) :
    Kn P hτ.measurableSpace (Past D S H r k τ) := by
  choose! σ hσ he using hs
  have h1 : ∀ j : Fin k, Kn P hτ.measurableSpace ({ω | σ j ω ≤ τ ω} ∩
      {ω | ω ∈ Legal D S (σ j) ∧ τ ω ≠ ⊤ ∧ σ j ω ≤ τ ω ∧ Together D S ω (tm (σ j) ω) (tm τ ω)}ᶜ) := fun j =>
    (Kn.of ((hσ j j.2).measurableSet_stopping_time_le hτ)).inter (tg_known E (hσ j j.2) hτ).compl
  refine ((Kn.of (finite_known hτ)).inter (Kn.all h1)).congr ?_
  have he' : ∀ᵐ ω ∂P, ∀ j : Fin k, ent D S H r j ω = σ j ω := ae_all_iff.2 fun j => he j j.2
  filter_upwards [ae_path E, hq, he'] with ω p q e
  have e2 : ∀ j : Fin k, tm (σ j) ω = tm (ent D S H r j) ω := fun j => by unfold tm; rw [e j]
  have e3 : ∀ j : Fin k, ω ∈ Legal D S (σ j) ↔ ω ∈ Legal D S (ent D S H r j) := fun j => by
    unfold Legal; simp only [mem_ofPred_eq, e2 j, e j]
  simp only [Past, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_compl_iff, e2, e3, ← e]
  refine and_congr_right fun ht => ⟨fun h j => ⟨(h j j.2).1, fun h' => (h j j.2).2 h'.2.2.2⟩, fun h j hj => ⟨(h ⟨j, hj⟩).1, fun h' => ?_⟩⟩
  have h2 := (h ⟨j, hj⟩).1
  exact (h ⟨j, hj⟩).2 ⟨ent_legal p q (h2.trans_lt (lt_top_iff_ne_top.2 ht)).ne, ht, h2, h'⟩

/-- **The entrance times are stopping times** of the legal observations, up to a null set. -/
theorem ent_stop (E : Exploration γ w P 𝒢 D S H pos) (hq : ∀ᵐ ω ∂P, Entries D S H ω r) (k : ℕ) : StopAE P 𝒢 (ent D S H r k) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    have h0 : ∀ x : ℕ × ℕ, StopAE P 𝒢 (hit D S H r (obs D S H γ (1 / ((x.1 : ℝ) + 1)) x.2)) := fun x =>
      hit_stop E r (obs_stop E (by positivity) x.2)
    choose τ hτ he using h0
    choose F hF1 hF2 hF3 using fun x => (past_known E hq ih (hτ x)).sub (hτ x)
    refine ⟨fun ω => ⨅ x, if ω ∈ F x then τ x ω else ⊤, IsStoppingTime.iInf fun x => stop_on (hτ x) (hF2 x), ?_⟩
    filter_upwards [ae_path E, hq, ae_all_iff.2 he, ae_all_iff.2 hF3] with ω p q e hF
    refine le_antisymm (le_iInf fun x => ?_) ?_
    · split_ifs with hx
      · have h1 := (hF x).2 hx
        have hne := h1.1
        rw [← e x] at hne ⊢
        obtain ⟨j, hj, hj1, hj2⟩ := entry_of_hit p q hne
        have ht : tm (τ x) ω = tm (hit D S H r (obs D S H γ (1 / ((x.1 : ℝ) + 1)) x.2)) ω := by unfold tm; rw [e x]
        refine le_trans (nth_mono (q.finite p) ?_) hj1
        by_contra hn
        exact (h1.2 j (not_le.1 hn)).2 (by rw [ht]; exact hj2)
      · exact le_top
    · by_cases h : ent D S H r k ω = ⊤
      · rw [h]; exact le_top
      · obtain ⟨n, i, hni⟩ := hit_of_entry p q h
        have h1 : τ (n, i) ω = ent D S H r k ω := (e (n, i)).symm.trans hni
        have h2 : tm (τ (n, i)) ω = tm (ent D S H r k) ω := by unfold tm; rw [h1]
        have hL := ent_legal p q h
        have h3 : ω ∈ F (n, i) := (hF (n, i)).1 ⟨by rw [h1]; exact h, fun j hj => by
          have := q.earlier p h (t := tm (ent D S H r k) ω) (by
            obtain ⟨g, hg⟩ := p.exists_gap hL.2.1 hL.2.2
            exact p.together g hg hg) hj
          rw [h1, h2]; exact ⟨by rw [← coe_tm h]; exact this.1, this.2⟩⟩
        refine (iInf_le _ (n, i)).trans ?_
        rw [ite_eq_left h3, h1]

end MoT.S06P7
