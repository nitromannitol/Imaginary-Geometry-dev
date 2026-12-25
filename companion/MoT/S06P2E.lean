import MoT.S06P2A

/-!
# P2, part E: the hitting and waiting times on a good path
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S06P2

open Anc6 Sk06

/-- The infimum of a set of times as an element of `[0,∞]`. -/
def inf (A : Set ℝ≥0) : WithTop ℝ≥0 := sInf ((fun t : ℝ≥0 => (t : WithTop ℝ≥0)) '' A)

theorem inf_le {A : Set ℝ≥0} {t : ℝ≥0} (h : t ∈ A) : inf A ≤ t := sInf_le ⟨t, h, rfl⟩

theorem inf_lt {A : Set ℝ≥0} {t : WithTop ℝ≥0} : inf A < t ↔ ∃ a ∈ A, (a : WithTop ℝ≥0) < t := by
  unfold inf; rw [sInf_lt_iff]; exact exists_mem_image

theorem inf_empty : inf ∅ = ⊤ := by unfold inf; rw [image_empty, sInf_empty]

theorem inf_ne_top {A : Set ℝ≥0} : inf A ≠ ⊤ ↔ A.Nonempty := by
  constructor
  · intro h; by_contra hn; rw [not_nonempty_iff_eq_empty] at hn; exact h (hn ▸ inf_empty)
  · rintro ⟨a, ha⟩; exact ((inf_le ha).trans_lt (WithTop.coe_lt_top a)).ne

theorem inf_eq {A : Set ℝ≥0} {m : ℝ≥0} (h : m ∈ A) (h' : ∀ a ∈ A, m ≤ a) : inf A = m :=
  (inf_le h).antisymm (le_sInf (by rintro _ ⟨a, ha, rfl⟩; exact WithTop.coe_le_coe.2 (h' a ha)))

/-- The first time from `s` on at which a continuous function is at least `c`. -/
theorem first {f : ℝ≥0 → ℝ} {a b s : ℝ≥0} (hf : ContinuousOn f (Ioo a b)) (hs : s ∈ Ioo a b) {c : ℝ}
    (hA : {t | s ≤ t ∧ t ∈ Ioo a b ∧ c ≤ f t}.Nonempty) :
    ∃ m, m ∈ {t | s ≤ t ∧ t ∈ Ioo a b ∧ c ≤ f t} ∧ (∀ t ∈ {t | s ≤ t ∧ t ∈ Ioo a b ∧ c ≤ f t}, m ≤ t) ∧ f m = max c (f s) ∧
      ∀ t, s ≤ t → t < m → f t < c := by
  obtain ⟨u, hu1, hu2, hu3⟩ := hA
  have hsub : Icc s u ⊆ Ioo a b := fun t ht => ⟨hs.1.trans_le ht.1, ht.2.trans_lt hu2.2⟩
  have hK : IsCompact (Icc s u ∩ f ⁻¹' Ici c) :=
    isCompact_Icc.of_isClosed_subset ((hf.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici) inter_subset_left
  obtain ⟨m, hm1, hm2⟩ := hK.exists_isLeast ⟨u, ⟨hu1, le_rfl⟩, hu3⟩
  have hmin : ∀ t, s ≤ t → c ≤ f t → t ≤ u → m ≤ t := fun t h1 h2 h3 => hm2 ⟨⟨h1, h3⟩, h2⟩
  have hlt : ∀ t, s ≤ t → t < m → f t < c := fun t h1 h2 => by
    by_contra hn
    exact (hmin t h1 (not_lt.1 hn) (h2.le.trans hm1.1.2)).not_gt h2
  refine ⟨m, ⟨hm1.1.1, hsub hm1.1, hm1.2⟩, fun t ht => ?_, ?_, hlt⟩
  · rcases le_total t u with h | h
    · exact hmin t ht.1 ht.2.2 h
    · exact hm1.1.2.trans h
  · rcases hm1.1.1.eq_or_lt with h | h
    · rw [← h]; exact (max_eq_right (by rw [h]; exact hm1.2)).symm
    · have h1 := hlt s le_rfl h
      rw [max_eq_left h1.le]
      refine le_antisymm ?_ hm1.2
      by_contra hn
      obtain ⟨t, ht1, ht2⟩ := intermediate_value_Icc h.le (hf.mono ((Icc_subset_Icc_right hm1.1.2).trans hsub)) ⟨h1.le, (not_le.1 hn).le⟩
      have h3 : t ≠ m := fun h' => hn (h' ▸ ht2).le
      exact (hlt t ht1.1 (lt_of_le_of_ne ht1.2 h3)).ne ht2

variable {γ : ℝ} {Ω : Type} {D : ℝ≥0 → Ω → ℝ} {S : ℕ → Ω → ℝ≥0} {H : ℝ≥0 → Ω → Fld quantumStrip} {pos : ℝ≥0 → Ω → ℝ} {ω : Ω}

theorem coe_tm {σ : Ω → WithTop ℝ≥0} (h : σ ω ≠ ⊤) : ((tm σ ω : ℝ≥0) : WithTop ℝ≥0) = σ ω := by
  unfold tm; lift σ ω to ℝ≥0 using h with s; rfl

theorem tm_eq {σ : Ω → WithTop ℝ≥0} {m : ℝ≥0} (h : σ ω = m) : tm σ ω = m := by unfold tm; rw [h]; rfl

namespace Path

variable (p : Path γ D S H pos ω)
include p

omit p in
theorem legal_of {σ τ : Ω → WithTop ℝ≥0} {m : ℝ≥0} (hτ : τ ω = m) (h : Together D S ω (tm σ ω) m) : ω ∈ Legal D S τ := by
  have h1 := tg_right h
  exact ⟨by rw [hτ]; exact WithTop.coe_ne_top, by rw [tm_eq hτ]; exact h1.1, by rw [tm_eq hτ]; exact h1.2⟩

/-- The set in the definitions of `hit` and `wait`, read in the gap of the cut. -/
theorem set_eq {σ : Ω → WithTop ℝ≥0} (hσ : ω ∈ Legal D S σ) (g : Gap D S ω) (hg : tm σ ω ∈ Ioo g.1.1 g.1.2) (q : ℝ≥0 → Prop) :
    {t | ω ∈ Legal D S σ ∧ tm σ ω ≤ t ∧ Together D S ω (tm σ ω) t ∧ q t} = {t | tm σ ω ≤ t ∧ t ∈ Ioo g.1.1 g.1.2 ∧ q t} := by
  ext t
  exact ⟨fun h => ⟨h.2.1, mem_gap g hg h.2.2.1, h.2.2.2⟩, fun h => ⟨hσ, h.1, p.together g hg h.2.1, h.2.2⟩⟩

theorem hit_spec (r : ℝ) (σ : Ω → WithTop ℝ≥0) (h : hit D S H r σ ω ≠ ⊤) :
    ω ∈ Legal D S σ ∧ ω ∈ Legal D S (hit D S H r σ) ∧ σ ω ≤ hit D S H r σ ω ∧
      Together D S ω (tm σ ω) (tm (hit D S H r σ) ω) ∧ a0 H (tm (hit D S H r σ) ω) ω = max r (a0 H (tm σ ω) ω) ∧
      ∀ t, tm σ ω ≤ t → t < tm (hit D S H r σ) ω → a0 H t ω < r := by
  have hne := inf_ne_top.1 h
  have hσ : ω ∈ Legal D S σ := by obtain ⟨t, ht⟩ := hne; exact ht.1
  obtain ⟨g, hg⟩ := p.exists_gap hσ.2.1 hσ.2.2
  have hs := p.set_eq hσ g hg fun t => r ≤ a0 H t ω
  rw [hs] at hne
  obtain ⟨m, h1, h2, h3, h4⟩ := first (p.continuousOn_a0 g) hg hne
  have e : hit D S H r σ ω = m := (congrArg inf hs).trans (inf_eq h1 h2)
  have hT := p.together g hg h1.2.1
  rw [tm_eq e]
  exact ⟨hσ, legal_of e hT, by rw [e, ← coe_tm hσ.1]; exact WithTop.coe_le_coe.2 h1.1, hT, h3, h4⟩

omit p in
theorem _root_.MoT.S06P2.hit_le {r : ℝ} {σ : Ω → WithTop ℝ≥0} {t : ℝ≥0} (hσ : ω ∈ Legal D S σ) (h : tm σ ω ≤ t)
    (hT : Together D S ω (tm σ ω) t) (hr : r ≤ a0 H t ω) : hit D S H r σ ω ≤ t := inf_le ⟨hσ, h, hT, hr⟩

theorem wait_spec {l : ℝ} (hl : 0 ≤ l) {σ : Ω → WithTop ℝ≥0} (hσ : ω ∈ Legal D S σ) :
    ω ∈ Legal D S (wait D S pos l σ) ∧ σ ω ≤ wait D S pos l σ ω ∧
      Together D S ω (tm σ ω) (tm (wait D S pos l σ) ω) ∧ pos (tm (wait D S pos l σ) ω) ω - pos (tm σ ω) ω = l := by
  obtain ⟨g, hg⟩ := p.exists_gap hσ.2.1 hσ.2.2
  have hs := p.set_eq hσ g hg fun t => l ≤ pos t ω - pos (tm σ ω) ω
  have hne : {t | tm σ ω ≤ t ∧ t ∈ Ioo g.1.1 g.1.2 ∧ l ≤ pos t ω - pos (tm σ ω) ω}.Nonempty := by
    obtain ⟨c, hc, hc'⟩ : pos (tm σ ω) ω + l ∈ (fun t => pos t ω) '' Ioo g.1.1 g.1.2 := by rw [(p.cut g).2.2]; trivial
    change pos c ω = _ at hc'
    refine ⟨c, ?_, hc, by linarith⟩
    by_contra hn
    have := (p.cut g).2.1 hc hg (not_le.1 hn)
    change pos c ω < pos (tm σ ω) ω at this; linarith
  obtain ⟨m, h1, h2, h3, h4⟩ := first ((p.cut g).1.sub continuousOn_const) hg hne
  have e : wait D S pos l σ ω = m := (congrArg inf hs).trans (inf_eq h1 h2)
  have hT := p.together g hg h1.2.1
  rw [tm_eq e]
  exact ⟨legal_of e hT, by rw [e, ← coe_tm hσ.1]; exact WithTop.coe_le_coe.2 h1.1, hT, by exact h3.trans (by simp only [Pi.sub_apply, sub_self, max_eq_left hl])⟩

omit p in
theorem _root_.MoT.S06P2.legal_of_wait {l : ℝ} {σ : Ω → WithTop ℝ≥0} (h : wait D S pos l σ ω ≠ ⊤) : ω ∈ Legal D S σ := by
  obtain ⟨t, ht⟩ := inf_ne_top.1 h; exact ht.1

end Path

end MoT.S06P2
