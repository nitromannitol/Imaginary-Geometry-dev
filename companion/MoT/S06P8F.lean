import IGBlueprint.Lib.N76_1FinTransport
import LQGMetric.Papers.CONF.S3D112M2
import MoT.S06P8E
import MoT.S06P8AC
import MoT.S06P2A
import MoT.S06P8B

/-!
# 6.P8, part F: the list of a level is the thinning of the list of a lower level, for one chain and for one path

`chain_thin`: a labelled chain; `gap_nth`: an exploration path, the entrance times of two levels `ρ < ρ'` in the same gap.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S06P8

open Anc6 Sk06 S06P2

variable {γ ρ ρ' : ℝ}

/-! ## A labelled chain -/

section Chain
variable {r : RawChain HField}

theorem chainMark_of_pick (hr : S06P8A.GoodLab r) {k i : ℕ} (h : IsPick γ ρ r k i) : chainMark γ ρ r k = recenter ρ (toStrip γ (fieldAt r i)) := by
  have hex : ∃ i, IsPick γ ρ r k i := ⟨i, h⟩
  unfold chainMark
  rw [dite_eq_left hex, S06P8A.isPick_unique hr hex.choose_spec h]

theorem chain_thin (hρ : ρ < ρ') (hr : S06P8A.GoodLab r) (hex : ∀ k, ∃ i, IsPick γ ρ r k i) (hL : GoodList ρ (chainMark γ ρ r)) :
    chainMark γ ρ' r = thinList ρ' (chainMark γ ρ r) := by
  choose i hi using hex
  have hmk := fun k => chainMark_of_pick hr (hi k)
  have hsub : upSet γ ρ' r ⊆ upSet γ ρ r := by
    rintro s ⟨j, h1, h2, x, hx⟩; exact ⟨j, h1, h2, x, hρ.le.trans hx⟩
  have hne : ∀ k, nthTime (upSet γ ρ r) k ≠ nthTime (upSet γ ρ r) (k + 1) := fun k h => by
    refine hL.not_const k fun j hj => ?_
    have h1 : IsPick γ ρ r k (i j) := ⟨(hi j).1, (hi j).2.1, (hi j).2.2.trans (nthTime_const h hj)⟩
    rw [hmk, hmk, S06P8A.isPick_unique hr h1 (hi k)]
  have hN : ∀ k, IsNth (upSet γ ρ r) k (lab r (i k)).toNNReal := fun k => by
    obtain ⟨t, ht⟩ := isNth_of_attained (A := upSet γ ρ r) (fun k => ⟨(lab r (i k)).toNNReal, ⟨i k, (hi k).1, rfl, (hi k).2.1⟩, (hi k).2.2.symm⟩) hne k
    have := (hi k).2.2.trans ht.nthTime_eq
    rwa [← WithTop.coe_injective this] at ht
  have hup : ∀ j, Up ρ' (chainMark γ ρ r j) ↔ Reaches γ ρ' (fieldAt r (i j)) := fun j => by
    rw [hmk]; exact up_slide _
  have hinf := hL.infinite ρ'
  funext k
  set m := Nat.nth (fun j => Up ρ' (chainMark γ ρ r j)) k with hm
  have hqm : Up ρ' (chainMark γ ρ r m) := Nat.nth_mem_of_infinite hinf k
  have hcount : Nat.count (fun j => Up ρ' (chainMark γ ρ r j)) m = k := Nat.count_nth_of_infinite hinf k
  have hmem : ∀ j, Up ρ' (chainMark γ ρ r j) ↔ (lab r (i j)).toNNReal ∈ upSet γ ρ' r := fun j => by
    rw [hup]
    constructor
    · intro h; exact ⟨i j, (hi j).1, rfl, h⟩
    · rintro ⟨l, h1, h2, h3⟩
      have h4 : IsPick γ ρ r j l := ⟨h1, h3.imp fun x hx => hρ.le.trans hx, by rw [h2]; exact (hi j).2.2⟩
      rwa [S06P8A.isPick_unique hr h4 (hi j)] at h3
  have key : IsNth (upSet γ ρ' r) (Nat.count (fun j => Up ρ' (chainMark γ ρ r j)) m) (lab r (i m)).toNNReal := by
    refine IsNth.thin (G := ℝ≥0) (B := upSet γ ρ' r) (e := id) (e' := id) (A := upSet γ ρ r) (p := fun s => s ∈ upSet γ ρ' r)
      ?_ (image_id _) (injOn_id _) (injOn_id _) (fun _ _ _ _ => Iff.rfl) ((hmem m).1 hqm) (hN m) fun j t ht _ => ?_
    · rw [image_id]; ext s; exact ⟨fun h => ⟨hsub h, h⟩, fun h => h.2⟩
    · have := WithTop.coe_injective (ht.nthTime_eq.symm.trans (hN j).nthTime_eq)
      rw [this]; exact hmem j
  rw [hcount] at key
  have h5 : IsPick γ ρ' r k (i m) := ⟨(hi m).1, (hup m).1 hqm, key.nthTime_eq.symm⟩
  show _ = recenter ρ' (chainMark γ ρ r m)
  rw [chainMark_of_pick hr h5]
  have h6 := (hL.start m).1.isLeast hρ hqm
  rw [recenter_eq h6]
  have h7 := hmk m
  unfold recenter at h7
  have h8 : toStrip γ (fieldAt r (i m)) = slide (-sInf {x | mode 0 (toStrip γ (fieldAt r (i m))) x = ρ}) (chainMark γ ρ r m) := by
    conv_rhs => rw [h7]
    rw [S06O3.slide_slide, neg_add_cancel, S06O3.slide_zero]
  rw [h8, recenter_slide h6]

end Chain

/-! ## One path -/

section Gaps
variable {Ω : Type} {D : ℝ≥0 → Ω → ℝ} {S : ℕ → Ω → ℝ≥0} {H : ℝ≥0 → Ω → Fld quantumStrip} {pos : ℝ≥0 → Ω → ℝ} {ω : Ω}

theorem gap_cases (g g' : Gap D S ω) : g = g' ∨ g.1.2 ≤ g'.1.1 ∨ g'.1.2 ≤ g.1.1 := by
  rcases lt_trichotomy g.1.1 g'.1.1 with h | h | h
  · exact Or.inr (Or.inl (not_lt.1 fun h' => g.2.1.empty _ ⟨h, h'⟩ g'.2.1.left))
  · refine Or.inl (Subtype.ext (Prod.ext h ?_))
    rcases lt_trichotomy g.1.2 g'.1.2 with h' | h' | h'
    · exact absurd g.2.1.right (g'.2.1.empty _ ⟨h ▸ g.2.1.lt, h'⟩)
    · exact h'
    · exact absurd g'.2.1.right (g.2.1.empty _ ⟨h.symm ▸ g'.2.1.lt, h'⟩)
  · exact Or.inr (Or.inr (not_lt.1 fun h' => g'.2.1.empty _ ⟨h, h'⟩ g.2.1.left))

variable (D S H ω ρ) in
/-- The conclusion of 6.P7a for one path and one level. -/
def EntOK : Prop := (∀ j, (entSet D S H ρ ω ∩ Iic (S j ω)).Finite) ∧
  (∀ t ∈ entSet D S H ρ ω, ∃ g : Gap D S ω, t ∈ Ioo g.1.1 g.1.2) ∧
  ∀ g : Gap D S ω, ((∃ x, ρ ≤ mode 0 (H g.mid ω) x) → ∃! t, t ∈ Ioo g.1.1 g.1.2 ∧ t ∈ entSet D S H ρ ω) ∧
    ((∃ t ∈ Ioo g.1.1 g.1.2, t ∈ entSet D S H ρ ω) → ∃ x, ρ ≤ mode 0 (H g.mid ω) x)

theorem EntOK.finite (p : Path γ D S H pos ω) (h : EntOK ρ D S H ω) (T : ℝ≥0) : (entSet D S H ρ ω ∩ Iic T).Finite := by
  obtain ⟨j, hj⟩ := p.exhaust T
  exact (h.1 j).subset fun a ha => ⟨ha.1, ha.2.trans hj⟩

/-- At an entrance time the level is hit first at `x = 0`. -/
theorem ent_isLeast (p : Path γ D S H pos ω) {g : Gap D S ω} {t : ℝ≥0} (ht : t ∈ entSet D S H ρ ω) (hg : t ∈ Ioo g.1.1 g.1.2) :
    IsLeast {x | mode 0 (H t ω) x = ρ} 0 := by
  refine ⟨ht.2.2.1, fun x hx => ?_⟩
  by_contra h
  have h : x < 0 := not_le.1 h
  obtain ⟨s, hs, hs'⟩ : pos t ω + x ∈ (fun t => pos t ω) '' Ioo g.1.1 g.1.2 := by rw [(p.cut g).2.2]; trivial
  change pos s ω = _ at hs'
  have h1 : s < t := ((p.cut g).2.1.lt_iff_lt hs hg).1 (show pos s ω < pos t ω by linarith)
  have h2 := ht.2.2.2 s h1 (p.together g hs hg)
  rw [p.a0_eq (p.together g hg hs), show pos s ω - pos t ω = x by linarith] at h2
  exact h2.ne hx

/-- **The entrance times of two levels.** An entrance time `t'` of the higher level and the entrance time `t` of the lower level in the same gap: the place of `t'` is the
number of entries before `t` which reach the higher level, and the mark of `t'` is the recentered mark of `t`. Every entry of the lower level which reaches the higher level occurs. -/
theorem gap_nth (hρ : ρ < ρ') (p : Path γ D S H pos ω) (h : EntOK ρ D S H ω) (h' : EntOK ρ' D S H ω) :
    ∃ C : ℝ≥0 → ℝ≥0 → Prop, (∀ t' ∈ entSet D S H ρ' ω, ∃ t, C t t') ∧ (∀ t ∈ entSet D S H ρ ω, Up ρ' (H t ω) → ∃ t', C t t') ∧
      ∀ t t', C t t' → t ∈ entSet D S H ρ ω ∧ Up ρ' (H t ω) ∧ recenter ρ' (H t ω) = H t' ω ∧
        ∀ (m : ℕ) (q : ℕ → Prop), IsNth (entSet D S H ρ ω) m t → (∀ j s, IsNth (entSet D S H ρ ω) j s → j < m → (q j ↔ Up ρ' (H s ω))) →
          IsNth (entSet D S H ρ' ω) (Nat.count q m) t' := by
  let B : Set (Gap D S ω) := {g | ∃ x, ρ' ≤ mode 0 (H g.mid ω) x}
  have hB : ∀ g ∈ B, ∃ x, ρ ≤ mode 0 (H g.mid ω) x := fun g ⟨x, hx⟩ => ⟨x, hρ.le.trans hx⟩
  let e : Gap D S ω → ℝ≥0 := fun g => if h : ∃ t, t ∈ Ioo g.1.1 g.1.2 ∧ t ∈ entSet D S H ρ ω then h.choose else 0
  let e' : Gap D S ω → ℝ≥0 := fun g => if h : ∃ t, t ∈ Ioo g.1.1 g.1.2 ∧ t ∈ entSet D S H ρ' ω then h.choose else 0
  have he : ∀ g ∈ B, e g ∈ Ioo g.1.1 g.1.2 ∧ e g ∈ entSet D S H ρ ω := fun g hg => by
    have hex := ((h.2.2 g).1 (hB g hg)).exists
    simp only [e, dite_eq_left hex]; exact hex.choose_spec
  have he' : ∀ g ∈ B, e' g ∈ Ioo g.1.1 g.1.2 ∧ e' g ∈ entSet D S H ρ' ω := fun g hg => by
    have hex := ((h'.2.2 g).1 hg).exists
    simp only [e', dite_eq_left hex]; exact hex.choose_spec
  have hup : ∀ g : Gap D S ω, ∀ t ∈ Ioo g.1.1 g.1.2, Up ρ' (H t ω) ↔ g ∈ B := fun g t ht => by
    rw [p.chart _ _ (p.together g (mid_mem g) ht)]; exact up_slide _
  have hinj : ∀ f : Gap D S ω → ℝ≥0, (∀ g ∈ B, f g ∈ Ioo g.1.1 g.1.2) → InjOn f B := fun f hf g hg g' hg' hgg => by
    have h1 := hf g hg
    have h2 := hf g' hg'
    rw [← hgg] at h2
    rcases gap_cases g g' with h3 | h3 | h3
    · exact h3
    · exact absurd (h1.2.trans_le h3) (not_lt.2 h2.1.le)
    · exact absurd (h2.2.trans_le h3) (not_lt.2 h1.1.le)
  have hlt : ∀ f f' : Gap D S ω → ℝ≥0, (∀ g ∈ B, f g ∈ Ioo g.1.1 g.1.2) → (∀ g ∈ B, f' g ∈ Ioo g.1.1 g.1.2) →
      ∀ g₁ ∈ B, ∀ g₂ ∈ B, f g₁ < f g₂ → f' g₁ < f' g₂ := fun f f' hf hf' g₁ h1 g₂ h2 h3 => by
    rcases gap_cases g₁ g₂ with h4 | h4 | h4
    · rw [h4] at h3; exact absurd h3 (lt_irrefl _)
    · exact (hf' g₁ h1).2.trans_le (h4.trans (hf' g₂ h2).1.le)
    · exact absurd ((hf g₂ h2).2.trans_le (h4.trans (hf g₁ h1).1.le)) (not_lt.2 h3.le)
  have hA : e '' B = {t ∈ entSet D S H ρ ω | Up ρ' (H t ω)} := by
    ext t
    constructor
    · rintro ⟨g, hg, rfl⟩; exact ⟨(he g hg).2, (hup g _ (he g hg).1).2 hg⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨g, hg⟩ := h.2.1 t h1
      have hgB := (hup g t hg).1 h2
      exact ⟨g, hgB, ((h.2.2 g).1 (hB g hgB)).unique (he g hgB) ⟨hg, h1⟩⟩
  have hA' : e' '' B = entSet D S H ρ' ω := by
    ext t
    constructor
    · rintro ⟨g, hg, rfl⟩; exact (he' g hg).2
    · intro h1
      obtain ⟨g, hg⟩ := h'.2.1 t h1
      have hgB : g ∈ B := (h'.2.2 g).2 ⟨t, hg, h1⟩
      exact ⟨g, hgB, ((h'.2.2 g).1 hgB).unique (he' g hgB) ⟨hg, h1⟩⟩
  have i1 := fun g hg => (he g hg).1
  have i2 := fun g hg => (he' g hg).1
  refine ⟨fun t t' => ∃ g ∈ B, e g = t ∧ e' g = t', fun t' ht' => ?_, fun t ht hu => ?_, ?_⟩
  · obtain ⟨g, hg, rfl⟩ := hA'.symm.subset ht'
    exact ⟨_, g, hg, rfl, rfl⟩
  · obtain ⟨g, hg, rfl⟩ := hA.symm.subset (show t ∈ {t ∈ entSet D S H ρ ω | Up ρ' (H t ω)} from ⟨ht, hu⟩)
    exact ⟨_, g, hg, rfl, rfl⟩
  · rintro _ _ ⟨g, hg, rfl, rfl⟩
    refine ⟨(he g hg).2, (hup g _ (i1 g hg)).2 hg, ?_, fun m q hm hq => ?_⟩
    · rw [p.chart _ _ (p.together g (i2 g hg) (i1 g hg)), recenter_slide (ent_isLeast p (he' g hg).2 (i2 g hg)), S06O3.slide_zero]
    · exact IsNth.thin hA hA' (hinj e i1) (hinj e' i2)
        (fun g₁ h1 g₂ h2 => ⟨hlt e e' i1 i2 g₁ h1 g₂ h2, hlt e' e i2 i1 g₁ h1 g₂ h2⟩) hg hm hq

end Gaps

end MoT.S06P8
