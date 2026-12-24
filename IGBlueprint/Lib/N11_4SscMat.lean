import IGBlueprint.Lib.N11_4SsnPth
import IGBlueprint.Lib.N11_4RmtHed

/-! # Node 11.4, `PocketStep`: matching of pieces in a closed set

`mat_gap`: two pieces which are off `C` but perhaps for their ends match. `mat_piece`: if two simple paths match in `Z ⊇ C`, and two pieces of them have the same points
in `C`, with corresponding ends, then the pieces match in `C`. -/

set_option autoImplicit false
open Set Filter Topology

noncomputable section

namespace IGBlueprint.Lib.N11_4Ssn
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rdp IGBlueprint.Lib.N11_4Rmt

variable {x x' : Curve} {C Z : Region} {p q p' q' : ℝ}

/-- Two pieces which are off `C` between their ends, and whose ends agree in `C`, match. -/
theorem mat_gap (hpq : p < q) (hpq' : p' < q') (h : ∀ t ∈ Ioo p q, x.run t ∉ C) (h' : ∀ t ∈ Ioo p' q', x'.run t ∉ C)
    (h0 : x.run p ∈ C ∨ x'.run p' ∈ C → x.run p = x'.run p') (h1 : x.run q ∈ C ∨ x'.run q' ∈ C → x.run q = x'.run q') : Mat C x x' p q p' q' := by
  have hc : 0 < (q' - p') / (q - p) := div_pos (sub_pos.2 hpq') (sub_pos.2 hpq)
  have hq : (q' - p') / (q - p) * (q - p) = q' - p' := div_mul_cancel₀ _ (sub_pos.2 hpq).ne'
  set c := (q' - p') / (q - p) with hcd
  refine ⟨fun t => p' + c * (t - p), fun s _ t _ hst => ?_, ?_, fun t ht hz => ?_⟩
  · show p' + c * (s - p) < p' + c * (t - p)
    nlinarith
  · refine Subset.antisymm ?_ fun v hv => ?_
    · rintro _ ⟨t, ht, rfl⟩
      exact ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
    · have e1 : c * ((v - p') / c) = v - p' := mul_div_cancel₀ _ hc.ne'
      refine ⟨p + (v - p') / c, ⟨by have := div_nonneg (sub_nonneg.2 hv.1) hc.le; linarith, ?_⟩, ?_⟩
      · have : (v - p') / c ≤ q - p := by
          rw [div_le_iff₀ hc]
          nlinarith [hv.2]
        linarith
      · show p' + c * (p + (v - p') / c - p) = v
        rw [add_sub_cancel_left, e1]
        ring
  · rcases ht.1.eq_or_lt with rfl | a1
    · have e : p' + c * (p - p) = p' := by ring
      simp only [e] at hz ⊢
      exact h0 hz
    rcases ht.2.eq_or_lt with rfl | a2
    · have e : p' + c * (t - p) = q' := by rw [hq]; ring
      simp only [e] at hz ⊢
      exact h1 hz
    · refine (hz.elim (h t ⟨a1, a2⟩) (h' _ ⟨?_, ?_⟩)).elim
      · have := mul_pos hc (sub_pos.2 a1); linarith
      · have := mul_lt_mul_of_pos_left (sub_lt_sub_right a2 p) hc
        linarith

theorem Mat.anti' (h : Mat Z x x' p q p' q') (hC : C ⊆ Z) : Mat C x x' p q p' q' := by
  obtain ⟨φ, a, b, c⟩ := h
  exact ⟨φ, a, b, fun t ht hz => c t ht (hz.imp (fun h => hC h) fun h => hC h)⟩

/-- **Pieces with the same points in `C` match in `C`.** -/
theorem mat_piece (hx : x.Simple) (hx' : x'.Simple) (hC : IsClosed C) (hCZ : C ⊆ Z) (H : Mat Z x x' 0 1 0 1) (hp : 0 ≤ p) (hpq : p < q) (hq : q ≤ 1)
    (hp' : 0 ≤ p') (hpq' : p' < q') (hq' : q' ≤ 1) (e : x.run '' Icc p q ∩ C = x'.run '' Icc p' q' ∩ C)
    (h0 : x.run p ∈ C ∨ x'.run p' ∈ C → x.run p = x'.run p') (h1 : x.run q ∈ C ∨ x'.run q' ∈ C → x.run q = x'.run q') : Mat C x x' p q p' q' := by
  obtain ⟨φ, m1, m2, m3⟩ := H
  have I1 : ∀ {t}, t ∈ Icc p q → t ∈ Icc (0 : ℝ) 1 := fun h => ⟨hp.trans h.1, h.2.trans hq⟩
  have I2 : ∀ {t}, t ∈ Icc p' q' → t ∈ Icc (0 : ℝ) 1 := fun h => ⟨hp'.trans h.1, h.2.trans hq'⟩
  have Iφ : ∀ {t}, t ∈ Icc (0 : ℝ) 1 → φ t ∈ Icc (0 : ℝ) 1 := fun h => m2 ▸ mem_image_of_mem φ h
  -- the clock takes the times of `C` in the one piece to those in the other
  have fwd : ∀ t ∈ Icc p q, x.run t ∈ C → φ t ∈ Icc p' q' ∧ x'.run (φ t) = x.run t := fun t ht hc => by
    have e1 := m3 t (I1 ht) (Or.inl (hCZ hc))
    obtain ⟨⟨t', ht', e2⟩, -⟩ := e.subset ⟨mem_image_of_mem _ ht, hc⟩
    have : t' = φ t := hx' (I2 ht') (Iφ (I1 ht)) (e2.trans e1)
    exact ⟨this ▸ ht', e1.symm⟩
  have bwd : ∀ t' ∈ Icc p' q', x'.run t' ∈ C → ∃ t ∈ Icc p q, x.run t ∈ C ∧ φ t = t' := fun t' ht' hc => by
    obtain ⟨⟨t, ht, e2⟩, -⟩ := e.symm.subset ⟨mem_image_of_mem _ ht', hc⟩
    have hc' : x.run t ∈ C := by rw [e2]; exact hc
    refine ⟨t, ht, hc', hx' (Iφ (I1 ht)) (I2 ht') ((fwd t ht hc').2.trans e2)⟩
  set E := Icc p q ∩ x.run ⁻¹' C with hE
  have cE : IsCompact E := isCompact_Icc.inter_right (hC.preimage (N17_2Window.continuous_run x))
  rcases E.eq_empty_or_nonempty with h | hne
  · have n1 : ∀ t ∈ Icc p q, x.run t ∉ C := fun t ht hc => (h ▸ (⟨ht, hc⟩ : t ∈ E) : t ∈ (∅ : Set ℝ))
    refine mat_off hpq hpq' n1 fun t' ht' hc => ?_
    obtain ⟨t, ht, hc', -⟩ := bwd t' ht' hc
    exact n1 t ht hc'
  obtain ⟨a, haE, ha⟩ := cE.exists_isLeast hne
  obtain ⟨b, hbE, hb⟩ := cE.exists_isGreatest hne
  have fa := fwd a haE.1 haE.2
  have fb := fwd b hbE.1 hbE.2
  have hab : a ≤ b := ha hbE
  have ha' : ∀ t' ∈ Icc p' q', x'.run t' ∈ C → φ a ≤ t' := fun t' ht' hc => by
    obtain ⟨t, ht, hc', rfl⟩ := bwd t' ht' hc
    exact m1.monotoneOn (I1 haE.1) (I1 ht) (ha ⟨ht, hc'⟩)
  have hb' : ∀ t' ∈ Icc p' q', x'.run t' ∈ C → t' ≤ φ b := fun t' ht' hc => by
    obtain ⟨t, ht, hc', rfl⟩ := bwd t' ht' hc
    exact m1.monotoneOn (I1 ht) (I1 hbE.1) (hb ⟨ht, hc'⟩)
  have mid : Mat C x x' a b (φ a) (φ b) := by
    have hs : Icc a b ⊆ Icc (0 : ℝ) 1 := fun t ht => ⟨(I1 haE.1).1.trans ht.1, ht.2.trans (I1 hbE.1).2⟩
    refine ⟨φ, m1.mono hs, ?_, fun t ht hz => m3 t (hs ht) (hz.imp (fun h => hCZ h) fun h => hCZ h)⟩
    refine Subset.antisymm ?_ fun v hv => ?_
    · rintro _ ⟨t, ht, rfl⟩
      exact ⟨m1.monotoneOn (I1 haE.1) (hs ht) ht.1, m1.monotoneOn (hs ht) (I1 hbE.1) ht.2⟩
    · obtain ⟨t, ht, rfl⟩ : v ∈ φ '' Icc 0 1 :=
        m2.symm ▸ (⟨(Iφ (I1 haE.1)).1.trans hv.1, hv.2.trans (Iφ (I1 hbE.1)).2⟩ : v ∈ Icc (0 : ℝ) 1)
      exact ⟨t, ⟨(m1.le_iff_le (I1 haE.1) ht).1 hv.1, (m1.le_iff_le ht (I1 hbE.1)).1 hv.2⟩, rfl⟩
  have pp : p ∈ Icc p q := ⟨le_rfl, hpq.le⟩
  have pp' : p' ∈ Icc p' q' := ⟨le_rfl, hpq'.le⟩
  have qq : q ∈ Icc p q := ⟨hpq.le, le_rfl⟩
  have qq' : q' ∈ Icc p' q' := ⟨hpq'.le, le_rfl⟩
  -- the first piece
  have left : ∀ {r r' : ℝ}, Mat C x x' a r (φ a) r' → a ≤ r → Mat C x x' p r p' r' := fun {r r'} h har => by
    rcases haE.1.1.eq_or_lt with h2 | h2
    · have hc : x.run p ∈ C := h2 ▸ haE.2
      have : φ a = p' := hx' (Iφ (I1 haE.1)) (I2 pp') (by rw [fa.2, ← h2]; exact h0 (Or.inl hc))
      rw [h2, ← this]; exact h
    · have h3 : p' < φ a := fa.1.1.lt_of_ne fun h4 => by
        have hc : x'.run p' ∈ C := by rw [h4, fa.2]; exact haE.2
        exact h2.ne (hx (I1 pp) (I1 haE.1) (by rw [h0 (Or.inr hc), h4, fa.2]))
      refine (mat_gap h2 h3 (fun t ht hc => ?_) (fun t ht hc => ?_) h0 fun _ => fa.2.symm).glue h2.le har h
      · exact not_le.2 ht.2 (ha ⟨⟨ht.1.le, ht.2.le.trans haE.1.2⟩, hc⟩)
      · exact not_le.2 ht.2 (ha' t ⟨ht.1.le, ht.2.le.trans fa.1.2⟩ hc)
  refine left ?_ haE.1.2
  rcases hbE.1.2.eq_or_lt with h2 | h2
  · have hc : x.run q ∈ C := h2 ▸ hbE.2
    have : φ b = q' := hx' (Iφ (I1 hbE.1)) (I2 qq') (by rw [fb.2, h2]; exact h1 (Or.inl hc))
    rw [← h2, ← this]; exact mid
  · have h3 : φ b < q' := fb.1.2.lt_of_ne fun h4 => by
      have hc : x'.run q' ∈ C := by rw [← h4, fb.2]; exact hbE.2
      exact h2.ne (hx (I1 hbE.1) (I1 qq) (by rw [h1 (Or.inr hc), ← h4, fb.2]))
    refine mid.glue hab h2.le (mat_gap h2 h3 (fun t ht hc => ?_) (fun t ht hc => ?_) (fun _ => fb.2.symm) h1)
    · exact not_le.2 ht.1 (hb ⟨⟨hbE.1.1.trans ht.1.le, ht.2.le⟩, hc⟩)
    · exact not_le.2 ht.1 (hb' t ⟨fb.1.1.trans ht.1.le, ht.2.le⟩ hc)

end IGBlueprint.Lib.N11_4Ssn
