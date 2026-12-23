import IGBlueprint.Lib.S2_N11_4Frames
import IGBlueprint.Lib.N11_3FinGeo
import IGBlueprint.Lib.N14_1RecordLimit
import IGBlueprint.Lib.N15_1Simple

noncomputable section

open MeasureTheory Set Filter Topology Complex

namespace IGBlueprint
namespace Lib.N11_4F

open IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4R

namespace Front

/-- A point of the box area of a label is in the window. -/
theorem band_near (e : End) {L : ℝ} (hL : 0 < L) {p : Sph} (hh : p ∈ half) (hb : p ∈ band 0 (L / 2)) :
    p ∈ e.near (-(4 * L)) := by
  obtain ⟨z, hz, rfl⟩ := hh
  have hz0 : z ≠ 0 := by
    rintro rfl
    exact lt_irrefl _ (show (0 : ℂ).im > 0 from hz)
  have hne : pt z ≠ pole := OnePoint.coe_ne_infty z
  have hu : Real.log ‖z‖ ≤ L / 2 := by
    by_contra h
    exact hb.1 (Or.inr ⟨fun k => hz0 (OnePoint.coe_injective k), show 0 + L / 2 < Real.log ‖z‖ by linarith⟩)
  have hl : -(L / 2) ≤ Real.log ‖z‖ := by
    by_contra h
    exact hb.2 (Or.inr ⟨hne, show Real.log ‖z‖ < 0 - L / 2 by linarith⟩)
  show low (- -(4 * L)) (e.turn (pt z))
  rw [neg_neg]
  cases e
  · exact Or.inr ⟨hne, show Real.log ‖z‖ < 4 * L by linarith⟩
  · have e1 : End.top.turn (pt z) = pt (-z⁻¹) := by
      show exchange (OnePoint.some z) = pt (-z⁻¹)
      simp [exchange, invert, hz0, dilation, atInfinity, pt]
    rw [e1]
    refine Or.inr ⟨OnePoint.coe_ne_infty _, ?_⟩
    show Real.log ‖-z⁻¹‖ < 4 * L
    rw [norm_neg, norm_inv, Real.log_inv]
    linarith

/-- Fronts and arrival arcs of a labelled box stay in the window. -/
theorem of_label {A : ArcLabel} {e : End} {L n : ℝ} {N : ℕ} {H : ℝ} {F : BoxData} (hL : 0 < L)
    (hbox : LabelBox A e N H F) (hB : A.B.valid) (harea : A.B.area ⊆ band 0 (L / 2))
    (hT : Through A.broad e L n) (c : Curve) (hc : F.front c ∨ F.arrivalArc c)
    (hch : c.trace ⊆ closure half) : c.trace ⊆ e.near (-(4 * L)) := by
  have hfol : ∀ d : Curve, A.broad.follows d → d.trace ⊆ closure half → d.trace ⊆ e.near (-(4 * L)) := by
    rintro d ⟨a, ⟨a0, a1, am⟩, hp⟩ hd q hq
    have hq' := hq
    obtain ⟨t, ht, rfl⟩ := hq
    have hex : ∃ i < A.broad.n, t ∈ Icc (a i) (a (i + 1)) := by
      have : ∀ m, m ≤ A.broad.n → t ≤ a m → 0 < m → ∃ i < m, t ∈ Icc (a i) (a (i + 1)) := by
        intro m
        induction m with
        | zero => intro _ _ h; exact absurd h (lt_irrefl 0)
        | succ m ih =>
          intro hm htm _
          rcases le_or_gt (a m) t with h | h
          · exact ⟨m, Nat.lt_succ_self m, h, htm⟩
          rcases Nat.eq_zero_or_pos m with rfl | hm0
          · exact absurd ht.1 (not_le.2 (a0 ▸ h))
          obtain ⟨i, hi, hit⟩ := ih (by omega) h.le hm0
          exact ⟨i, hi.trans (Nat.lt_succ_self m), hit⟩
      have hn : 0 < A.broad.n := by
        rcases Nat.eq_zero_or_pos A.broad.n with h | h
        · rw [h] at a1
          exact absurd (a0.symm.trans a1) zero_ne_one
        · exact h
      exact this _ le_rfl (a1.symm ▸ ht.2) hn
    obtain ⟨i, hi, hti⟩ := hex
    have h01 : ∀ j ≤ A.broad.n, a j ∈ unitInterval := by
      have mono : ∀ j k, j ≤ k → k ≤ A.broad.n → a j ≤ a k := by
        intro j k hjk
        induction hjk with
        | refl => exact fun _ => le_rfl
        | step _ ih => exact fun hk => (ih (by omega)).trans (am _ (by omega))
      exact fun j hj => ⟨a0 ▸ mono 0 j (Nat.zero_le j) hj, a1 ▸ mono j _ hj le_rfl⟩
    have hmem : d.run t ∈ (d.part (a i) (a (i + 1))).trace := by
      rw [N15_1.trace_part d (h01 i hi.le).1 (am i hi) (h01 (i + 1) hi).2]
      exact mem_image_of_mem _ hti
    exact hT.banks i hi ⟨hp i hi hmem, hd hq'⟩
  rcases hc with hf | ha
  swap
  · exact hfol c (hbox.outer ▸ ha.2) hch
  obtain ⟨h1, -, h3, h4, -⟩ := hf
  have hE : F.box.valid := hbox.box ▸ hB
  obtain ⟨T, σ, k, -, -⟩ := N11_3Fin.exists_cut hE c
  have hcC := N11_3Fin.run_cont c
  have hσ : σ ∈ unitInterval := ⟨k.σ_mem.1, k.σ_mem.2.trans k.T_mem.2⟩
  have htr : c.trace = (F.box.toV c).trace ∪ (F.box.crossing c).trace := by
    conv_lhs => rw [h1, k.toW]
    rw [k.toV, k.cross, N11_3Fin.seg_trace hcC N11_3Fin.I0 k.T_mem,
      N11_3Fin.seg_trace hcC N11_3Fin.I0 hσ, N11_3Fin.seg_trace hcC hσ k.T_mem,
      uIcc_of_le k.T_mem.1, uIcc_of_le k.σ_mem.1, uIcc_of_le k.σ_mem.2, ← image_union,
      Icc_union_Icc_eq_Icc k.σ_mem.1 k.σ_mem.2]
  intro q hq
  have hq' := hch hq
  rw [htr] at hq
  rcases hq with hq | hq
  · have hsub : (F.box.toV c).trace ⊆ closure half := fun x hx => hch (htr ▸ Or.inl hx)
    have hr := hfol (F.box.toV c).rev (hbox.outer ▸ h4)
    rw [N14_1.trace_rev_eq] at hr
    exact hr hsub hq
  · have hcr := (hbox.valid.2.2.2.2.2.2.2.1 _ h3).2.2.2 hq
    have hq2 : q ∈ A.B.area := by
      rw [← hbox.box]
      exact image_mono (fun w hw => hw.1.1) hcr
    exact band_near e hL (hB.2.2 hq2) (harea hq2)

end Front

theorem front_window (J : Junction) (hJ : J.OK) (κ : Shape) (hκ : J.allows κ) (c : Curve)
    (hc : (J.box κ).F.front c ∨ (J.box κ).F.arrivalArc c) (hch : c.trace ⊆ closure half) :
    c.trace ⊆ J.e.near (-(4 * J.L)) := by
  have hmid : (J.mid J.i).front c ∨ (J.mid J.i).arrivalArc c → c.trace ⊆ J.e.near (-(4 * J.L)) := by
    intro h
    have hv := hJ.valid.1 J.i
    exact Front.of_label hJ.pos (hJ.models.midBox J.i) hv.1 hv.2.1 (hJ.models.midThrough J.i).1 c h hch
  cases κ with
  | redraw => exact hmid hc
  | free => exact hmid hc
  | walk s =>
    have hv := hJ.valid.2.1 J.h s hκ
    exact Front.of_label hJ.pos (hJ.models.edgeBox J.h s hκ) hv.1 hv.2.1
      (hJ.models.edgeThrough J.h s hκ) c hc hch

end Lib.N11_4F
end IGBlueprint

