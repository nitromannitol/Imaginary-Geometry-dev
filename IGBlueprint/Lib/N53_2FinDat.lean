import IGBlueprint.Lib.N53_2FinStr
import IGBlueprint.Lib.N48_4FinCel

/-!
# Node 53.2: the data of one section

`strip_data`: the path `S` through the lenses, one lens `l` whose chord is stopped at `τ`, and a domain `U` which contains the exterior of the cut. Then the
past has its two feet (`Raw`) and the hydrodynamic chart gives the flank (`Flank`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N53_2Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N48_4Fin
open IGBlueprint.Lib.N29_5Fin (lineArc lt pk packed_trace between_eq lineArc_mid)
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.N48_2Fin (Fc Ex)

variable {a c : Passage} {T : Set Lens} {B : Lens → Curve} {φ : Lens → ℝ → ℝ} {S : ℝ → ℂ} {l : Lens} {τ W₀ : ℝ} {U : Window}

/-- A bank of the chart is the part of its wall between entry and exit. -/
theorem bank_wall {e : Passage} (he : ProperLine e.pos) {s : Side} {u w : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hw : w ∈ Icc (0 : ℝ) 1) (huw : u < w)
    (h1 : l.entry = pt (lineArc e.pos u)) (h2 : l.exit = pt (lineArc e.pos w))
    (hb : (e.packedLine.between l.entry l.exit).openTrace = bank l.chart s.opp) :
    ∀ x : ℝ, 0 < s.sign * x → ∃ y ∈ Ioo u w, l.chart (exchange (realPt x)) = pt (lineArc e.pos y) := fun x hx => by
  have hx0 : x ≠ 0 := fun h => by rw [h, mul_zero] at hx; exact lt_irrefl _ hx
  have h3 : -x⁻¹ ∈ s.opp.ray := by
    show 0 < s.opp.sign * -x⁻¹
    cases s <;> simp only [Side.sign, Side.opp] at hx ⊢
    · have := inv_lt_zero.2 (show x < 0 by linarith); linarith
    · have := inv_pos.2 (show 0 < x by linarith); linarith
  have h4 : l.chart (exchange (realPt x)) ∈ bank l.chart s.opp := by
    rw [N9_4Fin.exch_real hx0]; exact ⟨_, ⟨_, h3, rfl⟩, rfl⟩
  rw [← hb, h1, h2, (between_eq he hu hw huw).2] at h4
  obtain ⟨_, ⟨y, hy, rfl⟩, e1⟩ := h4
  exact ⟨y, hy, e1.symm⟩

theorem not_con {e e' : Passage} (he : ProperLine e.pos) (he' : ProperLine e'.pos) {t : ℝ} (h : Real.sigmoid t ∉ Con e e') : e.pos t ∉ range e'.pos := by
  rintro ⟨t', h1⟩
  refine h ⟨Ioo_subset_Icc_self (sig_mem t), Real.sigmoid t', Ioo_subset_Icc_self (sig_mem t'), ?_⟩
  rw [lineArc_mid (sig_mem t), lineArc_mid (sig_mem t'), lt_sig, lt_sig, h1]

/-- **The past and the flank of one section.** -/
theorem strip_data (H : Run a c T B φ S) (hl : l ∈ T) (hτ : τ ∈ Ioo (0 : ℝ) 1) (C : CCut ((B l).part 0 τ) W₀)
    (hU : ∀ z ∈ IGBlueprint.H, Fl l ((B l).part 0 τ) z ∈ Om U) :
    ∃ l₀ h₀ : ℝ, Raw a.pos c.pos (Pas S (Real.sigmoid (φ l τ))) l₀ h₀ ∧
      Flank U a.pos c.pos (Pas S (Real.sigmoid (φ l τ))) l₀ h₀ (Fl l ((B l).part 0 τ)) (fun t => Fl l ((B l).part 0 τ) t)
        (((B l).part 0 τ).endImage .left) (((B l).part 0 τ).endImage .right) := by
  obtain ⟨s₀, s₁, t₀, t₁, hC, W, W'⟩ := exists_wal H.str H.inc H.all H.one
  obtain ⟨P, hP⟩ := H.exists_pos W
  obtain ⟨P', hP'⟩ := H.exists_pos W'
  have hv := (H.inc l hl).1
  have hc := H.cpt l hl
  have hw := (H.inc l hl).2.2
  have hbL := bank_wall (s := .left) H.str.la (W.Zs (W.uZ l hl)) (W.Zs (W.wZ l hl)) (W.uw l hl) (W.en l hl) (W.ex l hl) hw.2.2.1
  have hbR := bank_wall (s := .right) H.str.lc (W'.Zs (W'.uZ l hl)) (W'.Zs (W'.wZ l hl)) (W'.uw l hl) (W'.en l hl) (W'.ex l hl) hw.2.2.2
  obtain ⟨l₀, a1, a2, a3, a4⟩ := line_foot H W hP hl hτ C hbL
  obtain ⟨h₀, b1, b2, b3, b4⟩ := line_foot H W' hP' hl hτ C hbR
  have hr1 : Real.sigmoid (φ l τ) ≤ 1 := Real.sigmoid_le_one _
  have htr : ((B l).part 0 τ).trace = (B l).run '' Icc 0 τ := N15_1.trace_part (B l) le_rfl hτ.1.le hτ.2.le
  have hτI : τ ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hτ
  have hdom : ∀ z ∈ IGBlueprint.H, Fl l ((B l).part 0 τ) z ∈ upSet a.pos ∩ downSet c.pos := fun z hz => by
    obtain ⟨z₀, -, h1⟩ := (H.inc l hl).2.1
    exact (h1 ▸ connectedComponentIn_subset _ _ : points l.dom ⊆ upSet a.pos ∩ downSet c.pos) (Fl_H hv C hz).2.2
  refine ⟨l₀, h₀, ⟨H.str.la, H.str.lc, H.str.h1, H.str.h2, pas_closed H hr1, fun z hz => (pas_gap H hr1 hz).1, fun z hz => (pas_gap H hr1 hz).2,
    a2, b2, not_con H.str.la H.str.lc a3, not_con H.str.lc H.str.la b3⟩,
    ⟨C.lt, (Fl_diff hv C).1, (Fl_diff hv C).2, hU, fun z hz => (hdom z hz).1, fun z hz => (hdom z hz).2, fun t _ => Fl_tend hv hc C t,
      fun t ht => ?_, ?_, ?_, a4, b4⟩⟩
  · have h1 := C.mid t ht
    rw [htr] at h1
    obtain ⟨v, hv1, e1⟩ := h1
    have hvI : v ∈ Icc (0 : ℝ) 1 := ⟨hv1.1, hv1.2.trans hτ.2.le⟩
    refine ⟨Real.sigmoid (φ l v), ⟨(Real.sigmoid_pos _).le, ?_⟩, ?_⟩
    · rcases hv1.2.eq_or_lt with h | h
      · rw [h]
      · exact (H.toBase.sig_mono hl hvI hτI h).le
    · have h2 := H.stp_lens hl hvI
      rw [e1, ← Fl_real hv hc C t] at h2
      exact OnePoint.coe_injective h2
  · exact Fl_at hv hc C (by rw [C.edge]; exact a1)
  · exact Fl_at hv hc C (by rw [C.edge]; exact b1)

end IGBlueprint.Lib.N53_2Fin
