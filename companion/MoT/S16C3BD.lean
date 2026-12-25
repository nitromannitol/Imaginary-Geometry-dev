import MoT.S16C3BC
import MoT.S16C4C
import MoT.S16C4D
import MoT.S08S1

/-!
# 16.C3b, part D: the time intervals of the beads are dense on each shore

`Sk16.SlitGeometry` does not say that the time intervals of the beads are dense on each shore. It follows from the cells of 16.C4
(`S16C4.Clocked`): the time of a point which is visited once is inside a cell, on both walls. `ae_shore`: for almost every sample every list
of its pieces is a `Shore` on both sides. Text: 22-zip 390 to 430.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint IGBlueprint.Lib MoT.Anc
open scoped Real

namespace MoT.S16C3B

open IGBlueprint.Lib.N29_5Fin (Cell lineArc Icc_cases lineArc_zero lineArc_one lineArc_mid contact_lt_iff pk_injective)
open MoT.S13C0 (OnceDense)
open MoT.S16C4 (meets isCompact_meets Clocked)

variable {L : ℝ → ℂ} {c : Curve} {θ : ℝ → ℝ}

/-- A time of the line at which it does not meet its translate is inside a cell. -/
theorem cell_right (K : Clocked L c θ) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (hfree : ∀ t ∈ Icc (0 : ℝ) 1, lineArc L r ≠ lineArc (deck 1 ∘ L) t) :
    ∃ s₀ s₁ t₀ t₁, Cell L (deck 1 ∘ L) s₀ s₁ t₀ t₁ ∧ r ∈ Ioo s₀ s₁ := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hA : IsCompact (Prod.snd '' meets L) := (isCompact_meets K.line).image continuous_snd
  have hrA : r ∉ Prod.snd '' meets L := by rintro ⟨y, hy, rfl⟩; exact hfree _ hy.1.1 hy.2
  have h0A : (0 : ℝ) ∈ Prod.snd '' meets L := ⟨(0, 0), ⟨⟨h0, h0⟩, by simp only [lineArc_zero]⟩, rfl⟩
  have h1A : (1 : ℝ) ∈ Prod.snd '' meets L := ⟨(1, 1), ⟨⟨h1, h1⟩, by simp only [lineArc_one]⟩, rfl⟩
  obtain ⟨s₀, ⟨a1, a2⟩, a3⟩ := (hA.inter_right (isClosed_Icc (a := 0) (b := r))).exists_isGreatest ⟨0, h0A, le_rfl, hr.1.le⟩
  obtain ⟨s₁, ⟨b1, b2⟩, b3⟩ := (hA.inter_right (isClosed_Icc (a := r) (b := 1))).exists_isLeast ⟨1, h1A, hr.2.le, le_rfl⟩
  have a4 : s₀ < r := lt_of_le_of_ne a2.2 fun h => hrA (h ▸ a1)
  have b4 : r < s₁ := lt_of_le_of_ne b2.1 fun h => hrA (h ▸ b1)
  obtain ⟨⟨t₀, s₀'⟩, a5, a6⟩ := a1
  obtain ⟨⟨t₁, s₁'⟩, b5, b6⟩ := b1
  obtain rfl : s₀ = s₀' := a6.symm
  obtain rfl : s₁ = s₁' := b6.symm
  refine ⟨s₀, s₁, t₀, t₁, ⟨a5.1.2.1, a4.trans b4, b5.1.2.2, a5.1.1.1, ?_, b5.1.1.2, a5.2, b5.2, fun x hx' y hy he => ?_⟩, a4, b4⟩
  · exact (contact_lt_iff K.line K.line' K.below a5.1.2 a5.1.1 b5.1.2 b5.1.1 a5.2 b5.2).1 (a4.trans b4)
  · have hxA : x ∈ Prod.snd '' meets L := ⟨(y, x), ⟨⟨hy, a5.1.2.1.trans hx'.1.le, hx'.2.le.trans b5.1.2.2⟩, he⟩, rfl⟩
    rcases le_total x r with h | h
    · exact absurd (a3 ⟨hxA, a2.1.trans hx'.1.le, h⟩) (not_le.2 hx'.1)
    · exact absurd (b3 ⟨hxA, h, hx'.2.le.trans b5.1.2.2⟩) (not_le.2 hx'.2)

/-- The same for the translate. -/
theorem cell_left (K : Clocked L c θ) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (hfree : ∀ s ∈ Icc (0 : ℝ) 1, lineArc L s ≠ lineArc (deck 1 ∘ L) r) :
    ∃ s₀ s₁ t₀ t₁, Cell L (deck 1 ∘ L) s₀ s₁ t₀ t₁ ∧ r ∈ Ioo t₀ t₁ := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hA : IsCompact (Prod.fst '' meets L) := (isCompact_meets K.line).image continuous_fst
  have hrA : r ∉ Prod.fst '' meets L := by rintro ⟨y, hy, rfl⟩; exact hfree _ hy.1.2 hy.2
  have h0A : (0 : ℝ) ∈ Prod.fst '' meets L := ⟨(0, 0), ⟨⟨h0, h0⟩, by simp only [lineArc_zero]⟩, rfl⟩
  have h1A : (1 : ℝ) ∈ Prod.fst '' meets L := ⟨(1, 1), ⟨⟨h1, h1⟩, by simp only [lineArc_one]⟩, rfl⟩
  obtain ⟨t₀, ⟨a1, a2⟩, a3⟩ := (hA.inter_right (isClosed_Icc (a := 0) (b := r))).exists_isGreatest ⟨0, h0A, le_rfl, hr.1.le⟩
  obtain ⟨t₁, ⟨b1, b2⟩, b3⟩ := (hA.inter_right (isClosed_Icc (a := r) (b := 1))).exists_isLeast ⟨1, h1A, hr.2.le, le_rfl⟩
  have a4 : t₀ < r := lt_of_le_of_ne a2.2 fun h => hrA (h ▸ a1)
  have b4 : r < t₁ := lt_of_le_of_ne b2.1 fun h => hrA (h ▸ b1)
  obtain ⟨⟨t₀', s₀⟩, a5, a6⟩ := a1
  obtain ⟨⟨t₁', s₁⟩, b5, b6⟩ := b1
  obtain rfl : t₀ = t₀' := a6.symm
  obtain rfl : t₁ = t₁' := b6.symm
  have hlt : s₀ < s₁ := (contact_lt_iff K.line K.line' K.below a5.1.2 a5.1.1 b5.1.2 b5.1.1 a5.2 b5.2).2 (a4.trans b4)
  refine ⟨s₀, s₁, t₀, t₁, ⟨a5.1.2.1, hlt, b5.1.2.2, a5.1.1.1, a4.trans b4, b5.1.1.2, a5.2, b5.2, fun x hx' y hy he => ?_⟩, a4, b4⟩
  have hxI : x ∈ Icc (0 : ℝ) 1 := ⟨a5.1.2.1.trans hx'.1.le, hx'.2.le.trans b5.1.2.2⟩
  have h2 := (contact_lt_iff K.line K.line' K.below a5.1.2 a5.1.1 hxI hy a5.2 he).1 hx'.1
  have h3 := (contact_lt_iff K.line K.line' K.below hxI hy b5.1.2 b5.1.1 he b5.2).1 hx'.2
  have hyA : y ∈ Prod.fst '' meets L := ⟨(y, x), ⟨⟨hy, hxI⟩, he⟩, rfl⟩
  rcases le_total y r with h | h
  · exact absurd (a3 ⟨hyA, hy.1, h⟩) (not_le.2 h2)
  · exact absurd (b3 ⟨hyA, h, hy.2⟩) (not_le.2 h3)

/-- **The beads are dense on each shore**, and all of `Shore`. -/
theorem shore (K : Clocked L c θ) (hc : OnceDense c) {γ : ℝ} {q : Dec ⊤ 1} (hq : q.2 0 = c) {d : CutData} (hd : IsSlitCut γ q d) (s : Side) :
    Shore d s := by
  have hg := K.geometry hc hq hd
  subst hq
  have hp := fun m (hm : (d.out m).isSome) => ((S16C4.entry hd hm).2.2 s).2
  refine ⟨fun m hm => (hp m hm).1, fun m hm => (hp m hm).2.2.1, fun m hm => (hp m hm).2.2.2.1, fun m hm => (hp m hm).2.2.2.2.1,
    fun m hm => (hp m hm).2.2.2.2.2.1, fun m m' hm hm' h => hg.apart m m' hm hm' h s, hg.labels, fun α β h0 hab h1 => ?_⟩
  -- the time of a point visited once
  obtain ⟨t, ht, ht'⟩ := hc α β h0 hab h1
  obtain ⟨r, hr, rfl⟩ := K.surj' ⟨h0.trans_lt ht.1, ht.2.trans_le h1⟩
  have hrI := Ioo_subset_Icc_self hr
  have key : ∀ t ∈ Icc (0 : ℝ) 1, (q.2 0).run (θ t) = (q.2 0).run (θ r) → t = r := fun t ht he => K.theta_inj ht hrI (ht' _ (K.mem_Icc ht) he)
  have hne : lineArc L r ≠ lineArc (deck 1 ∘ L) r := fun he => by
    rw [lineArc_mid hr, lineArc_mid hr] at he
    exact S08C.deck_one_ne _ (pk_injective he)
  have hall : ∀ {s₀ s₁ t₀ t₁}, Cell L (deck 1 ∘ L) s₀ s₁ t₀ t₁ → ∃ m, (d.out m).isSome ∧
      (d.piece m).a .right = θ s₀ ∧ (d.piece m).b .right = θ s₁ ∧ (d.piece m).a .left = θ t₀ ∧ (d.piece m).b .left = θ t₁ := fun C => by
    obtain ⟨p, hp, hU, -⟩ := K.exists_piece C
    obtain ⟨m, h1, -, h2⟩ := hd.2.2.1 0 0 q.1 q.2 rfl p hp
    exact ⟨m, h1, K.times hc (S16C4.entry hd h1).2 C (h2.trans hU)⟩
  cases s with
  | right =>
    obtain ⟨s₀, s₁, t₀, t₁, C, hin⟩ := cell_right K hr fun t ht he => by
      obtain rfl := key t ht (by rw [K.run t ht, K.run r hrI, he, S16C4.proj_deck ht])
      exact hne he
    obtain ⟨m, hm, e1, e2, -⟩ := hall C
    refine ⟨m, hm, θ r, ht, ?_⟩
    rw [e1, e2]; exact ⟨K.mono C.s0I hrI hin.1, K.mono hrI C.s1I hin.2⟩
  | left =>
    obtain ⟨s₀, s₁, t₀, t₁, C, hin⟩ := cell_left K hr fun t ht he => by
      obtain rfl := key t ht (by rw [K.run t ht, K.run r hrI, he, S16C4.proj_deck hrI])
      exact hne he
    obtain ⟨m, hm, -, -, e1, e2⟩ := hall C
    refine ⟨m, hm, θ r, ht, ?_⟩
    rw [e1, e2]; exact ⟨K.mono C.t0I hrI hin.1, K.mono hrI C.t1I hin.2⟩

/-- For almost every sample every list of the pieces has the geometry of 16.C4 and is a `Shore` on both sides. -/
theorem ae_shore {γ W : ℝ} (hγ : γ ∈ Ioo 0 2) (hW : 0 < W) :
    ∀ᵐ q ∂coneSlit γ W, ∀ d, IsSlitCut γ q d → Sk16.SlitGeometry (q.2 0) d ∧ ∀ s, Shore d s := by
  have hk : 0 < γ ^ 2 := by have := hγ.1; positivity
  have hs : IsProbabilityMeasure (wpTrace (γ ^ 2) (W - 2) 0) := by
    have := (N73_1Fin.wp_law (ρ := W - 2) 0 hk (by linarith)).1
    unfold wpTrace; infer_instance
  have h := S08S1.ae_curve (μ := coneField γ W) (S16C4.ae_clocked hk (by nlinarith [hγ.1, hγ.2]) hW)
  filter_upwards [ae_of_ae_map S08S1.meas_curve.aemeasurable h] with q ⟨⟨L, θ, K⟩, hc⟩ d hd
  exact ⟨K.geometry hc rfl hd, shore K hc rfl hd⟩

end MoT.S16C3B
