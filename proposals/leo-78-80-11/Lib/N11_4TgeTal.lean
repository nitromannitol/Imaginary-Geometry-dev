import IGBlueprint.Lib.N11_4TgeCut
import IGBlueprint.Lib.N11_4TgeTxt
import IGBlueprint.Lib.N11_4TfaClk
import IGBlueprint.Lib.N11_4SrfMid

/-! # Node 11.4, `HullStep`: what follows the last visit of a closed set

`tail_pack`: for a piece `seg F a b` of a simple path which visits `S` and ends off `S`, `tailOf S` is the piece from the last visit on; it leaves `S` at once, all before it lies in
`early S`, and it begins a member of `tails` of any longer piece. -/

set_option autoImplicit false
open Set Filter Topology

noncomputable section

namespace IGBlueprint.Lib.N11_4Tge
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_3Fin
open IGBlueprint.Lib.N11_4Tga (tailOf)

local notation "I" => unitInterval

variable {F : ℝ → Sph} {S : Set Sph} {a b e : ℝ}

/-- The times of a path on the clock of a piece. -/
theorem clk (hF : ContinuousOn F I) (ha : a ∈ I) (he : e ∈ I) (hae : a < e) : ∃ ψ : ℝ → ℝ, (∀ u ∈ Icc a e, ψ u ∈ I ∧ (seg F a e).run (ψ u) = F u) ∧
    MonotoneOn ψ (Icc a e) ∧ ψ a = 0 ∧ ψ e = 1 ∧ ∀ u ∈ Icc a e, ∀ v ∈ Icc a e, (seg F a e).part (ψ u) (ψ v) = seg F u v := by
  have h0 : 0 < e - a := sub_pos.2 hae
  obtain ⟨φ, h1, h2, h3, p0, p1, -, h6⟩ := N11_1FinFin.clock_exists (seg_cont hF ha he)
  have hm : ∀ u ∈ Icc a e, (u - a) / (e - a) ∈ I := fun u hu => ⟨div_nonneg (by linarith [hu.1]) h0.le, (div_le_one h0).2 (by linarith [hu.2])⟩
  have hv : ∀ u, a + (e - a) * ((u - a) / (e - a)) = u := fun u => by rw [mul_div_cancel₀ _ h0.ne']; ring
  refine ⟨fun u => φ ((u - a) / (e - a)), fun u hu => ⟨h3 (hm u hu), (h6 _ (hm u hu)).trans (congrArg F (hv u))⟩, fun u hu v hv' huv =>
    h1 (hm u hu) (hm v hv') (div_le_div_of_nonneg_right (by linarith) h0.le), ?_, ?_, fun u hu v hv' => ?_⟩
  · show φ ((a - a) / (e - a)) = 0
    rw [sub_self, zero_div, p0]
  · show φ ((e - a) / (e - a)) = 1
    rw [div_self h0.ne', p1]
  · have := part_seg h1 h2 h3 h6 (hm u hu) (hm v hv')
    rw [seg_seg, hv, hv] at this
    exact this

/-- **The tail of a piece.** -/
theorem tail_pack (hF : ContinuousOn F I) (hi : InjOn F I) (hS : IsClosed S) (ha : a ∈ I) (he : e ∈ I) (hbe : b ≤ e) (h : ∃ u ∈ Icc a b, F u ∈ S) (hb : F b ∉ S) :
    ∃ σ ∈ Ico a b, F σ ∈ S ∧ tailOf S (seg F a b) = seg F σ b ∧ (seg F σ b).Simple ∧ (∀ q, q ∈ (seg F σ b).trace ↔ ∃ u ∈ Icc σ b, F u = q) ∧
      (seg F σ b).start = F σ ∧ (seg F σ b).finish = F b ∧ (∀ r ∈ Ioc (0 : ℝ) 1, (seg F σ b).run r ∉ S) ∧ (∀ u ∈ Icc a σ, F u ∈ early S (seg F a e)) ∧
      ∃ s ∈ I, (seg F a e).run s ∈ S ∧ (seg F σ b).Prefix ((seg F a e).part s 1) := by
  obtain ⟨v, hv, hvS⟩ := h
  have hbI : b ∈ I := ⟨ha.1.trans (hv.1.trans hv.2), hbe.trans he.2⟩
  set A : Set ℝ := Icc a b ∩ F ⁻¹' S with hA
  have hsub : Icc a b ⊆ I := Icc_subset_Icc ha.1 hbI.2
  have hAc : IsCompact A := isCompact_Icc.of_isClosed_subset ((hF.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc hS) inter_subset_left
  have wA := hAc.sSup_mem ⟨v, hv, hvS⟩
  set σ := sSup A with hσ
  have aft : ∀ u ∈ Ioc σ b, F u ∉ S := fun u hu k => absurd (le_csSup hAc.bddAbove ⟨⟨wA.1.1.trans hu.1.le, hu.2⟩, k⟩) (not_le.2 hu.1)
  have hlt : σ < b := wA.1.2.lt_of_ne fun h => hb (h ▸ wA.2)
  have hσI : σ ∈ I := hsub wA.1
  have hae : a < e := wA.1.1.trans_lt (hlt.trans_le hbe)
  obtain ⟨θ, t1, t2, -, t4, -, t6⟩ := N11_4Tfa.run_seg hF hi hσI.1 hlt hbI.2
  obtain ⟨ψ, f1, f2, f3, f4, f5⟩ := clk hF ha he hae
  obtain ⟨χ, g1, -, g3, -, g5⟩ := clk hF hσI he (hlt.trans_le hbe)
  have hσe : σ ∈ Icc a e := ⟨wA.1.1, (hlt.trans_le hbe).le⟩
  have hee : e ∈ Icc a e := ⟨hae.le, le_rfl⟩
  refine ⟨σ, ⟨wA.1.1, hlt⟩, wA.2, ?_, N11_4Srf.seg_simple hF hi hσI hbI hlt, fun q => N11_4Rdn.seg_mem hF hσI hbI hlt.le, (seg_ends hF hσI hbI).1, (seg_ends hF hσI hbI).2,
    fun r hr => ?_, fun u hu => ?_, ψ σ, (f1 σ hσe).1, by rw [(f1 σ hσe).2]; exact wA.2, ?_⟩
  · unfold tailOf
    rw [seg_rev hF ha hbI, hit_down hF ha hbI wA.1 hS (fun u _ h h' => aft u ⟨h, h'⟩) wA.2, seg_rev hF hbI hσI]
  · rw [t6 r ⟨hr.1.le, hr.2⟩]
    exact aft _ ⟨t4 ▸ t1 I0 ⟨hr.1.le, hr.2⟩ hr.1, (t2 ⟨hr.1.le, hr.2⟩).2⟩
  · have hue : u ∈ Icc a e := ⟨hu.1, hu.2.trans hσe.2⟩
    exact ⟨ψ u, (f1 u hue).1, ψ σ, (f1 σ hσe).1, f2 hue hσe hu.2, (f1 u hue).2, by rw [(f1 σ hσe).2]; exact wA.2⟩
  · have h1 := f5 σ hσe e hee
    rw [f4] at h1
    rw [h1]
    have hb' : b ∈ Icc σ e := ⟨hlt.le, hbe⟩
    refine ⟨χ b, (g1 b hb').1, ?_⟩
    have := g5 σ ⟨le_rfl, hσe.2⟩ b hb'
    rwa [g3] at this

end IGBlueprint.Lib.N11_4Tge
