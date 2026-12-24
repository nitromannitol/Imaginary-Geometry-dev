import IGBlueprint.Lib.N79_1FedStyGlu
import IGBlueprint.Lib.N79_1CloMrk
import IGBlueprint.Lib.N79_1CovHlf
import IGBlueprint.Lib.N79_1PosShoCrv
import IGBlueprint.Lib.N79_1Edges
import IGBlueprint.Lib.N6_3MeetEvent

/-!
# `follows_edge` of node 79.1, the parts `Stays`: two lines of the edge in one half disc

`contact_good`: a flow line of a half-plane field meets the real line, before its end, only where the data are a constant between the critical heights.
`TwoLines`: what holds for two lines of one field up to their exit from one half disc: they do not branch, the first does not end inside the half disc at a
point where the data are such a constant, and the second meets the real line only at such points. `ae_twoLines`: it holds for almost every field.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N79_1Fed

open IGBlueprint IGBlueprint.Lib IGBlueprint.AnnularCut
open IGBlueprint.Lib.N79_1PosSta (edgeWord edgeSteps_spec)
open IGBlueprint.Lib.N79_1Edge (rot halfD)
open IGBlueprint.Lib.N79_1Cov (Good ae_full line_facts)
open IGBlueprint.Lib.N79_1Clo (lineIn InHalf lineIn_spec ae_lineIn half_mem line_geom markHalf)
open IGBlueprint.Lib.N79Edges (translate_injective' noBranch_lines)
open IGBlueprint.Lib.N62_6Fin (chd line_chd)
open IGBlueprint.Lib.N79_1Nest (NoBranch)

attribute [-instance] curveTopology

/-- **Contacts of a flow line with the real line.** -/
theorem contact_good {k : ℝ} (hk : flowing k) {b : Steps} (hb : b.valid) {x θ : ℝ} (hw : (b.word k x θ).ready) :
    ∀ᵐ h ∂b.law, ∀ τ ∈ Ioo (0:ℝ) 1, ∀ y₀ : ℝ, (b.line k x θ h).run τ = realPt y₀ → Good b k θ y₀ := by
  filter_upwards [ae_full hk hb hw, markHalf k hk b hb x θ hw] with h H hM τ hτ y₀ hy₀
  have hLR := hM τ hτ y₀ hy₀
  set c := chd b k x θ h with hc
  have hLc : b.line k x θ h = c.map (translate (x:ℂ)) := line_chd b k x θ h
  obtain ⟨hL, hs, h0, -, hpole, hcon, -, hsec⟩ := H
  obtain ⟨φ, hφ, hφr⟩ := N62_7Fin.map_clock hs (F := translate (x : ℂ)) (N5_2.continuous_translate _).continuousOn
  rw [← hLc] at hφr
  obtain ⟨u, hu, huτ⟩ := hφ.surj (Ioo_subset_Icc_self hτ)
  have huz : c.run u = realPt (y₀ - x) := by
    have h1 := hφr u hu
    rw [huτ, hy₀] at h1
    refine translate_injective' (x:ℂ) (h1.symm.trans ?_)
    show pt (y₀:ℂ) = pt (((y₀ - x : ℝ):ℂ) + x)
    congr 1; push_cast; ring
  have hu0 : u ≠ 0 := fun e => by rw [e, hφ.zero] at huτ; exact hτ.1.ne huτ
  have hu1 : u ≠ 1 := fun e => by rw [e, hφ.one] at huτ; exact hτ.2.ne huτ.symm
  have huI : u ∈ Ioo (0:ℝ) 1 := ⟨lt_of_le_of_ne hu.1 hu0.symm, lt_of_le_of_ne hu.2 hu1⟩
  have hz0 : y₀ - x ≠ 0 := fun e => by
    rw [e] at huz
    exact hu0 (hs hu ⟨le_rfl, zero_le_one⟩ (huz.trans (by rw [h0]; simp [realPt])))
  have hyx : y₀ - x + x = y₀ := by ring
  rcases lt_or_gt_of_ne hz0 with e | e
  · have := (hcon .left (y₀ - x) (by simpa [Side.ray, Side.sign] using e) u huI huz (by rw [hyx]; exact hLR)).1
    rwa [hyx] at this
  · have := (hcon .right (y₀ - x) (by simpa [Side.ray, Side.sign] using e) u huI huz (by rw [hyx]; exact hLR)).1
    rwa [hyx] at this

/-- A curve of the closed half-plane which ends, at its exit from a half disc, at a point of the half disc, has not left it. -/
theorem exit_end {L : Curve} (hh : L.trace ⊆ closure half) {c ε : ℝ} (h : (L.through (halfD c ε)ᶜ).run 1 ∈ halfD c ε) :
    L.firstTime (halfD c ε)ᶜ = 1 := by
  set E : Set Sph := (pt '' ball (-(c : ℂ)) ε)ᶜ with hE
  have hEc : IsClosed E := (OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball).isClosed_compl
  have h1 : ∀ x ∈ L.trace, x ∈ (halfD c ε)ᶜ ↔ x ∈ E := fun x hx => not_congr (by
    constructor
    · rintro ⟨w, ⟨-, h2⟩, h3⟩
      exact ⟨w, by rw [mem_ball_iff_norm, sub_neg_eq_add]; exact h2, h3⟩
    · rintro ⟨w, h2, h3⟩
      obtain ⟨z, h4, hz⟩ := half_mem (hh hx) (by rw [← h3]; exact OnePoint.coe_ne_infty _)
      obtain rfl := OnePoint.coe_injective (h3.trans h4)
      exact ⟨w, ⟨hz, by rwa [mem_ball_iff_norm, sub_neg_eq_add] at h2⟩, h3⟩)
  have hT := N37_3.firstTime_mem L (halfD c ε)ᶜ
  have h2 : L.firstTime (halfD c ε)ᶜ = L.firstTime E := by
    have e : {t ∈ unitInterval | L.run t ∈ (halfD c ε)ᶜ} = {t ∈ unitInterval | L.run t ∈ E} := by
      ext t; exact and_congr_right fun ht => h1 _ ⟨t, ht, rfl⟩
    unfold Curve.firstTime
    rw [e]
  have h3 : (L.through (halfD c ε)ᶜ).run 1 = L.run (L.firstTime (halfD c ε)ᶜ) := by
    have := N1_1.part_run L hT (s := 1) ⟨zero_le_one, le_rfl⟩
    rwa [mul_one] at this
  rw [h3] at h
  by_contra h4
  have h5 : L.firstTime E < 1 := h2 ▸ lt_of_le_of_ne hT.2 h4
  have h6 := (N6_3MeetEvent.run_firstTime_mem hEc h5).2
  rw [← h2] at h6
  exact ((h1 _ ⟨_, hT, rfl⟩).2 h6) h

variable {p : PairParameters} {I : AnnularCut} {c ε y y' : ℝ}

/-- What holds for two lines of one field in a half disc. -/
structure TwoLines (p : PairParameters) (I : AnnularCut) (c ε y y' : ℝ) (K : Fld (halfDisc c ε)) : Prop where
  fst : InHalf c ε y (lineIn p I false c ε y K)
  snd : InHalf c ε y' (lineIn p I false c ε y' K)
  apart : NoBranch (lineIn p I false c ε y K) (lineIn p I false c ε y' K)
  last : ∀ Y : ℝ, |Y + c| < ε → (lineIn p I false c ε y K).run 1 = realPt Y → ¬ Good (I.edgeSteps p c ε) p.q (pathAngle p false) Y
  good : ∀ τ ∈ Ioo (0:ℝ) 1, ∀ Y : ℝ, (lineIn p I false c ε y' K).run τ = realPt Y → Good (I.edgeSteps p c ε) p.q (pathAngle p false) Y

theorem ae_twoLines (hp : p.good) (hy : |y - c| < ε) (hy' : |y' - c| < ε) (hW : (edgeWord p I false c ε y).ready)
    (hW' : (edgeWord p I false c ε y').ready) : ∀ᵐ g ∂(I.edgeSteps p c ε).law, TwoLines p I c ε y y' (restrictField (halfDisc c ε) g) := by
  have hb := (edgeSteps_spec p I c ε).1
  obtain ⟨_, _, _, h1⟩ := line_facts hp.1 hb hW
  filter_upwards [ae_lineIn hp hy hW, ae_lineIn hp hy' hW', (lineIn_spec hp hy hW).2, (lineIn_spec hp hy' hW').2, h1,
    line_geom hp.1 hb hW, noBranch_lines hp.1 hb (-y) (-y') (pathAngle p false), contact_good hp.1 hb hW'] with g g1 g2 g3 g4 g5 g6 g7 g8
  refine ⟨g1, g2, ?_, fun Y hY e => ?_, fun τ hτ Y e => ?_⟩
  · rw [g3, g4]
    exact g7 _ _ (g3 ▸ g1.simple) (g4 ▸ g2.simple)
  · obtain ⟨-, -, -, h2, -⟩ := g5
    rw [g3] at e
    have hm : realPt Y ∈ halfD c ε := ⟨(Y:ℂ), ⟨by simp, by rw [← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs]; exact hY⟩, rfl⟩
    have h3 := exit_end g6.2.2 (e ▸ hm)
    set L := (I.edgeSteps p c ε).line p.q (-y) (pathAngle p false) g with hL
    have h4 : (L.through (halfD c ε)ᶜ).run 1 = L.run 1 :=
      (N1_1.part_run L (N37_3.firstTime_mem L (halfD c ε)ᶜ) (s := 1) ⟨zero_le_one, le_rfl⟩).trans (by rw [h3, mul_one])
    have h5 := h4.symm.trans e
    rcases h2 with h2 | ⟨Y', h2, h6⟩
    · exact absurd (h2.symm.trans h5) (OnePoint.infty_ne_coe _)
    · have h7 : (Y':ℂ) = Y := OnePoint.coe_injective (h2.symm.trans h5)
      obtain rfl : Y' = Y := by exact_mod_cast h7
      exact h6
  · rw [g4] at e
    set L := (I.edgeSteps p c ε).line p.q (-y') (pathAngle p false) g with hL
    have hT := N37_3.firstTime_mem L (halfD c ε)ᶜ
    have h4 := N1_1.part_run L hT (s := τ) ⟨hτ.1.le, hτ.2.le⟩
    have hpos : 0 < L.firstTime (halfD c ε)ᶜ := by
      rcases hT.1.eq_or_lt with h0 | h0
      · exfalso
        have h5 : ∀ s ∈ unitInterval, (L.through (halfD c ε)ᶜ).run s = L.run 0 := fun s hs => by
          refine (N1_1.part_run L hT hs).trans ?_
          rw [← h0, zero_mul]
        have h6 := g4 ▸ g2.simple
        exact zero_ne_one (h6 ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
          ((h5 0 ⟨le_rfl, zero_le_one⟩).trans (h5 1 ⟨zero_le_one, le_rfl⟩).symm))
      · exact h0
    refine g8 _ ⟨mul_pos hpos hτ.1, ?_⟩ Y (h4.symm.trans e)
    exact (mul_lt_of_lt_one_right hpos hτ.2).trans_le hT.2

end IGBlueprint.Lib.N79_1Fed
