import IGBlueprint.Lib.N72_6FinPts
import IGBlueprint.Lib.N72_6FinCelTst
import IGBlueprint.Lib.N72_6FinCelBnk
import IGBlueprint.Lib.N72_6FinCrt
import IGBlueprint.Lib.N72_4FinPrbClk

/-!
# Node 72.6: `CellStep`, every disk of the banks has a cell

`late_ae`: almost surely there are bands with the rule at a dense set of times. `mirror_rule`: the rule comes back from the mirrored banks. `rule_ae`: almost surely both
banks have the rule at all times. `cellStep`: the assembly with `cell_of`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_6Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Fit Good T)

namespace Cel

theorem late_ae (h42 : N72_2Fin.Open42_2L) {p : ConeProfile} (hp : Fit p) : ∀ᵐ x ∂markedLaw p, LateR p x := by
  filter_upwards [N72_5Fin.pic_ae h42 hp (S := tst p.K) (full_tst hp.1.1)] with x hx s t hst ht
  obtain ⟨v, hv, e, l, M, c, n, a, b, g, d, σ, h⟩ := hx.2 s t hst ht
  exact ⟨v, hv, _, _, h.liftAt, h.enc, pic_rule h⟩

/-- **The rule comes back from the mirrored banks.** -/
theorem mirror_rule {p : ConeProfile} (hp : p.good) {s : Side} {C : Curve} (hC : C.Simple)
    (h : ∀ o ∈ Ioo (0 : ℝ) 1, LRule (reflected p) s (C.map mirror).run o) : ∀ o ∈ Ioo (0 : ℝ) 1, LRule p s.opp C.run o := by
  obtain ⟨φ, h1, h2, h3, -⟩ := N72_4Fin.Prb.clk_map hC N3_2.continuous_mirror fun a b e => by rw [← N1_1.mirror_mirror a, e, N1_1.mirror_mirror]
  intro o ho
  have h0 : φ o ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨?_, ?_⟩
    · rw [← h2.zero]; exact h1 ⟨le_rfl, zero_le_one⟩ (Ioo_subset_Icc_self ho) ho.1
    · rw [← h2.one]; exact h1 (Ioo_subset_Icc_self ho) ⟨zero_le_one, le_rfl⟩ ho.2
  refine LRule.mir hp (LRule.pull (ck_of h2.cont h1 ho) ?_ (h _ h0))
  filter_upwards [Icc_mem_nhds ho.1 ho.2] with u hu using h3 u hu

/-- **Almost surely both banks have the rule at all times.** -/
theorem rule_ae (h42 : N72_2Fin.Open42_2L) (hO : N72_3Fin.OldStep) (hR : N72_3Fin.RootStep) {p : ConeProfile} (hp : Fit p) :
    ∀ᵐ x ∂markedLaw p, shape p x (banks p x) ∧ ∀ s : Side, ∀ o ∈ Ioo (0 : ℝ) 1, LRule p s (banks p x s).run o := by
  have hq : ∀ᵐ x ∂markedLaw p, (reflected p).good → ∀ g, N72_5Fin.Reflects p x g →
      ((reverseDriver p x.1).fullFusion (markedWord (reflected p)) (T (reflected p) (reverseDriver p x.1)) →
        Good (reflected p) (reverseDriver p x.1) ∧
          N72_5Fin.harmonicNullIn (N72_3Fin.chartAt (reverseDriver p x.1) (T (reflected p) (reverseDriver p x.1))) (frontier disc)) ∧
        LateR (reflected p) (reverseDriver p x.1, g) := by
    by_cases h : (reflected p).good
    · have hf := N72_5Fin.fit_reflected hp h
      filter_upwards [N72_5Fin.mirrorStep p hp hf _ (good_null h42 _ hf), N72_5Fin.mirrorStep p hp hf _ (late_ae h42 hf)] with x h1 h2 _ g hg using ⟨h1 g hg, h2 g hg⟩
    · exact ae_of_all _ fun x h' => (h h').elim
  filter_upwards [seamed h42 N72_3Fin.used72 hO hR p hp, good_null h42 p hp, hq, late_ae h42 hp] with x ⟨h0, h1⟩ h2 h3 h4
  have hbk : ∀ s, (banks p x s).Simple ∧ (banks p x s).finish = pole ∧ (banks p x s).start = pt 0 := fun s => by
    obtain ⟨a1, a2, a3⟩ := h0.2.2.1.1.1 s
    exact ⟨a1, a3.trans h0.1.2.1, a2.trans h0.2.1⟩
  refine ⟨h0, ?_⟩
  rcases h1 with ⟨a, d, hd, hRt, hg⟩ | ⟨a, g, hφ, b1, b2, b3, b4, b5, d, hd, hRt, hg⟩
  · obtain ⟨c1, c2⟩ := h2 a
    exact rec_rule c1 c2 h4 hbk hd hRt hg
  · have e : T (reflected p) (reverseDriver p x.1) = collisionTime p x := b2
    obtain ⟨h5, h6⟩ := h3 b1 g hφ
    obtain ⟨c1, c2⟩ := h5 (by rw [e]; exact b3)
    have hbq : ∀ s, (banks (reflected p) (reverseDriver p x.1, g) s).Simple ∧ (banks (reflected p) (reverseDriver p x.1, g) s).finish = pole ∧
        (banks (reflected p) (reverseDriver p x.1, g) s).start = pt 0 := fun s => by
      obtain ⟨a1, a2, a3⟩ := hbk s.opp
      obtain ⟨m1, m2, -⟩ := N7_4Fin.map_facts' (c := banks p x s.opp) (f := mirror) N3_2.continuous_mirror.continuousOn
      rw [b5 s]
      refine ⟨N72_4Fin.Prb.map_simple a1 N3_2.continuous_mirror fun a b e => by rw [← N1_1.mirror_mirror a, e, N1_1.mirror_mirror], ?_, ?_⟩
      · exact m2.trans ((congrArg mirror a2).trans N1_1.mirror_pole)
      · refine m1.trans ((congrArg mirror a3).trans ?_)
        rw [← N7_3Fin.realPt_zero, mir_real, neg_zero]
    have hr := rec_rule (x := (reverseDriver p x.1, g)) c1 c2 h6 hbq hd hRt hg
    have ho : ∀ s : Side, s.opp.opp = s := fun s => by cases s <;> rfl
    intro s
    have h7 := hr s.opp
    rw [b5 s.opp, ho s] at h7
    have h8 := mirror_rule hp.1 (hbk s).1 h7
    rwa [ho s] at h8

end Cel

/-- **`CellStep`** from the ground inputs, those of the first half (`first_of_inputs`). -/
theorem cellStep (hs : N46_2Fin.Split) (h2 : N34_5Fin.Open34_2) (h3 : N34_5Fin.Open34_3) (h4 : N34_5Fin.Open34_4) (h25 : N43_2Fin.R25.Repaired25_6)
    (h35 : N36_2Fin.Open35_3) (h42 : N47_2Fin.Open42_2) (h46 : N46_3Fin.Open46_1) : CellStep := by
  have h72 := N72_2Fin.n72_2_of h42
  have hu := N72_3Fin.used_of h72
  intro p hp
  filter_upwards [Cel.rule_ae (N72_2Fin.legal_of_42 h42)
    (N72_3Fin.oldStep_of (N72_3Fin.soundStep_of hu) (N72_3Fin.denseStep_of h72 hu) (N72_3Fin.bandStep_of hu N72_3Fin.lapStep) N72_3Fin.nullStep)
    (N72_3Fin.Roo.rootStep_of hs h2 h3 h4 h25 h35 h42 h46 N72_3Fin.Cfg.cfgStep) hp] with x ⟨h0, h1⟩ C hC
  exact Cel.cell_of hp.1 hp.2.1 h0 h1 hC

end IGBlueprint.Lib.N72_6Fin
