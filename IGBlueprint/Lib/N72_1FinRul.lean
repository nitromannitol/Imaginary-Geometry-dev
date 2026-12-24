import IGBlueprint.Lib.N72_8FinWid
import IGBlueprint.Lib.N72_6FinCelAsm

/-!
# Node 72.1: the cells of the banks for `avoid K ≤ c`

`rule_wide`: from the critical weight on the banks have the tails of late bands, whose sides are walks with the rule of 72.6; so the banks have the rule at all inner times.
`cells_ae`: in both cases of `c` every disk of the banks has a cell.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_2Fin (markedLaw)
open IGBlueprint.Lib.N72_3Fin (shape banks)
open IGBlueprint.Lib.N72_6Fin (Cell)
open IGBlueprint.Lib.N72_6Fin.Cel (LRule tst full_tst pic_rule tail_rule)
open IGBlueprint.Lib.N72_8Fin (picAll fine_ae is_of_shape bank_half)

/-- **The rule of the banks for `avoid K ≤ c`** (ADAPTED COPY of `N72_8Fin.wide_clear`). -/
theorem rule_wide (h42 : N72_2Fin.Open42_2L) {p : ConeProfile} (hp : p.good) (hc : avoid p.K ≤ p.c) (hs : ∀ᵐ x ∂markedLaw p, shape p x (banks p x))
    (hnf : ∀ᵐ x ∂markedLaw p, ∀ t, ¬x.1.allFused (N72_2Fin.markedWord p) t) :
    ∀ᵐ x ∂markedLaw p, ∀ s : Side, ∀ e ∈ Ioo (0 : ℝ) 1, LRule p s (banks p x s).run e := by
  have hc' := N72_0Fin.Bas.avoid_low hp hc
  filter_upwards [picAll h42 hp hc' (full_tst hp.1), hnf, hs, fine_ae hp hc'] with x h1 h2 h3 hf s l hl
  have hP : ∀ a b : ℝ≥0, a < b → ∃ v ∈ Ioo a b, ∃ (X : Curve) (W : BankPair), N72_3Fin.LiftAt x.1 v X ∧ W.encloses X ∧
      ∀ s, ∀ r ∈ Ioo (0 : ℝ) 1, LRule p s (W s).run r := fun a b hab => by
    obtain ⟨v, hv, e, l, M, c, n, a, b, g, d, σ, h⟩ := h1 a b hab fun q _ => h2 q
    exact ⟨v, hv, _, _, h.liftAt, h.enc, pic_rule h⟩
  have hU : N72_0Fin.Ban.Up x.1 := fun a b hab => by
    obtain ⟨v, hv, X, W, a1, a2, -⟩ := hP a b hab
    exact ⟨v, hv, X, W, a1, a2⟩
  obtain ⟨κ, k⟩ := N57_2Fin.exists_kap hf.1 hf.2.1
  have hb : l / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hl.1], by linarith [hl.1, hl.2]⟩
  obtain ⟨t, -, ht⟩ := N72_0Fin.Lat.late_lift hf.1 hf.2.1 hf.2.2 hU k (is_of_shape hf h3) hb 0
  obtain ⟨v, hv, X, W, a1, a2, a3⟩ := hP t (t + 1) (lt_add_one t)
  obtain ⟨a, ha, e⟩ := (ht v hv.1.le X W a1 a2).1 s
  obtain ⟨b1, b2⟩ := bank_half h3 s
  exact tail_rule b1 (a2.1.1 s).1 b2.2.1 ((a2.1.1 s).2.2.trans a1.start) ⟨hb.1.le, hb.2⟩ ha e.symm (a3 s) l ⟨by linarith [hl.1], hl.2⟩

/-- **Every disk of the banks has a cell**, in both cases of `c`, from the ground inputs. -/
theorem cells_ae (hs : N46_2Fin.Split) (h2 : N34_5Fin.Open34_2) (h3 : N34_5Fin.Open34_3) (h4 : N34_5Fin.Open34_4) (h25 : N43_2Fin.R25.Repaired25_6)
    (h35 : N36_2Fin.Open35_3) (h42 : N47_2Fin.Open42_2) (h46 : N46_3Fin.Open46_1) {p : ConeProfile} (hp : p.good) (hr : p.a₀ ≤ p.r) :
    ∀ᵐ x ∂markedLaw p, ∀ C ∈ (banks p x).disks, ∃ d, Cell p (banks p x) C d := by
  by_cases hc : p.c < avoid p.K
  · exact N72_6Fin.cellStep hs h2 h3 h4 h25 h35 h42 h46 p ⟨hp, hr, hc⟩
  · have hsh := N72_8Fin.shape_ae hs h2 h3 h4 h25 h35 h42 h46 hp hr
    filter_upwards [hsh, rule_wide (N72_2Fin.legal_of_42 h42) hp (not_lt.1 hc) hsh
      ((N72_0Fin.Bas.base (N72_2Fin.n72_2_of h42) hp (not_lt.1 hc)).mono fun x h => h.nofuse)] with x a1 a2 C hC
    exact N72_6Fin.Cel.cell_of hp hr a1 a2 hC

end IGBlueprint.Lib.N72_1Fin
