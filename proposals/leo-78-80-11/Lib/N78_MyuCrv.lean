import IGBlueprint.Lib.N60_4FinSuf
import IGBlueprint.Lib.N47_3FinCrv
import IGBlueprint.Lib.N8_2FinJn
import IGBlueprint.Lib.N7_4CurveTools
import IGBlueprint.Lib.N78_MyuTxt

/-!
# Node 78.1, `ObsStepJ`: the observed line as a curve of the seed line and its continuation

`line_eq`: the seed line `L` up to its first point on `X`, read in the plane, and then the path, is `L` and its continuation, read in the plane, and then the path after the lens.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N78_Myu
open IGBlueprint IGBlueprint.Lib

attribute [-instance] IGBlueprint.curveTopology

theorem shut_compact : IsCompact (closure half) := isClosed_closure.isCompact

/-- A part of a curve in a set is in the set. -/
theorem part_sub {c : Curve} {K : Set Sph} (hc : c.trace ⊆ K) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) : (c.part a b).trace ⊆ K := by
  rw [N47_3Fin.trace_part c ha hab hb]
  exact (image_mono (Icc_subset_Icc ha hb)).trans hc

/-- **The two lines are one curve.** -/
theorem line_eq {X L Cn M : Curve} {f : SphereMap} (hf : ContinuousOn f (closure half)) (hX : X.trace ⊆ closure half) (hL : L.trace ⊆ closure half)
    {t t' τ : ℝ} (h0 : 0 < t) (h1 : t < t') (h2 : t' ≤ 1) (hτ : τ ∈ Icc (0 : ℝ) 1) (hJ : L.part τ 1 = X.part t t') (hC : Cn = X.part t' 1)
    {p q : ℝ} (hpq : p ≤ q) (hq : q ≤ 1) (hM : X.map f = M.part p q) (hn : (M.part p q).Nontrivial) :
    ∃ s ∈ Icc p q, M.run s = f (X.run t) ∧ ((L.part 0 τ).map f).join (M.part s 1) = ((L.join Cn).map f).join (M.part q 1) := by
  have hK := shut_compact
  have t1 : t ≤ 1 := h1.le.trans h2
  have p1 := part_sub hX le_rfl h0.le t1
  have p2 := part_sub hX h0.le t1 le_rfl
  have p3 := part_sub hX h0.le h1.le h2
  have p4 := part_sub hX (h0.le.trans h1.le) h2 le_rfl
  have p5 := part_sub hL le_rfl hτ.1 hτ.2
  have rs := fun (c : Curve) (a b : ℝ) => N47_3Fin.run_part_zero c a b
  have rf := fun (c : Curve) (a b : ℝ) => N47_3Fin.run_part_one c a b
  have ms : ∀ {c : Curve}, c.trace ⊆ closure half → (c.map f).start = f c.start := fun hc => N7_4.start_map_of_continuousOn hK hc hf
  have mf : ∀ {c : Curve}, c.trace ⊆ closure half → (c.map f).finish = f c.finish := fun hc => N7_4.finish_map_of_continuousOn hK hc hf
  -- the time on the path
  have e1 : X.map f = ((X.part 0 t).map f).join ((X.part t 1).map f) := by
    conv_lhs => rw [← N60_4Fin.part_all X, ← N60_4Fin.join_adj X h0.le t1]
    exact N7_4.map_join_eq hK p1 p2 hf (by rw [rf, rs])
  obtain ⟨θ, hθ, -, e2⟩ := N60_4Fin.join_split (X := (X.part 0 t).map f) (Y := (X.part t 1).map f) (by rw [mf p1, ms p2, rf, rs])
  rw [← e1, hM] at e2
  obtain ⟨s, hs, -, e3, -⟩ := N47_3Fin.cut_common (X := M) (Y := M.part p q) (a := p) (a' := q) (b := 0) (b' := 1) zero_le_one hpq
    (N60_4Fin.part_all _).symm (by rw [N60_4Fin.part_all]; exact hn) hθ
  rw [e2] at e3
  have e4 : M.run s = f (X.run t) := by
    rw [← rs M s q, e3, ms p2, rs]
  refine ⟨s, hs, e4, ?_⟩
  -- the seed line and its continuation
  have j1 : (L.part 0 τ).finish = (X.part t 1).start := by
    rw [rf, rs, ← rs L τ 1, hJ, rs]
  have e5 : L.join Cn = (L.part 0 τ).join (X.part t 1) := by
    have j2 : (X.part t t').finish = Cn.start := by rw [hC, rf, rs]
    have j3 : (L.part 0 τ).finish = (X.part t t').start := by rw [← hJ, rf, rs]
    conv_lhs => rw [← N60_4Fin.part_all L, ← N60_4Fin.join_adj L hτ.1 hτ.2, hJ]
    rw [N8_2Fin.join_assoc' j3 j2, hC, N60_4Fin.join_adj X h1.le h2]
  rw [e5, N7_4.map_join_eq hK p5 p2 hf j1, ← e3, N8_2Fin.join_assoc' ?_ (by rw [rf, rs]), N60_4Fin.join_adj M hs.2 hq]
  rw [e3, mf p5, ms p2, j1]

end IGBlueprint.Lib.N78_Myu
