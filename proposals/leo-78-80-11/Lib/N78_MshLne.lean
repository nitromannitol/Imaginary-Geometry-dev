import IGBlueprint.Lib.N78_MocGeo
import IGBlueprint.Lib.N62_7FinCrv
import IGBlueprint.Lib.N5_1Full
import IGBlueprint.Lib.N14_2Null
import IGBlueprint.Lib.N7_4FinL
import IGBlueprint.Lib.N5_2FiniteSimple

/-!
# Node 78.1, `ShapeStep`: one boundary line and its image in the slit

`Whole c`: the curve `c` is simple, from the origin to the pole, in the closed half-plane. `ae_whole`: the line of a legal word is so, and it avoids an interval next
to the origin on which the weight sum is `0`, with its end point, and one more point. `image_whole`: the image of such a line under the chart of the slit from a corner is simple,
when the line avoids the near bank and the other corner.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N78_Msh

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N78_Moc
open IGBlueprint.Lib.N62_7Fin (Slit geomStep dropped exists_clocked map_ofFun ofFun_run)

/-- A simple curve from the origin to the pole in the closed half-plane. -/
def Whole (c : Curve) : Prop := c.Simple ∧ c.start = pt 0 ∧ c.finish = pole ∧ c.trace ⊆ closure half

/-- The curve `c` avoids the bank between `0` and `m` and the point `o`. -/
def Off (c : Curve) (m o : ℝ) : Prop := (∀ y ∈ uIcc m 0 \ {0}, realPt y ∉ c.trace) ∧ realPt o ∉ c.trace

theorem ae_whole {q : ℝ} (hq : flowing q) {v : Word} (hv : v.legal) {s : Side} {m o : ℝ} (hm : 0 < s.sign * m) (ho : o ≠ 0)
    (h0 : ∀ t, 0 < t → t < |m| → v.cum s t = 0) : ∀ᵐ h ∂v.field q, Whole (graphPath q v h) ∧ Off (graphPath q v h) m o := by
  have hk : ordinary q := ⟨hq.1, hq.2.le⟩
  have hr := N5_2.ready_of_legal hv
  have hav : avoid q ≤ 0 := by unfold avoid; linarith [hq.2]
  have hm0 : m ≠ 0 := fun h => by rw [h, mul_zero] at hm; exact lt_irrefl _ hm
  refine (N7_4Fin.ae_chordal hq.1 hv.1 (Q := fun c => Whole c ∧ Off c m o)).1 ?_
  have hJ : ∃ J : Set ℝ, OpenReading v s J 0 ∧ uIcc m 0 \ {0} ⊆ insert m J := by
    cases s
    · have hm : 0 < (-1 : ℝ) * m := hm
      have hm' : m < 0 := by linarith
      refine ⟨Ioo m 0, ⟨isOpen_Ioo, ⟨nonempty_Ioo.2 hm', isPreconnected_Ioo⟩, fun y hy => ?_, fun y hy => ?_⟩, fun y hy => ?_⟩
      · show 0 < (-1 : ℝ) * y
        linarith [hy.2]
      · rw [abs_of_neg hy.2]; exact h0 _ (by linarith [hy.2]) (by rw [abs_of_neg hm']; linarith [hy.1])
      · rw [uIcc_of_le hm'.le] at hy
        rcases hy.1.1.eq_or_lt with h | h
        · exact .inl h.symm
        · exact .inr ⟨h, lt_of_le_of_ne hy.1.2 hy.2⟩
    · have hm : 0 < (1 : ℝ) * m := hm
      have hm' : 0 < m := by linarith
      refine ⟨Ioo 0 m, ⟨isOpen_Ioo, ⟨nonempty_Ioo.2 hm', isPreconnected_Ioo⟩, fun y hy => ?_, fun y hy => ?_⟩, fun y hy => ?_⟩
      · show 0 < (1 : ℝ) * y
        linarith [hy.1]
      · rw [abs_of_pos hy.1]; exact h0 _ hy.1 (by rw [abs_of_pos hm']; exact hy.2)
      · rw [uIcc_of_ge hm'.le] at hy
        rcases hy.1.2.eq_or_lt with h | h
        · exact .inl h
        · exact .inr ⟨lt_of_le_of_ne hy.1.1 (Ne.symm hy.2), h⟩
  obtain ⟨J, hJ, hsub⟩ := hJ
  filter_upwards [N5_2.ae_chordal_simple_ready hq hr, N7_4Fin.ae_line' hk hr, N6_3.ae_finish_legal hq.1 hv,
    N5_1Full.n5_1_full q v s J 0 hk hr hJ hav, N14_2.ordinary_polar hk hv hm0, N14_2.ordinary_polar hk hv ho] with c c1 c2 c3 c4 c5 c6
  refine ⟨⟨c1, c2.zero, c3, c2.sub⟩, fun y hy h => ?_, c6⟩
  rcases hsub hy with rfl | h1
  · exact c5 h
  · exact Set.disjoint_left.1 c4 h h1

variable {L : Curve} {z : ℂ} {x p : ℝ} {e : Side → ℝ}

theorem Fy_maps (S : Slit L z x e p) (y : ℝ) : MapsTo (Fy L y) (closure half) (closure half) := by
  refine MapsTo.closure_of_continuousOn (fun q hq => ?_) (Fy_cont S y)
  have h1 : Fy L y q ∈ pt '' N59_2Fin.ext L := Fy_half S y ▸ mem_image_of_mem _ hq
  obtain ⟨w, hw, hw'⟩ := h1
  exact ⟨w, (S.ext_sub_H hw).1, hw'⟩

/-- **The image of a line in the slit.** -/
theorem image_whole (S : Slit L z x e p) (s : Side) {c : Curve} (hc : Whole c) (ho : Off c (p - e s) (e s.opp - e s)) :
    (c.map (Fy L (e s))).Simple ∧ (c.map (Fy L (e s))).run 0 = L.finish ∧ (c.map (Fy L (e s))).run 1 = pole ∧ (c.map (Fy L (e s))).trace ⊆ closure half := by
  obtain ⟨c1, c2, c3, c4⟩ := hc
  have hF := Fy_cont S (e s)
  obtain ⟨n1, n2, n3⟩ := N7_3Fin.map_facts c4 hF
  have hT := N47_2Fin.turn_translate (e s)
  have hreal : ∀ y : ℝ, translate (e s : ℂ) (realPt y) = realPt (y + e s) := fun y => by
    show pt ((y : ℂ) + (e s : ℂ)) = pt ((y + e s : ℝ) : ℂ)
    rw [Complex.ofReal_add]
  have hback : ∀ q (v : ℝ), translate (e s : ℂ) q = realPt v → q = realPt (v - e s) := fun q v h =>
    hT.inj (by rw [h, hreal, sub_add_cancel])
  have hoff : ∀ q ∈ c.trace, translate (e s : ℂ) q ∈ closure half \ realPt '' dropped p (e s) (e s.opp) := fun q hq => by
    refine ⟨hT.maps' (c4 hq), ?_⟩
    rintro ⟨v, hv | hv, hv'⟩
    · have h1 := hback q v hv'.symm
      refine ho.1 (v - e s) ⟨?_, fun h => hv.2 ?_⟩ (h1 ▸ hq)
      · have h2 := hv.1
        rw [mem_uIcc] at h2 ⊢
        rcases h2 with h2 | h2
        · exact .inl ⟨by linarith [h2.1], by linarith [h2.2]⟩
        · exact .inr ⟨by linarith [h2.1], by linarith [h2.2]⟩
      · have h : v - e s = 0 := h
        exact mem_singleton_iff.2 (by linarith)
    · rw [mem_singleton_iff.1 hv] at hv'
      exact ho.2 (hback q _ hv'.symm ▸ hq)
  have hinj : InjOn (Fy L (e s)) c.trace := fun a ha b hb h =>
    hT.inj ((geomStep _ _ _ _ _ S).2.2 s s.opp (hoff a ha) (hoff b hb) h)
  refine ⟨?_, (Fy_start S s c4 c2), ?_, ?_⟩
  · have h1 : ContinuousOn c.run (Icc 0 1) := (N17_2Window.continuous_run c).continuousOn
    have h2 : ContinuousOn (fun u => Fy L (e s) (c.run u)) (Icc 0 1) := hF.comp h1 fun u hu => c4 ⟨u, hu, rfl⟩
    have h3 : c.map (Fy L (e s)) = Curve.ofFun fun u => Fy L (e s) (c.run u) := by
      conv_lhs => rw [← ofFun_run c]
      exact map_ofFun h1 h2
    obtain ⟨φ, hφ⟩ := exists_clocked h2
    rw [h3]
    exact hφ.simple fun u hu v hv huv => c1 hu hv (hinj ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩ huv)
  · have h1 := n2
    rw [c3, Fy_pole S (e s)] at h1
    exact h1
  · rw [n3]; rintro _ ⟨q, hq, rfl⟩; exact Fy_maps S (e s) (c4 hq)

end IGBlueprint.Lib.N78_Msh
