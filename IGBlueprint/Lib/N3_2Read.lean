import IGBlueprint.Lib.N3_2Orders
import IGBlueprint.Lib.N6_6Compose

/-! The actual branch laws in the two orders. At the root use constancy
of the finite cumulative sum immediately to its right. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
namespace IGBlueprint.Lib.N3_2
open IGBlueprint YuWays

theorem branch_adjacent {k : ℝ} (hk : 0 < k) {w : Word} {p : Pocket} {a b : ℝ}
    (ha : ∀ r : ℝ, 0 ≤ r → w.cum p.side r = a)
    {v : Word} (hv : p.readsWord w v b) :
    chordal k v = adjLaw k (p.side.select a b) (p.side.select b a) := by
  have hpos (r : ℝ) (hr : 0 < r) : v.cum p.side r = a := by
    have hx : p.side.sign * r ∈ p.side.ray := by
      change 0 < p.side.sign * (p.side.sign * r)
      rw [← mul_assoc,N6_6.sign_mul_self,one_mul]
      exact hr
    have e := hv.2.2 _ hx
    have he : |p.side.sign * r| = r := by
      cases p.side <;> simp [Side.sign,abs_of_pos hr]
    rw [he] at e
    exact e.trans (ha _ (abs_nonneg _))
  have hall (r : ℝ) (hr : 0 ≤ r) : v.cum p.side r = a := by
    obtain ⟨x,hx,h⟩ := ((N5_3.eventually_cum v p.side r).and
      (eventually_mem_nhdsWithin (s := Ioi r))).exists
    exact hx.symm.trans (hpos x (hr.trans_lt h))
  apply N14_1.chordal_eq_of_cum hk hv.1 (ordered_adj _ _)
  intro s r hr
  rw [cum_adjacent_side _ _ _ hr]
  have h₁ := hall r hr
  have h₂ := hv.2.1 r hr
  cases he : p.side <;> rw [he] at h₁ h₂ <;> cases s <;> first | exact h₁ | exact h₂

theorem right_branch_law {k a b : ℝ} (hk : 0 < k) {L : Curve} {p : Pocket}
    (hp : N9_8.ispec L 1 p) {P : Measure Curve}
    (hl : HolderLaw k (tildeWord (Word.adjacent a (b+2)) b) .right b L P) :
    HasLawOn P p.branch (adjLaw k b 0) := by
  have hs : p.side = .right := N6_6.side_eq_of_sign (N6_6.ispec_sign hp) (by norm_num [Side.sign])
  obtain ⟨v,hv,h⟩ := hl.2.2.1 p hp.1 hs
  have he := branch_adjacent hk (a := 0) (fun r hr => by
    rw [hs,cum_add_root _ _ _ hr,cum_adjacent_side _ _ _ hr]
    simp [Side.select]
    <;> ring) hv
  rw [hs] at he
  rw [he] at h
  exact h

theorem left_branch_law {k a b : ℝ} (hk : 0 < k) {R : Curve} {p : Pocket}
    (hp : N9_8.ispec R (-1) p) {P : Measure Curve}
    (hl : HolderLaw k (Word.adjacent a (b+2)) .left b R P) :
    HasLawOn P p.branch (adjLaw k a b) := by
  have hs := N9_8.side_left hp
  obtain ⟨v,hv,h⟩ := hl.2.2.1 p hp.1 hs
  have he := branch_adjacent hk (a := a) (fun r hr => by
    rw [hs,cum_adjacent_side _ _ _ hr];rfl) hv
  rw [hs] at he
  rw [he] at h
  exact h

theorem right_draw {k a b : ℝ} (hk : 0 < k) {L : Curve} (hs : L.Simple)
    (hc : halfChord L) (ha : Disjoint L.realTrace Side.right.ray) {p : Pocket}
    (hp : N9_8.ispec L 1 p) {P : Measure Curve}
    (hl : HolderLaw k (tildeWord (Word.adjacent a (b+2)) b) .right b L P) :
    P = inChart p.chart (adjLaw k b 0) := by
  have hside : p.side = .right :=
    N6_6.side_eq_of_sign (N6_6.ispec_sign hp) (by norm_num [Side.sign])
  have hfl := N14_1.first_last hs hc.1 hc.2.1 hp.1 (by rwa [hside])
  have hcomp : (fun y => (p.branch y).map p.chart) =ᵐ[P] id := by
    filter_upwards [hl.2.1] with y hy
    exact N14_1.map_branch hp.1 hfl hc.1 hc.2.1 hy.2.1 hy.1.1 hy.1.2.1
      (hy.2.2.2.1 p hp.1 hside)
  have h := right_branch_law hk hp hl
  have hm : AEMeasurable (fun y : Curve => y.map p.chart) (P.map p.branch) := by
    rw [h.2]
    exact N17_2Chart.aemeasurable_map isClosed_closure.isCompact hp.1.2.2.2.2.1.1.1.2
      (ae_trace hk (ordered_adj _ _))
  rw [inChart,← h.2,AEMeasurable.map_map_of_aemeasurable hm h.1]
  exact (Measure.map_congr hcomp).trans Measure.map_id |>.symm

end IGBlueprint.Lib.N3_2
