import HitRoot

/-!
# `TailOfStart` from `TailRayedStopped`, `RaysNoBranch`, `EdgesNest`, `EdgeStart`, `MeetOn` (no new stated lemma)

A stopped tail `H` which begins along an edge line of `J` and a line 2 `B` of `J` have a common initial arc (the end of
`tailBeginsStopped_of`), and they go on together: the nesting step of `tailPrefixStopped_of`, which needs no far line of `J`.
So neither `TailAtInnerStopped` nor `MeetStart` is used, and there is no circle through `HitMoved`.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Root79Line2

open IGBlueprint AnnularCut IGBlueprint.Root79Transport IGBlueprint.Lib.N79_1Nest MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open MeasureTheory Set Filter Topology Metric Complex IGBlueprint.Lib.N79_2
open scoped Real
open MeasureTheory Set Filter Topology IGBlueprint.Lib.N79_1Nest
open MeasureTheory Set Filter Topology Metric IGBlueprint.Lib.N79_1Nest IGBlueprint.Lib.N79_1Angle
open MeasureTheory Set Filter Topology Metric Complex IGBlueprint.Lib.N79_1Nest IGBlueprint.Lib.N79_1Edge
open MeasureTheory Set Filter Topology Metric Complex IGBlueprint.Lib.N79_1Cut
open MeasureTheory Set Filter Topology Metric
open IGBlueprint
open MeasureTheory ProbabilityTheory Set Filter Topology
open IGBlueprint.Lib.N79_2 IGBlueprint.Lib.N21_3
open MeasureTheory Set Filter Topology
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N79_1Nest
open MeasureTheory ProbabilityTheory Set Filter Metric Topology
open SupercriticalConformalCovariance SupercriticalConformalCovariance.ZBConformal
open IGBlueprint AnnularCut IGBlueprint.Root79Transport IGBlueprint.Lib IGBlueprint.Lib.N79_1Nest MeasureTheory ProbabilityTheory Set Filter Topology
open IGBlueprint.Lib.N62_7Fin

theorem tailOfStart_of (p : PairParameters) (h1 : TailRayedStopped p) (h3 : RaysNoBranch p) (h4 : EdgesNest p)
    (hs4 : EdgeStart p) (hM : MeetOn p) : TailOfStart p := by
  intro I good s hs K hK
  filter_upwards [h1 I good s hs K hK, h3 I good s hs K hK, hM I good s hs K hK] with J e1 e3 eK
  intro hm hs' hlaw hsep
  have edges : ∀ᵐ h ∂K J,
      (∀ i, EdgeOk p J true i → (lineOf p J (restrictField J.window h) true (.inr i)).Simple) ∧
      (∀ c ε c' ε' : ℚ, EdgeOk p J true (c,ε,J.force) → EdgeOk p J true (c',ε',J.force) →
        (forceLine p J (restrictField J.window h) c ε).run 0 = J.start true ∧
          ∃ u ∈ Ioc (0 : ℝ) 1, ∃ v ∈ Ioc (0 : ℝ) 1,
            (forceLine p J (restrictField J.window h) c ε).run '' Icc 0 u =
              (forceLine p J (restrictField J.window h) c' ε').run '' Icc 0 v) := by
    have b1 := h4 J hm hsep
    have b2 := hs4 J hm hsep
    rw [← hlaw.2] at b1 b2
    filter_upwards [ae_of_ae_map hlaw.1 b1, ae_of_ae_map hlaw.1 b2] with h u v
    exact ⟨u.1, v⟩
  filter_upwards [edges, e1 hm hs' hlaw hsep, e3 hm hs' hlaw hsep, eK hm hs' hlaw hsep] with h eg r1 r3 rK
  intro A1 T hA1 hg Φ hΦ l0 l1 Φc hc A hA H hH hrest B hB
  have mJ : 0 < J.modulus := hm.2.2.2.1
  set h' := restrictField J.window h with hh'
  have beg : ∃ u ∈ Ioc (0 : ℝ) 1, ∃ v ∈ Ioc (0 : ℝ) 1, B.run '' Icc 0 u = H.run '' Icc 0 v := by
    obtain ⟨c', ε', b', ok', hb0', hb1', hsub'⟩ := hrest
    have h0 : B.run 0 ∈ J.base := by
      have e : B.run 0 = J.start true := hB.2.1
      rw [e]
      exact start_mem_base J
    obtain ⟨c, ε, y, a, b, hε, d2, hy, hcase, hr, htb, hb, hsub⟩ := hB.2.2.2.2.2 0 ⟨le_rfl, one_pos⟩ h0
    rcases hcase with ⟨-, ha0, hyf⟩ | ⟨ha, hat, -⟩
    swap
    · exact absurd (ha.trans hat) (lt_irrefl _)
    simp only [if_true] at hyf
    subst ha0 hyf
    have ok : EdgeOk p J true (c,ε,J.force) := ⟨hε, d2, hy, Or.inl rfl, hr⟩
    have S := eg.2 c ε c' ε' ok ok'
    have S' := eg.2 c' ε' c ε ok' ok
    have start : B.run 0 = H.run 0 := hB.2.1.trans hH.2.2.1.symm
    exact beg_of_pieces hB.1 hH.2.1 (eg.1 _ ok) (eg.1 _ ok') ⟨htb, hb.le⟩ ⟨hb0', hb1'⟩ hsub hsub'
      (S.1.trans hB.2.1.symm) (S'.1.trans hH.2.2.1.symm) start S.2
  have hHs : H.Simple := hH.2.1
  have htr : H.trace ⊆ J.strip ∪ J.base := hH.2.2.2.2
  have start : H.run 0 = B.run 0 := hH.2.2.1.trans hB.2.1.symm
  replace beg : ∃ u ∈ Ioc (0 : ℝ) 1, ∃ v ∈ Ioc (0 : ℝ) 1, H.run '' Icc 0 u = B.run '' Icc 0 v := by
    obtain ⟨u, hu, v, hv, huv⟩ := beg
    exact ⟨v, hv, u, hu, huv.symm⟩
  have nest : H.Prefix B ∨ B.Prefix H := by
    refine prefix_or_prefix hHs hB.1 start beg fun x hx t ht hxt he => ?_
    have hx1 : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1.le, hx.2.le⟩
    have hmem : H.run x ∈ H.trace := ⟨x, hx1, rfl⟩
    rcases htr hmem with hst | hbase
    · -- in the strip: two disc rays
      obtain ⟨c, z, δ, η, ε, a, b, ok, ha, hax, hxb, hb1, hsub⟩ := r1 A1 T hA1 hg Φ hΦ l0 l1 Φc hc A hA H hH x hx hst
      obtain ⟨c', z', δ', η', ε', a', b', hcr, hzr, k1, k2, k3, hzV, hU, ha', hat, htb, hb1', hsub'⟩ :=
        hB.2.2.2.2.1 t ht (hxt ▸ hst)
      have ok' : DiscOk J (Starts Φ) (c',z',δ',η',ε') := ⟨hcr, Or.inl hzr, k1, k2, k3, hzV, hU⟩
      have sa : (H.part a b).Simple := IGBlueprint.Lib.N4_5B.simple_part hHs ha (hax.trans hxb) hb1
      have sb : (B.part a' b').Simple := IGBlueprint.Lib.N4_5B.simple_part hB.1 ha'.le (hat.trans htb) hb1'.le
      have self : ∀ C : Curve, C.subarc C := fun C => ⟨0, unitInterval.zero_mem, 1, ⟨zero_le_one, le_rfl⟩, part_one _⟩
      have nb : NoBranch (H.part a b) (B.part a' b') := by
        obtain ⟨u, hu, v, hv, he1⟩ := hsub
        obtain ⟨u', hu', v', hv', he2⟩ := hsub'
        have he2' : (lineOf p J h' true (.inl (c',z',δ',η',ε'))).part u' v' = B.part a' b' := he2
        have := r3 A1 T hA1 hg Φ hΦ l0 l1 _ _ ok ok' u v u' v' hu.1 hv.1 hv.2 hu'.1 hv'.1 hv'.2
          (by rw [he1]; exact sa) (by rw [he2']; exact sb)
        rwa [he1, he2'] at this
      exact go_on hHs hB.1 sa sb start hx ht hxt he ha hax hxb hb1 ha'.le hat htb hb1'.le (self _) (self _)
        fun p0 q0' r0 r k1 k2 k3 k4 k5 k6 k7 k8 _ => nb p0 q0' r0 r k1 k2 k3 k4 k5 k6 k7 k8
    · -- on the inner edge: the rest and the edge line along which `B` runs there
      have hBbase : B.run t ∈ J.base := hxt ▸ hbase
      obtain ⟨c, ε, y, a', b', hε, d2, hy, hcase, hr, htb, hb1', hsub'⟩ :=
        hB.2.2.2.2.2 t ⟨ht.1.le, ht.2⟩ hBbase
      rcases hcase with ⟨ht0, -, -⟩ | ⟨ha', hat, hrat⟩
      · exact absurd ht0 ht.1.ne'
      have ok : EdgeOk p J true (c,ε,y) := ⟨hε, d2, hy, Or.inr hrat, hr⟩
      have sE := eg.1 _ ok
      refine go_on (C := H) hHs hB.1 hHs sE start hx ht hxt he (a := 0) (b := 1) le_rfl hx.1 hx.2 le_rfl ha'.le hat htb
        hb1'.le ⟨0, unitInterval.zero_mem, 1, ⟨zero_le_one, le_rfl⟩, rfl⟩ hsub'
        fun p0 r q0 q hp0 hpr hr1 hq0 hqq hq1 himg hst0 hat_x => ?_
      have hfin : H.run r = (lineOf p J h' true (.inr (c,ε,y))).run q :=
        finish_eq hHs sE hp0 hpr.le hr1.le hq0 hqq.le hq1.le himg hst0
      exact rK A1 T hA1 hg Φ hΦ l0 l1 Φc hc A hA H hH _ ok p0 r q0 q hp0 hpr hr1 hq0 hqq hq1 himg hst0 hfin
        (by rw [hat_x]; exact hbase)
  exact nest

end IGBlueprint.Root79Line2

#print axioms IGBlueprint.Root79Line2.tailOfStart_of
