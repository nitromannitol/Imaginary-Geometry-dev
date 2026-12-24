import IGBlueprint.Lib.N79_1DlmCor
import IGBlueprint.Lib.N79_1DkmTop
import IGBlueprint.Lib.N79_1DkmEdg
import IGBlueprint.Lib.N79_1DkxArc
import IGBlueprint.Lib.N79_1ConRootSide
import IGBlueprint.Lib.N79_1ConMain
import IGBlueprint.Lib.N79_1ConLine2Meet

/-!
# Node 79.1, second line: a contact with line 1 inside the older cut

`IGBlueprint.Line2Meet.meetOn2Line`, in the words of `N79_1ConLine2Meet`. At the contact take a small edge line of `J` on which `K` runs; `meet_core`
(node 62.8 with line 1 as the wall and line 2 as the ray) says that `K` goes on along the rest of line 2, hence so does the given edge line.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped Real

namespace IGBlueprint.Line2Meet

open IGBlueprint IGBlueprint.Lib IGBlueprint.AnnularCut IGBlueprint.Lib.N62_8Fin
open IGBlueprint.Lib.N79_1Dlm (DiscIx TurnPair EdgeStage edge_stage rays_turned tail_clock meet_core)
open IGBlueprint.Root79Line2 (arc_mono arc_image arc_initial sub_mono lattice_gap edgeNice_ae rootSide cont_value)

theorem meetOn2Line (p : PairParameters) (hp : p.good) : MeetOn2Line p := by
  intro I good s' hs K0 hKg
  have hk : flowing p.q := hp.1
  have hL := IGBlueprint.Lib.N79_1Dkm.linesGiven hp
  obtain ⟨S, hS, hR, hRd⟩ := rigidStep hk
  have h28 : PlaneGraph (.flow p.q 0 0) ∧ ∃ F, PlaneVersion (.flow p.q 0 0) F :=
    ⟨(IGBlueprint.n28_3 p.q 0 0 hk (IGBlueprint.Lib.N79_1.flow_zero hk)).2.2.1,
      (IGBlueprint.n28_3 p.q 0 0 hk (IGBlueprint.Lib.N79_1.flow_zero hk)).2.2.2.1⟩
  have grows : I.grows p s' (I.unselectedGrowth p s') := (hL I good.1 good.2.1).2.2.2.2.2 s' hs
  have : Nonempty AnnularCut := ⟨I⟩
  have prob : ∀ᵐ J ∂(I.gaussian p).map (I.unselectedGrowth p s'), IsProbabilityMeasure (K0 J) := hKg.2.2.2.1
  filter_upwards [prob, IGBlueprint.Root79Transport.fiber_given hKg, IGBlueprint.Root79Transport.ae_given hKg grows.2.1,
    IGBlueprint.Root79Transport.ae_given hKg (rays_turned p I hp good.1 h28 (testStep hk S hS))] with J hprob feq fgrow rI
  intro hm hs' hlaw hsep
  have fib : ∀ᵐ h ∂K0 J, I.grownIn p h s' J := by
    filter_upwards [feq, fgrow] with h e g
    rwa [e] at g
  obtain ⟨houter, hle⟩ : J.outer = I.outer ∧ J.window ≤ I.window := by
    obtain ⟨h, A, -, hc⟩ := fib.exists
    exact ⟨hc.1, IGBlueprint.StartFree.window_le hc.1 hc.2.2.2.2.1.1⟩
  have onJ : ∀ (Q : Fld J.window → Prop), (∀ᵐ X ∂J.gaussian p, Q X) →
      ∀ᵐ h ∂K0 J, Q (restrictField J.window h) := by
    intro Q base
    rw [← hlaw.2] at base
    exact ae_of_ae_map hlaw.1 base
  filter_upwards [rI, onJ _ (edgeNice_ae p hp J hm (C := univ) MeasurableSet.univ (fun u _ => ae_of_all _ fun z => mem_univ _)),
    onJ _ (IGBlueprint.EdgeSmall79.edgeSmall p hp J hm hsep), onJ _ (rootSide p hp hL J hm hsep),
    onJ _ (edge_stage p J hp hm true hS),
    onJ _ (IGBlueprint.Lib.N79_1Dkx.line_countable hp hm true (IGBlueprint.Lib.N79_1Dkx.marks_countable J))]
    with h hr hnJ hsJ hpJ hst hmJ
  intro A1 T hA1 hg Φ hΦ _ _ Φc hc' A hA H hHt i hok E s0 s q0 q h0 h1 h2 h3 h4 h5 _ _ e1 hbase
    Kl hKl a t b ha hat htb hb himg0 eHK hsub _ hre
  have hc : IGBlueprint.Root79Tail.Closes I J Φ Φc := ⟨hc'.cont, hc'.eq, hc'.maps, hc'.comm, hc'.edge, hc'.near⟩
  have hgr : IGBlueprint.Root79Tail.Grown I J A1 T Φ :=
    ⟨good.1, good.2.1, hm, hsep, houter, ⟨hA1.1, hA1.2.1, hA1.2.2.1, hA1.2.2.2.1⟩, hg.1, hg.2.1, hΦ⟩
  set y0 : ℝ := (value (H.run s)).im with hy0
  obtain ⟨⟨T₀, hT₀, hAH⟩, hHs, hHst, -, htr⟩ := hHt
  have hs0 : 0 < s := h0.trans_lt h1
  have hsI : s ∈ Icc (0:ℝ) 1 := ⟨hs0.le, h2.le⟩
  -- the contact point
  have hz0 : value (H.run s) = (y0:ℂ)*Complex.I := by
    obtain ⟨z, hz, e⟩ := hbase
    have e' : value (H.run s) = z := by rw [← e]; rfl
    refine Complex.ext ?_ ?_
    · rw [e', show z.re = 0 from hz]; simp
    · simp [hy0]
  have hpz : H.run s = pt (y0 * Complex.I) := by
    rw [← hz0]
    obtain ⟨z, -, e⟩ := hbase
    rw [← e]; rfl
  have hKs : Kl.Simple := hKl.1
  have hKt : Kl.run t = H.run s := eHK.symm
  have htI : t ∈ Ioo (0:ℝ) 1 := ⟨ha.trans hat, htb.trans hb⟩
  have hKb : Kl.run t ∈ J.base := hKt ▸ hbase
  -- the contact is at no mark of `J`
  have off := fun z hz => hmJ Kl hKs hKl.2.2.2.2 t htI z hz
  have dJ : ∀ n : ℤ, y0 ≠ J.driver + fullTurn * n := fun n e => off y0 ⟨(n, false), e.symm⟩ (hKt.trans hpz)
  have dF : ∀ n : ℤ, y0 ≠ J.force + fullTurn * n := fun n e => off y0 ⟨(n, true), e.symm⟩ (hKt.trans hpz)
  obtain ⟨d1, d10, g1⟩ := lattice_gap y0 J.driver dJ
  obtain ⟨d2, d20, g2⟩ := lattice_gap y0 J.force dF
  set dj : ℝ := min d1 d2 with hdj
  have dj0 : 0 < dj := lt_min d10 d20
  -- the small line of `J`
  obtain ⟨c2, ε2, y2, a2, b2, ok2, small2, ha2, hat2, htb2, hb2, sub2⟩ := hsJ Kl hKl (dj/4) (by linarith) t htI hKb
  set L2 := J.edgeLine p true c2 ε2 y2 (restrictField J.window h) with hL2
  have hLis : E.Simple := (hnJ i.1 i.2.1 i.2.2 hok).1
  obtain ⟨L2s, L2tr, -⟩ := hnJ c2 ε2 y2 ok2
  obtain ⟨m2, m2c, m2m, m2t, m2e⟩ := sub_mono hKs L2s ha2.le (hat2.trans htb2) hb2.le sub2
  have it2 : t ∈ Icc a2 b2 := ⟨hat2.le, htb2.le⟩
  have c2y : |y0 - c2| ≤ (ε2:ℝ) := by
    obtain ⟨ζ, hζ, e⟩ := L2tr (m2 t) (m2t it2)
    have e' : pt ((y0:ℂ)*Complex.I) = pt (-Complex.I*ζ) := by
      rw [← e, ← hpz, ← hKt]; exact (m2e t it2).symm
    have eζ : ζ = -(y0:ℂ) := by
      refine mul_left_cancel₀ (neg_ne_zero.2 Complex.I_ne_zero) ?_
      rw [← OnePoint.coe_injective e']; ring
    rw [mem_closedBall, dist_eq_norm, eζ] at hζ
    have : -(y0:ℂ) - -((c2:ℝ):ℂ) = (((c2:ℝ) - y0 : ℝ) : ℂ) := by push_cast; ring
    rwa [this, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm] at hζ
  have off2 : ∀ z ∈ Icc ((c2:ℝ) - 2*ε2) ((c2:ℝ) + 2*ε2), ∀ n : ℤ,
      z ≠ J.driver + fullTurn * n ∧ z ≠ J.force + fullTurn * n := fun z hz n => by
    have h6 := abs_le.1 c2y
    have h7 : |y0 - z| < dj := by rw [abs_lt]; constructor <;> linarith [hz.1, hz.2]
    exact ⟨fun e => absurd (g1 n) (not_le.2 (e ▸ h7.trans_le (min_le_left _ _))),
      fun e => absurd (g2 n) (not_le.2 (e ▸ h7.trans_le (min_le_right _ _)))⟩
  have sideJ : 0 < (y2 - y0) * (J.force - y0) := by
    have := hpJ Kl hKl c2 ε2 y2 ok2 off2 a2 t b2 ha2 hat2 htb2 hb2 sub2 hKb
    rwa [hKt, ← hy0] at this
  -- the clocks
  obtain ⟨κ, κc, κs, κI, κ1, zc, zm, κe⟩ := tail_clock hgr hc hA.1 hT₀ hAH hHs htr
  obtain ⟨m0, m0c, m0m, m0t, m0e, -, m0t'⟩ := arc_mono hHs (f := Kl.run) htI.1
    ((IGBlueprint.Root79Back.crun Kl).mono (Icc_subset_Icc le_rfl htI.2.le))
    (hKs.mono (Icc_subset_Icc le_rfl htI.2.le))
    (fun x hx => image_mono (Icc_subset_Icc le_rfl h2.le) (himg0.symm ▸ mem_image_of_mem Kl.run hx))
    (α := 0) (β := s) ⟨le_rfl, zero_le_one⟩ hsI hsI.1 (by
      have k0 : Kl.run 0 = J.start true := hKl.2.1
      have k1 : H.run 0 = J.start true := hHst
      rw [k0, k1]) hKt
  obtain ⟨as, gs, hst2⟩ := hst c2 ε2 y2 ok2
  obtain ⟨u1, hu1, t1, ht1, img4⟩ := meet_core p hp hgr hc h hle hA1.2.2.2.2 hR hRd hr hA.1 hA.2.2.2.2 κc κs κI κ1 zc zm κe ⟨hs0, h2⟩ htI hpz hKt
    (by rw [← hz0]; exact hre) m0c m0m m0t m0e m0t' (by exact_mod_cast ok2.1) ok2.2.1 hst2 L2s off2 sideJ ha2.le hat2 htb2 m2c m2m m2t m2e
  -- back to the given line
  obtain ⟨m, mc, mm, mt, me⟩ := sub_mono hKs hLis ha.le (hat.trans htb) hb.le hsub
  have itab : t ∈ Icc a b := ⟨hat.le, htb.le⟩
  have mtq : m t = q := hLis (mt itab) ⟨h3.trans h4.le, h5.le⟩ (by rw [me t itab, hKt]; exact e1)
  have tt2 : t < min t1 b := lt_min ht1.1 htb
  obtain ⟨u2, hu2, img5, -⟩ := arc_initial hHs hKs hsI.1 hu1.1 hu1.2 htI.1.le ht1.1 (ht1.2.trans hb2.le) img4
    (by rw [hKt]) tt2 (min_le_left _ _)
  have it2' : min t1 b ∈ Icc a b := ⟨(hat.trans tt2).le, min_le_right _ _⟩
  have img6 := arc_image (g := E.run) mc mm me hat.le tt2.le (min_le_right t1 b)
  rw [mtq] at img6
  have qv : q < m (min t1 b) := mtq ▸ mm itab it2' tt2
  exact ⟨u2, ⟨hu2.1, hu2.2.trans hu1.2⟩, m (min t1 b), ⟨qv, (mt it2').2⟩, img5.trans img6⟩

end IGBlueprint.Line2Meet
