import IGBlueprint.Lib.N79_1FedRepPts
import IGBlueprint.Lib.N79_1PosOpnPts
import IGBlueprint.Lib.N47_3FinLim

/-!
# `follows_edge` of node 79.1: `RepeatStep` from its parts

`subarc_lim`: a piece whose shorter pieces are pieces of a curve `L` is a piece of `L`. `go_through`: so a path which can always go on a bit along `L`
does it as long as it stays in the disc. `repeatStep_of`: `RepeatStep` from `JoinStep` and the three parts `Stay…Step`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1Fed

open IGBlueprint IGBlueprint.QLines
open IGBlueprint.Lib.N79_1Pos (part_subarc)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

theorem isOpen_disc (c ε : ℝ) : IsOpen (disc c ε) := OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball

/-- **Pieces of `L` pass to the limit.** Nothing is asked of the two curves. -/
theorem subarc_lim {A L : Curve} {a s : ℝ} {u : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 s)) (h : ∀ n, (A.part a (u n)).subarc L) :
    (A.part a s).subarc L := by
  choose p hp q hq e using h
  have hK : IsCompact (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨⟨p', q'⟩, -, φ, hφ, hl⟩ := hK.tendsto_subseq (x := fun n => (p n, q n)) fun n => ⟨hp n, (hp n).1.trans (hq n).1, (hq n).2⟩
  have hp' : Tendsto (fun n => p (φ n)) atTop (𝓝 p') := (continuous_fst.tendsto _).comp hl
  have hq' : Tendsto (fun n => q (φ n)) atTop (𝓝 q') := (continuous_snd.tendsto _).comp hl
  have h1 := N47_3Fin.tendsto_parts L hp' hq'
  have h2 := N47_3Fin.tendsto_parts A (tendsto_const_nhds (x := a)) (hu.comp hφ.tendsto_atTop)
  refine ⟨p', ⟨ge_of_tendsto' hp' fun n => (hp _).1, le_of_tendsto' hp' fun n => (hp _).2⟩, q',
    ⟨le_of_tendsto_of_tendsto' hp' hq' fun n => (hq _).1, le_of_tendsto' hq' fun n => (hq _).2⟩, ?_⟩
  exact tendsto_nhds_unique (h1.congr fun n => e (φ n)) h2

/-- The times up to which `A` runs along `L` are closed. -/
theorem isClosed_along (A L : Curve) (a b z : ℝ) : IsClosed ({s | (A.part a s).subarc L} ∩ Icc b z) := by
  refine IsClosed.inter (isClosed_of_closure_subset fun s hs => ?_) isClosed_Icc
  obtain ⟨u, hu, hl⟩ := mem_closure_iff_seq_limit.1 hs
  exact subarc_lim hl hu

/-- **From a bit to the whole piece.** -/
theorem go_through {A L : Curve} {a b z : ℝ} (hab : a < b) (hbz : b ≤ z) (h0 : (A.part a b).subarc L)
    (h : ∀ t, a < t → t < z → (A.part a t).subarc L → ∃ b', t < b' ∧ (A.part a b').subarc L) : (A.part a z).subarc L := by
  refine (isClosed_along A L a b z).Icc_subset_of_forall_exists_gt h0 (fun t ht y hy => ?_) ⟨hbz, le_rfl⟩
  have h1 : a < t := hab.trans_le ht.2.1
  obtain ⟨b', h2, h3⟩ := h t h1 ht.2.2 ht.1
  exact ⟨min b' y, N63_1Fin.subarc_trans (part_subarc A le_rfl (le_min (h1.trans h2).le (h1.trans hy).le) (min_le_left _ _) (h1.trans h2)) h3,
    lt_min h2 hy, min_le_right _ _⟩

/-- **`RepeatStep`** from its four parts. -/
theorem repeatStep_of (hJ : JoinStep) (h1 : StayInStep) (h2 : StayFreshStep) (h3 : StayRepeatStep) : RepeatStep := by
  intro p I hp hI hs ht x hx L hL r hr
  filter_upwards [hJ r hr p I hp hI hs ht x hx L hL, h1 p I hp hI hs ht x hx L hL, h2 p I hp hI hs ht x hx L hL,
    h3 p I hp hI hs ht x hx L hL] with y k0 k1 k2 k3 A hA h hh t htt hb hT
  obtain ⟨c, ε, y', a, b, hO, ha, hab, hbt, hin, hsub⟩ := k0 A hA h hh t ⟨hT.1, htt.2⟩ hb hT.2
  have hO' : OkT p I (mid I x) c ε y' := ⟨hO.pos, hO.small, hO.lt.trans_le (min_le_right _ _), hO.near, hO.ready⟩
  -- a bit longer the path stays in the disc
  obtain ⟨d, hd, hball⟩ := Metric.isOpen_iff.1 ((isOpen_disc c ε).preimage (N17_2Window.continuous_run A)) t
    (hin t ⟨(hab.trans hbt).le, le_rfl⟩)
  set z := min (t + d / 2) ((t + 1) / 2) with hz
  have z1 : t < z := lt_min (by linarith) (by linarith [htt.2])
  have z2 : z < 1 := (min_le_right _ _).trans_lt (by linarith [htt.2])
  have z3 : z ≤ t + d / 2 := min_le_left _ _
  have hin' : ∀ u, a < u → u < z → A.run u ∈ disc c ε := fun u h4 h5 => by
    rcases le_total u t with h6 | h6
    · exact hin u ⟨h4.le, h6⟩
    · refine hball ?_
      rw [mem_ball, Real.dist_eq, abs_of_nonneg (by linarith)]; linarith
  have key : (A.part a z).subarc (I.edgeLine p false c ε y' h) := by
    refine go_through hab (hbt.trans z1).le hsub fun u h4 h5 h6 => ?_
    have h7 : u < 1 := h5.trans z2
    have h8 := hin' u h4 h5
    have h9 : A.run u ∈ I.strip ∪ I.base := hA.2.2.2.1 ⟨u, ⟨(ha.trans h4).le, h7.le⟩, rfl⟩
    have h10 : ∃ b', u < b' ∧ b' < 1 ∧ (A.part a b').subarc (I.edgeLine p false c ε y' h) := by
      rcases h9 with h9 | h9
      · exact k1 A hA h hh c ε y' hO' a u ha h4 h7 h9 h8 h6
      · by_cases hf : Fresh A u
        · exact k2 A hA h hh c ε y' hO' a u ha h4 h7 ⟨h9, hf⟩ h8 h6
        · exact k3 A hA h hh c ε y' hO' a u ha h4 h7 ⟨h9, hf⟩ h8 h6
    obtain ⟨b', m1, -, m2⟩ := h10
    exact ⟨b', m1, m2⟩
  exact ⟨c, ε, y', a, z, hO.pos, hO.small, hO.lt.trans_le (min_le_left _ _), hO.near, .inr ⟨ha, hab.trans hbt, y', rfl⟩,
    by unfold AnnularCut.pathAngle; exact hO.ready, z1, z2, key⟩

end IGBlueprint.Lib.N79_1Fed
