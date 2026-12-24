import IGBlueprint.Lib.N68_4FinSep
import IGBlueprint.Lib.N68_4FinCnf

/-!
# Node 68.4: from one block to the next

`Zer q S g s l`: the past of `b` does not wind around the future of `c` for all times `b` close to `s` and `c` close to `l` which are in `S` and in the domain `g '' ball 0 1`.
`Blk.carry`: with this, a pair of times of the block has no winding if there is none inside the block near its ends. `zer_all`: the whole time interval.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real ComplexConjugate

namespace IGBlueprint.Lib.N68_4Fin

variable {q Q : ℝ → ℂ} {g : ℂ → ℂ} {s l a b c d : ℝ} {S : Set ℝ}

/-- No winding near the two ends of a block. -/
def Zer (q : ℝ → ℂ) (S : Set ℝ) (g : ℂ → ℂ) (s l : ℝ) : Prop := ∃ b₀ > s, ∃ c₀ < l, ∀ b ∈ Ioo s b₀, ∀ c ∈ Ioo c₀ l, b ∈ S → c ∈ S →
  q b ∈ g '' ball 0 1 → q c ∈ g '' ball 0 1 → b < c → box (qx q) (-1) b (qx q) c 2 = 0

/-- **From the ends of a block to a pair of times in it.** -/
theorem Blk.carry (B : Blk q g Q s l) (hg : DifferentiableOn ℂ g (ball 0 1)) (hne : Q s ≠ Q l) (rS : ∀ t ∈ S, Reg q t)
    (dS : Ioo s l ⊆ closure (S ∩ {t | q t ∈ g '' ball 0 1})) (hZ : Zer q S g s l) (hb : b ∈ S) (hc : c ∈ S) (qb : q b ∈ g '' ball 0 1) (qc : q c ∈ g '' ball 0 1)
    (bI : b ∈ Ioo s l) (cI : c ∈ Ioo s l) (hbc : b < c)
    (h : ∃ a₀ > s, ∃ d₀ < l, ∀ a ∈ Ioo s a₀, ∀ d ∈ Ioo d₀ l, a ≤ b → c ≤ d → Gd Q a b Q c d → box Q a b Q c d = 0) :
    box (qx q) (-1) b (qx q) c 2 = 0 := by
  have inn : ∀ {t}, t ∈ Icc s l → q t ∈ g '' ball 0 1 → ‖Q t‖ < 1 := fun {t} ht h => by
    rw [B.lift t ht] at h
    exact mem_ball_zero_iff.1 (B.sep _ (mem_closedBall_zero_iff.2 (B.Q1 t ht)) h)
  have pick : ∀ x y : ℝ, s ≤ x → x < y → y ≤ l → ∃ t ∈ S, q t ∈ g '' ball 0 1 ∧ t ∈ Ioo x y := fun x y hx hxy hy => by
    obtain ⟨m, hm⟩ := exists_between hxy
    obtain ⟨t, h1, h2⟩ := mem_closure_iff.1 (dS ⟨hx.trans_lt hm.1, hm.2.trans_le hy⟩) (Ioo x y) isOpen_Ioo hm
    exact ⟨t, h2.1, h2.2, h1⟩
  have Qb := inn ⟨bI.1.le, bI.2.le⟩ qb
  have Qc := inn ⟨cI.1.le, cI.2.le⟩ qc
  obtain ⟨m, hm, h1⟩ := B.first' hne cI Qc
  obtain ⟨m', hm', h2⟩ := B.last' hne bI Qb
  obtain ⟨b₀, hb₀, c₀, hc₀, h3⟩ := hZ
  obtain ⟨a₀, ha₀, d₀, hd₀, h4⟩ := h
  obtain ⟨a, aS, qa, ha⟩ := pick s (min (min m b₀) (min a₀ b)) le_rfl (lt_min (lt_min hm hb₀) (lt_min ha₀ bI.1)) ((min_le_right _ _).trans ((min_le_right _ _).trans bI.2.le))
  obtain ⟨d, dS', qd, hd⟩ := pick (max (max m' c₀) (max d₀ c)) l (cI.1.le.trans ((le_max_right _ _).trans (le_max_right _ _))) (max_lt (max_lt hm' hc₀) (max_lt hd₀ cI.2)) le_rfl
  have a1 := ha.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have a2 := ha.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have a3 := ha.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have a4 := ha.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have d1 := ((le_max_left _ _).trans (le_max_left _ _)).trans_lt hd.1
  have d2 := ((le_max_right _ _).trans (le_max_left _ _)).trans_lt hd.1
  have d3 := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hd.1
  have d4 := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hd.1
  have aI : a ∈ Ioo s l := ⟨ha.1, a4.trans bI.2⟩
  have dI : d ∈ Ioo s l := ⟨cI.1.trans d4, hd.2⟩
  have Qa := inn ⟨aI.1.le, aI.2.le⟩ qa
  have Qd := inn ⟨dI.1.le, dI.2.le⟩ qd
  have g1 := B.pth.gd (rS b hb) (rS c hc) hbc
  have g2 := B.pth.gd (rS a aS) (rS c hc) (a4.trans hbc)
  have g3 := B.pth.gd (rS b hb) (rS d dS') (hbc.trans d4)
  have g4 := B.pth.gd (rS a aS) (rS d dS') (a4.trans (hbc.trans d4))
  have m1 : -1 ≤ a := by linarith [B.s0, ha.1]
  have d5 : d ≤ 2 := by linarith [B.l1, hd.2]
  have e1 := box_left g1 m1 a4.le
  have e2 := box_right g2 d4.le d5
  have g5 : Gd (qx q) a b (qx q) c 2 := ⟨a4.le, g1.hcd, g1.cP.mono (Icc_subset_Icc m1 le_rfl), g1.cQ, g2.p1, g1.p1, fun t ht => g1.q0 t ⟨m1.trans ht.1, ht.2⟩,
    fun t ht => g1.q1 t ⟨m1.trans ht.1, ht.2⟩⟩
  have e3 := box_right g5 d4.le d5
  have g6 : Gd (qx q) a b (qx q) c d := ⟨a4.le, d4.le, g5.cP, g5.cQ.mono (Icc_subset_Icc le_rfl d5), fun t ht => g5.p0 t ⟨ht.1, ht.2.trans d5⟩,
    fun t ht => g5.p1 t ⟨ht.1, ht.2.trans d5⟩, g5.q0, fun t ht => g3.q0 t ⟨m1.trans ht.1, ht.2⟩⟩
  have z1 := h1 a ⟨ha.1, a1⟩ Qa d ⟨d4.le, hd.2⟩ Qd
  have z2 := h2 d ⟨d1, hd.2⟩ Qd a ⟨ha.1, a4.le⟩ Qa
  have z3 := h3 a ⟨ha.1, a2⟩ d ⟨d2, hd.2⟩ aS dS' qa qd (a4.trans (hbc.trans d4))
  -- the piece inside the block
  have s1 : Icc a b ⊆ Icc s l := Icc_subset_Icc ha.1.le bI.2.le
  have s2 : Icc c d ⊆ Icc s l := Icc_subset_Icc cI.1.le hd.2.le
  have eq : ∀ t ∈ Icc s l, g (Q t) = qx q t := fun t ht => by rw [qx_mid (B.sub01 ht)]; exact (B.lift t ht).symm
  obtain ⟨g7, k7⟩ := gd_congr g6 (P' := g ∘ Q) (Q' := g ∘ Q) (fun t ht => eq t (s1 ht)) fun t ht => eq t (s2 ht)
  obtain ⟨g8, k8⟩ := box_conf hg B.inj B.gc (B.Qc.mono s1) (B.Qc.mono s2) (fun t ht => mem_closedBall_zero_iff.2 (B.Q1 t (s1 ht)))
    (fun t ht => mem_closedBall_zero_iff.2 (B.Q1 t (s2 ht))) g7
  have z4 := h4 a ⟨ha.1, a3⟩ d ⟨d3, hd.2⟩ a4.le d4.le g8
  rw [e1, e2, e3, z1, z2, z3, ← k7, k8, z4]; ring

/-- **The whole path** has no winding near its two ends. -/
theorem zer_all (h : Pth q) : Zer q S g 0 1 := by
  have c1 : Continuous fun t => (qx q t).re := Complex.continuous_re.comp h.qx_cont
  have n0 : ∀ᶠ t in 𝓝 (0 : ℝ), (qx q t).re < 0 := c1.continuousAt.eventually (gt_mem_nhds (by
    show (qx q 0).re < 0; rw [h.low le_rfl, ea_pi]; simp))
  have n1 : ∀ᶠ t in 𝓝 (1 : ℝ), 0 < (qx q t).re := c1.continuousAt.eventually (lt_mem_nhds (by
    show 0 < (qx q 1).re; rw [h.high le_rfl, ea_zero]; simp))
  obtain ⟨ε, hε, h1⟩ := Metric.eventually_nhds_iff.1 n0
  obtain ⟨ε', hε', h2⟩ := Metric.eventually_nhds_iff.1 n1
  refine ⟨ε, hε, 1 - ε', by linarith, fun b hb c hc _ _ _ _ hbc => box_disj (by linarith [hb.1]) (by linarith [hc.2]) h.qx_cont.continuousOn h.qx_cont.continuousOn fun x hx t ht e => ?_⟩
  have k1 : (qx q x).re < 0 := by
    rcases le_total x 0 with hx0 | hx0
    · rw [h.low hx0, ea_pi]; simp; linarith
    · exact h1 (by rw [Real.dist_eq, sub_zero, abs_of_nonneg hx0]; linarith [hx.2, hb.2])
  have k2 : 0 < (qx q t).re := by
    rcases le_total 1 t with ht0 | ht0
    · rw [h.high ht0, ea_zero]; simp; linarith
    · exact h2 (by rw [Real.dist_eq, abs_of_nonpos (by linarith)]; linarith [ht.1, hc.1])
  rw [e] at k1; linarith

end IGBlueprint.Lib.N68_4Fin
