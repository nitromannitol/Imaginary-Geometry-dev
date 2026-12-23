import IGBlueprint.Lib.N68_4FinCns
import IGBlueprint.Lib.N68_4FinHom
import IGBlueprint.Lib.N68_4FinRev

/-!
# Node 68.4: cells of a path in the disc

`Cell q g s l`: in the time `[s, l]` the path `q` fills the closed Jordan domain `g '' closedBall 0 1`, and at no other time it is inside. `loop_free`: a loop does not wind
around a point which is joined to the shore off the loop. `Cell.loop_zero`: a loop in a cell does not wind around a point off the cell. `Cell.move`: the winding with a piece
of path in a cell is zero, if the other path is not inside.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real ComplexConjugate

namespace IGBlueprint.Lib.N68_4Fin

variable {q : ℝ → ℂ} {a b c d : ℝ}

/-- In the time `[s, l]` the path fills a closed Jordan domain; at other times it is not inside. -/
structure Cell (q : ℝ → ℂ) (g : ℂ → ℂ) (s l : ℝ) : Prop where
  gc : ContinuousOn g (closedBall 0 1)
  gi : InjOn g (closedBall 0 1)
  s0 : 0 ≤ s
  l1 : l ≤ 1
  sl : s ≤ l
  cov : q '' Icc s l = g '' closedBall 0 1
  off : ∀ t ∈ Icc (0 : ℝ) 1, t ∉ Icc s l → ∀ z ∈ ball (0 : ℂ) 1, q t ≠ g z

/-! ### Loops -/

/-- A loop does not wind around a point which is joined to the shore off the loop. -/
theorem loop_free (hab : a ≤ b) (hq : ContinuousOn q (Icc a b)) (h1 : ∀ t ∈ Icc a b, ‖q t‖ ≤ 1) (he : q a = q b) {κ : ℝ → ℂ} {θ : ℝ} (hκ : ContinuousOn κ (Icc 0 1))
    (k1 : κ 1 = ea θ) (off : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc a b, κ t ≠ q u) : inc (fun t => q t - κ 0) a b = 0 := by
  have z01 : (0 : ℝ) ≤ 1 := zero_le_one
  have h := box_disj hab z01 hq hκ fun s hs t ht e => off t ht s hs e.symm
  have e1 : inc (fun t => q t - κ 1) a b = 0 := by
    have hθ : ‖ea θ‖ = 1 := ea_norm θ
    have hm : ∀ t ∈ Icc a b, (conj (ea θ) * (q t - κ 1)).re < 0 := fun t ht => by
      have hne : q t ≠ ea θ := fun e => off 1 ⟨z01, le_rfl⟩ t ht (k1.trans e.symm)
      have h2 := re_lt hθ (h1 t ht) hne
      rw [k1, mul_sub, Complex.sub_re]
      have : (conj (ea θ) * ea θ).re = 1 := by rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hθ]; simp
      linarith
    have hc : ContinuousOn (fun t => conj (ea θ) * (q t - κ 1)) (Icc a b) := continuousOn_const.mul (hq.sub continuousOn_const)
    have h3 := inc_slit_neg hab hc hm
    rw [he, sub_self] at h3
    have hne0 : conj (ea θ) ≠ 0 := by rw [Ne, map_eq_zero]; exact norm_ne_zero_iff.1 (by rw [hθ]; norm_num)
    have n1 : Nz (fun t => q t - κ 1) a b := nz_left hq fun t ht e => off 1 ⟨z01, le_rfl⟩ t ht e.symm
    have n2 : Nz (fun _ : ℝ => conj (ea θ)) a b := ⟨continuousOn_const, fun _ _ => hne0⟩
    have h4 := inc_mul n2 n1 hab
    rw [h3] at h4
    have h5 : inc (fun _ : ℝ => conj (ea θ)) a b = 0 := by
      rw [inc_eq (L := fun _ => Complex.log (conj (ea θ))) ⟨continuousOn_const, fun _ _ => Complex.exp_log hne0⟩ hab, sub_self]
    rw [h5, zero_add] at h4; exact h4.symm
  simp only [box, he] at h
  rw [e1] at h
  linear_combination h

/-- A loop in a ball does not wind around a point off the ball. -/
theorem loop_ball (hab : a ≤ b) (hq : ContinuousOn q (Icc a b)) {x w : ℂ} {r : ℝ} (h1 : ∀ t ∈ Icc a b, q t ∈ ball x r) (hw : w ∉ ball x r) (he : q a = q b) :
    inc (fun t => q t - w) a b = 0 := by
  obtain ⟨L, h2, h3⟩ := log_open (E := ℂ) (F := fun z => z - w) isOpen_ball (convex_ball x r) (by fun_prop) fun z hz e => hw (sub_eq_zero.1 e ▸ hz)
  rw [inc_eq (L := fun t => L (q t)) ⟨h2.comp hq h1, fun t ht => h3 _ (h1 t ht)⟩ hab, he, sub_self]

namespace Cell

variable {g : ℂ → ℂ} {s l : ℝ} (B : Cell q g s l)
include B

theorem sub01 : Icc s l ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc B.s0 B.l1

/-- A regular time off the block is off the closed domain. -/
theorem reg_off (hc : Reg q c) (hn : c ∉ Icc s l) : ∀ z ∈ closedBall (0 : ℂ) 1, q c ≠ g z := fun z hz e => by
  obtain ⟨t, ht, e'⟩ := B.cov.superset ⟨z, hz, rfl⟩
  exact hn (hc.2 t (B.sub01 ht) (e'.trans e.symm) ▸ ht)

/-- The path in the coordinate of the cell. -/
theorem lift (hq : ContinuousOn q (Icc 0 1)) : ∃ P : ℝ → ℂ, ContinuousOn P (Icc s l) ∧ (∀ t ∈ Icc s l, P t ∈ closedBall (0 : ℂ) 1 ∧ g (P t) = q t) ∧
    ∀ t ∈ Icc s l, ∀ z ∈ closedBall (0 : ℂ) 1, g z = q t → P t = z := by
  have hK : IsCompact (closedBall (0 : ℂ) 1) := isCompact_closedBall _ _
  have hi : ContinuousOn (Function.invFunOn g (closedBall 0 1)) (g '' closedBall 0 1) := by
    rw [continuousOn_iff_isClosed]
    intro t ht
    refine ⟨g '' (closedBall 0 1 ∩ t), ((hK.inter_right ht).image_of_continuousOn (B.gc.mono inter_subset_left)).isClosed, ?_⟩
    ext p
    constructor
    · rintro ⟨h1, x, hx, rfl⟩
      rw [mem_preimage, B.gi.leftInvOn_invFunOn hx] at h1
      exact ⟨⟨x, ⟨hx, h1⟩, rfl⟩, x, hx, rfl⟩
    · rintro ⟨⟨x, ⟨hx, h1⟩, rfl⟩, h2⟩
      exact ⟨by rw [mem_preimage, B.gi.leftInvOn_invFunOn hx]; exact h1, h2⟩
  have hm : ∀ t ∈ Icc s l, q t ∈ g '' closedBall 0 1 := fun t ht => B.cov.subset ⟨t, ht, rfl⟩
  refine ⟨fun t => Function.invFunOn g (closedBall 0 1) (q t), hi.comp (hq.mono B.sub01) hm, fun t ht => ?_, fun t ht z hz e => ?_⟩
  · exact ⟨Function.invFunOn_mem (hm t ht), Function.invFunOn_eq (hm t ht)⟩
  · show Function.invFunOn g _ (q t) = z
    rw [← e]; exact B.gi.leftInvOn_invFunOn hz

/-- **A loop inside the block does not wind around a point off the block.** -/
theorem loop_zero (hq : ContinuousOn q (Icc 0 1)) {w : ℂ} (hw : ∀ z ∈ closedBall (0 : ℂ) 1, w ≠ g z) (hsa : s ≤ a) (hab : a ≤ b) (hbl : b ≤ l) (he : q a = q b) :
    inc (fun t => q t - w) a b = 0 := by
  have hsub : Icc a b ⊆ Icc s l := Icc_subset_Icc hsa hbl
  obtain ⟨Q, Qc, Q1, Q2⟩ := B.lift hq
  obtain ⟨L, hL, hL'⟩ : ∃ L : ℂ → ℂ, ContinuousOn L (closedBall 0 1) ∧ ∀ z ∈ closedBall (0 : ℂ) 1, Complex.exp (L z) = g z - w := by
    -- retract the plane to the closed disc
    let ρ : ℂ → ℂ := fun z => ((max 1 ‖z‖)⁻¹ : ℝ) • z
    have hρc : Continuous ρ := ((continuous_const.max continuous_norm).inv₀ fun z => (zero_lt_one.trans_le (le_max_left _ _)).ne').smul continuous_id
    have hρm : ∀ z, ρ z ∈ closedBall (0 : ℂ) 1 := fun z => by
      rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg (zero_le_one.trans (le_max_left _ _)), inv_mul_le_one₀ (zero_lt_one.trans_le (le_max_left _ _))]
      exact le_max_right _ _
    have hρe : ∀ z ∈ closedBall (0 : ℂ) 1, ρ z = z := fun z hz => by
      show ((max 1 ‖z‖)⁻¹ : ℝ) • z = z
      rw [max_eq_left (mem_closedBall_zero_iff.1 hz)]; simp
    obtain ⟨L, h1, h2⟩ := log_open (E := ℂ) (F := fun z => g (ρ z) - w) isOpen_univ convex_univ
      ((B.gc.comp_continuous hρc hρm).sub continuous_const).continuousOn fun z _ => sub_ne_zero.2 (hw _ (hρm z)).symm
    exact ⟨L, h1.mono (subset_univ _), fun z hz => by rw [h2 z trivial, hρe z hz]⟩
  have hb := hsub (right_mem_Icc.2 hab)
  have ha := hsub (left_mem_Icc.2 hab)
  rw [inc_eq (L := fun t => L (Q t)) ⟨hL.comp (Qc.mono hsub) fun t ht => (Q1 t (hsub ht)).1, fun t ht => by rw [hL' _ (Q1 t (hsub ht)).1, (Q1 t (hsub ht)).2]⟩ hab,
    Q2 a ha (Q b) (Q1 b hb).1 ((Q1 b hb).2.trans he.symm), sub_self]

/-- **A piece of path in the cell** has no winding with a path which is not inside. -/
theorem move (hq : ContinuousOn q (Icc 0 1)) {P : ℝ → ℂ} (hab : a ≤ b) (hP : ContinuousOn P (Icc a b)) (hcd : c ≤ d) (hc : s ≤ c) (hd : d ≤ l)
    (o : ∀ t ∈ Icc a b, ∀ z ∈ ball (0 : ℂ) 1, P t ≠ g z) (oa : ∀ z ∈ closedBall (0 : ℂ) 1, P a ≠ g z) (ob : ∀ z ∈ closedBall (0 : ℂ) 1, P b ≠ g z)
    (ic : q c ∈ g '' ball 0 1) (id : q d ∈ g '' ball 0 1) : box P a b q c d = 0 := by
  obtain ⟨Q, Qc, Q1, Q2⟩ := B.lift hq
  have hsub : Icc c d ⊆ Icc s l := Icc_subset_Icc hc hd
  have mc := hsub (left_mem_Icc.2 hcd)
  have md := hsub (right_mem_Icc.2 hcd)
  obtain ⟨zc, zc1, zc2⟩ := ic
  obtain ⟨zd, zd1, zd2⟩ := id
  have ec : Q c = zc := Q2 c mc zc (ball_subset_closedBall zc1) zc2
  have ed : Q d = zd := Q2 d md zd (ball_subset_closedBall zd1) zd2
  -- the segment between the ends, in the clock of the piece
  let σ : ℝ → ℝ := fun t => (t - c) / (d - c)
  have hσ : ∀ t ∈ Icc c d, σ t ∈ Icc (0 : ℝ) 1 := fun t ht =>
    ⟨div_nonneg (sub_nonneg.2 ht.1) (sub_nonneg.2 hcd), div_le_one_of_le₀ (by linarith [ht.2]) (sub_nonneg.2 hcd)⟩
  let E : ℝ → ℂ := fun t => zc + (σ t : ℂ) * (zd - zc)
  have hEc : Continuous E := by show Continuous fun t : ℝ => zc + (((t - c) / (d - c) : ℝ) : ℂ) * (zd - zc); fun_prop
  have hE : ∀ t ∈ Icc c d, E t ∈ ball (0 : ℂ) 1 := fun t ht => by
    have h1 := (convex_ball (0 : ℂ) 1) zc1 zd1 (sub_nonneg.2 (hσ t ht).2) (hσ t ht).1 (by ring)
    have e : (1 - σ t) • zc + σ t • zd = E t := by
      show _ = zc + (σ t : ℂ) * (zd - zc)
      rw [Complex.real_smul, Complex.real_smul]; push_cast; ring
    rwa [e] at h1
  have hEc0 : E c = zc := by show zc + ((((c - c) / (d - c) : ℝ)) : ℂ) * _ = _; rw [sub_self, zero_div]; simp
  have hEd : E d = zd := by
    show zc + ((((d - c) / (d - c) : ℝ)) : ℂ) * _ = _
    rcases hcd.eq_or_lt with h | h
    · have : zc = zd := by rw [← ec, ← ed, h]
      rw [this]; simp
    · rw [div_self (sub_pos.2 h).ne']; simp
  let G : ℝ → ℝ → ℂ := fun r t => (1 - r : ℝ) • Q t + r • E t
  have hG : ∀ r ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc c d, G r t ∈ closedBall (0 : ℂ) 1 := fun r hr t ht =>
    (convex_closedBall (0 : ℂ) 1) (Q1 t (hsub ht)).1 (ball_subset_closedBall (hE t ht)) (sub_nonneg.2 hr.2) hr.1 (by ring)
  have hGc : ContinuousOn (fun p : ℝ × ℝ => g (G p.1 p.2)) (Icc 0 1 ×ˢ Icc c d) := by
    refine B.gc.comp (ContinuousOn.add ?_ ?_) fun p hp => hG p.1 hp.1 p.2 hp.2
    · exact (continuousOn_const.sub continuousOn_fst).smul ((Qc.mono hsub).comp continuousOn_snd fun p hp => hp.2)
    · exact continuousOn_fst.smul (hEc.comp_continuousOn continuousOn_snd)
  have h0 : ∀ r, G r c = zc := fun r => by show (1 - r : ℝ) • Q c + r • E c = zc; rw [ec, hEc0, ← add_smul]; simp
  have h1 : ∀ r, G r d = zd := fun r => by show (1 - r : ℝ) • Q d + r • E d = zd; rw [ed, hEd, ← add_smul]; simp
  have h := box_hom (F := fun _ => P) (G := fun r t => g (G r t)) hab hcd (hP.comp continuousOn_snd fun p hp => hp.2) hGc
    (fun r hr t ht => oa _ (hG r hr t ht)) (fun r hr t ht => ob _ (hG r hr t ht))
    (fun r _ t ht => by show P t ≠ g (G r c); rw [h0]; exact o t ht _ zc1) (fun r _ t ht => by show P t ≠ g (G r d); rw [h1]; exact o t ht _ zd1)
  have e1 : box P a b (fun t => g (G 1 t)) c d = 0 := by
    refine box_disj hab hcd hP ?_ fun t ht u hu => ?_
    · exact hGc.comp (f := fun t => ((1 : ℝ), t)) (by fun_prop) fun t ht => ⟨⟨zero_le_one, le_rfl⟩, ht⟩
    · have : G 1 u = E u := by show (1 - 1 : ℝ) • Q u + (1 : ℝ) • E u = E u; simp
      rw [this]; exact o t ht _ (hE u hu)
  rw [e1] at h
  rw [← h]
  have g1 : Gd P a b q c d := by
    have m : ∀ t ∈ Icc c d, ∃ z ∈ closedBall (0 : ℂ) 1, g z = q t := fun t ht => ⟨_, (Q1 t (hsub ht)).1, (Q1 t (hsub ht)).2⟩
    refine ⟨hab, hcd, hP, hq.mono (hsub.trans B.sub01), fun t ht e => ?_, fun t ht e => ?_, fun t ht e => ?_, fun t ht e => ?_⟩
    · obtain ⟨z, h1, h2⟩ := m t ht; exact oa z h1 (e.trans h2.symm)
    · obtain ⟨z, h1, h2⟩ := m t ht; exact ob z h1 (e.trans h2.symm)
    · exact o t ht zc zc1 (e.trans zc2.symm)
    · exact o t ht zd zd1 (e.trans zd2.symm)
  refine ((gd_congr g1 (P' := P) (Q' := fun t => g (G 0 t)) (fun _ _ => rfl) fun t ht => ?_).2).symm
  have : G 0 t = Q t := by show (1 - 0 : ℝ) • Q t + (0 : ℝ) • E t = Q t; simp
  show g (G 0 t) = q t
  rw [this, (Q1 t (hsub ht)).2]

end Cell
end IGBlueprint.Lib.N68_4Fin
