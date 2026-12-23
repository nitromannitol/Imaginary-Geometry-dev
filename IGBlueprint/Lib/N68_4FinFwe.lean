import IGBlueprint.Lib.N68_4FinFwd

/-!
# Node 68.4: the two directions of the filling

`q` is the path in the closed disc, `S` the set of the visiting times of the seeds. `Fw q S s l`: each seed time `c` has a block `[s c, l c]`, the time interval of its fused
cell. Before the block the seed is joined to the shore off the past (`free`); the past winds around the seed when the block begins (`turn`); at the beginning the path
touches points of the past which it does not visit after `c` (`tch`); the ends of the shore are in the order of the tour (`ord`). `Twd`: this holds in both directions.

`far0`: no winding if the reversed block of `b` is over before the block of `c` begins. `moveC`, `moveB`: the winding does not change if a seed moves in its cell.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real ComplexConjugate

namespace IGBlueprint.Lib.N68_4Fin

variable {q : ℝ → ℂ} {S S' : Set ℝ} {s l s' l' : ℝ → ℝ} {a b c d : ℝ}

/-- The winding of the past of `b` around the future of `c`. -/
def Mq (q : ℝ → ℂ) (b c : ℝ) : ℂ := box (qx q) (-1) b (qx q) c 2

/-- What the filling gives in one direction. -/
structure Fw (q : ℝ → ℂ) (S : Set ℝ) (s l : ℝ → ℝ) : Prop where
  pth : Pth q
  onto : ∀ w : ℂ, ‖w‖ ≤ 1 → ∃ u ∈ Icc (0 : ℝ) 1, q u = w
  reg : ∀ t ∈ S, Reg q t
  dns : Icc (0 : ℝ) 1 ⊆ closure S
  ord : ∀ r θ₁ θ₂ : ℝ, r ∈ Icc (0 : ℝ) 1 → θ₁ ∈ Ioo 0 (2 * π) → θ₂ ∈ Ioo 0 (2 * π) → (∀ t ∈ Icc r 1, q t ≠ ea θ₁) → (∀ t ∈ Icc 0 r, q t ≠ ea θ₂) → Unl θ₁ θ₂
  mem : ∀ c ∈ S, s c < c ∧ c < l c
  dis : ∀ c ∈ S, ∀ d ∈ S, (s c = s d ∧ l c = l d) ∨ l c < s d ∨ l d < s c
  cell : ∀ c ∈ S, ∃ g, Cell q g (s c) (l c) ∧ ∀ d ∈ S, s c < d → d < l c → q d ∈ g '' ball 0 1
  root : ∀ c ∈ S, q (l c) = q (s c) ∧ ‖q (s c)‖ < 1
  con : ∀ c ∈ S, ∀ b₁ ∈ S, ∀ c₁ ∈ S, ∀ b₂ ∈ S, ∀ c₂ ∈ S, s c < b₁ → b₁ < c₁ → c₁ < l c → s c < b₂ → b₂ < c₂ → c₂ < l c → Mq q b₁ c₁ = Mq q b₂ c₂
  free : ∀ c ∈ S, ∀ r ∈ Ico 0 (s c), ∃ κ : ℝ → ℂ, ∃ θ ∈ Ioo 0 (2 * π), ContinuousOn κ (Icc 0 1) ∧ (∀ t ∈ Icc (0 : ℝ) 1, ‖κ t‖ ≤ 1) ∧ κ 0 = q c ∧ κ 1 = ea θ ∧
    ∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc 0 r, κ t ≠ q u
  turn : ∀ c ∈ S, ∃ t₀ ∈ Ico 0 (s c), q t₀ = q (s c) ∧ inc (fun t => q t - q c) t₀ (s c) ≠ 0
  tch : ∀ c ∈ S, ∀ ε > 0, ∃ p ∈ Ioo (s c - ε) (s c), ∃ p' ∈ Ioo (s c) (s c + ε), 0 ≤ p ∧ q p = q p' ∧ ∀ t ∈ Icc c 1, q p ≠ q t

/-! ### The reversed path -/

/-- The reversed path, turned such that it starts at `-1`. -/
def rv (q : ℝ → ℂ) (t : ℝ) : ℂ := -q (1 - t)

theorem rv_rv : rv (rv q) = q := by funext t; unfold rv; rw [neg_neg, sub_sub_cancel]

theorem qx_rv (t : ℝ) : qx (rv q) t = -qx q (1 - t) := by
  unfold qx rv
  rcases lt_trichotomy t 0 with h | h | h
  · rw [ite_eq_left h.le, ite_eq_right (by linarith), ite_eq_right (by linarith), sub_zero]; ring
  · subst h; norm_num
  · rcases lt_trichotomy t 1 with h' | h' | h'
    · rw [ite_eq_right h.not_ge, ite_eq_left h'.le, ite_eq_right (by linarith), ite_eq_left (by linarith)]
    · subst h'; norm_num
    · rw [ite_eq_right h.not_ge, ite_eq_right h'.not_ge, ite_eq_left (by linarith), sub_self, sub_sub_cancel]; ring

theorem mq_rv (h : Pth q) (hb : Reg q b) (hc : Reg q c) (hbc : b < c) : Mq (rv q) (1 - c) (1 - b) = -Mq q b c := by
  have g := h.gd hb hc hbc
  have e1 := box_turn (e := 1) g.swap
  have e2 : (fun s => -qx q (1 - s)) = qx (rv q) := funext fun s => (qx_rv s).symm
  rw [e2, show (1 : ℝ) - 2 = -1 by norm_num, show (1 : ℝ) - -1 = 2 by norm_num] at e1
  unfold Mq
  rw [e1, box_swap g]

theorem Cell.rev {g : ℂ → ℂ} {x y : ℝ} (B : Cell (rv q) g x y) : Cell q (fun z => -g z) (1 - y) (1 - x) where
  gc := B.gc.neg
  gi := fun z hz w hw e => B.gi hz hw (neg_injective e)
  s0 := by linarith [B.l1]
  l1 := by linarith [B.s0]
  sl := by linarith [B.sl]
  cov := by
    ext p
    constructor
    · rintro ⟨t, ht, rfl⟩
      obtain ⟨z, hz, e⟩ := B.cov.subset ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, rfl⟩
      exact ⟨z, hz, by show -g z = _; rw [e]; unfold rv; rw [neg_neg, sub_sub_cancel]⟩
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨t, ht, e⟩ := B.cov.superset ⟨z, hz, rfl⟩
      exact ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, by show _ = -g z; rw [← e]; unfold rv; rw [neg_neg]⟩
  off := fun t ht hn z hz e => B.off (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩ (fun h => hn ⟨by linarith [h.2], by linarith [h.1]⟩) z hz (by
    unfold rv; rw [sub_sub_cancel, e, neg_neg])

/-- Both directions. -/
structure Twd (q : ℝ → ℂ) (S : Set ℝ) (s l : ℝ → ℝ) (S' : Set ℝ) (s' l' : ℝ → ℝ) : Prop where
  X : Fw q S s l
  Y : Fw (rv q) S' s' l'
  hS : ∀ t, t ∈ S' ↔ 1 - t ∈ S

theorem Twd.symm (T : Twd q S s l S' s' l') : Twd (rv q) S' s' l' S s l :=
  ⟨T.Y, by rw [rv_rv]; exact T.X, fun t => by rw [T.hS, sub_sub_cancel]⟩

namespace Fw

variable (X : Fw q S s l)
include X

theorem s0 (hc : c ∈ S) : 0 < s c := by
  obtain ⟨g, B, -⟩ := X.cell c hc
  refine B.s0.lt_of_ne fun e => ?_
  have h := (X.root c hc).2
  rw [← e, X.pth.zero] at h; simp at h

theorem l1 (hc : c ∈ S) : l c < 1 := by
  obtain ⟨g, B, -⟩ := X.cell c hc
  refine B.l1.lt_of_ne fun e => ?_
  have h := (X.root c hc).2
  rw [← (X.root c hc).1, e, X.pth.one] at h; simp at h

theorem pick {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) (hy : y ≤ 1) : ∃ t ∈ S, t ∈ Ioo x y := by
  obtain ⟨m, hm⟩ := exists_between hxy
  obtain ⟨t, h1, h2⟩ := mem_closure_iff.1 (X.dns ⟨hx.trans hm.1.le, hm.2.le.trans hy⟩) (Ioo x y) isOpen_Ioo hm
  exact ⟨t, h2, h1⟩

/-- A seed in the block of `c` has the same block. -/
theorem same (hc : c ∈ S) (hd : d ∈ S) (h1 : s c < d) (h2 : d < l c) : s d = s c ∧ l d = l c := by
  rcases X.dis c hc d hd with h | h | h
  · exact ⟨h.1.symm, h.2.symm⟩
  · linarith [(X.mem d hd).1]
  · linarith [(X.mem d hd).2]

theorem ne_ends (hc : c ∈ S) (hd : d ∈ S) : d ≠ s c ∧ d ≠ l c := by
  have h1 := (X.mem c hc)
  obtain ⟨g, B, -⟩ := X.cell c hc
  have hs : s c ∈ Icc (0 : ℝ) 1 := B.sub01 ⟨le_rfl, B.sl⟩
  have hl : l c ∈ Icc (0 : ℝ) 1 := B.sub01 ⟨B.sl, le_rfl⟩
  refine ⟨fun e => ?_, fun e => ?_⟩
  · have := (X.reg d hd).2 (l c) hl (by rw [e]; exact (X.root c hc).1)
    linarith
  · have := (X.reg d hd).2 (s c) hs (by rw [e]; exact (X.root c hc).1.symm)
    linarith

/-- **A seed moves in its cell**, if the other one is before the block. -/
theorem moveC (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S) (hbs : b < s c) (hd1 : s c < d) (hd2 : d < l c) : Mq q b c = Mq q b d := by
  wlog hcd : c ≤ d generalizing c d
  · obtain ⟨e1, e2⟩ := X.same hc hd hd1 hd2
    exact (this hd hc (e1 ▸ hbs) (e1 ▸ (X.mem c hc).1) (e2 ▸ (X.mem c hc).2) (le_of_not_ge hcd)).symm
  obtain ⟨g, B, hg⟩ := X.cell c hc
  have hm := X.mem c hc
  have hbc : b < c := hbs.trans hm.1
  have G := X.pth.gd (X.reg b hb) (X.reg c hc) hbc
  have hd1' := (X.l1 hc).trans_le (by norm_num : (1 : ℝ) ≤ 2)
  have hb0 := (X.reg b hb).1.1
  have key : box (qx q) (-1) b q c d = 0 := by
    have n1 : ∀ z ∈ closedBall (0 : ℂ) 1, ‖g z‖ ≤ 1 := fun z hz => by
      obtain ⟨t, ht, e⟩ := B.cov.superset ⟨z, hz, rfl⟩
      rw [← e]; exact X.pth.disc t (B.sub01 ht)
    have far : ∀ t < (0 : ℝ), ∀ z ∈ closedBall (0 : ℂ) 1, qx q t ≠ g z := fun t ht z hz e => by
      have h1 := X.pth.norm_low ht
      rw [e] at h1; exact absurd (n1 z hz) h1.not_ge
    refine B.move X.pth.cont (by linarith) X.pth.qx_cont.continuousOn hcd hm.1.le hd2.le (fun t ht z hz => ?_) (far _ (by norm_num)) (fun z hz => ?_)
      (hg c hc hm.1 hm.2) (hg d hd hd1 hd2)
    · rcases lt_or_ge t 0 with h | h
      · exact far t h z (ball_subset_closedBall hz)
      · have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨h, ht.2.trans (X.reg b hb).1.2⟩
        rw [qx_mid ht']
        exact B.off t ht' (fun h' => by linarith [h'.1, ht.2]) z hz
    · rw [qx_mid (X.reg b hb).1]
      exact B.reg_off (X.reg b hb) (fun h' => by linarith [h'.1]) z hz
  have h1 := box_right G hcd (hd2.le.trans hd1'.le)
  have G' : Gd (qx q) (-1) b (qx q) c d := by
    have g2 := X.pth.gd (X.reg b hb) (X.reg d hd) (hbc.trans_le hcd)
    exact ⟨G.hab, hcd, G.cP, X.pth.qx_cont.continuousOn, fun t ht => G.p0 t ⟨ht.1, ht.2.trans (hd2.le.trans hd1'.le)⟩,
      fun t ht => G.p1 t ⟨ht.1, ht.2.trans (hd2.le.trans hd1'.le)⟩, G.q0, g2.q0⟩
  have h2 := (gd_congr G' (P' := qx q) (Q' := q) (fun _ _ => rfl) fun t ht =>
    (qx_mid ⟨(X.reg c hc).1.1.trans ht.1, ht.2.trans (X.reg d hd).1.2⟩).symm).2
  rw [key] at h2
  unfold Mq
  rw [h1, ← h2, zero_add]

end Fw

namespace Twd

variable (T : Twd q S s l S' s' l')
include T

theorem mS (hb : b ∈ S) : 1 - b ∈ S' := (T.hS _).2 (by rwa [sub_sub_cancel])

theorem mq (hb : b ∈ S) (hc : c ∈ S) (hbc : b < c) : Mq (rv q) (1 - c) (1 - b) = -Mq q b c := mq_rv T.X.pth (T.X.reg b hb) (T.X.reg c hc) hbc

/-- The same for the first seed, in its reversed cell. -/
theorem moveB (hb : b ∈ S) (hd : d ∈ S) (hc : c ∈ S) (h : 1 - s' (1 - b) < c) (hd1 : 1 - l' (1 - b) < d) (hd2 : d < 1 - s' (1 - b)) : Mq q b c = Mq q d c := by
  have h1 := T.Y.moveC (T.mS hc) (T.mS hb) (T.mS hd) (by linarith) (by linarith) (by linarith)
  have h2 := (T.Y.mem _ (T.mS hb)).1
  rw [T.mq hb hc (by linarith), T.mq hd hc (by linarith)] at h1
  exact neg_injective h1

/-- **No winding if the reversed block of `b` is over before the block of `c` begins.** -/
theorem far0 (hb : b ∈ S) (hc : c ∈ S) (h : 1 - s' (1 - b) < s c) : Mq q b c = 0 := by
  have hb' := T.mS hb
  have h1 := T.Y.mem _ hb'
  have h2 := T.X.mem c hc
  have h3 := T.Y.s0 hb'
  have h4 := T.X.s0 hc
  have rb := (T.X.reg b hb).1
  have rc := (T.X.reg c hc).1
  obtain ⟨r, r1, r2⟩ := exists_between h
  have hr : r ∈ Icc (0 : ℝ) 1 := ⟨by linarith [rb.1], by linarith [rc.2]⟩
  obtain ⟨κ₂, θ₂, hθ₂, k1, k2, k3, k4, k5⟩ := T.X.free c hc r ⟨hr.1, r2⟩
  obtain ⟨κ, θ, hθ, m1, m2, m3, m4, m5⟩ := T.Y.free (1 - b) hb' (1 - r) ⟨by linarith [hr.2], by linarith⟩
  have m5' : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc r 1, -κ t ≠ q u := fun t ht u hu e => m5 t ht (1 - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩ (by
    unfold rv; rw [sub_sub_cancel, ← e, neg_neg])
  have hpi := Real.pi_pos
  -- the end of the first path on the other shore
  obtain ⟨θ₁, hθ₁, e1⟩ : ∃ θ₁ ∈ Ioo 0 (2 * π), -κ 1 = ea θ₁ := by
    have ex : ∀ x, ea (x + π) = -ea x := fun x => by unfold ea; push_cast; rw [add_mul, Complex.exp_add, Complex.exp_pi_mul_I]; ring
    have h0 : θ ≠ π := fun e => m5' 1 ⟨zero_le_one, le_rfl⟩ 1 ⟨hr.2, le_rfl⟩ (by rw [m4, e, ea_pi, neg_neg, T.X.pth.one])
    rcases lt_or_gt_of_ne h0 with h | h
    · exact ⟨θ + π, ⟨by linarith [hθ.1], by linarith⟩, by rw [m4, ex]⟩
    · refine ⟨θ - π, ⟨by linarith, by linarith [hθ.2]⟩, ?_⟩
      have := ex (θ - π)
      rw [sub_add_cancel] at this; rw [m4, this, neg_neg]
  have hord := T.X.ord r θ₁ θ₂ hr hθ₁ hθ₂ (fun t ht e => m5' 1 ⟨zero_le_one, le_rfl⟩ t ht (e1.trans e.symm)) fun t ht e => k5 1 ⟨zero_le_one, le_rfl⟩ t ht (k4.trans e.symm)
  refine collar T.X.pth rb rc (κ₁ := fun t => -κ t) m1.neg k1 (fun t ht => by rw [norm_neg]; exact m2 t ht) k2 ?_ k3 e1 k4 hθ₁ hθ₂ hord
    (fun t ht u hu => m5' t ht u ⟨by linarith [hu.1], hu.2⟩) (fun t ht u hu => k5 t ht u ⟨hu.1, by linarith [hu.2]⟩) fun t ht u hu e => ?_
  · show -κ 0 = q b
    rw [m3]; unfold rv; rw [neg_neg, sub_sub_cancel]
  · obtain ⟨x, hx, ex⟩ := T.X.onto (κ₂ u) (k2 u hu)
    rcases le_total x r with h' | h'
    · exact k5 u hu x ⟨hx.1, h'⟩ ex.symm
    · exact m5' t ht x ⟨h', hx.2⟩ (e.trans ex.symm)

end Twd
end IGBlueprint.Lib.N68_4Fin
