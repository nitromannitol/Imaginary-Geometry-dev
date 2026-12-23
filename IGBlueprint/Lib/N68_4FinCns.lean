import IGBlueprint.Lib.N68_4FinReg
import IGBlueprint.Lib.N68_4FinRec

/-!
# Node 68.4: one block, deterministic

`Blk q g Q s l`: in the time interval `[s, l]` the path `q` is `g ∘ Q`, where `g` is a conformal map of the disc onto a domain, continuous on the closed disc, and `q` is not
in this domain at the other times. `Q` starts and ends on the circle and is not at these points in between.
`Blk.first`: the past before a time close to `s` does not wind around a piece of the block. `Blk.last`: the same for the future after a time close to `l`.
So the winding of the past of `b` around the future of `c` changes inside a block only by windings inside the block (`Blk.move_right`, `Blk.move_left`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real ComplexConjugate

namespace IGBlueprint.Lib.N68_4Fin

variable {P q g Q γ δ : ℝ → ℂ} {a b c d s l : ℝ}

/-- Two paths with the same ends in a convex set on which a continuous function has no zero. -/
theorem inc_hom {K : Set ℂ} (hK : Convex ℝ K) {F : ℂ → ℂ} (hF : ContinuousOn F K) (h0 : ∀ z ∈ K, F z ≠ 0) (hab : a ≤ b) (hγ : ContinuousOn γ (Icc a b))
    (hδ : ContinuousOn δ (Icc a b)) (mγ : MapsTo γ (Icc a b) K) (mδ : MapsTo δ (Icc a b) K) (ea : γ a = δ a) (eb : γ b = δ b) :
    inc (fun t => F (γ t)) a b = inc (fun t => F (δ t)) a b := by
  have ha := left_mem_Icc.2 hab
  have hb := right_mem_Icc.2 hab
  let H : ℝ × ℝ → ℂ := fun p => (1 - cl 0 1 p.1) • γ (cl a b p.2) + cl 0 1 p.1 • δ (cl a b p.2)
  have hH : Continuous H := by
    have h1 := (comp_cl hab hγ).comp (continuous_snd (X := ℝ) (Y := ℝ))
    have h2 := (comp_cl hab hδ).comp (continuous_snd (X := ℝ) (Y := ℝ))
    have h3 : Continuous fun p : ℝ × ℝ => cl 0 1 p.1 := cl_cont.comp continuous_fst
    exact ((continuous_const.sub h3).smul h1).add (h3.smul h2)
  have mH : ∀ p, H p ∈ K := fun p => by
    have h1 := cl_mem zero_le_one p.1
    exact hK (mγ (cl_mem hab _)) (mδ (cl_mem hab _)) (sub_nonneg.2 h1.2) h1.1 (by ring)
  obtain ⟨L, h1, h2⟩ := log_open (E := ℝ × ℝ) (F := fun p => F (H p)) isOpen_univ convex_univ (hF.comp_continuous hH mH).continuousOn fun p _ => h0 _ (mH p)
  have h1' : Continuous L := continuousOn_univ.1 h1
  have v0 : ∀ t ∈ Icc a b, H (0, t) = γ t := fun t ht => by simp [H, cl_of ht, cl_of (show (0 : ℝ) ∈ Icc (0 : ℝ) 1 from ⟨le_rfl, zero_le_one⟩)]
  have v1 : ∀ t ∈ Icc a b, H (1, t) = δ t := fun t ht => by simp [H, cl_of ht, cl_of (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 from ⟨zero_le_one, le_rfl⟩)]
  have k1 : IsLog (fun t => F (γ t)) (fun t => L (0, t)) a b := ⟨(h1'.comp (by fun_prop)).continuousOn, fun t ht => by rw [h2 _ trivial]; simp only [v0 t ht]⟩
  have k2 : IsLog (fun t => F (δ t)) (fun t => L (1, t)) a b := ⟨(h1'.comp (by fun_prop)).continuousOn, fun t ht => by rw [h2 _ trivial]; simp only [v1 t ht]⟩
  rw [inc_eq k1 hab, inc_eq k2 hab]
  -- the logarithm is constant along the two sides on which the homotopy rests
  have side : ∀ t ∈ Icc a b, γ t = δ t → L (0, t) = L (1, t) := fun t ht e => by
    have h3 : ∀ r ∈ Icc (0 : ℝ) 1, Complex.exp (L (r, t)) = F (γ t) := fun r hr => by
      rw [h2 _ trivial]
      show F (H (r, t)) = _
      congr 1
      simp only [H, cl_of ht, cl_of hr, ← e]
      rw [← add_smul]; simp
    have k3 : IsLog (fun _ => F (γ t)) (fun r => L (r, t)) 0 1 := ⟨(h1'.comp (by fun_prop)).continuousOn, h3⟩
    have k4 : IsLog (fun _ : ℝ => F (γ t)) (fun _ => L (0, t)) 0 1 := ⟨continuousOn_const, fun r _ => h3 0 ⟨le_rfl, zero_le_one⟩⟩
    have := (inc_eq k3 zero_le_one).symm.trans (inc_eq k4 zero_le_one)
    simp only [sub_self] at this
    exact (sub_eq_zero.1 this).symm
  rw [side a ha ea, side b hb eb]

/-- **A path off a domain does not wind around a path with a lift**, if its ends are off the image of a convex set which contains the lift. -/
theorem box_lift {g : ℂ → ℂ} {K : Set ℂ} (hK : Convex ℝ K) (hg : ContinuousOn g K) (hab : a ≤ b) (hcd : c ≤ d) (hP : ContinuousOn P (Icc a b))
    (hQ : ContinuousOn Q (Icc c d)) (mQ : MapsTo Q (Icc c d) K) (ha : ∀ z ∈ K, P a ≠ g z) (hb : ∀ z ∈ K, P b ≠ g z)
    (hs : ∀ s ∈ Icc a b, ∀ z ∈ segment ℝ (Q c) (Q d), P s ≠ g z) :
    Gd P a b (fun t => g (Q t)) c d ∧ box P a b (fun t => g (Q t)) c d = 0 := by
  have mc := left_mem_Icc.2 hcd
  have md := right_mem_Icc.2 hcd
  have G1 : Gd P a b (fun t => g (Q t)) c d := ⟨hab, hcd, hP, hg.comp hQ mQ, fun t ht => ha _ (mQ ht), fun t ht => hb _ (mQ ht),
    fun s h => hs s h _ (left_mem_segment _ _ _), fun s h => hs s h _ (right_mem_segment _ _ _)⟩
  refine ⟨G1, ?_⟩
  rcases hcd.eq_or_lt with rfl | hlt
  · have h1 := G1.p0 c mc
    have h2 := G1.p1 c mc
    simp only [box]
    rw [inc_self (γ := fun t => P b - g (Q t)) (sub_ne_zero.2 h2), inc_self (γ := fun t => P a - g (Q t)) (sub_ne_zero.2 h1)]
    ring
  let κ : ℝ → ℂ := fun t => AffineMap.lineMap (Q c) (Q d) ((t - c) / (d - c))
  have hp : 0 < d - c := by linarith
  have κc : κ c = Q c := by simp [κ]
  have κd : κ d = Q d := by simp [κ, div_self hp.ne']
  have κs : ∀ t ∈ Icc c d, κ t ∈ segment ℝ (Q c) (Q d) := fun t ht => by
    rw [segment_eq_image_lineMap]
    exact ⟨_, ⟨div_nonneg (by linarith [ht.1]) hp.le, (div_le_one hp).2 (by linarith [ht.2])⟩, rfl⟩
  have hκ : Continuous κ := by
    have : Continuous fun t : ℝ => (t - c) / (d - c) := by fun_prop
    exact AffineMap.lineMap_continuous.comp this
  have κK : MapsTo κ (Icc c d) K := fun t ht => hK.segment_subset (mQ mc) (mQ md) (κs t ht)
  have k0 := box_disj hab hcd hP (hg.comp hκ.continuousOn κK) fun s h t ht => hs s h _ (κs t ht)
  have e : ∀ p : ℂ, (∀ z ∈ K, p ≠ g z) → inc (fun t => p - g (Q t)) c d = inc (fun t => p - g (κ t)) c d := fun p h =>
    inc_hom hK (F := fun z => p - g z) (continuousOn_const.sub hg) (fun z hz => sub_ne_zero.2 (h z hz)) hcd hQ hκ.continuousOn mQ κK κc.symm κd.symm
  rw [← k0]
  simp only [box, Function.comp_apply, κc, κd]
  rw [e _ ha, e _ hb]

/-- The part of the closed disc apart from a point of the circle. -/
def lune (z₀ : ℂ) (ρ : ℝ) : Set ℂ := closedBall 0 1 ∩ {z | (conj z₀ * z).re ≤ 1 - ρ}

theorem lune_convex (z₀ : ℂ) (ρ : ℝ) : Convex ℝ (lune z₀ ρ) := by
  refine (convex_closedBall _ _).inter ?_
  have : IsLinearMap ℝ fun z : ℂ => (conj z₀ * z).re := ⟨fun x y => by simp [mul_add], fun c x => by simp; ring⟩
  exact convex_halfSpace_le this _

theorem re_lt {z₀ z : ℂ} (h0 : ‖z₀‖ = 1) (hz : ‖z‖ ≤ 1) (hne : z ≠ z₀) : (conj z₀ * z).re < 1 := by
  have h1 : ‖z - z₀‖ ^ 2 = ‖z‖ ^ 2 + 1 - 2 * (conj z₀ * z).re := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_eq_norm_sq z₀, h0]
    have : (z * conj z₀).re = (conj z₀ * z).re := by rw [mul_comm]
    rw [this]; ring
  have h2 : 0 < ‖z - z₀‖ ^ 2 := by have := norm_pos_iff.2 (sub_ne_zero.2 hne); positivity
  nlinarith [norm_nonneg z]

/-- The block of a path in a domain, with its lift. -/
structure Blk (q : ℝ → ℂ) (g : ℂ → ℂ) (Q : ℝ → ℂ) (s l : ℝ) : Prop where
  pth : Pth q
  s0 : 0 ≤ s
  l1 : l ≤ 1
  gc : ContinuousOn g (closedBall 0 1)
  inj : InjOn g (ball 0 1)
  sep : ∀ z ∈ closedBall (0 : ℂ) 1, g z ∈ g '' ball 0 1 → z ∈ ball (0 : ℂ) 1
  one : ∀ z ∈ closedBall (0 : ℂ) 1, ‖g z‖ ≤ 1
  Qc : ContinuousOn Q (Icc s l)
  Q1 : ∀ t ∈ Icc s l, ‖Q t‖ ≤ 1
  lift : ∀ t ∈ Icc s l, q t = g (Q t)
  off : ∀ t ∈ Icc (0 : ℝ) 1, q t ∈ g '' ball 0 1 → t ∈ Icc s l
  ns : ‖Q s‖ = 1
  nl : ‖Q l‖ = 1
  rs : ∀ t ∈ Ioo s l, Q t ≠ Q s
  rl : ∀ t ∈ Ioo s l, Q t ≠ Q l

namespace Blk

variable {g : ℂ → ℂ} (B : Blk q g Q s l)
include B

/-- The path near one end of the block, against a piece of the block. `J` is the time set near the end. -/
theorem side {t₀ : ℝ} (h0 : ‖Q t₀‖ = 1) (hc : c ∈ Ioo s l) (hd : d ∈ Ioo s l) (hcd : c ≤ d) (hr : ∀ t ∈ Ioo s l, Q t ≠ Q t₀) (qc : ‖Q c‖ < 1) (qd : ‖Q d‖ < 1) :
    ∃ ρ > 0, MapsTo Q (Icc c d) (lune (Q t₀) ρ) ∧ ∀ t ∈ Icc s l, 1 - ρ < (conj (Q t₀) * Q t).re → (∀ z ∈ segment ℝ (Q c) (Q d), q t ≠ g z) ∧
      (‖Q t‖ < 1 → ∀ z ∈ lune (Q t₀) ρ, q t ≠ g z) := by
  have hsub : Icc c d ⊆ Ioo s l := fun t ht => ⟨hc.1.trans_le ht.1, ht.2.trans_lt hd.2⟩
  have hcont : ContinuousOn (fun t => (conj (Q t₀) * Q t).re) (Icc c d) :=
    Complex.continuous_re.comp_continuousOn (continuousOn_const.mul (B.Qc.mono (hsub.trans Ioo_subset_Icc_self)))
  obtain ⟨m, hm, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨c, left_mem_Icc.2 hcd⟩ hcont
  have h1 : (conj (Q t₀) * Q m).re < 1 := re_lt h0 (B.Q1 m (Ioo_subset_Icc_self (hsub hm))) (hr m (hsub hm))
  have mQ : MapsTo Q (Icc c d) (lune (Q t₀) (1 - (conj (Q t₀) * Q m).re)) := fun t ht =>
    ⟨mem_closedBall_zero_iff.2 (B.Q1 t (Ioo_subset_Icc_self (hsub ht))), by have := hmax ht; simp only [mem_ofPred_eq] at this ⊢; linarith⟩
  have seg : ∀ z ∈ segment ℝ (Q c) (Q d), z ∈ ball (0 : ℂ) 1 ∧ z ∈ lune (Q t₀) (1 - (conj (Q t₀) * Q m).re) := fun z hz =>
    ⟨(convex_ball _ _).segment_subset (mem_ball_zero_iff.2 qc) (mem_ball_zero_iff.2 qd) hz,
      (lune_convex _ _).segment_subset (mQ (left_mem_Icc.2 hcd)) (mQ (right_mem_Icc.2 hcd)) hz⟩
  refine ⟨1 - (conj (Q t₀) * Q m).re, by linarith, mQ, fun t ht hlt => ⟨fun z hz e => ?_, fun hq z hz e => ?_⟩⟩
  · obtain ⟨z1, z2⟩ := seg z hz
    rw [B.lift t ht] at e
    have h2 := B.sep _ (mem_closedBall_zero_iff.2 (B.Q1 t ht)) (e ▸ ⟨z, z1, rfl⟩)
    have h3 := B.inj h2 z1 e
    have h4 := z2.2
    rw [← h3] at h4; simp only [mem_ofPred_eq] at h4; linarith
  · rw [B.lift t ht] at e
    have h1' : Q t ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 hq
    have h2 := B.sep z hz.1 (e ▸ ⟨_, h1', rfl⟩)
    have h3 := B.inj h1' h2 e
    have h4 := hz.2
    rw [← h3] at h4; simp only [mem_ofPred_eq] at h4; linarith

/-- The outer parts of the prolonged path are off the closed domain. -/
theorem out_ne {t : ℝ} (ht : t < 0 ∨ 1 < t) : ∀ z ∈ closedBall (0 : ℂ) 1, qx q t ≠ g z := fun z hz e => by
  have h1 := B.one z hz
  rw [← e] at h1
  rcases ht with h | h
  · exact absurd h1 (not_le.2 (B.pth.norm_low h))
  · exact absurd h1 (not_le.2 (B.pth.norm_high h))

theorem far_ne {t : ℝ} (ht : t ∉ Icc s l) : ∀ z ∈ ball (0 : ℂ) 1, qx q t ≠ g z := fun z hz e => by
  by_cases h : t ∈ Icc (0 : ℝ) 1
  · rw [qx_mid h] at e
    exact ht (B.off t h (e ▸ ⟨z, hz, rfl⟩))
  · refine B.out_ne ?_ z (ball_subset_closedBall hz) e
    by_contra hn
    push Not at hn
    exact h ⟨hn.1, hn.2⟩

theorem sub01 : Icc s l ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc B.s0 B.l1

/-- **The past before a time close to the start of the block.** -/
theorem first (hc : c ∈ Ioo s l) (hd : d ∈ Ioo s l) (hcd : c ≤ d) (qc : ‖Q c‖ < 1) (qd : ‖Q d‖ < 1) :
    ∃ m > s, ∀ b ∈ Ioo s m, ‖Q b‖ < 1 → Gd (qx q) (-1) b (qx q) c d ∧ box (qx q) (-1) b (qx q) c d = 0 := by
  have hsl : s ≤ l := (hc.1.trans hc.2).le
  have ms := left_mem_Icc.2 hsl
  obtain ⟨ρ, hρ, mQ, hS⟩ := B.side B.ns hc hd hcd B.rs qc qd
  have h1 : ContinuousWithinAt (fun t => (conj (Q s) * Q t).re) (Icc s l) s := Complex.continuous_re.continuousAt.comp_continuousWithinAt (continuousWithinAt_const.mul (B.Qc s ms))
  have h2 : (conj (Q s) * Q s).re = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, B.ns]; simp
  have h3 : ∀ᶠ t in 𝓝[Icc s l] s, 1 - ρ < (conj (Q s) * Q t).re := h1.eventually (lt_mem_nhds (by show 1 - ρ < (conj (Q s) * Q s).re; rw [h2]; linarith))
  obtain ⟨ε, hε, h4⟩ := Metric.mem_nhdsWithin_iff.1 h3
  refine ⟨min (s + ε) c, lt_min (by linarith) hc.1, fun b hb qb => ?_⟩
  have hbc : b < c := hb.2.trans_le (min_le_right _ _)
  have near : ∀ t ∈ Icc s b, 1 - ρ < (conj (Q s) * Q t).re := fun t ht => h4 ⟨by
    rw [mem_ball, Real.dist_eq, abs_of_nonneg (by linarith [ht.1])]
    linarith [ht.2, hb.2, min_le_left (s + ε) c], ht.1, by linarith [ht.2, hc.2]⟩
  have hbI : b ∈ Icc s l := ⟨hb.1.le, by linarith [hc.2]⟩
  have e : EqOn (qx q) (fun t => g (Q t)) (Icc c d) := fun t ht => by
    have ht' : t ∈ Icc s l := ⟨by linarith [hc.1, ht.1], by linarith [hd.2, ht.2]⟩
    rw [qx_mid (B.sub01 ht')]; exact B.lift t ht'
  have qxI : ∀ t ∈ Icc s l, qx q t = q t := fun t ht => qx_mid (B.sub01 ht)
  obtain ⟨G, k⟩ := box_lift (P := qx q) (lune_convex (Q s) ρ) (B.gc.mono inter_subset_left) (a := -1) (b := b) (by linarith [B.s0, hb.1]) hcd B.pth.qx_cont.continuousOn
    (B.Qc.mono fun t ht => ⟨by linarith [hc.1, ht.1], by linarith [hd.2, ht.2]⟩) mQ (fun z hz => B.out_ne (Or.inl (by norm_num)) z hz.1)
    (fun z hz => by rw [qxI b hbI]; exact (hS b hbI (near b ⟨hb.1.le, le_rfl⟩)).2 qb z hz) fun t ht z hz => by
      have zb : z ∈ ball (0 : ℂ) 1 := (convex_ball _ _).segment_subset (mem_ball_zero_iff.2 qc) (mem_ball_zero_iff.2 qd) hz
      rcases lt_or_ge t s with h | h
      · exact B.far_ne (fun h' => absurd h'.1 (not_le.2 h)) z zb
      · have ht' : t ∈ Icc s l := ⟨h, by linarith [ht.2, hbI.2]⟩
        rw [qxI t ht']; exact (hS t ht' (near t ⟨h, ht.2⟩)).1 z hz
  obtain ⟨G', k'⟩ := gd_congr G (P' := qx q) (fun _ _ => rfl) e
  exact ⟨G', k'.trans k⟩

/-- **The future after a time close to the end of the block.** -/
theorem last (hc : c ∈ Ioo s l) (hd : d ∈ Ioo s l) (hcd : c ≤ d) (qc : ‖Q c‖ < 1) (qd : ‖Q d‖ < 1) :
    ∃ m < l, ∀ b ∈ Ioo m l, ‖Q b‖ < 1 → Gd (qx q) c d (qx q) b 2 ∧ box (qx q) c d (qx q) b 2 = 0 := by
  have hsl : s ≤ l := (hc.1.trans hc.2).le
  have ml := right_mem_Icc.2 hsl
  obtain ⟨ρ, hρ, mQ, hS⟩ := B.side B.nl hc hd hcd B.rl qc qd
  have h1 : ContinuousWithinAt (fun t => (conj (Q l) * Q t).re) (Icc s l) l := Complex.continuous_re.continuousAt.comp_continuousWithinAt (continuousWithinAt_const.mul (B.Qc l ml))
  have h2 : (conj (Q l) * Q l).re = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, B.nl]; simp
  have h3 : ∀ᶠ t in 𝓝[Icc s l] l, 1 - ρ < (conj (Q l) * Q t).re := h1.eventually (lt_mem_nhds (by show 1 - ρ < (conj (Q l) * Q l).re; rw [h2]; linarith))
  obtain ⟨ε, hε, h4⟩ := Metric.mem_nhdsWithin_iff.1 h3
  refine ⟨max (l - ε) d, max_lt (by linarith) hd.2, fun b hb qb => ?_⟩
  have hbc : d < b := (le_max_right _ _).trans_lt hb.1
  have near : ∀ t ∈ Icc b l, 1 - ρ < (conj (Q l) * Q t).re := fun t ht => h4 ⟨by
    rw [mem_ball, Real.dist_eq, abs_of_nonpos (by linarith [ht.2])]
    linarith [ht.1, hb.1, le_max_left (l - ε) d], by linarith [ht.1, hd.1], ht.2⟩
  have hbI : b ∈ Icc s l := ⟨by linarith [hd.1], hb.2.le⟩
  have e : EqOn (qx q) (fun t => g (Q t)) (Icc c d) := fun t ht => by
    have ht' : t ∈ Icc s l := ⟨by linarith [hc.1, ht.1], by linarith [hd.2, ht.2]⟩
    rw [qx_mid (B.sub01 ht')]; exact B.lift t ht'
  have qxI : ∀ t ∈ Icc s l, qx q t = q t := fun t ht => qx_mid (B.sub01 ht)
  obtain ⟨G, k⟩ := box_lift (P := qx q) (lune_convex (Q l) ρ) (B.gc.mono inter_subset_left) (a := b) (b := 2) (by linarith [B.l1, hb.2]) hcd B.pth.qx_cont.continuousOn
    (B.Qc.mono fun t ht => ⟨by linarith [hc.1, ht.1], by linarith [hd.2, ht.2]⟩) mQ
    (fun z hz => by rw [qxI b hbI]; exact (hS b hbI (near b ⟨le_rfl, hb.2.le⟩)).2 qb z hz) (fun z hz => B.out_ne (Or.inr (by norm_num)) z hz.1) fun t ht z hz => by
      have zb : z ∈ ball (0 : ℂ) 1 := (convex_ball _ _).segment_subset (mem_ball_zero_iff.2 qc) (mem_ball_zero_iff.2 qd) hz
      rcases lt_or_ge l t with h | h
      · exact B.far_ne (fun h' => absurd h'.2 (not_le.2 h)) z zb
      · have ht' : t ∈ Icc s l := ⟨by linarith [ht.1, hbI.1], h⟩
        rw [qxI t ht']; exact (hS t ht' (near t ⟨ht.1, h⟩)).1 z hz
  obtain ⟨G', k'⟩ := gd_congr G (P' := qx q) (fun _ _ => rfl) e
  exact ⟨G'.swap, by rw [box_swap G', k', k, neg_zero]⟩

/-! ### The change of the winding inside the block -/

/-- **A later start of the future.** -/
theorem move_right {c' : ℝ} (hb : b ∈ Ioo s l) (hc' : c' ∈ Ioo s l) (hbc : b < c) (hcc : c ≤ c') (rb : Reg q b) (rc : Reg q c) (rc' : Reg q c') (qc : ‖Q c‖ < 1) (qc' : ‖Q c'‖ < 1) :
    ∃ m > s, ∀ a ∈ Ioo s m, ‖Q a‖ < 1 → a ≤ b → Gd (qx q) a b (qx q) c c' ∧
      box (qx q) (-1) b (qx q) c 2 - box (qx q) (-1) b (qx q) c' 2 = box (qx q) a b (qx q) c c' := by
  have hc : c ∈ Ioo s l := ⟨hb.1.trans hbc, hcc.trans_lt hc'.2⟩
  have g1 := B.pth.gd rb rc hbc
  have g2 := B.pth.gd rb rc' (hbc.trans_le hcc)
  have c2 : c' ≤ 2 := by linarith [rc'.1.2]
  have g3 : Gd (qx q) (-1) b (qx q) c c' := ⟨g1.hab, hcc, g1.cP, g1.cQ.mono (Icc_subset_Icc le_rfl c2), fun t ht => g1.p0 t ⟨ht.1, ht.2.trans c2⟩,
    fun t ht => g1.p1 t ⟨ht.1, ht.2.trans c2⟩, g1.q0, g2.q0⟩
  obtain ⟨m, hm, h⟩ := B.first hc hc' hcc qc qc'
  refine ⟨m, hm, fun a ha qa hab => ?_⟩
  obtain ⟨g4, k⟩ := h a ha qa
  have a1 : -1 ≤ a := by linarith [B.s0, ha.1]
  have e1 := box_right g1 hcc c2
  have e2 := box_left g3 a1 hab
  refine ⟨⟨hab, hcc, g3.cP.mono (Icc_subset_Icc a1 le_rfl), g3.cQ, g4.p1, g3.p1, fun t ht => g3.q0 t ⟨a1.trans ht.1, ht.2⟩, fun t ht => g3.q1 t ⟨a1.trans ht.1, ht.2⟩⟩, ?_⟩
  rw [e1, e2, k]; ring

/-- **A later end of the past.** -/
theorem move_left {b' : ℝ} (hb : b ∈ Ioo s l) (hc : c ∈ Ioo s l) (hbb : b ≤ b') (hbc : b' < c) (rb : Reg q b) (rb' : Reg q b') (rc : Reg q c) (qb : ‖Q b‖ < 1) (qb' : ‖Q b'‖ < 1) :
    ∃ m < l, ∀ d ∈ Ioo m l, ‖Q d‖ < 1 → c ≤ d → Gd (qx q) b b' (qx q) c d ∧
      box (qx q) (-1) b' (qx q) c 2 - box (qx q) (-1) b (qx q) c 2 = box (qx q) b b' (qx q) c d := by
  have hb' : b' ∈ Ioo s l := ⟨hb.1.trans_le hbb, hbc.trans hc.2⟩
  have g1 := B.pth.gd rb' rc hbc
  have g2 := B.pth.gd rb rc (hbb.trans_lt hbc)
  have b1 : -1 ≤ b := by linarith [rb.1.1]
  have g3 : Gd (qx q) b b' (qx q) c 2 := ⟨hbb, g1.hcd, g1.cP.mono (Icc_subset_Icc b1 le_rfl), g1.cQ, g2.p1, g1.p1, fun t ht => g1.q0 t ⟨b1.trans ht.1, ht.2⟩,
    fun t ht => g1.q1 t ⟨b1.trans ht.1, ht.2⟩⟩
  obtain ⟨m, hm, h⟩ := B.last hb hb' hbb qb qb'
  refine ⟨m, hm, fun d hd qd hcd => ?_⟩
  obtain ⟨g4, k⟩ := h d hd qd
  have d2 : d ≤ 2 := by linarith [B.l1, hd.2]
  have e1 := box_left g1 b1 hbb
  have e2 := box_right g3 hcd d2
  refine ⟨⟨hbb, hcd, g3.cP, g3.cQ.mono (Icc_subset_Icc le_rfl d2), fun t ht => g3.p0 t ⟨ht.1, ht.2.trans d2⟩, fun t ht => g3.p1 t ⟨ht.1, ht.2.trans d2⟩, g3.q0, g4.q0⟩, ?_⟩
  rw [e1, e2, k]; ring

/-- **The winding is the same for all pairs in one block**, if there is no winding inside the block. `S` is a dense set of regular times. -/
theorem const {S : Set ℝ} (hS : Ioo s l ⊆ closure S) (rS : ∀ t ∈ S, t ∈ Ioo s l → Reg q t ∧ ‖Q t‖ < 1)
    (hn : ∀ a b c d, s < a → b ≤ c → d < l → Gd (qx q) a b (qx q) c d → box (qx q) a b (qx q) c d = 0) {b c b' c' : ℝ} (mb : b ∈ S) (mc : c ∈ S) (mb' : b' ∈ S)
    (mc' : c' ∈ S) (hb : s < b) (hbc : b < c) (hc : c < l) (hb' : s < b') (hbc' : b' < c') (hc' : c' < l) :
    box (qx q) (-1) b (qx q) c 2 = box (qx q) (-1) b' (qx q) c' 2 := by
  have pick : ∀ x y : ℝ, s ≤ x → x < y → y ≤ l → ∃ t ∈ S, t ∈ Ioo x y := fun x y hx hxy hy => by
    obtain ⟨m, hm⟩ := exists_between hxy
    obtain ⟨t, h1, h2⟩ := mem_closure_iff.1 (hS ⟨hx.trans_lt hm.1, hm.2.trans_le hy⟩) (Ioo x y) isOpen_Ioo hm
    exact ⟨t, h2, h1⟩
  have right : ∀ b c c' : ℝ, b ∈ S → c ∈ S → c' ∈ S → s < b → b < c → c ≤ c' → c' < l → box (qx q) (-1) b (qx q) c 2 = box (qx q) (-1) b (qx q) c' 2 := by
    intro b c c' mb mc mc' h1 h2 h3 h4
    have ib : b ∈ Ioo s l := ⟨h1, by linarith⟩
    have ic : c ∈ Ioo s l := ⟨by linarith, by linarith⟩
    have ic' : c' ∈ Ioo s l := ⟨by linarith, h4⟩
    obtain ⟨m, hm, h⟩ := B.move_right ib ic' h2 h3 (rS b mb ib).1 (rS c mc ic).1 (rS c' mc' ic').1 (rS c mc ic).2 (rS c' mc' ic').2
    obtain ⟨a, ma, ha⟩ := pick s (min m b) le_rfl (lt_min hm h1) ((min_le_right _ _).trans ib.2.le)
    obtain ⟨g1, k⟩ := h a ⟨ha.1, ha.2.trans_le (min_le_left _ _)⟩ (rS a ma ⟨ha.1, by linarith [ha.2, min_le_right m b, ib.2]⟩).2 (ha.2.le.trans (min_le_right _ _))
    rw [hn a b c c' ha.1 h2.le h4 g1] at k
    exact sub_eq_zero.1 k
  have left : ∀ b b' c : ℝ, b ∈ S → b' ∈ S → c ∈ S → s < b → b ≤ b' → b' < c → c < l → box (qx q) (-1) b (qx q) c 2 = box (qx q) (-1) b' (qx q) c 2 := by
    intro b b' c mb mb' mc h1 h2 h3 h4
    have ib : b ∈ Ioo s l := ⟨h1, by linarith⟩
    have ib' : b' ∈ Ioo s l := ⟨by linarith, by linarith⟩
    have ic : c ∈ Ioo s l := ⟨by linarith, h4⟩
    obtain ⟨m, hm, h⟩ := B.move_left ib ic h2 h3 (rS b mb ib).1 (rS b' mb' ib').1 (rS c mc ic).1 (rS b mb ib).2 (rS b' mb' ib').2
    obtain ⟨d, md, hd⟩ := pick (max m c) l (ic.1.le.trans (le_max_right _ _)) (max_lt hm h4) le_rfl
    have hcd : c ≤ d := (le_max_right _ _).trans hd.1.le
    obtain ⟨g1, k⟩ := h d ⟨(le_max_left _ _).trans_lt hd.1, hd.2⟩ (rS d md ⟨by linarith, hd.2⟩).2 hcd
    rw [hn b b' c d h1 h3.le hd.2 g1] at k
    exact (sub_eq_zero.1 k).symm
  -- a common later time
  obtain ⟨m, mm, e1, e2, e3⟩ : ∃ m ∈ S, c ≤ m ∧ c' ≤ m ∧ m < l := by
    rcases le_total c c' with h | h
    · exact ⟨c', mc', h, le_rfl, hc'⟩
    · exact ⟨c, mc, le_rfl, h, hc⟩
  rw [right b c m mb mc mm hb hbc e1 e3, right b' c' m mb' mc' mm hb' hbc' e2 e3]
  rcases le_total b b' with h | h
  · exact left b b' m mb mb' mm hb h (by linarith) e3
  · exact (left b' b m mb' mb mm hb' h (by linarith) e3).symm

end Blk

end IGBlueprint.Lib.N68_4Fin
