import IGBlueprint.Lib.N29_3C
import QuantumZipper.Proofs.Complex.BasicsMontel
import QuantumZipper.Proofs.Complex.BasicsReflection

/-!
# Node 29.3: the support ends have no left jumps

(IG.tex, proof of Lemma 29.3: "Kernel convergence gives weak convergence of the measures by the
common bound, excluding left jumps.") In place of the Herglotz measures we use the inverse maps
`f = g⁻¹` themselves. If the signed edge jumped at `t` from the left, the inverse maps at earlier
times would all be real on a fixed real interval about the edge at `t`; reflected there, they are
uniformly bounded (`norm_sub_le_of_four_mul_le`), and a Montel limit extends the inverse map at
`t` analytically across its edge, with the outermost real point of the hull as its value there.
The open mapping theorem then puts hull points into the image of the upper half disc, which
avoids the hull.

* `tendsto_inv`: the inverse map is continuous at the image of a real point off the hull;
* `exists_F_eq`: every value beyond the edge is taken on the free ray;
* `no_jump`: the abstract argument;
* `tendsto_Esg_left`: left continuity of the signed edge.
-/

open Set Filter Topology Metric
open scoped NNReal ComplexConjugate

namespace IGBlueprint.Lib.N29_3L

open IGBlueprint InteractingSLE IGBlueprint.Lib.N29_3R IGBlueprint.Lib.N29_3M
  IGBlueprint.Lib.N29_3C

local notation "QH" => QuantumZipper.H

/-- An analytic map that is not constant on a ball maps smaller concentric balls to open sets. -/
theorem isOpen_image_ball {G : ℂ → ℂ} {c : ℂ} {R r : ℝ} (hG : DifferentiableOn ℂ G (ball c R))
    (hnc : ∃ a ∈ ball c R, ∃ b ∈ ball c R, G a ≠ G b) (hr : r ≤ R) : IsOpen (G '' ball c r) := by
  rcases (hG.analyticOnNhd isOpen_ball).is_constant_or_isOpen (convex_ball c R).isPreconnected with
    ⟨w, hw⟩ | h
  · obtain ⟨a, ha, b, hb, hab⟩ := hnc
    exact absurd ((hw a ha).trans (hw b hb).symm) hab
  · exact h _ (ball_subset_ball hr) isOpen_ball

section Hull

variable {E : Set ℂ} {g : ℂ → ℂ} (hE : IsHPHull E) (hg : IsMapOut E g)
include hE hg

omit hE in
theorem inv_eq {z : ℂ} (hz : z ∈ QH \ E) : Function.invFunOn g (QH \ E) (g z) = z :=
  hg.1.2.injOn.leftInvOn_invFunOn hz

omit hE in
theorem inv_mem {w : ℂ} (hw : w ∈ QH) :
    Function.invFunOn g (QH \ E) w ∈ QH \ E ∧ g (Function.invFunOn g (QH \ E) w) = w := by
  obtain ⟨z, hz, rfl⟩ := hg.1.2.surjOn hw
  rw [inv_eq hg hz]
  exact ⟨hz, rfl⟩

/-- **The inverse map at a real point off the hull.** -/
theorem tendsto_inv {x ρ : ℝ} (hρ : 0 < ρ) (hd : Disjoint (ball (x : ℂ) ρ) E) :
    Tendsto (Function.invFunOn g (QH \ E)) (𝓝[QH] (bv g x)) (𝓝 (x : ℂ)) := by
  obtain ⟨G, hGd, hGg, -, hGx, -, hinj, -, hlow, hreal⟩ :=
    ConformalImageFull.IsMapOut.exists_reflection_full hE hg hρ hd
  have hGx' : G x = bv g x := hGx
  rw [Metric.tendsto_nhds]
  intro ε hε
  set r := min ε (ρ / 2) with hr
  have hr0 : 0 < r := lt_min hε (by positivity)
  have hnc : ∃ a ∈ ball (x : ℂ) (ρ / 2), ∃ b ∈ ball (x : ℂ) (ρ / 2), G a ≠ G b := by
    have hp : ((x + ρ / 4 : ℝ) : ℂ) ∈ ball (x : ℂ) (ρ / 2) := by
      rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        add_sub_cancel_left, abs_of_pos (by positivity)]
      linarith
    refine ⟨x, mem_ball_self (by positivity), _, hp, fun h => ?_⟩
    have := Complex.ofReal_injective (hinj (mem_ball_self (by positivity)) hp h)
    linarith
  have hopen : IsOpen (G '' ball (x : ℂ) r) := isOpen_image_ball hGd hnc (min_le_right _ _)
  have hmem : bv g x ∈ G '' ball (x : ℂ) r := ⟨x, mem_ball_self hr0, hGx'⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds (hopen.mem_nhds hmem), self_mem_nhdsWithin]
    with w hw hwH
  obtain ⟨z, hz, rfl⟩ := hw
  have hzB : z ∈ ball (x : ℂ) (ρ / 2) := ball_subset_ball (min_le_right _ _) hz
  have hzH : 0 < z.im := by
    by_contra h
    push Not at h
    have hwH' : 0 < (G z).im := hwH
    rcases h.lt_or_eq with h | h
    · exact absurd (hlow z hzB h) (not_lt.2 hwH'.le)
    · rw [hreal z hzB h] at hwH'; exact lt_irrefl _ hwH'
  have hzE : z ∈ QH \ E := ⟨hzH, fun hzE =>
    Set.disjoint_left.1 hd (ball_subset_ball (by linarith) hzB) hzE⟩
  rw [hGg ⟨hzB, hzH⟩, inv_eq hg hzE]
  exact (mem_ball.1 hz).trans_le (min_le_left _ _)

/-- **Every value beyond the edge is taken on the free ray.** -/
theorem exists_F_eq {σ B : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hfree : ∀ y : ℝ, B < σ * y → ∃ ρ > 0, Disjoint (ball (y : ℂ) ρ) E) {e : ℝ}
    (he : sInf (F g σ '' Ioi B) < e) : ∃ r > B, F g σ r = e := by
  obtain ⟨_, ⟨r₁, hr₁, rfl⟩, hr₁e⟩ := exists_lt_of_csInf_lt ((nonempty_Ioi).image _) he
  obtain ⟨M, hM⟩ := abs_bv_sub_le hE hg
  have hσσ := sign_mul_self hσ
  have hfr : ∀ r, B < r → ∃ ρ > 0, Disjoint (ball ((σ * r : ℝ) : ℂ) ρ) E := fun r hr =>
    hfree _ (by rw [sign_mul_sign_mul hσ]; exact hr)
  set r₂ := max r₁ (e + M + 1) with hr₂
  have hF2 : e < F g σ r₂ := by
    have h := hM (σ * r₂) (hfr r₂ (hr₁.trans_le (le_max_left _ _)))
    rw [abs_le] at h
    have hge : r₂ - M ≤ F g σ r₂ := by
      unfold F
      rcases hσ with h1 | h1 <;> rw [h1] at h ⊢ <;> nlinarith [h.1, h.2]
    linarith [le_max_right r₁ (e + M + 1)]
  have hcont : ContinuousOn (F g σ) (Icc r₁ r₂) := by
    intro r hr
    obtain ⟨ρ, hρ, hd⟩ := hfr r (hr₁.trans_le hr.1)
    obtain ⟨b, -, -, hb⟩ := hasDerivAt_bv hE hg hρ hd
    have h1 : ContinuousAt (fun r : ℝ => σ * r) r := (continuous_const.mul continuous_id).continuousAt
    exact (continuousAt_const.mul (ContinuousAt.comp (g := fun y : ℝ => (bv g y).re)
      hb.continuousAt h1)).continuousWithinAt
  obtain ⟨r, hr, hre⟩ := intermediate_value_Icc (le_max_left _ _) hcont ⟨hr₁e.le, hF2.le⟩
  exact ⟨r, hr₁.trans_le hr.1, hre⟩

end Hull

/-! ### The contradiction -/

section Core

variable {A : ℕ → Set ℂ} {B : Set ℂ} {gs : ℕ → ℂ → ℂ} {g₀ : ℂ → ℂ} {R : ℝ} {w₀ : ℂ}
  (hA : ∀ n, IsHPHull (A n)) (hB : IsHPHull B) (hR : 0 < R) (hAR : ∀ n, A n ⊆ ball 0 R)
  (hg : ∀ n, IsMapOut (A n) (gs n)) (hg₀ : IsMapOut B g₀)
  (hker : QuantumZipper.CA.Kernel.KernelConvergesTo (fun n => QH \ A n) (QH \ B) w₀)
include hA hB hR hAR hg hg₀ hker

/-- **No jump.** Suppose all earlier inverse maps are real on the interval `(c - ρ, c + ρ)`,
while `c` is the limit of the boundary values at `t` along free points converging to `b`. Then `b`
is not in the closure of the hull at `t`. -/
theorem no_jump {c ρ : ℝ} (hρ : 0 < ρ)
    (hsurj : ∀ n, ∀ y : ℝ, |y - c| < ρ →
      ∃ x : ℝ, (∃ r > 0, Disjoint (ball (x : ℂ) r) (A n)) ∧ bv (gs n) x = y)
    {b : ℝ} {xs : ℕ → ℝ}
    (hxs : ∀ k, ∃ r > 0, Disjoint (ball (xs k : ℂ) r) B) (hxb : Tendsto xs atTop (𝓝 b))
    (hyc : Tendsto (fun k => (bv g₀ (xs k)).re) atTop (𝓝 c)) : (b : ℂ) ∉ closure B := by
  intro hb
  set f : ℕ → ℂ → ℂ := fun n => Function.invFunOn (gs n) (QH \ A n) with hf
  set f₀ := Function.invFunOn g₀ (QH \ B) with hf₀
  set Bc := ball (c : ℂ) ρ with hBc
  have hinv := tendstoLocallyUniformlyOn_invFunOn_of_kernelConvergesTo_H hA hB hAR hg hg₀ hker
  have hfd : ∀ n, DifferentiableOn ℂ (f n) QH := fun n =>
    (isConformalBijection_invFunOn (hA n).isOpen (hg n).1).1
  -- the uniform bound
  have hAR' : ∀ n, A n ⊆ closedBall ((0 : ℝ) : ℂ) R := fun n =>
    (hAR n).trans (by rw [Complex.ofReal_zero]; exact ball_subset_closedBall)
  have hbd : ∀ n, ∀ w ∈ QH, ‖f n w‖ ≤ 5 * R + ‖w‖ := by
    intro n w hw
    obtain ⟨hz, hgz⟩ := inv_mem (hg n) hw
    by_cases h4 : 4 * R ≤ ‖f n w - ((0 : ℝ) : ℂ)‖
    · have := (hg n).norm_sub_le_of_four_mul_le (hA n) hR (hAR' n) hz.1 h4
      rw [hgz] at this
      calc ‖f n w‖ = ‖w - (w - f n w)‖ := by ring_nf
        _ ≤ ‖w‖ + ‖w - f n w‖ := norm_sub_le _ _
        _ ≤ 5 * R + ‖w‖ := by linarith
    · push Not at h4
      rw [Complex.ofReal_zero, sub_zero] at h4
      linarith [norm_nonneg w]
  -- the reflected inverse maps
  have hext : ∀ n, ∃ G : ℂ → ℂ, DifferentiableOn ℂ G Bc ∧ EqOn G (f n) (QH ∩ Bc) ∧
      (∀ z ∈ Bc, G (conj z) = conj (G z)) := by
    intro n
    set Fn := extendFrom QH (f n) with hFn
    have hcl : QuantumZipper.Hbar ∩ Bc ⊆ closure QH := by
      intro z hz
      show z ∈ closure {z : ℂ | 0 < z.im}
      rw [Complex.closure_setOfPred_lt_im 0]; exact hz.1
    have hlim : ∀ z ∈ QuantumZipper.Hbar ∩ Bc, ∃ L, Tendsto (f n) (𝓝[QH] z) (𝓝 L) ∧
        (z.im = 0 → L.im = 0) := by
      intro z hz
      rcases (show (0 : ℝ) ≤ z.im from hz.1).lt_or_eq with h | h
      · exact ⟨f n z, ((hfd n).continuousOn.continuousAt
          (QuantumZipper.isOpen_H.mem_nhds h)).continuousWithinAt, fun h' => absurd h' h.ne'⟩
      · have hz' : z = ((z.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [h.symm])
        have hyc' : |z.re - c| < ρ := by
          have := mem_ball.1 hz.2
          rw [hz', dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at this
          exact this
        obtain ⟨x, ⟨r, hr, hd⟩, hx⟩ := hsurj n z.re hyc'
        refine ⟨x, ?_, fun _ => by simp⟩
        have := tendsto_inv (hA n) (hg n) hr hd
        rwa [hx, ← hz'] at this
    have hFc : ContinuousOn Fn (QuantumZipper.Hbar ∩ Bc) :=
      continuousOn_extendFrom hcl fun z hz => (hlim z hz).imp fun L h => h.1
    have hFeq : ∀ z ∈ QH, Fn z = f n z := extendFrom_extends (hfd n).continuousOn
    have hFd : DifferentiableOn ℂ Fn (QH ∩ Bc) :=
      ((hfd n).mono inter_subset_left).congr fun z hz => hFeq z hz.1
    have hFr : ∀ z ∈ Bc, z.im = 0 → (Fn z).im = 0 := by
      intro z hz h0
      have hzc : z ∈ QuantumZipper.Hbar ∩ Bc := ⟨show (0 : ℝ) ≤ z.im by rw [h0], hz⟩
      obtain ⟨L, hL, hL0⟩ := hlim z hzc
      rw [hFn, extendFrom_eq (hcl hzc) hL]; exact hL0 h0
    obtain ⟨G, hGd, hGF, hGc⟩ := QuantumZipper.CA.exists_reflection_extension hFd hFc hFr
    exact ⟨G, hGd, fun z hz => (hGF ⟨(show 0 < z.im from hz.1).le, hz.2⟩).trans (hFeq z hz.1), hGc⟩
  choose G hGd hGf hGc using hext
  -- bounds and signs of the reflected maps
  have hcB : ∀ {z}, z ∈ Bc → conj z ∈ Bc := fun {z} hz => by
    rw [mem_ball, dist_eq_norm] at hz ⊢
    rw [← Complex.conj_ofReal, ← map_sub, Complex.norm_conj]; exact hz
  have hGim : ∀ n, ∀ z ∈ Bc, z.im ≤ 0 → (G n z).im ≤ 0 := by
    intro n z hz h
    rcases h.lt_or_eq with h | h
    · have hcz : conj z ∈ QH ∩ Bc := ⟨show 0 < (conj z).im by simp; linarith, hcB hz⟩
      have := hGc n (conj z) hcz.2
      rw [Complex.conj_conj] at this
      rw [this, Complex.conj_im, hGf n hcz]
      exact neg_nonpos.2 (inv_mem (hg n) hcz.1).1.1.le
    · have hzz : conj z = z := Complex.conj_eq_iff_im.2 h
      have := hGc n z hz
      rw [hzz] at this
      exact (Complex.conj_eq_iff_im.1 this.symm).le
  set M := 5 * R + (‖(c : ℂ)‖ + ρ) with hM
  have hGb : ∀ n, ∀ z ∈ Bc, ‖G n z‖ ≤ M := by
    have hzn : ∀ z ∈ Bc, ‖z‖ ≤ ‖(c : ℂ)‖ + ρ := fun z hz => by
      have := mem_ball.1 hz
      rw [dist_eq_norm] at this
      linarith [norm_le_insert' z (c : ℂ)]
    have hup : ∀ n, ∀ z ∈ QH ∩ Bc, ‖G n z‖ ≤ M := fun n z hz => by
      rw [hGf n hz]; linarith [hbd n z hz.1, hzn z hz.2]
    intro n z hz
    rcases lt_trichotomy z.im 0 with h | h | h
    · have hcz : conj z ∈ QH ∩ Bc := ⟨show 0 < (conj z).im by simp; linarith, hcB hz⟩
      have := hGc n (conj z) hcz.2
      rw [Complex.conj_conj] at this
      rw [this, Complex.norm_conj]; exact hup n _ hcz
    · -- a real point: a limit of points of the upper half disc
      have hz' : z = ((z.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [h])
      have := neBot z.re
      rw [← hz'] at this
      have hc : Tendsto (G n) (𝓝[QH] z) (𝓝 (G n z)) :=
        ((hGd n).continuousOn.continuousAt (isOpen_ball.mem_nhds hz)).tendsto.mono_left
          nhdsWithin_le_nhds
      refine le_of_tendsto hc.norm ?_
      filter_upwards [inter_mem_nhdsWithin QH (isOpen_ball.mem_nhds hz)] with w hw
      exact hup n w hw
    · exact hup n z ⟨h, hz⟩
  -- the Montel limit
  obtain ⟨φ, Φ, hφ, hΦd, hΦ⟩ := QuantumZipper.CA.montel isOpen_ball hGd
    fun K hK _ => ⟨M, fun n z hz => hGb n z (hK hz)⟩
  have hpt : ∀ z ∈ Bc, Tendsto (fun k => G (φ k) z) atTop (𝓝 (Φ z)) := fun z hz =>
    hΦ.tendsto_at hz
  have hΦf : ∀ z ∈ QH ∩ Bc, Φ z = f₀ z := by
    intro z hz
    have h1 : Tendsto (fun k => f (φ k) z) atTop (𝓝 (f₀ z)) :=
      (hinv.tendsto_at hz.1).comp hφ.tendsto_atTop
    exact tendsto_nhds_unique (hpt z hz.2) (h1.congr fun k => (hGf (φ k) hz).symm)
  have hΦim : ∀ z ∈ Bc, z.im ≤ 0 → (Φ z).im ≤ 0 := fun z hz h =>
    le_of_tendsto ((Complex.continuous_im.tendsto _).comp (hpt z hz))
      (Eventually.of_forall fun k => hGim (φ k) z hz h)
  have hf₀inj : InjOn f₀ QH := fun w hw w' hw' h => by
    rw [← (inv_mem hg₀ hw).2, ← (inv_mem hg₀ hw').2]
    exact congrArg g₀ h
  have hupt : ∀ s : ℝ, 0 < s → s < ρ → (c : ℂ) + (s : ℂ) * Complex.I ∈ QH ∩ Bc := by
    intro s hs hsρ
    refine ⟨show 0 < ((c : ℂ) + (s : ℂ) * Complex.I).im by simpa using hs, ?_⟩
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
    exact hsρ
  have hp1 := hupt (ρ / 2) (by positivity) (by linarith)
  have hp2 := hupt (ρ / 4) (by positivity) (by linarith)
  have hnc : ∃ a ∈ Bc, ∃ b ∈ Bc, Φ a ≠ Φ b := by
    refine ⟨_, hp1.2, _, hp2.2, fun h => ?_⟩
    rw [hΦf _ hp1, hΦf _ hp2] at h
    have h' := congrArg Complex.im (hf₀inj hp1.1 hp2.1 h)
    simp at h'
    linarith
  -- the value at the edge
  set ys : ℕ → ℂ := fun k => bv g₀ (xs k) with hys
  have hysr : ∀ k, ys k = (((ys k).re : ℝ) : ℂ) := fun k => by
    obtain ⟨r, hr, hd⟩ := hxs k
    exact Complex.ext (by simp) (by simp [hys, im_bv hB hg₀ hr hd])
  have hysc : Tendsto ys atTop (𝓝 (c : ℂ)) := by
    have := (Complex.continuous_ofReal.tendsto c).comp hyc
    exact this.congr fun k => (hysr k).symm
  have hev : ∀ᶠ k in atTop, ys k ∈ Bc := hysc.eventually (isOpen_ball.mem_nhds (mem_ball_self hρ))
  have hΦys : ∀ᶠ k in atTop, Φ (ys k) = xs k := by
    filter_upwards [hev] with k hk
    obtain ⟨r, hr, hd⟩ := hxs k
    have hne : (𝓝[QH] (ys k)).NeBot := by rw [hysr k]; exact neBot _
    have h1 : Tendsto Φ (𝓝[QH] (ys k)) (𝓝 (Φ (ys k))) :=
      (hΦd.continuousOn.continuousAt (isOpen_ball.mem_nhds hk)).tendsto.mono_left
        nhdsWithin_le_nhds
    have h2 : Tendsto Φ (𝓝[QH] (ys k)) (𝓝 (xs k : ℂ)) := by
      refine (tendsto_inv hB hg₀ hr hd).congr' ?_
      filter_upwards [inter_mem_nhdsWithin QH (isOpen_ball.mem_nhds hk)] with w hw
      exact (hΦf w hw).symm
    exact tendsto_nhds_unique h1 h2
  have hΦc : Φ c = b := by
    have h1 : Tendsto (fun k => Φ (ys k)) atTop (𝓝 (Φ c)) :=
      ((hΦd.continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hρ))).tendsto).comp
        hysc
    have h2 : Tendsto (fun k => Φ (ys k)) atTop (𝓝 (b : ℂ)) :=
      ((Complex.continuous_ofReal.tendsto b).comp hxb).congr' (hΦys.mono fun k hk => hk.symm)
    exact tendsto_nhds_unique h1 h2
  -- the open mapping theorem
  have hV := isOpen_image_ball hΦd hnc le_rfl
  obtain ⟨_, ⟨w, hw, rfl⟩, hwB⟩ := mem_closure_iff.1 hb _ hV ⟨c, mem_ball_self hρ, hΦc⟩
  have hpos : 0 < (Φ w).im := hB.1 hwB
  have hwH : 0 < w.im := by
    by_contra h
    push Not at h
    exact absurd (hΦim w hw h) (not_le.2 hpos)
  rw [hΦf w ⟨hwH, hw⟩] at hwB
  exact (inv_mem hg₀ hwH).1.2 hwB

end Core

/-! ### Left continuity of the signed edge -/

section Left

open IGBlueprint.Lib.N29_3

variable {η : ℝ≥0 → ℂ} (hc : Continuous η) (h0 : η 0 = 0) (hdn : Dense (η ⁻¹' QH)) {σ : ℝ}
  (hσ : σ = 1 ∨ σ = -1)
include hc h0 hdn hσ

/-- The outermost real point of the track lies in the closure of the hull. -/
theorem mem_closure_fillH {t : ℝ≥0} (ht : 0 < t) :
    ((σ * sSup (S η σ t) : ℝ) : ℂ) ∈ closure (fillH (η '' Icc 0 t)) := by
  have hS : IsClosed (S η σ t) :=
    isClosed_Ici.inter ((isCompact_image hc t).isClosed.preimage
      (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)))
  obtain ⟨-, v, hv, hηv⟩ := hS.csSup_mem ⟨0, zero_mem_S h0 t⟩ (bddAbove_S hc hσ t)
  rw [← hηv]
  have hcl : Icc 0 t ⊆ closure (Ioo 0 t ∩ η ⁻¹' QH) := by
    rw [← closure_Ioo (ne_of_lt ht)]
    exact closure_minimal (hdn.open_subset_closure_inter isOpen_Ioo) isClosed_closure
  refine map_mem_closure hc (hcl hv) fun u hu => ⟨hu.2, Or.inl (subset_closure
    ⟨u, Ioo_subset_Icc_self hu.1, rfl⟩)⟩

variable {gK : ℝ≥0 → ℂ → ℂ} (hgK : ∀ t, IsMapOut (fillH (η '' Icc 0 t)) (gK t))
include hgK

/-- **Left continuity of the signed edge.** -/
theorem tendsto_Esg_left (t : ℝ≥0) : Tendsto (Esg η gK σ) (𝓝[<] t) (𝓝 (Esg η gK σ t)) := by
  have hσσ := sign_mul_self hσ
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · by_contra hno
    rw [Filter.not_eventually] at hno
    obtain ⟨u, hu, hua⟩ := exists_seq_forall_of_frequently (hno.and_eventually self_mem_nhdsWithin)
    have hut : ∀ n, u n < t := fun n => (hua n).2
    have hpos : 0 < t := lt_of_le_of_lt bot_le (hut 0)
    obtain ⟨R, hR, w₀, hAR, hker⟩ := kernel_seq hc le_rfl (hu.mono_right nhdsWithin_le_nhds)
      (fun n => (hut n).le)
    set Bt := sSup (S η σ t) with hBt
    set rs : ℕ → ℝ := fun k => Bt + 1 / ((k : ℝ) + 1) with hrs
    have hrsB : ∀ k, Bt < rs k := fun k => by
      have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      simp only [hrs]; linarith
    have hrs_t : Tendsto rs atTop (𝓝[>] Bt) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
        (Eventually.of_forall hrsB)
      have := (tendsto_one_div_add_atTop_nhds_zero_nat).const_add Bt
      rwa [add_zero] at this
    have hfree_t := free_of_extent hc h0 hσ t
    refine no_jump (A := fun n => fillH (η '' Icc 0 (u n))) (gs := fun n => gK (u n))
      (fun n => isHPHull hc h0 (u n)) (isHPHull hc h0 t) hR hAR (fun n => hgK (u n)) (hgK t) hker
      (c := σ * Esg η gK σ t) (ρ := Esg η gK σ t - a) (by linarith) ?_
      (xs := fun k => σ * rs k)
      (fun k => hfree_t _ (by rw [sign_mul_sign_mul hσ]; exact hrsB k)) ?_ ?_
      (mem_closure_fillH hc h0 hdn hσ hpos)
    · intro n y hy
      have hya : a < σ * y := by
        have : |σ * y - Esg η gK σ t| = |y - σ * Esg η gK σ t| := by
          rw [show σ * y - Esg η gK σ t = σ * (y - σ * Esg η gK σ t) by
            rw [mul_sub, ← mul_assoc, hσσ, one_mul], abs_mul]
          rcases hσ with h | h <;> rw [h] <;> simp
        rw [← this, abs_lt] at hy
        linarith [hy.1]
      have hle : Esg η gK σ (u n) < σ * y := lt_of_le_of_lt (not_lt.1 (hua n).1) hya
      obtain ⟨r, hr, hre⟩ := exists_F_eq (isHPHull hc h0 (u n)) (hgK (u n)) hσ
        (free_of_extent hc h0 hσ (u n)) hle
      obtain ⟨ρ', hρ', hd⟩ := free_of_extent hc h0 hσ (u n) (σ * r)
        (by rw [sign_mul_sign_mul hσ]; exact hr)
      refine ⟨σ * r, ⟨ρ', hρ', hd⟩, Complex.ext ?_ ?_⟩
      · have : σ * (σ * (bv (gK (u n)) (σ * r)).re) = σ * (σ * y) := by
          unfold F at hre; rw [hre]
        rw [← mul_assoc, ← mul_assoc, hσσ, one_mul, one_mul] at this
        rw [this, Complex.ofReal_re]
      · rw [im_bv (isHPHull hc h0 (u n)) (hgK (u n)) hρ' hd, Complex.ofReal_im]
    · have := ((tendsto_one_div_add_atTop_nhds_zero_nat).const_add Bt).const_mul σ
      rwa [add_zero] at this
    · exact (tendsto_edge (isHPHull hc h0 t) (hgK t) hσ hfree_t).2.2.comp hrs_t
  · filter_upwards [self_mem_nhdsWithin] with u hu
    exact (monotone_Esg hc h0 hσ hgK (le_of_lt hu)).trans_lt ha

end Left

end IGBlueprint.Lib.N29_3L
