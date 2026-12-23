import IGBlueprint.Lib.N29_13FinGap
import IGBlueprint.Lib.N32_1FinWi

/-!
# Node 29.13: the gap at the end of a simple loop

`loop_gap`: if points just before the loop, on the straightened first strand, are outside of the loop, then the branches at its
two ends differ by exactly one turn. `k` counts the turns of the loop seen from its base point, and `k = m` because the loop does
not wind around the outside points.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N29_13Fin

open IGBlueprint
open IGBlueprint.Lib.N28_2FinPer (outer)
open IGBlueprint.Lib.N29_5Fin
open IGBlueprint.Lib.N27_1Fin (argOf_im argOf_diff)

/-- A chart near the base point of a loop with a lift of its secants. -/
structure Chart (x : ℂ) (ρ : ℝ) (G : ℂ → ℂ) (Λ : ℂ → ℂ → ℝ) : Prop where
  pos : 0 < ρ
  cont : ContinuousOn G (ball x ρ)
  inj : InjOn G (ball x ρ)
  zero : G x = 0
  lift : ContinuousOn (Function.uncurry Λ) {z | z.1 ∈ ball x ρ ∧ z.2 ∈ ball x ρ ∧ z.1 ≠ z.2}
  arg : ∀ z ∈ ball x ρ, ∀ w ∈ ball x ρ, z ≠ w → ArgOf (Λ z w) ((G w - G z) / (w - z))
  symm : ∀ z ∈ ball x ρ, ∀ w ∈ ball x ρ, z ≠ w → Λ z w = Λ w z

variable {x : ℂ} {ρ : ℝ} {G : ℂ → ℂ} {Λ : ℂ → ℂ → ℝ}

theorem Chart.add (h : Chart x ρ G Λ) {z w L : ℂ} (hz : z ∈ ball x ρ) (hw : w ∈ ball x ρ) (hne : z ≠ w)
    (hL : Complex.exp L = w - z) : ArgOf (L.im + Λ z w) (G w - G z) := by
  have h1 := N32_1Fin.argOf_mul (argOf_im hL) (h.arg z hz w hw hne)
  rwa [mul_div_cancel₀ _ (sub_ne_zero.2 hne.symm)] at h1

theorem cl_sub {e : Side} {w q : ℂ} (h : 0 ≤ -e.sign * w.im) (hq : q.im = 0) (hne : w ≠ q) : w - q ∈ Cl e :=
  ⟨by rw [Complex.sub_im, hq, sub_zero]; exact h, sub_ne_zero.2 hne⟩

/-- The turn is continuous in its base point. -/
theorem turn_cont {u : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b) (hu : ContinuousOn u (Icc a b)) {z₀ : ℂ}
    (hz : ∀ t ∈ Icc a b, u t ≠ z₀) : Tendsto (fun z => turn u a b z) (𝓝 z₀) (𝓝 (turn u a b z₀)) := by
  have h1 := turn_near hab hu hz
  refine Tendsto.congr' (h1.mono fun z hz => hz.symm) ?_
  have key : ∀ c : ℂ, Tendsto (fun z => Complex.log (1 - (z - z₀) / c)) (𝓝 z₀) (𝓝 0) := fun c => by
    have h2 : ContinuousAt (fun z => Complex.log (1 - (z - z₀) / c)) z₀ := by
      refine ContinuousAt.clog (by fun_prop) ?_
      simp
    have h3 := h2.tendsto
    simpa using h3
  simpa using (tendsto_const_nhds (x := turn u a b z₀)).add ((key (u b - z₀)).sub (key (u a - z₀)))

variable {y : ℝ → ℂ} {a b : ℝ}

theorem turn_outer (hab : a ≤ b) (hy : ContinuousOn y (Icc a b)) (hxy : y a = y b) {q : ℂ}
    (hq : q ∈ outer (y '' Icc a b)) : turn y a b q = 0 := by
  obtain ⟨U, h1, h2, h3, h4⟩ := hq
  have ha : y a ∉ U := fun h => h1 h ⟨a, ⟨le_rfl, hab⟩, rfl⟩
  have h5 := turn_eq_of_unbounded (v := fun _ => y a) hab hab hy continuousOn_const rfl hxy.symm h2
    (fun t ht h => h1 h ⟨t, ht, rfl⟩) (fun _ _ => ha) h4 h3
  rw [h5]
  have hne : y a - q ≠ 0 := sub_ne_zero.2 fun h => ha (h ▸ h3)
  have h6 : LiftOn (fun _ => y a) a b q (fun _ => Complex.log (y a - q)) :=
    ⟨continuousOn_const, fun _ _ => Complex.exp_log hne⟩
  rw [h6.turn_eq hab, sub_self]

theorem right_run {P : ℝ → Prop} {a c : ℝ} (hac : a < c) (h : ∀ᶠ u in 𝓝[>] a, P u) :
    ∃ r, a < r ∧ r < c ∧ ∀ u ∈ Ioc a r, P u := by
  obtain ⟨d, hd, h1⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' hac).1 h
  have hd : a < d := hd
  have hm : a < min c d := lt_min hac hd
  exact ⟨(a + min c d) / 2, by linarith, by linarith [min_le_left c d], fun u hu =>
    h1 ⟨hu.1, by linarith [hu.2, min_le_right c d]⟩⟩

theorem left_run {P : ℝ → Prop} {b c : ℝ} (hcb : c < b) (h : ∀ᶠ u in 𝓝[<] b, P u) :
    ∃ r, c < r ∧ r < b ∧ ∀ u ∈ Ico r b, P u := by
  obtain ⟨d, hd, h1⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' hcb).1 h
  have hd : d < b := hd
  have hm : max c d < b := max_lt hcb hd
  exact ⟨(b + max c d) / 2, by linarith [le_max_left c d], by linarith, fun u hu =>
    h1 ⟨by linarith [hu.1, le_max_right c d], hu.2⟩⟩

/-- **The gap of a loop.** -/
theorem loop_gap {e : Side} {ℓ : ℝ × ℝ → ℂ} {m n : ℤ} (hab : a < b) (hy : ContinuousOn y (Icc a b))
    (hxy : y a = y b) (hinj : InjOn y (Ico a b)) (hℓ : ContinuousOn ℓ (Dom a b))
    (heℓ : ∀ q ∈ Dom a b, Complex.exp (ℓ q) = y q.2 - y q.1) (hc : Chart (y a) ρ G Λ)
    (h1 : ∀ᶠ u in 𝓝[>] a, (G (y u)).im = 0 ∧ 0 < (G (y u)).re)
    (h2 : ∀ᶠ u in 𝓝[<] b, 0 ≤ -e.sign * (G (y u)).im)
    (hq : ∀ ε > 0, ∃ q ∈ ball (y a) ε, q ∈ outer (y '' Icc a b) ∧ (G q).im = 0 ∧ (G q).re < 0)
    (hm : ∀ᶠ u in 𝓝[>] a, (ℓ (a, u)).im + Λ (y a) (y u) = fullTurn * m)
    (hn : ∀ᶠ u in 𝓝[<] b, (ℓ (u, b)).im + Λ (y u) (y b) =
      Flattening.halfArg e (-G (y u)) + fullTurn * n) : ((n - m : ℤ) : ℝ) = -e.sign := by
  have hball : ball (y a) ρ ∈ 𝓝 (y a) := ball_mem_nhds _ hc.pos
  -- the two short pieces
  have ca : ∀ᶠ u in 𝓝[>] a, y u ∈ ball (y a) ρ := by
    have := (hy a ⟨le_rfl, hab.le⟩).mono_left (nhdsWithin_mono a (Ioc_subset_Icc_self))
    rw [nhdsWithin_Ioc_eq_nhdsGT hab] at this
    exact this.eventually hball
  have cb : ∀ᶠ u in 𝓝[<] b, y u ∈ ball (y a) ρ := by
    have := (hy b ⟨hab.le, le_rfl⟩).mono_left (nhdsWithin_mono b (Ico_subset_Icc_self))
    rw [nhdsWithin_Ico_eq_nhdsLT hab, ← hxy] at this
    exact this.eventually hball
  obtain ⟨r₀, ha0, h0m, H0⟩ := right_run (show a < (a + b) / 2 by linarith) ((h1.and hm).and ca)
  obtain ⟨r₁, h1m, h1b, H1⟩ := left_run (show (a + b) / 2 < b by linarith) ((h2.and hn).and cb)
  have hxb : y a ∈ ball (y a) ρ := mem_ball_self hc.pos
  have A0 : ∀ u ∈ Icc a r₀, y u ∈ ball (y a) ρ ∧ (G (y u)).im = 0 ∧ 0 ≤ (G (y u)).re := fun u hu => by
    rcases hu.1.eq_or_lt with h | h
    · rw [← h, hc.zero]; exact ⟨hxb, rfl, le_rfl⟩
    · obtain ⟨⟨h3, -⟩, h4⟩ := H0 u ⟨h, hu.2⟩
      exact ⟨h4, h3.1, h3.2.le⟩
  have A1 : ∀ u ∈ Icc r₁ b, y u ∈ ball (y a) ρ ∧ 0 ≤ -e.sign * (G (y u)).im := fun u hu => by
    rcases hu.2.eq_or_lt with h | h
    · rw [h, ← hxy, hc.zero]; exact ⟨hxb, by simp⟩
    · obtain ⟨⟨h3, -⟩, h4⟩ := H1 u ⟨hu.1, h⟩
      exact ⟨h4, h3⟩
  have I0 : Icc a r₀ ⊆ Icc a b := Icc_subset_Icc le_rfl (by linarith)
  have I1 : Icc r₁ b ⊆ Icc a b := Icc_subset_Icc (by linarith) le_rfl
  -- the branch near the pair of the two ends
  let R : Set (ℝ × ℝ) := {q | (a ≤ q.1 ∧ q.1 ≤ r₀) ∧ (r₁ ≤ q.2 ∧ q.2 ≤ b) ∧ q.2 - q.1 < b - a}
  have hRc : Convex ℝ R := by
    have l1 : IsLinearMap ℝ fun q : ℝ × ℝ => q.2 - q.1 :=
      ⟨fun x y => by simp; ring, fun c x => by simp; ring⟩
    have e : R = (Icc a r₀ ×ˢ Icc r₁ b) ∩ {q : ℝ × ℝ | q.2 - q.1 < b - a} := by
      ext q; simp only [R, mem_ofPred_eq, mem_inter_iff, mem_prod, mem_Icc, and_assoc]
    rw [e]
    exact ((convex_Icc _ _).prod (convex_Icc _ _)).inter (convex_halfSpace_lt l1 _)
  have hRD : R ⊆ Dom a b := fun q ⟨⟨h3, h4⟩, ⟨h5, h6⟩, h7⟩ => ⟨h3, by linarith, h6, h7⟩
  have hyR1 : ContinuousOn (fun q : ℝ × ℝ => y q.1) R :=
    hy.comp continuousOn_fst fun q hq => I0 hq.1
  have hyR2 : ContinuousOn (fun q : ℝ × ℝ => y q.2) R :=
    hy.comp continuousOn_snd fun q hq => I1 hq.2.1
  have hne : ∀ q ∈ Dom a b, y q.1 ≠ y q.2 := fun q hq => dom_ne hxy hinj hq
  have m00 : (r₀, b) ∈ R := ⟨⟨ha0.le, le_rfl⟩, ⟨h1b.le, le_rfl⟩, by show b - r₀ < _; linarith⟩
  have m11 : (a, r₁) ∈ R := ⟨⟨le_rfl, ha0.le⟩, ⟨le_rfl, h1b.le⟩, by show r₁ - a < _; linarith⟩
  have gne : ∀ q ∈ R, G (y q.2) ≠ G (y q.1) := fun q hq h =>
    hne q (hRD hq) (hc.inj (A0 _ hq.1).1 (A1 _ hq.2.1).1 h.symm)
  have Bcl : ∀ q ∈ R, G (y q.2) - G (y q.1) ∈ Cl e := fun q hq =>
    cl_sub (A1 _ hq.2.1).2 (A0 _ hq.1).2.1 (gne q hq)
  obtain ⟨k, hk⟩ := lift_const (S := R) hRc.isPreconnected ⟨_, m00⟩
    (f := fun q => (ℓ q).im + Λ (y q.1) (y q.2)) (g := fun q => hf e (G (y q.2) - G (y q.1)))
    (B := fun q => G (y q.2) - G (y q.1))
    ((Complex.continuous_im.comp_continuousOn (hℓ.mono hRD)).add
      (hc.lift.comp (hyR1.prodMk hyR2) fun q hq => ⟨(A0 _ hq.1).1, (A1 _ hq.2.1).1, hne q (hRD hq)⟩))
    ((hf_cont e).comp ((hc.cont.comp hyR2 fun q hq => (A1 _ hq.2.1).1).sub
      (hc.cont.comp hyR1 fun q hq => (A0 _ hq.1).1)) Bcl)
    (fun q hq => hc.add (A0 _ hq.1).1 (A1 _ hq.2.1).1 (hne q (hRD hq)) (heℓ q (hRD hq)))
    (fun q hq => hf_arg e (Bcl q hq).2)
  have g0 : 0 < (G (y r₀)).re := (H0 r₀ ⟨ha0, le_rfl⟩).1.1.2
  have g0' : (G (y r₀)).im = 0 := (H0 r₀ ⟨ha0, le_rfl⟩).1.1.1
  set P := G (y r₁) with hP
  have hP0 : P ∈ Cl e := by
    have := Bcl _ m11
    simpa only [hc.zero, sub_zero] using this
  have e1 : (ℓ (r₀, b)).im + Λ (y r₀) (y b) = -e.sign * π + fullTurn * k := by
    have := hk _ m00
    simp only [← hxy, hc.zero, zero_sub] at this
    rw [hf_neg e (by simpa using g0') (by simpa using g0)] at this
    rw [← hxy]; exact this
  have e2 : (ℓ (a, r₁)).im + Λ (y a) (y r₁) = hf e P + fullTurn * k := by
    have := hk _ m11
    simp only [hc.zero, sub_zero] at this
    exact this
  have e3 : (ℓ (a, r₀)).im + Λ (y a) (y r₀) = fullTurn * m := (H0 r₀ ⟨ha0, le_rfl⟩).1.2
  have e4 : (ℓ (r₁, b)).im + Λ (y r₁) (y b) = hf e P + e.sign * π + fullTurn * n := by
    rw [(H1 r₁ ⟨le_rfl, h1b⟩).1.2, ← hP, halfArg_neg e hP0]
  -- the secants to the two ends turn by the same angle
  have e5 : (ℓ (r₁, b)).im - (ℓ (r₀, b)).im = (ℓ (a, r₁)).im - (ℓ (a, r₀)).im := by
    have d1 : ∀ u ∈ Ioo a b, (u, b) ∈ Dom a b := fun u hu => ⟨hu.1.le, hu.2, le_rfl, by
      show b - u < _; linarith [hu.1]⟩
    have d2 : ∀ u ∈ Ioo a b, (a, u) ∈ Dom a b := fun u hu => ⟨le_rfl, hu.1, hu.2.le, by
      show u - a < _; linarith [hu.2]⟩
    have h3 := const_of_exp_one (S := Ioo a b) (d := fun u => ℓ (u, b) - ℓ (a, u) - π * Complex.I)
      isPreconnected_Ioo (((hℓ.comp (by fun_prop) d1).sub (hℓ.comp (by fun_prop) d2)).sub continuousOn_const)
      (fun u hu => by
        have h4 : y u - y a ≠ 0 := sub_ne_zero.2 (hne _ (d2 u hu)).symm
        rw [Complex.exp_sub, Complex.exp_sub, Complex.exp_pi_mul_I, heℓ _ (d1 u hu), heℓ _ (d2 u hu)]
        simp only [← hxy]
        rw [← neg_sub (y u) (y a), neg_div, div_self h4]; norm_num)
      (x := r₁) (y := r₀) ⟨by linarith, h1b⟩ ⟨ha0, by linarith⟩
    have h4 := congrArg Complex.im h3
    simp only [Complex.sub_im] at h4
    linarith
  have h01 : r₀ ≤ r₁ := by linarith
  have I2 : Icc r₀ r₁ ⊆ Icc a b := Icc_subset_Icc ha0.le h1b.le
  -- the same angle as a turn
  have e6 : (ℓ (a, r₁)).im - (ℓ (a, r₀)).im = (turn y r₀ r₁ (y a)).im := by
    have h3 : LiftOn y r₀ r₁ (y a) (fun u => ℓ (a, u)) := by
      have d2 : ∀ u ∈ Icc r₀ r₁, (a, u) ∈ Dom a b := fun u hu => ⟨le_rfl, ha0.trans_le hu.1,
        hu.2.trans h1b.le, by show u - a < _; linarith [hu.2]⟩
      exact ⟨hℓ.comp (by fun_prop) d2, fun u hu => heℓ _ (d2 u hu)⟩
    rw [h3.turn_eq h01, Complex.sub_im]
  -- outside points
  have e7 : ∀ q ∈ ball (y a) ρ, q ∈ outer (y '' Icc a b) → (G q).im = 0 → (G q).re < 0 →
      (turn y r₀ r₁ q).im = hf e (P - G q) - Λ q (y r₁) + Λ q (y r₀) := by
    intro q q1 q2 q3 q4
    have hoff : ∀ t ∈ Icc a b, y t ≠ q := fun t ht h => by
      obtain ⟨U, h3, -, h4, -⟩ := q2
      exact h3 h4 ⟨t, ht, h⟩
    obtain ⟨L, hL⟩ := exists_liftOn hab.le hy hoff
    have h3 := hL.turn_eq hab.le
    rw [turn_outer hab.le hy hxy q2] at h3
    have key : ∀ c d, c ≤ d → Icc c d ⊆ Icc a b → (∀ u ∈ Icc c d, y u ∈ ball (y a) ρ ∧ 0 ≤ -e.sign * (G (y u)).im) →
        ∃ j : ℤ, ∀ u ∈ Icc c d, (L u).im + Λ q (y u) = hf e (G (y u) - G q) + fullTurn * j := by
      intro c d hcd hs hu
      have hyc := hy.mono hs
      have hcl : ∀ u ∈ Icc c d, G (y u) - G q ∈ Cl e := fun u h => cl_sub (hu u h).2 q3 fun h' =>
        hoff u (hs h) (hc.inj (hu u h).1 q1 h')
      exact lift_const (B := fun u => G (y u) - G q) isPreconnected_Icc ⟨c, le_rfl, hcd⟩
        ((Complex.continuous_im.comp_continuousOn (hL.1.mono hs)).add
          (hc.lift.comp (continuousOn_const.prodMk hyc) fun u h => ⟨q1, (hu u h).1, (hoff u (hs h)).symm⟩))
        ((hf_cont e).comp ((hc.cont.comp hyc fun u h => (hu u h).1).sub continuousOn_const) hcl)
        (fun u h => hc.add q1 (hu u h).1 (hoff u (hs h)).symm (hL.2 u (hs h)))
        (fun u h => hf_arg e (hcl u h).2)
    obtain ⟨c₀, hc₀⟩ := key a r₀ ha0.le I0 fun u hu => ⟨(A0 u hu).1, by rw [(A0 u hu).2.1, mul_zero]⟩
    obtain ⟨c₁, hc₁⟩ := key r₁ b h1b.le I1 A1
    have h4 := hc₀ a ⟨le_rfl, ha0.le⟩
    have h5 := hc₁ b ⟨h1b.le, le_rfl⟩
    have h6 := hc₀ r₀ ⟨ha0.le, le_rfl⟩
    have h7 := hc₁ r₁ ⟨le_rfl, h1b.le⟩
    have h8 : L b = L a := (sub_eq_zero.1 h3.symm)
    rw [h8, ← hxy, h4] at h5
    rw [hf_pos e (by rw [Complex.sub_im, g0', q3, sub_zero]) (by rw [Complex.sub_re]; linarith)] at h6
    rw [(hL.mono I2).turn_eq h01, Complex.sub_im]
    linarith
  -- pass to the base point
  have e8 : (turn y r₀ r₁ (y a)).im = hf e P - Λ (y a) (y r₁) + Λ (y a) (y r₀) := by
    let A : Set ℂ := {q | q ∈ ball (y a) ρ ∧ q ∈ outer (y '' Icc a b) ∧ (G q).im = 0 ∧ (G q).re < 0}
    have hcl : y a ∈ closure A := Metric.mem_closure_iff.2 fun ε hε => by
      obtain ⟨q, q1, q2⟩ := hq (min ε ρ) (lt_min hε hc.pos)
      exact ⟨q, ⟨ball_subset_ball (min_le_right _ _) q1, q2⟩, by
        rw [dist_comm]; exact (mem_ball.1 q1).trans_le (min_le_left _ _)⟩
    have hbot : (𝓝[A] (y a)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
    have y0 : y r₀ ≠ y a := (hne (a, r₀) ⟨le_rfl, ha0, by show r₀ ≤ b; linarith, by show r₀ - a < _; linarith⟩).symm
    have y1 : y r₁ ≠ y a := (hne _ (hRD m11)).symm
    have t1 : Tendsto (fun q => (turn y r₀ r₁ q).im) (𝓝[A] (y a)) (𝓝 (turn y r₀ r₁ (y a)).im) :=
      ((Complex.continuous_im.tendsto _).comp (turn_cont h01 (hy.mono I2) fun t ht h => by
        have := hne (a, t) ⟨le_rfl, ha0.trans_le ht.1, ht.2.trans h1b.le, by show t - a < _; linarith [ht.2]⟩
        exact this h.symm)).mono_left nhdsWithin_le_nhds
    have tG : Tendsto G (𝓝[A] (y a)) (𝓝 0) := by
      have := (hc.cont.continuousAt hball).tendsto
      rw [hc.zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    have tL : ∀ w ∈ ball (y a) ρ, w ≠ y a → Tendsto (fun q => Λ q w) (𝓝[A] (y a)) (𝓝 (Λ (y a) w)) := fun w hw hwa => by
      have hop : IsOpen {z : ℂ × ℂ | z.1 ∈ ball (y a) ρ ∧ z.2 ∈ ball (y a) ρ ∧ z.1 ≠ z.2} :=
        (isOpen_ball.preimage continuous_fst).inter ((isOpen_ball.preimage continuous_snd).inter
          (isOpen_ne_fun continuous_fst continuous_snd))
      have hmem : (y a, w) ∈ {z : ℂ × ℂ | z.1 ∈ ball (y a) ρ ∧ z.2 ∈ ball (y a) ρ ∧ z.1 ≠ z.2} :=
        ⟨hxb, hw, hwa.symm⟩
      have := (hc.lift.continuousAt (hop.mem_nhds hmem)).tendsto
      have h3 : Tendsto (fun q : ℂ => (q, w)) (𝓝 (y a)) (𝓝 (y a, w)) :=
        (Continuous.prodMk_left w).tendsto _
      exact (this.comp h3).mono_left nhdsWithin_le_nhds
    have tH : Tendsto (fun q => hf e (P - G q)) (𝓝[A] (y a)) (𝓝 (hf e P)) := by
      refine ((hf_cont e) P hP0).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
      · simpa using tendsto_const_nhds (x := P).sub tG
      · filter_upwards [self_mem_nhdsWithin] with q hqA
        refine cl_sub (A1 r₁ ⟨le_rfl, h1b.le⟩).2 hqA.2.2.1 fun h => ?_
        obtain ⟨U, h3, -, h4, -⟩ := hqA.2.1
        exact h3 h4 ⟨r₁, ⟨by linarith, h1b.le⟩, hc.inj (A1 r₁ ⟨le_rfl, h1b.le⟩).1 hqA.1 h⟩
    refine tendsto_nhds_unique t1 (Tendsto.congr' ?_ ((tH.sub (tL _ (A1 r₁ ⟨le_rfl, h1b.le⟩).1 y1)).add
      (tL _ (A0 r₀ ⟨ha0.le, le_rfl⟩).1 y0)))
    filter_upwards [self_mem_nhdsWithin] with q hqA
    exact (e7 q hqA.1 hqA.2.1 hqA.2.2.1 hqA.2.2.2).symm
  have s1 := hc.symm (y a) hxb (y r₁) (A1 r₁ ⟨le_rfl, h1b.le⟩).1 (hne _ (hRD m11))
  have s0 := hc.symm (y a) hxb (y r₀) (A0 r₀ ⟨ha0.le, le_rfl⟩).1
    (hne (a, r₀) ⟨le_rfl, ha0, by show r₀ ≤ b; linarith, by show r₀ - a < _; linarith⟩)
  rw [← hxy] at e1 e4
  have hπ := Real.pi_pos
  have f1 : fullTurn * (k : ℝ) = fullTurn * m := by linarith
  have f2 : fullTurn * ((n : ℝ) - m) = fullTurn * (-e.sign) := by
    have : fullTurn * e.sign = 2 * (e.sign * π) := by unfold fullTurn; ring
    have h3 : fullTurn * ((n : ℝ) - m) = fullTurn * n - fullTurn * m := by ring
    have h4 : fullTurn * (-e.sign) = -(fullTurn * e.sign) := by ring
    rw [h3, h4, this]
    linarith
  have hT : fullTurn ≠ 0 := by unfold fullTurn; positivity
  push_cast
  exact mul_left_cancel₀ hT f2

end IGBlueprint.Lib.N29_13Fin
