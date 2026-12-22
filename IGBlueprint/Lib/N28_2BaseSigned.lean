import IGBlueprint.Lib.N28_2LoopChart
import IGBlueprint.Lib.N28_2ContactDefs
import IGBlueprint.Lib.N28_2PlaneReg
import IGBlueprint.Lib.N27_4_HistRead

/-! Node 28.2, `height_of_base`: the two readings of the ray at the base of a simple loop meet
with the side in which the loop is run, and with one whole turn of difference. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N28_2.Corner

open InteractingSLE.WangWu IGBlueprint.Lib.N28_2

theorem cis_sign_full {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) : cis (σ * fullTurn) = 1 := by
  rcases hσ with rfl | rfl
  · rw [one_mul, cis_full]
  · have h1 := N27_3.cis_fullTurn (-1)
    rw [show (-1 : ℝ) * fullTurn = fullTurn * ((-1 : ℤ) : ℝ) by push_cast; ring, h1]

theorem argOf_neg_one {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (m : ℤ) :
    ArgOf (-(σ * π) - fullTurn * m) (-1 : ℂ) := by
  have h1 : cis (-(σ * π)) = -1 := by
    rcases hσ with rfl | rfl
    · rw [one_mul, ← conj_cis, cis, Complex.exp_pi_mul_I]; simp
    · rw [show -(-1 * π) = π by ring, cis, Complex.exp_pi_mul_I]
  have h2 := N27_3.cis_fullTurn (-m)
  refine ⟨by simp, ?_⟩
  rw [show -(σ * π) - fullTurn * m = -(σ * π) + fullTurn * ((-m : ℤ) : ℝ) by push_cast; ring,
    N27_3.cis_add, h1, h2]
  simp

/-- The base of the loop, for two readings of the same curve whose arguments differ by the
winding of the loop. -/
theorem base_signed {A B : Passage} {η : ℝ → ℂ} {c u t : ℝ} (k : ℝ) {j : ℝ}
    (hη : Continuous η) (hcu : c < u) (h : u < t) (hl : η u = η t)
    (hpA : A.pos = η) (hlA : ∀ s, A.localArc s) (hpB : B.pos = η) (hlB : ∀ s, B.localArc s)
    (hAB : ∀ s s', B.arg s s' = A.arg s s' + fullTurn * j)
    {G : ℂ ≃ₜ ℂ} {T : ℂ → ℂ → ℝ} {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (hT : PairLift univ G T)
    (hG : ∀ s ∈ Icc u t, G (cis (σ * tm u t s)) = η s)
    (hin : ∀ v ∈ Ioo c u, η v ∈ G '' ball 0 1) (hj : j = -σ) {e : Side} (he : e.sign = σ) :
    A.signed B k u t e (B.offset - A.offset) := by
  have hTpos := fullTurn_pos
  have hTπ : fullTurn = 2 * π := rfl
  have hπ := Real.pi_pos
  have hπ3 := Real.pi_gt_three
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hu : u ∈ Icc u t := ⟨le_rfl, h.le⟩
  have ht : t ∈ Icc u t := ⟨h.le, le_rfl⟩
  obtain ⟨f, hf⟩ := N27_3.exists_straight (hlA u)
  obtain ⟨hF, hf0, N, hN, hmono, hNim⟩ := id hf
  rw [hpA] at hf0
  simp only [hpA] at hmono hNim
  set g : ℂ ≃ₜ ℂ := G.trans f.F with hg
  have hgv : ∀ z, g z = f.F (G z) := fun z => rfl
  set M : ℂ → ℂ → ℝ := fun z w => T z w + f.L (G z) (G w) with hMdef
  have hM : PairLift univ g M := by
    refine ⟨?_, fun z _ w _ hne => ⟨?_, ?_⟩⟩
    · refine hT.1.add (hF.1.comp (f := fun q : ℂ × ℂ => (G q.1, G q.2)) ?_ ?_)
      · exact ((G.continuous.comp continuous_fst).prodMk
          (G.continuous.comp continuous_snd)).continuousOn
      · exact fun q hq => ⟨mem_univ _, mem_univ _, G.injective.ne hq.2.2⟩
    · exact N27_2.pair_comp hT G.injective.injOn hF (mem_univ w) (mem_univ z) hne.symm
    · show T z w + f.L (G z) (G w) = T w z + f.L (G w) (G z)
      rw [(hT.2 z (mem_univ _) w (mem_univ _) hne).2,
        (hF.2 _ (mem_univ _) _ (mem_univ _) (G.injective.ne hne)).2]
  have hG1 : G 1 = η u := by
    have h1 := hG u hu
    rwa [tm_left, mul_zero, cis_zero'] at h1
  have hg1 : g 1 = 0 := by rw [hgv, hG1, hf0]
  -- the clock of the circle
  set l := (t - u) / fullTurn with hl'
  have hl0 : 0 < l := div_pos (sub_pos.2 h) hTpos
  have hlT : l * fullTurn = t - u := div_mul_cancel₀ _ hTpos.ne'
  obtain ⟨ε, hε, hεN⟩ := Metric.mem_nhds_iff.1 hN
  obtain ⟨δ, hδ, hδ1, hδε, hδc⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ l * δ < ε ∧ l * δ < u - c := by
    have hm : 0 < min ε (u - c) := lt_min hε (sub_pos.2 hcu)
    refine ⟨min 1 (min ε (u - c) / (2 * l)), lt_min one_pos (by positivity), min_le_left _ _, ?_⟩
    have h1 : l * min 1 (min ε (u - c) / (2 * l)) ≤ min ε (u - c) / 2 := by
      calc l * min 1 (min ε (u - c) / (2 * l)) ≤ l * (min ε (u - c) / (2 * l)) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) hl0.le
        _ = min ε (u - c) / 2 := by field_simp
    exact ⟨by linarith [min_le_left ε (u - c)], by linarith [min_le_right ε (u - c)]⟩
  have huN : u ∈ N := mem_of_mem_nhds hN
  have hout : ∀ ω ∈ Ioo 0 δ, (g (cis (σ * ω))).im = 0 ∧ 0 < (g (cis (σ * ω))).re := by
    intro ω hω
    have h1 : 0 < l * ω := mul_pos hl0 hω.1
    have h2 : l * ω < l * δ := mul_lt_mul_of_pos_left hω.2 hl0
    have h3 : l * ω ≤ l * fullTurn := mul_le_mul_of_nonneg_left (by linarith [hω.2]) hl0.le
    have hs : u + l * ω ∈ Icc u t := ⟨by linarith, by linarith⟩
    have hsN : u + l * ω ∈ N := hεN (by
      rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
    have h4 := hG _ hs
    rw [tm_inv h] at h4
    rw [hgv, h4]
    refine ⟨hNim _ hsN, ?_⟩
    have h5 := hmono huN hsN (by linarith)
    simpa [hf0] using h5
  set ζ : ℝ → ℂ := fun ω => G.symm (η (u + l * ω)) with hζdef
  have hGζ : ∀ ω, G (ζ ω) = η (u + l * ω) := fun ω => G.apply_symm_apply _
  have hζ : Continuous ζ := G.symm.continuous.comp (hη.comp (by fun_prop))
  have hζ0 : ζ 0 = 1 := by
    apply G.injective
    rw [hGζ, mul_zero, add_zero, hG1]
  have hinn : ∀ s ∈ Ico (-δ) 0, ‖ζ s‖ < 1 ∧ (g (ζ s)).im = 0 ∧ (g (ζ s)).re < 0 := by
    intro ω hω
    have h1 : l * ω < 0 := mul_neg_of_pos_of_neg hl0 hω.2
    have h2 : l * -δ ≤ l * ω := mul_le_mul_of_nonneg_left hω.1 hl0.le
    have hsN : u + l * ω ∈ N := hεN (by
      rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
    obtain ⟨z, hz, hGz⟩ := hin (u + l * ω) ⟨by linarith, by linarith⟩
    have h3 : ζ ω = z := G.injective (by rw [hGζ, hGz])
    refine ⟨by rw [h3]; simpa using hz, ?_⟩
    rw [hgv, hGζ]
    refine ⟨hNim _ hsN, ?_⟩
    have h5 := hmono hsN huN (by linarith)
    simpa [hf0] using h5
  obtain ⟨m, hm1, hm2⟩ := circle_corner_side hM hg1 hσ hδ hδ1 hout hζ.continuousOn hζ0 hinn
  obtain ⟨a, ha⟩ := diag_passage hpA hlA h hσ hT hG
  have hE : ∀ w, 0 < w → w < fullTurn → (1 : ℂ) ≠ cis (σ * w) := by
    intro w h0 h1 hne
    have h2 := (argOf_arc hσ h0 (by rw [sub_zero]; exact h1)).1
    rw [mul_zero, cis_zero'] at h2
    exact h2 (sub_eq_zero.2 hne.symm)
  -- the first branch
  have hbr1 : ∀ᶠ s in 𝓝[>] u, f.angle A u s = fullTurn * ((m + a : ℤ) : ℝ) := by
    have h1 : Tendsto (fun s : ℝ => (u, s)) (𝓝[>] u) (𝓝 (u, u)) :=
      ((by fun_prop : Continuous fun s : ℝ => (u, s)).continuousAt).mono_left nhdsWithin_le_nhds
    have h2 : ∀ᶠ s in 𝓝[>] u, tm u t s < δ := by
      have h3 : ∀ᶠ s in 𝓝 u, tm u t s < δ :=
        continuous_tm.continuousAt.eventually_lt continuousAt_const (by rw [tm_left]; exact hδ)
      exact nhdsWithin_le_nhds h3
    filter_upwards [h1.eventually (ha u hu), h2, Ioo_mem_nhdsGT h] with s h3 h4 h5
    have hs : s ∈ Icc u t := ⟨h5.1.le, h5.2.le⟩
    have h6 : 0 < tm u t s := by rw [← tm_left (u := u) (t := t)]; exact tm_lt h h5.1
    have h7 := h3 hu hs h5.1
    have h8 := hm1 _ ⟨h6, h4⟩
    simp only [tm_left, mul_zero, cis_zero'] at h7
    simp only [hMdef] at h8
    rw [hG s hs, hG1] at h8
    unfold Flattening.angle
    rw [hpA]
    push_cast
    linear_combination h7 + h8
  -- the approach to the end of the loop
  have hend : ∀ᶠ s in 𝓝[<] t, s ∈ Ioo u t ∧ (g (cis (σ * tm u t s))).im ≠ 0 ∧
      σ * (σ * (tm u t s / 2 + π / 2) + M 1 (cis (σ * tm u t s)) - fullTurn * m) ∈
        Ioo π fullTurn := by
    have h1 : Tendsto (tm u t) (𝓝[<] t) (𝓝[<] fullTurn) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have h2 := (continuous_tm (u := u) (t := t)).continuousAt (x := t)
        rw [ContinuousAt, tm_right h] at h2
        exact h2.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with s hs
        have h2 := tm_lt h (show s < t from hs)
        rwa [tm_right h] at h2
    filter_upwards [h1.eventually hm2, Ioo_mem_nhdsLT h] with s h2 h3
    exact ⟨h3, h2⟩
  -- the opposite of the image, with its argument
  have hback : ∀ s ∈ Ioo u t, ∀ β,
      σ * (σ * (tm u t s / 2 + π / 2) + M 1 (cis (σ * tm u t s)) - fullTurn * m) = β →
      ArgOf (σ * (β - π)) (-g (cis (σ * tm u t s))) := by
    intro s hs β hβ
    have h0 : 0 < tm u t s := by rw [← tm_left (u := u) (t := t)]; exact tm_lt h hs.1
    have h1 : tm u t s < fullTurn := by rw [← tm_right h]; exact tm_lt h hs.2
    have h2 := argOf_image hM hσ h0 (by rw [sub_zero]; exact h1)
    rw [mul_zero, cis_zero', hg1, sub_zero] at h2
    have h3 := N27_2.arg_mul h2 (argOf_neg_one hσ m)
    rw [mul_neg_one] at h3
    convert h3 using 1
    linear_combination (-σ) * hβ +
      (σ * (tm u t s / 2 + π / 2) + M 1 (cis (σ * tm u t s)) - fullTurn * m) * hσ2
  have hbr2 : ∀ᶠ s in 𝓝[<] t, f.angle B s t =
      Flattening.halfArg e (-f.F (B.pos s)) + fullTurn * ((m + a : ℤ) : ℝ) := by
    have h1 : Tendsto (fun s : ℝ => (s, t)) (𝓝[<] t) (𝓝 (t, t)) :=
      ((by fun_prop : Continuous fun s : ℝ => (s, t)).continuousAt).mono_left nhdsWithin_le_nhds
    filter_upwards [h1.eventually (ha t ht), hend] with s h3 h4
    obtain ⟨h5, him, hβ⟩ := h4
    have hs : s ∈ Icc u t := ⟨h5.1.le, h5.2.le⟩
    have h0 : 0 < tm u t s := by rw [← tm_left (u := u) (t := t)]; exact tm_lt h h5.1
    have h01 : tm u t s < fullTurn := by rw [← tm_right h]; exact tm_lt h h5.2
    have h6 := h3 hs ht h5.2
    simp only [tm_right h, cis_sign_full hσ] at h6
    have h7 := hback s h5 _ rfl
    set β := σ * (σ * (tm u t s / 2 + π / 2) + M 1 (cis (σ * tm u t s)) - fullTurn * m) with hβd
    have h8 : |σ * (β - π)| < π := by
      rw [abs_lt]
      rcases hσ with h9 | h9 <;> rw [h9] <;> constructor <;> linarith [hβ.1, hβ.2]
    have hgs : g (cis (σ * tm u t s)) = f.F (η s) := by rw [hgv, hG s hs]
    have h9 := N27_4.arg_of_argOf h7 h8
    rw [hpB, N27_2.halfArg_eq e (by rw [Complex.neg_im, neg_ne_zero, ← hgs]; exact him), ← hgs, h9]
    unfold Flattening.angle
    rw [hAB, hpB]
    have h10 := (hT.2 1 (mem_univ _) _ (mem_univ _) (hE _ h0 h01)).2
    have h11 : f.L (η s) (η t) = f.L (G 1) (G (cis (σ * tm u t s))) := by
      rw [hG s hs, hG1, hl]
      refine (hF.2 _ (mem_univ _) _ (mem_univ _) fun hne => ?_).2
      rw [← hG s hs, ← hl, ← hG1] at hne
      exact hE _ h0 h01 (G.injective hne).symm
    have hMv : M 1 (cis (σ * tm u t s)) =
        T 1 (cis (σ * tm u t s)) + f.L (G 1) (G (cis (σ * tm u t s))) := rfl
    rw [hMv] at hβd
    rw [h11, hj]
    push_cast
    rw [← h10] at h6
    linear_combination h6 - σ * hβd - (σ * (tm u t s / 2 + π / 2) +
      (T 1 (cis (σ * tm u t s)) + f.L (G 1) (G (cis (σ * tm u t s)))) - fullTurn * m) * hσ2
      - (σ / 2) * hTπ
  have hhe : ∀ᶠ s in 𝓝[<] t, 0 < f.height e B s := by
    filter_upwards [hend] with s h4
    obtain ⟨h5, him, hβ⟩ := h4
    have hs : s ∈ Icc u t := ⟨h5.1.le, h5.2.le⟩
    have h7 := hback s h5 _ rfl
    set β := σ * (σ * (tm u t s / 2 + π / 2) + M 1 (cis (σ * tm u t s)) - fullTurn * m) with hβd
    have hgs : g (cis (σ * tm u t s)) = f.F (η s) := by rw [hgv, hG s hs]
    have h8 := argOf_im h7
    have h9 : 0 < Real.sin (β - π) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [hβ.1]) (by linarith [hβ.2])
    have h10 : 0 < ‖-g (cis (σ * tm u t s))‖ := norm_pos_iff.2 h7.1
    unfold Flattening.height
    rw [hpB, he, ← hgs]
    rw [Complex.neg_im] at h8
    have h11 : σ * Real.sin (σ * (β - π)) = Real.sin (β - π) := by
      rcases hσ with h12 | h12 <;> rw [h12]
      · rw [one_mul, one_mul]
      · rw [neg_one_mul (β - π), Real.sin_neg]; ring
    have h12 : -σ * (g (cis (σ * tm u t s))).im =
        ‖-g (cis (σ * tm u t s))‖ * Real.sin (β - π) := by
      rw [← h11]; linear_combination σ * h8
    rw [h12]
    exact mul_pos h10 h9
  refine ⟨⟨hlA u, hlB t, by rw [hpA, hpB, hl]⟩, f, hf,
    ⟨hhe.mono fun _ h => h.le, hhe.frequently⟩, m + a, m + a, ⟨hbr1, hbr2⟩, ?_⟩
  rw [sub_self, Int.cast_zero, zero_mul, add_zero]

/-! ### The readings of the ray in two sheets -/

theorem deck_sub (j : ℤ) (a b : ℂ) : deck j a - deck j b = a - b := by
  unfold deck; ring

theorem im_deck (j : ℤ) (a : ℂ) : (deck j a).im = a.im + fullTurn * j := by
  simp [deck]

theorem logSecants_deck (I : Set ℝ) (v : ℝ → ℂ) (j : ℤ) :
    logSecants I (deck j ∘ v) = logSecants I v := by
  unfold logSecants liftedSecants
  simp only [Function.comp_apply, deck_sub]

theorem expTurn_deck (j : ℤ) (a b : ℂ) :
    expTurn (deck j a) (deck j b) = expTurn a b + fullTurn * j := by
  have h : deck j a = deck j b ↔ a = b := by
    constructor
    · intro h
      have := deck_sub j a b
      rw [h, sub_self] at this
      exact sub_eq_zero.1 this.symm
    · rintro rfl; rfl
  unfold expTurn
  rw [deck_sub, im_deck]
  simp only [h]
  ring

theorem strand_arg (p : Seed) (x : PlanePair p) (i j j' : ℤ) (s t : ℝ) :
    (strand p x i j').arg s t = (strand p x i j).arg s t + fullTurn * ((j' : ℝ) - j) := by
  have key : ∀ n : ℤ, (strand p x i n).arg s t =
      logSecants {t | Ray.live (around ⊤ 0) (x.1.addIndex i).sequence t}
        (Ray.logPath (around ⊤ 0) (x.1.addIndex i).sequence) s t +
      expTurn (Ray.logPath (around ⊤ 0) (x.1.addIndex i).sequence s)
        (Ray.logPath (around ⊤ 0) (x.1.addIndex i).sequence t) + fullTurn * n := by
    intro n
    show logSecants _ (deck n ∘ Ray.logPath (around ⊤ 0) (x.1.addIndex i).sequence) s t +
      expTurn (deck n _) (deck n _) = _
    rw [logSecants_deck, expTurn_deck, add_assoc]
  rw [key j, key j']; ring

theorem strand_offset (p : Seed) (x : PlanePair p) (i j j' : ℤ) :
    (strand p x i j').offset - (strand p x i j).offset = ((j : ℝ) - j') * p.r := by
  show (-0 * p.σ - (j' : ℝ) * p.r) - (-0 * p.σ - (j : ℝ) * p.r) = _
  ring

/-- At the base of the loop the two strands of a contact meet with the side of the loop. -/
theorem base_of_contact {F : Frame} {p : Seed} {x : PlanePair p} {y : N27_5.Draw} {t : ℝ}
    (hr : PlaneReg p x) (hl : N29_1.LogProps x.1) (hc : Continuous x.1.tipLog)
    (hz : F.l.z = 0) (K : ContactData F p x y t) :
    ∃ e : Side, K.A.signed K.B p.q K.u t e (e.sign * p.r) := by
  obtain ⟨hcu, hcl, hinj⟩ := K.before
  have h : K.u < t := hcl.1
  have hexp : ∀ s, Complex.exp (x.1.tipLog s) = x.1.η s := fun s =>
    N29_1.exp_tipLog (hl.tip s) (hl.ne s)
  obtain ⟨G, T, σ, hσ, hT, hG, hGb⟩ := exists_loop_chart h hr.cont.continuousOn hcl.2.1 hcl.2.2.1
  have hwind := winding (v := x.1.tipLog) h hσ hT hG (by rw [hGb]; exact zero_mem_jordanIn hcl)
    hc.continuousOn fun s _ => hexp s
  have hmark : ∀ (n : ℤ) (v : ℝ), F.l.marked ⊤ (x.1.addIndex K.i).sequence v n →
      F.l.log (x.1.η v) = deck (K.i + n) (x.1.tipLog v) := by
    intro n v hm
    change F.l.log (Ray.atPoint ⊤ F.l.z _ v) = deck n (Ray.logPath (around ⊤ F.l.z) _ v) at hm
    rwa [hz, hr.point, N29_1.around_top_zero, N29_1.logPath_sequence hl.toTipProps,
      N29_1.deck_deck] at hm
  have h0 := hmark _ _ (K.mark₀ K.u K.u_mem')
  have h1 := hmark _ _ (K.mark₁ t ⟨K.hb.2.le, K.htS.le⟩)
  have hm : (F.m 0 : ℝ) - F.m 1 = σ := by
    rw [hcl.2.1, h1] at h0
    have h2 := congrArg Complex.im h0
    rw [im_deck, im_deck] at h2
    push_cast at h2
    refine mul_left_cancel₀ fullTurn_pos.ne' ?_
    linear_combination hwind - h2
  obtain ⟨e, he⟩ : ∃ e : Side, e.sign = σ := by
    rcases hσ with rfl | rfl
    · exact ⟨.right, rfl⟩
    · exact ⟨.left, rfl⟩
  have hA := hr.strand K.i (F.m 0)
  have hB := hr.strand K.i (F.m 1)
  have h3 := base_signed (A := K.A) (B := K.B) p.q (j := (F.m 1 : ℝ) - F.m 0) hr.cont hcu h
    hcl.2.1 hA.2.1 hA.2.2 hB.2.1 hB.2.2 (strand_arg p x K.i (F.m 0) (F.m 1)) hσ hT hG
    (fun v hv => by rw [hGb]; exact past_mem_jordanIn K.before hv) (by linarith) he
  rw [strand_offset p x K.i (F.m 0) (F.m 1), hm] at h3
  exact ⟨e, by rw [he]; exact h3⟩

end IGBlueprint.Lib.N28_2.Corner
