import IGBlueprint.Lib.N62_8FinBkRead
import IGBlueprint.Lib.N27_6FinSec
import IGBlueprint.Lib.N27_3FinArg

/-!
# Node 62.8: the heights at the bank of a slit, in all side charts

`Slit.banked`: a passage whose first piece is the slit `γ`, with the wall readings on both banks of the slit chart, has the
flow line heights at every inner time (`Banked`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Real

namespace IGBlueprint.Lib.N62_8Fin

open IGBlueprint IGBlueprint.Lib.N27_4Fin IGBlueprint.Lib.N59_2Fin
open QuantumZipper (Hbar)

theorem base_ball (r : ℝ) : base r = ball ((0 : ℝ) : ℂ) r ∩ Hc := by
  ext z; rw [Complex.ofReal_zero]; exact ⟨fun h => ⟨mem_ball_zero_iff.2 h.2, h.1⟩, fun h => ⟨h.2, mem_ball_zero_iff.1 h.1⟩⟩

theorem half_eq (r : ℝ) : halfDisk r = ball ((0 : ℝ) : ℂ) r ∩ H := by
  rw [Complex.ofReal_zero]; exact inter_comm _ _

theorem mem_base {r x : ℝ} (hx : x ∈ Ioo (-r) r) : (x : ℂ) ∈ base r :=
  ⟨le_of_eq (Complex.ofReal_im x).symm, by rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_lt.2 hx⟩

theorem half_base {r : ℝ} : halfDisk r ⊆ base r := fun _ hz => ⟨le_of_lt hz.1, mem_ball_zero_iff.1 hz.2⟩

theorem half_mono {r r' : ℝ} (h : r' ≤ r) : halfDisk r' ⊆ halfDisk r := fun _ hz => ⟨hz.1, ball_subset_ball h hz.2⟩

theorem base_mono' {r r' : ℝ} (h : r' ≤ r) : base r' ⊆ base r := fun _ hz => ⟨hz.1, hz.2.trans_le h⟩

theorem half_open (r : ℝ) : IsOpen (halfDisk r) := isOpen_uh.inter isOpen_ball

theorem half_convex (r : ℝ) : Convex ℝ (halfDisk r) := (convex_halfSpace_im_gt 0).inter (convex_ball _ _)

theorem base_convex (r : ℝ) : Convex ℝ (base r) := by
  have : base r = {z : ℂ | 0 ≤ z.im} ∩ ball 0 r := by
    ext z; exact ⟨fun h => ⟨h.1, mem_ball_zero_iff.2 h.2⟩, fun h => ⟨h.1, mem_ball_zero_iff.1 h.2⟩⟩
  rw [this]; exact (convex_halfSpace_im_ge 0).inter (convex_ball _ _)

theorem half_nonempty {r : ℝ} (hr : 0 < r) : (halfDisk r).Nonempty := by
  refine ⟨((r / 2 : ℝ) : ℂ) * Complex.I, ?_, ?_⟩
  · show 0 < (((r / 2 : ℝ) : ℂ) * Complex.I).im
    simp [hr]
  · rw [mem_ball_zero_iff, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos] <;> linarith

theorem base_minus {r : ℝ} {z : ℂ} (hz : z ∈ base r) : IsPreconnected (base r \ {z}) := by
  rcases hz.1.eq_or_lt with h | h
  · refine (half_convex r).isPreconnected.subset_closure (fun w hw => ⟨half_base hw, ?_⟩)
      (sdiff_subset.trans fun w hw => N27_6Fin.mem_clHalf hw.1 hw.2)
    rintro rfl
    exact lt_irrefl (0 : ℝ) (by simpa [← h] using (show (0 : ℝ) < w.im from hw.1))
  · obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 (half_open r) z ⟨h, mem_ball_zero_iff.2 hz.2⟩
    exact InteractingSLE.isPreconnected_diff_singleton_of_ball_subset (base_convex r).isPreconnected hε
      (hb.trans half_base)

theorem pair_base {r : ℝ} (hr : 0 < r) {W : ℂ → ℂ} {L M : ℂ → ℂ → ℝ} (hL : PairLift (base r) W L)
    (hM : PairLift (base r) W M) {z w z' w' : ℂ} (hz : z ∈ base r) (hw : w ∈ base r) (hzw : z ≠ w)
    (hz' : z' ∈ base r) (hw' : w' ∈ base r) (hzw' : z' ≠ w') : L z w - M z w = L z' w' - M z' w' :=
  pair_const (fun _ h => base_minus h) (fun a b => by
    obtain ⟨v, hv, h⟩ := open_avoid (half_open r) (half_nonempty hr) a b
    exact ⟨v, half_base hv, h⟩) hL hM z hz w hw hzw z' hz' w' hw' hzw'

/-- A small half disc of a side chart avoids the arc. -/
theorem small_disc {p : Passage} {σ : Side} {u τ r : ℝ} {Φ : ℂ → ℂ} {L : ℂ → ℂ → ℝ} {α : ℂ → ℝ} {ρ : ℝ → ℝ}
    (hτ : τ ∈ Ioo 0 u) (sc : SideChart p σ τ r Φ L α ρ) (hc : ContinuousOn p.pos (Icc 0 u)) (hi : InjOn p.pos (Icc 0 u))
    (hup : 0 < (p.pos τ).im) :
    ∃ r₂ ∈ Ioc 0 r, (∀ x ∈ Ioo (-r₂) r₂, ρ x ∈ Ioo 0 u) ∧ ∀ z ∈ halfDisk r₂, 0 < (Φ z).im ∧ Φ z ∉ p.pos '' Icc 0 u := by
  have hr := sc.pos
  have h0m : (0 : ℝ) ∈ Ioo (-r) r := ⟨by linarith, hr⟩
  have hc0 : ContinuousAt ρ 0 := sc.time.continuousAt (Ioo_mem_nhds (by linarith) hr)
  obtain ⟨r₁, hr₁, h1⟩ := Metric.eventually_nhds_iff.1 (hc0.eventually (by rw [sc.at_]; exact Ioo_mem_nhds hτ.1 hτ.2))
  set s := min r r₁ / 2 with hs
  have hs0 : 0 < s := by positivity
  have s1 : s < r := by have := min_le_left r r₁; linarith
  have s2 : s < r₁ := by have := min_le_right r r₁; linarith
  have hρs : ∀ x ∈ Icc (-s) s, ρ x ∈ Ioo 0 u := fun x hx => h1 (by
    rw [Real.dist_eq, sub_zero]; exact (abs_le.2 hx).trans_lt s2)
  have hIs : Icc (-s) s ⊆ Ioo (-r) r := fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  -- the times of the chart are a neighbourhood
  obtain ⟨a, b, hab, hcov⟩ : ∃ a b, τ ∈ Ioo a b ∧ Ioo a b ⊆ ρ '' Icc (-s) s := by
    have m1 := sc.mono (hIs ⟨le_rfl, by linarith⟩) h0m (neg_lt_zero.2 hs0)
    have m2 := sc.mono h0m (hIs ⟨by linarith, le_rfl⟩) hs0
    have hcs := sc.time.mono hIs
    simp only [sc.at_] at m1 m2
    cases σ with
    | left =>
      simp only [Side.opp, Side.sign, one_mul] at m1 m2
      exact ⟨ρ (-s), ρ s, ⟨m1, m2⟩, Ioo_subset_Icc_self.trans (intermediate_value_Icc (by linarith) hcs)⟩
    | right =>
      simp only [Side.opp, Side.sign, neg_mul, one_mul, neg_lt_neg_iff] at m1 m2
      exact ⟨ρ s, ρ (-s), ⟨m2, m1⟩, Ioo_subset_Icc_self.trans (intermediate_value_Icc' (by linarith) hcs)⟩
  have hK : IsClosed (p.pos '' (Icc 0 u \ Ioo a b)) :=
    ((isCompact_Icc.diff isOpen_Ioo).image_of_continuousOn (hc.mono sdiff_subset)).isClosed
  have hτK : p.pos τ ∉ p.pos '' (Icc 0 u \ Ioo a b) := by
    rintro ⟨t, ht, h⟩
    exact ht.2 (hi ht.1 (Ioo_subset_Icc_self hτ) h ▸ hab)
  have hΦ0 : Φ 0 = p.pos τ := by
    have := (sc.mem 0 h0m).2; rwa [Complex.ofReal_zero, sc.at_] at this
  have h0b : (0 : ℂ) ∈ base r := by simpa using mem_base h0m
  have h2 : ∀ᶠ z in 𝓝[base r] (0 : ℂ), 0 < (Φ z).im ∧ Φ z ∉ p.pos '' (Icc 0 u \ Ioo a b) := by
    have h3 := (sc.cont 0 h0b).tendsto
    rw [hΦ0] at h3
    exact (h3.eventually (isOpen_uh.mem_nhds hup)).and (h3.eventually (hK.isOpen_compl.mem_nhds hτK))
  obtain ⟨r₃, hr₃, h3⟩ := Metric.mem_nhdsWithin_iff.1 h2
  refine ⟨min s r₃, ⟨by positivity, (min_le_left _ _).trans s1.le⟩, fun x hx => hρs x ⟨?_, ?_⟩, fun z hz => ?_⟩
  · linarith [hx.1, min_le_left s r₃]
  · linarith [hx.2, min_le_left s r₃]
  · have hzr : z ∈ base r := half_base (half_mono ((min_le_left _ _).trans s1.le) hz)
    obtain ⟨h4, h5⟩ := h3 ⟨ball_subset_ball (min_le_right _ _) hz.2, hzr⟩
    refine ⟨h4, ?_⟩
    rintro ⟨t, ht, h⟩
    by_cases htab : t ∈ Ioo a b
    · obtain ⟨x, hx, rfl⟩ := hcov htab
      rw [← (sc.mem x (hIs hx)).2] at h
      have h6 := sc.inj (mem_base (hIs hx)) hzr h
      have h7 : (0 : ℝ) < z.im := hz.1
      rw [← h6, Complex.ofReal_im] at h7
      exact lt_irrefl _ h7
    · exact h5 ⟨t, ⟨ht, htab⟩, h⟩

theorem side_const {f : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ) (hf : ContinuousOn f (Ioo (-δ) δ)) (h : ∀ x ∈ Ioo (-δ) δ, f x ≠ 0) :
    ∃ e : Side, ∀ x ∈ Ioo (-δ) δ, 0 < e.sign * f x := by
  have hc := (isPreconnected_Ioo.image f hf).ordConnected
  have h0 : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨by linarith, hδ⟩
  rcases lt_or_gt_of_ne (h 0 h0) with h1 | h1
  · refine ⟨.left, fun x hx => ?_⟩
    simp only [Side.sign]
    by_contra h2
    obtain ⟨y, hy, h3⟩ := hc.out (mem_image_of_mem f h0) (mem_image_of_mem f hx) ⟨h1.le, by linarith⟩
    exact h y hy h3
  · refine ⟨.right, fun x hx => ?_⟩
    simp only [Side.sign]
    by_contra h2
    obtain ⟨y, hy, h3⟩ := hc.out (mem_image_of_mem f hx) (mem_image_of_mem f h0) ⟨by linarith, h1.le⟩
    exact h y hy h3

variable {F : ℂ → ℂ} {β : ℂ → ℝ} {A B : ℝ}

/-- **The heights at the bank of a slit.** -/
theorem Slit.banked {p : Passage} {u τ : ℝ} (hu : 0 < u) (hτ : τ ∈ Ioo 0 u)
    (S : Slit (fun s => p.pos (u * s)) F β A B) (ha : liftedSecants (Icc 0 u) p.pos p.arg)
    (h0 : ∀ t ∈ Ioc 0 u, p.arg 0 t = (p.pos t).arg) {h : HField} {k : ℝ}
    (hr : ∀ e c T, Bank (fun s => p.pos (u * s)) F e c T →
      boundaryValue (coordField hWin F β (chi k) h) {x | e.sign * x ∈ Ioo 0 c} (e.sign * lam k + p.offset)) :
    Banked k h p τ := by
  intro σ r Φ L α ρ sc _
  have hun := hu.ne'
  have hdiv : ∀ t ∈ Icc 0 u, t / u ∈ Icc (0 : ℝ) 1 ∧ u * (t / u) = t := fun t ht =>
    ⟨⟨div_nonneg ht.1 hu.le, (div_le_one hu).2 ht.2⟩, by field_simp⟩
  have hdiv' : ∀ t ∈ Ioo 0 u, t / u ∈ Ioo (0 : ℝ) 1 := fun t ht => ⟨div_pos ht.1 hu, (div_lt_one hu).2 ht.2⟩
  have hc : ContinuousOn p.pos (Icc 0 u) := by
    refine (S.cont.comp (f := fun t => t / u) (by fun_prop) fun t ht => (hdiv t ht).1).congr fun t ht => ?_
    simp only [Function.comp_apply, (hdiv t ht).2]
  have hi : InjOn p.pos (Icc 0 u) := fun s hs t ht hst => by
    have := S.inj (hdiv s hs).1 (hdiv t ht).1 (by simp only [(hdiv s hs).2, (hdiv t ht).2, hst])
    rw [← (hdiv s hs).2, this, (hdiv t ht).2]
  have hup : 0 < (p.pos τ).im := by
    have := S.up (τ / u) ⟨(hdiv' τ hτ).1, (hdiv' τ hτ).2.le⟩
    simpa only [(hdiv τ (Ioo_subset_Icc_self hτ)).2] using this
  obtain ⟨r₂, hr₂, hρu, hΦ⟩ := small_disc hτ sc hc hi hup
  have hR : ∀ {δ x : ℝ}, (x : ℂ) ∈ ball ((0 : ℝ) : ℂ) δ ↔ x ∈ Ioo (-δ) δ := fun {δ x} => by
    rw [ofReal_mem_ball, sub_zero, abs_lt]; rfl
  -- the germ
  obtain ⟨G, δ, hδ, hδr, hG, -, hGl, hGf, hGd⟩ := S.flap.collar (ψ := Φ) (p := 0) (r := r₂) hr₂.1
    (by rw [← base_ball]; exact sc.cont.mono (base_mono' hr₂.2))
    (by rw [← half_eq]; exact sc.diff.mono (half_mono hr₂.2))
    (by
      rw [← half_eq]
      rintro z hz
      refine ⟨(hΦ z hz).1, ?_⟩
      rintro ⟨s, hs, e⟩
      exact (hΦ z hz).2 ⟨u * s, ⟨by have := hs.1; positivity, by nlinarith [hs.2]⟩, e⟩)
    (by rw [← half_eq]; exact sc.inj.mono (half_base.trans (base_mono' hr₂.2)))
    (fun y hy hE => by
      have hy' := hR.1 hy
      have h1 := hρu y hy'
      rw [(sc.mem y ⟨by linarith [hy'.1, hr₂.2], by linarith [hy'.2, hr₂.2]⟩).2] at hE
      exact hE.2 ⟨ρ y / u, ⟨(hdiv' _ h1).1, (hdiv' _ h1).2.le⟩, by
        simp only [(hdiv _ (Ioo_subset_Icc_self h1)).2]⟩)
  have hδr' : δ ≤ r := hδr.trans hr₂.2
  have hsm : ∀ x ∈ Ioo (-δ) δ, x ∈ Ioo (-r₂) r₂ ∧ x ∈ Ioo (-r) r := fun x hx =>
    ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, ⟨by linarith [hx.1], by linarith [hx.2]⟩⟩
  have h0δ : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨by linarith, hδ⟩
  have hGF : ∀ z ∈ base δ, F (G z) = Φ z := fun z hz => hGf z (by rw [base_ball] at hz; exact hz.1) hz.1
  have hreal : ∀ x ∈ Ioo (-δ) δ, (G x).im = 0 ∧ F (G x) = p.pos (u * (ρ x / u)) := fun x hx => by
    refine ⟨hG.real x (hR.2 hx), ?_⟩
    rw [hGF x (mem_base hx), (sc.mem x (hsm x hx).2).2, (hdiv _ (Ioo_subset_Icc_self (hρu x (hsm x hx).1))).2]
  -- the bank
  have hGre : ContinuousOn (fun x : ℝ => (G x).re) (Ioo (-δ) δ) :=
    Complex.continuous_re.comp_continuousOn (hG.diff.continuousOn.comp (by fun_prop) fun x hx => hR.2 hx)
  obtain ⟨e, he⟩ := side_const hδ hGre fun x hx =>
    (S.over (hdiv' _ (hρu x (hsm x hx).1)) (hreal x hx).1.ge (hreal x hx).2).2
  obtain ⟨c, T, b⟩ := S.exists_bank e
  have hy : ∀ x ∈ Ioo (-δ) δ, ∃ y ∈ Ioo 0 c, G x = ((e.sign * y : ℝ) : ℂ) ∧ T y = ρ x / u := fun x hx =>
    S.over_bank b (hdiv' _ (hρu x (hsm x hx).1)) (hreal x hx).1 (he x hx) (hreal x hx).2
  have hmono := strictMono_re hG hGd
  rw [zero_sub, zero_add] at hmono
  have hlt : ∀ x ∈ Ioo (-δ) δ, ∀ x' ∈ Ioo (-δ) δ, x < x' → ∀ y ∈ Ioo 0 c, ∀ y' ∈ Ioo 0 c,
      G x = ((e.sign * y : ℝ) : ℂ) → G x' = ((e.sign * y' : ℝ) : ℂ) → e.sign * y < e.sign * y' := by
    intro x hx x' hx' hxx y _ y' _ e1 e2
    have := hmono hx hx' hxx
    simp only [e1, e2, Complex.ofReal_re] at this
    exact this
  have hes : e = σ := by
    have hh : δ / 2 ∈ Ioo (-δ) δ := ⟨by linarith, by linarith⟩
    obtain ⟨y, h1, h2, h3⟩ := hy 0 h0δ
    obtain ⟨y', h1', h2', h3'⟩ := hy _ hh
    have h4 := hlt 0 h0δ _ hh (by positivity) y h1 y' h1' h2 h2'
    have h5 := sc.mono (hsm 0 h0δ).2 (hsm _ hh).2 (show (0 : ℝ) < δ / 2 by positivity)
    have h6 : ∀ {q q' : ℝ}, q ∈ Ioo 0 c → q' ∈ Ioo 0 c → q < q' → T q' < T q := fun hq hq' hqq =>
      b.anti (Ioo_subset_Icc_self hq) (Ioo_subset_Icc_self hq') hqq
    have h7 : ∀ {q q' : ℝ}, q / u < q' / u → q < q' := fun hq => (div_lt_div_iff_of_pos_right hu).1 hq
    cases e <;> cases σ <;> simp only [Side.opp, Side.sign, one_mul, neg_mul, neg_lt_neg_iff] at h4 h5 ⊢
    · have := h6 h1' h1 h4
      rw [h3, h3'] at this
      exact absurd (h7 this) h5.not_gt
    · have := h6 h1 h1' h4
      rw [h3, h3'] at this
      exact absurd (h7 this) h5.not_gt
  subst hes
  -- the lift
  obtain ⟨LF, hLF, hLFd, hLFt⟩ := S.exists_turn b (a := fun s t => p.arg (u * s) (u * t))
    ⟨ha.1.comp (f := fun q : ℝ × ℝ => (u * q.1, u * q.2)) (by fun_prop) fun q hq =>
      ⟨⟨mul_nonneg hu.le hq.1.1, by nlinarith [hq.1.2]⟩, ⟨mul_nonneg hu.le hq.2.1.1, by nlinarith [hq.2.1.2]⟩,
        mul_lt_mul_of_pos_left hq.2.2 hu⟩, fun q hq => ha.2 (u * q.1, u * q.2)
      ⟨⟨mul_nonneg hu.le hq.1.1, by nlinarith [hq.1.2]⟩, ⟨mul_nonneg hu.le hq.2.1.1, by nlinarith [hq.2.1.2]⟩,
        mul_lt_mul_of_pos_left hq.2.2 hu⟩⟩
    (fun t ht => by
      rw [mul_zero]; exact h0 _ ⟨mul_pos hu ht.1, by nlinarith [ht.2]⟩)
  have hcz : cis (-0) = 1 := by unfold cis; simp
  obtain ⟨hN, hNd⟩ := local_lift (W := G) isOpen_ball (convex_ball ((0 : ℝ) : ℂ) δ) hG.diff (β := 0)
    (fun z hz => by rw [hcz, one_mul]; exact hGd z hz)
  simp only [hcz, one_mul, zero_add] at hN hNd
  have hbb : base δ ⊆ ball ((0 : ℝ) : ℂ) δ := by rw [base_ball]; exact inter_subset_left
  have hGm : MapsTo G (base δ) (halfSide e) := fun z hz => by
    rcases hz.1.eq_or_lt with h1 | h1
    · have h2 : z = ((z.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [← h1])
      have h3 : z.re ∈ Ioo (-δ) δ := hR.1 (h2 ▸ hbb hz)
      rw [h2]; exact Or.inr ⟨(hreal _ h3).1, he _ h3⟩
    · exact Or.inl (im_pos_of_re hG hGd (hbb hz) h1)
  have hM := N27_3Fin.pairLift_comp (PairLift.mono' hN hbb) (hG.diff.continuousOn.mono hbb) hLF hGm
  set M : ℂ → ℂ → ℝ := fun z w => (quot G z w).arg + LF (G z) (G w) with hMd
  have hM' : PairLift (base δ) Φ M := ⟨hM.1, fun z hz w hw hzw => by
    have := hM.2 z hz w hw hzw
    simp only [Function.comp_apply, hGF z hz, hGF w hw] at this
    exact this⟩
  have hL' : PairLift (base δ) Φ L := PairLift.mono' sc.pair (base_mono' hδr')
  have hh2 : δ / 2 ∈ Ioo (-δ) δ := ⟨by linarith, by linarith⟩
  have hne2 : ((0 : ℝ) : ℂ) ≠ ((δ / 2 : ℝ) : ℂ) := fun h => by have := Complex.ofReal_injective h; linarith
  obtain ⟨n, hn⟩ := N27_3Fin.argOf_diff (hL'.2 _ (mem_base h0δ) _ (mem_base hh2) hne2).1
    (hM'.2 _ (mem_base h0δ) _ (mem_base hh2) hne2).1
  have hcon : ∀ z ∈ base δ, ∀ w ∈ base δ, z ≠ w → L z w = M z w + n * fullTurn := fun z hz w hw hzw => by
    have := pair_base hδ hL' hM' hz hw hzw (mem_base h0δ) (mem_base hh2) hne2
    linarith
  have hα : ∀ z ∈ halfDisk δ, α z = β (G z) + (Complex.arg (deriv G z) + n * (2 * π)) := by
    intro z hz
    have hzb := hbb (half_base hz)
    have hGz : ContinuousAt G z := hG.diff.continuousOn.continuousAt (isOpen_ball.mem_nhds hzb)
    have h1 : Tendsto G (𝓝[≠] z) (𝓝[≠] (G z)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨hGz.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (isOpen_ball.mem_nhds hzb)] with w hw hwb
      exact (N27_3Fin.pairLift_ne hN hzb hwb (Ne.symm hw)).symm
    have h2 : Tendsto (M z) (𝓝[≠] z) (𝓝 ((deriv G z).arg + β (G z))) :=
      (hNd z hzb).add ((hLFd (G z) (im_pos_of_re hG hGd hzb hz.1)).comp h1)
    have h3 : Tendsto (L z) (𝓝[≠] z) (𝓝 ((deriv G z).arg + β (G z) + n * fullTurn)) := by
      refine (h2.add_const _).congr' ?_
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds ((half_open δ).mem_nhds hz)] with w hw hwb
      exact (hcon z (half_base hz) w (half_base hwb) (Ne.symm hw)).symm
    have h4 := tendsto_nhds_unique (sc.diag z (half_mono hδr' hz)) h3
    rw [h4]; unfold fullTurn; ring
  have hbank : ∀ x ∈ Ioo (-δ) δ, ∀ x' ∈ Ioo (-δ) δ, x < x' →
      bankHeight k p e L ρ x x' = e.sign * lam k + p.offset - chi k * (n * (2 * π)) := by
    intro x hx x' hx' hxx
    obtain ⟨y, h1, h2, h3⟩ := hy x hx
    obtain ⟨y', h1', h2', h3'⟩ := hy x' hx'
    have h4 := hlt x hx x' hx' hxx y h1 y' h1' h2 h2'
    have hxne : (x : ℂ) ≠ x' := fun h => hxx.ne (Complex.ofReal_injective h)
    have h5 : (quot G x x').arg = 0 := by
      have h6 := hmono hx hx' hxx
      have h7 : quot G x x' = ((((G x').re - (G x).re) / (x' - x) : ℝ) : ℂ) := by
        unfold quot
        rw [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_sub]
        congr 2
        · exact Complex.ext (by simp) (by simp [(hreal x' hx').1])
        · exact Complex.ext (by simp) (by simp [(hreal x hx).1])
      rw [h7]
      exact Complex.arg_ofReal_of_nonneg (div_nonneg (sub_nonneg.2 h6.le) (sub_nonneg.2 hxx.le))
    have hs : e.sign * y ≠ e.sign * y' := h4.ne
    have h6 : LF (G x) (G x') = p.arg (min (ρ x) (ρ x')) (max (ρ x) (ρ x')) - e.select 0 π := by
      have t1 : u * T y = ρ x := by rw [h3]; field_simp
      have t2 : u * T y' = ρ x' := by rw [h3']; field_simp
      have h8 := (hLF.2 _ (hGm (mem_base hx)) _ (hGm (mem_base hx'))
        (N27_3Fin.pairLift_ne hN (hR.2 hx) (hR.2 hx') hxne)).2
      have h9 : ∀ {q q' : ℝ}, q ∈ Ioo 0 c → q' ∈ Ioo 0 c → q < q' → u * T q' < u * T q := fun hq hq' hqq =>
        mul_lt_mul_of_pos_left (b.anti (Ioo_subset_Icc_self hq) (Ioo_subset_Icc_self hq') hqq) hu
      cases e with
      | left =>
        have h10 : y' < y := by simp only [Side.sign] at h4; linarith
        have h11 := hLFt y' h1' y h1 h10
        have h12 := h9 h1' h1 h10
        simp only [t1, t2] at h11 h12
        rw [h2, h2', h11, min_eq_left h12.le, max_eq_right h12.le]
      | right =>
        have h10 : y < y' := by simp only [Side.sign] at h4; linarith
        have h11 := hLFt y h1 y' h1' h10
        have h12 := h9 h1 h1' h10
        simp only [t1, t2] at h11 h12
        rw [h8, h2, h2', h11, min_eq_right h12.le, max_eq_left h12.le]
    unfold bankHeight
    rw [hcon _ (mem_base hx) _ (mem_base hx') hxne, hMd]
    simp only [h5, h6]
    unfold fullTurn; ring
  -- the reading
  obtain ⟨Ψ, r₀, ρ₀, hr₀, -, g⟩ := exists_germ hδ hG hGl hGd
  have hJo : IsOpen {x : ℝ | e.sign * x ∈ Ioo 0 c} := isOpen_Ioo.preimage (by fun_prop)
  have hJm : (G ((0 : ℝ) : ℂ)).re ∈ {x : ℝ | e.sign * x ∈ Ioo 0 c} := by
    obtain ⟨y, h1, h2, -⟩ := hy 0 h0δ
    rw [h2, Complex.ofReal_re]
    show e.sign * (e.sign * y) ∈ Ioo 0 c
    rw [← mul_assoc, side_sq, one_mul]; exact h1
  obtain ⟨ε₀, hε₀, hball⟩ := Metric.isOpen_iff.1 hJo _ hJm
  rw [Real.ball_eq_Ioo] at hball
  obtain ⟨r', hr', hv⟩ := germ_read S.plate (hr e c T b) hr₀ g hε₀ hball hδ n (F' := Φ) (L' := α)
    (fun z hz => (hGF z (half_base hz)).symm) hα
  refine ⟨r', ⟨hr'.1, hr'.2.trans hδr'⟩, fun x hx y hy hxy => ?_⟩
  have hs : ∀ x ∈ Ioo (-r') r', x ∈ Ioo (-δ) δ := fun x hx => ⟨by linarith [hx.1, hr'.2], by linarith [hx.2, hr'.2]⟩
  rw [hbank x (hs x hx) y (hs y hy) hxy]
  exact hv

end IGBlueprint.Lib.N62_8Fin
