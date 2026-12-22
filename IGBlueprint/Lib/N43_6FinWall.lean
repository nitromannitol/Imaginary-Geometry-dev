import IGBlueprint.Lib.N43_6FinDefs
import IGBlueprint.Lib.N27_1FinComp
import IGBlueprint.Lib.N27_1FinZ

/-!
# Node 43.6: the corridor to a wall of any height in the landing window

The two statements of 27.1 which depend on the height of the wall, for the word `w0 d (ρ + 4)` with the single force `ρ`:
`corridor_comp` (the field along the corridor against the chordal field) and `chord_event` (the reference chord lands). The
proofs are those of `N27_1FinComp.lean` and `N27_1FinZ.lean`; there `ρ = k - 4`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Real

namespace IGBlueprint.Lib.N43_6Fin

open IGBlueprint LQGMetric IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N24_3Fin IGBlueprint.Lib.N2_2Integrand
open IGBlueprint.Lib.N27_1Fin hiding corridor_comp chord_event

local notation "I" => unitInterval

/-- The height of the word with the force `k - 4` at the target, for the variance `q`. -/
theorem target (e : Side) (k q : ℝ) {x : ℝ} (hx : |x - e.sign| < 1 / 2) :
    (w0 e k).heights q x = e.sign * (lam q * (k - 3)) ∧ x ∉ (w0 e k).marks := by
  have h1 := abs_lt.1 hx
  cases e
  · have hx0 : x < 0 := by simp only [Side.sign] at h1; linarith [h1.2]
    have hget : ∀ i : Fin (w0 .left k).left.length, (w0 .left k).left.get i = (-1 / 2, k - 4) := fun i => by
      have hi : i = ⟨0, by simp [w0, Word.one, Side.select]⟩ := Fin.ext (by have := i.2; simp [w0, Word.one, Side.select] at this; omega)
      rw [hi]; simp [w0, Word.one, Side.select, Side.sign]
    have hL : ∀ i, (w0 .left k).xL i = -1 / 2 := fun i => congrArg Prod.fst (hget i)
    have hρ : ∀ i, (w0 .left k).ρL i = k - 4 := fun i => congrArg Prod.snd (hget i)
    constructor
    · unfold Word.heights InteractingSLE.forceBoundaryData
      rw [ite_eq_left hx0]
      have e1 : (Finset.univ.filter fun i => x < (w0 .left k).xL i) = Finset.univ :=
        Finset.filter_eq_self.2 fun i _ => by rw [hL]; simp only [Side.sign] at h1; linarith [h1.2]
      rw [e1, Finset.sum_congr rfl fun i _ => hρ i, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      have : (w0 .left k).left.length = 1 := by simp [w0, Word.one, Side.select]
      rw [this]; simp only [Side.sign, lam, InteractingSLE.sleLambda, one_smul]; ring
    · rintro (h | ⟨i, h⟩ | ⟨i, h⟩)
      · linarith
      · rw [hL] at h; simp only [Side.sign] at h1; linarith [h1.2]
      · exact i.elim0
  · have hx0 : ¬ x < 0 := by simp only [Side.sign] at h1; linarith [h1.1]
    have hget : ∀ i : Fin (w0 .right k).right.length, (w0 .right k).right.get i = (1 / 2, k - 4) := fun i => by
      have hi : i = ⟨0, by simp [w0, Word.one, Side.select]⟩ := Fin.ext (by have := i.2; simp [w0, Word.one, Side.select] at this; omega)
      rw [hi]; simp [w0, Word.one, Side.select, Side.sign]
    have hL : ∀ i, (w0 .right k).xR i = 1 / 2 := fun i => congrArg Prod.fst (hget i)
    have hρ : ∀ i, (w0 .right k).ρR i = k - 4 := fun i => congrArg Prod.snd (hget i)
    constructor
    · unfold Word.heights InteractingSLE.forceBoundaryData
      rw [ite_eq_right hx0]
      have e1 : (Finset.univ.filter fun i => (w0 .right k).xR i ≤ x) = Finset.univ :=
        Finset.filter_eq_self.2 fun i _ => by rw [hL]; simp only [Side.sign] at h1; linarith [h1.1]
      rw [e1, Finset.sum_congr rfl fun i _ => hρ i, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      have : (w0 .right k).right.length = 1 := by simp [w0, Word.one, Side.select]
      rw [this]; simp only [Side.sign, lam, InteractingSLE.sleLambda, one_smul]; ring
    · rintro (h | ⟨i, h⟩ | ⟨i, h⟩)
      · exact hx0 (by simp only [Side.sign] at h1; linarith [h1.1])
      · exact i.elim0
      · rw [hL] at h; simp only [Side.sign] at h1; linarith [h1.1]

/-- **The comparison of the physical field along the corridor with the chordal field.** -/
theorem corridor_comp {k ρ : ℝ} (hk : flowing k) {e : PlaneRay} {T τ : ℝ} (hg : e.geometricTo T) (hτ : τ ≤ T)
    {U : Window} (hUp : points U = {z | -1 < z.im}) (hadm : ZBAdmissible U) (d : Side)
    {p : Seed} (hp : Flat p) (hpk : p.q = k) {o : Opening} {G k₀ Q : ℂ → ℂ} {δ : ℝ}
    (C : Corr (e.trace τ) o d.sign G k₀ Q δ) {ℓ₁ ℓ₂ ℓ₃ : ℂ → ℂ} (L : Logs o G k₀ δ ℓ₁ ℓ₂ ℓ₃)
    (ho : o.a.w = -e.U τ) (hX : e.X τ ∈ Ioo 0 (2 * π))
    (hn : ∀ x ∈ Ioo (d.sign - δ) (d.sign + δ),
      Tendsto (aC (e.trace τ) ℓ₁ ℓ₂ ℓ₃) (𝓝[H] (x : ℂ)) (𝓝 (d.sign * fullTurn)))
    {A : Window} (hA : points A = points U \ e.trace τ) {g : ℂ → ℝ} (hgh : Harmonic (points A) g)
    (hg0 : ∀ x ∈ Ioo (-δ) δ, Tendsto (fun u => g (phys (e.trace τ) o (G u)) -
        e.extMean p τ (phys (e.trace τ) o (G u))) (𝓝[H] (x : ℂ)) (𝓝 0))
    (hg1 : ∀ x ∈ Ioo (d.sign - δ) (d.sign + δ), Tendsto (fun u => g (phys (e.trace τ) o (G u)) -
        wallH k d ρ) (𝓝[H] (x : ℂ)) (𝓝 0)) :
    ∃ r₀ > 0, ∀ r, 0 < r → r < r₀ →
      Equivalent ((gffLaw A g).map (coordField (win (Rg d.sign r)) (fun u => phys (e.trace τ) o (G u))
          (aC (e.trace τ) ℓ₁ ℓ₂ ℓ₃) (chi k)))
        (((w0 d (ρ + 4)).field k).map (restrictField (win (Rg d.sign r)))) := by
  have hs := sign_cases d
  obtain ⟨ε, hε, hεδ, htip⟩ := C.tip_lim hg hτ L hp ho hX
  have hδ := C.chart.pos
  set r₀ := min (ε / 2) (1 / 8) with hr₀
  have hr₀0 : 0 < r₀ := lt_min (by linarith) (by norm_num)
  refine ⟨r₀, hr₀0, fun r hr hrr => ?_⟩
  have hrε : r < ε / 2 := hrr.trans_le (min_le_left _ _)
  have hr8 : r < 1 / 8 := hrr.trans_le (min_le_right _ _)
  have hfit := corridor_fits C L hs hr hUp hadm (by linarith) hA
  refine N25_6Fin.corridors k hk (corW (e.trace τ) o G d.sign r (aC (e.trace τ) ℓ₁ ℓ₂ ℓ₃)) A (w0 d (ρ + 4)) g
    hfit (w0_ready d (ρ + 4)).1 hgh fun x hx => ?_
  refine ⟨r₀, hr₀0, fun t ht => ?_⟩
  have ht1 : r₀ ≤ ε / 2 := min_le_left _ _
  have ht2 : r₀ ≤ 1 / 8 := min_le_right _ _
  rcases contacts_cases hs hr hx with h | h
  · have h' := abs_le.1 h
    have t1 : t ∈ Ioo (-ε) ε := ⟨by linarith [ht.1, h'.1], by linarith [ht.2, h'.2]⟩
    have a1 := hg0 t ⟨by linarith [t1.1], by linarith [t1.2]⟩
    have a2 := htip t t1
    have a3 := (w0_clear d (ρ + 4)).mean_tip k t ⟨by linarith [ht.1, h'.1], by linarith [ht.2, h'.2]⟩
    have a4 := (a1.add a2).add a3
    simp only [add_zero] at a4
    refine a4.congr fun u => ?_
    show _ = g (phys (e.trace τ) o (G u)) - chi k * aC (e.trace τ) ℓ₁ ℓ₂ ℓ₃ u - (w0 d (ρ + 4)).mean k u
    rw [hpk, show p.σ = chi k from by rw [← hpk]; rfl]
    have : lam k - 2 * lam k / π * u.arg = π / √k - 2 / √k * u.arg := by
      unfold lam InteractingSLE.sleLambda
      have := Real.pi_pos.ne'
      field_simp
    rw [this]; ring
  · have h' := abs_le.1 h
    have t1 : t ∈ Ioo (d.sign - δ) (d.sign + δ) := ⟨by linarith [ht.1, h'.1], by linarith [ht.2, h'.2]⟩
    have a1 := hg1 t t1
    have a2 := (hn t t1).const_mul (chi k)
    obtain ⟨b1, b2⟩ := target d (ρ + 4) k (x := t) (by
      rw [abs_lt]; exact ⟨by linarith [ht.1, h'.1], by linarith [ht.2, h'.2]⟩)
    have a3 := (mean_ext (w0 d (ρ + 4)) k).2.2 t b2
    rw [show InteractingSLE.forceBoundaryData k (w0 d (ρ + 4)).ρL (w0 d (ρ + 4)).ρR (w0 d (ρ + 4)).xL (w0 d (ρ + 4)).xR t =
      (w0 d (ρ + 4)).heights k t from rfl, b1] at a3
    have a4 := ((a1.sub a2).sub a3).add_const (wallH k d ρ)
    have e0 : 0 - chi k * (d.sign * fullTurn) - d.sign * (lam k * (ρ + 4 - 3)) + wallH k d ρ = 0 := by
      have h1 := period_eq hk.1
      unfold period at h1
      unfold fullTurn wallH
      linear_combination (-d.sign) * h1
    rw [e0] at a4
    refine a4.congr fun u => ?_
    show _ = g (phys (e.trace τ) o (G u)) - chi k * aC (e.trace τ) ℓ₁ ℓ₂ ℓ₃ u - (w0 d (ρ + 4)).mean k u
    ring

/-- **The landing event of the reference chord.** -/
theorem chord_event {k ρ : ℝ} (hk : flowing k) (hρ : ρ ∈ Ioo (crit k) (avoid k)) (d : Side) {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) :
    ∃ Z : Set Curve, MeasurableSet Z ∧ chordal k (w0 d (ρ + 4)) Z ≠ 0 ∧ ∀ c ∈ Z, c.Simple ∧ c.start = pt 0 ∧
      ∃ t ∈ Ioc (0 : ℝ) 1, ∃ x : ℝ, |x - d.sign| < ε ∧ c.run t = pt x ∧
        ∀ u ∈ Ioo 0 t, ∃ z ∈ Rg d.sign r, c.run u = pt z := by
  have hs := sign_cases d
  set ε' := min ε (1 / 2) with hε'
  have hε0 : 0 < ε' := lt_min hε (by norm_num)
  set J : Set ℝ := Ioo (d.sign - ε') (d.sign + ε') with hJ
  have hJabs : ∀ x ∈ J, |x - d.sign| < ε' := fun x hx => abs_lt.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hhalf : ∀ x ∈ J, |x - d.sign| < 1 / 2 := fun x hx => (hJabs x hx).trans_le (min_le_right _ _)
  set O : Set ℂ := Rg d.sign r ∪ ball ((0 : ℝ) : ℂ) (min r 1) ∪ ball (d.sign : ℂ) (min r 1) with hO
  have hm : 0 < min r 1 := lt_min hr one_pos
  have hOo : IsOpen O := ((isOpen_Rg _ _).union isOpen_ball).union isOpen_ball
  have hOH : ∀ z ∈ O, 0 < z.im → z ∈ Rg d.sign r := by
    rintro z ((hz | hz) | hz) hz'
    · exact hz
    · exact (halfdisc_Rg (s := d.sign) (r := r)).1 ⟨hz', hz⟩
    · exact (halfdisc_Rg (s := d.sign) (r := r)).2 ⟨hz', hz⟩
  obtain ⟨a, ha, ha0, ha1, htr⟩ := bow_crosscut hs
  have hcum := w0_cum d (ρ + 4)
  have hopen : OpenReading (w0 d (ρ + 4)) d J ρ := by
    refine ⟨isOpen_Ioo, isConnected_Ioo (by linarith), fun x hx => ?_, fun x hx => (hcum.2.2 _ ?_).trans (by ring)⟩
    · have h1 := abs_lt.1 (hhalf x hx)
      show 0 < d.sign * x
      rcases hs with h2 | h2 <;> rw [h2] at h1 ⊢ <;> linarith [h1.1, h1.2]
    · have h1 := abs_lt.1 (hhalf x hx)
      rw [le_abs]
      rcases hs with h2 | h2 <;> rw [h2] at h1
      · left; linarith [h1.1]
      · right; linarith [h1.2]
  have h54 := IGBlueprint.n5_4 k (w0 d (ρ + 4)) hk (w0_ready d (ρ + 4)) d J ρ hopen
    (Set.disjoint_left.2 fun x hx => (target d (ρ + 4) k (hhalf x hx)).2)
    hρ a ha ha0
    (by rw [ha1]; exact ⟨d.sign, ⟨by linarith, by linarith⟩, rfl⟩) (pt '' O) univ
    ((OnePoint.isOpenEmbedding_coe (X := ℂ)).isOpenMap O hOo)
    (fun p hp => by
      rcases htr p hp with rfl | rfl | ⟨t, ht, rfl⟩
      · exact ⟨0, Or.inl (Or.inr (by rw [Complex.ofReal_zero]; exact mem_ball_self hm)), rfl⟩
      · exact ⟨_, Or.inr (mem_ball_self hm), rfl⟩
      · exact ⟨_, Or.inl (Or.inl (bow_mem hs hr ht)), rfl⟩) univ_mem
  obtain ⟨B, hBm, hB, hB0⟩ := h54
  have hae : ∀ᵐ c ∂chordal k (w0 d (ρ + 4)), c.Simple ∧ c.start = pt 0 := by
    have h1 := N8_1Fin.ae_simple (s := d) ⟨hk.1, hk.2.le⟩ (w0_ready d (ρ + 4))
      (fun r _ => by rw [hcum.1]; norm_num)
    have h2 := N4_1.ae_paired_geom hk.1 (w0_ready d (ρ + 4)).1
    have h3 : ∀ᵐ c ∂(paired k (w0 d (ρ + 4))).map Prod.fst, c.start = pt 0 :=
      (ae_map_iff measurable_fst.aemeasurable (N4_3Start.measurableSet_start (pt 0))).2
        (h2.mono fun x hx => hx.1)
    rw [N15_6.paired_fst hk.1 (w0_ready d (ρ + 4)).1] at h3
    exact h1.and h3
  set N := toMeasurable (chordal k (w0 d (ρ + 4))) {c | ¬ (c.Simple ∧ c.start = pt 0)}
  have hN : chordal k (w0 d (ρ + 4)) N = 0 := by rw [measure_toMeasurable]; exact ae_iff.1 hae
  refine ⟨B \ N, hBm.diff (measurableSet_toMeasurable _ _), ?_, fun c hc => ?_⟩
  · rw [measure_sdiff_null hN]; exact hB0.ne'
  · have h1 : c.Simple ∧ c.start = pt 0 := by
      by_contra h2; exact hc.2 (subset_toMeasurable _ _ h2)
    obtain ⟨t, ht, ⟨x, hx, hxt⟩, h2, -, h3⟩ := hB hc.1
    refine ⟨h1.1, h1.2, t, ht, x, (hJabs x hx).trans_le (min_le_left _ _), hxt.symm, fun u hu => ?_⟩
    obtain ⟨z, hz, hz'⟩ := h3 hcum.2.1 ⟨u, hu, rfl⟩
    obtain ⟨z₂, hz₂, hz₂'⟩ := h2 ⟨u, Ioo_subset_Icc_self hu, rfl⟩
    have h4 : z₂ = z := OnePoint.coe_injective (hz₂'.trans hz'.symm)
    exact ⟨z, hOH z (h4 ▸ hz₂) hz, hz'.symm⟩

end IGBlueprint.Lib.N43_6Fin
