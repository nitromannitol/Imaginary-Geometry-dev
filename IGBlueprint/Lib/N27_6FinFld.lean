import IGBlueprint.Lib.N27_6FinReg

/-!
# Node 27.6: the field along the corridor to the wall

`wW b ρ`: the chordal word with one force point `b` right of the start. `wall_lim`: the boundary value at the wall of the
conditional mean with the additive term of the tip chart. `corridor_field`: the field read along the corridor is comparable
with the chordal field of the word whose height at the target is this value.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Real

namespace IGBlueprint.Lib.N27_6Fin

open IGBlueprint LQGMetric IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N24_3Fin IGBlueprint.Lib.N2_2Integrand
open IGBlueprint.Lib.N27_3Fin (Tip)
open IGBlueprint.Lib.N27_1Fin hiding argOf_diff argOf_arg argOf_im Wall
open IGBlueprint.Lib.N27_5Fin (tmG)

/-! ### The word -/

theorem one_get (b ρ : ℝ) (i : Fin (Word.one .right b ρ).right.length) : (Word.one .right b ρ).right.get i = (b, ρ) := by
  have hi : i = ⟨0, by simp [Word.one, Side.select]⟩ := Fin.ext (by have := i.2; simp [Word.one, Side.select] at this; omega)
  rw [hi]; simp [Word.one, Side.select]

theorem one_clear (b ρ : ℝ) : Clear (Word.one .right b ρ) b :=
  ⟨fun i => i.elim0, fun i => (congrArg Prod.fst (one_get b ρ i)).ge⟩

/-- The height of the word beyond the mark. -/
theorem one_target {b ρ : ℝ} (k : ℝ) (hb : 0 < b) {x : ℝ} (hx : b < x) :
    (Word.one .right b ρ).heights k x = lam k * (1 + ρ) ∧ x ∉ (Word.one .right b ρ).marks := by
  have hx0 : ¬ x < 0 := by linarith
  have hL : ∀ i, (Word.one .right b ρ).xR i = b := fun i => congrArg Prod.fst (one_get b ρ i)
  have hρ : ∀ i, (Word.one .right b ρ).ρR i = ρ := fun i => congrArg Prod.snd (one_get b ρ i)
  constructor
  · unfold Word.heights InteractingSLE.forceBoundaryData
    rw [ite_eq_right hx0]
    have e1 : (Finset.univ.filter fun i => (Word.one .right b ρ).xR i ≤ x) = Finset.univ :=
      Finset.filter_eq_self.2 fun i _ => by rw [hL]; exact hx.le
    rw [e1, Finset.sum_congr rfl fun i _ => hρ i, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    have : (Word.one .right b ρ).right.length = 1 := by simp [Word.one, Side.select]
    rw [this]; simp only [lam, InteractingSLE.sleLambda, one_smul]
  · rintro (h | ⟨i, h⟩ | ⟨i, h⟩)
    · exact hx0 (by linarith)
    · exact i.elim0
    · rw [hL] at h; linarith

/-! ### The additive term at the wall -/

variable {K : Set ℂ} {o : Opening} {W : WallCollar} {x : ℝ} {A : Set ℂ} {G k₀ Q : ℂ → ℂ} {δ : ℝ} {ℓ₁ ℓ₂ ℓ₃ : ℂ → ℂ}

theorem harmonic_tmG (C : Tip K o G k₀ δ) (L : Logs o G k₀ δ ℓ₁ ℓ₂ ℓ₃) (p : Seed) : Harmonic H (tmG p K ℓ₁ ℓ₂ ℓ₃) := by
  intro u hu
  have h1 := N4_1.harmonicOnNhd_lift N27_1Fin.isOpen_H C.phys_diff (C.aC_lift L) u hu
  have h2 := (C.phiL_diff L).analyticAt (N27_1Fin.isOpen_H.mem_nhds hu)
  have h3 := ((h1.const_smul (c := -chi p.q)).sub (h2.harmonicAt_im.const_smul (c := p.A))).sub
    (h2.harmonicAt_re.const_smul (c := p.b))
  exact h3

/-- The number of turns of the logarithm between the tip and the branch of the collar. -/
theorem CorW.exists_log (C : CorW K o W x A G k₀ Q δ) (L : Logs o G k₀ δ ℓ₁ ℓ₂ ℓ₃) {U : Window}
    (hW : bankChart (points U) W.r W.f) (hbc : ContinuousOn W.branch (halfDisk W.r))
    (hba : ∀ z ∈ halfDisk W.r, ArgOf (W.branch z) (W.f z)) : ∃ n : ℤ, ∀ u ∈ H, phiL K ℓ₁ u =
      ((Real.log ‖phys K o (G u)‖ : ℝ) : ℂ) + (W.branch (rW K o G W u) : ℝ) * Complex.I + n * (2 * π * Complex.I) := by
  have w := C.wall hW
  have hne : ∀ u ∈ H, phys K o (G u) ≠ 0 := fun u hu => by
    rw [← (w.mem u hu).2]; exact (hba _ (w.mem u hu).1).1
  have hpc : ContinuousOn (fun u => phys K o (G u)) H := C.tip.phys_diff.continuousOn
  obtain ⟨-, n, -, hn⟩ := N27_5FinHR.turns C.tip L (Φ := fun u => phys K o (G u)) (fun u _ => rfl) (C.tip.aC_lift L)
    (Λ := fun u => ((Real.log ‖phys K o (G u)‖ : ℝ) : ℂ) + (W.branch (rW K o G W u) : ℝ) * Complex.I)
    ((Complex.continuous_ofReal.comp_continuousOn (hpc.norm.log fun u hu => norm_ne_zero_iff.2 (hne u hu))).add
      ((Complex.continuous_ofReal.comp_continuousOn (hbc.comp w.diff.continuousOn fun u hu => (w.mem u hu).1)).mul
        continuousOn_const)) fun u hu => by
      beta_reduce
      rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (norm_pos_iff.2 (hne u hu))]
      have := (hba _ (w.mem u hu).1).2
      rw [(w.mem u hu).2] at this
      exact this.symm
  exact ⟨n, hn⟩

theorem odd_zero {r : ℝ} {g : ℂ → ℝ} (h : oddAcross r g) {y : ℝ} (hy : y ∈ Ioo (-r) r) :
    Tendsto g (𝓝[halfDisk r] (y : ℂ)) (𝓝 0) := by
  obtain ⟨u, hu, he, ho⟩ := h
  have hyb : (y : ℂ) ∈ ball (0 : ℂ) r := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; exact abs_lt.2 hy
  have h0 : u y = 0 := by
    have := ho y hyb
    rw [show star (y : ℂ) = y from Complex.conj_ofReal y] at this
    linarith
  have h1 := (hu.continuousOn.continuousAt (isOpen_ball.mem_nhds hyb)).tendsto
  rw [h0] at h1
  exact (h1.mono_left nhdsWithin_le_nhds).congr' (eventually_mem_nhdsWithin.mono fun z hz => he hz)

/-- **The boundary value at the wall.** -/
theorem CorW.wall_lim (C : CorW K o W x A G k₀ Q δ) {U : Window} {p : Seed} {m : ℂ → ℝ} (hW : W.good p U m)
    {a : ℂ → ℝ} {n₁ n₂ : ℤ} (ha : ∀ t ∈ Ioo (1 - δ) (1 + δ), Tendsto a (𝓝[H] (t : ℂ)) (𝓝 0))
    (h1 : ∀ u ∈ H, aC K ℓ₁ ℓ₂ ℓ₃ u = W.arg (rW K o G W u) + a u + n₁ * fullTurn)
    (h2 : ∀ u ∈ H, phiL K ℓ₁ u = ((Real.log ‖phys K o (G u)‖ : ℝ) : ℂ) + (W.branch (rW K o G W u) : ℝ) * Complex.I +
      n₂ * (2 * π * Complex.I)) {g : ℂ → ℝ} {t : ℝ} (ht : t ∈ Ioo (1 - δ) (1 + δ))
    (hg : Tendsto (fun u => g (phys K o (G u)) - m (phys K o (G u))) (𝓝[H] (t : ℂ)) (𝓝 0)) :
    Tendsto (fun u => g (phys K o (G u)) + tmG p K ℓ₁ ℓ₂ ℓ₃ u) (𝓝[H] (t : ℂ))
      (𝓝 (W.value - fullTurn * (chi p.q * n₁ + p.A * n₂))) := by
  obtain ⟨y, hy, -, hl⟩ := C.rW_lim hW.1 ht
  have h3 := (odd_zero hW.2.2.2.2.2.2 hy).comp hl
  have h4 := ((h3.add hg).sub ((ha t ht).const_mul (chi p.q))).add_const
    (W.value - fullTurn * (chi p.q * n₁ + p.A * n₂))
  have e0 : (0 : ℝ) + 0 - chi p.q * 0 + (W.value - fullTurn * (chi p.q * n₁ + p.A * n₂)) =
    W.value - fullTurn * (chi p.q * n₁ + p.A * n₂) := by ring
  rw [e0] at h4
  refine h4.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  have e1 : (phiL K ℓ₁ u).im = W.branch (rW K o G W u) + n₂ * fullTurn := by
    rw [h2 u hu]; simp [fullTurn]
  have e2 : (phiL K ℓ₁ u).re = Real.log ‖phys K o (G u)‖ := by rw [h2 u hu]; simp
  have e3 := ((C.wall hW.1).mem u hu).2
  simp only [Function.comp]
  unfold tmG WallCollar.correction
  rw [h1 u hu, e1, e2, e3, show p.σ = chi p.q from rfl]
  ring

/-- **The comparison of the field along the corridor with the chordal field.** -/
theorem corridor_field {e : PlaneRay} {T τ : ℝ} (hg : e.geometricTo T) (hτ : τ ≤ T)
    {U : Window} (hadm : ZBAdmissible U) {p : Seed} (hp : p.good) {m : ℂ → ℝ} (hW : W.good p U m)
    (C : CorW (e.trace τ) o W x A G k₀ Q δ) (L : Logs o G k₀ δ ℓ₁ ℓ₂ ℓ₃)
    (ho : o.a.w = -e.U τ) (hX : e.X τ ∈ Ioo 0 (2 * π)) {a : ℂ → ℝ} {n₁ n₂ : ℤ}
    (ha : ∀ t ∈ Ioo (1 - δ) (1 + δ), Tendsto a (𝓝[H] (t : ℂ)) (𝓝 0))
    (h1 : ∀ u ∈ H, aC (e.trace τ) ℓ₁ ℓ₂ ℓ₃ u = W.arg (rW (e.trace τ) o G W u) + a u + n₁ * fullTurn)
    (h2 : ∀ u ∈ H, phiL (e.trace τ) ℓ₁ u = ((Real.log ‖phys (e.trace τ) o (G u)‖ : ℝ) : ℂ) +
      (W.branch (rW (e.trace τ) o G W u) : ℝ) * Complex.I + n₂ * (2 * π * Complex.I))
    {V : Window} (hV : points V = points U \ e.trace τ) {g : ℂ → ℝ} (hgh : Harmonic (points V) g)
    (hg0 : ∀ t ∈ Ioo (-δ) δ, Tendsto (fun u => g (phys (e.trace τ) o (G u)) -
        e.extMean p τ (phys (e.trace τ) o (G u))) (𝓝[H] (t : ℂ)) (𝓝 0))
    (hg1 : ∀ t ∈ Ioo (1 - δ) (1 + δ), Tendsto (fun u => g (phys (e.trace τ) o (G u)) -
        m (phys (e.trace τ) o (G u))) (𝓝[H] (t : ℂ)) (𝓝 0))
    {b ρ : ℝ} (hb : 0 < b) (hb1 : b < 1)
    (hρ : lam p.q * (1 + ρ) = W.value - fullTurn * (chi p.q * n₁ + p.A * n₂)) :
    ∃ r₀ > 0, r₀ ≤ δ ∧ r₀ ≤ b ∧ b + r₀ ≤ 1 ∧ ∀ Ω r, Obs Ω r → 0 < r → r < r₀ →
      Equivalent ((gffLaw V g).map (pullAdd (win Ω) (fun u => phys (e.trace τ) o (G u))
          (tmG p (e.trace τ) ℓ₁ ℓ₂ ℓ₃)))
        (((Word.one .right b ρ).field p.q).map (restrictField (win Ω))) := by
  obtain ⟨ε, hε, hεδ, htip⟩ := tip_limG hg hτ C.tip L hp ho hX
  have hδ := C.tip.chart.pos
  set r₀ := min (ε / 2) (min (b / 2) ((1 - b) / 2)) with hr₀
  have c1 : r₀ ≤ ε / 2 := min_le_left _ _
  have c2 : r₀ ≤ b / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have c3 : r₀ ≤ (1 - b) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hr₀0 : 0 < r₀ := lt_min (by linarith) (lt_min (by linarith) (by linarith))
  refine ⟨r₀, hr₀0, by linarith, by linarith, by linarith, fun Ω r hΩ hr hrr => ?_⟩
  have hfit := C.fitsR L hW.1 hadm hΩ hr (by linarith) hV
  refine comparison_add (C := corR (e.trace τ) o G Ω (aC (e.trace τ) ℓ₁ ℓ₂ ℓ₃)) (w := Word.one .right b ρ) (q := p.q)
    hfit hgh (harmonic_tmG C.tip L p) fun y hy => ?_
  refine ⟨r₀, hr₀0, fun t ht => ?_⟩
  have hy' : (y : ℂ) ∈ closure Ω := by
    have : (y : ℂ) ∈ closure (points (win Ω)) := hy
    rwa [hΩ.pts] at this
  rcases hΩ.real y hy' with h | h
  · have h' := abs_le.1 h
    have t1 : t ∈ Ioo (-ε) ε := ⟨by linarith [ht.1, h'.1], by linarith [ht.2, h'.2]⟩
    have a1 := hg0 t ⟨by linarith [t1.1], by linarith [t1.2]⟩
    have a2 := htip t t1
    have a3 := (one_clear b ρ).mean_tip p.q t ⟨by linarith [ht.1, h'.1], by linarith [ht.2, h'.2]⟩
    have a4 := (a1.add a2).add a3
    simp only [add_zero] at a4
    refine a4.congr fun u => ?_
    show _ = g (phys (e.trace τ) o (G u)) + tmG p (e.trace τ) ℓ₁ ℓ₂ ℓ₃ u - (Word.one .right b ρ).mean p.q u
    have : lam p.q - 2 * lam p.q / π * u.arg = π / √p.q - 2 / √p.q * u.arg := by
      unfold lam InteractingSLE.sleLambda
      have := Real.pi_pos.ne'
      field_simp
    rw [this]; ring
  · have h' := abs_le.1 h
    have t1 : t ∈ Ioo (1 - δ) (1 + δ) := ⟨by linarith [ht.1, h'.1], by linarith [ht.2, h'.2]⟩
    have a1 := C.wall_lim (p := p) hW ha h1 h2 t1 (hg1 t t1)
    obtain ⟨b1, b2⟩ := one_target (ρ := ρ) p.q hb (x := t) (by linarith [ht.1, h'.1])
    have a3 := (mean_ext (Word.one .right b ρ) p.q).2.2 t b2
    rw [show InteractingSLE.forceBoundaryData p.q (Word.one .right b ρ).ρL (Word.one .right b ρ).ρR
      (Word.one .right b ρ).xL (Word.one .right b ρ).xR t = (Word.one .right b ρ).heights p.q t from rfl, b1, hρ] at a3
    have a4 := a1.sub a3
    rw [sub_self] at a4
    exact a4

end IGBlueprint.Lib.N27_6Fin
