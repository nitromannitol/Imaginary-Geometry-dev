import IGBlueprint.Lib.N4_1GapCorr
import IGBlueprint.Lib.N4_1RealBranch

/-! # Node 4.1, fact 6 (f): one collar for all times near a given time

`Strip g lo hi O ε C`: `g` is a real injective chart on the open set `O`, which contains the
collar of height `ε` of `[lo, hi]`, with derivative bounds `C` on the collar.

`exists_collar`, `exists_bounds`: near each time a continuous family of charts has collars with
one `ε` and one `C`. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N4_1Gap

open IGBlueprint IGBlueprint.Lib.N4_1 IGBlueprint.Lib.N4_1Parts IGBlueprint.Lib.N4_1Image

structure Strip (g : ℂ → ℂ) (lo hi : ℝ) (O : Set ℂ) (ε C : ℝ) : Prop where
  isOpen : IsOpen O
  diff : DifferentiableOn ℂ g O
  inj : InjOn g O
  real : ∀ x : ℝ, (x : ℂ) ∈ O → (g x).im = 0
  up : ∀ w ∈ O, 0 < w.im → 0 < (g w).im
  mem : ∀ w : ℂ, w.re ∈ Icc lo hi → |w.im| ≤ ε → w ∈ O
  pos : ∀ w : ℂ, w.re ∈ Icc lo hi → |w.im| ≤ ε → 0 < (deriv g w).re
  one : ∀ w : ℂ, w.re ∈ Icc lo hi → |w.im| ≤ ε → ‖deriv g w‖ ≤ C
  two : ∀ w : ℂ, w.re ∈ Icc lo hi → |w.im| ≤ ε → ‖deriv (deriv g) w / deriv g w‖ ≤ C
  jump : ∀ w : ℂ, w.re ∈ Icc lo hi → |w.im| ≤ ε → ∀ v ∈ Icc lo hi, ‖driverCorrection g w v‖ ≤ C
  mono : StrictMonoOn (fun x : ℝ => (g x).re) (Icc lo hi)

section Strip

variable {g : ℂ → ℂ} {lo hi : ℝ} {O : Set ℂ} {ε C : ℝ} (T : Strip g lo hi O ε C)
include T

omit T in
theorem convex_collar (lo hi ε : ℝ) :
    Convex ℝ {w : ℂ | w.re ∈ Icc lo hi ∧ w.im ∈ Icc 0 ε} := by
  have h : {w : ℂ | w.re ∈ Icc lo hi ∧ w.im ∈ Icc 0 ε} =
      Complex.reLm ⁻¹' Icc lo hi ∩ Complex.imLm ⁻¹' Icc 0 ε := by ext; simp
  rw [h]
  exact ((convex_Icc lo hi).linear_preimage _).inter ((convex_Icc 0 ε).linear_preimage _)

omit T in
theorem collar_abs {w : ℂ} (h : w.im ∈ Icc 0 ε) : |w.im| ≤ ε := by rw [abs_of_nonneg h.1]; exact h.2

theorem Strip.val {x : ℝ} (hx : (x : ℂ) ∈ O) : g x = ((g x).re : ℂ) :=
  Complex.ext rfl (by simpa using T.real x hx)

theorem Strip.deriv_val {x : ℝ} (hx : (x : ℂ) ∈ O) : deriv g x = ((deriv g x).re : ℂ) :=
  Complex.ext rfl (by simpa using deriv_real T.isOpen T.diff T.real hx)

/-- A mark shared by the two charts. -/
theorem Strip.mark {z : ℂ} (hz : z.re ∈ Icc lo hi) (h0 : 0 < z.im) (h1 : z.im ≤ ε) {v : ℝ}
    (hv : v ∈ Icc lo hi) :
    |Complex.arg (g z - ((g v).re : ℂ)) - Complex.arg (z - v)| ≤ C * z.im := by
  have hε : 0 ≤ ε := h0.le.trans h1
  have hO : ∀ x ∈ Icc lo hi, (x : ℂ) ∈ O := fun x hx => T.mem x (by simpa using hx) (by simpa)
  refine jump_bound_on_collar (S := {w : ℂ | w.re ∈ Icc lo hi ∧ w.im ∈ Icc 0 ε})
    (J := Icc lo hi) (g := fun x : ℝ => (g x).re) T.isOpen (convex_collar lo hi ε)
    (fun w hw => T.mem w hw.1 (collar_abs hw.2)) T.diff T.inj (fun x hx => T.val (hO x hx)) T.mono
    hv (hO v hv) ⟨(deriv g v).re, T.pos v (by simpa using hv) (by simpa), T.deriv_val (hO v hv)⟩
    (fun w hw _ => hw.1) (fun w hw => hw.2.1)
    (fun w hw h => T.up w (T.mem w hw.1 (collar_abs hw.2)) h)
    ⟨by simpa using hz, by simpa using hε⟩ ⟨hz, h0.le, h1⟩ h0
    (fun w hw => T.jump w hw.1 (collar_abs hw.2) v hv)

theorem Strip.arg_deriv {z : ℂ} (hz : z.re ∈ Icc lo hi) (h0 : 0 < z.im) (h1 : z.im ≤ ε) :
    |Complex.arg (deriv g z)| ≤ C * z.im := by
  have hε : 0 ≤ ε := h0.le.trans h1
  have hb : (z.re : ℂ) ∈ O := T.mem _ (by simpa using hz) (by simpa)
  have h := derivative_jump_bound (S := {w : ℂ | w.re ∈ Icc lo hi ∧ w.im ∈ Icc 0 ε})
    T.isOpen (convex_collar lo hi ε) (fun w hw => T.mem w hw.1 (collar_abs hw.2)) T.diff
    (z := z) (C := C) ⟨by simpa using hz, by simpa using hε⟩ ⟨hz, h0.le, h1⟩ ?_
    (fun w hw => Complex.mem_slitPlane_iff.2 (Or.inl (T.pos w hw.1 (collar_abs hw.2))))
    (fun w hw => T.two w hw.1 (collar_abs hw.2))
  · rwa [abs_of_pos h0] at h
  · rw [T.deriv_val hb, Complex.arg_ofReal_of_nonneg
      (T.pos _ (by simpa using hz) (by simpa)).le]

/-- A point of the collar and its projection to the real line have close images. -/
theorem Strip.near {z : ℂ} (hz : z.re ∈ Icc lo hi) (h0 : 0 < z.im) (h1 : z.im ≤ ε) :
    ‖g z - g z.re‖ ≤ C * z.im := by
  have hε : 0 ≤ ε := h0.le.trans h1
  have h := (convex_collar lo hi ε).norm_image_sub_le_of_norm_hasDerivWithin_le (f := g)
    (f' := deriv g) (C := C) (x := (z.re : ℂ)) (y := z)
    (fun w hw => ((T.diff.differentiableAt (T.isOpen.mem_nhds
      (T.mem w hw.1 (collar_abs hw.2)))).hasDerivAt).hasDerivWithinAt)
    (fun w hw => T.one w hw.1 (collar_abs hw.2)) ⟨by simpa using hz, by simpa using hε⟩
    ⟨hz, h0.le, h1⟩
  have e : z - z.re = (z.im : ℂ) * Complex.I := by apply Complex.ext <;> simp
  rwa [e, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos h0] at h

/-- The image of a point of the collar is over the image interval, up to an error. -/
theorem Strip.over {z : ℂ} (hz : z.re ∈ Icc lo hi) (h0 : 0 < z.im) (h1 : z.im ≤ ε) :
    (g lo).re - C * z.im ≤ (g z).re ∧ (g z).re ≤ (g hi).re + C * z.im ∧ (g z).im ≤ C * z.im := by
  have h := T.near hz h0 h1
  have hb : (z.re : ℂ) ∈ O := T.mem _ (by simpa using hz) (by simpa using h0.le.trans h1)
  have hr := abs_le.1 ((Complex.abs_re_le_norm _).trans h)
  have hi' := (le_abs_self _).trans ((Complex.abs_im_le_norm _).trans h)
  rw [Complex.sub_re] at hr
  rw [Complex.sub_im, T.real _ hb, sub_zero] at hi'
  have hlh : lo ≤ hi := hz.1.trans hz.2
  have m1 : (g lo).re ≤ (g z.re).re := T.mono.monotoneOn (left_mem_Icc.2 hlh) hz hz.1
  have m2 : (g z.re).re ≤ (g hi).re := T.mono.monotoneOn hz (right_mem_Icc.2 hlh) hz.2
  exact ⟨by linarith [hr.1], by linarith [hr.2], hi'⟩

end Strip

/-! ### Uniformity in time -/

section Uniform

variable {f : ℝ≥0 → ℂ → ℂ} {L R : ℝ≥0 → ℝ} {S t₀ : ℝ≥0} {O : Set ℂ} {δ K : ℝ}

theorem exists_collar (hO : IsOpen O) (hδ : 0 < δ) (hL : Continuous L) (hR : Continuous R)
    (ht₀ : t₀ ≤ S) (hin : ∀ x ∈ Icc (L t₀) (R t₀), (x : ℂ) ∈ O) (hLR : L t₀ ≤ R t₀)
    (hp : ∀ x ∈ Icc (L t₀) (R t₀), 0 < (deriv (f t₀) x).re)
    (c1 : ContinuousOn (fun p : ℝ≥0 × ℂ => deriv (f p.1) p.2)
      ({t : ℝ≥0 | t ≤ S ∧ |(t : ℝ) - t₀| < δ} ×ˢ O)) :
    ∃ ρ > 0, ρ ≤ δ ∧ ∀ t ≤ S, |(t : ℝ) - t₀| < ρ → ∀ w : ℂ, w.re ∈ Icc (L t) (R t) →
      |w.im| < ρ → w ∈ O ∧ 0 < (deriv (f t) w).re := by
  let Φ : (ℝ≥0 × ℝ) × ℝ → ℂ := fun q =>
    ((L q.1.1 + q.2 * (R q.1.1 - L q.1.1) : ℝ) : ℂ) + (q.1.2 : ℂ) * Complex.I
  have hΦ : Continuous Φ := by fun_prop
  let D : Set ((ℝ≥0 × ℝ) × ℝ) := {q | (q.1.1 ≤ S ∧ |(q.1.1 : ℝ) - t₀| < δ) ∧ Φ q ∈ O}
  have hc : ContinuousOn (fun q : (ℝ≥0 × ℝ) × ℝ => (deriv (f q.1.1) (Φ q)).re) D :=
    Complex.continuous_re.comp_continuousOn (c1.comp
      ((continuous_fst.comp continuous_fst).prodMk hΦ).continuousOn fun q hq => ⟨hq.1, hq.2⟩)
  have key : ∀ᶠ p : ℝ≥0 × ℝ in 𝓝 (t₀, 0), ∀ θ ∈ Icc (0 : ℝ) 1, p.1 ≤ S →
      Φ (p, θ) ∈ O ∧ 0 < (deriv (f p.1) (Φ (p, θ))).re := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually
      (P := fun p θ => p.1 ≤ S → Φ (p, θ) ∈ O ∧ 0 < (deriv (f p.1) (Φ (p, θ))).re) ?_
    intro θ hθ
    have h1 : 0 ≤ θ * (R t₀ - L t₀) := mul_nonneg hθ.1 (by linarith)
    have h2 : θ * (R t₀ - L t₀) ≤ 1 * (R t₀ - L t₀) :=
      mul_le_mul_of_nonneg_right hθ.2 (by linarith)
    have hx : L t₀ + θ * (R t₀ - L t₀) ∈ Icc (L t₀) (R t₀) := ⟨by linarith, by linarith⟩
    have e : Φ ((t₀, 0), θ) = ((L t₀ + θ * (R t₀ - L t₀) : ℝ) : ℂ) := by simp [Φ]
    have hO' : ∀ᶠ q : (ℝ≥0 × ℝ) × ℝ in 𝓝 ((t₀, 0), θ), Φ q ∈ O :=
      hΦ.continuousAt.eventually (hO.mem_nhds (by rw [e]; exact hin _ hx))
    have hδ' : ∀ᶠ q : (ℝ≥0 × ℝ) × ℝ in 𝓝 ((t₀, 0), θ), |(q.1.1 : ℝ) - t₀| < δ := by
      have : Continuous fun q : (ℝ≥0 × ℝ) × ℝ => |(q.1.1 : ℝ) - t₀| := by fun_prop
      exact this.continuousAt.eventually (gt_mem_nhds (by simpa using hδ))
    have hD : ((t₀, 0), θ) ∈ D := ⟨⟨ht₀, by simpa using hδ⟩, by
      show Φ _ ∈ O
      rw [e]
      exact hin _ hx⟩
    have hpos := (hc _ hD).eventually (lt_mem_nhds (show 0 < (deriv (f t₀) (Φ ((t₀, 0), θ))).re by
      rw [e]
      exact hp _ hx))
    rw [eventually_nhdsWithin_iff] at hpos
    filter_upwards [hO', hδ', hpos] with q h1 h2 h3 h4
    exact ⟨h1, h3 ⟨⟨h4, h2⟩, h1⟩⟩
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.1 key
  refine ⟨min ρ δ, lt_min hρ hδ, min_le_right _ _, fun t ht htd w hw hwi => ?_⟩
  obtain ⟨θ, hθ, he⟩ : ∃ θ ∈ Icc (0 : ℝ) 1, L t + θ * (R t - L t) = w.re := by
    rcases (hw.1.trans hw.2).eq_or_lt with h | h
    · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by linarith [hw.1, hw.2]⟩
    · have h0 : 0 < R t - L t := by linarith
      refine ⟨(w.re - L t) / (R t - L t), ⟨div_nonneg (by linarith [hw.1]) h0.le, ?_⟩, ?_⟩
      · rw [div_le_one h0]
        linarith [hw.2]
      · rw [div_mul_cancel₀ _ h0.ne']
        ring
  have e : Φ ((t, w.im), θ) = w := by
    apply Complex.ext
    · simp [Φ, ← he]
    · simp [Φ]
  have h := hball (y := (t, w.im)) (by
    rw [Prod.dist_eq]
    refine max_lt ?_ ?_
    · rw [NNReal.dist_eq]
      exact htd.trans_le (min_le_left _ _)
    · rw [Real.dist_eq, sub_zero]
      exact hwi.trans_le (min_le_left _ _)) θ hθ ht
  rwa [e] at h

theorem exists_bounds (hO : IsOpen O) (hOc : Convex ℝ O) (hL : Continuous L) (hR : Continuous R)
    {ρ : ℝ} (hρ : 0 < ρ) (hKL : ∀ t ≤ S, ∀ x ∈ Icc (L t) (R t), |x| ≤ K)
    (hd : ∀ t ≤ S, |(t : ℝ) - t₀| < ρ → DifferentiableOn ℂ (f t) O ∧ InjOn (f t) O)
    (hcol : ∀ t ≤ S, |(t : ℝ) - t₀| < ρ → ∀ w : ℂ, w.re ∈ Icc (L t) (R t) →
      |w.im| < ρ → w ∈ O ∧ 0 < (deriv (f t) w).re)
    (c1 : ContinuousOn (fun p : ℝ≥0 × ℂ => deriv (f p.1) p.2)
      ({t : ℝ≥0 | t ≤ S ∧ |(t : ℝ) - t₀| < ρ} ×ˢ O))
    (c2 : ContinuousOn (fun p : ℝ≥0 × ℂ => deriv (deriv (f p.1)) p.2)
      ({t : ℝ≥0 | t ≤ S ∧ |(t : ℝ) - t₀| < ρ} ×ˢ O)) :
    ∃ C > 0, ∀ t ≤ S, |(t : ℝ) - t₀| ≤ ρ / 2 → ∀ w : ℂ, w.re ∈ Icc (L t) (R t) →
      |w.im| ≤ ρ / 2 → ‖deriv (f t) w‖ ≤ C ∧ ‖deriv (deriv (f t)) w / deriv (f t) w‖ ≤ C ∧
        ∀ v ∈ Icc (L t) (R t), ‖driverCorrection (f t) w v‖ ≤ C := by
  let X : Set (ℝ≥0 × ℂ × ℝ) := {p | (p.1 ≤ S ∧ |(p.1 : ℝ) - t₀| ≤ ρ / 2) ∧
    (L p.1 ≤ p.2.1.re ∧ p.2.1.re ≤ R p.1) ∧ |p.2.1.im| ≤ ρ / 2 ∧ L p.1 ≤ p.2.2 ∧ p.2.2 ≤ R p.1}
  have hXc : IsCompact X := by
    have hbig : IsCompact (Icc (0 : ℝ≥0) S ×ˢ ((Icc (-K) K ×ℂ Icc (-(ρ / 2)) (ρ / 2)) ×ˢ
        Icc (-K) K)) := isCompact_Icc.prod ((isCompact_Icc.reProdIm isCompact_Icc).prod
          isCompact_Icc)
    refine hbig.of_isClosed_subset ?_ ?_
    · have q1 : IsClosed {p : ℝ≥0 × ℂ × ℝ | p.1 ≤ S} := isClosed_le (by fun_prop) (by fun_prop)
      have q2 : IsClosed {p : ℝ≥0 × ℂ × ℝ | |(p.1 : ℝ) - t₀| ≤ ρ / 2} :=
        isClosed_le (by fun_prop) (by fun_prop)
      have q3 : IsClosed {p : ℝ≥0 × ℂ × ℝ | L p.1 ≤ p.2.1.re} :=
        isClosed_le (by fun_prop) (by fun_prop)
      have q4 : IsClosed {p : ℝ≥0 × ℂ × ℝ | p.2.1.re ≤ R p.1} :=
        isClosed_le (by fun_prop) (by fun_prop)
      have q5 : IsClosed {p : ℝ≥0 × ℂ × ℝ | |p.2.1.im| ≤ ρ / 2} :=
        isClosed_le (by fun_prop) (by fun_prop)
      have q6 : IsClosed {p : ℝ≥0 × ℂ × ℝ | L p.1 ≤ p.2.2} :=
        isClosed_le (by fun_prop) (by fun_prop)
      have q7 : IsClosed {p : ℝ≥0 × ℂ × ℝ | p.2.2 ≤ R p.1} :=
        isClosed_le (by fun_prop) (by fun_prop)
      exact (q1.inter q2).inter ((q3.inter q4).inter (q5.inter (q6.inter q7)))
    · rintro ⟨t, w, v⟩ ⟨⟨h1, -⟩, h2, h3, h4⟩
      exact ⟨⟨bot_le, h1⟩, ⟨abs_le.1 (hKL t h1 _ h2), abs_le.1 h3⟩, abs_le.1 (hKL t h1 _ h4)⟩
  have : CompactSpace X := isCompact_iff_compactSpace.1 hXc
  have hlt : ρ / 2 < ρ := by linarith
  have hw : Continuous fun x : X => x.1.2.1 := by fun_prop
  have hv : Continuous fun x : X => (x.1.2.2 : ℂ) := by fun_prop
  have hQ : ∀ x : X, x.1.1 ≤ S ∧ |(x.1.1 : ℝ) - t₀| < ρ := fun x =>
    ⟨x.2.1.1, x.2.1.2.trans_lt hlt⟩
  have hwO : ∀ x : X, x.1.2.1 ∈ O ∧ 0 < (deriv (f x.1.1) x.1.2.1).re := fun x =>
    hcol _ (hQ x).1 (hQ x).2 _ x.2.2.1 (x.2.2.2.1.trans_lt hlt)
  have hvO : ∀ x : X, (x.1.2.2 : ℂ) ∈ O := fun x =>
    (hcol _ (hQ x).1 (hQ x).2 _ (by simpa using x.2.2.2.2) (by simpa using hρ)).1
  have hne : ∀ x : X, deriv (f x.1.1) x.1.2.1 ≠ 0 := fun x h => by
    have := (hwO x).2
    rw [h] at this
    exact lt_irrefl _ this
  have hm : Continuous fun p : X × ℂ => (p.1.1.1, p.2) := by fun_prop
  have hmaps : MapsTo (fun p : X × ℂ => (p.1.1.1, p.2)) (univ ×ˢ O)
      ({t : ℝ≥0 | t ≤ S ∧ |(t : ℝ) - t₀| < ρ} ×ˢ O) := fun p hp => ⟨hQ p.1, hp.2⟩
  have h₁ : ContinuousOn (fun p : X × ℂ => deriv (f p.1.1.1) p.2) (univ ×ˢ O) :=
    c1.comp hm.continuousOn hmaps
  have h₂ : ContinuousOn (fun p : X × ℂ => deriv (deriv (f p.1.1.1)) p.2) (univ ×ˢ O) :=
    c2.comp hm.continuousOn hmaps
  obtain ⟨C₁, hC₁, hb₁⟩ := bounded_correction hO hOc hw hv (fun x => (hwO x).1) hvO
    (f := fun x : X => f x.1.1) (fun x => (hd _ (hQ x).1 (hQ x).2).1)
    (fun x => (hd _ (hQ x).1 (hQ x).2).2) hne h₁ h₂
  have hpair : Continuous fun x : X => (x, x.1.2.1) := continuous_id.prodMk hw
  have k₁ : Continuous fun x : X => deriv (f x.1.1) x.1.2.1 :=
    h₁.comp_continuous hpair fun x => ⟨mem_univ _, (hwO x).1⟩
  have k₂ : Continuous fun x : X => deriv (deriv (f x.1.1)) x.1.2.1 :=
    h₂.comp_continuous hpair fun x => ⟨mem_univ _, (hwO x).1⟩
  obtain ⟨C₂, hb₂⟩ := isCompact_univ.exists_bound_of_continuousOn k₁.continuousOn
  obtain ⟨C₃, hb₃⟩ := isCompact_univ.exists_bound_of_continuousOn (k₂.div k₁ hne).continuousOn
  refine ⟨max C₁ (max C₂ C₃), lt_max_of_lt_left hC₁, fun t ht htd w hwr hwi => ?_⟩
  have hx : ∀ v ∈ Icc (L t) (R t), (t, w, v) ∈ X := fun v hv => ⟨⟨ht, htd⟩, hwr, hwi, hv⟩
  refine ⟨(hb₂ ⟨_, hx _ hwr⟩ (mem_univ _)).trans ((le_max_left _ _).trans (le_max_right _ _)),
    (hb₃ ⟨_, hx _ hwr⟩ (mem_univ _)).trans ((le_max_right _ _).trans (le_max_right _ _)),
    fun v hv => (hb₁ ⟨_, hx v hv⟩).trans (le_max_left _ _)⟩

end Uniform

end IGBlueprint.Lib.N4_1Gap
