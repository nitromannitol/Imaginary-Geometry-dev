import IGBlueprint.Lib.N27_3_Transport

/-! Node 28.2, `height_of_base`: the turn of a plane homeomorphism along the unit circle, seen
from the point `1`. The image of the circle leaves `0` along the positive half-axis, and the
negative half-axis enters the image of the disk. Then the returning end of the circle comes in
through the lower half-plane, and its turn is measured. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped Real Classical

namespace IGBlueprint.Lib.N28_2.Corner

theorem fullTurn_pos : 0 < fullTurn := by unfold fullTurn; positivity

/-- A continuous function with values in the whole turns is constant on a connected set. -/
theorem turn_const {X : Type*} [TopologicalSpace X] {S : Set X} (hS : IsPreconnected S)
    {f : X → ℝ} (hf : ContinuousOn f S) (h : ∀ x ∈ S, ∃ n : ℤ, f x = fullTurn * n)
    {p q : X} (hp : p ∈ S) (hq : q ∈ S) : f p = f q := by
  wlog hle : f p ≤ f q generalizing p q
  · exact (this hq hp (le_of_not_ge hle)).symm
  by_contra hne
  obtain ⟨n, hn⟩ := h p hp
  obtain ⟨m, hm⟩ := h q hq
  have hT := fullTurn_pos
  have hlt : fullTurn * n < fullTurn * m := by
    rw [← hn, ← hm]; exact lt_of_le_of_ne hle hne
  have hnm : n < m := by exact_mod_cast (mul_lt_mul_iff_right₀ hT).1 hlt
  have hnm' : (n : ℝ) + 1 ≤ m := by exact_mod_cast hnm
  have hv : fullTurn * (n + 1 / 2) ∈ Icc (f p) (f q) := by
    rw [hn, hm]
    constructor <;> nlinarith
  obtain ⟨x, hx, hxe⟩ := hS.intermediate_value hp hq hf hv
  obtain ⟨j, hj⟩ := h x hx
  have h1 : (j : ℝ) = n + 1 / 2 := mul_left_cancel₀ hT.ne' (hj.symm.trans hxe)
  have h2 : ((2 * j : ℤ) : ℝ) = ((2 * n + 1 : ℤ) : ℝ) := by push_cast; linarith
  have h3 := Int.cast_injective h2
  omega

/-- A continuous angle whose sine has no zero stays between two zeros. -/
theorem stay {X : Type*} [TopologicalSpace X] {S : Set X} (hS : IsPreconnected S)
    {f : X → ℝ} (hf : ContinuousOn f S) (h : ∀ x ∈ S, Real.sin (f x) ≠ 0) {p q : X}
    (hp : p ∈ S) (hq : q ∈ S) {c : ℝ} (hc : Real.sin c = 0) (hpc : f p ∈ Ioo (c - π) (c + π)) :
    f q ∈ Ioo (c - π) (c + π) := by
  constructor
  · by_contra hle
    obtain ⟨x, hx, hxe⟩ := hS.intermediate_value hq hp hf ⟨not_lt.1 hle, hpc.1.le⟩
    exact h x hx (by rw [hxe, Real.sin_sub_pi, hc, neg_zero])
  · by_contra hle
    obtain ⟨x, hx, hxe⟩ := hS.intermediate_value hp hq hf ⟨hpc.2.le, not_lt.1 hle⟩
    exact h x hx (by rw [hxe, Real.sin_add_pi, hc, neg_zero])

theorem argOf_im {x : ℝ} {z : ℂ} (h : ArgOf x z) : z.im = ‖z‖ * Real.sin x := by
  have h1 := congrArg Complex.im h.2
  rwa [cis, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im] at h1

theorem sin_ne_of_argOf {x : ℝ} {z : ℂ} (h : ArgOf x z) (hz : z.im ≠ 0) : Real.sin x ≠ 0 :=
  fun h0 => hz (by rw [argOf_im h, h0, mul_zero])

theorem turn_of_pos {x : ℝ} {z : ℂ} (h : ArgOf x z) (hi : z.im = 0) (hr : 0 < z.re) :
    ∃ n : ℤ, x = fullTurn * n := by
  have hz : z = ((z.re : ℝ) : ℂ) := Complex.ext rfl (by simpa using hi)
  have h0 : ArgOf 0 z := by rw [hz]; exact N4_5X.argOf_pos hr
  refine N27_3.int_of_cis ((N27_3.cis_eq_of_argOf h h0).trans ?_)
  simp [cis]

theorem norm_cis (ω : ℝ) : ‖cis ω‖ = 1 := by
  rw [cis, Complex.norm_exp_ofReal_mul_I]

theorem argOf_cis (ω : ℝ) : ArgOf ω (cis ω) := by
  refine ⟨norm_ne_zero_iff.1 (by rw [norm_cis]; exact one_ne_zero), ?_⟩
  rw [norm_cis, Complex.ofReal_one, one_mul]

theorem cis_zero' : cis 0 = 1 := by simp [cis]

theorem continuous_cis : Continuous cis := by
  unfold cis; fun_prop

theorem cis_neg_mul (ω : ℝ) : cis ω * cis (-ω) = 1 := by
  rw [← N27_3.cis_add, add_neg_cancel, cis_zero']

theorem cis_inj {a b : ℝ} (h : cis a = cis b) (hab : |b - a| < fullTurn) : a = b := by
  have h1 : cis (b - a) = 1 := by
    rw [sub_eq_add_neg, N27_3.cis_add, ← h, cis_neg_mul]
  obtain ⟨n, hn⟩ := N27_3.int_of_cis h1
  have hT := fullTurn_pos
  rw [hn, abs_mul, abs_of_pos hT] at hab
  have h2 : |(n : ℝ)| < 1 := by
    by_contra h3
    nlinarith [not_lt.1 h3]
  have h3 : n = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h2)
  rw [h3, Int.cast_zero, mul_zero] at hn
  linarith

/-! ### The turn of the chord from a point of the closed disk to the circle -/

/-- The turn of `cis ω - z`, for `z` in the closed disk and different from `cis ω`. -/
def chord (z : ℂ) (ω : ℝ) : ℝ := ω + (1 - cis (-ω) * z).arg

theorem chord_slit {z : ℂ} {ω : ℝ} (hz : ‖z‖ ≤ 1) (hne : z ≠ cis ω) :
    1 - cis (-ω) * z ∈ Complex.slitPlane := by
  left
  set w := cis (-ω) * z with hw
  have hn : ‖w‖ ≤ 1 := by rw [hw, norm_mul, norm_cis, one_mul]; exact hz
  rw [Complex.sub_re, Complex.one_re, sub_pos]
  by_contra hle
  have h1 : w.re = 1 := le_antisymm ((Complex.re_le_norm w).trans hn) (not_lt.1 hle)
  have h2 : w.re * w.re + w.im * w.im ≤ 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg w]
  have h3 : w.im = 0 := by
    rw [h1] at h2
    nlinarith [mul_self_nonneg w.im]
  have h4 : w = 1 := Complex.ext h1 h3
  refine hne ?_
  calc z = cis ω * cis (-ω) * z := by rw [cis_neg_mul, one_mul]
    _ = cis ω * w := by rw [hw, mul_assoc]
    _ = cis ω := by rw [h4, mul_one]

theorem chord_argOf {z : ℂ} {ω : ℝ} (hz : ‖z‖ ≤ 1) (hne : z ≠ cis ω) :
    ArgOf (chord z ω) (cis ω - z) := by
  have h := N27_2.arg_mul (argOf_cis ω)
    (N6_4.argOf_arg (Complex.slitPlane_ne_zero (chord_slit hz hne)))
  have e : cis ω * (1 - cis (-ω) * z) = cis ω - z := by
    rw [mul_sub, mul_one, ← mul_assoc, cis_neg_mul, one_mul]
  rwa [e] at h

theorem chord_continuousOn : ContinuousOn (fun q : ℂ × ℝ => chord q.1 q.2)
    {q | ‖q.1‖ ≤ 1 ∧ q.1 ≠ cis q.2} := by
  intro q hq
  refine ContinuousAt.continuousWithinAt ?_
  refine continuousAt_snd.add ((Complex.continuousAt_arg (chord_slit hq.1 hq.2)).comp
    (f := fun q : ℂ × ℝ => 1 - cis (-q.2) * q.1) ?_)
  have := continuous_cis
  exact Continuous.continuousAt (by fun_prop)

theorem chord_add_turn (z : ℂ) (ω : ℝ) : chord z (ω + fullTurn) = chord z ω + fullTurn := by
  have h : cis (-(ω + fullTurn)) = cis (-ω) := by
    have h1 := N27_3.cis_fullTurn (-1)
    rw [show -(ω + fullTurn) = -ω + fullTurn * ((-1 : ℤ) : ℝ) by push_cast; ring,
      N27_3.cis_add, h1, mul_one]
  unfold chord
  rw [h]; ring

/-- The chord between two points of the circle. -/
theorem chord_cis {a b : ℝ} (h0 : 0 < b - a) (h1 : b - a < fullTurn) :
    chord (cis a) b = (a + b) / 2 + π / 2 := by
  have e : 1 - cis (-b) * cis a = ((2 * Real.sin ((b - a) / 2) : ℝ) : ℂ) *
      cis (π / 2 - (b - a) / 2) := by
    rw [← N27_3.cis_add]
    apply Complex.ext
    · rw [Complex.sub_re, Complex.one_re, cis, cis, Complex.exp_ofReal_mul_I_re,
        Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, Real.cos_pi_div_two_sub,
        show -b + a = -(2 * ((b - a) / 2)) by ring, Real.cos_neg, Real.cos_two_mul]
      nlinarith [Real.sin_sq_add_cos_sq ((b - a) / 2)]
    · rw [Complex.sub_im, Complex.one_im, cis, cis, Complex.exp_ofReal_mul_I_im,
        Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im, Real.sin_pi_div_two_sub,
        show -b + a = -(2 * ((b - a) / 2)) by ring, Real.sin_neg, Real.sin_two_mul]
      ring
  have hs : 0 < Real.sin ((b - a) / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by unfold fullTurn at h1; linarith)
  unfold chord
  unfold fullTurn at h1
  rw [e, cis, Complex.exp_mul_I, Complex.arg_mul_cos_add_sin_mul_I (by positivity)
    ⟨by linarith, by linarith⟩]
  ring

/-! ### The turn of the image -/

/-- The turn of `g (cis ω) - g z`. -/
def turn (M : ℂ → ℂ → ℝ) (z : ℂ) (ω : ℝ) : ℝ := chord z ω + M z (cis ω)

section
variable {g : ℂ ≃ₜ ℂ} {M : ℂ → ℂ → ℝ}

theorem turn_argOf (hM : PairLift univ g M) {z : ℂ} {ω : ℝ} (hz : ‖z‖ ≤ 1) (hne : z ≠ cis ω) :
    ArgOf (turn M z ω) (g (cis ω) - g z) := by
  have h := N27_2.arg_mul (chord_argOf hz hne) (hM.2 z (mem_univ _) (cis ω) (mem_univ _) hne).1
  rwa [mul_div_cancel₀ _ (sub_ne_zero.2 hne.symm)] at h

theorem turn_continuousOn (hM : PairLift univ g M) :
    ContinuousOn (fun q : ℂ × ℝ => turn M q.1 q.2) {q | ‖q.1‖ ≤ 1 ∧ q.1 ≠ cis q.2} := by
  refine chord_continuousOn.add (hM.1.comp (f := fun q : ℂ × ℝ => (q.1, cis q.2)) ?_ ?_)
  · have := continuous_cis
    exact Continuous.continuousOn (by fun_prop)
  · exact fun q hq => ⟨mem_univ _, mem_univ _, hq.2⟩

theorem turn_add_turn (z : ℂ) (ω : ℝ) : turn M z (ω + fullTurn) = turn M z ω + fullTurn := by
  have h : cis (ω + fullTurn) = cis ω := by
    have h1 := N27_3.cis_fullTurn 1
    rw [Int.cast_one, mul_one] at h1
    rw [N27_3.cis_add, h1, mul_one]
  unfold turn
  rw [chord_add_turn, h]; ring

theorem turn_one {ω : ℝ} (h0 : 0 < ω) (h1 : ω < fullTurn) :
    turn M 1 ω = ω / 2 + π / 2 + M 1 (cis ω) := by
  unfold turn
  rw [← cis_zero', chord_cis (by linarith) (by linarith), zero_add]

/-- **The corner.** The image of the circle leaves `g 1 = 0` along the positive half-axis at the
small times `(0,δ)`; a curve `ζ` in the open disk ends at `1` and has its image on the negative
half-axis. -/
theorem circle_corner (hM : PairLift univ g M) (h1 : g 1 = 0) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hout : ∀ ω ∈ Ioo 0 δ, (g (cis ω)).im = 0 ∧ 0 < (g (cis ω)).re) {ζ : ℝ → ℂ}
    (hζ : ContinuousOn ζ (Icc (-δ) 0)) (hζ0 : ζ 0 = 1)
    (hin : ∀ s ∈ Ico (-δ) 0, ‖ζ s‖ < 1 ∧ (g (ζ s)).im = 0 ∧ (g (ζ s)).re < 0) :
    ∃ m : ℤ, (∀ ω ∈ Ioo 0 δ, turn M 1 ω = fullTurn * m) ∧
      ∀ᶠ ω in 𝓝[<] fullTurn, (g (cis ω)).im ≠ 0 ∧
        turn M 1 ω - fullTurn * m ∈ Ioo π fullTurn := by
  have hT := fullTurn_pos
  have hπ := Real.pi_pos
  have hπ3 := Real.pi_gt_three
  have hTπ : fullTurn = 2 * π := rfl
  have hζn : ∀ s ∈ Icc (-δ) 0, ‖ζ s‖ ≤ 1 := by
    intro s hs
    rcases eq_or_lt_of_le hs.2 with rfl | h
    · rw [hζ0, norm_one]
    · exact (hin s ⟨hs.1, h⟩).1.le
  have hone : ∀ ω, 0 < ω → ω < fullTurn → (1 : ℂ) ≠ cis ω := by
    intro ω h0 h2 h
    rw [← cis_zero'] at h
    exact h0.ne (cis_inj h (by rw [sub_zero, abs_of_pos h0]; exact h2))
  have hζne : ∀ s ∈ Icc (-δ) 0, ∀ ω, 0 < ω → ω < fullTurn → ζ s ≠ cis ω := by
    intro s hs ω h0 h2 h
    rcases eq_or_lt_of_le hs.2 with rfl | h3
    · exact hone ω h0 h2 (hζ0 ▸ h)
    · have := (hin s ⟨hs.1, h3⟩).1
      rw [h, norm_cis] at this
      exact lt_irrefl _ this
  have hζne' : ∀ s ∈ Ico (-δ) 0, ∀ ω, ζ s ≠ cis ω := by
    intro s hs ω h
    have := (hin s hs).1
    rw [h, norm_cis] at this
    exact lt_irrefl _ this
  have hζg : ∀ s ∈ Icc (-δ) 0, (g (ζ s)).im = 0 ∧ (g (ζ s)).re ≤ 0 := by
    intro s hs
    rcases eq_or_lt_of_le hs.2 with rfl | h
    · rw [hζ0, h1]; simp
    · exact ⟨(hin s ⟨hs.1, h⟩).2.1, (hin s ⟨hs.1, h⟩).2.2.le⟩
  have hδT : δ < fullTurn := by rw [hTπ]; linarith
  -- the turn along the past, at a fixed point of the circle
  have hcs : ∀ ω, 0 < ω → ω < fullTurn →
      ContinuousOn (fun s => turn M (ζ s) ω) (Icc (-δ) 0) := fun ω h0 h2 =>
    (turn_continuousOn hM).comp (f := fun s => (ζ s, ω)) (hζ.prodMk continuousOn_const)
      fun s hs => ⟨hζn s hs, hζne s hs ω h0 h2⟩
  have hl : -δ ∈ Icc (-δ) (0 : ℝ) := ⟨le_rfl, by linarith⟩
  have hr : (0 : ℝ) ∈ Icc (-δ) (0 : ℝ) := ⟨by linarith, le_rfl⟩
  have hl' : -δ ∈ Ico (-δ) (0 : ℝ) := ⟨le_rfl, by linarith⟩
  -- first step: whole turns
  obtain ⟨m, hm⟩ : ∃ m : ℤ, turn M (ζ (-δ)) 0 = fullTurn * m := by
    have h := turn_argOf (ω := 0) hM (hζn _ hl) (hζne' _ hl' 0)
    rw [cis_zero', h1, zero_sub] at h
    exact turn_of_pos h (by simpa using (hin _ hl').2.1) (by simpa using (hin _ hl').2.2)
  have hA : ∀ ω ∈ Ioo 0 δ, turn M (ζ (-δ)) ω = fullTurn * m := by
    intro ω hω
    rw [← hm]
    refine turn_const (S := Ico 0 δ) isPreconnected_Ico
      (f := fun ω => turn M (ζ (-δ)) ω) ?_ ?_ ⟨hω.1.le, hω.2⟩ ⟨le_rfl, hδ⟩
    · exact (turn_continuousOn hM).comp (f := fun ω => (ζ (-δ), ω))
        (continuousOn_const.prodMk continuousOn_id) fun ω _ => ⟨hζn _ hl, hζne' _ hl' ω⟩
    · intro ω' hω'
      have h := turn_argOf (ω := ω') hM (hζn _ hl) (hζne' _ hl' ω')
      have hg := (hin _ hl').2
      rcases eq_or_lt_of_le hω'.1 with rfl | h0
      · rw [cis_zero', h1, zero_sub] at h
        exact turn_of_pos h (by simpa using hg.1) (by simpa using hg.2)
      · have ho := hout ω' ⟨h0, hω'.2⟩
        exact turn_of_pos h (by rw [Complex.sub_im, ho.1, hg.1, sub_zero])
          (by rw [Complex.sub_re]; linarith [ho.2, hg.2])
  have hB : ∀ ω ∈ Ioo 0 δ, turn M 1 ω = fullTurn * m := by
    intro ω hω
    have h := turn_const (S := Icc (-δ) 0) isPreconnected_Icc
      (hcs ω hω.1 (hω.2.trans hδT)) (fun s hs => ?_) hr hl
    · rw [← hA ω hω, ← h, hζ0]
    · have ho := hout ω hω
      exact turn_of_pos (turn_argOf hM (hζn s hs) (hζne s hs ω hω.1 (hω.2.trans hδT)))
        (by rw [Complex.sub_im, ho.1, (hζg s hs).1, sub_zero])
        (by rw [Complex.sub_re]; linarith [ho.2, (hζg s hs).2])
  refine ⟨m, hB, ?_⟩
  -- the point of the arc at half time
  set α := δ / 2 with hα
  have hα0 : 0 < α := half_pos hδ
  have hαδ : α < δ := half_lt_self hδ
  have hαT : turn M (cis α) fullTurn = fullTurn * m + π := by
    have e1 := turn_add_turn (M := M) (cis α) 0
    rw [zero_add] at e1
    have e2 : turn M (cis α) 0 = chord (cis α) 0 + M (cis α) 1 := by
      unfold turn; rw [cis_zero']
    have e3 := chord_add_turn (cis α) 0
    rw [zero_add, chord_cis (by linarith) (by linarith)] at e3
    have e4 := (hM.2 (cis α) (mem_univ _) 1 (mem_univ _) (hone α hα0 (by linarith)).symm).2
    have e5 := hB α ⟨hα0, hαδ⟩
    rw [turn_one hα0 (by linarith)] at e5
    rw [e1, e2, e4]
    unfold fullTurn at e3 e5 ⊢
    linarith
  -- the end of the circle
  have hcT : Tendsto (fun ω => cis ω) (𝓝[<] fullTurn) (𝓝 1) := by
    have h := (continuous_cis.tendsto fullTurn).mono_left (nhdsWithin_le_nhds (s := Iio fullTurn))
    have e : cis fullTurn = 1 := by
      have := N27_3.cis_fullTurn 1
      rwa [Int.cast_one, mul_one] at this
    rwa [e] at h
  have hgT : Tendsto (fun ω => (g (cis ω)).re) (𝓝[<] fullTurn) (𝓝 0) := by
    have h := (Complex.continuous_re.comp g.continuous).continuousAt.tendsto.comp hcT
    simpa [Function.comp_def, h1] using h
  have hpT : Tendsto (fun ω => turn M (ζ (-δ)) ω) (𝓝[<] fullTurn)
      (𝓝 (fullTurn * m + fullTurn)) := by
    have h : ContinuousOn (fun ω => turn M (ζ (-δ)) ω) univ :=
      (turn_continuousOn hM).comp (f := fun ω => (ζ (-δ), ω))
        (continuousOn_const.prodMk continuousOn_id) fun ω _ => ⟨hζn _ hl, hζne' _ hl' ω⟩
    have h2 := (continuousOn_univ.1 h).tendsto fullTurn
    have e1 := turn_add_turn (M := M) (ζ (-δ)) 0
    rw [zero_add, hm] at e1
    rw [e1] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  have hqT : Tendsto (fun ω => turn M (cis α) ω) (𝓝[<] fullTurn) (𝓝 (fullTurn * m + π)) := by
    have hne : cis α ≠ cis fullTurn := fun h => by
      have := cis_inj h (by rw [abs_of_pos (by linarith)]; linarith)
      linarith
    have h : ContinuousWithinAt (fun ω => turn M (cis α) ω) {ω | cis α ≠ cis ω} fullTurn :=
      ((turn_continuousOn hM).comp (f := fun ω => (cis α, ω))
        (continuousOn_const.prodMk continuousOn_id)
        fun ω hω => ⟨(norm_cis α).le, hω⟩) fullTurn hne
    have ho : {ω | cis α ≠ cis ω} ∈ 𝓝 fullTurn :=
      (isOpen_ne_fun continuous_const continuous_cis).mem_nhds hne
    have h2 := (h.continuousAt ho).tendsto
    rw [hαT] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  have hreζ : (g (ζ (-δ))).re < 0 := (hin _ hl').2.2
  have hreα : 0 < (g (cis α)).re := (hout α ⟨hα0, hαδ⟩).2
  filter_upwards [hgT.eventually (Ioo_mem_nhds hreζ hreα),
    hpT.eventually (Ioo_mem_nhds (show fullTurn * m + fullTurn - π < _ by linarith)
      (show _ < fullTurn * m + fullTurn + π by linarith)),
    hqT.eventually (Ioo_mem_nhds (show fullTurn * m + π - π < _ by linarith)
      (show _ < fullTurn * m + π + π by linarith)),
    Ioo_mem_nhdsLT (show fullTurn - 1 < fullTurn by linarith)] with b hb hpb hqb hbT
  have hb0 : 0 < b := by rw [hTπ] at hbT; linarith [hbT.1]
  have hαb : α < b := by rw [hTπ] at hbT; linarith [hbT.1]
  have hgb0 : g (cis b) ≠ 0 := by
    rw [← h1]; exact g.injective.ne (hone b hb0 hbT.2).symm
  -- the image of the end of the circle is off the real axis
  have him : (g (cis b)).im ≠ 0 := by
    intro hi
    rcases lt_trichotomy (g (cis b)).re 0 with h | h | h
    · have hc : ContinuousOn (fun s => (g (ζ s)).re) (Icc (-δ) 0) :=
        (Complex.continuous_re.comp g.continuous).comp_continuousOn hζ
      obtain ⟨s, hs, hse⟩ := isPreconnected_Icc.intermediate_value hl hr hc
        (show (g (cis b)).re ∈ Icc _ _ from ⟨hb.1.le, by simp only [hζ0, h1]; simpa using h.le⟩)
      exact hζne s hs b hb0 hbT.2
        (g.injective (Complex.ext hse ((hζg s hs).1.trans hi.symm)))
    · exact hgb0 (Complex.ext h hi)
    · have hc : ContinuousOn (fun ω => (g (cis ω)).re) (Icc 0 α) :=
        ((Complex.continuous_re.comp g.continuous).comp continuous_cis).continuousOn
      obtain ⟨s, hs, hse⟩ := isPreconnected_Icc.intermediate_value
        (show (0 : ℝ) ∈ Icc 0 α from ⟨le_rfl, hα0.le⟩) (show α ∈ Icc 0 α from ⟨hα0.le, le_rfl⟩) hc
        (show (g (cis b)).re ∈ Icc _ _ from
          ⟨by simp only [cis_zero', h1]; simpa using h.le, hb.2.le⟩)
      have hs0 : (g (cis s)).im = 0 := by
        rcases eq_or_lt_of_le hs.1 with rfl | h0
        · rw [cis_zero', h1]; rfl
        · exact (hout s ⟨h0, hs.2.trans_lt hαδ⟩).1
      have h2 := cis_inj (g.injective (Complex.ext hse (hs0.trans hi.symm)))
        (by rw [abs_of_pos (by linarith [hs.2])]; linarith [hs.1, hbT.2])
      linarith [hs.2]
  refine ⟨him, ?_⟩
  -- second step: from the past
  have hS2 := stay (S := Icc (-δ) 0) isPreconnected_Icc (hcs b hb0 hbT.2) (fun s hs => ?_) hl hr
    (c := fullTurn * m + fullTurn) (by
      rw [show fullTurn * (m : ℝ) + fullTurn = ((2 * m + 2 : ℤ) : ℝ) * π by
        unfold fullTurn; push_cast; ring]
      exact Real.sin_int_mul_pi _) hpb
  rotate_left
  · exact sin_ne_of_argOf (turn_argOf hM (hζn s hs) (hζne s hs b hb0 hbT.2))
      (by rw [Complex.sub_im, (hζg s hs).1, sub_zero]; exact him)
  -- third step: from the arc
  have hS3 := stay (S := Icc 0 α) isPreconnected_Icc (f := fun ω => turn M (cis ω) b)
    ((turn_continuousOn hM).comp (f := fun ω => (cis ω, b))
      (continuous_cis.continuousOn.prodMk continuousOn_const) fun ω hω => ⟨(norm_cis ω).le, ?_⟩)
    (fun ω hω => ?_) (show α ∈ Icc 0 α from ⟨hα0.le, le_rfl⟩)
    (show (0 : ℝ) ∈ Icc 0 α from ⟨le_rfl, hα0.le⟩) (c := fullTurn * m + π) (by
      rw [show fullTurn * (m : ℝ) + π = ((2 * m + 1 : ℤ) : ℝ) * π by
        unfold fullTurn; push_cast; ring]
      exact Real.sin_int_mul_pi _) hqb
  rotate_left
  · intro h
    have := cis_inj h (by rw [abs_of_pos (by linarith [hω.2])]; linarith [hω.1, hbT.2])
    linarith [hω.2]
  · have hne : cis ω ≠ cis b := by
      intro h
      have := cis_inj h (by rw [abs_of_pos (by linarith [hω.2])]; linarith [hω.1, hbT.2])
      linarith [hω.2]
    have h0 : (g (cis ω)).im = 0 := by
      rcases eq_or_lt_of_le hω.1 with rfl | h0
      · rw [cis_zero', h1]; rfl
      · exact (hout ω ⟨h0, hω.2.trans_lt hαδ⟩).1
    exact sin_ne_of_argOf (turn_argOf hM (norm_cis ω).le hne)
      (by rw [Complex.sub_im, h0, sub_zero]; exact him)
  simp only [hζ0, cis_zero'] at hS2 hS3
  exact ⟨by linarith [hS2.1], by linarith [hS3.2]⟩

end

/-! ### Both orientations of the circle -/

/-- The conjugate of a plane homeomorphism on both sides. -/
def cj (g : ℂ ≃ₜ ℂ) : ℂ ≃ₜ ℂ :=
  (Complex.conjCLE.toHomeomorph.trans g).trans Complex.conjCLE.toHomeomorph

theorem cj_apply (g : ℂ ≃ₜ ℂ) (z : ℂ) :
    cj g z = (starRingEnd ℂ) (g ((starRingEnd ℂ) z)) := rfl

theorem argOf_conj {x : ℝ} {z : ℂ} (h : ArgOf x z) : ArgOf (-x) ((starRingEnd ℂ) z) := by
  refine ⟨(map_ne_zero _).2 h.1, ?_⟩
  have h1 := congrArg (starRingEnd ℂ) h.2
  rw [map_mul, Complex.conj_ofReal, cis, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
    Complex.conj_I] at h1
  rw [Complex.norm_conj, cis, Complex.ofReal_neg, neg_mul, ← mul_neg]
  exact h1

theorem pairLift_cj {g : ℂ ≃ₜ ℂ} {M : ℂ → ℂ → ℝ} (hM : PairLift univ g M) :
    PairLift univ (cj g)
      (fun z w => -M ((starRingEnd ℂ) z) ((starRingEnd ℂ) w)) := by
  have hi : ∀ z w : ℂ, z ≠ w → (starRingEnd ℂ) z ≠ (starRingEnd ℂ) w :=
    fun z w h => (starRingEnd ℂ).injective.ne h
  refine ⟨?_, fun z _ w _ hne => ⟨?_, ?_⟩⟩
  · refine (hM.1.comp (f := fun q : ℂ × ℂ => ((starRingEnd ℂ) q.1, (starRingEnd ℂ) q.2))
      ?_ fun q hq => ⟨mem_univ _, mem_univ _, hi _ _ hq.2.2⟩).neg
    exact ((Complex.continuous_conj.comp continuous_fst).prodMk
      (Complex.continuous_conj.comp continuous_snd)).continuousOn
  · have h := argOf_conj (hM.2 _ (mem_univ _) _ (mem_univ _) (hi z w hne)).1
    rw [map_div₀, map_sub, map_sub, Complex.conj_conj, Complex.conj_conj] at h
    exact h
  · show -M _ _ = -M _ _
    rw [(hM.2 _ (mem_univ _) _ (mem_univ _) (hi z w hne)).2]

theorem conj_cis (ω : ℝ) : (starRingEnd ℂ) (cis ω) = cis (-ω) := by
  rw [cis, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, cis,
    Complex.ofReal_neg, neg_mul, mul_neg]

/-- The corner for the circle run in the direction `σ = 1` or `σ = -1`. -/
theorem circle_corner_side {g : ℂ ≃ₜ ℂ} {M : ℂ → ℂ → ℝ} (hM : PairLift univ g M) (h1 : g 1 = 0)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hout : ∀ ω ∈ Ioo 0 δ, (g (cis (σ * ω))).im = 0 ∧ 0 < (g (cis (σ * ω))).re) {ζ : ℝ → ℂ}
    (hζ : ContinuousOn ζ (Icc (-δ) 0)) (hζ0 : ζ 0 = 1)
    (hin : ∀ s ∈ Ico (-δ) 0, ‖ζ s‖ < 1 ∧ (g (ζ s)).im = 0 ∧ (g (ζ s)).re < 0) :
    ∃ m : ℤ,
      (∀ ω ∈ Ioo 0 δ, σ * (ω / 2 + π / 2) + M 1 (cis (σ * ω)) = fullTurn * m) ∧
      ∀ᶠ ω in 𝓝[<] fullTurn, (g (cis (σ * ω))).im ≠ 0 ∧
        σ * (σ * (ω / 2 + π / 2) + M 1 (cis (σ * ω)) - fullTurn * m) ∈ Ioo π fullTurn := by
  have hTπ : fullTurn = 2 * π := rfl
  have hπ3 := Real.pi_gt_three
  have hT := fullTurn_pos
  rcases hσ with rfl | rfl
  · simp only [one_mul] at hout ⊢
    obtain ⟨m, hm, he⟩ := circle_corner hM h1 hδ hδ1 hout hζ hζ0 hin
    refine ⟨m, fun ω hω => ?_, ?_⟩
    · rw [← hm ω hω, turn_one hω.1 (by linarith [hω.2])]
    · filter_upwards [he, Ioo_mem_nhdsLT hT] with ω h hω
      rwa [turn_one hω.1 hω.2] at h
  · simp only [neg_one_mul] at hout ⊢
    have hc1 : (starRingEnd ℂ) (1 : ℂ) = 1 := map_one _
    obtain ⟨m, hm, he⟩ := circle_corner (g := cj g) (ζ := fun s => (starRingEnd ℂ) (ζ s))
      (pairLift_cj hM) (by rw [cj_apply, hc1, h1, map_zero]) hδ hδ1
      (fun ω hω => by
        have h := hout ω hω
        rw [cj_apply, conj_cis, Complex.conj_im, Complex.conj_re, h.1]
        exact ⟨neg_zero, h.2⟩)
      (Complex.continuous_conj.comp_continuousOn hζ) (by simp only [hζ0, hc1])
      (fun s hs => by
        have h := hin s hs
        rw [cj_apply, Complex.conj_conj, Complex.norm_conj, Complex.conj_im, Complex.conj_re,
          h.2.1]
        exact ⟨h.1, neg_zero, h.2.2⟩)
    refine ⟨-m, fun ω hω => ?_, ?_⟩
    · have h := hm ω hω
      rw [turn_one hω.1 (by linarith [hω.2]), hc1, conj_cis] at h
      push_cast; linarith
    · filter_upwards [he, Ioo_mem_nhdsLT hT] with ω h hω
      rw [turn_one hω.1 hω.2, hc1, conj_cis, cj_apply, conj_cis, Complex.conj_im] at h
      refine ⟨fun h0 => h.1 (by rw [h0, neg_zero]), ?_⟩
      push_cast
      have h2 := h.2
      constructor
      · linarith [h2.1]
      · linarith [h2.2]

end IGBlueprint.Lib.N28_2.Corner
