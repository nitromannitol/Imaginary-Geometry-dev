import InteractingSLE.WangWu.ChamberJordan
import QuantumZipper.Proofs.Complex.BasicsUnivalent

/-! # Three touching points cannot come in increasing order

The proof tracks angles and uses no winding number and no Jordan curve. Put `G = F ∘ f` and
`E = {im > 0} ∪ [x₀, x₂]`.

* The quotient `(f w - f z) / (w - z)`, with value `f' z` on the diagonal, is continuous and non-zero
  on `E × E` without the real diagonal. That set is star-shaped about `(i, i)`, so the quotient has
  a continuous logarithm `ℓ` there (`to_log`, homotopy lifting for `exp`).
* With `S z w = L (f z) (f w) + im ℓ(z, w)`, the number `S z w + arg (w - z)` is an angle of
  `G w - G z` (`to_polar`), and `S` is symmetric (`to_symm_L`, `to_symm_l`).
* Fix a touching point `a`. For `w` in the half disk, `G w - G a` lies strictly below the line, so
  its angle stays in one interval `(2πk - π, 2πk)`, with one `k` for all `w` (`to_strip`). At another
  touching point `b` it lies in the closed interval, so it is `2πk` if `G b` is to the right of
  `G a`, and `2πk - π` if it is to the left (`to_vertex`).
* From `x₀`: `S₀₁ = S₀₂`. From `x₂`: `S₂₀ = S₂₁`. From `x₁`: `S₁₂ = S₁₀ + 2π`. By symmetry
  `S₀₁ = S₀₂ = S₁₂ = S₀₁ + 2π`, which is false. -/

set_option autoImplicit false
open Set

namespace TouchOrder

/-! ## Integer-valued continuous functions -/

/-- A continuous function on a preconnected set with values in `2πℤ` is constant. -/
theorem to_const {X : Type*} [TopologicalSpace X] {S : Set X} (hS : IsPreconnected S) {h : X → ℝ}
    (hc : ContinuousOn h S) (hh : ∀ x ∈ S, ∃ n : ℤ, h x = n * (2 * Real.pi)) {u v : X}
    (hu : u ∈ S) (hv : v ∈ S) : h u = h v := by
  have h2 : 2 * Real.pi ≠ 0 := Real.two_pi_pos.ne'
  have hmaps : MapsTo (fun x => h x / (2 * Real.pi)) S (range ((↑) : ℤ → ℝ)) := by
    intro x hx
    obtain ⟨n, hn⟩ := hh x hx
    refine ⟨n, ?_⟩
    show (n : ℝ) = h x / (2 * Real.pi)
    rw [hn, mul_div_cancel_right₀ _ h2]
  have hd := hS.constant_of_mapsTo Int.isClosedEmbedding_coe_real.isInducing.isDiscrete_range
    (hc.div_const (2 * Real.pi)) hmaps hu hv
  exact (div_left_inj' h2).1 hd

theorem to_int {z w : ℂ} (h : Complex.exp z = Complex.exp w) :
    ∃ n : ℤ, z.im - w.im = n * (2 * Real.pi) := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  have e : (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) =
      (((n : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  refine ⟨n, ?_⟩
  rw [hn, e, Complex.add_im, Complex.im_ofReal_mul, Complex.I_im]
  ring

/-! ## A continuous logarithm on a star-shaped set -/

theorem to_log {X : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [ContinuousSMul ℝ X] {T : Set X} {c : X} (hcT : c ∈ T)
    (hT : ∀ p ∈ T, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → c + t • (p - c) ∈ T) {q : X → ℂ}
    (hq : ContinuousOn q T) (h0 : ∀ p ∈ T, q p ≠ 0) :
    ∃ l : X → ℂ, ContinuousOn l T ∧ ∀ p ∈ T, Complex.exp (l p) = q p := by
  classical
  have hm : ∀ x : unitInterval × T, c + (x.1 : ℝ) • ((x.2 : X) - c) ∈ T := fun x =>
    hT _ x.2.2 _ x.1.2.1 x.1.2.2
  have hpath : Continuous fun x : unitInterval × T => c + (x.1 : ℝ) • ((x.2 : X) - c) :=
    continuous_const.add ((continuous_subtype_val.comp continuous_fst).smul
      ((continuous_subtype_val.comp continuous_snd).sub continuous_const))
  have hcont : Continuous fun x : unitInterval × T => q (c + (x.1 : ℝ) • ((x.2 : X) - c)) :=
    hq.comp_continuous hpath hm
  let Φ : C(unitInterval × T, {z : ℂ // z ≠ 0}) :=
    ⟨fun x => ⟨q (c + (x.1 : ℝ) • ((x.2 : X) - c)), h0 _ (hm x)⟩, hcont.subtype_mk _⟩
  let b : C(T, ℂ) := ContinuousMap.const T (Complex.log (q c))
  have hb : ∀ a : T, Φ (0, a) =
      (fun z : ℂ => (⟨_, z.exp_ne_zero⟩ : {z : ℂ // z ≠ 0})) (b a) := by
    intro a
    apply Subtype.ext
    show q (c + (((0 : unitInterval) : ℝ)) • ((a : X) - c)) = Complex.exp (Complex.log (q c))
    rw [Complex.exp_log (h0 c hcT), show ((0 : unitInterval) : ℝ) = 0 from rfl, zero_smul, add_zero]
  obtain ⟨G, hG⟩ : ∃ G : C(unitInterval × T, ℂ),
      ∀ x, Complex.exp (G x) = q (c + (x.1 : ℝ) • ((x.2 : X) - c)) := by
    refine ⟨Complex.isCoveringMap_exp.liftHomotopy Φ b hb, fun x => ?_⟩
    exact congrArg Subtype.val
      (congrFun (Complex.isCoveringMap_exp.liftHomotopy_lifts Φ b hb) x)
  have hG1 : ∀ a : T, Complex.exp (G (1, a)) = q a := by
    intro a
    have h2 : Complex.exp (G (1, a)) = q (c + (((1 : unitInterval) : ℝ)) • ((a : X) - c)) :=
      hG (1, a)
    rw [h2, show ((1 : unitInterval) : ℝ) = 1 from rfl, one_smul, add_sub_cancel]
  obtain ⟨l, hl⟩ : ∃ l : X → ℂ, ∀ a : T, l a = G (1, a) :=
    ⟨fun p => if h : p ∈ T then G (1, ⟨p, h⟩) else 0, fun a => by simp⟩
  refine ⟨l, ?_, fun p hp => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have h1 : Continuous fun a : T => G (1, a) :=
      G.continuous.comp (continuous_const.prodMk continuous_id)
    exact h1.congr fun a => (hl a).symm
  · have h1 := hl ⟨p, hp⟩
    have h2 := hG1 ⟨p, hp⟩
    rw [← h1] at h2
    exact h2

/-! ## The domain and the difference quotient -/

/-- The open upper half plane with the segment `[x₀, x₂]`. -/
def toE (x₀ x₂ : ℝ) : Set ℂ := {z : ℂ | 0 < z.im} ∪ ((↑) : ℝ → ℂ) '' Icc x₀ x₂

/-- Pairs of points of `toE`, without the real diagonal. -/
def toT (x₀ x₂ : ℝ) : Set (ℂ × ℂ) :=
  {p | p.1 ∈ toE x₀ x₂ ∧ p.2 ∈ toE x₀ x₂ ∧ (p.1 = p.2 → 0 < p.1.im)}

theorem to_isOpen : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im

theorem toE_im {x₀ x₂ : ℝ} {z : ℂ} (hz : z ∈ toE x₀ x₂) : 0 ≤ z.im := by
  rcases hz with h | ⟨x, -, rfl⟩
  · exact le_of_lt h
  · exact (Complex.ofReal_im x).ge

theorem toE_real {x₀ x₂ x : ℝ} (hx : x ∈ Icc x₀ x₂) : (x : ℂ) ∈ toE x₀ x₂ :=
  Or.inr ⟨x, hx, rfl⟩

theorem to_star_im {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 1) {z : ℂ} (hz : 0 ≤ z.im) :
    0 < (Complex.I + t • (z - Complex.I)).im := by
  have e : (Complex.I + t • (z - Complex.I)).im = 1 + t * (z.im - 1) := by
    rw [Complex.real_smul, Complex.add_im, Complex.im_ofReal_mul, Complex.sub_im, Complex.I_im]
  have h2 := mul_nonneg h0 hz
  have e2 : 1 + t * (z.im - 1) = (1 - t) + t * z.im := by ring
  rw [e, e2]
  linarith

theorem to_star {x₀ x₂ : ℝ} {p : ℂ × ℂ} (hp : p ∈ toT x₀ x₂) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    ((Complex.I, Complex.I) : ℂ × ℂ) + t • (p - (Complex.I, Complex.I)) ∈ toT x₀ x₂ := by
  rcases eq_or_lt_of_le h1 with e | hlt
  · rw [e, one_smul, add_sub_cancel]
    exact hp
  · have h2 : 0 < (((Complex.I, Complex.I) : ℂ × ℂ) + t • (p - (Complex.I, Complex.I))).1.im :=
      to_star_im h0 hlt (toE_im hp.1)
    have h3 : 0 < (((Complex.I, Complex.I) : ℂ × ℂ) + t • (p - (Complex.I, Complex.I))).2.im :=
      to_star_im h0 hlt (toE_im hp.2.1)
    exact ⟨Or.inl h2, Or.inl h3, fun _ => h2⟩

theorem to_center (x₀ x₂ : ℝ) : ((Complex.I, Complex.I) : ℂ × ℂ) ∈ toT x₀ x₂ := by
  have h : 0 < Complex.I.im := by rw [Complex.I_im]; exact one_pos
  exact ⟨Or.inl h, Or.inl h, fun _ => h⟩

theorem to_swap {x₀ x₂ : ℝ} {p : ℂ × ℂ} (hp : p ∈ toT x₀ x₂) : (p.2, p.1) ∈ toT x₀ x₂ :=
  ⟨hp.2.1, hp.1, fun h => by
    have h1 : p.1 = p.2 := Eq.symm h
    have h2 := hp.2.2 h1
    rw [h1] at h2
    exact h2⟩

open Classical in
/-- The difference quotient of `f`, with the derivative on the diagonal. -/
noncomputable def toQ (f : ℂ → ℂ) (p : ℂ × ℂ) : ℂ :=
  if p.1 = p.2 then deriv f p.1 else (f p.2 - f p.1) / (p.2 - p.1)

theorem toQ_diag (f : ℂ → ℂ) (z : ℂ) : toQ f (z, z) = deriv f z := by simp [toQ]

theorem toQ_off (f : ℂ → ℂ) {p : ℂ × ℂ} (h : p.1 ≠ p.2) :
    toQ f p = (f p.2 - f p.1) / (p.2 - p.1) := by simp [toQ, h]

theorem toQ_swap (f : ℂ → ℂ) (p : ℂ × ℂ) : toQ f (p.2, p.1) = toQ f p := by
  obtain ⟨z, w⟩ := p
  show toQ f (w, z) = toQ f (z, w)
  by_cases h : z = w
  · rw [h]
  · have h1 : toQ f (w, z) = (f z - f w) / (z - w) := toQ_off f (p := (w, z)) (Ne.symm h)
    have h2 : toQ f (z, w) = (f w - f z) / (w - z) := toQ_off f (p := (z, w)) h
    rw [h1, h2, ← neg_sub (f w) (f z), ← neg_sub w z, neg_div_neg_eq]

/-- Continuity of the difference quotient at a point of the diagonal. -/
theorem toQ_diag_cont {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f {z : ℂ | 0 < z.im}) {z : ℂ}
    (hz : 0 < z.im) : ContinuousAt (toQ f) (z, z) := by
  have hd : ContinuousAt (deriv f) z :=
    (hf.deriv to_isOpen).continuousOn.continuousAt (to_isOpen.mem_nhds hz)
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨δ1, hδ1, h1⟩ := Metric.continuousAt_iff.1 hd (ε / 2) (by positivity)
  obtain ⟨δ2, hδ2, h2⟩ := Metric.isOpen_iff.1 to_isOpen z hz
  refine ⟨min δ1 δ2, lt_min hδ1 hδ2, ?_⟩
  rintro ⟨u, v⟩ huv
  rw [Prod.dist_eq, max_lt_iff] at huv
  have hu : u ∈ Metric.ball z (min δ1 δ2) := huv.1
  have hv : v ∈ Metric.ball z (min δ1 δ2) := huv.2
  have hb1 : ∀ x ∈ Metric.ball z (min δ1 δ2), ‖deriv f x - deriv f z‖ ≤ ε / 2 := by
    intro x hx
    have h3 : dist x z < min δ1 δ2 := hx
    have h4 := h1 (h3.trans_le (min_le_left _ _))
    rw [dist_eq_norm] at h4
    exact h4.le
  rw [toQ_diag]
  by_cases huv' : u = v
  · subst huv'
    rw [toQ_diag, dist_eq_norm]
    exact lt_of_le_of_lt (hb1 u hu) (by linarith)
  · have hder : ∀ x ∈ Metric.ball z (min δ1 δ2),
        HasDerivWithinAt (fun y => f y - deriv f z * y) (deriv f x - deriv f z)
          (Metric.ball z (min δ1 δ2)) x := by
      intro x hx
      have h3 : dist x z < min δ1 δ2 := hx
      have hxH : x ∈ {z : ℂ | 0 < z.im} := h2 (h3.trans_le (min_le_right _ _))
      have h5 : HasDerivAt f (deriv f x) x :=
        (hf.differentiableAt (to_isOpen.mem_nhds hxH)).hasDerivAt
      have h6 : HasDerivAt (fun y : ℂ => deriv f z * y) (deriv f z) x := by
        have h7 := (hasDerivAt_id x).const_mul (deriv f z)
        rw [mul_one] at h7
        exact h7
      exact (h5.sub h6).hasDerivWithinAt
    have h8 : ‖(f v - deriv f z * v) - (f u - deriv f z * u)‖ ≤ ε / 2 * ‖v - u‖ :=
      Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℂ)
        (f := fun y => f y - deriv f z * y) (f' := fun x => deriv f x - deriv f z)
        hder hb1 (convex_ball z _) hu hv
    have hvu : v - u ≠ 0 := sub_ne_zero.2 (Ne.symm huv')
    have h9 : toQ f (u, v) = (f v - f u) / (v - u) := toQ_off f (p := (u, v)) huv'
    have e : (f v - f u) / (v - u) - deriv f z =
        ((f v - deriv f z * v) - (f u - deriv f z * u)) / (v - u) := by
      rw [eq_div_iff hvu, sub_mul, div_mul_cancel₀ _ hvu]
      ring
    rw [h9, dist_eq_norm, e, norm_div]
    have h10 := (div_le_iff₀ (norm_pos_iff.2 hvu)).2 h8
    exact lt_of_le_of_lt h10 (by linarith)

theorem toQ_cont {f : ℂ → ℂ} {x₀ x₂ : ℝ} (hf : DifferentiableOn ℂ f {z : ℂ | 0 < z.im})
    (hc : ContinuousOn f (toE x₀ x₂)) : ContinuousOn (toQ f) (toT x₀ x₂) := by
  intro p hp
  by_cases h : p.1 = p.2
  · have h1 : 0 < p.1.im := hp.2.2 h
    have e : p = (p.1, p.1) := Prod.ext rfl h.symm
    rw [e]
    exact (toQ_diag_cont hf h1).continuousWithinAt
  · have hc2 : ContinuousWithinAt (fun q : ℂ × ℂ => f q.2) (toT x₀ x₂) p :=
      ContinuousWithinAt.comp (g := f) (f := Prod.snd) (t := toE x₀ x₂) (hc p.2 hp.2.1)
        continuous_snd.continuousWithinAt fun q hq => hq.2.1
    have hc1 : ContinuousWithinAt (fun q : ℂ × ℂ => f q.1) (toT x₀ x₂) p :=
      ContinuousWithinAt.comp (g := f) (f := Prod.fst) (t := toE x₀ x₂) (hc p.1 hp.1)
        continuous_fst.continuousWithinAt fun q hq => hq.1
    have hden : ContinuousWithinAt (fun q : ℂ × ℂ => q.2 - q.1) (toT x₀ x₂) p :=
      (continuous_snd.sub continuous_fst).continuousWithinAt
    have h1 : ContinuousWithinAt (fun q : ℂ × ℂ => (f q.2 - f q.1) / (q.2 - q.1))
        (toT x₀ x₂) p := (hc2.sub hc1).div hden (sub_ne_zero.2 (Ne.symm h))
    have hop : IsOpen {q : ℂ × ℂ | q.1 ≠ q.2} := isOpen_ne_fun continuous_fst continuous_snd
    refine h1.congr_of_eventuallyEq ?_ (toQ_off f h)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hop.mem_nhds h)] with q hq
    exact toQ_off f hq

theorem toQ_ne {f : ℂ → ℂ} {x₀ x₂ : ℝ} (hf : DifferentiableOn ℂ f {z : ℂ | 0 < z.im})
    (hi : InjOn f (toE x₀ x₂)) {p : ℂ × ℂ} (hp : p ∈ toT x₀ x₂) : toQ f p ≠ 0 := by
  by_cases h : p.1 = p.2
  · have h1 : 0 < p.1.im := hp.2.2 h
    have e : p = (p.1, p.1) := Prod.ext rfl h.symm
    have hi' : InjOn f {z : ℂ | 0 < z.im} := hi.mono fun z hz => Or.inl hz
    rw [e, toQ_diag]
    exact QuantumZipper.CA.deriv_ne_zero_of_injOn to_isOpen hf hi' h1
  · rw [toQ_off f h]
    refine div_ne_zero (sub_ne_zero.2 fun e => h ?_) (sub_ne_zero.2 (Ne.symm h))
    exact hi hp.1 hp.2.1 e.symm

/-! ## Symmetry of the two angles -/

theorem to_symm_l {f : ℂ → ℂ} {x₀ x₂ : ℝ} {l : ℂ × ℂ → ℂ} (hl : ContinuousOn l (toT x₀ x₂))
    (hle : ∀ p ∈ toT x₀ x₂, Complex.exp (l p) = toQ f p) {p : ℂ × ℂ} (hp : p ∈ toT x₀ x₂) :
    (l p).im = (l (p.2, p.1)).im := by
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℂ × ℂ, ∀ t, g t =
      ((Complex.I, Complex.I) : ℂ × ℂ) + t • (p - (Complex.I, Complex.I)) := ⟨_, fun _ => rfl⟩
  have hgc : Continuous g := by
    have h : Continuous fun t : ℝ =>
        ((Complex.I, Complex.I) : ℂ × ℂ) + t • (p - (Complex.I, Complex.I)) :=
      continuous_const.add (continuous_id.smul continuous_const)
    exact h.congr fun t => (hg t).symm
  have hgT : ∀ t ∈ Icc (0 : ℝ) 1, g t ∈ toT x₀ x₂ := fun t ht => by
    rw [hg]
    exact to_star hp ht.1 ht.2
  have hsw : Continuous fun t => ((g t).2, (g t).1) :=
    (continuous_snd.comp hgc).prodMk (continuous_fst.comp hgc)
  have h1 : ContinuousOn (fun t => (l (g t)).im) (Icc 0 1) :=
    Complex.continuous_im.comp_continuousOn (hl.comp hgc.continuousOn hgT)
  have h2 : ContinuousOn (fun t => (l ((g t).2, (g t).1)).im) (Icc 0 1) :=
    Complex.continuous_im.comp_continuousOn
      (hl.comp hsw.continuousOn fun t ht => to_swap (hgT t ht))
  have h3 := to_const (S := Icc (0 : ℝ) 1) isPreconnected_Icc
    (h := fun t => (l (g t)).im - (l ((g t).2, (g t).1)).im) (h1.sub h2) (fun t ht => by
      refine to_int ?_
      rw [hle _ (hgT t ht), hle _ (to_swap (hgT t ht)), toQ_swap])
    (right_mem_Icc.2 zero_le_one) (left_mem_Icc.2 zero_le_one)
  have e0 : g 0 = (Complex.I, Complex.I) := by rw [hg, zero_smul, add_zero]
  have e1 : g 1 = p := by rw [hg, one_smul, add_sub_cancel]
  have h4 : (l (g 1)).im - (l ((g 1).2, (g 1).1)).im =
      (l (g 0)).im - (l ((g 0).2, (g 0).1)).im := h3
  rw [e0, e1] at h4
  have h5 : (l p).im - (l (p.2, p.1)).im = 0 := h4.trans (sub_self _)
  linarith

theorem to_symm_L (F : ℂ ≃ₜ ℂ) (L : ℂ → ℂ → ℝ)
    (hL : ContinuousOn (fun p : ℂ × ℂ => L p.1 p.2) {p | p.1 ≠ p.2})
    (harg : ∀ z w : ℂ, z ≠ w → (F w - F z) / (w - z) =
      (‖(F w - F z) / (w - z)‖ : ℂ) * Complex.exp ((L z w : ℂ) * Complex.I))
    {u v : ℂ} (huv : u ≠ v) : L u v = L v u := by
  -- equality modulo `2π`
  have hmod : ∀ z w : ℂ, z ≠ w → ∃ n : ℤ, L z w - L w z = n * (2 * Real.pi) := by
    intro z w hzw
    have h1 := harg z w hzw
    have h2 := harg w z hzw.symm
    have e : (F z - F w) / (z - w) = (F w - F z) / (w - z) := by
      rw [← neg_sub (F w) (F z), ← neg_sub w z, neg_div_neg_eq]
    rw [e] at h2
    have hne : (F w - F z) / (w - z) ≠ 0 :=
      div_ne_zero (sub_ne_zero.2 fun h => hzw (F.injective h).symm) (sub_ne_zero.2 hzw.symm)
    have hn : ((‖(F w - F z) / (w - z)‖ : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hne)
    have h3 : Complex.exp ((L z w : ℂ) * Complex.I) = Complex.exp ((L w z : ℂ) * Complex.I) :=
      mul_left_cancel₀ hn (h1.symm.trans h2)
    obtain ⟨n, hn'⟩ := to_int h3
    refine ⟨n, ?_⟩
    rw [Complex.im_ofReal_mul, Complex.im_ofReal_mul, Complex.I_im, mul_one, mul_one] at hn'
    exact hn'
  -- turn the pair by a half circle
  obtain ⟨r, hr⟩ : ∃ r : ℝ → ℂ, ∀ t, r t = Complex.exp (((t * Real.pi : ℝ) : ℂ) * Complex.I) :=
    ⟨_, fun _ => rfl⟩
  have hrc : Continuous r := by
    have h : Continuous fun t : ℝ => Complex.exp (((t * Real.pi : ℝ) : ℂ) * Complex.I) :=
      Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
        (continuous_id.mul continuous_const)).mul continuous_const)
    exact h.congr fun t => (hr t).symm
  have hr0 : r 0 = 1 := by rw [hr, zero_mul, Complex.ofReal_zero, zero_mul, Complex.exp_zero]
  have hr1 : r 1 = -1 := by rw [hr, one_mul, Complex.exp_pi_mul_I]
  obtain ⟨a, ha⟩ : ∃ a : ℝ → ℂ, ∀ t, a t = (u + v) / 2 + r t * ((u - v) / 2) := ⟨_, fun _ => rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ → ℂ, ∀ t, b t = (u + v) / 2 - r t * ((u - v) / 2) := ⟨_, fun _ => rfl⟩
  have hac : Continuous a := by
    have h : Continuous fun t => (u + v) / 2 + r t * ((u - v) / 2) :=
      continuous_const.add (hrc.mul continuous_const)
    exact h.congr fun t => (ha t).symm
  have hbc : Continuous b := by
    have h : Continuous fun t => (u + v) / 2 - r t * ((u - v) / 2) :=
      continuous_const.sub (hrc.mul continuous_const)
    exact h.congr fun t => (hb t).symm
  have hab : ∀ t, a t ≠ b t := by
    intro t h
    have h1 : a t - b t = r t * (u - v) := by rw [ha, hb]; ring
    rw [h, sub_self] at h1
    have h2 : r t ≠ 0 := by rw [hr]; exact Complex.exp_ne_zero _
    exact mul_ne_zero h2 (sub_ne_zero.2 huv) h1.symm
  have h1 : ContinuousOn (fun t => L (a t) (b t)) (Icc 0 1) :=
    hL.comp (f := fun t => (a t, b t)) (hac.prodMk hbc).continuousOn fun t _ => hab t
  have h2 : ContinuousOn (fun t => L (b t) (a t)) (Icc 0 1) :=
    hL.comp (f := fun t => (b t, a t)) (hbc.prodMk hac).continuousOn fun t _ => (hab t).symm
  have h3 : L (a 1) (b 1) - L (b 1) (a 1) = L (a 0) (b 0) - L (b 0) (a 0) :=
    to_const (S := Icc (0 : ℝ) 1) isPreconnected_Icc
      (h := fun t => L (a t) (b t) - L (b t) (a t)) (h1.sub h2)
      (fun t _ => hmod _ _ (hab t)) (right_mem_Icc.2 zero_le_one) (left_mem_Icc.2 zero_le_one)
  have a0 : a 0 = u := by rw [ha, hr0]; ring
  have b0 : b 0 = v := by rw [hb, hr0]; ring
  have a1 : a 1 = v := by rw [ha, hr1]; ring
  have b1 : b 1 = u := by rw [hb, hr1]; ring
  rw [a0, b0, a1, b1] at h3
  linarith

/-! ## Angles of the differences -/

theorem to_exp (x : ℂ) :
    Complex.exp x = ((Real.exp x.re : ℝ) : ℂ) * Complex.exp ((x.im : ℂ) * Complex.I) := by
  calc Complex.exp x = Complex.exp ((x.re : ℂ) + (x.im : ℂ) * Complex.I) := by
        rw [Complex.re_add_im]
    _ = _ := by rw [Complex.exp_add, Complex.ofReal_exp]

theorem to_polar (F : ℂ ≃ₜ ℂ) (L : ℂ → ℂ → ℝ)
    (harg : ∀ z w : ℂ, z ≠ w → (F w - F z) / (w - z) =
      (‖(F w - F z) / (w - z)‖ : ℂ) * Complex.exp ((L z w : ℂ) * Complex.I))
    {f : ℂ → ℂ} {z w x : ℂ} (hzw : z ≠ w) (hfzw : f z ≠ f w)
    (hx : Complex.exp x = (f w - f z) / (w - z)) :
    ∃ r : ℝ, 0 < r ∧ F (f w) - F (f z) =
      (r : ℂ) * Complex.exp (((L (f z) (f w) + x.im + Complex.arg (w - z) : ℝ) : ℂ) *
        Complex.I) := by
  have hwz : w - z ≠ 0 := sub_ne_zero.2 hzw.symm
  have hf : f w - f z ≠ 0 := sub_ne_zero.2 hfzw.symm
  have hF : F (f w) - F (f z) ≠ 0 := sub_ne_zero.2 fun h => hfzw (F.injective h).symm
  obtain ⟨q, hq⟩ : ∃ q : ℂ, q = (F (f w) - F (f z)) / (f w - f z) := ⟨_, rfl⟩
  have hq0 : q ≠ 0 := by rw [hq]; exact div_ne_zero hF hf
  have e0 : q = (‖q‖ : ℂ) * Complex.exp ((L (f z) (f w) : ℂ) * Complex.I) := by
    have h := harg (f z) (f w) hfzw
    rw [← hq] at h
    exact h
  have e1 : F (f w) - F (f z) = q * (f w - f z) := by rw [hq, div_mul_cancel₀ _ hf]
  have e2 : f w - f z = Complex.exp x * (w - z) := by rw [hx, div_mul_cancel₀ _ hwz]
  have e4 : w - z = (‖w - z‖ : ℂ) * Complex.exp ((Complex.arg (w - z) : ℂ) * Complex.I) :=
    (Complex.norm_mul_exp_arg_mul_I (w - z)).symm
  have e5 : Complex.exp (((L (f z) (f w) + x.im + Complex.arg (w - z) : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((L (f z) (f w) : ℂ) * Complex.I) * Complex.exp ((x.im : ℂ) * Complex.I) *
        Complex.exp ((Complex.arg (w - z) : ℂ) * Complex.I) := by
    rw [Complex.ofReal_add, Complex.ofReal_add, add_mul, add_mul, Complex.exp_add,
      Complex.exp_add]
  refine ⟨‖q‖ * Real.exp x.re * ‖w - z‖,
    mul_pos (mul_pos (norm_pos_iff.2 hq0) (Real.exp_pos _)) (norm_pos_iff.2 hwz), ?_⟩
  have e6 : q * (Complex.exp x * (w - z)) =
      ((‖q‖ : ℂ) * Complex.exp ((L (f z) (f w) : ℂ) * Complex.I)) *
        ((((Real.exp x.re : ℝ) : ℂ) * Complex.exp ((x.im : ℂ) * Complex.I)) *
          ((‖w - z‖ : ℂ) * Complex.exp ((Complex.arg (w - z) : ℂ) * Complex.I))) :=
    congrArg₂ (fun s t : ℂ => s * t) e0 (congrArg₂ (fun s t : ℂ => s * t) (to_exp x) e4)
  have e7 : F (f w) - F (f z) = q * (Complex.exp x * (w - z)) :=
    e1.trans (congrArg (fun t : ℂ => q * t) e2)
  rw [e7, e6, e5, Complex.ofReal_mul, Complex.ofReal_mul]
  ring

theorem to_arg_cont {x₀ x₂ : ℝ} (a : ℝ) :
    ContinuousOn (fun w : ℂ => Complex.arg (w - a)) (toE x₀ x₂ \ {(a : ℂ)}) := by
  intro w hw
  have him : ∀ z ∈ toE x₀ x₂ \ {(a : ℂ)}, 0 ≤ (z - (a : ℂ)).im := by
    intro z hz
    rw [Complex.sub_im, Complex.ofReal_im, sub_zero]
    exact toE_im hz.1
  have hsub : ContinuousWithinAt (fun z : ℂ => z - (a : ℂ)) (toE x₀ x₂ \ {(a : ℂ)}) w :=
    (continuous_id.sub continuous_const).continuousWithinAt
  by_cases hs : w - (a : ℂ) ∈ Complex.slitPlane
  · exact ContinuousAt.comp_continuousWithinAt (g := Complex.arg)
      (f := fun z : ℂ => z - (a : ℂ)) (Complex.continuousAt_arg hs) hsub
  · rw [Complex.mem_slitPlane_iff, not_or, not_lt, not_ne_iff] at hs
    have hne : w - (a : ℂ) ≠ 0 := sub_ne_zero.2 fun h => hw.2 h
    have hre : (w - (a : ℂ)).re < 0 := by
      refine lt_of_le_of_ne hs.1 fun h => hne ?_
      exact Complex.ext h hs.2
    exact ContinuousWithinAt.comp (g := Complex.arg) (f := fun z : ℂ => z - (a : ℂ))
      (t := {z : ℂ | 0 ≤ z.im})
      (Complex.continuousWithinAt_arg_of_re_neg_of_im_zero hre hs.2) hsub him

/-! ## Angles below the line -/

/-- A continuous angle with negative sine on a preconnected set stays in one interval. -/
theorem to_strip {V : Set ℂ} (hV : IsPreconnected V) (hne : V.Nonempty) {h : ℂ → ℝ}
    (hc : ContinuousOn h V) (hs : ∀ w ∈ V, Real.sin (h w) < 0) :
    ∃ k : ℤ, ∀ w ∈ V, h w ∈ Icc (k * (2 * Real.pi) - Real.pi) (k * (2 * Real.pi)) := by
  have hπ := Real.pi_pos
  have h2π : 0 < 2 * Real.pi := Real.two_pi_pos
  obtain ⟨w0, hw0⟩ := hne
  obtain ⟨k, hk⟩ : ∃ k : ℤ, k = ⌈h w0 / (2 * Real.pi)⌉ := ⟨_, rfl⟩
  have hk1 : h w0 ≤ k * (2 * Real.pi) := by
    have h1 := Int.le_ceil (h w0 / (2 * Real.pi))
    rw [← hk] at h1
    exact (div_le_iff₀ h2π).1 h1
  have hk2 : (k - 1) * (2 * Real.pi) < h w0 := by
    have h1 := Int.ceil_lt_add_one (h w0 / (2 * Real.pi))
    rw [← hk] at h1
    exact (lt_div_iff₀ h2π).1 (by linarith)
  have hk3 : k * (2 * Real.pi) - Real.pi ≤ h w0 := by
    by_contra hcon
    have h1 : 0 ≤ Real.sin (h w0 - k * (2 * Real.pi) + 2 * Real.pi) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    rw [Real.sin_add_two_pi, Real.sin_sub_int_mul_two_pi] at h1
    exact absurd (hs w0 hw0) (not_lt.2 h1)
  refine ⟨k, fun w hw => ⟨?_, ?_⟩⟩
  · by_contra hcon
    obtain ⟨v, hv, hve⟩ := hV.intermediate_value hw hw0 hc ⟨(not_le.1 hcon).le, hk3⟩
    have h1 : Real.sin (h v - k * (2 * Real.pi)) = 0 := by
      rw [hve, show (k : ℝ) * (2 * Real.pi) - Real.pi - k * (2 * Real.pi) = -Real.pi by ring,
        Real.sin_neg, Real.sin_pi, neg_zero]
    rw [Real.sin_sub_int_mul_two_pi] at h1
    exact absurd h1 (hs v hv).ne
  · by_contra hcon
    obtain ⟨v, hv, hve⟩ := hV.intermediate_value hw0 hw hc ⟨hk1, (not_le.1 hcon).le⟩
    have h1 : Real.sin (h v - k * (2 * Real.pi)) = 0 := by
      rw [hve, sub_self, Real.sin_zero]
    rw [Real.sin_sub_int_mul_two_pi] at h1
    exact absurd h1 (hs v hv).ne

/-- At the ends of the interval. -/
theorem to_end {k : ℤ} {x : ℝ} (hx : x ∈ Icc (k * (2 * Real.pi) - Real.pi) (k * (2 * Real.pi)))
    (hs : Real.sin x = 0) : (0 < Real.cos x → x = k * (2 * Real.pi)) ∧
      (Real.cos x < 0 → x = k * (2 * Real.pi) - Real.pi) := by
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = x - k * (2 * Real.pi) := ⟨_, rfl⟩
  have hsy : Real.sin y = 0 := by rw [hy, Real.sin_sub_int_mul_two_pi, hs]
  have hcy : Real.cos y = Real.cos x := by rw [hy, Real.cos_sub_int_mul_two_pi]
  have hy0 : y ≤ 0 := by linarith [hx.2]
  have hy1 : -Real.pi ≤ y := by linarith [hx.1]
  rcases eq_or_lt_of_le hy0 with e | hlt
  · have hc : Real.cos x = 1 := by rw [← hcy, e, Real.cos_zero]
    refine ⟨fun _ => by linarith, fun h => ?_⟩
    rw [hc] at h
    exact absurd h (by norm_num)
  · rcases eq_or_lt_of_le hy1 with e | hlt'
    · have hc : Real.cos x = -1 := by rw [← hcy, ← e, Real.cos_neg, Real.cos_pi]
      refine ⟨fun h => ?_, fun _ => by linarith⟩
      rw [hc] at h
      exact absurd h (by norm_num)
    · exact absurd hsy (Real.sin_neg_of_neg_of_neg_pi_lt hlt hlt').ne

/-- Points of the segment are limits of points of the half disk. -/
theorem to_closure {x₀ x₂ R b : ℝ} (hR : (x₂ - x₀) / 2 < R) (hb : b ∈ Icc x₀ x₂) :
    (b : ℂ) ∈ closure ({z : ℂ | 0 < z.im} ∩ Metric.ball (((x₀ + x₂) / 2 : ℝ) : ℂ) R) := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = |b - (x₀ + x₂) / 2| := ⟨_, rfl⟩
  have hmR : m < R := by
    rw [hm]
    refine lt_of_le_of_lt (abs_le.2 ⟨?_, ?_⟩) hR
    · linarith [hb.1]
    · linarith [hb.2]
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = min (ε / 2) ((R - m) / 2) := ⟨_, rfl⟩
  have hd0 : 0 < d := by
    rw [hd]
    exact lt_min (by linarith) (by linarith)
  have hd1 : d ≤ ε / 2 := by rw [hd]; exact min_le_left _ _
  have hd2 : d ≤ (R - m) / 2 := by rw [hd]; exact min_le_right _ _
  have hnd : ‖(d : ℂ) * Complex.I‖ = d := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd0]
  refine ⟨(b : ℂ) + (d : ℂ) * Complex.I, ⟨?_, ?_⟩, ?_⟩
  · show 0 < ((b : ℂ) + (d : ℂ) * Complex.I).im
    rw [Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im, mul_one, zero_add]
    exact hd0
  · rw [Metric.mem_ball, dist_eq_norm]
    have e : (b : ℂ) + (d : ℂ) * Complex.I - (((x₀ + x₂) / 2 : ℝ) : ℂ) =
        ((b - (x₀ + x₂) / 2 : ℝ) : ℂ) + (d : ℂ) * Complex.I := by
      rw [Complex.ofReal_sub b]
      ring
    have h1 : ‖((b - (x₀ + x₂) / 2 : ℝ) : ℂ)‖ = m := by
      rw [Complex.norm_real, Real.norm_eq_abs, hm]
    rw [e]
    refine lt_of_le_of_lt (norm_add_le _ _) ?_
    rw [h1, hnd]
    linarith
  · rw [dist_eq_norm, show (b : ℂ) - ((b : ℂ) + (d : ℂ) * Complex.I) = -((d : ℂ) * Complex.I) by
      ring, norm_neg, hnd]
    linarith

/-- The angles seen from one touching point. Here `h w` is a continuous angle of `G w - G a`. -/
theorem to_vertex {G : ℂ → ℂ} {x₀ x₂ R a : ℝ} (hR : (x₂ - x₀) / 2 < R) (ha : a ∈ Icc x₀ x₂)
    (hlow : ∀ z : ℂ, 0 < z.im → ‖z - (((x₀ + x₂) / 2 : ℝ) : ℂ)‖ < R → (G z).im < 0)
    (hGa : (G a).im = 0) {h : ℂ → ℝ} (hc : ContinuousOn h (toE x₀ x₂ \ {(a : ℂ)}))
    (hp : ∀ w ∈ toE x₀ x₂, w ≠ (a : ℂ) → ∃ r : ℝ, 0 < r ∧
      G w - G a = (r : ℂ) * Complex.exp ((h w : ℂ) * Complex.I)) :
    ∃ k : ℤ, ∀ b ∈ Icc x₀ x₂, b ≠ a → (G b).im = 0 →
      ((G a).re < (G b).re → h b = k * (2 * Real.pi)) ∧
        ((G b).re < (G a).re → h b = k * (2 * Real.pi) - Real.pi) := by
  obtain ⟨V, hVdef⟩ : ∃ V : Set ℂ,
      V = {z : ℂ | 0 < z.im} ∩ Metric.ball (((x₀ + x₂) / 2 : ℝ) : ℂ) R := ⟨_, rfl⟩
  have hcl : ∀ b ∈ Icc x₀ x₂, (b : ℂ) ∈ closure V := fun b hb => by
    rw [hVdef]
    exact to_closure hR hb
  have hVc : IsPreconnected V := by
    rw [hVdef]
    exact ((convex_halfSpace_im_gt 0).inter (convex_ball _ _)).isPreconnected
  have hVne : V.Nonempty := closure_nonempty_iff.1 ⟨_, hcl a ha⟩
  have hVim : ∀ w ∈ V, 0 < w.im := fun w hw => by
    rw [hVdef] at hw
    exact hw.1
  have hVne' : ∀ w ∈ V, w ≠ (a : ℂ) := fun w hw e => by
    have h1 := hVim w hw
    rw [e, Complex.ofReal_im] at h1
    exact lt_irrefl _ h1
  have hVE : V ⊆ toE x₀ x₂ \ {(a : ℂ)} := fun w hw => ⟨Or.inl (hVim w hw), hVne' w hw⟩
  have hparts : ∀ w ∈ toE x₀ x₂, w ≠ (a : ℂ) → ∃ r : ℝ, 0 < r ∧
      (G w).re - (G a).re = r * Real.cos (h w) ∧ (G w).im = r * Real.sin (h w) := by
    intro w hw hwa
    obtain ⟨r, hr, e⟩ := hp w hw hwa
    refine ⟨r, hr, ?_, ?_⟩
    · have h1 := congrArg Complex.re e
      rwa [Complex.sub_re, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re] at h1
    · have h1 := congrArg Complex.im e
      rwa [Complex.sub_im, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im, hGa,
        sub_zero] at h1
  have hsin : ∀ w ∈ V, Real.sin (h w) < 0 := by
    intro w hw
    obtain ⟨r, hr, -, e⟩ := hparts w (hVE hw).1 (hVne' w hw)
    have h1 : (G w).im < 0 := by
      have hw' := hw
      rw [hVdef] at hw'
      refine hlow w hw'.1 ?_
      have h2 := hw'.2
      rwa [Metric.mem_ball, dist_eq_norm] at h2
    by_contra hcon
    have h2 := mul_nonneg hr.le (not_lt.1 hcon)
    rw [← e] at h2
    exact absurd h1 (not_lt.2 h2)
  obtain ⟨k, hk⟩ := to_strip hVc hVne (hc.mono hVE) hsin
  refine ⟨k, fun b hb hba hGb => ?_⟩
  have hbE : (b : ℂ) ∈ toE x₀ x₂ := toE_real hb
  have hba' : (b : ℂ) ≠ (a : ℂ) := fun e => hba (Complex.ofReal_injective e)
  have hmem : h b ∈ Icc (k * (2 * Real.pi) - Real.pi) (k * (2 * Real.pi)) := by
    have h1 : ContinuousWithinAt h V (b : ℂ) := (hc b ⟨hbE, hba'⟩).mono hVE
    have h2 := h1.mem_closure (hcl b hb) fun w hw => hk w hw
    rwa [isClosed_Icc.closure_eq] at h2
  obtain ⟨r, hr, e1, e2⟩ := hparts b hbE hba'
  have hs0 : Real.sin (h b) = 0 := by
    rw [hGb] at e2
    exact (mul_eq_zero.1 e2.symm).resolve_left hr.ne'
  obtain ⟨h3, h4⟩ := to_end hmem hs0
  refine ⟨fun hlt => h3 ?_, fun hlt => h4 ?_⟩
  · have h5 : 0 < r * Real.cos (h b) := by rw [← e1]; linarith
    exact (mul_pos_iff_of_pos_left hr).1 h5
  · by_contra hcon
    have h5 := mul_nonneg hr.le (not_lt.1 hcon)
    rw [← e1] at h5
    linarith

theorem to_arg_pos {a b : ℝ} (h : a < b) : Complex.arg ((b : ℂ) - (a : ℂ)) = 0 := by
  rw [← Complex.ofReal_sub]
  exact Complex.arg_ofReal_of_nonneg (by linarith)

theorem to_arg_neg {a b : ℝ} (h : b < a) : Complex.arg ((b : ℂ) - (a : ℂ)) = Real.pi := by
  rw [← Complex.ofReal_sub]
  exact Complex.arg_ofReal_of_neg (by linarith)

end TouchOrder

theorem touch_order (F : ℂ ≃ₜ ℂ) (L : ℂ → ℂ → ℝ)
    (hL : ContinuousOn (fun p : ℂ × ℂ => L p.1 p.2) {p | p.1 ≠ p.2})
    (harg : ∀ z w : ℂ, z ≠ w → (F w - F z) / (w - z) =
      (‖(F w - F z) / (w - z)‖ : ℂ) * Complex.exp ((L z w : ℂ) * Complex.I))
    (f : ℂ → ℂ) {x₀ x₁ x₂ R : ℝ} (h01 : x₀ < x₁) (h12 : x₁ < x₂) (hR : (x₂ - x₀) / 2 < R)
    (hf : DifferentiableOn ℂ f {z | 0 < z.im})
    (hc : ContinuousOn f ({z | 0 < z.im} ∪ ((↑) : ℝ → ℂ) '' Icc x₀ x₂))
    (hi : InjOn f ({z | 0 < z.im} ∪ ((↑) : ℝ → ℂ) '' Icc x₀ x₂))
    (hlow : ∀ z : ℂ, 0 < z.im → ‖z - (((x₀ + x₂) / 2 : ℝ) : ℂ)‖ < R → (F (f z)).im < 0)
    (h0 : (F (f x₀)).im = 0) (h1 : (F (f x₁)).im = 0) (h2 : (F (f x₂)).im = 0)
    (hlt01 : (F (f x₀)).re < (F (f x₁)).re) (hlt12 : (F (f x₁)).re < (F (f x₂)).re) : False := by
  have hc' : ContinuousOn f (TouchOrder.toE x₀ x₂) := hc
  have hi' : InjOn f (TouchOrder.toE x₀ x₂) := hi
  have m0 : x₀ ∈ Icc x₀ x₂ := ⟨le_rfl, (h01.trans h12).le⟩
  have m1 : x₁ ∈ Icc x₀ x₂ := ⟨h01.le, h12.le⟩
  have m2 : x₂ ∈ Icc x₀ x₂ := ⟨(h01.trans h12).le, le_rfl⟩
  -- the logarithm of the difference quotient
  obtain ⟨l, hlc, hle⟩ := TouchOrder.to_log (T := TouchOrder.toT x₀ x₂)
    (TouchOrder.to_center x₀ x₂) (fun p hp t ht0 ht1 => TouchOrder.to_star hp ht0 ht1)
    (TouchOrder.toQ_cont hf hc') (fun p hp => TouchOrder.toQ_ne hf hi' hp)
  have hT : ∀ z ∈ TouchOrder.toE x₀ x₂, ∀ w ∈ TouchOrder.toE x₀ x₂, z ≠ w →
      ((z, w) : ℂ × ℂ) ∈ TouchOrder.toT x₀ x₂ := fun z hz w hw hzw =>
    ⟨hz, hw, fun e => absurd e hzw⟩
  have hfne : ∀ z ∈ TouchOrder.toE x₀ x₂, ∀ w ∈ TouchOrder.toE x₀ x₂, z ≠ w → f z ≠ f w :=
    fun z hz w hw hzw e => hzw (hi' hz hw e)
  -- the symmetric part of the angle
  obtain ⟨S, hS⟩ : ∃ S : ℝ → ℝ → ℝ, ∀ a b : ℝ, S a b =
      L (f a) (f b) + (l ((a : ℂ), (b : ℂ))).im := ⟨_, fun _ _ => rfl⟩
  have hsymm : ∀ a ∈ Icc x₀ x₂, ∀ b ∈ Icc x₀ x₂, a ≠ b → S a b = S b a := by
    intro a ha b hb hab
    have hab' : (a : ℂ) ≠ (b : ℂ) := fun e => hab (Complex.ofReal_injective e)
    have ea := TouchOrder.toE_real ha
    have eb := TouchOrder.toE_real hb
    have e1 := TouchOrder.to_symm_L F L hL harg (hfne _ ea _ eb hab')
    have e2 : (l ((a : ℂ), (b : ℂ))).im = (l ((b : ℂ), (a : ℂ))).im :=
      TouchOrder.to_symm_l hlc hle (hT _ ea _ eb hab')
    rw [hS, hS, e1, e2]
  -- the angles seen from a touching point
  have hvert : ∀ a ∈ Icc x₀ x₂, (F (f a)).im = 0 → ∃ k : ℤ, ∀ b ∈ Icc x₀ x₂, b ≠ a →
      (F (f b)).im = 0 →
      ((F (f a)).re < (F (f b)).re →
          S a b + Complex.arg ((b : ℂ) - (a : ℂ)) = k * (2 * Real.pi)) ∧
        ((F (f b)).re < (F (f a)).re →
          S a b + Complex.arg ((b : ℂ) - (a : ℂ)) = k * (2 * Real.pi) - Real.pi) := by
    intro a ha hGa
    have ea := TouchOrder.toE_real ha
    have hcont : ContinuousOn (fun w : ℂ => L (f a) (f w) + (l ((a : ℂ), w)).im +
        Complex.arg (w - (a : ℂ))) (TouchOrder.toE x₀ x₂ \ {(a : ℂ)}) := by
      have c1 : ContinuousOn (fun w : ℂ => L (f a) (f w)) (TouchOrder.toE x₀ x₂ \ {(a : ℂ)}) :=
        hL.comp (f := fun w : ℂ => (f a, f w))
          (continuousOn_const.prodMk (hc'.mono fun w hw => hw.1))
          fun w hw => hfne _ ea _ hw.1 fun e => hw.2 e.symm
      have c2 : ContinuousOn (fun w : ℂ => (l ((a : ℂ), w)).im)
          (TouchOrder.toE x₀ x₂ \ {(a : ℂ)}) :=
        Complex.continuous_im.comp_continuousOn (hlc.comp (f := fun w : ℂ => ((a : ℂ), w))
          (continuous_const.prodMk continuous_id).continuousOn
          fun w hw => hT _ ea _ hw.1 fun e => hw.2 e.symm)
      exact (c1.add c2).add (TouchOrder.to_arg_cont a)
    obtain ⟨k, hk⟩ := TouchOrder.to_vertex (G := fun z => F (f z)) hR ha hlow hGa hcont
      (fun w hw hwa => by
        have hq : Complex.exp (l ((a : ℂ), w)) = (f w - f a) / (w - a) := by
          rw [hle _ (hT _ ea _ hw hwa.symm)]
          exact TouchOrder.toQ_off f (p := ((a : ℂ), w)) hwa.symm
        exact TouchOrder.to_polar F L harg hwa.symm (hfne _ ea _ hw hwa.symm) hq)
    refine ⟨k, fun b hb hba hGb => ?_⟩
    rw [hS]
    exact hk b hb hba hGb
  obtain ⟨k0, hk0⟩ := hvert x₀ m0 h0
  obtain ⟨k1, hk1⟩ := hvert x₁ m1 h1
  obtain ⟨k2, hk2⟩ := hvert x₂ m2 h2
  have hlt02 := hlt01.trans hlt12
  have h02 := h01.trans h12
  have a01 := (hk0 x₁ m1 h01.ne' h1).1 hlt01
  have a02 := (hk0 x₂ m2 h02.ne' h2).1 hlt02
  have a10 := (hk1 x₀ m0 h01.ne h0).2 hlt01
  have a12 := (hk1 x₂ m2 h12.ne' h2).1 hlt12
  have a20 := (hk2 x₀ m0 h02.ne h0).2 hlt02
  have a21 := (hk2 x₁ m1 h12.ne h1).2 hlt12
  rw [TouchOrder.to_arg_pos h01] at a01
  rw [TouchOrder.to_arg_pos h02] at a02
  rw [TouchOrder.to_arg_neg h01] at a10
  rw [TouchOrder.to_arg_pos h12] at a12
  rw [TouchOrder.to_arg_neg h02] at a20
  rw [TouchOrder.to_arg_neg h12] at a21
  have s1 := hsymm x₀ m0 x₁ m1 h01.ne
  have s2 := hsymm x₀ m0 x₂ m2 h02.ne
  have s3 := hsymm x₁ m1 x₂ m2 h12.ne
  have hπ := Real.pi_pos
  linarith
