import IGBlueprint.Lib.N59_1FinTst
import IGBlueprint.Lib.N4_5X

/-!
# Node 67.1: the chart of a slit domain after a change of the point at infinity

`f` is the chart of a slit domain (`Slit` of 59.1) and `q` is a free real point, `f p = q`. After the map `jp c d q ζ = c - d/(ζ-q)` of the plane, which sends `q`
to infinity, the domain has the chart `mf c d q p f = jp c d q ∘ f ∘ np p`, where `np p z = p z/(z+p)` sends infinity to `p`. It is again the chart of a slit domain
(`Slit.mob`, `Tip.mob`). So two walks to different targets can be compared in one plane in which both targets are ordinary real points.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real ComplexConjugate ComplexOrder

namespace IGBlueprint.Lib.N67_1Fin

open IGBlueprint.Lib.N59_1Fin
open IGBlueprint.Lib.N27_4Fin (Plate)
open IGBlueprint.Lib.N59_2Fin (isOpen_uh)
open QuantumZipper (Hbar)

/-- The change of the plane: `q` goes to infinity, infinity goes to `c`. -/
def jp (c d q : ℝ) (ζ : ℂ) : ℂ := c - d / (ζ - q)

/-- The change of the source: infinity goes to `p`, `0` is fixed. -/
def np (p : ℝ) (z : ℂ) : ℂ := p * z / (z + p)

open Classical in
/-- The new chart. -/
def mf (c d q p : ℝ) (f : ℂ → ℂ) (z : ℂ) : ℂ := if z = ((-p : ℝ) : ℂ) then c else jp c d q (f (np p z))

/-- The new argument. -/
def ma (q p : ℝ) (f : ℂ → ℂ) (θ : ℂ → ℝ) (z : ℂ) : ℝ :=
  θ (np p z) + -2 * Complex.arg (p * (q - f (np p z))) + -2 * Complex.arg (p * (z + p))

variable {c d q p r : ℝ} {T T' : Set ℂ} {a : ℂ} {f : ℂ → ℂ} {θ : ℂ → ℝ}

/-! ### Free real points -/

/-- The set on which a chart may be compared with the identity. -/
def freeSet (f : ℂ → ℂ) (T : Set ℂ) : Set ℂ := {z | z.im ≠ 0} ∪ {z | f (fold z) ∉ T}

theorem over_id (hf : Plate f θ) (hT : IsClosed T) (hr : ∀ x : ℝ, f x ∉ T → (f x).im = 0) : Over f (fun z => z) (freeSet f T) := by
  refine ⟨(isOpen_ne.preimage Complex.continuous_im).union (hT.isOpen_compl.preimage (cont_fold hf)), ?_, fun z _ hz' => ⟨f z, hf.up hz', rfl⟩, ?_⟩
  · rintro z (h | h)
    · exact Or.inl (by show (conj z).im ≠ 0; rw [Complex.conj_im]; exact neg_ne_zero.2 h)
    · exact Or.inr (by show f (fold (conj z)) ∉ T; rw [fold_conj]; exact h)
  · rintro x (h | h) ⟨w, hw, he⟩
    · exact h (Complex.ofReal_im x)
    · have h1 : f x ∉ T := by have h' : f (fold x) ∉ T := h; rwa [fold_real] at h'
      have h2 : 0 < w.im := hw
      rw [show w = f x from he, hr x h1] at h2
      exact lt_irrefl _ h2

theorem trans_id (hf : Plate f θ) {U : Set ℂ} (hU : Over f (fun z => z) U) {z : ℂ} (hz : z ∈ U) (h : z ∈ Hbar) : trans f (fun z => z) z = f z :=
  trans_eq hf N28_2P2.plate_id hU hz h

/-- **A chart is increasing on the free real points.** -/
theorem free_mono (h : Slit r T a f θ) {x y : ℝ} (hxy : x < y) (hx : f x ∉ T) (hy : f y ∉ T) : (f x).re < (f y).re := by
  have hU := over_id h.plate h.closed fun x hx => (h.free_real hx).2.1
  have hxU : (x : ℂ) ∈ freeSet f T := Or.inr (by show f (fold x) ∉ T; rwa [fold_real])
  have hyU : (y : ℂ) ∈ freeSet f T := Or.inr (by show f (fold y) ∉ T; rwa [fold_real])
  have ht : ∀ {x : ℝ}, f x ∉ T → Tendsto (fun z => θ z - (fun _ => (0 : ℝ)) (trans f (fun z => z) z)) (𝓝[H] (x : ℂ)) (𝓝 0) := fun {x} hx => by
    simpa using h.flat x (h.free_real hx).1 hx
  by_contra hn
  rcases (not_lt.1 hn).eq_or_lt with h1 | h1
  · have h2 : f x = f y := by rw [real_of (h.free_real hx).2.1, real_of (h.free_real hy).2.1, h1]
    exact hxy.ne (Complex.ofReal_injective (h.single (real_mem x) (real_mem y) h2 hx))
  · have h2 := turn_back h.plate N28_2P2.plate_id hU hxy one_pos (fun z hz => Or.inl (show (0 : ℝ) < z.im from hz.2).ne') hxU hyU (ht hx) (ht hy)
      (by rwa [trans_id h.plate hU hxU (real_mem x), trans_id h.plate hU hyU (real_mem y)])
    rw [abs_zero] at h2
    linarith [Real.pi_pos]

/-- If the argument is zero at the real points around a free point, then also there. -/
theorem flat_near (hf : Plate f θ) (hT : IsClosed T) (hr : ∀ x : ℝ, f x ∉ T → (f x).im = 0) {x : ℝ} (hx : f x ∉ T)
    (h : ∀ y : ℝ, y ≠ x → f y ∉ T → Tendsto θ (𝓝[H] (y : ℂ)) (𝓝 0)) : Tendsto θ (𝓝[H] (x : ℂ)) (𝓝 0) := by
  have hU := over_id hf hT hr
  have hxU : (x : ℂ) ∈ freeSet f T := Or.inr (by show f (fold x) ∉ T; rwa [fold_real])
  obtain ⟨n, h1, ⟨V, hV, h2⟩, -⟩ := trans_turn hf N28_2P2.plate_id hU hxU
  simp only [sub_zero] at h1 h2
  have hc : Tendsto (fun y : ℝ => (y : ℂ)) (𝓝[≠] x) (𝓝 (x : ℂ)) := (Complex.continuous_ofReal.tendsto x).mono_left nhdsWithin_le_nhds
  have hO : {z | f (fold z) ∉ T} ∈ 𝓝 (x : ℂ) := (hT.isOpen_compl.preimage (cont_fold hf)).mem_nhds (by show f (fold x) ∉ T; rwa [fold_real])
  have hne : ∀ᶠ y in 𝓝[≠] x, y ∈ ({x}ᶜ : Set ℝ) := self_mem_nhdsWithin
  obtain ⟨y, hy, hyV, hyT⟩ := (hne.and ((hc.eventually hV).and (hc.eventually hO))).exists
  have hyT' : f y ∉ T := by have h' : f (fold y) ∉ T := hyT; rwa [fold_real] at h'
  have := neBot_real y
  have h3 := tendsto_nhds_unique (h2 y hyV) (h y hy hyT')
  rwa [h3] at h1

/-! ### The two Möbius maps -/

theorem ne_real {z : ℂ} (hz : z ∈ H) (x : ℝ) : z ≠ x := fun h => by
  have h1 : 0 < z.im := hz
  rw [h, Complex.ofReal_im] at h1; exact lt_irrefl _ h1

theorem add_ne {z : ℂ} (h : z ≠ ((-p : ℝ) : ℂ)) : z + p ≠ 0 := fun h1 => h (by push_cast; linear_combination h1)

theorem np_im (p : ℝ) (z : ℂ) : (np p z).im = p ^ 2 * z.im / Complex.normSq (z + p) := by
  unfold np
  rw [Complex.div_im]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im]
  ring

theorem np_up (hp : p ≠ 0) {z : ℂ} (hz : z ∈ H) : np p z ∈ H := by
  show 0 < (np p z).im
  rw [np_im p]
  have h1 : 0 < Complex.normSq (z + p) := Complex.normSq_pos.2 (add_ne (ne_real hz _))
  have h2 : 0 < z.im := hz
  positivity

theorem np_hbar (hp : p ≠ 0) {z : ℂ} (hz : z ∈ Hbar) : np p z ∈ Hbar := by
  show 0 ≤ (np p z).im
  rw [np_im p]
  have h2 : 0 ≤ z.im := hz
  have h1 := Complex.normSq_nonneg (z + p)
  positivity

theorem np_zero (p : ℝ) : np p 0 = 0 := by simp [np]

theorem np_sub {z : ℂ} (h : z ≠ ((-p : ℝ) : ℂ)) : np p z - p = -(p ^ 2 / (z + p)) := by
  have := add_ne h
  unfold np; field_simp; ring

theorem np_ne (hp : p ≠ 0) {z : ℂ} (h : z ≠ ((-p : ℝ) : ℂ)) : np p z ≠ p := fun h1 => by
  have h2 := np_sub h
  rw [h1, sub_self] at h2
  have h3 : (p : ℂ) ^ 2 / (z + p) ≠ 0 := div_ne_zero (pow_ne_zero _ (Complex.ofReal_ne_zero.2 hp)) (add_ne h)
  exact h3 (by linear_combination h2)

/-- The inverse of `np p` is `np (-p)`, up to the signs. -/
theorem np_np (hp : p ≠ 0) {z : ℂ} (h : z ≠ ((-p : ℝ) : ℂ)) : np (-p) (np p z) = z := by
  have h1 := add_ne h
  have hp' : (p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hp
  have h2 : np p z + ((-p : ℝ) : ℂ) ≠ 0 := by push_cast; rw [← sub_eq_add_neg]; exact sub_ne_zero.2 (np_ne hp h)
  have h3 : np p z + ((-p : ℝ) : ℂ) = -(p ^ 2 / (z + p)) := by push_cast; rw [← sub_eq_add_neg]; exact np_sub h
  unfold np at h2 h3 ⊢
  rw [h3]; push_cast; field_simp

theorem np_inj (hp : p ≠ 0) : InjOn (np p) {z | z ≠ ((-p : ℝ) : ℂ)} := fun z hz w hw h => by rw [← np_np hp hz, h, np_np hp hw]

theorem np_deriv {z : ℂ} (h : z ≠ ((-p : ℝ) : ℂ)) : HasDerivAt (np p) (((p ^ 2 : ℝ) : ℂ) / (z + p) ^ 2) z := by
  have h1 := add_ne h
  have h2 := ((hasDerivAt_id z).const_mul (p : ℂ)).div ((hasDerivAt_id z).add_const (p : ℂ)) h1
  refine h2.congr_deriv ?_
  simp only [id]; push_cast; congr 1; ring

theorem np_cont {z : ℂ} (h : z ≠ ((-p : ℝ) : ℂ)) : ContinuousAt (np p) z := (np_deriv h).continuousAt

theorem np_real (p x : ℝ) : np p x = ((p * x / (x + p) : ℝ) : ℂ) := by unfold np; push_cast; rfl

theorem jp_deriv {ζ : ℂ} (h : ζ ≠ q) : HasDerivAt (jp c d q) ((d : ℂ) / (ζ - q) ^ 2) ζ := by
  have h1 := sub_ne_zero.2 h
  have h2 := ((hasDerivAt_const ζ (d : ℂ)).div ((hasDerivAt_id ζ).sub_const (q : ℂ)) h1).const_sub (c : ℂ)
  refine h2.congr_deriv ?_
  simp only [id]; ring

theorem jp_cont {ζ : ℂ} (h : ζ ≠ q) : ContinuousAt (jp c d q) ζ := (jp_deriv h).continuousAt

theorem jp_inj (hd : d ≠ 0) : InjOn (jp c d q) {ζ | ζ ≠ q} := fun ζ hζ ξ hξ h => by
  have h1 : ζ - q ≠ 0 := sub_ne_zero.2 hζ
  have h2 : ξ - q ≠ 0 := sub_ne_zero.2 hξ
  have hd' : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hd
  have h3 : (d : ℂ) / (ζ - q) = d / (ξ - q) := by unfold jp at h; linear_combination -h
  rw [div_eq_div_iff h1 h2] at h3
  have := mul_left_cancel₀ hd' h3
  linear_combination -this

theorem jp_im (ζ : ℂ) : (jp c d q ζ).im = d * ζ.im / Complex.normSq (ζ - q) := by
  unfold jp
  rw [Complex.sub_im, Complex.div_im]
  simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.sub_im]
  ring

theorem jp_up (hd : 0 < d) {ζ : ℂ} (h : ζ ∈ H) : jp c d q ζ ∈ H := by
  show 0 < (jp c d q ζ).im
  rw [jp_im]
  have h1 : 0 < Complex.normSq (ζ - q) := Complex.normSq_pos.2 (sub_ne_zero.2 (ne_real h q))
  have h2 : 0 < ζ.im := h
  positivity

theorem jp_real (c d q x : ℝ) : jp c d q x = ((c - d / (x - q) : ℝ) : ℂ) := by unfold jp; push_cast; rfl

/-- The argument of `e/ζ²`. -/
theorem argOf_sq {e s : ℝ} (he : 0 < e) (hs : s ≠ 0) {ζ : ℂ} (h : ζ ≠ 0) : ArgOf (-2 * Complex.arg (s * ζ)) ((e : ℂ) / ζ ^ 2) := by
  have hs' : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs
  have hw : (s : ℂ) * ζ ≠ 0 := mul_ne_zero hs' h
  have he' : (e : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 he.ne'
  refine ⟨div_ne_zero he' (pow_ne_zero _ h), ?_⟩
  set w := (s : ℂ) * ζ with hw'
  have h1 : (‖w‖ : ℂ) * cis w.arg = w := Complex.norm_mul_exp_arg_mul_I w
  have h2 : cis (-2 * w.arg) * cis w.arg ^ 2 = 1 := by
    unfold cis
    rw [← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_zero]; congr 1; push_cast; ring
  have h3 : (‖w‖ : ℂ) ≠ 0 := by simpa using hw
  have h4 : ‖(e : ℂ) / ζ ^ 2‖ = e / ‖ζ‖ ^ 2 := by rw [norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg he.le]
  have h5 : ‖w‖ = |s| * ‖ζ‖ := by rw [hw', norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have h6 : (‖ζ‖ : ℂ) ≠ 0 := by simpa using h
  have h7 : (|s| : ℝ) ^ 2 = s ^ 2 := sq_abs s
  have h8 : ζ ^ 2 = (‖ζ‖ : ℂ) ^ 2 * cis w.arg ^ 2 := by
    have h9 : w ^ 2 = (s : ℂ) ^ 2 * ζ ^ 2 := by rw [hw']; ring
    have h10 : (‖w‖ : ℂ) ^ 2 = (s : ℂ) ^ 2 * (‖ζ‖ : ℂ) ^ 2 := by
      rw [h5, ← Complex.ofReal_pow, mul_pow, h7]; push_cast; ring
    have h11 : w ^ 2 = (‖w‖ : ℂ) ^ 2 * cis w.arg ^ 2 := by rw [← mul_pow, h1]
    refine mul_left_cancel₀ (pow_ne_zero 2 hs') (h9.symm.trans ?_)
    rw [h11, h10]; ring
  rw [h4, h8]
  have h9 : cis w.arg ≠ 0 := Complex.exp_ne_zero _
  push_cast at h2 ⊢
  rw [div_mul_eq_mul_div, div_eq_div_iff (mul_ne_zero (pow_ne_zero 2 h6) (pow_ne_zero 2 h9)) (pow_ne_zero 2 h6)]
  linear_combination (-(e : ℂ) * (‖ζ‖ : ℂ) ^ 2) * h2

end IGBlueprint.Lib.N67_1Fin
