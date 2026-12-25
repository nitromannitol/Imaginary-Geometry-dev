import IGBlueprint.Lib.NoCrossLocal
import IGBlueprint.Lib.N27_1Q5
import IGBlueprint.Lib.N27_3FinArg
import IGBlueprint.Lib.N28_2FinCo

/-!
# From passages to strands of the logarithmic plane

`A.pos = exp ∘ x`. The lift of the secants of `x` is `A.arg` minus the turning of the exponential map.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.NoCross

/-- The lift of the short secants of `x` which belongs to the passage `A` with `A.pos = exp ∘ x`. -/
def lsec (A : Passage) (x : ℝ → ℂ) : ℝ → ℝ → ℝ := fun s t => A.arg s t - expTurn (x s) (x t)

variable {A B : Passage} {x y : ℝ → ℂ} {k o s t d : ℝ} {e : Side} {m : ℤ}

private theorem argOf_quot {a b : ℝ} {z w : ℂ} (hz : ArgOf a z) (hw : ArgOf b w) : ArgOf (a - b) (z / w) := by
  refine ⟨div_ne_zero hz.1 hw.1, ?_⟩
  have h : cis (a - b) = cis a / cis b := by
    unfold cis
    rw [← Complex.exp_sub]
    congr 1
    push_cast
    ring
  rw [h, norm_div, Complex.ofReal_div, div_mul_div_comm, ← hz.2, ← hw.2]

theorem sec_of (hx : Continuous x) (hA : A.pos = fun r => Complex.exp (x r)) (h : A.localArc s) :
    Sec x (lsec A x) s := by
  obtain ⟨d, hd, -, -, hi, hL⟩ := h
  have h1 : ∀ᶠ r in 𝓝 s, dist (x r) (x s) < 1 := Metric.tendsto_nhds.1 (hx.tendsto s) 1 one_pos
  obtain ⟨η, hη, h2⟩ := Metric.eventually_nhds_iff.1 h1
  obtain ⟨w, hw, hwd, hwe⟩ : ∃ w : ℝ, 0 < w ∧ w ≤ d ∧ w ≤ η / 2 :=
    ⟨min d (η / 2), lt_min hd (by linarith), min_le_left _ _, min_le_right _ _⟩
  have hsub : Icc (s - w) (s + w) ⊆ Icc (s - d) (s + d) := Icc_subset_Icc (by linarith) (by linarith)
  have hnear : ∀ r ∈ Icc (s - w) (s + w), dist (x r) (x s) < 1 := by
    intro r hr
    refine h2 ?_
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hr.1, hr.2]
  have him : ∀ u ∈ Icc (s - w) (s + w), ∀ v ∈ Icc (s - w) (s + w), |(x v - x u).im| < π := by
    intro u hu v hv
    calc |(x v - x u).im| ≤ ‖x v - x u‖ := Complex.abs_im_le_norm _
      _ = dist (x v) (x u) := (dist_eq_norm _ _).symm
      _ ≤ dist (x v) (x s) + dist (x u) (x s) := dist_triangle_right _ _ _
      _ < 1 + 1 := add_lt_add (hnear v hv) (hnear u hu)
      _ < π := by linarith [Real.pi_gt_three]
  have hinj : InjOn x (Icc (s - w) (s + w)) := fun u hu v hv huv =>
    hi (hsub hu) (hsub hv) (by simp only [hA, huv])
  refine ⟨w, hw, hx.continuousOn, hinj, ?_, ?_⟩
  · have hD : {p : ℝ × ℝ | s - w ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ s + w} ⊆ secantDomain (Icc (s - d) (s + d)) := by
      rintro p ⟨h1, h2, h3⟩
      exact ⟨hsub ⟨h1, by linarith⟩, hsub ⟨by linarith, h3⟩, h2⟩
    have ha : ContinuousOn (fun p : ℝ × ℝ => A.arg p.1 p.2) {p | s - w ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ s + w} :=
      hL.1.mono hD
    show ContinuousOn (fun p : ℝ × ℝ => A.arg p.1 p.2 - expTurn (x p.1) (x p.2))
      {p | s - w ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ s + w}
    refine ha.sub (IGBlueprint.Lib.N27_1Q5.expTurn_cont (a := fun p : ℝ × ℝ => x p.1) (b := fun p : ℝ × ℝ => x p.2)
      (hx.comp continuous_fst).continuousOn (hx.comp continuous_snd).continuousOn ?_)
    rintro p ⟨h1, h2, h3⟩
    exact him _ ⟨h1, by linarith⟩ _ ⟨by linarith, h3⟩
  · intro u v h1 huv h3
    have hu : u ∈ Icc (s - w) (s + w) := ⟨h1, by linarith⟩
    have hv : v ∈ Icc (s - w) (s + w) := ⟨by linarith, h3⟩
    have ha : ArgOf (A.arg u v) (A.pos v - A.pos u) := hL.2 (u, v) ⟨hsub hu, hsub hv, huv⟩
    simp only [hA] at ha
    have hq := IGBlueprint.Lib.N27_1Q5.argOf_expTurn (him u hu v hv)
    have hne : x u ≠ x v := fun c => huv.ne (hinj hu hv c)
    have h0 : Complex.exp (x v) - Complex.exp (x u) ≠ 0 := ha.1
    have h4 : (Complex.exp (x v) - Complex.exp (x u)) / IGBlueprint.Lib.N4_2.dd Complex.exp (x u) (x v)
        = x v - x u := by
      have e2 : (Complex.exp (x u) - Complex.exp (x v)) / (x u - x v)
          = (Complex.exp (x v) - Complex.exp (x u)) / (x v - x u) := by
        rw [← neg_sub (Complex.exp (x v)), ← neg_sub (x v), neg_div_neg_eq]
      unfold IGBlueprint.Lib.N4_2.dd
      rw [ite_eq_right hne, e2, div_div_eq_mul_div, mul_div_cancel_left₀ _ h0]
    have := argOf_quot ha hq
    rw [h4] at this
    exact this

private theorem expTurn_deck (m : ℤ) (u v : ℂ) : expTurn (deck m u) (deck m v) = expTurn u v + fullTurn * m := by
  have h1 : deck m v - deck m u = v - u := by unfold deck; ring
  have h3 : (deck m u).im = u.im + fullTurn * m := by
    unfold deck
    simp [Complex.add_im, Complex.mul_im, Complex.mul_re]
  unfold expTurn
  rw [h3]
  by_cases h : u = v
  · subst h
    rw [ite_eq_left rfl, ite_eq_left rfl]
    ring
  · have h' : deck m u ≠ deck m v := fun c => h (add_right_cancel c)
    rw [ite_eq_right h, ite_eq_right h', h1]
    ring

private theorem lam_up (hA : A.pos = fun r => Complex.exp (x r)) (f : Flattening) (m : ℤ) (u v : ℝ) :
    lsec A x u v + Lam f (up m x u) (up m x v) = f.angle A u v + fullTurn * m := by
  simp only [lsec, Lam, Flattening.angle, up, exp_deck, expTurn_deck, hA]
  ring

private theorem lam_self (hA : A.pos = fun r => Complex.exp (x r)) (f : Flattening) (u v : ℝ) :
    lsec A x u v + Lam f (x u) (x v) = f.angle A u v := by
  simp only [lsec, Lam, Flattening.angle, hA]
  ring

private theorem str_iff (hA : A.pos = fun r => Complex.exp (x r)) (f : Flattening) (m : ℤ) (s : ℝ) :
    Str f (up m x) s ↔ f.straight A s := by
  simp only [Str, Flattening.straight, up, exp_deck, hA]

private theorem ht_eq (hA : A.pos = fun r => Complex.exp (x r)) (f : Flattening) (e : Side) (u : ℝ) :
    ht f e x u = f.height e A u := by
  simp only [ht, Flattening.height, hA]

/-- An arrival with a height gap, read in the logarithmic plane. -/
theorem signed_iff (hA : A.pos = fun r => Complex.exp (x r)) (hB : B.pos = fun r => Complex.exp (y r))
    (as : A.localArc s) (bt : B.localArc t) (h : deck m (x s) = y t) :
    ({ A with offset := o } : Passage).signed B k s t e d ↔
      ∃ D : ℤ, Arr (up m x) y (lsec A x) (lsec B y) s t e D ∧ d = B.offset - o + m * period k + period k * D := by
  have hp : A.pos s = B.pos t := by rw [hA, hB]; simp only [← h, exp_deck]
  constructor
  · rintro ⟨-, f, h1, ⟨h2, h2'⟩, m', n, ⟨h3, h4⟩, h5⟩
    have h1' : f.straight A s := h1
    have h5' : d = B.offset - o + ((n - m' : ℤ) : ℝ) * period k := h5
    refine ⟨n - (m' + m), ⟨f, (str_iff hA f m s).2 h1', ?_, ?_, m' + m, n, rfl, ?_, ?_⟩, ?_⟩
    · exact h2.mono fun u hu => by rw [ht_eq hB]; exact hu
    · exact h2'.mono fun u hu => by rw [ht_eq hB]; exact hu
    · exact h3.mono fun u hu => by
        have hu' : f.angle A s u = fullTurn * m' := hu
        rw [lam_up hA, hu']
        push_cast
        ring
    · exact h4.mono fun u hu => by
        rw [lam_self hB]
        simpa only [hB] using hu
    · rw [h5']
      push_cast
      ring
  · rintro ⟨D, ⟨f, h1, h2, h2', m', n, hD, h3, h4⟩, hd⟩
    have h1' : f.straight A s := (str_iff hA f m s).1 h1
    refine ⟨⟨as, bt, hp⟩, f, h1', ⟨?_, ?_⟩, m' - m, n, ⟨?_, ?_⟩, ?_⟩
    · exact h2.mono fun u hu => by rw [ht_eq hB] at hu; exact hu
    · exact h2'.mono fun u hu => by rw [ht_eq hB] at hu; exact hu
    · exact h3.mono fun u hu => by
        rw [lam_up hA] at hu
        show f.angle A s u = fullTurn * ((m' - m : ℤ) : ℝ)
        push_cast
        linear_combination hu
    · exact h4.mono fun u hu => by
        rw [lam_self hB] at hu
        simpa only [hB] using hu
    · show d = B.offset - o + ((n - (m' - m) : ℤ) : ℝ) * period k
      rw [hd, hD]
      push_cast
      ring

/-- A crossing is the same in the plane and in the logarithmic plane. -/
theorem crs_iff (hA : A.pos = fun r => Complex.exp (x r)) (hB : B.pos = fun r => Complex.exp (y r))
    (as : A.localArc s) (bt : B.localArc t) (h : deck m (x s) = y t) :
    A.crossesAt B s t e ↔ Crs (up m x) y s t e := by
  have hp : A.pos s = B.pos t := by rw [hA, hB]; simp only [← h, exp_deck]
  constructor
  · rintro ⟨-, f, h1, h2⟩
    refine ⟨f, ?_, ?_⟩
    · simpa only [Str, up, exp_deck, Flattening.straight, hA] using h1
    · simpa only [ht, Flattening.switched, Flattening.height, hB] using h2
  · rintro ⟨f, h1, h2⟩
    refine ⟨⟨as, bt, hp⟩, f, ?_, ?_⟩
    · simpa only [Str, up, exp_deck, Flattening.straight, hA] using h1
    · simpa only [ht, Flattening.switched, Flattening.height, hB] using h2

/-- Two lifts of the same curve which agree at one time, up to the deck move there, agree on the interval. -/
private theorem deck_follow (hx : Continuous x) (hy : Continuous y) {τ : ℝ → ℝ} {S : Set ℝ}
    (hS : IsPreconnected S) (hc : ContinuousOn τ S) (hp : ∀ r ∈ S, Complex.exp (x (τ r)) = Complex.exp (y r))
    (ht : t ∈ S) (hτ : τ t = s) (h : deck m (x s) = y t) : ∀ r ∈ S, y r = deck m (x (τ r)) := by
  intro r hr
  set g : ℝ → ℂ := fun z => y z - x (τ z) with hg
  have hgc : ContinuousOn g S := hy.continuousOn.sub (hx.comp_continuousOn hc)
  have he : ∀ z ∈ S, Complex.exp (g z) = 1 := fun z hz => by
    simp only [hg]
    rw [Complex.exp_sub, hp z hz, div_self (Complex.exp_ne_zero _)]
  have hk : ∀ z ∈ S, ∃ n : ℤ, g z - g t = n * (2 * π * Complex.I) ∧ (g z - g t).im = n * (2 * π) := by
    intro z hz
    have h1 : Complex.exp (g z - g t) = 1 := by
      rw [Complex.exp_sub, he z hz, he t ht, div_one]
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h1
    refine ⟨n, hn, ?_⟩
    rw [hn]
    simp [Complex.mul_im, Complex.mul_re]
  have hconst : g r = g t := by
    by_contra hne
    have h1 : π ≤ |(g r - g t).im| := by
      obtain ⟨n, hn1, hn2⟩ := hk r hr
      have hn0 : n ≠ 0 := by
        rintro rfl
        rw [Int.cast_zero, zero_mul] at hn1
        exact hne (sub_eq_zero.1 hn1)
      have h2 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn0
      rw [hn2, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
      nlinarith [Real.pi_pos]
    have hcf : ContinuousOn (fun z => |(g z - g t).im|) S :=
      (Complex.continuous_im.comp_continuousOn (hgc.sub continuousOn_const)).abs
    have h3 : π ∈ Icc |(g t - g t).im| |(g r - g t).im| := by
      rw [sub_self, Complex.zero_im, abs_zero]
      exact ⟨Real.pi_pos.le, h1⟩
    obtain ⟨z, hz, hz1⟩ := hS.intermediate_value ht hr hcf h3
    obtain ⟨n, -, hn2⟩ := hk z hz
    have hz2 : |(g z - g t).im| = π := hz1
    rw [hn2, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)] at hz2
    have h4 : |(n : ℝ)| * 2 = 1 := mul_right_cancel₀ Real.pi_ne_zero (by linear_combination hz2)
    have h5 : |n| * 2 = 1 := by exact_mod_cast h4
    omega
  have h6 : y r - x (τ r) = y t - x s := by
    have := hconst
    simp only [hg, hτ] at this
    exact this
  unfold deck at h ⊢
  linear_combination h6 - h

private theorem aft_iff (hx : Continuous x) (hy : Continuous y) (hA : A.pos = fun r => Complex.exp (x r))
    (hB : B.pos = fun r => Complex.exp (y r)) (h : deck m (x s) = y t) :
    Aft (up m x) y s t ↔ IGBlueprint.Lib.N28_2Fin.Co B.pos A.pos t s := by
  constructor
  · rintro ⟨w, τ, hw, hc, hm, hτ, hp⟩
    refine ⟨t + w, by linarith, τ, hτ, hc, hm, fun r hr => ?_⟩
    rw [hA, hB]
    simp only [hp r hr, up, exp_deck]
  · rintro ⟨u, hu, σ, hσ, hc, hm, hp⟩
    have e1 : t + (u - t) = u := by ring
    have hpos : ∀ r ∈ Icc t u, Complex.exp (x (σ r)) = Complex.exp (y r) := fun r hr => by
      have := hp r hr
      rw [hA, hB] at this
      exact this
    have hf := deck_follow hx hy isPreconnected_Icc hc hpos ⟨le_rfl, hu.le⟩ hσ h
    refine ⟨u - t, σ, by linarith, ?_, ?_, hσ, ?_⟩
    · rw [e1]; exact hc
    · rw [e1]; exact hm
    · rw [e1]; exact hf

private theorem bef_iff (hx : Continuous x) (hy : Continuous y) (hA : A.pos = fun r => Complex.exp (x r))
    (hB : B.pos = fun r => Complex.exp (y r)) (h : deck m (x s) = y t) :
    Bef (up m x) y s t ↔
      IGBlueprint.Lib.N28_2Fin.Co (IGBlueprint.Lib.N28_2Fin.neg B.pos) (IGBlueprint.Lib.N28_2Fin.neg A.pos)
        (-t) (-s) := by
  constructor
  · rintro ⟨w, τ, hw, hc, hm, hτ, hp⟩
    have hmaps : MapsTo (fun r : ℝ => -r) (Icc (-t) (-(t - w))) (Icc (t - w) t) := fun r hr =>
      ⟨by linarith [hr.2], by linarith [hr.1]⟩
    refine ⟨-(t - w), by linarith, fun r => -τ (-r), by simp only [neg_neg, hτ], ?_, ?_, ?_⟩
    · exact (hc.comp continuous_neg.continuousOn hmaps).neg
    · intro a ha b hb hab
      exact neg_lt_neg (hm (hmaps hb) (hmaps ha) (neg_lt_neg hab))
    · intro r hr
      show A.pos (- -τ (-r)) = B.pos (-r)
      rw [neg_neg, hA, hB]
      simp only [hp (-r) (hmaps hr), up, exp_deck]
  · rintro ⟨u, hu, σ, hσ, hc, hm, hp⟩
    have e1 : t - (t + u) = -u := by ring
    have hmaps : MapsTo (fun r : ℝ => -r) (Icc (-u) t) (Icc (-t) u) := fun r hr =>
      ⟨by linarith [hr.2], by linarith [hr.1]⟩
    have hτc : ContinuousOn (fun r => -σ (-r)) (Icc (-u) t) := (hc.comp continuous_neg.continuousOn hmaps).neg
    have hτm : StrictMonoOn (fun r => -σ (-r)) (Icc (-u) t) := fun a ha b hb hab =>
      neg_lt_neg (hm (hmaps hb) (hmaps ha) (neg_lt_neg hab))
    have hτt : -σ (-t) = s := by rw [hσ, neg_neg]
    have hpos : ∀ r ∈ Icc (-u) t, Complex.exp (x (-σ (-r))) = Complex.exp (y r) := fun r hr => by
      have : A.pos (-σ (-r)) = B.pos (- -r) := hp (-r) (hmaps hr)
      rw [neg_neg, hA, hB] at this
      exact this
    have hf := deck_follow (τ := fun r => -σ (-r)) hx hy isPreconnected_Icc hτc hpos
      ⟨by linarith, le_rfl⟩ hτt h
    refine ⟨t + u, fun r => -σ (-r), by linarith, ?_, ?_, hτt, ?_⟩
    · rw [e1]; exact hτc
    · rw [e1]; exact hτm
    · rw [e1]; exact hf

private theorem mem_time (la : ∀ q, 0 < q → A.localArc q) {q : ℝ} (hq : 0 < q) : q ∈ A.I := by
  obtain ⟨d, hd, hI, -⟩ := la q hq
  exact hI ⟨by linarith, by linarith⟩

private theorem path_of (la : ∀ q, 0 < q → A.localArc q) (iA : A.I ⊆ Ioi 0) :
    IGBlueprint.Lib.N28_2Fin.IsPath A := by
  have e : A.I = Ioi 0 := Subset.antisymm iA fun q hq => mem_time la hq
  refine ⟨?_, fun q hq => la q (iA hq)⟩
  rw [e]
  exact ordConnected_Ioi

private theorem out_iff (hx : Continuous x) (hy : Continuous y) (hA : A.pos = fun r => Complex.exp (x r))
    (hB : B.pos = fun r => Complex.exp (y r)) (la : ∀ q, 0 < q → A.localArc q) (lb : ∀ q, 0 < q → B.localArc q)
    (iA : A.I ⊆ Ioi 0) (iB : B.I ⊆ Ioi 0) (hs : 0 < s) (ht : 0 < t) (h : deck m (x s) = y t) :
    ({ A with offset := o } : Passage).sameOut B s t ↔ Aft (up m x) y s t := by
  have pA : IGBlueprint.Lib.N28_2Fin.IsPath ({ A with offset := o } : Passage) :=
    path_of (A := { A with offset := o }) la iA
  have mA : s ∈ ({ A with offset := o } : Passage).I := mem_time la hs
  rw [IGBlueprint.Lib.N28_2Fin.sameOut_iff pA (path_of lb iB) mA (mem_time lb ht), aft_iff hx hy hA hB h]
  exact ⟨IGBlueprint.Lib.N28_2Fin.Co.symm, IGBlueprint.Lib.N28_2Fin.Co.symm⟩

private theorem in_iff (hx : Continuous x) (hy : Continuous y) (hA : A.pos = fun r => Complex.exp (x r))
    (hB : B.pos = fun r => Complex.exp (y r)) (la : ∀ q, 0 < q → A.localArc q) (lb : ∀ q, 0 < q → B.localArc q)
    (iA : A.I ⊆ Ioi 0) (iB : B.I ⊆ Ioi 0) (hs : 0 < s) (ht : 0 < t) (h : deck m (x s) = y t) :
    ({ A with offset := o } : Passage).sameIn B s t ↔ Bef (up m x) y s t := by
  have pA : IGBlueprint.Lib.N28_2Fin.IsPath ({ A with offset := o } : Passage) :=
    path_of (A := { A with offset := o }) la iA
  have mA : s ∈ ({ A with offset := o } : Passage).I := mem_time la hs
  rw [IGBlueprint.Lib.N28_2Fin.sameIn_iff pA (path_of lb iB) mA (mem_time lb ht), bef_iff hx hy hA hB h]
  exact ⟨IGBlueprint.Lib.N28_2Fin.Co.symm, IGBlueprint.Lib.N28_2Fin.Co.symm⟩

private theorem chi_gt (hk : 0 < k) (hk4 : k < 4) : 0 < chi k := by
  have h0 := Real.sqrt_pos.2 hk
  have h1 : √k < 2 := by
    rw [show (2 : ℝ) = √(2 ^ 2) by rw [Real.sqrt_sq zero_le_two]]
    exact Real.sqrt_lt_sqrt hk.le (by linarith [hk4])
  show 0 < 2 / √k - √k / 2
  have h2 : 1 < 2 / √k := (one_lt_div h0).2 h1
  linarith

/-- The common arc before the meeting, with the difference of the two secant lifts on it. -/
private theorem befD_of (hc0 : 0 < chi k) (hA : A.pos = fun r => Complex.exp (x r))
    (hB : B.pos = fun r => Complex.exp (y r)) (sa : A.localArc s) (tb : B.localArc t) (h : deck m (x s) = y t)
    {w : ℝ} {τ : ℝ → ℝ} (hw : 0 < w) (hc : ContinuousOn τ (Icc (t - w) t)) (hm : StrictMonoOn τ (Icc (t - w) t))
    (hτ : τ t = s) (hp : ∀ u ∈ Icc (t - w) t, y u = up m x (τ u))
    (hM : ({ A with offset := o } : Passage).matchedIn B k s t) :
    ∃ D : ℤ, BefD (up m x) y (lsec A x) (lsec B y) s t D ∧ B.offset - o + m * period k + period k * D = 0 := by
  obtain ⟨u0, -, v0, -, hu0, hv0, hag⟩ := hM
  have hps : A.pos s = B.pos t := by rw [hA, hB]; simp only [← h, exp_deck]
  have hle : 𝓝[<] t ≤ 𝓝[Icc (t - w) t] t := nhdsWithin_le_of_mem (Icc_mem_nhdsLT (by linarith))
  have hτt : Tendsto τ (𝓝[<] t) (𝓝 s) := by
    rw [← hτ]
    exact (hc t ⟨by linarith, le_rfl⟩).mono_left hle
  have hid : Tendsto (fun u : ℝ => u) (𝓝[<] t) (𝓝 t) := tendsto_id.mono_left nhdsWithin_le_nhds
  have htend : Tendsto (fun u => ((τ u, u), (s, t))) (𝓝[<] t) (𝓝 ((s, t), (s, t))) :=
    (hτt.prodMk_nhds hid).prodMk_nhds tendsto_const_nhds
  obtain ⟨da, hda, -, -, -, hLa⟩ := sa
  obtain ⟨db, hdb, -, -, -, hLb⟩ := tb
  have hev : ∀ᶠ u in 𝓝[<] t, B.arg u t - A.arg (τ u) s = (o - B.offset) / chi k ∧
      ∃ j : ℤ, B.arg u t - A.arg (τ u) s = j * fullTurn := by
    filter_upwards [htend.eventually (hag.2 s ⟨hu0.le, le_rfl⟩ t ⟨hv0.le, le_rfl⟩ hps),
      Ico_mem_nhdsLT (show t - w < t by linarith), hid.eventually (lt_mem_nhds hv0),
      hτt.eventually (lt_mem_nhds hu0), hid.eventually (lt_mem_nhds (show t - db < t by linarith)),
      hτt.eventually (lt_mem_nhds (show s - da < s by linarith))] with u h1 h2 h3 h4 h5 h6
    have hlt : u < t := h2.2
    have hmem : u ∈ Icc (t - w) t := ⟨h2.1, h2.2.le⟩
    have hts : τ u < s := by
      have := hm hmem ⟨by linarith, le_rfl⟩ hlt
      rwa [hτ] at this
    have hpu : A.pos (τ u) = B.pos u := by rw [hA, hB]; simp only [hp u hmem, up, exp_deck]
    have hχ := h1 ⟨h4.le, hts.le⟩ ⟨h3.le, hlt.le⟩ ⟨hu0.le, le_rfl⟩ ⟨hv0.le, le_rfl⟩ hts hlt hpu hps
    change o + chi k * A.arg (τ u) s = B.offset + chi k * B.arg u t at hχ
    refine ⟨?_, ?_⟩
    · rw [eq_div_iff hc0.ne']
      linear_combination -hχ
    · have n1 : τ u ∈ Icc (s - da) (s + da) := ⟨h6.le, by linarith⟩
      have n2 : s ∈ Icc (s - da) (s + da) := ⟨by linarith, by linarith⟩
      have n3 : u ∈ Icc (t - db) (t + db) := ⟨h5.le, by linarith⟩
      have n4 : t ∈ Icc (t - db) (t + db) := ⟨by linarith, by linarith⟩
      have ha : ArgOf (A.arg (τ u) s) (A.pos s - A.pos (τ u)) := hLa.2 (τ u, s) ⟨n1, n2, hts⟩
      have hb : ArgOf (B.arg u t) (B.pos t - B.pos u) := hLb.2 (u, t) ⟨n3, n4, hlt⟩
      have e1 : B.pos t - B.pos u = A.pos s - A.pos (τ u) := by rw [hps, hpu]
      rw [e1] at hb
      exact IGBlueprint.Lib.N27_3Fin.argOf_diff hb ha
  obtain ⟨u1, e1, j, e2⟩ := hev.exists
  have hj : (o - B.offset) / chi k = j * fullTurn := e1.symm.trans e2
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1 hev
  obtain ⟨w', hw', hww, hwe⟩ : ∃ w' : ℝ, 0 < w' ∧ w' ≤ w ∧ w' ≤ ε / 2 :=
    ⟨min w (ε / 2), lt_min hw (by linarith), min_le_left _ _, min_le_right _ _⟩
  have hsub : Icc (t - w') t ⊆ Icc (t - w) t := Icc_subset_Icc (by linarith) le_rfl
  refine ⟨j - m, ⟨w', τ, hw', hc.mono hsub, hm.mono hsub, hτ, fun u hu => hp u (hsub hu), ?_⟩, ?_⟩
  · intro u hu
    have hmem : u ∈ Icc (t - w) t := hsub ⟨hu.1, hu.2.le⟩
    have hin : u ∈ Metric.ball t ε ∩ Iio t := by
      refine ⟨?_, hu.2⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hu.1, hu.2]
    have e3 : B.arg u t - A.arg (τ u) s = (o - B.offset) / chi k := (hball hin).1
    have e4 : B.arg u t = A.arg (τ u) s + fullTurn * j := by linear_combination e3 + hj
    show B.arg u t - expTurn (y u) (y t)
      = A.arg (τ u) s - expTurn (x (τ u)) (x s) + fullTurn * ((j - m : ℤ) : ℝ)
    rw [hp u hmem, ← h]
    simp only [up]
    rw [expTurn_deck, e4]
    push_cast
    ring
  · have h7 : o - B.offset = j * fullTurn * chi k := (div_eq_iff hc0.ne').1 hj
    unfold fullTurn at h7
    unfold period
    push_cast
    linear_combination -h7

/-- The premise on one meeting, in one order, read in the logarithmic plane. -/
theorem oneWay_of (hk : 0 < k) (hk4 : k < 4) (hx : Continuous x) (hy : Continuous y)
    (hA : A.pos = fun r => Complex.exp (x r)) (hB : B.pos = fun r => Complex.exp (y r))
    (la : ∀ q, 0 < q → A.localArc q) (lb : ∀ q, 0 < q → B.localArc q) (iA : A.I ⊆ Ioi 0) (iB : B.I ⊆ Ioi 0)
    (hs : 0 < s) (ht : 0 < t) (h : deck m (x s) = y t)
    (H1 : ({ A with offset := o } : Passage).sameIn B s t →
      ({ A with offset := o } : Passage).matchedIn B k s t ∧ ({ A with offset := o } : Passage).matchedOut B k s t)
    (H2 : ¬({ A with offset := o } : Passage).sameIn B s t → ({ A with offset := o } : Passage).rule B k s t) :
    OneWay (period k) (up m x) y (lsec A x) (lsec B y) (B.offset - o + m * period k) s t := by
  have hc0 : 0 < chi k := chi_gt hk hk4
  have sa : A.localArc s := la s hs
  have tb : B.localArc t := lb t ht
  have hIn : ({ A with offset := o } : Passage).sameIn B s t ↔ Bef (up m x) y s t :=
    in_iff hx hy hA hB la lb iA iB hs ht h
  have hOut : ({ A with offset := o } : Passage).sameOut B s t ↔ Aft (up m x) y s t :=
    out_iff hx hy hA hB la lb iA iB hs ht h
  have mo : ({ A with offset := o } : Passage).matchedOut B k s t → Aft (up m x) y s t := by
    rintro ⟨u, hu, v, hv, h1, h2, hag⟩
    exact hOut.1 ⟨u, hu, v, hv, h1, h2, hag.1⟩
  refine ⟨fun hbef => ?_, fun hn => ?_⟩
  · obtain ⟨mi, mout⟩ := H1 (hIn.2 hbef)
    refine ⟨mo mout, ?_⟩
    obtain ⟨w, τ, hw, hc, hm, hτ, hp⟩ := hbef
    exact befD_of hc0 hA hB sa tb h hw hc hm hτ hp mi
  · obtain ⟨R1, R2, R3⟩ := H2 fun c => hn (hIn.1 c)
    have hsg : ∀ (e : Side) (D : ℤ), Arr (up m x) y (lsec A x) (lsec B y) s t e D →
        ({ A with offset := o } : Passage).signed B k s t e (B.offset - o + m * period k + period k * D) :=
      fun e D hD => (signed_iff hA hB sa tb h).2 ⟨D, hD, rfl⟩
    have half : -(period k / 2) = -π * chi k := by unfold period; ring
    refine { ex := ?_, low := ?_, neg := ?_, zero := ?_, pos := ?_, crs := ?_ }
    · obtain ⟨e, d, h1⟩ := R1
      obtain ⟨D, hD, -⟩ := (signed_iff hA hB sa tb h).1 h1
      exact ⟨e, D, hD⟩
    · intro e D hD
      obtain ⟨h1, -⟩ := R2 e _ (hsg e D hD)
      rw [half]
      exact h1.1
    · intro e D hD hlt
      obtain ⟨-, -, h3, -⟩ := R2 e _ (hsg e D hD)
      exact (crs_iff (A := { A with offset := o }) hA hB sa tb h).1 (h3.1 hlt)
    · intro e D hD h0
      obtain ⟨-, -, -, h4, -⟩ := R2 e _ (hsg e D hD)
      exact mo (h4.1 h0)
    · intro e D hD hgt
      obtain ⟨-, -, -, -, h5⟩ := R2 e _ (hsg e D hD)
      obtain ⟨⟨-, f, h1, h2⟩, N, hN, V, hV, hno⟩ := h5.1 hgt
      refine ⟨⟨f, (str_iff (A := { A with offset := o }) hA f m s).2 h1,
        h2.mono fun u hu => by rw [ht_eq hB]; exact hu⟩, ?_⟩
      obtain ⟨d1, hd1, b1⟩ := Metric.mem_nhds_iff.1 hN
      obtain ⟨d2, hd2, b2⟩ := Metric.mem_nhds_iff.1 hV
      obtain ⟨w, hw, w1, w2, w3, w4⟩ : ∃ w : ℝ, 0 < w ∧ w ≤ d1 ∧ w ≤ d2 ∧ w ≤ s ∧ w ≤ t :=
        ⟨min (min d1 d2) (min s t), lt_min (lt_min hd1 hd2) (lt_min hs ht),
          (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
          (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
      refine ⟨w, hw, fun u v hu hv haft => ?_⟩
      have hu0 : 0 < u := by linarith [(abs_lt.1 hu).1]
      have hv0 : 0 < v := by linarith [(abs_lt.1 hv).1]
      have hm' : deck m (x u) = y v := by
        obtain ⟨w', τ, hw', -, -, hτ, hp⟩ := haft
        have := hp v ⟨le_rfl, by linarith⟩
        rw [hτ] at this
        exact this.symm
      have m1 : u ∈ N := b1 (by rw [Metric.mem_ball, Real.dist_eq]; exact hu.trans_le w1)
      have m2 : v ∈ V := b2 (by rw [Metric.mem_ball, Real.dist_eq]; exact hv.trans_le w2)
      exact hno u m1 v m2 ((out_iff (o := o) hx hy hA hB la lb iA iB hu0 hv0 hm').2 haft)
    · intro e hC
      have h1 := (crs_iff (A := { A with offset := o }) hA hB sa tb h).2 hC
      obtain ⟨d, h2, h3⟩ := R3 e h1
      obtain ⟨D, hD, rfl⟩ := (signed_iff hA hB sa tb h).1 h2
      exact ⟨D, hD, h3.2⟩

end IGBlueprint.NoCross
