import IGBlueprint.Lib.N78_1FinUqd

/-! Join of node 78.1, taken over from `proposals/open-pieces/78.1/CutUnique.lean` of the other group, l. 3946 to 4551, text and names unchanged, over the common
words `N78_1FinWrd`. -/

section
/-! `ModulusUnique` of the root of `CutUnique`: two round rings `exp (-m) < |z| < 1` which are conformally equivalent have
the same `m`. For a biholomorphism `h` which keeps the two edges, the maximum principle for `h ^ p / z ^ q` gives
`|h z| = |z| ^ (m' / m)`; the exponent is then a whole number, for `h` and for its inverse. -/

set_option autoImplicit false
set_option synthInstance.maxSize 1024
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Complex
open scoped NNReal ENNReal Real Classical ComplexConjugate

open IGBlueprint.Lib

namespace IGBlueprint.E3

abbrev Rg (m : ℝ) : Set ℂ := AnnularCut.ring m

theorem rg_open (m : ℝ) : IsOpen (Rg m) :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

/-- A conformal equivalence of two rings. -/
structure Equiv2 (m m' : ℝ) (h k : ℂ → ℂ) : Prop where
  pos : 0 < m
  pos' : 0 < m'
  dh : DifferentiableOn ℂ h (Rg m)
  dk : DifferentiableOn ℂ k (Rg m')
  mh : MapsTo h (Rg m) (Rg m')
  back : MapsTo k (Rg m') (Rg m)
  kh : ∀ z ∈ Rg m, k (h z) = z
  hk : ∀ w ∈ Rg m', h (k w) = w

theorem Equiv2.symm {m m' : ℝ} {h k : ℂ → ℂ} (E : Equiv2 m m' h k) : Equiv2 m' m k h :=
  ⟨E.pos', E.pos, E.dk, E.dh, E.back, E.mh, E.hk, E.kh⟩

/-- A circular modulus makes the exponent a whole number. -/
theorem int_of_norm {m α : ℝ} (hm : 0 < m) {h : ℂ → ℂ} (hd : DifferentiableOn ℂ h (Rg m))
    (hn : ∀ z ∈ Rg m, ‖h z‖ = ‖z‖ ^ α) : ∃ n : ℤ, α = n := by
  set ρ : ℝ := Real.exp (-(m / 2)) with hρ
  have hρ0 : 0 < ρ := Real.exp_pos _
  have hρm : Real.exp (-m) < ρ := Real.exp_lt_exp.2 (by linarith)
  have hρ1 : ρ < 1 := by
    rw [hρ, ← Real.exp_zero]
    exact Real.exp_lt_exp.2 (by linarith)
  have hmem : ∀ z : ℂ, ‖z‖ = ρ → z ∈ Rg m := fun z hz => ⟨hz.symm ▸ hρm, hz.symm ▸ hρ1⟩
  have hD : ∀ z ∈ Rg m, HasDerivAt h (deriv h z) z := fun z hz =>
    (hd.differentiableAt ((rg_open m).mem_nhds hz)).hasDerivAt
  set c : ℝ → ℂ := fun t => (ρ : ℂ) * Complex.exp ((t : ℂ) * Complex.I) with hc
  have hcn : ∀ t, ‖c t‖ = ρ := fun t => by
    rw [hc]
    simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ0.le, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hcd : ∀ t : ℝ, HasDerivAt c (c t * Complex.I) t := fun t => by
    have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) * Complex.I) Complex.I t := by
      simpa using (hasDerivAt_id t).ofReal_comp.mul_const Complex.I
    have h2 := (h1.cexp).const_mul (ρ : ℂ)
    rwa [← mul_assoc] at h2
  -- the logarithmic derivative is `α / z`
  have key : ∀ z ∈ Rg m, z * deriv h z = (α : ℂ) * h z := by
    intro z hz
    have hz0 : z ≠ 0 := norm_pos_iff.1 ((Real.exp_pos _).trans hz.1)
    have hzp : 0 < ‖z‖ := norm_pos_iff.2 hz0
    have hh0 : h z ≠ 0 := norm_pos_iff.1 (by rw [hn z hz]; exact Real.rpow_pos_of_pos hzp _)
    have radial : ∀ v : ℂ, ∀ d : ℝ, HasDerivAt (fun t : ℝ => ‖h (z * (1 + (t : ℂ) * v))‖ ^ 2) d 0 →
        d = 2 * (conj (h z) * (deriv h z * (z * v))).re := by
      intro v d hd'
      have h1 : HasDerivAt (fun t : ℝ => z * (1 + (t : ℂ) * v)) (z * v) 0 := by
        have h0 : HasDerivAt (fun t : ℝ => (t : ℂ) * v) v 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const v
        exact (h0.const_add 1).const_mul z
      have h2 : HasDerivAt (fun t : ℝ => h (z * (1 + (t : ℂ) * v))) (deriv h z * (z * v)) 0 := by
        have h3 : HasDerivAt h (deriv h z) (z * (1 + ((0 : ℝ) : ℂ) * v)) := by simpa using hD z hz
        exact h3.comp (0 : ℝ) h1
      have h4 := h2.norm_sq
      have h5 := hd'.unique h4
      rw [h5, Complex.inner]
      simp [mul_comm]
    have hopen : ∀ v : ℂ, ∀ᶠ t : ℝ in 𝓝 0, z * (1 + (t : ℂ) * v) ∈ Rg m := by
      intro v
      have hcont : Continuous fun t : ℝ => z * (1 + (t : ℂ) * v) := by fun_prop
      exact hcont.continuousAt.preimage_mem_nhds (by simpa using (rg_open m).mem_nhds hz)
    have hsq : ‖h z‖ ^ 2 = (‖z‖ ^ α) ^ 2 := by rw [hn z hz]
    -- radial direction
    have r1 : 2 * (α * ‖h z‖ ^ 2) = 2 * (conj (h z) * (deriv h z * (z * 1))).re := by
      refine radial 1 _ ?_
      have h1 : HasDerivAt (fun t : ℝ => (‖z‖ ^ α) ^ 2 * (1 + t) ^ (2 * α)) ((‖z‖ ^ α) ^ 2 * (2 * α)) 0 := by
        have h2 : HasDerivAt (fun t : ℝ => 1 + t) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add 1
        have h3 := h2.rpow_const (p := 2 * α) (Or.inl (by norm_num))
        simpa using h3.const_mul ((‖z‖ ^ α) ^ 2)
      rw [show 2 * (α * ‖h z‖ ^ 2) = (‖z‖ ^ α) ^ 2 * (2 * α) by rw [hsq]; ring]
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [hopen 1, Ioi_mem_nhds (show (-1 : ℝ) < 0 by norm_num)] with t ht ht1
      have ht0 : 0 ≤ 1 + t := by have := mem_Ioi.1 ht1; linarith
      have h4 : ‖z * (1 + (t : ℂ) * 1)‖ = ‖z‖ * (1 + t) := by
        rw [norm_mul, mul_one, ← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real,
          Real.norm_of_nonneg ht0]
      rw [hn _ ht, h4, Real.mul_rpow hzp.le ht0, mul_pow, ← Real.rpow_mul_natCast ht0 α 2]
      norm_num [mul_comm]
    -- angular direction
    have r2 : (0 : ℝ) = 2 * (conj (h z) * (deriv h z * (z * Complex.I))).re := by
      refine radial Complex.I _ ?_
      have h1 : HasDerivAt (fun t : ℝ => (‖z‖ ^ α) ^ 2 * (1 + t ^ 2) ^ α) 0 0 := by
        have h2 : HasDerivAt (fun t : ℝ => 1 + t ^ 2) 0 0 := by
          simpa using (hasDerivAt_pow 2 (0 : ℝ)).const_add 1
        have h3 := h2.rpow_const (p := α) (Or.inl (by norm_num))
        simpa using h3.const_mul ((‖z‖ ^ α) ^ 2)
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [hopen Complex.I] with t ht
      have ht0 : 0 ≤ 1 + t ^ 2 := by positivity
      have h4 : ‖z * (1 + (t : ℂ) * Complex.I)‖ = ‖z‖ * Real.sqrt (1 + t ^ 2) := by
        rw [norm_mul, ← Complex.ofReal_one, Complex.norm_add_mul_I]
        simp
      have h5 : (Real.sqrt (1 + t ^ 2) ^ α) ^ 2 = (1 + t ^ 2) ^ α := by
        rw [Real.rpow_pow_comm (Real.sqrt_nonneg _), Real.sq_sqrt ht0]
      rw [hn _ ht, h4, Real.mul_rpow hzp.le (Real.sqrt_nonneg _), mul_pow, h5]
    set w := conj (h z) * (deriv h z * z) with hw
    have e1 : w.re = α * ‖h z‖ ^ 2 := by
      rw [mul_one] at r1
      linarith
    have e2 : w.im = 0 := by
      have h1 : conj (h z) * (deriv h z * (z * Complex.I)) = w * Complex.I := by rw [hw]; ring
      rw [h1, Complex.mul_I_re] at r2
      linarith
    have e3 : w = conj (h z) * ((α : ℂ) * h z) := by
      have h1 : conj (h z) * ((α : ℂ) * h z) = ((α * ‖h z‖ ^ 2 : ℝ) : ℂ) := by
        rw [show conj (h z) * ((α : ℂ) * h z) = (α : ℂ) * (h z * conj (h z)) by ring, Complex.mul_conj']
        push_cast
        ring
      rw [h1]
      apply Complex.ext
      · rw [e1, Complex.ofReal_re]
      · rw [e2, Complex.ofReal_im]
    have h6 := mul_left_cancel₀ (show conj (h z) ≠ 0 by simpa using hh0) e3
    rw [mul_comm]
    exact h6
  -- once around the circle
  set G : ℝ → ℂ := fun t => h (c t) * Complex.exp (-((α : ℂ) * ((t : ℂ) * Complex.I))) with hG
  have hGd : ∀ t, HasDerivAt G 0 t := fun t => by
    have h1 : HasDerivAt (fun t => h (c t)) (deriv h (c t) * (c t * Complex.I)) t :=
      (hD _ (hmem _ (hcn t))).comp t (hcd t)
    have h2 : HasDerivAt (fun t : ℝ => Complex.exp (-((α : ℂ) * ((t : ℂ) * Complex.I))))
        (Complex.exp (-((α : ℂ) * ((t : ℂ) * Complex.I))) * -((α : ℂ) * Complex.I)) t := by
      have h3 : HasDerivAt (fun t : ℝ => (t : ℂ) * Complex.I) Complex.I t := by
        simpa using (hasDerivAt_id t).ofReal_comp.mul_const Complex.I
      exact ((h3.const_mul (α : ℂ)).neg).cexp
    have h4 := h1.mul h2
    refine h4.congr_deriv ?_
    have h5 := key _ (hmem _ (hcn t))
    linear_combination (Complex.exp (-((α : ℂ) * ((t : ℂ) * Complex.I))) * Complex.I) * h5
  have hconst := is_const_of_deriv_eq_zero (fun t => (hGd t).differentiableAt) (fun t => (hGd t).deriv) (2 * π) 0
  have hc2 : c (2 * π) = c 0 := by
    simp only [hc]
    push_cast
    rw [Complex.exp_two_pi_mul_I, zero_mul, Complex.exp_zero]
  have hh0 : h (c 0) ≠ 0 := by
    refine norm_pos_iff.1 ?_
    rw [hn _ (hmem _ (hcn 0)), hcn]
    exact Real.rpow_pos_of_pos hρ0 _
  simp only [hG, hc2] at hconst
  have h7 : Complex.exp (-((α : ℂ) * (((2 * π : ℝ) : ℂ) * Complex.I))) = 1 := by
    refine mul_left_cancel₀ hh0 (hconst.trans ?_)
    simp
  obtain ⟨n, hn'⟩ := Complex.exp_eq_one_iff.1 h7
  refine ⟨-n, ?_⟩
  have h8 : (-(α : ℂ)) * (2 * (π : ℂ) * Complex.I) = (n : ℂ) * (2 * (π : ℂ) * Complex.I) := by
    rw [← hn']
    push_cast
    ring
  have h9 := mul_right_cancel₀ Complex.two_pi_I_ne_zero h8
  have h10 : -α = (n : ℝ) := by exact_mod_cast h9
  push_cast
  linarith

/-- Near an edge of the source ring, a map which keeps the side stays near the same edge of the target. -/
theorem edge_of_side {m m' : ℝ} {h k : ℂ → ℂ} (E : Equiv2 m m' h k) {a b : ℝ} (ha : Real.exp (-m') < a)
    (hb : b < 1) : ∃ r1 r2 : ℝ, Real.exp (-m) < r1 ∧ r2 < 1 ∧
      ∀ w ∈ Rg m', a ≤ ‖w‖ → ‖w‖ ≤ b → r1 ≤ ‖k w‖ ∧ ‖k w‖ ≤ r2 := by
  have h1 : Real.exp (-m) < 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.2 (by linarith [E.pos])
  set K : Set ℂ := {w | a ≤ ‖w‖ ∧ ‖w‖ ≤ b} with hK
  have hKsub : K ⊆ Rg m' := fun w hw => ⟨ha.trans_le hw.1, hw.2.trans_lt hb⟩
  have hKc : IsCompact K := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · exact (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)
    · exact (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := b)).subset fun w hw => by
        rw [mem_closedBall_zero_iff]; exact hw.2
  rcases K.eq_empty_or_nonempty with he | hne
  · refine ⟨(Real.exp (-m) + 1) / 2, (Real.exp (-m) + 1) / 2, by linarith, by linarith, fun w _ h2 h3 => ?_⟩
    have : w ∈ K := ⟨h2, h3⟩
    rw [he] at this
    exact this.elim
  have hc : ContinuousOn (fun w => ‖k w‖) K := (E.dk.continuousOn.mono hKsub).norm
  obtain ⟨x, hx, hmin⟩ := hKc.exists_isMinOn hne hc
  obtain ⟨y, hy, hmax⟩ := hKc.exists_isMaxOn hne hc
  exact ⟨‖k x‖, ‖k y‖, (E.back (hKsub hx)).1, (E.back (hKsub hy)).2, fun w _ h2 h3 =>
    ⟨hmin ⟨h2, h3⟩, hmax ⟨h2, h3⟩⟩⟩

theorem collar_connected {a b : ℝ} (ha : 0 < a) : IsPreconnected {z : ℂ | a < ‖z‖ ∧ ‖z‖ < b} := by
  rcases le_or_gt b a with hab | hab
  · have : {z : ℂ | a < ‖z‖ ∧ ‖z‖ < b} = ∅ :=
      eq_empty_of_forall_notMem fun z hz => by linarith [hz.1, hz.2]
    rw [this]
    exact isPreconnected_empty
  have hb : 0 < b := ha.trans hab
  have h : {z : ℂ | a < ‖z‖ ∧ ‖z‖ < b} = Complex.exp '' (Complex.reLm ⁻¹' Ioo (Real.log a) (Real.log b)) := by
    apply Subset.antisymm
    · intro z hz
      have hz0 : z ≠ 0 := norm_pos_iff.1 (ha.trans hz.1)
      refine ⟨Complex.log z, ?_, Complex.exp_log hz0⟩
      show (Complex.log z).re ∈ Ioo (Real.log a) (Real.log b)
      rw [Complex.log_re]
      exact ⟨Real.log_lt_log ha hz.1, Real.log_lt_log (norm_pos_iff.2 hz0) hz.2⟩
    · rintro z ⟨w, hw, rfl⟩
      show a < ‖Complex.exp w‖ ∧ ‖Complex.exp w‖ < b
      rw [Complex.norm_exp]
      exact ⟨(Real.log_lt_iff_lt_exp ha).1 hw.1, (Real.lt_log_iff_exp_lt hb).1 hw.2⟩
  rw [h]
  exact (((convex_Ioo _ _).linear_preimage Complex.reLm).isPreconnected).image _
    Complex.continuous_exp.continuousOn

/-- With the edges kept, the modulus of `h z` is the power `m' / m` of the modulus of `z`. -/
theorem norm_eq {m m' : ℝ} {h k : ℂ → ℂ} (E : Equiv2 m m' h k) {r1 r2 s : ℝ} (hs1 : Real.exp (-m') < s)
    (hs2 : s < 1) (hr1 : Real.exp (-m) < r1) (hr2 : r2 < 1)
    (hin : ∀ z ∈ Rg m, ‖z‖ < r1 → ‖h z‖ < s) (hout : ∀ z ∈ Rg m, r2 < ‖z‖ → s < ‖h z‖) :
    ∀ z ∈ Rg m, ‖h z‖ = ‖z‖ ^ (m' / m) := by
  intro z hz
  set r := Real.exp (-m) with hr
  set r' := Real.exp (-m') with hr'
  set α := m' / m with hα
  have hr0 : 0 < r := Real.exp_pos _
  have hr'0 : 0 < r' := Real.exp_pos _
  have hα0 : 0 < α := div_pos E.pos' E.pos
  have hrα : r' = r ^ α := by
    rw [hr, hr', ← Real.exp_mul, hα]
    congr 1
    field_simp [E.pos.ne']
  have hz0 : 0 < ‖z‖ := hr0.trans hz.1
  have hh : ∀ w ∈ Rg m, 0 < ‖h w‖ := fun w hw => hr'0.trans (E.mh hw).1
  -- the two edges
  have innerEdge : ∀ η > 0, ∃ δ > r, ∀ w ∈ Rg m, ‖w‖ < δ → ‖h w‖ < r' + η := by
    intro η hη
    obtain ⟨t1, t2, ht1, _, ht⟩ := edge_of_side E (a := r' + η) (b := s) (by linarith) hs2
    refine ⟨min r1 t1, lt_min hr1 ht1, fun w hw hwn => ?_⟩
    have h1 := hin w hw (hwn.trans_le (min_le_left _ _))
    by_contra hc
    have h2 := (ht (h w) (E.mh hw) (not_lt.1 hc) h1.le).1
    rw [E.kh w hw] at h2
    exact absurd (hwn.trans_le (min_le_right _ _)) (not_lt.2 h2)
  have outerEdge : ∀ η > 0, ∃ δ < 1, ∀ w ∈ Rg m, δ < ‖w‖ → 1 - η < ‖h w‖ := by
    intro η hη
    obtain ⟨t1, t2, _, ht2, ht⟩ := edge_of_side E (a := s) (b := 1 - η) hs1 (by linarith)
    refine ⟨max r2 t2, max_lt hr2 ht2, fun w hw hwn => ?_⟩
    have h1 := hout w hw ((le_max_left _ _).trans_lt hwn)
    by_contra hc
    have h2 := (ht (h w) (E.mh hw) h1.le (not_lt.1 hc)).2
    rw [E.kh w hw] at h2
    exact absurd ((le_max_right _ _).trans_lt hwn) (not_lt.2 h2)
  -- the maximum principle on a smaller ring
  have maxp : ∀ (f : ℂ → ℂ), DifferentiableOn ℂ f (Rg m) → ∀ ε > 0, ∀ δ1 δ2 : ℝ, r < δ1 → δ2 < 1 →
      (∀ w ∈ Rg m, ‖w‖ < δ1 → ‖f w‖ ≤ 1 + ε) → (∀ w ∈ Rg m, δ2 < ‖w‖ → ‖f w‖ ≤ 1 + ε) →
      ‖f z‖ ≤ 1 + ε := by
    intro f hf ε hε δ1 δ2 h1 h2 b1 b2
    obtain ⟨a, ha1, ha2⟩ : ∃ a, r < a ∧ a < min δ1 ‖z‖ := exists_between (lt_min h1 hz.1)
    obtain ⟨b, hb1, hb2⟩ : ∃ b, max δ2 ‖z‖ < b ∧ b < 1 := exists_between (max_lt h2 hz.2)
    set A : Set ℂ := {w | a < ‖w‖ ∧ ‖w‖ < b} with hA
    have haz : a < ‖z‖ := ha2.trans_le (min_le_right _ _)
    have hbz : ‖z‖ < b := (le_max_right _ _).trans_lt hb1
    have hAo : IsOpen A :=
      (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
    have hcl : closure A ⊆ {w | a ≤ ‖w‖ ∧ ‖w‖ ≤ b} :=
      closure_minimal (fun w hw => ⟨hw.1.le, hw.2.le⟩)
        ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
    have hsub : closure A ⊆ Rg m := fun w hw => ⟨ha1.trans_le (hcl hw).1, (hcl hw).2.trans_lt hb2⟩
    have hAb : Bornology.IsBounded A :=
      (Metric.isBounded_ball (x := (0 : ℂ)) (r := b)).subset fun w hw => by
        rw [mem_ball_zero_iff]; exact hw.2
    refine Complex.norm_le_of_forall_mem_frontier_norm_le hAb
      ⟨hf.mono (subset_closure.trans hsub), hf.continuousOn.mono hsub⟩ (fun w hw => ?_)
      (subset_closure (show z ∈ A from ⟨haz, hbz⟩))
    rw [hAo.frontier_eq] at hw
    have h3 := hcl hw.1
    rcases eq_or_lt_of_le h3.1 with h4 | h4
    · exact b1 w (hsub hw.1) (h4 ▸ ha2.trans_le (min_le_left _ _))
    · have h5 : ‖w‖ = b := le_antisymm h3.2 (not_lt.1 fun h6 => hw.2 ⟨h4, h6⟩)
      exact b2 w (hsub hw.1) (h5.symm ▸ (le_max_left _ _).trans_lt hb1)
  have hrz : ∀ w ∈ Rg m, w ≠ 0 := fun w hw => norm_pos_iff.1 (hr0.trans hw.1)
  have hh0 : ∀ w ∈ Rg m, h w ≠ 0 := fun w hw => norm_pos_iff.1 (hh w hw)
  -- upper bound
  have upper : ∀ p q : ℕ, (q : ℝ) ≤ α * p → ‖h z‖ ^ p ≤ ‖z‖ ^ q := by
    intro p q hpq
    have hf : DifferentiableOn ℂ (fun w => h w ^ p / w ^ q) (Rg m) :=
      (E.dh.pow p).div (differentiableOn_id.pow q) fun w hw => pow_ne_zero _ (hrz w hw)
    have hle : r' ^ p / r ^ q ≤ 1 := by
      rw [div_le_one (pow_pos hr0 _), hrα, ← Real.rpow_mul_natCast hr0.le, ← Real.rpow_natCast r q]
      exact Real.rpow_le_rpow_of_exponent_ge hr0 (by
        rw [hr, ← Real.exp_zero]; exact Real.exp_le_exp.2 (by linarith [E.pos])) hpq
    have hnorm : ∀ w : ℂ, ‖h w ^ p / w ^ q‖ = ‖h w‖ ^ p / ‖w‖ ^ q := fun w => by
      rw [norm_div, norm_pow, norm_pow]
    have key : ∀ ε > 0, ‖h z ^ p / z ^ q‖ ≤ 1 + ε := by
      intro ε hε
      have c1 : ∀ᶠ η in 𝓝[>] (0 : ℝ), (r' + η) ^ p / r ^ q < 1 + ε := by
        have hc : Continuous fun η : ℝ => (r' + η) ^ p / r ^ q := by fun_prop
        refine (hc.tendsto 0).mono_left nhdsWithin_le_nhds |>.eventually_lt_const ?_
        rw [add_zero]; linarith
      obtain ⟨η, hη1, hη2⟩ := (c1.and self_mem_nhdsWithin).exists
      obtain ⟨δ1, hδ1, b1⟩ := innerEdge η hη2
      have c2 : ∀ᶠ t in 𝓝[<] (1 : ℝ), 1 / t ^ q < 1 + ε := by
        have hc : ContinuousAt (fun t : ℝ => 1 / t ^ q) 1 :=
          continuousAt_const.div (continuousAt_id.pow q) (by simp)
        refine (hc.tendsto.mono_left nhdsWithin_le_nhds).eventually_lt_const ?_
        simp [hε]
      obtain ⟨t, ht1, ht2, ht3⟩ := (c2.and (Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num))).exists
      refine maxp _ hf ε hε δ1 t hδ1 ht3 (fun w hw hwn => ?_) (fun w hw hwn => ?_)
      · rw [hnorm]
        refine le_trans ?_ hη1.le
        exact div_le_div₀ (by positivity) (pow_le_pow_left₀ (norm_nonneg _) (b1 w hw hwn).le _)
          (pow_pos hr0 _) (pow_le_pow_left₀ hr0.le hw.1.le _)
      · rw [hnorm]
        refine le_trans ?_ ht1.le
        exact div_le_div₀ zero_le_one (pow_le_one₀ (norm_nonneg _) (E.mh hw).2.le) (pow_pos ht2 _)
          (pow_le_pow_left₀ ht2.le hwn.le _)
    have h1 : ‖h z ^ p / z ^ q‖ ≤ 1 := le_of_forall_pos_le_add key
    rw [hnorm, div_le_one (pow_pos hz0 _)] at h1
    exact h1
  have lower : ∀ p q : ℕ, α * p ≤ (q : ℝ) → ‖z‖ ^ q ≤ ‖h z‖ ^ p := by
    intro p q hpq
    have hf : DifferentiableOn ℂ (fun w => w ^ q / h w ^ p) (Rg m) :=
      (differentiableOn_id.pow q).div (E.dh.pow p) fun w hw => pow_ne_zero _ (hh0 w hw)
    have hle : r ^ q / r' ^ p ≤ 1 := by
      rw [div_le_one (pow_pos hr'0 _), hrα, ← Real.rpow_mul_natCast hr0.le, ← Real.rpow_natCast r q]
      exact Real.rpow_le_rpow_of_exponent_ge hr0 (by
        rw [hr, ← Real.exp_zero]; exact Real.exp_le_exp.2 (by linarith [E.pos])) hpq
    have hnorm : ∀ w : ℂ, ‖w ^ q / h w ^ p‖ = ‖w‖ ^ q / ‖h w‖ ^ p := fun w => by
      rw [norm_div, norm_pow, norm_pow]
    have key : ∀ ε > 0, ‖z ^ q / h z ^ p‖ ≤ 1 + ε := by
      intro ε hε
      have c1 : ∀ᶠ t in 𝓝[>] r, t ^ q / r' ^ p < 1 + ε := by
        have hc : Continuous fun t : ℝ => t ^ q / r' ^ p := by fun_prop
        refine ((hc.tendsto r).mono_left nhdsWithin_le_nhds).eventually_lt_const ?_
        linarith
      obtain ⟨δ1, hδ1, hδ2⟩ := (c1.and self_mem_nhdsWithin).exists
      have c2 : ∀ᶠ η in 𝓝[>] (0 : ℝ), 1 / (1 - η) ^ p < 1 + ε ∧ η < 1 := by
        have hc : ContinuousAt (fun η : ℝ => 1 / (1 - η) ^ p) 0 :=
          continuousAt_const.div ((continuousAt_const.sub continuousAt_id).pow p) (by simp)
        refine ((hc.tendsto.mono_left nhdsWithin_le_nhds).eventually_lt_const (by simp [hε])).and
          (nhdsWithin_le_nhds (Iio_mem_nhds one_pos))
      obtain ⟨η, ⟨hη1, hη2⟩, hη3⟩ := (c2.and self_mem_nhdsWithin).exists
      obtain ⟨t, ht1, b2⟩ := outerEdge η hη3
      refine maxp _ hf ε hε δ1 t hδ2 ht1 (fun w hw hwn => ?_) (fun w hw hwn => ?_)
      · rw [hnorm]
        refine le_trans ?_ hδ1.le
        exact div_le_div₀ (pow_nonneg (hr0.le.trans (le_of_lt hδ2)) _)
          (pow_le_pow_left₀ (norm_nonneg _) hwn.le _) (pow_pos hr'0 _)
          (pow_le_pow_left₀ hr'0.le (E.mh hw).1.le _)
      · rw [hnorm]
        refine le_trans ?_ hη1.le
        have h1 : 0 < 1 - η := by linarith
        exact div_le_div₀ zero_le_one (pow_le_one₀ (norm_nonneg _) hw.2.le) (pow_pos h1 _)
          (pow_le_pow_left₀ h1.le (b2 w hw hwn).le _)
    have h1 : ‖z ^ q / h z ^ p‖ ≤ 1 := le_of_forall_pos_le_add key
    rw [hnorm, div_le_one (pow_pos (hh z hz) _)] at h1
    exact h1
  -- pass to the limit in `p`
  have hz1 : ‖z‖ ≤ 1 := hz.2.le
  have lim : Tendsto (fun n : ℕ => α + 1 / (n : ℝ)) atTop (𝓝 α) := by
    simpa using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add α
  have lim' : Tendsto (fun n : ℕ => α - 1 / (n : ℝ)) atTop (𝓝 α) := by
    simpa using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_sub α
  have root : ∀ (n : ℕ), 0 < n → ∀ x : ℝ, 0 ≤ x → (x ^ n) ^ ((n : ℝ)⁻¹) = x := fun n hn x hx =>
    Real.pow_rpow_inv_natCast hx hn.ne'
  have expo : ∀ (n q : ℕ), (‖z‖ ^ q) ^ ((n : ℝ)⁻¹) = ‖z‖ ^ ((q : ℝ) / n) := fun n q => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hz0.le, div_eq_mul_inv]
  apply le_antisymm
  · have h1 : Tendsto (fun n : ℕ => ‖z‖ ^ (α - 1 / (n : ℝ))) atTop (𝓝 (‖z‖ ^ α)) :=
      (Real.continuousAt_const_rpow hz0.ne').tendsto.comp lim'
    refine ge_of_tendsto h1 ((eventually_gt_atTop 0).mono fun n hn => ?_)
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    set q := ⌊α * n⌋₊ with hq
    have hq1 : (q : ℝ) ≤ α * n := Nat.floor_le (by positivity)
    have hq2 : α * n - 1 < q := by
      have := Nat.lt_floor_add_one (α * n)
      rw [← hq] at this
      linarith
    have h2 := Real.rpow_le_rpow (by positivity) (upper n q hq1) (inv_nonneg.2 hn'.le)
    rw [root n hn _ (norm_nonneg _), expo] at h2
    refine h2.trans (Real.rpow_le_rpow_of_exponent_ge hz0 hz1 ?_)
    rw [le_div_iff₀ hn', sub_mul, one_div_mul_cancel hn'.ne']
    linarith
  · have h1 : Tendsto (fun n : ℕ => ‖z‖ ^ (α + 1 / (n : ℝ))) atTop (𝓝 (‖z‖ ^ α)) :=
      (Real.continuousAt_const_rpow hz0.ne').tendsto.comp lim
    refine le_of_tendsto h1 ((eventually_gt_atTop 0).mono fun n hn => ?_)
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    set q := ⌈α * n⌉₊ with hq
    have hq1 : α * n ≤ (q : ℝ) := Nat.le_ceil _
    have hq2 : (q : ℝ) < α * n + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 := Real.rpow_le_rpow (by positivity) (lower n q hq1) (inv_nonneg.2 hn'.le)
    rw [root n hn _ (norm_nonneg _), expo] at h2
    refine (Real.rpow_le_rpow_of_exponent_ge hz0 hz1 ?_).trans h2
    rw [div_le_iff₀ hn', add_mul, one_div_mul_cancel hn'.ne']
    linarith

/-- With the edges kept, conformally equivalent rings are equal. -/
theorem eq_of_sides {m m' : ℝ} {h k : ℂ → ℂ} (E : Equiv2 m m' h k) {r1 r2 s : ℝ} (hs1 : Real.exp (-m') < s)
    (hs2 : s < 1) (hr1 : Real.exp (-m) < r1) (hr2 : r2 < 1)
    (hin : ∀ z ∈ Rg m, ‖z‖ < r1 → ‖h z‖ < s) (hout : ∀ z ∈ Rg m, r2 < ‖z‖ → s < ‖h z‖) : m' = m := by
  have H := norm_eq E hs1 hs2 hr1 hr2 hin hout
  have K : ∀ w ∈ Rg m', ‖k w‖ = ‖w‖ ^ (m / m') := by
    intro w hw
    have h1 := H (k w) (E.back hw)
    rw [E.hk w hw] at h1
    rw [h1, ← Real.rpow_mul (norm_nonneg _), show m' / m * (m / m') = 1 by
      field_simp [E.pos.ne', E.pos'.ne'], Real.rpow_one]
  obtain ⟨a, ha⟩ := int_of_norm E.pos E.dh H
  obtain ⟨b, hb⟩ := int_of_norm E.pos' E.dk K
  have ha0 : (0 : ℝ) < a := ha ▸ div_pos E.pos' E.pos
  have hb0 : (0 : ℝ) < b := hb ▸ div_pos E.pos E.pos'
  have hab : (a : ℝ) * b = 1 := by
    rw [← ha, ← hb]
    field_simp [E.pos.ne', E.pos'.ne']
  have hab' : a * b = 1 := by exact_mod_cast hab
  have ha1 : a = 1 := by
    have h1 : 0 < a := by exact_mod_cast ha0
    exact Int.eq_one_of_mul_eq_one_right h1.le hab'
  rw [ha1, Int.cast_one, div_eq_one_iff_eq E.pos.ne'] at ha
  exact ha

/-- Conformally equivalent rings are equal. -/
theorem ring_unique {m m' : ℝ} {h k : ℂ → ℂ} (E : Equiv2 m m' h k) : m' = m := by
  set r := Real.exp (-m) with hr
  set r' := Real.exp (-m') with hr'
  set s := Real.exp (-(m' / 2)) with hs
  have hr0 : 0 < r := Real.exp_pos _
  have hr'0 : 0 < r' := Real.exp_pos _
  have hs1 : r' < s := Real.exp_lt_exp.2 (by linarith [E.pos'])
  have hs2 : s < 1 := by
    rw [hs, ← Real.exp_zero]
    exact Real.exp_lt_exp.2 (by linarith [E.pos'])
  have hs0 : 0 < s := hr'0.trans hs1
  have hss : s * s = r' := by
    rw [hs, hr', ← Real.exp_add]
    congr 1
    ring
  obtain ⟨r1, r2, hr1, hr2, hmid⟩ := edge_of_side E (a := s) (b := s) hs1 hs2
  have hrr : r < 1 := by
    rw [hr, ← Real.exp_zero]
    exact Real.exp_lt_exp.2 (by linarith [E.pos])
  set U : Set ℂ := {z | r < ‖z‖ ∧ ‖z‖ < min r1 1} with hU
  set V : Set ℂ := {z | max r2 r < ‖z‖ ∧ ‖z‖ < 1} with hV
  have hUsub : U ⊆ Rg m := fun z hz => ⟨hz.1, hz.2.trans_le (min_le_right _ _)⟩
  have hVsub : V ⊆ Rg m := fun z hz => ⟨(le_max_right _ _).trans_lt hz.1, hz.2⟩
  -- the middle circle of the target is not reached from the collars
  have off : ∀ z ∈ Rg m, ‖z‖ < r1 ∨ r2 < ‖z‖ → ‖h z‖ ≠ s := by
    intro z hz h1 h2
    have h3 := hmid (h z) (E.mh hz) h2.ge h2.le
    rw [E.kh z hz] at h3
    rcases h1 with h1 | h1
    · exact absurd h3.1 (not_le.2 h1)
    · exact absurd h3.2 (not_le.2 h1)
  have side : ∀ W : Set ℂ, IsPreconnected W → W ⊆ Rg m → (∀ z ∈ W, ‖h z‖ ≠ s) →
      (∀ z ∈ W, ‖h z‖ < s) ∨ (∀ z ∈ W, s < ‖h z‖) := by
    intro W hW hsub hne
    by_contra hc
    rw [not_or] at hc
    push Not at hc
    obtain ⟨⟨a, ha, has⟩, ⟨b, hb, hbs⟩⟩ := hc
    obtain ⟨c, hc1, hc2⟩ := hW.intermediate_value hb ha ((E.dh.continuousOn.mono hsub).norm) ⟨hbs, has⟩
    exact hne c hc1 hc2
  have hUc := side U (collar_connected hr0) hUsub fun z hz =>
    off z (hUsub hz) (Or.inl (hz.2.trans_le (min_le_left _ _)))
  have hVc := side V (collar_connected (lt_max_of_lt_right hr0)) hVsub fun z hz =>
    off z (hVsub hz) (Or.inr ((le_max_left _ _).trans_lt hz.1))
  have memU : ∀ z ∈ Rg m, ‖z‖ < r1 → z ∈ U := fun z hz h1 => ⟨hz.1, lt_min h1 hz.2⟩
  have memV : ∀ z ∈ Rg m, r2 < ‖z‖ → z ∈ V := fun z hz h1 => ⟨max_lt h1 hz.1, hz.2⟩
  -- the two collars go to different sides
  obtain ⟨t1, t2, ht1, ht2, hmid2⟩ := edge_of_side E.symm (a := min r1 ((r + 1) / 2))
    (b := max r2 ((r + 1) / 2)) (lt_min hr1 (by linarith)) (max_lt hr2 (by linarith))
  have mid : ∀ z ∈ Rg m, ¬ ‖z‖ < r1 → ¬ r2 < ‖z‖ → t1 ≤ ‖h z‖ ∧ ‖h z‖ ≤ t2 := fun z hz h1 h2 =>
    hmid2 z hz ((min_le_left _ _).trans (not_lt.1 h1)) ((not_lt.1 h2).trans (le_max_left _ _))
  have far : ∀ x : ℝ, r' < x → x < 1 → ∃ z ∈ Rg m, ‖h z‖ = x := by
    intro x h1 h2
    have hx : (x : ℂ) ∈ Rg m' := by
      show r' < ‖(x : ℂ)‖ ∧ ‖(x : ℂ)‖ < 1
      rw [Complex.norm_real, Real.norm_of_nonneg (hr'0.trans h1).le]
      exact ⟨h1, h2⟩
    refine ⟨k x, E.back hx, ?_⟩
    rw [E.hk _ hx, Complex.norm_real, Real.norm_of_nonneg (hr'0.trans h1).le]
  have not_both_low : (∀ z ∈ U, ‖h z‖ < s) → (∀ z ∈ V, ‖h z‖ < s) → False := by
    intro a b
    obtain ⟨x, hx1, hx2⟩ : ∃ x, max s t2 < x ∧ x < 1 := exists_between (max_lt hs2 ht2)
    obtain ⟨z, hz, he⟩ := far x (hs1.trans ((le_max_left _ _).trans_lt hx1)) hx2
    have hsx : s < ‖h z‖ := he ▸ (le_max_left _ _).trans_lt hx1
    by_cases h1 : ‖z‖ < r1
    · exact absurd (a z (memU z hz h1)) (not_lt.2 hsx.le)
    by_cases h2 : r2 < ‖z‖
    · exact absurd (b z (memV z hz h2)) (not_lt.2 hsx.le)
    exact absurd (mid z hz h1 h2).2 (not_le.2 (he ▸ (le_max_right _ _).trans_lt hx1))
  have not_both_high : (∀ z ∈ U, s < ‖h z‖) → (∀ z ∈ V, s < ‖h z‖) → False := by
    intro a b
    have ht1' : r' < t1 := ht1
    obtain ⟨x, hx1, hx2⟩ : ∃ x, r' < x ∧ x < min s t1 := exists_between (lt_min hs1 ht1')
    obtain ⟨z, hz, he⟩ := far x hx1 ((hx2.trans_le (min_le_left _ _)).trans hs2)
    have hsx : ‖h z‖ < s := he ▸ hx2.trans_le (min_le_left _ _)
    by_cases h1 : ‖z‖ < r1
    · exact absurd (a z (memU z hz h1)) (not_lt.2 hsx.le)
    by_cases h2 : r2 < ‖z‖
    · exact absurd (b z (memV z hz h2)) (not_lt.2 hsx.le)
    exact absurd (mid z hz h1 h2).1 (not_le.2 (he ▸ hx2.trans_le (min_le_right _ _)))
  rcases hUc with a | a <;> rcases hVc with b | b
  · exact (not_both_low a b).elim
  · exact eq_of_sides E hs1 hs2 hr1 hr2 (fun z hz h1 => a z (memU z hz h1)) fun z hz h1 => b z (memV z hz h1)
  · -- the edges are exchanged: compose with the inversion of the target
    set c : ℂ → ℂ := fun w => (r' : ℂ) / w with hc
    have hcn : ∀ w : ℂ, ‖c w‖ = r' / ‖w‖ := fun w => by
      rw [hc]
      simp only [norm_div, Complex.norm_real, Real.norm_of_nonneg hr'0.le]
    have hcm : MapsTo c (Rg m') (Rg m') := fun w hw => by
      have hw0 : 0 < ‖w‖ := hr'0.trans hw.1
      refine ⟨?_, ?_⟩
      · show r' < ‖c w‖
        rw [hcn, lt_div_iff₀ hw0]
        nlinarith [hw.2]
      · show ‖c w‖ < 1
        rw [hcn, div_lt_one hw0]
        exact hw.1
    have hcc : ∀ w ∈ Rg m', c (c w) = w := fun w _ => by
      rw [hc]
      exact div_div_cancel₀ (Complex.ofReal_ne_zero.2 hr'0.ne')
    have hcd : DifferentiableOn ℂ c (Rg m') := fun w hw =>
      ((differentiableAt_const _).div differentiableAt_id
        (norm_pos_iff.1 (hr'0.trans hw.1))).differentiableWithinAt
    have E' : Equiv2 m m' (c ∘ h) (k ∘ c) :=
      ⟨E.pos, E.pos', hcd.comp E.dh E.mh, E.dk.comp hcd hcm, hcm.comp E.mh, E.back.comp hcm,
        fun z hz => by show k (c (c (h z))) = z; rw [hcc _ (E.mh hz), E.kh z hz],
        fun w hw => by show c (h (k (c w))) = w; rw [E.hk _ (hcm hw), hcc w hw]⟩
    refine eq_of_sides E' (s := s) hs1 hs2 hr1 hr2 (fun z hz h1 => ?_) (fun z hz h1 => ?_)
    · have h2 := a z (memU z hz h1)
      have h3 : 0 < ‖h z‖ := hr'0.trans (E.mh hz).1
      show ‖c (h z)‖ < s
      rw [hcn, div_lt_iff₀ h3, ← hss]
      exact mul_lt_mul_of_pos_left h2 hs0
    · have h2 := b z (memV z hz h1)
      have h3 : 0 < ‖h z‖ := hr'0.trans (E.mh hz).1
      show s < ‖c (h z)‖
      rw [hcn, lt_div_iff₀ h3, ← hss]
      exact mul_lt_mul_of_pos_left h2 hs0
  · exact (not_both_high a b).elim

/-! ### The modulus of a cut -/

theorem ring_chart {I : AnnularCut} (hn : Numbers I) :
    InjOn (localCoord I.map) (Rg I.modulus) ∧ DifferentiableOn ℂ (localCoord I.map) (Rg I.modulus) ∧
      localCoord I.map '' Rg I.modulus = value '' I.region ∧ pole ∉ I.region ∧ 0 < I.modulus := by
  obtain ⟨⟨hgood, _, _, hm, hext, _⟩, _, _⟩ := hn
  have hpole : pole ∉ I.region := by
    intro h
    have h2 := connectedComponentIn_subset _ _ h.1
    exact h2 (Or.inl ⟨1, ⟨zero_le_one, le_rfl⟩, hgood.1⟩)
  have hfin : ∀ z ∈ Rg I.modulus, I.map (pt z) ≠ pole := fun z hz h =>
    hpole (h ▸ hext.1.2.2.1.mapsTo ⟨z, hz, rfl⟩)
  refine ⟨fun a ha b hb hab => ?_, fun z hz => ?_, ?_, hpole, hm⟩
  · have h := value_inj (hfin a ha) (hfin b hb) hab
    exact OnePoint.coe_injective (hext.1.2.2.1.injOn ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩ h)
  · exact (hext.1.2.2.2.2 z ⟨z, hz, rfl⟩ (hfin z hz)).differentiableWithinAt
  · apply Subset.antisymm
    · rintro w ⟨z, hz, rfl⟩
      exact ⟨_, hext.1.2.2.1.mapsTo ⟨z, hz, rfl⟩, rfl⟩
    · rintro w ⟨x, hx, rfl⟩
      obtain ⟨_, ⟨z, hz, rfl⟩, rfl⟩ := hext.1.2.2.1.surjOn hx
      exact ⟨z, hz, rfl⟩

theorem modulusUnique : ModulusUnique := by
  intro I I' n n' d
  obtain ⟨hi, hd, him, _, hm⟩ := ring_chart n
  obtain ⟨hi', hd', him', _, hm'⟩ := ring_chart n'
  have hreg : I'.region = I.region := by
    unfold AnnularCut.region AnnularCut.fill
    rw [d.1, d.2.1]
  rw [hreg] at him'
  set g := localCoord I.map with hg
  set g' := localCoord I'.map with hg'
  set A := Rg I.modulus with hA
  set A' := Rg I'.modulus with hA'
  have himg : g '' A = g' '' A' := him.trans him'.symm
  have m1 : MapsTo g A (g' '' A') := fun z hz => himg ▸ mem_image_of_mem g hz
  have m2 : MapsTo g' A' (g '' A) := fun z hz => himg.symm ▸ mem_image_of_mem g' hz
  refine ring_unique (m := I.modulus) (m' := I'.modulus) (h := Function.invFunOn g' A' ∘ g)
    (k := Function.invFunOn g A ∘ g') ⟨hm, hm', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (IGBlueprint.Lib.N27_5.exit_differentiableOn_inv (rg_open _) hd' hi').comp hd m1
  · exact (IGBlueprint.Lib.N27_5.exit_differentiableOn_inv (rg_open _) hd hi).comp hd' m2
  · exact fun z hz => Function.invFunOn_mem (m1 hz)
  · exact fun z hz => Function.invFunOn_mem (m2 hz)
  · intro z hz
    have h1 : g' (Function.invFunOn g' A' (g z)) = g z := Function.invFunOn_eq (m1 hz)
    show Function.invFunOn g A (g' (Function.invFunOn g' A' (g z))) = z
    rw [h1]
    exact hi.leftInvOn_invFunOn hz
  · intro z hz
    have h1 : g (Function.invFunOn g A (g' z)) = g' z := Function.invFunOn_eq (m2 hz)
    show Function.invFunOn g' A' (g (Function.invFunOn g A (g' z))) = z
    rw [h1]
    exact hi'.leftInvOn_invFunOn hz


end IGBlueprint.E3
end
