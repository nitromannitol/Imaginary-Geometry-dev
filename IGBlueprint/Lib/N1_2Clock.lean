import IGBlueprint.Lib.N1_2Mark

/-!
# Clause 1 of node 1.2: the constant-clock representative of the axis

Along the axis, spherical distance is additive: the point `i·y` sits at arc length
`2·arctan y` from `0`, and the pole at `π`. So the truncated variation of a parametrization is
`max (θ t - δ) 0`, where `θ` is the arc length, and the clock is `cprof (θ t)` for an explicit
continuous strictly increasing profile `cprof`. Reparametrizing the axis by
`w ↦ cprof (apos w) / cprof π` gives a constant-clock representative (`hasRep_axis`). Endpoints
and the axis property pass through matching cost zero, which gives the chord property
(`axis_chord`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N1_2

open IGBlueprint

/-- The parametrization in `S01.axis`. -/
def axisFun (t : ℝ) : Sph := if t < 1 then north (t / (1 - t)) else pole

/-! ### Truncated variation along an additive parametrization -/

theorem max_add_max_le {a b δ : ℝ} (hδ : 0 ≤ δ) (ha : 0 ≤ a + δ) (hb : 0 ≤ b + δ) :
    max a 0 + max b 0 ≤ max (a + b + δ) 0 := by
  have h1 := le_max_left (a + b + δ) 0
  have h2 := le_max_right (a + b + δ) 0
  rcases le_total a 0 with ha' | ha' <;> rcases le_total b 0 with hb' | hb'
  · rw [max_eq_right ha', max_eq_right hb']; linarith
  · rw [max_eq_right ha', max_eq_left hb']; linarith
  · rw [max_eq_left ha', max_eq_right hb']; linarith
  · rw [max_eq_left ha', max_eq_left hb']; linarith

theorem sum_max_le (d : ℕ → ℝ) (hd : ∀ i, 0 ≤ d i) {δ : ℝ} (hδ : 0 ≤ δ) (n : ℕ) :
    ∑ i ∈ Finset.range n, max (d i - δ) 0 ≤ max ((∑ i ∈ Finset.range n, d i) - δ) 0 := by
  induction n with
  | zero =>
    simp only [Finset.sum_range_zero]
    exact le_max_right _ _
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have hS : 0 ≤ ∑ i ∈ Finset.range n, d i := Finset.sum_nonneg fun i _ => hd i
    have key := max_add_max_le hδ (a := (∑ i ∈ Finset.range n, d i) - δ) (b := d n - δ)
      (by linarith) (by linarith [hd n])
    have he : (∑ i ∈ Finset.range n, d i) - δ + (d n - δ) + δ =
        (∑ i ∈ Finset.range n, d i) + d n - δ := by ring
    rw [he] at key
    linarith

/-- Truncated variation when the spherical distance is the increment of a monotone `θ`. -/
theorem tv_geo {p : RawCurve} {θ : unitInterval → ℝ} (hθ : Monotone θ) (h0 : θ 0 = 0)
    (hd : ∀ u v : unitInterval, u ≤ v → sdist (p u) (p v) = θ v - θ u) (t : unitInterval)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    Curve.truncatedVariation p t δ = max (θ t - δ) 0 := by
  unfold Curve.truncatedVariation
  refine IsGreatest.csSup_eq ⟨⟨1, fun i => if i = 0 then 0 else t, ?_, rfl, rfl, ?_⟩, ?_⟩
  · intro i j hij
    by_cases hi : i = 0
    · subst hi
      show (0 : unitInterval) ≤ if j = 0 then 0 else t
      split_ifs
      · exact le_rfl
      · exact t.2.1
    · have hj : j ≠ 0 := by omega
      simp only [hi, hj, ↓reduceIte, le_refl]
  · rw [Finset.sum_range_one]
    show max (θ t - δ) 0 = max (sdist (p 0) (p t) - δ) 0
    rw [hd 0 t t.2.1, h0, sub_zero]
  · rintro r ⟨n, u, hu, hu0, hun, rfl⟩
    have hd' : ∀ i, sdist (p (u i)) (p (u (i+1))) = θ (u (i+1)) - θ (u i) :=
      fun i => hd _ _ (hu (Nat.le_succ i))
    simp only [hd']
    have key := sum_max_le (fun i => θ (u (i+1)) - θ (u i))
      (fun i => sub_nonneg.2 (hθ (hu (Nat.le_succ i)))) hδ n
    beta_reduce at key
    have hs : ∑ i ∈ Finset.range n, (θ (u (i+1)) - θ (u i)) = θ t := by
      have := Finset.sum_range_sub (fun i => θ (u i)) n
      beta_reduce at this
      rw [this, hun, hu0, h0, sub_zero]
    rw [hs] at key
    exact key

/-! ### The clock profile -/

/-- The `n`-th term of the clock at arc length `s`. -/
def cterm (n : ℕ) (s : ℝ) : ℝ :=
  (1/2 : ℝ) ^ (n+1) * max (s - (1/2 : ℝ) ^ (n+1)) 0 / (1 + max (s - (1/2 : ℝ) ^ (n+1)) 0)

/-- The clock as a function of arc length. -/
def cprof (s : ℝ) : ℝ := ∑' n, cterm n s

theorem clock_eq {p : RawCurve} {θ : unitInterval → ℝ} (hθ : Monotone θ) (h0 : θ 0 = 0)
    (hd : ∀ u v : unitInterval, u ≤ v → sdist (p u) (p v) = θ v - θ u) (t : unitInterval) :
    Curve.clock p t = cprof (θ t) := by
  unfold Curve.clock cprof
  refine tsum_congr fun n => ?_
  have hδ : (0 : ℝ) ≤ (1/2 : ℝ) ^ (n+1) := by positivity
  show (1/2 : ℝ) ^ (n+1) * Curve.truncatedVariation p t ((1/2 : ℝ) ^ (n+1)) /
      (1 + Curve.truncatedVariation p t ((1/2 : ℝ) ^ (n+1))) = cterm n (θ t)
  rw [tv_geo hθ h0 hd t hδ]
  rfl

theorem cterm_nonneg (n : ℕ) (s : ℝ) : 0 ≤ cterm n s := by
  have hm := le_max_right (s - (1/2 : ℝ) ^ (n+1)) 0
  unfold cterm
  exact div_nonneg (mul_nonneg (by positivity) hm) (by linarith)

theorem cterm_le (n : ℕ) (s : ℝ) : cterm n s ≤ (1/2 : ℝ) ^ n := by
  have hm := le_max_right (s - (1/2 : ℝ) ^ (n+1)) 0
  have hδ : (0 : ℝ) < (1/2 : ℝ) ^ (n+1) := by positivity
  have hδn : (1/2 : ℝ) ^ (n+1) ≤ (1/2 : ℝ) ^ n :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ n)
  unfold cterm
  rw [div_le_iff₀ (by linarith)]
  nlinarith

theorem summable_cterm (s : ℝ) : Summable fun n => cterm n s :=
  Summable.of_nonneg_of_le (fun n => cterm_nonneg n s) (fun n => cterm_le n s)
    summable_geometric_two

theorem continuous_cterm (n : ℕ) : Continuous (cterm n) := by
  have hm : Continuous fun s : ℝ => max (s - (1/2 : ℝ) ^ (n+1)) 0 :=
    (continuous_id.sub continuous_const).max continuous_const
  exact (continuous_const.mul hm).div (continuous_const.add hm) fun s => by
    have := le_max_right (s - (1/2 : ℝ) ^ (n+1)) 0
    exact (by linarith : (0 : ℝ) < 1 + max (s - (1/2 : ℝ) ^ (n+1)) 0).ne'

theorem continuous_cprof : Continuous cprof :=
  continuous_tsum continuous_cterm summable_geometric_two fun n s => by
    rw [Real.norm_eq_abs, abs_of_nonneg (cterm_nonneg n s)]
    exact cterm_le n s

theorem cprof_zero : cprof 0 = 0 := by
  have h : ∀ n, cterm n 0 = 0 := fun n => by
    have hδ : (0 : ℝ) < (1/2 : ℝ) ^ (n+1) := by positivity
    unfold cterm
    rw [max_eq_right (by linarith)]
    simp
  unfold cprof
  simp [h]

theorem cterm_mono (n : ℕ) {s s' : ℝ} (h : s ≤ s') : cterm n s ≤ cterm n s' := by
  unfold cterm
  set δ := (1/2 : ℝ) ^ (n+1) with hδdef
  have hδ : 0 < δ := by positivity
  have hm : max (s - δ) 0 ≤ max (s' - δ) 0 := max_le_max (by linarith) le_rfl
  have h1 := le_max_right (s - δ) 0
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_left hm hδ.le]

theorem cterm_lt (n : ℕ) {s s' : ℝ} (h : s < s') (hs' : (1/2 : ℝ) ^ (n+1) < s') :
    cterm n s < cterm n s' := by
  unfold cterm
  set δ := (1/2 : ℝ) ^ (n+1) with hδdef
  have hδ : 0 < δ := by positivity
  have hm' : max (s' - δ) 0 = s' - δ := max_eq_left (by linarith)
  have hm : max (s - δ) 0 < s' - δ := max_lt (by linarith) (by linarith)
  have h1 := le_max_right (s - δ) 0
  rw [hm', div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith [mul_lt_mul_of_pos_left hm hδ]

theorem cprof_mono {s s' : ℝ} (h : s ≤ s') : cprof s ≤ cprof s' :=
  Summable.tsum_le_tsum (fun n => cterm_mono n h) (summable_cterm s) (summable_cterm s')

theorem cprof_lt {s s' : ℝ} (h : s < s') (hs' : 0 < s') : cprof s < cprof s' := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hs' (by norm_num : (1/2 : ℝ) < 1)
  have hn' : (1/2 : ℝ) ^ (n+1) < s' :=
    lt_of_le_of_lt (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ n)) hn
  exact Summable.tsum_lt_tsum_of_nonneg (fun b => cterm_nonneg b s) (fun b => cterm_mono b h.le)
    (cterm_lt n h hn') (summable_cterm s')

theorem cprof_nonneg (s : ℝ) : 0 ≤ cprof s := tsum_nonneg fun n => cterm_nonneg n s

theorem cprof_pi_pos : 0 < cprof Real.pi := by
  have := cprof_lt Real.pi_pos Real.pi_pos
  rwa [cprof_zero] at this

/-! ### Arc length along the axis -/

/-- Spherical arc length from `0` to `axisFun u`. -/
def apos (u : ℝ) : ℝ := if u < 1 then 2 * Real.arctan (u / (1 - u)) else Real.pi

theorem apos_zero : apos 0 = 0 := by simp [apos]

theorem apos_one : apos 1 = Real.pi := by simp [apos]

theorem norm_axis (y : ℝ) : ‖(y : ℂ) * Complex.I‖ = |y| := by
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]

theorem gf_axis (y : ℝ) : gf ((y : ℂ) * Complex.I) = Real.sqrt (1 + y ^ 2) := by
  unfold gf
  rw [norm_axis, sq_abs]

theorem arctan_nonneg' {a : ℝ} (ha : 0 ≤ a) : 0 ≤ Real.arctan a := by
  rw [← Real.arctan_zero]
  exact Real.arctan_mono ha

theorem sdist_axis_pt {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    sdist (pt ((a : ℂ) * Complex.I)) (pt ((b : ℂ) * Complex.I)) =
      2 * Real.arctan b - 2 * Real.arctan a := by
  rw [sdist_pt_pt]
  have hsub : (a : ℂ) * Complex.I - (b : ℂ) * Complex.I = ((a - b : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [hsub, norm_axis, gf_axis, gf_axis, abs_of_nonpos (by linarith), neg_sub]
  have hA := Real.sqrt_pos.2 (by positivity : (0 : ℝ) < 1 + a ^ 2)
  have hB := Real.sqrt_pos.2 (by positivity : (0 : ℝ) < 1 + b ^ 2)
  have hsin : Real.sin (Real.arctan b - Real.arctan a) =
      (b - a) / (Real.sqrt (1 + a ^ 2) * Real.sqrt (1 + b ^ 2)) := by
    simp only [Real.sin_sub, Real.sin_arctan, Real.cos_arctan]
    field_simp
  rw [← hsin, Real.arcsin_sin]
  · ring
  · have := Real.arctan_mono hab
    linarith [Real.pi_pos]
  · have h1 := Real.arctan_lt_pi_div_two b
    have h2 := arctan_nonneg' ha
    linarith

theorem sdist_axis_pole {a : ℝ} (ha : 0 ≤ a) :
    sdist (pt ((a : ℂ) * Complex.I)) pole = Real.pi - 2 * Real.arctan a := by
  rw [sdist_pt_pole, gf_axis, ← Real.cos_arctan, ← Real.sin_pi_div_two_sub, Real.arcsin_sin]
  · ring
  · have := Real.arctan_lt_pi_div_two a
    linarith [Real.pi_pos]
  · have := arctan_nonneg' ha
    linarith

theorem ratio_le {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v < 1) :
    u / (1 - u) ≤ v / (1 - v) := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem ratio_lt {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) (hv : v < 1) :
    u / (1 - u) < v / (1 - v) := by
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem sdist_axisFun {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) :
    sdist (axisFun u) (axisFun v) = apos v - apos u := by
  rcases hv.lt_or_eq with hv1 | rfl
  · have hu1 : u < 1 := lt_of_le_of_lt huv hv1
    simp only [axisFun, apos, if_pos hu1, if_pos hv1, north]
    rw [sdist_axis_pt (div_nonneg hu (by linarith)) (ratio_le hu huv hv1)]
  · rcases huv.lt_or_eq with hu1 | rfl
    · simp only [axisFun, apos, if_pos hu1, if_neg (lt_irrefl (1 : ℝ)), north]
      rw [sdist_axis_pole (div_nonneg hu (by linarith))]
    · rw [sdist_self, sub_self]

theorem apos_lt {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1) : apos u < apos v := by
  have hu1 : u < 1 := lt_of_lt_of_le huv hv
  rcases hv.lt_or_eq with hv1 | rfl
  · simp only [apos, if_pos hu1, if_pos hv1]
    have := Real.arctan_strictMono (ratio_lt hu huv hv1)
    linarith
  · simp only [apos, if_pos hu1, if_neg (lt_irrefl (1 : ℝ))]
    have := Real.arctan_lt_pi_div_two (u / (1 - u))
    linarith

theorem apos_nonneg {u : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1) : 0 ≤ apos u := by
  rcases hu.lt_or_eq with h | rfl
  · rw [← apos_zero]
    exact (apos_lt le_rfl h hu1).le
  · rw [apos_zero]

theorem apos_le_pi {u : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1) : apos u ≤ Real.pi := by
  rcases hu1.lt_or_eq with h | rfl
  · rw [← apos_one]
    exact (apos_lt hu h le_rfl).le
  · rw [apos_one]

theorem tendsto_ratio : Tendsto (fun u : ℝ => u / (1 - u)) (𝓝[<] 1) atTop := by
  have h1 : Tendsto (fun u : ℝ => 1 - u) (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun u hu =>
      Set.mem_Ioi.2 (sub_pos.2 hu)⟩
    have : Tendsto (fun u : ℝ => 1 - u) (𝓝 1) (𝓝 (1 - 1)) :=
      (continuous_const.sub continuous_id).tendsto 1
    rw [sub_self] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun u : ℝ => u * (1 - u)⁻¹) (𝓝[<] 1) atTop :=
    Filter.Tendsto.pos_mul_atTop one_pos (tendsto_id.mono_left nhdsWithin_le_nhds)
      (tendsto_inv_nhdsGT_zero.comp h1)
  simpa only [div_eq_mul_inv] using h2

theorem continuousOn_apos : ContinuousOn apos unitInterval := by
  intro u hu
  rcases hu.2.lt_or_eq with hlt | rfl
  · have hc : ContinuousAt (fun v : ℝ => 2 * Real.arctan (v / (1 - v))) u :=
      continuousAt_const.mul (Real.continuous_arctan.continuousAt.comp
        (continuousAt_id.div (continuousAt_const.sub continuousAt_id) (sub_ne_zero.2 hlt.ne')))
    refine (hc.congr ?_).continuousWithinAt
    filter_upwards [Iio_mem_nhds hlt] with v hv
    exact (if_pos hv).symm
  · have hsub : unitInterval ⊆ (unitInterval ∩ Iio 1) ∪ {1} := by
      intro v hv
      rcases hv.2.lt_or_eq with h | h
      · exact Or.inl ⟨hv, h⟩
      · exact Or.inr h
    refine ContinuousWithinAt.mono ?_ hsub
    refine continuousWithinAt_union.2 ⟨?_, continuousWithinAt_singleton⟩
    have hT : Tendsto (fun v : ℝ => 2 * Real.arctan (v / (1 - v))) (𝓝[<] 1) (𝓝 Real.pi) := by
      have := ((Real.tendsto_arctan_atTop.comp tendsto_ratio).mono_right
        nhdsWithin_le_nhds).const_mul 2
      rw [show 2 * (Real.pi / 2) = Real.pi by ring] at this
      exact this
    rw [ContinuousWithinAt, apos_one]
    refine (hT.mono_left (nhdsWithin_mono _ inter_subset_right)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with v hv
    exact (if_pos hv.2).symm

/-! ### The constant-clock reparametrization -/

/-- Normalized clock of the axis at parameter `w`. -/
def eclock (w : ℝ) : ℝ := cprof (apos w) / cprof Real.pi

theorem eclock_mem {w : ℝ} (hw : w ∈ unitInterval) : eclock w ∈ unitInterval :=
  ⟨div_nonneg (cprof_nonneg _) cprof_pi_pos.le,
    (div_le_one cprof_pi_pos).2 (cprof_mono (apos_le_pi hw.1 hw.2))⟩

def eI (w : unitInterval) : unitInterval := ⟨eclock w, eclock_mem w.2⟩

theorem eI_strictMono : StrictMono eI := fun v w h => by
  show cprof (apos v) / cprof Real.pi < cprof (apos w) / cprof Real.pi
  have hvw := apos_lt v.2.1 h w.2.2
  refine div_lt_div_of_pos_right (cprof_lt hvw ?_) cprof_pi_pos
  exact lt_of_le_of_lt (apos_nonneg v.2.1 v.2.2) hvw

theorem eclock_zero : eclock 0 = 0 := by
  rw [eclock, apos_zero, cprof_zero, zero_div]

theorem eclock_one : eclock 1 = 1 := by
  rw [eclock, apos_one, div_self cprof_pi_pos.ne']

theorem eI_surjective : Function.Surjective eI := by
  intro u
  have hc : ContinuousOn eclock (Icc 0 1) :=
    (continuous_cprof.comp_continuousOn continuousOn_apos).div_const _
  obtain ⟨v, hv, hgv⟩ := intermediate_value_Icc zero_le_one hc
    (show (u : ℝ) ∈ Icc (eclock 0) (eclock 1) by rw [eclock_zero, eclock_one]; exact u.2)
  exact ⟨⟨v, hv⟩, Subtype.ext hgv⟩

/-- A raw curve matched to `q` by an order isomorphism has matching cost zero to it. -/
theorem matchCost_eq_zero_of {p q : RawCurve} (e : unitInterval ≃o unitInterval)
    (h : ∀ u, p u = q (e u)) : matchCost p q = 0 := by
  refine le_antisymm ?_ (matchCost_nonneg p q)
  unfold matchCost
  have hnn : ∀ c ∈ {c | ∃ e : unitInterval ≃o unitInterval,
      c = sSup (range fun u => sdist (p u) (q (e u)))}, 0 ≤ c := by
    rintro c ⟨e, rfl⟩
    exact Real.sSup_nonneg (by rintro _ ⟨u, rfl⟩; exact sdist_nonneg _ _)
  refine (csInf_le ⟨0, hnn⟩ ⟨e, rfl⟩).trans (le_of_eq ?_)
  have h0 : (fun u => sdist (p u) (q (e u))) = fun _ => 0 := by
    funext u
    rw [h u, sdist_self]
  rw [h0, Set.range_const, csSup_singleton]

/-- **The axis has a constant-clock representative.** -/
theorem hasRep_axis : HasRep axisCurve := by
  set r := Classical.epsilon fun p : RawCurve => ∀ u : unitInterval, p u = axisFun u with hrdef
  have hr : ∀ u, r u = axisFun u := fun u => ofFun_spec (f := axisFun) continuousOn_axisFun u
  let E : unitInterval ≃o unitInterval :=
    StrictMono.orderIsoOfSurjective eI eI_strictMono eI_surjective
  have hE : ∀ u, ((E u : unitInterval) : ℝ) = eclock u := fun u => by
    rw [show E u = eI u from
      congrFun (StrictMono.coe_orderIsoOfSurjective eI eI_strictMono eI_surjective) u]
    rfl
  have hE0 : E.symm 0 = 0 := by
    have : E 0 = 0 := Subtype.ext (by rw [hE]; exact eclock_zero)
    rw [OrderIso.symm_apply_eq]
    exact this.symm
  have hE1 : E.symm 1 = 1 := by
    have : E 1 = 1 := Subtype.ext (by rw [hE]; exact eclock_one)
    rw [OrderIso.symm_apply_eq]
    exact this.symm
  let p : RawCurve := r.comp ⟨E.symm, E.symm.continuous⟩
  have hp : ∀ u, p u = axisFun (E.symm u) := fun u => hr (E.symm u)
  let θ : unitInterval → ℝ := fun u => apos (E.symm u)
  have hd : ∀ u v : unitInterval, u ≤ v → sdist (p u) (p v) = θ v - θ u := fun u v huv => by
    rw [hp, hp]
    exact sdist_axisFun (E.symm u).2.1 (E.symm.monotone huv) (E.symm v).2.2
  have hθ : Monotone θ := fun u v huv => by
    have := hd u v huv
    have := sdist_nonneg (p u) (p v)
    linarith
  have h0 : θ 0 = 0 := by
    show apos (E.symm 0) = 0
    rw [hE0]
    exact apos_zero
  have hclock : ∀ t, Curve.clock p t = cprof (θ t) := clock_eq hθ h0 hd
  refine ⟨p, ?_, fun t => ?_⟩
  · have hm : matchCost p r = 0 := matchCost_eq_zero_of E.symm fun u => rfl
    exact Quot.sound (r := fun f g : RawCurve => matchCost f g = 0) hm
  · rw [hclock, hclock]
    show cprof (apos (E.symm t)) = (t : ℝ) * cprof (apos (E.symm 1))
    rw [hE1, show ((1 : unitInterval) : ℝ) = 1 from rfl, apos_one]
    have h1 : cprof (apos (E.symm t)) = eclock (E.symm t) * cprof Real.pi := by
      rw [eclock, div_mul_cancel₀ _ cprof_pi_pos.ne']
    rw [h1, ← hE, OrderIso.apply_symm_apply]

/-! ### Endpoints and trace of the axis -/

theorem eq_of_sdist_eq_zero {x y : Sph} (h : sdist x y = 0) : x = y := by
  rcases sph_cases x with rfl | ⟨z, rfl⟩ <;> rcases sph_cases y with rfl | ⟨w, rfl⟩
  · rfl
  · rw [sdist_pole_pt] at h
    have := Real.arcsin_pos.2 (one_div_pos.2 (gf_pos w))
    linarith
  · rw [sdist_pt_pole] at h
    have := Real.arcsin_pos.2 (one_div_pos.2 (gf_pos z))
    linarith
  · rw [sdist_pt_pt] at h
    have hden := mul_pos (gf_pos z) (gf_pos w)
    have h2 : ‖z - w‖ / (gf z * gf w) = 0 := by
      by_contra hne
      have hpos : 0 < ‖z - w‖ / (gf z * gf w) :=
        lt_of_le_of_ne (div_nonneg (norm_nonneg _) hden.le) (Ne.symm hne)
      have := Real.arcsin_pos.2 hpos
      linarith
    rcases div_eq_zero_iff.1 h2 with h3 | h3
    · rw [norm_eq_zero, sub_eq_zero] at h3
      rw [h3]
    · exact absurd h3 hden.ne'

theorem orderIso_zero (e : unitInterval ≃o unitInterval) : e 0 = 0 := by
  have h1 : e 0 ≤ e (e.symm 0) := e.monotone (show (0 : ℝ) ≤ (e.symm 0 : ℝ) from (e.symm 0).2.1)
  rw [OrderIso.apply_symm_apply] at h1
  exact le_antisymm h1 (show (0 : ℝ) ≤ (e 0 : ℝ) from (e 0).2.1)

theorem orderIso_one (e : unitInterval ≃o unitInterval) : e 1 = 1 := by
  have h1 : e (e.symm 1) ≤ e 1 := e.monotone (show (e.symm 1 : ℝ) ≤ 1 from (e.symm 1).2.2)
  rw [OrderIso.apply_symm_apply] at h1
  exact le_antisymm (show (e 1 : ℝ) ≤ 1 from (e 1).2.2) h1

theorem eq_at_of_match {p q : RawCurve} (h : matchCost p q = 0) (u : unitInterval)
    (hu : ∀ e : unitInterval ≃o unitInterval, e u = u) : p u = q u := by
  apply eq_of_sdist_eq_zero
  refine le_antisymm (le_of_forall_pos_lt_add fun δ hδ => ?_) (sdist_nonneg _ _)
  obtain ⟨e, he⟩ := exists_match h hδ
  have h1 := he u
  rw [hu e] at h1
  linarith

theorem eq_at_of_quot {p q : RawCurve}
    (h : Quot.mk (fun f g : RawCurve => matchCost f g = 0) p = Quot.mk _ q) (u : unitInterval)
    (hu : ∀ e : unitInterval ≃o unitInterval, e u = u) : p u = q u := by
  have hE := Quot.eqvGen_exact h
  clear h
  induction hE with
  | rel a b hab => exact eq_at_of_match hab u hu
  | refl => rfl
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ hab hbc => exact hab.trans hbc

theorem axis_rep_at (u : unitInterval) (hu : ∀ e : unitInterval ≃o unitInterval, e u = u) :
    axisCurve.rep u = axisFun u := by
  have hq : Quot.mk (fun f g : RawCurve => matchCost f g = 0) axisCurve.rep =
      Quot.mk _ (Classical.epsilon fun p : RawCurve => ∀ u : unitInterval, p u = axisFun u) :=
    ofRaw_rep hasRep_axis
  rw [eq_at_of_quot hq u hu]
  exact ofFun_spec (f := axisFun) continuousOn_axisFun u

theorem axis_start : axisCurve.start = pt 0 := by
  show axisCurve.run ((0 : unitInterval) : ℝ) = pt 0
  rw [run_eq_rep, axis_rep_at 0 orderIso_zero]
  simp [axisFun, north]

theorem axis_finish : axisCurve.finish = pole := by
  show axisCurve.run ((1 : unitInterval) : ℝ) = pole
  rw [run_eq_rep, axis_rep_at 1 orderIso_one]
  simp [axisFun]

theorem axis_trace_onAxis {y : Sph} (hy : y ∈ axisCurve.trace) : OnAxis y := by
  obtain ⟨u, hu, rfl⟩ := hy
  exact onAxis_run_axis hasRep_axis u hu

theorem onAxis_mem_closure_half {x : Sph} (hx : OnAxis x) : x ∈ closure half := by
  rcases sph_cases x with rfl | ⟨z, rfl⟩
  · have h : Tendsto (fun y : ℝ => (y : ℂ) * Complex.I) atTop (cocompact ℂ) := by
      refine tendsto_cocompact_of_tendsto_dist_comp_atTop 0 ?_
      have : (fun y : ℝ => dist ((y : ℂ) * Complex.I) 0) = fun y : ℝ => |y| := by
        funext y
        rw [dist_zero_right, norm_axis]
      rw [this]
      exact tendsto_abs_atTop_atTop
    have h' : Tendsto (fun y : ℝ => (y : ℂ) * Complex.I) atTop (coclosedCompact ℂ) := by
      rw [Filter.coclosedCompact_eq_cocompact]
      exact h
    refine mem_closure_of_tendsto (OnePoint.tendsto_coe_infty.comp h') ?_
    filter_upwards [eventually_gt_atTop 0] with y hy
    exact ⟨(y : ℂ) * Complex.I, show 0 < ((y : ℂ) * Complex.I).im by rw [axis_im]; exact hy, rfl⟩
  · obtain ⟨-, him⟩ := onAxis_pt.1 hx
    have hz : z ∈ closure H := by
      show z ∈ closure {z : ℂ | 0 < z.im}
      rw [Complex.closure_setOfPred_lt_im]
      exact him
    exact image_closure_subset_closure_image (OnePoint.continuous_coe : Continuous pt)
      ⟨z, hz, rfl⟩

/-- **The axis is a chord of the half-plane with a null real trace.** -/
theorem axis_chord : IsChord half (pt 0) pole axisCurve ∧ volume axisCurve.realTrace = 0 := by
  refine ⟨⟨axis_start, axis_finish, fun y hy => onAxis_mem_closure_half (axis_trace_onAxis hy)⟩,
    ?_⟩
  refine measure_mono_null (fun x hx => ?_) (Real.volume_singleton (a := 0))
  have h1 : OnAxis (pt (x : ℂ)) := axis_trace_onAxis hx
  have h2 := (onAxis_pt.1 h1).1
  rw [Complex.ofReal_re] at h2
  exact Set.mem_singleton_iff.2 h2

end IGBlueprint.Lib.N1_2
