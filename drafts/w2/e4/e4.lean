/-! ### w2: E4 -/

theorem collar_periodic {m : ℝ} {u : ℂ → ℝ}
    (h1 : ∀ w ∈ strip m, u (w + (2 * π : ℝ) * Complex.I) = u w) :
    ∀ (j : ℤ) (w : ℂ), w ∈ strip m → u (w + (j * (2 * π) : ℝ) * Complex.I) = u w := by
  intro j w hw
  have hmemj (k : ℤ) : w + (k * (2 * π) : ℝ) * Complex.I ∈ strip m := by
    simpa [strip] using hw
  have hstep (k : ℤ) : u (w + ((k + 1 : ℤ) * (2 * π) : ℝ) * Complex.I) =
      u (w + (k * (2 * π) : ℝ) * Complex.I) := by
    have e1 : w + ((k + 1 : ℤ) * (2 * π) : ℝ) * Complex.I =
        (w + (k * (2 * π) : ℝ) * Complex.I) + (2 * π : ℝ) * Complex.I := by push_cast; ring
    rw [e1, h1 _ (hmemj k)]
  induction j using Int.induction_on with
  | zero => simp
  | succ k ih => rw [hstep k, ih]
  | pred k ih =>
    have h := hstep (-(k : ℤ) - 1)
    rw [sub_add_cancel] at h
    rw [← h, ih]

theorem collar_ref_harmonic (p : PairParameters) (I : AnnularCut) :
    InnerProductSpace.HarmonicOnNhd
      ((refWord p I).harmonic p.q (π * chi p.q / 2 - p.ρ * lam p.q / 2)) (Metric.ball (0 : ℂ) 1) := by
  intro z hz
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
  have harg (a : ℝ) : InnerProductSpace.HarmonicAt (fun z : ℂ => (1 - z * cis (-a)).arg) z := by
    have hn : ‖cis (-a)‖ = 1 := Complex.norm_exp_ofReal_mul_I _
    have hs : 1 - z * cis (-a) ∈ Complex.slitPlane := by
      refine Or.inl ?_
      have h := (Complex.re_le_norm (z * cis (-a))).trans_lt
        (by rwa [norm_mul, hn, mul_one] : ‖z * cis (-a)‖ < 1)
      rw [Complex.sub_re, Complex.one_re]
      linarith
    have han : AnalyticAt ℂ (fun z : ℂ => Complex.log (1 - z * cis (-a))) z :=
      (analyticAt_const.sub (analyticAt_id.mul analyticAt_const)).clog hs
    refine (InnerProductSpace.harmonicAt_congr_nhds ?_).1 han.harmonicAt_im
    exact Filter.Eventually.of_forall fun y => Complex.log_im _
  have hc (c : ℝ) : InnerProductSpace.HarmonicAt (fun _ : ℂ => c) z :=
    (analyticAt_const (v := (c : ℂ))).harmonicAt_re
  set C : ℝ := π * chi p.q / 2 - p.ρ * lam p.q / 2 with hC
  set w := refWord p I with hw
  have h := ((hc (C - (w.w + (∑ i, w.ρ i * w.v i) / 2) / Real.sqrt p.q)).sub
    ((harg w.w).const_smul (c := 2 / Real.sqrt p.q))).sub
    ((harg (refForce I)).const_smul (c := p.ρ / Real.sqrt p.q))
  refine (InnerProductSpace.harmonicAt_congr_nhds ?_).1 h
  refine Filter.Eventually.of_forall fun y => ?_
  have e1 : ∑ i : w.Idx, w.ρ i / Real.sqrt p.q * (1 - y * cis (-w.v i)).arg =
      p.ρ / Real.sqrt p.q * (1 - y * cis (-refForce I)).arg := by
    exact Fin.sum_univ_one (fun i => w.ρ i / Real.sqrt p.q * (1 - y * cis (-w.v i)).arg)
  simp only [CircleWord.harmonic, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, e1]

theorem collar_ref_eq (p : PairParameters) (I : AnnularCut) (C : ℝ) (z : ℂ) :
    (refWord p I).harmonic p.q C z =
      C - ((refRay I).w I.time + p.ρ * refForce I / 2) / Real.sqrt p.q -
        2 / Real.sqrt p.q * (1 - z * cis (-(refRay I).w I.time)).arg -
        p.ρ / Real.sqrt p.q * (1 - z * cis (-refForce I)).arg := by
  have h1 : ∑ i : (refWord p I).Idx, (refWord p I).ρ i * (refWord p I).v i = p.ρ * refForce I :=
    Fin.sum_univ_one _
  have h2 : ∑ i : (refWord p I).Idx, (refWord p I).ρ i / Real.sqrt p.q *
      (1 - z * cis (-(refWord p I).v i)).arg =
      p.ρ / Real.sqrt p.q * (1 - z * cis (-refForce I)).arg := Fin.sum_univ_one _
  unfold CircleWord.harmonic
  rw [h1, h2]
  rfl

theorem collar_arg_one_sub_cis {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 2 * π) :
    (1 - cis θ).arg = (θ - π) / 2 := by
  have hs : 0 < Real.sin (θ / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have e : 1 - cis θ = (2 * Real.sin (θ / 2) : ℝ) *
      (Complex.cos (((θ - π) / 2 : ℝ) : ℂ) + Complex.sin (((θ - π) / 2 : ℝ) : ℂ) * Complex.I) := by
    have hc : Real.cos ((θ - π) / 2) = Real.sin (θ / 2) := by
      rw [show (θ - π) / 2 = θ / 2 - π / 2 by ring, Real.cos_sub_pi_div_two]
    have hsn : Real.sin ((θ - π) / 2) = -Real.cos (θ / 2) := by
      rw [show (θ - π) / 2 = θ / 2 - π / 2 by ring, Real.sin_sub_pi_div_two]
    have h2 : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
      have h := Real.cos_two_mul' (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring, Real.cos_sq'] at h
      linarith
    have h3 : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
      have h := Real.sin_two_mul (θ / 2)
      rwa [show 2 * (θ / 2) = θ by ring] at h
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, hc, hsn]
    unfold cis
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, h2, h3]
    push_cast
    ring
  rw [e, Complex.arg_mul_cos_add_sin_mul_I (by linarith)]
  exact ⟨by linarith, by linarith⟩

/-- The reference mean at the point of the circle which the strip point `y·i` goes to. -/
theorem collar_edge_value (p : PairParameters) (I : AnnularCut) (hp : p.good) {β : ℝ}
    (h1 : (refRay I).w I.time - 2 * π < β) (h2 : β < (refRay I).w I.time)
    (hf : refForce I - (refRay I).w I.time ∈ Ioo (-(2 * π)) 0) (hβ : β ≠ refForce I) :
    (refWord p I).harmonic p.q (π * chi p.q / 2 - p.ρ * lam p.q / 2) (cis β) =
      π * chi p.q / 2 - AnnularCut.γ p * β +
        (if refForce I < β then -lam p.q else lam p.q - p.r) := by
  set a := (refRay I).w I.time with ha
  set v := refForce I with hv
  have hq : 0 < Real.sqrt p.q := Real.sqrt_pos.2 hp.1.1
  have hcis (x c : ℝ) : cis x * cis (-c) = cis (x - c) := by
    unfold cis; rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hturn (x : ℝ) : cis (x + 2 * π) = cis x := by
    unfold cis
    rw [show (((x + 2 * π : ℝ)) : ℂ) * Complex.I = (x : ℂ) * Complex.I + 2 * π * Complex.I by
      push_cast; ring, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have hA : (1 - cis β * cis (-a)).arg = (β - a + π) / 2 := by
    rw [hcis, ← hturn (β - a), collar_arg_one_sub_cis (by linarith) (by linarith)]
    ring
  have hγ : AnnularCut.γ p = (p.ρ + 2) / (2 * Real.sqrt p.q) := by
    unfold AnnularCut.γ fullTurn PairParameters.ρ PairParameters.left PairParameters.right lam InteractingSLE.sleLambda
    field_simp
    ring
  have hr : p.r = lam p.q * (p.ρ + 2) := by
    have h : lam p.q ≠ 0 := by
      unfold lam InteractingSLE.sleLambda; exact (div_pos Real.pi_pos hq).ne'
    unfold PairParameters.ρ PairParameters.left PairParameters.right
    field_simp
    ring
  rw [collar_ref_eq, ← ha, ← hv, hA, hcis]
  split_ifs with h
  · have hB : (1 - cis (β - v)).arg = (β - v - π) / 2 := by
      rw [collar_arg_one_sub_cis (by linarith) (by linarith [hf.1])]
    rw [hB, hγ]
    unfold lam InteractingSLE.sleLambda
    field_simp
    ring
  · have h' : β < v := lt_of_le_of_ne (not_lt.1 h) hβ
    have hB : (1 - cis (β - v)).arg = (β - v + π) / 2 := by
      rw [← hturn (β - v), collar_arg_one_sub_cis (by linarith [hf.2]) (by linarith)]
      ring
    rw [hB, hγ, hr]
    unfold lam InteractingSLE.sleLambda
    field_simp
    ring

/-- A periodic function of the strip which tends to zero at the left edge does so uniformly. -/
theorem collar_uniform {m : ℝ} (hm : 0 < m) {u : ℂ → ℝ}
    (hper : ∀ (j : ℤ) (w : ℂ), w ∈ strip m → u (w + (j * (2 * π) : ℝ) * Complex.I) = u w)
    (hlim : ∀ y : ℝ, Tendsto u (𝓝[strip m] ((y : ℂ) * Complex.I)) (𝓝 0)) :
    ∀ ε > 0, ∃ δ > 0, ∀ w ∈ strip m, w.re < δ → |u w| < ε := by
  intro ε hε
  by_contra h
  push Not at h
  have h' : ∀ n : ℕ, ∃ w ∈ strip m, w.im ∈ Icc 0 (2 * π) ∧ w.re < 1 / (n + 1) ∧ ε ≤ |u w| := by
    intro n
    obtain ⟨w, hw, hwr, hwu⟩ := h (1 / (n + 1)) (by positivity)
    set j : ℤ := -⌊w.im / (2 * π)⌋ with hj
    have hre : (w + (j * (2 * π) : ℝ) * Complex.I).re = w.re := by simp
    have him : (w + (j * (2 * π) : ℝ) * Complex.I).im = w.im - ⌊w.im / (2 * π)⌋ * (2 * π) := by
      simp [hj]; ring
    refine ⟨w + (j * (2 * π) : ℝ) * Complex.I, ?_, ?_, hre ▸ hwr, (hper j w hw).symm ▸ hwu⟩
    · show (w + (j * (2 * π) : ℝ) * Complex.I).re ∈ Ioo 0 m
      rw [hre]; exact hw
    · have h1 := Int.floor_le (w.im / (2 * π))
      have h2 := Int.lt_floor_add_one (w.im / (2 * π))
      rw [le_div_iff₀ Real.two_pi_pos] at h1
      rw [div_lt_iff₀ Real.two_pi_pos] at h2
      rw [him]
      exact ⟨by linarith, by linarith⟩
  choose w hws hwi hwr hwu using h'
  have hK : IsCompact ((Icc 0 m) ×ℂ (Icc 0 (2 * π))) := isCompact_Icc.reProdIm isCompact_Icc
  have hmem : ∀ n, w n ∈ (Icc 0 m) ×ℂ (Icc 0 (2 * π)) := fun n =>
    ⟨Ioo_subset_Icc_self (hws n), hwi n⟩
  obtain ⟨a, -, φ, hφ, ha⟩ := hK.tendsto_subseq hmem
  have hare : a.re = 0 := by
    have h1 : Tendsto (fun n => (w (φ n)).re) atTop (𝓝 a.re) :=
      (Complex.continuous_re.tendsto a).comp ha
    have h2 : Tendsto (fun n => (w (φ n)).re) atTop (𝓝 0) := by
      refine squeeze_zero (fun n => (hws (φ n)).1.le) (fun n => (hwr (φ n)).le) ?_
      exact (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop
    exact tendsto_nhds_unique h1 h2
  have haI : a = (a.im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [hare]
  have h1 : Tendsto (fun n => w (φ n)) atTop (𝓝[strip m] ((a.im : ℂ) * Complex.I)) :=
    tendsto_nhdsWithin_iff.2 ⟨haI ▸ ha, Eventually.of_forall fun n => hws (φ n)⟩
  have h2 := ((hlim a.im).comp h1).abs
  rw [abs_zero] at h2
  have h3 := ge_of_tendsto' h2 fun n => hwu (φ n)
  linarith

/-- Zero horizontal limits at all but countably many heights give a two dimensional limit at every height. -/
theorem collar_zero {m : ℝ} (hm : 0 < m) {u : ℂ → ℝ}
    (hu : InnerProductSpace.HarmonicOnNhd u (strip m)) {y0 r M : ℝ} (hr : 0 < r) (hrm : r ≤ m)
    (hM : ∀ w ∈ strip m, ‖w - (y0 : ℂ) * Complex.I‖ < r → |u w| ≤ M) {E : Set ℝ} (hE : E.Countable)
    (hlim : ∀ y ∉ E, Tendsto (fun x : ℝ => u (x + y * Complex.I)) (𝓝[>] 0) (𝓝 0)) :
    Tendsto u (𝓝[strip m] ((y0 : ℂ) * Complex.I)) (𝓝 0) := by
  set a : ℂ := (y0 : ℂ) * Complex.I with ha
  set v : ℂ → ℝ := fun w => u (a + w) with hv
  have hmem (w : ℂ) (h0 : 0 < w.re) (hw : ‖w‖ < r) : a + w ∈ strip m := by
    have h1 : (a + w).re = w.re := by simp [ha]
    show (a + w).re ∈ Ioo 0 m
    rw [h1]
    exact ⟨h0, (Complex.re_le_norm w).trans_lt (hw.trans_le hrm)⟩
  have hvh : InnerProductSpace.HarmonicOnNhd v {w | 0 < w.re ∧ ‖w‖ < r} := fun w hw => by
    have hsopen : IsOpen (strip m) :=
      (isOpen_Ioo (a := (0 : ℝ)) (b := m)).preimage Complex.continuous_re
    exact harmonicAt_comp_of_analyticAt hsopen hu (analyticAt_const.add analyticAt_id)
      (hmem w hw.1 hw.2)
  have hvM : ∀ w : ℂ, 0 < w.re → ‖w‖ < r → |v w| ≤ M := fun w h0 hw =>
    hM _ (hmem w h0 hw) (by rwa [add_sub_cancel_left])
  have hE' : ((fun y => y + y0) ⁻¹' E).Countable := hE.preimage (add_left_injective y0)
  have h := tendsto_zero_of_horizontal hr hvh hvM hE' fun y hy _ => by
    refine (hlim (y + y0) hy).congr fun x => ?_
    show u _ = u (a + (x + y * Complex.I))
    congr 1
    rw [ha]; push_cast; ring
  have hsub : Tendsto (fun w => w - a) (𝓝[strip m] a) (𝓝[{w | 0 < w.re}] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h1 : Tendsto (fun w : ℂ => w - a) (𝓝 a) (𝓝 (a - a)) :=
        (continuous_id.sub continuous_const).tendsto a
      rw [sub_self] at h1
      exact h1.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with w hw
      have h1 : (w - a).re = w.re := by simp [ha]
      show 0 < (w - a).re
      rw [h1]; exact hw.1
  refine (h.comp hsub).congr fun w => ?_
  show u (a + (w - a)) = u w
  rw [add_sub_cancel]

/-- E4: on a collar of the inner edge the annular field is absolutely continuous with respect to the disk field of
the reference (Markov property and Cameron-Martin; the two means agree on the inner edge). -/
theorem collar_equivalent (p : PairParameters) (I : AnnularCut) (hp : p.good) (hI : I.marked)
    (hs : I.separated) (ht : TipRead I) (x' : ℝ) (hx : x' ∈ Ioo 0 I.modulus) :
    IsProbabilityMeasure (I.gaussian p) ∧ collar I x' ≤ I.window ∧
      (I.gaussian p).map (restrictField (collar I x')) ≪ (refLaw p I).map (toCollar p I x') := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  have he : (refRay I).generated ∧ I.stub = (refRay I).prefixTo I.time ∧ ReadsTip I (refRay I) :=
    Classical.epsilon_spec ht
  obtain ⟨hf, hF, -, -, hreg, hO, -, hpole, -⟩ := cut_data hI he.1 he.2.1
  have hV : pole ∉ I.outer.region ∩ (refRay I).domain I.time := fun h => hpole h.1
  obtain ⟨hLd, hLpt, hLV, hLinj, hLim⟩ := logMap_props hF hV
  set L := logMap I.modulus I.map with hL
  have hsopen : IsOpen (strip I.modulus) :=
    (isOpen_Ioo (a := (0 : ℝ)) (b := I.modulus)).preimage Complex.continuous_re
  have hspre : IsPreconnected (strip I.modulus) :=
    ((convex_Ioo (0 : ℝ) I.modulus).linear_preimage Complex.reLm).isPreconnected
  have hmemj (j : ℤ) (w : ℂ) (hw : w ∈ strip I.modulus) :
      w + (j * (2 * π) : ℝ) * Complex.I ∈ strip I.modulus := by
    simpa [strip] using hw
  have hlog (w : ℂ) (hw : w ∈ strip I.modulus) : I.logPoint w = pt (L w) := by
    rw [hLpt w hw]; rfl
  -- open sets of the strip have open images
  have hopen : ∀ s ⊆ strip I.modulus, IsOpen s → IsOpen (L '' s) := by
    have han : AnalyticOnNhd ℂ L (strip I.modulus) := hLd.analyticOnNhd hsopen
    rcases han.is_constant_or_isOpen hspre with ⟨c, hc⟩ | h
    · exfalso
      have hw1 : ((I.modulus / 2 : ℝ) : ℂ) ∈ strip I.modulus := by
        show (((I.modulus / 2 : ℝ) : ℂ)).re ∈ Ioo 0 I.modulus
        rw [Complex.ofReal_re]; exact ⟨by linarith, by linarith⟩
      have hw2 : ((I.modulus / 4 : ℝ) : ℂ) ∈ strip I.modulus := by
        show (((I.modulus / 4 : ℝ) : ℂ)).re ∈ Ioo 0 I.modulus
        rw [Complex.ofReal_re]; exact ⟨by linarith, by linarith⟩
      obtain ⟨j, hj⟩ := hLinj _ hw1 _ hw2 ((hc _ hw1).trans (hc _ hw2).symm)
      have h := congrArg Complex.re hj
      simp at h
      linarith
    · exact h
  -- the window is the image of the strip
  have hpts : points I.window = L '' strip I.modulus := by
    show interior (pt ⁻¹' I.region) = _
    rw [hLim, hreg]
    exact ((hO.inter hf.1.1.2.1.1).preimage OnePoint.continuous_coe).interior_eq
  have hcol : points (collar I x') = L '' {w | w.re ∈ Ioo 0 x'} := by
    have hsub : {w : ℂ | w.re ∈ Ioo 0 x'} ⊆ strip I.modulus := fun w hw => ⟨hw.1, hw.2.trans hx.2⟩
    have e : pt ⁻¹' (I.logPoint '' {w : ℂ | w.re ∈ Ioo 0 x'}) = L '' {w | w.re ∈ Ioo 0 x'} := by
      ext z
      constructor
      · rintro ⟨w, hw, hwz⟩
        refine ⟨w, hw, OnePoint.coe_injective ?_⟩
        show pt (L w) = pt z
        rw [← hlog w (hsub hw), hwz]
      · rintro ⟨w, hw, rfl⟩
        exact ⟨w, hw, hlog w (hsub hw)⟩
    show interior (pt ⁻¹' (I.logPoint '' {w : ℂ | w.re ∈ Ioo 0 x'})) = _
    rw [e]
    exact (hopen _ hsub ((isOpen_Ioo (a := (0 : ℝ)) (b := x')).preimage
      Complex.continuous_re)).interior_eq
  have hVA : collar I x' ≤ I.window := by
    show points (collar I x') ⊆ points I.window
    rw [hcol, hpts]
    exact image_mono fun w hw => ⟨hw.1, hw.2.trans hx.2⟩
  -- the reference chart on the window
  obtain ⟨hr1, hr2, -, hr3, hr4, hr5, hr6, -, -⟩ := ref_read I hI ht
  have hstrip : I.openStrip = strip I.modulus := rfl
  rw [hstrip] at hr1 hr2 hr3 hr4 hr5 hr6
  obtain ⟨α, -, hαa, hαp, hαd, hFα, hFt, ⟨hac, -, hah, hap, haα⟩, hbl, hbh, hbp, hbπ⟩ := ref_data hI ht
  obtain ⟨⟨hζd, -, -⟩, hζp, hζh, hτl, -, hτh, hτp⟩ := cut_lift hI
  -- the stub map is periodic
  have hSj (j : ℤ) (w : ℂ) (hw : w ∈ strip I.modulus) :
      stubMap I (w + (j * (2 * π) : ℝ) * Complex.I) = stubMap I w := by
    have e : I.logPoint (w + (j * (2 * π) : ℝ) * Complex.I) = I.logPoint w := by
      unfold AnnularCut.logPoint
      have e1 : w + (j * (2 * π) : ℝ) * Complex.I - (I.modulus : ℂ) =
          (w - I.modulus) + j * (2 * π * Complex.I) := by push_cast; ring
      rw [e1, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    show value ((refRay I).j I.time (I.logPoint _)) = value ((refRay I).j I.time (I.logPoint _))
    rw [e]
  -- the point of the strip over a point of the window
  have hsp : ∀ w ∈ strip I.modulus, ∃ j : ℤ,
      stripPoint I (L w) = w + (j * (2 * π) : ℝ) * Complex.I := by
    intro w hw
    have hex : ∃ w' : ℂ, w'.re ∈ Ioo 0 I.modulus ∧ w'.im ∈ Ico 0 fullTurn ∧
        I.logPoint w' = pt (L w) := by
      set j : ℤ := -⌊w.im / (2 * π)⌋ with hj
      refine ⟨w + (j * (2 * π) : ℝ) * Complex.I, hmemj j _ hw, ?_, ?_⟩
      · have h1 := Int.floor_le (w.im / (2 * π))
        have h2 := Int.lt_floor_add_one (w.im / (2 * π))
        rw [le_div_iff₀ Real.two_pi_pos] at h1
        rw [div_lt_iff₀ Real.two_pi_pos] at h2
        have e1 : (w + (j * (2 * π) : ℝ) * Complex.I).im =
            w.im - ⌊w.im / (2 * π)⌋ * (2 * π) := by
          simp [hj]; ring
        rw [e1]
        refine ⟨by linarith, ?_⟩
        show _ < 2 * π
        linarith
      · rw [← hlog w hw]
        unfold AnnularCut.logPoint
        have e1 : w + (j * (2 * π) : ℝ) * Complex.I - (I.modulus : ℂ) =
            (w - I.modulus) + j * (2 * π * Complex.I) := by push_cast; ring
        rw [e1, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    have h : (stripPoint I (L w)).re ∈ Ioo 0 I.modulus ∧ (stripPoint I (L w)).im ∈ Ico 0 fullTurn ∧
        I.logPoint (stripPoint I (L w)) = pt (L w) := Classical.epsilon_spec hex
    have h' : pt (L w) = pt (L (stripPoint I (L w))) := by
      rw [← hlog _ h.1]; exact h.2.2.symm
    exact hLinj w hw _ h.1 (OnePoint.coe_injective h')
  have hdp : ∀ w ∈ strip I.modulus, diskPoint I (L w) = stubMap I w := by
    intro w hw
    obtain ⟨j, hj⟩ := hsp w hw
    show stubMap I (stripPoint I (L w)) = stubMap I w
    rw [hj, hSj j w hw]
  have himg : diskPoint I '' points I.window = stubMap I '' strip I.modulus := by
    rw [hpts, image_image]
    exact image_congr hdp
  -- local inverses of the maps of the strip
  have hinv : ∀ (g : ℂ → ℂ), DifferentiableOn ℂ g (strip I.modulus) →
      (∀ w ∈ strip I.modulus, ∀ w' ∈ strip I.modulus, g w = g w' →
        ∃ j : ℤ, w' = w + (j * (2 * π) : ℝ) * Complex.I) →
      ∀ w0 ∈ strip I.modulus, ∃ σ : ℂ → ℂ, AnalyticAt ℂ σ (g w0) ∧ σ (g w0) = w0 ∧
        ∀ᶠ z in 𝓝 (g w0), σ z ∈ strip I.modulus ∧ g (σ z) = z := by
    intro g hg hginj w0 hw0
    set B : Set ℂ := strip I.modulus ∩ Metric.ball w0 π with hB
    have hBo : IsOpen B := hsopen.inter Metric.isOpen_ball
    have hw0B : w0 ∈ B := ⟨hw0, Metric.mem_ball_self Real.pi_pos⟩
    have hgd : DifferentiableOn ℂ g B := hg.mono inter_subset_left
    have hgi : InjOn g B := by
      intro a ha b hb hab
      obtain ⟨j, hj⟩ := hginj a ha.1 b hb.1 hab
      have hd : dist b a < 2 * π := by
        have h1 := Metric.mem_ball.1 ha.2
        have h2 := Metric.mem_ball'.1 hb.2
        have h3 := dist_triangle b w0 a
        rw [dist_comm w0 b] at h2
        rw [dist_comm a w0] at h1
        linarith
      have hd' : |(j : ℝ)| * (2 * π) < 2 * π := by
        have e1 : dist b a = |(j : ℝ)| * (2 * π) := by
          rw [hj, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one,
            Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos Real.two_pi_pos]
        rwa [e1] at hd
      have hj1 : |(j : ℝ)| < 1 := by
        have := Real.two_pi_pos
        nlinarith
      have hj0 : j = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hj1)
      rw [hj, hj0]; simp
    set σ := Function.invFunOn g B with hσ
    have hσg : ∀ w ∈ B, σ (g w) = w := fun w hw => hgi.leftInvOn_invFunOn hw
    have hgσ : ∀ y ∈ g '' B, σ y ∈ B ∧ g (σ y) = y := fun y hy =>
      ⟨Function.invFunOn_mem hy, Function.invFunOn_eq hy⟩
    have himo : IsOpen (g '' B) :=
      (IGBlueprint.Lib.N4_1.imgWin ⟨B, hBo⟩ g hgd hgi).isOpen
    have hσd : DifferentiableOn ℂ σ (g '' B) := fun y hy =>
      (SmallGammaGeodesics.CC.hasDerivAt_leftInv hBo hgd hgi hσg hy).differentiableAt
        |>.differentiableWithinAt
    have hz : g w0 ∈ g '' B := ⟨w0, hw0B, rfl⟩
    refine ⟨σ, hσd.analyticAt (himo.mem_nhds hz), hσg w0 hw0B, ?_⟩
    filter_upwards [himo.mem_nhds hz] with y hy
    exact ⟨(hgσ y hy).1.1, (hgσ y hy).2⟩
  -- the reference chart is conformal
  have hlper (j : ℤ) (w : ℂ) (hw : w ∈ strip I.modulus) :
      L (w + (j * (2 * π) : ℝ) * Complex.I) = L w := by
    have e : I.logPoint (w + (j * (2 * π) : ℝ) * Complex.I) = I.logPoint w := by
      unfold AnnularCut.logPoint
      have e1 : w + (j * (2 * π) : ℝ) * Complex.I - (I.modulus : ℂ) =
          (w - I.modulus) + j * (2 * π * Complex.I) := by push_cast; ring
      rw [e1, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    refine OnePoint.coe_injective ?_
    show pt (L _) = pt (L w)
    rw [← hlog _ (hmemj j w hw), ← hlog w hw, e]
  have hfd : DifferentiableOn ℂ (diskPoint I) (points I.window) := by
    intro z hz
    rw [hpts] at hz
    obtain ⟨w0, hw0, rfl⟩ := hz
    obtain ⟨σ, hσa, hσ0, hσ⟩ := hinv L hLd hLinj w0 hw0
    have h : DifferentiableAt ℂ (fun z => stubMap I (σ z)) (L w0) := by
      have h0 : DifferentiableAt ℂ (stubMap I) (σ (L w0)) := by
        rw [hσ0]
        exact hr1.differentiableAt (hsopen.mem_nhds hw0)
      exact h0.comp (L w0) hσa.differentiableAt
    refine (h.congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [hσ] with z hz
    rw [← hdp _ hz.1, hz.2]
  have hfi : InjOn (diskPoint I) (points I.window) := by
    intro a ha b hb h
    rw [hpts] at ha hb
    obtain ⟨w, hw, rfl⟩ := ha
    obtain ⟨w', hw', rfl⟩ := hb
    rw [hdp w hw, hdp w' hw'] at h
    obtain ⟨j, hj⟩ := hr3 w hw w' hw' h
    rw [hj, hlper j w hw]
  have hfD : MapsTo (diskPoint I) (points I.window) (Metric.ball 0 1) := by
    intro z hz
    rw [hpts] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    rw [hdp w hw, mem_ball_zero_iff]
    exact hr2 w hw
  have himgV : diskPoint I '' points (collar I x') = stubMap I '' {w | w.re ∈ Ioo 0 x'} := by
    rw [hcol, image_image]
    exact image_congr fun w hw => hdp w ⟨hw.1, hw.2.trans hx.2⟩
  have hne : (points (collar I x')).Nonempty := by
    rw [hcol]
    refine Set.Nonempty.image _ ⟨((x' / 2 : ℝ) : ℂ), ?_⟩
    show (((x' / 2 : ℝ) : ℂ)).re ∈ Ioo 0 x'
    rw [Complex.ofReal_re]; exact ⟨by linarith [hx.1], by linarith [hx.1]⟩
  have hclO : closure (diskPoint I '' points (collar I x')) ∩ Metric.ball 0 1 ⊆
      diskPoint I '' points I.window := by
    rintro ζ ⟨hζ, hζ1⟩
    rw [himg]
    rw [himgV, mem_closure_iff_seq_limit] at hζ
    obtain ⟨z, hz, hzl⟩ := hζ
    have h' : ∀ n, ∃ w : ℂ, w.re ∈ Ioo 0 x' ∧ w.im ∈ Icc 0 (2 * π) ∧ stubMap I w = z n := by
      intro n
      obtain ⟨w, hw, hwz⟩ := hz n
      set j : ℤ := -⌊w.im / (2 * π)⌋ with hj
      have hre : (w + (j * (2 * π) : ℝ) * Complex.I).re = w.re := by simp
      have him : (w + (j * (2 * π) : ℝ) * Complex.I).im = w.im - ⌊w.im / (2 * π)⌋ * (2 * π) := by
        simp [hj]; ring
      refine ⟨w + (j * (2 * π) : ℝ) * Complex.I, ?_, ?_,
        (hSj j w ⟨hw.1, hw.2.trans hx.2⟩).trans hwz⟩
      · rw [hre]; exact hw
      · have h1 := Int.floor_le (w.im / (2 * π))
        have h2 := Int.lt_floor_add_one (w.im / (2 * π))
        rw [le_div_iff₀ Real.two_pi_pos] at h1
        rw [div_lt_iff₀ Real.two_pi_pos] at h2
        rw [him]
        exact ⟨by linarith, by linarith⟩
    choose w hwr hwi hwz using h'
    have hK : IsCompact ((Icc 0 x') ×ℂ (Icc 0 (2 * π))) := isCompact_Icc.reProdIm isCompact_Icc
    have hmem : ∀ n, w n ∈ (Icc 0 x') ×ℂ (Icc 0 (2 * π)) := fun n =>
      ⟨Ioo_subset_Icc_self (hwr n), hwi n⟩
    obtain ⟨a, ha, φ, hφ, hlim⟩ := hK.tendsto_subseq hmem
    have hzφ : Tendsto (fun n => stubMap I (w (φ n))) atTop (𝓝 ζ) := by
      simp only [hwz]
      exact hzl.comp hφ.tendsto_atTop
    have hws : ∀ n, w (φ n) ∈ strip I.modulus := fun n => ⟨(hwr _).1, (hwr _).2.trans hx.2⟩
    rcases ha.1.1.eq_or_lt with h0 | h0
    · exfalso
      have haI : a = (a.im : ℂ) * Complex.I := by
        apply Complex.ext <;> simp [← h0]
      have h1 : Tendsto (fun n => w (φ n)) atTop (𝓝[strip I.modulus] ((a.im : ℂ) * Complex.I)) :=
        tendsto_nhdsWithin_iff.2 ⟨haI ▸ hlim, Eventually.of_forall hws⟩
      have h2 : ‖ζ‖ = 1 := tendsto_nhds_unique hzφ.norm ((hr6 a.im).comp h1)
      have h3 : ‖ζ‖ < 1 := mem_ball_zero_iff.1 hζ1
      linarith
    · have has : a ∈ strip I.modulus := ⟨h0, ha.1.2.trans_lt hx.2⟩
      refine ⟨a, has, ?_⟩
      exact tendsto_nhds_unique
        ((hr1.continuousOn.continuousAt (hsopen.mem_nhds has)).tendsto.comp hlim) hzφ
  obtain ⟨r0, hr0, hann⟩ := hr4
  have hann' : ∀ z : ℂ, r0 < ‖z‖ → ‖z‖ < 1 → z ∈ diskPoint I '' points I.window := by
    intro z h1 h2
    rw [himg]
    exact hann z h1 h2
  -- the two means
  set M := (refWord p I).harmonic p.q (π * chi p.q / 2 - p.ρ * lam p.q / 2) with hMdef
  have hMh : InnerProductSpace.HarmonicOnNhd M (Metric.ball 0 1) := collar_ref_harmonic p I
  have hMc : ContinuousOn M (Metric.ball 0 1) := fun z hz =>
    (hMh z hz).1.continuousAt.continuousWithinAt
  have hMl : LocallyIntegrableOn M (points dWin) := by
    rw [IGBlueprint.Lib.N21_1Pair.points_diskWin]
    exact hMc.locallyIntegrableOn Metric.isOpen_ball.measurableSet
  have hu := (AnnularCut.harmonicCylinder_iff p I _).1 (AnnularCut.regularMean_spec p hI)
  have hs' : (refWord p I).strength p.q = chi p.q + AnnularCut.γ p := by
    have htot : (refWord p I).total = p.ρ := by
      change ∑ _i : Fin 1, p.ρ = p.ρ
      exact Fin.sum_univ_one _
    have hq : 0 < Real.sqrt p.q := Real.sqrt_pos.2 hp.1.1
    unfold CircleWord.strength AnnularCut.γ fullTurn
    rw [htot]
    congr 1
    unfold PairParameters.ρ PairParameters.left PairParameters.right lam InteractingSLE.sleLambda
    field_simp
    ring
  set u0 : ℂ → ℝ := fun w => I.regularMean p w - AnnularCut.γ p * w.im -
    (refWord p I).strength p.q * refArg I w + chi p.q * refTurn I w with hu0
  have hu0p : ∀ (j : ℤ) (w : ℂ), w ∈ strip I.modulus →
      u0 (w + (j * (2 * π) : ℝ) * Complex.I) = u0 w := by
    refine collar_periodic fun w hw => ?_
    have h1 : I.regularMean p (w + (2 * π : ℝ) * Complex.I) = I.regularMean p w := hu.2.1 w hw
    simp only [hu0]
    rw [h1, hap w hw, hbp w hw, hs']
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one,
      Complex.ofReal_im, Complex.I_re, mul_zero, add_zero]
    ring
  set u : ℂ → ℝ := fun w => u0 w - M (stubMap I w) with hudef
  have hup : ∀ (j : ℤ) (w : ℂ), w ∈ strip I.modulus →
      u (w + (j * (2 * π) : ℝ) * Complex.I) = u w := fun j w hw => by
    simp only [hudef]
    rw [hu0p j w hw, hSj j w hw]
  have huh : InnerProductSpace.HarmonicOnNhd u (strip I.modulus) := by
    intro w hw
    have h1 : InnerProductSpace.HarmonicAt (I.regularMean p) w := hu.1 w hw
    have h2 : InnerProductSpace.HarmonicAt (fun w : ℂ => w.im) w :=
      (analyticAt_id (𝕜 := ℂ) (z := w)).harmonicAt_im
    have h3 : InnerProductSpace.HarmonicAt (refArg I) w := hah w hw
    have h4 : InnerProductSpace.HarmonicAt (refTurn I) w := hbh w hw
    have h5 : InnerProductSpace.HarmonicAt (fun w => M (stubMap I w)) w :=
      harmonicAt_comp_of_analyticAt Metric.isOpen_ball hMh
        (hr1.analyticAt (hsopen.mem_nhds hw)) (mem_ball_zero_iff.2 (hr2 w hw))
    have h := (((h1.sub (h2.const_smul (c := AnnularCut.γ p))).sub
      (h3.const_smul (c := (refWord p I).strength p.q))).add
      (h4.const_smul (c := chi p.q))).sub h5
    refine (InnerProductSpace.harmonicAt_congr_nhds ?_).1 h
    refine Filter.Eventually.of_forall fun z => ?_
    simp only [hudef, hu0, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  set E : Set ℝ := range (fun j : ℤ => I.driver + fullTurn * j) ∪
    range (fun j : ℤ => I.force + fullTurn * j) with hE
  have hEc : E.Countable := (countable_range _).union (countable_range _)
  have hfm := (ref_force_mem hI ht).2 hs
  have hbank : ∀ y ∉ E, Tendsto u (𝓝[strip I.modulus] ((y : ℂ) * Complex.I)) (𝓝 0) := by
    intro y hy
    set n : ℤ := ⌊(y - I.driver) / (2 * π)⌋ with hn
    set t := y - n * (2 * π) with htd
    have hy' : ∀ j : ℤ, t ≠ I.driver + fullTurn * j ∧ t ≠ I.force + fullTurn * j := by
      intro j
      constructor
      · intro h
        refine hy (Or.inl ⟨j + n, ?_⟩)
        have e : fullTurn = 2 * π := rfl
        simp only [e] at h ⊢
        push_cast; linarith
      · intro h
        refine hy (Or.inr ⟨j + n, ?_⟩)
        have e : fullTurn = 2 * π := rfl
        simp only [e] at h ⊢
        push_cast; linarith
    have h1 := Int.floor_le ((y - I.driver) / (2 * π))
    have h2 := Int.lt_floor_add_one ((y - I.driver) / (2 * π))
    rw [← hn, le_div_iff₀ Real.two_pi_pos] at h1
    rw [← hn, div_lt_iff₀ Real.two_pi_pos] at h2
    have htl : I.driver < t := by
      refine lt_of_le_of_ne (by linarith) fun h => (hy' 0).1 ?_
      simp [← h]
    have htr : t < I.driver + 2 * π := by linarith
    have htf : t ≠ I.force := fun h => (hy' 0).2 (by simp [h])
    have hsep : I.force - I.driver ∈ Ioo 0 (2 * π) := hs
    have hfl : I.driver < I.force := by linarith [hsep.1]
    have hfr : I.force < I.driver + 2 * π := by linarith [hsep.2]
    have hβ1 : (refRay I).w I.time - 2 * π < α t := by
      rw [← hαd, ← hαp]; exact hαa htr
    have hβ2 : α t < (refRay I).w I.time := by
      rw [← hαd]; exact hαa htl
    have hβ3 : α t ≠ refForce I := by
      rw [hFα]; exact fun h => htf (hαa.injective h)
    have hval := collar_edge_value p I hp hβ1 hβ2 hfm hβ3
    rw [← hMdef] at hval
    have hMat : ContinuousAt M (cis (α t)) := by
      have hsl (c : ℝ) (h0 : α t - c ≠ 0) (hl : -(2 * π) < α t - c) (hr : α t - c < 2 * π) :
          ContinuousAt (fun z : ℂ => (1 - z * cis (-c)).arg) (cis (α t)) := by
        have e : cis (α t) * cis (-c) = cis (α t - c) := by
          unfold cis; rw [← Complex.exp_add]; congr 1; push_cast; ring
        have hmem : 1 - cis (α t) * cis (-c) ∈ Complex.slitPlane := by
          refine Or.inl ?_
          have hc : Real.cos (α t - c) ≠ 1 := fun h =>
            h0 ((Real.cos_eq_one_iff_of_lt_of_lt hl hr).1 h)
          have hre : (cis (α t - c)).re = Real.cos (α t - c) := Complex.exp_ofReal_mul_I_re _
          rw [e, Complex.sub_re, Complex.one_re, hre, sub_pos]
          exact lt_of_le_of_ne (Real.cos_le_one _) hc
        exact ContinuousAt.comp (g := Complex.arg) (Complex.continuousAt_arg hmem)
          (continuousAt_const.sub (continuousAt_id.mul continuousAt_const))
      have hA := hsl ((refRay I).w I.time) (sub_neg.2 hβ2).ne (by linarith)
        (by linarith [Real.two_pi_pos])
      have hB := hsl (refForce I) (sub_ne_zero.2 hβ3) (by linarith [hfm.2]) (by linarith [hfm.1])
      have e1 : M = fun z => (π * chi p.q / 2 - p.ρ * lam p.q / 2) -
          ((refRay I).w I.time + p.ρ * refForce I / 2) / Real.sqrt p.q -
          2 / Real.sqrt p.q * (1 - z * cis (-(refRay I).w I.time)).arg -
          p.ρ / Real.sqrt p.q * (1 - z * cis (-refForce I)).arg := by
        funext z
        rw [hMdef]
        exact collar_ref_eq p I _ z
      rw [e1]
      exact (continuousAt_const.sub (continuousAt_const.mul hA)).sub (continuousAt_const.mul hB)
    have hR := AnnularCut.regularMean_bank p hI t hy'
    have hR' : Tendsto (I.regularMean p) (𝓝[strip I.modulus] ((t : ℂ) * Complex.I))
        (𝓝 (AnnularCut.leftHeight p I t + AnnularCut.γ p * t)) := hR
    have him : Tendsto (fun w : ℂ => w.im) (𝓝[strip I.modulus] ((t : ℂ) * Complex.I)) (𝓝 t) := by
      have h := (Complex.continuous_im.tendsto ((t : ℂ) * Complex.I)).mono_left
        (nhdsWithin_le_nhds (s := strip I.modulus))
      simpa using h
    have hA := haα t
    have hB : Tendsto (refTurn I) (𝓝[strip I.modulus] ((t : ℂ) * Complex.I)) (𝓝 (π + α t)) :=
      ((hbπ t).add hA).congr fun w => sub_add_cancel _ _
    have hS := hMat.tendsto.comp (hFt t)
    have hsum := (((hR'.sub (him.const_mul (AnnularCut.γ p))).sub
      (hA.const_mul ((refWord p I).strength p.q))).add (hB.const_mul (chi p.q))).sub hS
    have hlh : AnnularCut.leftHeight p I t = -π * chi p.q / 2 +
        (if t < I.force then -lam p.q else lam p.q - p.r) := by
      have h0 : ⌊(t - I.driver) / fullTurn⌋ = 0 := by
        rw [Int.floor_eq_zero_iff]
        show (t - I.driver) / (2 * π) ∈ Ico (0 : ℝ) 1
        exact ⟨div_nonneg (by linarith) Real.two_pi_pos.le,
          (div_lt_one Real.two_pi_pos).2 (by linarith)⟩
      unfold AnnularCut.leftHeight
      simp only [h0, Int.cast_zero, mul_zero, sub_zero, zero_mul]
    have hiff : refForce I < α t ↔ t < I.force := by
      rw [hFα]; exact hαa.lt_iff_gt
    have hzero : AnnularCut.leftHeight p I t + AnnularCut.γ p * t - AnnularCut.γ p * t -
        (refWord p I).strength p.q * α t + chi p.q * (π + α t) - M (cis (α t)) = 0 := by
      rw [hval, hlh, hs']
      simp only [hiff]
      ring
    rw [hzero] at hsum
    have ht0 : Tendsto u (𝓝[strip I.modulus] ((t : ℂ) * Complex.I)) (𝓝 0) := hsum
    have hshift : Tendsto (fun w => w + ((-n : ℤ) * (2 * π) : ℝ) * Complex.I)
        (𝓝[strip I.modulus] ((y : ℂ) * Complex.I)) (𝓝[strip I.modulus] ((t : ℂ) * Complex.I)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have h : Tendsto (fun w : ℂ => w + (((-n : ℤ) * (2 * π) : ℝ) : ℂ) * Complex.I)
            (𝓝[strip I.modulus] ((y : ℂ) * Complex.I))
            (𝓝 ((y : ℂ) * Complex.I + (((-n : ℤ) * (2 * π) : ℝ) : ℂ) * Complex.I)) :=
          ((continuous_id.add (continuous_const
            (y := (((-n : ℤ) * (2 * π) : ℝ) : ℂ) * Complex.I))).tendsto
            ((y : ℂ) * Complex.I)).mono_left nhdsWithin_le_nhds
        have e : (y : ℂ) * Complex.I + ((-n : ℤ) * (2 * π) : ℝ) * Complex.I =
            (t : ℂ) * Complex.I := by
          rw [htd]; push_cast; ring
        rw [e] at h
        exact h
      · filter_upwards [self_mem_nhdsWithin] with w hw using hmemj _ w hw
    refine (ht0.comp hshift).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact hup _ w hw
  have hall : ∀ y : ℝ, Tendsto u (𝓝[strip I.modulus] ((y : ℂ) * Complex.I)) (𝓝 0) := by
    intro y0
    obtain ⟨C, hC⟩ := AnnularCut.regularMean_bounded p hI
    obtain ⟨d1, hd1, h1⟩ := Metric.tendsto_nhdsWithin_nhds.1 (haα y0) 1 one_pos
    obtain ⟨d2, hd2, h2⟩ := Metric.tendsto_nhdsWithin_nhds.1 (hbπ y0) 1 one_pos
    have hMb : ∀ z, |M z| ≤ |π * chi p.q / 2 - p.ρ * lam p.q / 2| +
        |((refRay I).w I.time + p.ρ * refForce I / 2) / Real.sqrt p.q| +
        |2 / Real.sqrt p.q| * π + |p.ρ / Real.sqrt p.q| * π := by
      intro z
      rw [hMdef, collar_ref_eq]
      refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans
        (add_le_add (abs_sub _ _) ?_)) ?_)
      · rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (Complex.abs_arg_le_pi _) (abs_nonneg _)
      · rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (Complex.abs_arg_le_pi _) (abs_nonneg _)
    set r := min (min d1 d2) (min 1 I.modulus) with hr
    have hr0' : 0 < r := lt_min (lt_min hd1 hd2) (lt_min one_pos hm)
    have hrm : r ≤ I.modulus := (min_le_right _ _).trans (min_le_right _ _)
    obtain ⟨B, hB⟩ : ∃ B, ∀ w ∈ strip I.modulus, ‖w - (y0 : ℂ) * Complex.I‖ < r → |u w| ≤ B := by
      refine ⟨C + |AnnularCut.γ p| * (|y0| + 1) +
        |(refWord p I).strength p.q| * (|α y0| + 1) + |chi p.q| * (|α y0| + 1 + (π + 1)) +
        (|π * chi p.q / 2 - p.ρ * lam p.q / 2| +
        |((refRay I).w I.time + p.ρ * refForce I / 2) / Real.sqrt p.q| +
        |2 / Real.sqrt p.q| * π + |p.ρ / Real.sqrt p.q| * π), fun w hw hwr => ?_⟩
      have hd : dist w ((y0 : ℂ) * Complex.I) < r := by rwa [dist_eq_norm]
      have e1 := h1 hw (hd.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
      have e2 := h2 hw (hd.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
      rw [Real.dist_eq] at e1 e2
      have hA : |refArg I w| ≤ |α y0| + 1 := by
        have h := abs_sub_abs_le_abs_sub (refArg I w) (α y0)
        linarith
      have hT : |refTurn I w| ≤ |α y0| + 1 + (π + 1) := by
        have h := abs_sub_abs_le_abs_sub (refTurn I w - refArg I w) π
        rw [abs_of_pos Real.pi_pos] at h
        have h' := abs_add_le (refTurn I w - refArg I w) (refArg I w)
        rw [sub_add_cancel] at h'
        linarith
      have hI' : |w.im| ≤ |y0| + 1 := by
        have h := (Complex.abs_im_le_norm (w - (y0 : ℂ) * Complex.I)).trans hwr.le
        have h' : (w - (y0 : ℂ) * Complex.I).im = w.im - y0 := by simp
        rw [h'] at h
        have h'' := abs_sub_abs_le_abs_sub w.im y0
        have : r ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
        linarith
      have hR : |I.regularMean p w| ≤ C := hC w hw
      simp only [hudef, hu0]
      refine (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
        ((abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add hR ?_)) ?_)) ?_))
        (hMb _))
      · rw [abs_mul]; exact mul_le_mul_of_nonneg_left hI' (abs_nonneg _)
      · rw [abs_mul]; exact mul_le_mul_of_nonneg_left hA (abs_nonneg _)
      · rw [abs_mul]; exact mul_le_mul_of_nonneg_left hT (abs_nonneg _)
    refine collar_zero hm huh hr0' hrm hB hEc fun y hy => ?_
    refine (hbank y hy).comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · have h : Tendsto (fun x : ℝ => (x : ℂ) + y * Complex.I) (𝓝 0)
          (𝓝 (((0 : ℝ) : ℂ) + y * Complex.I)) :=
        (Complex.continuous_ofReal.add continuous_const).tendsto 0
      rw [show ((0 : ℝ) : ℂ) + (y : ℂ) * Complex.I = y * Complex.I by simp] at h
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsGT hm] with x hx
      show ((x : ℂ) + y * Complex.I).re ∈ Ioo 0 I.modulus
      simpa using hx
  have huni := collar_uniform hm hup hall
  -- the mean in the disk
  set τ := Function.invFunOn (stubMap I) (strip I.modulus) with hτ
  set m : ℂ → ℝ := fun ζ => u0 (τ ζ) with hmdef
  have hmS : ∀ w ∈ strip I.modulus, m (stubMap I w) = u0 w := by
    intro w hw
    have hex : ∃ a ∈ strip I.modulus, stubMap I a = stubMap I w := ⟨w, hw, rfl⟩
    have h1 : τ (stubMap I w) ∈ strip I.modulus := Function.invFunOn_mem hex
    have h2 : stubMap I (τ (stubMap I w)) = stubMap I w := Function.invFunOn_eq hex
    obtain ⟨j, hj⟩ := hr3 w hw _ h1 h2.symm
    show u0 (τ (stubMap I w)) = u0 w
    rw [hj, hu0p j w hw]
  have hmM : ∀ w ∈ strip I.modulus, m (stubMap I w) - M (stubMap I w) = u w := fun w hw => by
    rw [hmS w hw]
  have hd : InnerProductSpace.HarmonicOnNhd (fun z => m z - M z) (diskPoint I '' points I.window) := by
    rw [himg]
    rintro ζ ⟨w0, hw0, rfl⟩
    obtain ⟨σ, hσa, hσ0, hσ⟩ := hinv (stubMap I) hr1 hr3 w0 hw0
    have h := harmonicAt_comp_of_analyticAt hsopen huh hσa (by rw [hσ0]; exact hw0)
    refine (InnerProductSpace.harmonicAt_congr_nhds ?_).1 h
    filter_upwards [hσ] with z hz
    show u (σ z) = m z - M z
    rw [← hmM _ hz.1, hz.2]
  have hd0 : ∀ ζ : ℂ, ‖ζ‖ = 1 → Tendsto (fun z => m z - M z) (𝓝[Metric.ball 0 1] ζ) (𝓝 0) := by
    intro ζ hζ
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨δ, hδ, h⟩ := huni ε hε
    obtain ⟨r, hr1', hr'⟩ := hr5 δ hδ
    have hn : ∀ᶠ z in 𝓝[Metric.ball 0 1] ζ, max r r0 < ‖z‖ :=
      (continuous_norm.tendsto ζ).mono_left nhdsWithin_le_nhds
        |>.eventually (lt_mem_nhds (show max r r0 < ‖ζ‖ by rw [hζ]; exact max_lt hr1' hr0))
    filter_upwards [hn, self_mem_nhdsWithin] with z hz hz1
    obtain ⟨w, hw, rfl⟩ := hann z ((le_max_right _ _).trans_lt hz) (mem_ball_zero_iff.1 hz1)
    rw [hmM w hw, Real.dist_eq, sub_zero]
    refine h w hw (not_le.1 fun hle => ?_)
    have h1 := hr' w hw hle
    have h2 := (le_max_left r r0).trans_lt hz
    linarith
  have hmc : ContinuousOn m (diskPoint I '' points I.window) := by
    have h1 : ContinuousOn (fun z => m z - M z) (diskPoint I '' points I.window) := fun z hz =>
      (hd z hz).1.continuousAt.continuousWithinAt
    have h2 : ContinuousOn M (diskPoint I '' points I.window) := hMc.mono hfD.image_subset
    exact (h1.add h2).congr fun z _ => (sub_add_cancel _ _).symm
  -- the shift
  set F : ℂ → ℝ := fun w => (refWord p I).strength p.q * refArg I w - chi p.q * refTurn I w +
    AnnularCut.γ p * (I.diskLift w).im + chi p.q * I.diskTurn w with hFdef
  have hFp : ∀ (j : ℤ) (w : ℂ), w ∈ strip I.modulus →
      F (w + (j * (2 * π) : ℝ) * Complex.I) = F w := by
    refine collar_periodic fun w hw => ?_
    simp only [hFdef, hap w hw, hbp w hw, hζp w hw, hτp w hw, Complex.add_im,
      Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
      Complex.I_re, mul_zero, add_zero, hs']
    ring
  have hgF : ∀ w ∈ strip I.modulus, diskShift p I (L w) = F w := by
    intro w hw
    obtain ⟨j, hj⟩ := hsp w hw
    show F (stripPoint I (L w)) = F w
    rw [hj, hFp j w hw]
  have hgc : ContinuousOn (diskShift p I) (points I.window) := by
    have hFc : ContinuousOn F (strip I.modulus) :=
      (((continuousOn_const.mul hac).sub (continuousOn_const.mul hbl.1)).add
        (continuousOn_const.mul (Complex.continuous_im.comp_continuousOn hζd.continuousOn))).add
        (continuousOn_const.mul hτl.1)
    intro z hz
    rw [hpts] at hz
    obtain ⟨w0, hw0, rfl⟩ := hz
    obtain ⟨σ, hσa, hσ0, hσ⟩ := hinv L hLd hLinj w0 hw0
    have h : ContinuousAt (fun z => F (σ z)) (L w0) := by
      refine ContinuousAt.comp (g := F) ?_ hσa.continuousAt
      rw [hσ0]
      exact hFc.continuousAt (hsopen.mem_nhds hw0)
    refine (h.congr ?_).continuousWithinAt
    filter_upwards [hσ] with z hz
    rw [← hgF _ hz.1, hz.2]
  have hmg : ∀ z ∈ points I.window, m (diskPoint I z) + diskShift p I z = I.physicalMean p z := by
    intro z hz
    rw [hpts] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    obtain ⟨j, hj⟩ := hsp w hw
    have hw1 := hmemj j w hw
    have e : I.physicalMean p (L w) = I.regularMean p (stripPoint I (L w)) +
        AnnularCut.γ p * ((I.diskLift (stripPoint I (L w))).im - (stripPoint I (L w)).im) +
        chi p.q * I.diskTurn (stripPoint I (L w)) := rfl
    rw [hdp w hw, hmS w hw, hgF w hw, e, hj, ← hu0p j w hw, ← hFp j w hw]
    simp only [hu0, hFdef]
    ring
  obtain ⟨hprob, hac'⟩ := IGBlueprint.Lib.N79_2.collar_ac (A := I.window) (V := collar I x')
    (f := diskPoint I) (g := diskShift p I) (m := m) (M := M) (mphys := I.physicalMean p)
    hVA hne hfd hfi hfD hclO hr0 hann' hMl (hMc.mono hfD.image_subset) hmc hgc hmg hd hd0
  exact ⟨hprob, hVA, hac'⟩

/-! ### w2: the Gaussian law of a marked cut is a probability -/

theorem cut_window_admissible {I : AnnularCut} (hI : I.marked) : LQGMetric.ZBAdmissible I.window := by
  obtain ⟨e, hg, hs⟩ := hI.2.2.2.2.2.2.2.1
  obtain ⟨-, -, -, -, hreg, -, -, hpole, hc, -, -⟩ := cut_data hI hg hs
  have hc' : Extended I.outer.diskChart (pt '' Metric.ball (0 : ℂ) 1) I.outer.region := hc
  obtain ⟨-, hpt, hφd, hφi⟩ := IGBlueprint.Lib.N79_2.plane_chart Metric.isOpen_ball hc' hpole
  set φ : ℂ → ℂ := localCoord I.outer.diskChart with hφ
  have ho := QuantumZipper.CA.isOpen_image_of_injOn' Metric.isOpen_ball hφd hφi
  have hsub : points I.window ⊆ φ '' Metric.ball (0 : ℂ) 1 := by
    intro z hz
    have h : pt z ∈ I.region := interior_subset (s := pt ⁻¹' I.region) hz
    rw [hreg] at h
    obtain ⟨x, ⟨b, hb, rfl⟩, hbz⟩ := hc'.1.2.2.1.surjOn h.1
    exact ⟨b, hb, OnePoint.coe_injective ((hpt b hb).trans hbz)⟩
  set g : ℂ → ℂ := Function.invFunOn φ (Metric.ball 0 1) with hgdef
  have hgd : DifferentiableOn ℂ g (points I.window) := by
    intro z hz
    obtain ⟨b, hb, rfl⟩ := hsub hz
    exact (QuantumZipper.CA.Koebe.hasDerivAt_invFunOn_of_injOn Metric.isOpen_ball hφd hφi
      hb).differentiableAt.differentiableWithinAt
  have hgi : InjOn g (points I.window) := by
    intro a ha b hb h
    obtain ⟨a', ha', rfl⟩ := hsub ha
    obtain ⟨b', hb', rfl⟩ := hsub hb
    have e1 : g (φ a') = a' := hφi.leftInvOn_invFunOn ha'
    have e2 : g (φ b') = b' := hφi.leftInvOn_invFunOn hb'
    rw [e1, e2] at h
    rw [h]
  have hgD : MapsTo g (points I.window) (Metric.ball 0 1) := fun z hz =>
    Function.invFunOn_mem (hsub hz)
  exact SupercriticalConformalCovariance.ZBConformal.zbAdmissible_of_conf
    (IGBlueprint.Lib.N4_1.bij_imgWin hgd hgi)
    (IGBlueprint.Lib.N79_2.zbAdmissible_of_subset_disk hgD.image_subset)

/-- `GaussianProb`: the Gaussian law of a marked cut is a probability. -/
theorem gaussian_prob (p : PairParameters) :
    ∀ I : AnnularCut, I.marked → IsProbabilityMeasure (I.gaussian p) := by
  intro I hI
  have h : ContinuousOn (I.physicalMean p) (points I.window) := fun z hz =>
    (physicalMean_harmonic p hI z hz).1.continuousAt.continuousWithinAt
  exact IGBlueprint.Lib.N25_2.isProbabilityMeasure_gffLaw (cut_window_admissible hI)
    (h.locallyIntegrableOn I.window.isOpen.measurableSet)
