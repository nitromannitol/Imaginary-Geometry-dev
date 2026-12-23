import IGBlueprint.Lib.N72_6FinMeaA
import IGBlueprint.Lib.N66_3FinMid
import IGBlueprint.Lib.N57_2FinFld

/-!
# Node 72.6, `MeanStep`: the values of the mean between the edges of the past

`circ_gen`: the mean of a circular word of any total at an arc of the circle without marks. `lim_cone`: with the strength of the word and the angle of the cover, and the
constant of the cone, the values between the edges are `± λ`, up to one integer multiple of `(K - 4) λ`. The angle of the cover is the driver at the tip, so no multiple
of the strength is left.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N72_6Fin.Mea
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N66_3Fin (Lm arg_one_cis arg_one_cis' arg_cont chi_eq chi_lam arc_lift arc_range cis_norm)

/-- **The mean of a circular word at an arc without marks**, for any total. -/
theorem circ_gen {K C θ : ℝ} (hK : 0 < K) (d : CircleWord) (s : Side) (hw : s.sign * (θ - d.w) ∈ Ioo 0 (2 * π)) (hv : ∀ i, d.v i ∈ Ioo θ (θ + 2 * π)) :
    Tendsto (d.harmonic K C) (𝓝 (cis θ)) (𝓝 (C - (2 + d.total) / (2 * Real.sqrt K) * θ + s.sign * lam K - lam K * d.total / 2)) := by
  have hs : 0 < Real.sqrt K := Real.sqrt_pos.2 hK
  have a1 : θ - d.w ∈ Ioo 0 (2 * π) ∨ θ - d.w ∈ Ioo (-(2 * π)) 0 := by
    cases s
    · right; have h : (-1 : ℝ) * (θ - d.w) ∈ Ioo 0 (2 * π) := hw
      exact ⟨by linarith [h.2], by linarith [h.1]⟩
    · left; have h : (1 : ℝ) * (θ - d.w) ∈ Ioo 0 (2 * π) := hw
      rwa [one_mul] at h
  have a2 : ∀ i, θ - d.v i ∈ Ioo (-(2 * π)) 0 := fun i => ⟨by linarith [(hv i).2], by linarith [(hv i).1]⟩
  have e : ∀ v, cis θ * cis (-v) = cis (θ - v) := fun v => by rw [← N21_2.cis_add, sub_eq_add_neg]
  have c1 : ContinuousAt (d.harmonic K C) (cis θ) := by
    unfold CircleWord.harmonic
    refine (continuousAt_const.sub (continuousAt_const.mul (arg_cont a1))).sub ?_
    exact tendsto_finsetSum _ fun i _ => (continuousAt_const.mul (arg_cont (Or.inr (a2 i))))
  have c2 : d.harmonic K C (cis θ) = C - (2 + d.total) / (2 * Real.sqrt K) * θ + s.sign * lam K - lam K * d.total / 2 := by
    unfold CircleWord.harmonic
    have h1 : (1 - cis θ * cis (-d.w)).arg = (θ - d.w) / 2 - s.sign * (π / 2) := by
      rw [e]
      cases s
      · have h : (-1 : ℝ) * (θ - d.w) ∈ Ioo 0 (2 * π) := hw
        rw [arg_one_cis' ⟨by linarith [h.2], by linarith [h.1]⟩]; show _ = _ - (-1) * _; ring
      · have h : (1 : ℝ) * (θ - d.w) ∈ Ioo 0 (2 * π) := hw
        rw [one_mul] at h
        rw [arg_one_cis h]; show _ = _ - 1 * _; ring
    have h2 : ∑ i, d.ρ i / Real.sqrt K * (1 - cis θ * cis (-d.v i)).arg =
        ((θ + π) * d.total - ∑ i, d.ρ i * d.v i) / (2 * Real.sqrt K) := by
      unfold CircleWord.total
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [e, arg_one_cis' (a2 i)]; field_simp; ring
    rw [h1, h2]
    show _ = C - _ * θ + s.sign * (π / Real.sqrt K) - π / Real.sqrt K * d.total / 2
    field_simp; ring
  rw [← c2]; exact c1

/-- **The logarithm of the inclusion up to the edges.** -/
theorem eta_ext {G η : ℂ → ℂ} {L R W ω : ℝ} (hc : ContinuousOn G {z | 0 ≤ z.im}) (hη : ContinuousOn η H) (he : ∀ y ∈ H, Complex.exp (Complex.I * η y) = G y)
    (hW : W ∈ Icc L R) (hWω : Tendsto η (𝓝[H] (W : ℂ)) (𝓝 (ω : ℂ))) (hC : ∀ y ∈ Icc L R, ‖G y‖ = 1) :
    ∃ φ : ℝ → ℝ, ContinuousOn φ (Icc L R) ∧ φ W = ω ∧ ∀ y ∈ Icc L R, G y = cis (φ y) ∧ Tendsto η (𝓝[H] (y : ℂ)) (𝓝 (φ y : ℂ)) := by
  have hNB : ∀ y : ℝ, (𝓝[H] (y : ℂ)).NeBot := N4_5X.nhdsWithin_QH_neBot
  set S : Set ℂ := {z | 0 ≤ z.im ∧ (z.im = 0 → z.re ∈ Icc L R)} with hS
  have hHS : H ⊆ S := fun z hz => ⟨le_of_lt hz, fun h => absurd h (ne_of_gt hz)⟩
  have hRS : ∀ y ∈ Icc L R, (y : ℂ) ∈ S := fun y hy => ⟨by simp, fun _ => by simpa using hy⟩
  have hconv : Convex ℝ S := by
    intro x hx y hy a b ha hb hab
    have h1 : (a • x + b • y).im = a * x.im + b * y.im := by simp
    have h2 : (a • x + b • y).re = a * x.re + b * y.re := by simp
    refine ⟨by rw [h1]; exact add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1), fun h => ?_⟩
    rw [h1] at h
    have k1 : a * x.im = 0 := by nlinarith [mul_nonneg ha hx.1, mul_nonneg hb hy.1]
    have k2 : b * y.im = 0 := by nlinarith [mul_nonneg ha hx.1, mul_nonneg hb hy.1]
    rw [h2]
    rcases mul_eq_zero.1 k1 with q | q
    · have : b = 1 := by linarith
      rw [q, this, zero_mul, one_mul, zero_add]; rw [this, one_mul] at k2; exact hy.2 k2
    · rcases mul_eq_zero.1 k2 with q' | q'
      · have : a = 1 := by linarith
        rw [q', this, zero_mul, one_mul, add_zero]; exact hx.2 q
      · exact convex_Icc L R (hx.2 q) (hy.2 q') ha hb hab
  have hne : ∀ z ∈ S, G z ≠ 0 := fun z hz => by
    rcases hz.1.lt_or_eq with h | h
    · rw [← he z h]; exact Complex.exp_ne_zero _
    · have e : z = ((z.re : ℝ) : ℂ) := Complex.ext rfl (by simp [← h])
      rw [e, ← norm_pos_iff, hC _ (hz.2 h.symm)]; exact one_pos
  -- a logarithm on the convex set
  have hlog : ∃ l : ℂ → ℂ, ContinuousOn l S ∧ ∀ z ∈ S, Complex.exp (l z) = G z := by
    classical
    have hx0 : Complex.I ∈ S := hHS (show 0 < Complex.I.im by simp)
    let _ : ContractibleSpace S := hconv.contractibleSpace ⟨_, hx0⟩
    let _ : LocallyPathConnectedSpace S := hconv.locallyPathConnectedSpace
    let f : C(S, ℂ) := ⟨fun x => G x, continuousOn_iff_continuous_domRestrict.1 (hc.mono fun z hz => hz.1)⟩
    obtain ⟨g, ⟨-, hge⟩, _⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts
      f (a₀ := ⟨_, hx0⟩) (e₀ := Complex.log (G Complex.I)) (Complex.exp_log (hne _ hx0)) (fun x => hne x x.2)
    let l : ℂ → ℂ := fun z => if hz : z ∈ S then g ⟨z, hz⟩ else 0
    have hl : ∀ z : S, l z = g z := fun z => dite_eq_left z.2
    refine ⟨l, ?_, fun z hz => ?_⟩
    · rw [continuousOn_iff_continuous_domRestrict]
      exact g.continuous.congr fun z => (hl z).symm
    · rw [hl ⟨z, hz⟩]; exact congrFun hge ⟨z, hz⟩
  obtain ⟨l, hl, hle⟩ := hlog
  -- it differs from the given one by a constant
  obtain ⟨n, hn⟩ : ∃ n : ℤ, ∀ y ∈ H, l y = Complex.I * η y + n * (2 * π * Complex.I) := by
    have hcon : IsPreconnected H := (convex_halfSpace_im_gt 0).isPreconnected
    have h1 : ∀ y ∈ H, ∃ n : ℤ, l y = Complex.I * η y + n * (2 * π * Complex.I) := fun y hy =>
      Complex.exp_eq_exp_iff_exists_int.1 ((hle y (hHS hy)).trans (he y hy).symm)
    have hd : ContinuousOn (fun y => (l y - Complex.I * η y) / (2 * π * Complex.I)) H := ((hl.mono hHS).sub (continuousOn_const.mul hη)).div_const _
    have hp : (2 * π * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
    have h2 : ∀ y ∈ H, ∃ n : ℤ, (l y - Complex.I * η y) / (2 * π * Complex.I) = n := fun y hy => by
      obtain ⟨n, h⟩ := h1 y hy
      exact ⟨n, by rw [h, add_sub_cancel_left, mul_div_cancel_right₀ _ hp]⟩
    have hI : Complex.I ∈ H := show 0 < Complex.I.im by simp
    obtain ⟨n, h3⟩ := h1 _ hI
    obtain ⟨m, h4⟩ := h2 _ hI
    refine ⟨m, fun y hy => ?_⟩
    have h5 : IsPreconnected ((fun y => (l y - Complex.I * η y) / (2 * π * Complex.I)) '' H) := hcon.image _ hd
    have h6 : ((fun y => (l y - Complex.I * η y) / (2 * π * Complex.I)) '' H).Subsingleton := by
      have h7 : (fun y => (l y - Complex.I * η y) / (2 * π * Complex.I)) '' H ⊆ range ((↑) : ℤ → ℂ) := by
        rintro _ ⟨y, hy, rfl⟩; obtain ⟨n, h⟩ := h2 y hy; exact ⟨n, h.symm⟩
      exact (Set.Countable.isTotallyDisconnected (countable_range _)) _ h7 h5
    have h8 := h6 ⟨y, hy, rfl⟩ ⟨_, hI, rfl⟩
    have h9 : (l y - Complex.I * η y) / (2 * π * Complex.I) = m := h8.trans h4
    rw [div_eq_iff hp] at h9
    rw [← h9]; ring
  have hlim : ∀ y ∈ Icc L R, Tendsto η (𝓝[H] (y : ℂ)) (𝓝 (-Complex.I * (l y - n * (2 * π * Complex.I)))) := fun y hy => by
    have h1 := (((hl _ (hRS y hy)).tendsto.mono_left (nhdsWithin_mono _ hHS)).sub_const (n * (2 * π * Complex.I))).const_mul (-Complex.I)
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    rw [hn z hz]; linear_combination (-(η z)) * Complex.I_mul_I
  have hreal : ∀ y ∈ Icc L R, (-Complex.I * (l y - n * (2 * π * Complex.I))) = ((l y).im - n * (2 * π) : ℝ) := fun y hy => by
    have h1 : (l y).re = 0 := by
      have h2 := hC y hy
      rw [← hle _ (hRS y hy), Complex.norm_exp, Real.exp_eq_one_iff] at h2; exact h2
    refine Complex.ext ?_ ?_ <;> simp [h1]
  refine ⟨fun y => (l y).im - n * (2 * π), ?_, ?_, fun y hy => ⟨?_, ?_⟩⟩
  · exact (Complex.continuous_im.comp_continuousOn (hl.comp Complex.continuous_ofReal.continuousOn hRS)).sub continuousOn_const
  · have h1 := tendsto_nhds_unique (hlim W hW) hWω
    rw [hreal W hW] at h1
    exact_mod_cast h1
  · rw [← hle _ (hRS y hy)]
    have h1 := hreal y hy
    have h2 : l y = (((l y).im - n * (2 * π) : ℝ) : ℂ) * Complex.I + n * (2 * π * Complex.I) := by
      rw [← h1]; linear_combination (l y - n * (2 * π * Complex.I)) * Complex.I_mul_I
    unfold cis
    conv_lhs => rw [h2]
    exact Complex.exp_eq_exp_iff_exists_int.2 ⟨n, rfl⟩
  · have h1 := hlim y hy
    rwa [hreal y hy] at h1

/-- **The values of the mean of the cone between the edges.** -/
theorem lim_cone {p : ConeProfile} (hK : 0 < p.K) {d : CircleWord} (ht : d.total = p.c) (hne : Nonempty d.Idx)
    (hv : ∀ i, d.v i ∈ Ioo d.w (d.w + 2 * π)) {G η : ℂ → ℂ} {β f : ℂ → ℝ} {L R W α b : ℝ} (hα : α = chi p.K + (2 + p.c) / (2 * Real.sqrt p.K))
    (hc : ContinuousOn G {z | 0 ≤ z.im}) (hd : DifferentiableOn ℂ G H) (hm : MapsTo G H D) (hβ : Lift H G β)
    (hη : ContinuousOn η H) (he : ∀ y ∈ H, Complex.exp (Complex.I * η y) = G y) (hηW : Tendsto η (𝓝[H] (W : ℂ)) (𝓝 (d.w : ℂ)))
    (hf : ∀ y ∈ H, f y = d.harmonic p.K p.C (G y) + α * (η y).re + b * (η y).im - chi p.K * β y)
    (hC : ∀ y ∈ Ioo L R, G y ∈ circle) (hW : W ∈ Icc L R) (hWω : G W = cis d.w) (hn : ∀ i, ∀ y ∈ Ioo L R, G y ≠ cis (d.v i)) :
    ∃ n : ℤ, Lm p.K f L R W n := by
  have hπ := Real.pi_pos
  have hcr : Continuous fun y : ℝ => ‖G y‖ := by
    refine (continuousOn_univ.1 fun y _ => ?_).norm
    exact (hc (y : ℂ) (by simp)).comp (f := fun y : ℝ => (y : ℂ)) (s := univ) Complex.continuous_ofReal.continuousWithinAt (fun _ _ => by simp)
  have hC1 : ∀ y ∈ Icc L R, ‖G y‖ = 1 := fun y hy => by
    rcases (hy.1.trans hy.2).lt_or_eq with h | h
    · have h1 : closure (Ioo L R) ⊆ {y : ℝ | ‖G y‖ = 1} := closure_minimal (fun y hy => mem_sphere_zero_iff_norm.1 (hC y hy)) (isClosed_eq hcr continuous_const)
      rw [closure_Ioo h.ne] at h1; exact h1 hy
    · have e : y = W := by linarith [hy.1, hy.2, hW.1, hW.2]
      rw [e, hWω, cis_norm]
  obtain ⟨φ, g1, g2, g3⟩ := eta_ext hc hη he hW hηW hC1
  obtain ⟨θ, h1, h2, h3⟩ := arc_lift hc hd hm hβ hC
  -- the two angles differ by a number of turns
  have harg : ∀ x : ℝ, ArgOf x (cis x) := fun x => ⟨by rw [← norm_ne_zero_iff, cis_norm]; exact one_ne_zero, by rw [cis_norm]; simp⟩
  obtain ⟨k, hk⟩ := N29_7Fin.arg_const (z := fun y : ℝ => G y) (convex_Ioo L R).isPreconnected h1 (g1.mono Ioo_subset_Icc_self)
    (fun y hy => by rw [(h3 y hy).1]; exact harg _) (fun y hy => by rw [(g3 y ⟨hy.1.le, hy.2.le⟩).1]; exact harg _)
  have hmono : StrictMonoOn φ (Ioo L R) := fun x hx y hy hxy => by
    have := h2 hx hy hxy; rw [hk x hx, hk y hy] at this; linarith
  obtain ⟨m, h4⟩ := arc_range (v := d.v) hc (g1.mono Ioo_subset_Icc_self) hmono (fun y hy => (g3 y ⟨hy.1.le, hy.2.le⟩).1) hW hWω hv hn
  obtain ⟨i⟩ := hne
  have hm0 : ∀ y ∈ Ioo L R, y ≠ W → m = 0 := fun y hy hyW => by
    have hint : ∀ x : ℝ, x = -(m * (2 * π)) → -(2 * π) < x → x < 2 * π → m = 0 := fun x h1 h2 h3 => by
      have a1 : (m : ℝ) < 1 := by by_contra! h; nlinarith
      have a2 : (-1 : ℝ) < m := by by_contra! h; nlinarith
      have b1 : m < 1 := by exact_mod_cast a1
      have b2 : -1 < m := by exact_mod_cast a2
      omega
    rcases lt_or_gt_of_ne hyW with h | h
    · have hF : Tendsto φ (𝓝[Ioo y W] W) (𝓝 d.w) := by
        rw [← g2]; exact (g1 W hW).tendsto.mono_left (nhdsWithin_mono _ fun t ht => ⟨hy.1.le.trans ht.1.le, ht.2.le.trans hW.2⟩)
      have hNB : (𝓝[Ioo y W] W).NeBot := by rw [nhdsWithin_Ioo_eq_nhdsLT h]; infer_instance
      have hin : ∀ t ∈ Ioo y W, t ∈ Ioo L R := fun t ht => ⟨hy.1.trans ht.1, ht.2.trans_le hW.2⟩
      have a1 : d.w - m * (2 * π) ≤ d.w := le_of_tendsto (hF.sub_const _) (by filter_upwards [self_mem_nhdsWithin] with t ht using ((h4 t (hin t ht)).1 ht.2).1.le)
      have a2 : d.v i - 2 * π ≤ d.w - m * (2 * π) := ge_of_tendsto (hF.sub_const _) (by
        filter_upwards [self_mem_nhdsWithin] with t ht using by linarith [((h4 t (hin t ht)).1 ht.2).2 i])
      exact hint _ rfl (by linarith [(hv i).1]) (by linarith)
    · have hF : Tendsto φ (𝓝[Ioo W y] W) (𝓝 d.w) := by
        rw [← g2]; exact (g1 W hW).tendsto.mono_left (nhdsWithin_mono _ fun t ht => ⟨hW.1.trans ht.1.le, ht.2.le.trans hy.2.le⟩)
      have hNB : (𝓝[Ioo W y] W).NeBot := by rw [nhdsWithin_Ioo_eq_nhdsGT h]; infer_instance
      have hin : ∀ t ∈ Ioo W y, t ∈ Ioo L R := fun t ht => ⟨hW.1.trans_lt ht.1, ht.2.trans hy.2⟩
      have a1 : d.w ≤ d.w - m * (2 * π) := ge_of_tendsto (hF.sub_const _) (by filter_upwards [self_mem_nhdsWithin] with t ht using ((h4 t (hin t ht)).2 ht.1).1.le)
      have a2 : d.w - m * (2 * π) ≤ d.v i := le_of_tendsto (hF.sub_const _) (by
        filter_upwards [self_mem_nhdsWithin] with t ht using ((h4 t (hin t ht)).2 ht.1).2 i |>.le)
      exact hint _ rfl (by linarith) (by linarith [(hv i).2])
  refine ⟨1 + k, fun y hy hyW => ?_⟩
  obtain ⟨q1, q2⟩ := h3 y hy
  obtain ⟨u1, u2⟩ := g3 y ⟨hy.1.le, hy.2.le⟩
  have hG : Tendsto G (𝓝[H] (y : ℂ)) (𝓝 (cis (φ y))) := by
    rw [← u1]; exact (hc y (by simp)).mono_left (nhdsWithin_mono _ fun z hz => le_of_lt (show 0 < z.im from hz))
  have hcl := chi_lam hK
  have hs : Real.sqrt p.K ≠ 0 := (Real.sqrt_pos.2 hK).ne'
  have fin : ∀ s : Side, s.sign * (φ y - d.w) ∈ Ioo 0 (2 * π) → (∀ i, d.v i ∈ Ioo (φ y) (φ y + 2 * π)) →
      Tendsto f (𝓝[H] (y : ℂ)) (𝓝 (s.sign * lam p.K + ((1 + k : ℤ) : ℝ) * ((p.K - 4) * lam p.K))) := fun s a1 a2 => by
    have b1 := (circ_gen (C := p.C) hK d s a1 a2).comp hG
    have b2 := (Complex.continuous_re.tendsto _).comp u2
    have b3 := (Complex.continuous_im.tendsto _).comp u2
    rw [Complex.ofReal_re] at b2
    rw [Complex.ofReal_im] at b3
    have b4 := ((b1.add (b2.const_mul α)).add (b3.const_mul b)).sub (q2.const_mul (chi p.K))
    have hP : period (dual p.K) = lam p.K * (p.K - 4) := by
      unfold period; rw [N57_2Fin.chi_dual hK]; linear_combination -hcl
    have e : p.C - (2 + d.total) / (2 * Real.sqrt p.K) * φ y + s.sign * lam p.K - lam p.K * d.total / 2 + α * φ y + b * 0 - chi p.K * (θ y + π / 2) =
        s.sign * lam p.K + ((1 + k : ℤ) : ℝ) * ((p.K - 4) * lam p.K) := by
      rw [hk y hy, ht, hα]; unfold ConeProfile.C; rw [hP]
      push_cast; linear_combination (-(1 / 4 + k : ℝ)) * hcl
    rw [e] at b4
    refine b4.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz using (hf z hz).symm
  obtain ⟨p1, p2⟩ := h4 y hy
  rw [hm0 y hy hyW] at p1 p2
  simp only [Int.cast_zero, zero_mul, sub_zero] at p1 p2
  rcases lt_or_gt_of_ne hyW with h | h
  · obtain ⟨q1, q2⟩ := p1 h
    rw [ite_eq_left h]
    have := fin .left ⟨by show 0 < (-1 : ℝ) * _; linarith, by show (-1 : ℝ) * _ < _; linarith [q2 i, (hv i).1]⟩
      fun j => ⟨by linarith [(hv j).1], by linarith [q2 j]⟩
    rwa [show Side.left.sign * lam p.K = -lam p.K by show (-1 : ℝ) * _ = _; ring] at this
  · obtain ⟨q1, q2⟩ := p2 h
    rw [ite_eq_right (not_lt.2 h.le)]
    have := fin .right ⟨by show 0 < (1 : ℝ) * _; linarith, by show (1 : ℝ) * _ < _; linarith [q2 i, (hv i).2]⟩
      fun j => ⟨q2 j, by linarith [(hv j).2]⟩
    rwa [show Side.right.sign * lam p.K = lam p.K by show (1 : ℝ) * _ = _; ring] at this

end IGBlueprint.Lib.N72_6Fin.Mea
