import IGBlueprint.Lib.N6_4FinCorr
import IGBlueprint.Lib.N6_4FinLens

/-!
# Node 6.4: the two embeddings and the windows

* `emb_id`, `emb_incl`: the original line and an inclusion `F` in the finite coordinate have the
  boundary data of `wa` (`Emb`);
* `lensWindow`: the image of a lens in the finite coordinate, with `Obs` (`obs_lens`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Classical Real

namespace IGBlueprint.Lib.N6_4Fin

open IGBlueprint

theorem argOf_of {r x : ℝ} {z : ℂ} (hr : 0 < r) (h : z = (r : ℂ) * cis x) : ArgOf x z := by
  have hc : ‖cis x‖ = 1 := by
    unfold cis
    exact Complex.norm_exp_ofReal_mul_I x
  have hn : ‖z‖ = r := by
    rw [h, norm_mul, hc, mul_one, Complex.norm_real, Real.norm_of_nonneg hr.le]
  refine ⟨?_, by rw [hn]; exact h⟩
  rw [← norm_ne_zero_iff, hn]
  exact hr.ne'

/-- The argument of `c / w ^ 2`. -/
theorem argOf_inv_sq {c : ℝ} (hc : 0 < c) {w : ℂ} (hw : w ≠ 0) :
    ArgOf (-2 * w.arg) ((c : ℂ) / w ^ 2) := by
  have h0 : 0 < ‖w‖ := norm_pos_iff.2 hw
  refine argOf_of (r := c / ‖w‖ ^ 2) (by positivity) ?_
  have h1 : w = (‖w‖ : ℂ) * cis w.arg := (Complex.norm_mul_exp_arg_mul_I w).symm
  have h2 : cis (-2 * w.arg) * (cis w.arg) ^ 2 = 1 := by
    unfold cis
    rw [← Complex.exp_nat_mul, ← Complex.exp_add]
    rw [show ((-2 * w.arg : ℝ) : ℂ) * Complex.I + ((2 : ℕ) : ℂ) * ((w.arg : ℂ) * Complex.I) = 0 by
      push_cast; ring, Complex.exp_zero]
  have h3 : ((‖w‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
  have h4 : cis w.arg ≠ 0 := Complex.exp_ne_zero _
  conv_lhs => rw [h1]
  rw [div_eq_iff (pow_ne_zero 2 (mul_ne_zero h3 h4))]
  push_cast
  rw [mul_pow, show ((c : ℂ) / ((‖w‖ : ℝ) : ℂ) ^ 2 * cis (-2 * w.arg)) *
      (((‖w‖ : ℝ) : ℂ) ^ 2 * cis w.arg ^ 2) =
      ((c : ℂ) / ((‖w‖ : ℝ) : ℂ) ^ 2 * ((‖w‖ : ℝ) : ℂ) ^ 2) * (cis (-2 * w.arg) * cis w.arg ^ 2) by
    ring, h2, mul_one, div_mul_cancel₀ _ (pow_ne_zero 2 h3)]

/-- The lifted argument of the map to the original line. -/
def argDn (j : ℝ) (u : ℂ) : ℝ := -2 * (u - ((-j : ℝ) : ℂ)).arg

theorem argDn_abs (j : ℝ) (u : ℂ) : |argDn j u| ≤ 2 * π := by
  unfold argDn
  rw [abs_mul, show |(-2 : ℝ)| = 2 by norm_num]
  linarith [Complex.abs_arg_le_pi (u - ((-j : ℝ) : ℂ))]

theorem argDn_cont (j : ℝ) : ContinuousOn (argDn j) H := by
  intro u hu
  have h1 : u - ((-j : ℝ) : ℂ) ≠ 0 := sub_ne_zero.2 (ne_real_of_im hu _)
  have h3 : ContinuousWithinAt (fun u : ℂ => u - ((-j : ℝ) : ℂ)) H u := by fun_prop
  have h2 : ContinuousWithinAt (fun u : ℂ => (u - ((-j : ℝ) : ℂ)).arg) H u :=
    (continuousWithinAt_arg h1).comp (f := fun u : ℂ => u - ((-j : ℝ) : ℂ))
      (t := {w : ℂ | 0 ≤ w.im}) h3 fun z hz => by
        have : 0 < z.im := hz
        simpa using this.le
  exact continuousWithinAt_const.mul h2

theorem argDn_argOf {j : ℝ} (hj : j ≠ 0) {u : ℂ} (hu : u ∈ H) :
    ArgOf (argDn j u) (deriv (mc (-j) (j ^ 2) j) u) := by
  have hne := ne_real_of_im hu (-j)
  rw [(hasDerivAt_mc hne).deriv]
  exact argOf_inv_sq (c := j ^ 2) (by positivity) (sub_ne_zero.2 hne)

/-- Boundary values of the argument. -/
theorem argDn_lim {j x : ℝ} {ι : Type} {L : Filter ι} {v : ι → ℂ} (hv : Tendsto v L (𝓝 (x : ℂ)))
    (hvH : ∀ᶠ i in L, 0 ≤ (v i).im) (hx : x ≠ -j) :
    Tendsto (fun i => argDn j (v i)) L (𝓝 (if -j < x then 0 else -(2 * π))) := by
  have h0 : ((x - -j : ℝ) : ℂ) ≠ 0 := by exact_mod_cast sub_ne_zero.2 hx
  have h1 : Tendsto (fun i => v i - ((-j : ℝ) : ℂ)) L (𝓝[{w : ℂ | 0 ≤ w.im}] ((x - -j : ℝ) : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, hvH.mono fun i hi => ?_⟩
    · have := hv.sub_const ((-j : ℝ) : ℂ)
      rwa [← Complex.ofReal_sub] at this
    · simpa using hi
  have h2 := ((continuousWithinAt_arg h0).tendsto.comp h1).const_mul (-2)
  have e : -2 * Complex.arg ((x - -j : ℝ) : ℂ) = if -j < x then 0 else -(2 * π) := by
    split_ifs with h
    · rw [Complex.arg_ofReal_of_nonneg (by linarith)]
      simp
    · rw [Complex.arg_ofReal_of_neg (by
        have := lt_of_le_of_ne (not_lt.1 h) hx
        linarith)]
      ring
  rw [e] at h2
  exact h2

/-- Boundary limits of a finite coordinate. -/
theorem coord_tendsto {Φ : SphereMap} {f : ℂ → ℂ} (hΦ : ContinuousOn Φ (closure half))
    (hf : ∀ z ∈ H, Φ (pt z) = pt (f z)) (t : ℝ) :
    Tendsto (fun z => pt (f z)) (𝓝[H] (t : ℂ)) (𝓝 (Φ (realPt t))) := by
  have h1 : Tendsto pt (𝓝[H] (t : ℂ)) (𝓝[closure half] (realPt t)) :=
    tendsto_nhdsWithin_iff.2 ⟨(OnePoint.continuous_coe.tendsto (t : ℂ)).mono_left nhdsWithin_le_nhds,
      by filter_upwards [self_mem_nhdsWithin] with z hz using subset_closure ⟨z, hz, rfl⟩⟩
  refine ((hΦ _ (realPt_mem t)).tendsto.comp h1).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz using hf z hz

theorem coord_value {Φ : SphereMap} {f : ℂ → ℂ} (hΦ : ContinuousOn Φ (closure half))
    (hf : ∀ z ∈ H, Φ (pt z) = pt (f z)) {t y : ℝ} (h : Φ (realPt t) = realPt y) :
    Tendsto f (𝓝[H] (t : ℂ)) (𝓝 (y : ℂ)) := by
  have h1 := coord_tendsto hΦ hf t
  rw [h] at h1
  exact (N4_5.continuousAt_value (pt_ne_pole _)).tendsto.comp h1

theorem coord_leave {Φ : SphereMap} {f : ℂ → ℂ} (hΦ : ContinuousOn Φ (closure half))
    (hf : ∀ z ∈ H, Φ (pt z) = pt (f z)) {t : ℝ} (h : Φ (realPt t) ∉ half) {K : Set ℂ}
    (hK : K ⊆ H) (hKc : IsCompact K) : ∀ᶠ z in 𝓝[H] (t : ℂ), f z ∉ K := by
  have h1 := coord_tendsto hΦ hf t
  have h2 : IsClosed (pt '' K) := (hKc.image OnePoint.continuous_coe).isClosed
  have h3 : Φ (realPt t) ∉ pt '' K := fun h' => h (image_mono hK h')
  filter_upwards [h1 (h2.isOpen_compl.mem_nhds h3)] with z hz hzK
  exact hz ⟨_, hzK, rfl⟩

theorem real_notMem (y : ℝ) : realPt y ∉ half := by
  rintro ⟨z, hz, he⟩
  have hz' : 0 < z.im := hz
  rw [show z = (y : ℂ) from OnePoint.coe_injective he] at hz'
  simp at hz'

theorem pole_notMem : pole ∉ half := by
  rintro ⟨z, -, he⟩
  exact pt_ne_pole z he

variable {F : SphereMap} {a b j j' s : ℝ}

/-- The two cases of a point of the interval. -/
theorem dn_cases (hj0 : 0 < j) (hj : j ∈ Ioo a b) {t : ℝ} (ht : t ∈ Ioo (lo j b) (hi j a))
    (htj : t ≠ -j) : dn j (realPt t) = realPt (back j t) ∧ back j t ∉ Icc a b := by
  rcases lt_or_gt_of_ne htj with h | h
  · obtain ⟨h1, h2⟩ := dn_real_lt hj0 hj.2 h ht.1
    exact ⟨h1, fun h' => absurd h'.2 (not_le.2 h2)⟩
  · obtain ⟨h1, h2⟩ := dn_real_gt hj0 hj.1 h ht.2
    exact ⟨h1, fun h' => absurd h'.1 (not_le.2 h2)⟩

theorem emb_id (hj0 : 0 < j) (hj : j ∈ Ioo a b) :
    Emb (mc (-j) (j ^ 2) j) (argDn j) id j a b := by
  have hc : 0 < j ^ 2 := by positivity
  have hΦ : ContinuousOn (dn j) (closure half) := (continuous_mb hc.ne').continuousOn
  have hf : ∀ z ∈ H, dn j (pt z) = pt (mc (-j) (j ^ 2) j z) := fun z hz => dn_pt (ne_real_of_im hz _)
  have hH : ∀ t : ℝ, ∀ᶠ z : ℂ in 𝓝[H] (t : ℂ), 0 ≤ z.im := fun t => by
    filter_upwards [self_mem_nhdsWithin] with z hz using (show 0 < z.im from hz).le
  refine ⟨diff_mc, fun z hz w hw h => ?_, fun z hz => mc_im_pos hc hz,
    ⟨argDn_cont j, fun z hz => argDn_argOf hj0.ne' hz⟩, fun t ht htj => ?_, fun t ht h => ?_,
    fun t ht h => ?_, fun t _ => ⟨1, one_pos, 2 * π, fun z _ => argDn_abs j z⟩,
    fun t ht K hK hKc => ?_⟩
  · have h1 := congrArg pt h
    rw [← hf z hz, ← hf w hw] at h1
    exact OnePoint.coe_injective (mb_inj hc.ne' h1)
  · exact coord_value hΦ hf (dn_cases hj0 hj ht htj).1
  · have := argDn_lim (j := j) (tendsto_id.mono_left nhdsWithin_le_nhds) (hH t) h.ne'
    rwa [ite_eq_left h] at this
  · have := argDn_lim (j := j) (tendsto_id.mono_left nhdsWithin_le_nhds) (hH t) h.ne
    rwa [ite_eq_right (not_lt.2 h.le)] at this
  · refine coord_leave hΦ hf ?_ hK hKc
    by_cases htj : t = -j
    · rw [htj, dn_pole]
      exact pole_notMem
    · rw [(dn_cases hj0 hj ht htj).1]
      exact real_notMem _

theorem emb_incl (I : Incl F a b) (hj : j ∈ Ioo a b) (hj' : realPt j' ∉ F '' closure half) :
    ∃ A, Emb (fun u => localCoord F (mc (-j) (j ^ 2) j u)) A (rl F) j a b ∧
      ∀ t ∈ Ioo (lo j b) (hi j a), -j < t → Tendsto A (𝓝[H] (t : ℂ)) (𝓝 0) := by
  have hj0 : 0 < j := I.apos.trans hj.1
  have hj'0 := gap_pos I hj'
  have hc : 0 < j ^ 2 := by positivity
  obtain ⟨A, hA, hA0⟩ := hat_lift I hj hj'
  have hm : MapsTo (mc (-j) (j ^ 2) j) H H := fun z hz => mc_im_pos hc hz
  have hΦ : ContinuousOn (fun x => F (dn j x)) (closure half) :=
    I.cont.comp (continuous_mb hc.ne').continuousOn (mb_closure hc)
  have hf : ∀ z ∈ H, F (dn j (pt z)) = pt (localCoord F (mc (-j) (j ^ 2) j z)) := fun z hz => by
    rw [dn_pt (ne_real_of_im hz _), coord_pt I (hm hz)]
  have he : EqOn (fun u => localCoord F (mc (-j) (j ^ 2) j u))
      (mc (-j') (j' ^ 2) j' ∘ hat F j j') H := fun z hz => by
    have h1 := hat_pt I hj0 hj' (show 0 < z.im from hz).le
    have h2 : F (dn j (pt z)) = dn j' (pt (hat F j j' z)) := by rw [← h1, dn_up hj'0.ne']
    rw [hf z hz, dn_pt (ne_real_of_im (hat_maps I hj0 hj' hz) _)] at h2
    exact OnePoint.coe_injective h2
  have hhl : ∀ t ∈ Ioo (lo j b) (hi j a), Tendsto (hat F j j') (𝓝[H] (t : ℂ))
      (𝓝 (((hat F j j' t).re : ℝ) : ℂ)) := fun t ht => by
    rw [← hat_real I hj hj' ht]
    exact ((hat_cont I hj0 hj') (t : ℂ) (by simp)).mono_left (nhdsWithin_mono _ fun z hz =>
      (show 0 < z.im from hz).le)
  have hhH : ∀ t : ℝ, ∀ᶠ z in 𝓝[H] (t : ℂ), 0 ≤ (hat F j j' z).im := fun t => by
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact (show 0 < (hat F j j' z).im from hat_maps I hj0 hj' hz).le
  have hmid := mid_mem hj0 I.apos hj
  have hhm : (hat F j j' ((-j : ℝ) : ℂ)).re = -j' := by rw [hat_mid I hj', Complex.ofReal_re]
  have hlift : Lift H (fun u => localCoord F (mc (-j) (j ^ 2) j u))
      (fun u => argDn j' (hat F j j' u) + A u) := by
    refine ⟨((argDn_cont j').comp ((hat_diff I hj0 hj').continuousOn) (hat_maps I hj0 hj')).add hA.1,
      fun z hz => ?_⟩
    have hd := (hat_diff I hj0 hj').differentiableAt (QuantumZipper.isOpen_H.mem_nhds hz)
    have h1 : deriv (fun u => localCoord F (mc (-j) (j ^ 2) j u)) z =
        deriv (mc (-j') (j' ^ 2) j') (hat F j j' z) * deriv (hat F j j') z := by
      rw [he.deriv QuantumZipper.isOpen_H hz]
      exact deriv_comp z (hasDerivAt_mc (ne_real_of_im (hat_maps I hj0 hj' hz) _)).differentiableAt hd
    rw [h1]
    exact N4_1.argOf_mul' (argDn_argOf hj'0.ne' (hat_maps I hj0 hj' hz)) (hA.2 z hz)
  have hnear : ∀ t ∈ Ioo (lo j b) (hi j a), -j < t →
      Tendsto (fun u => argDn j' (hat F j j' u) + A u) (𝓝[H] (t : ℂ)) (𝓝 0) := by
    intro t ht h
    have h1 : -j' < (hat F j j' t).re := by
      rw [← hhm]
      exact hat_mono I hj hj' hmid ht h
    have h2 := (argDn_lim (j := j') (hhl t ht) (hhH t) h1.ne').add (hA0 t ht)
    rwa [ite_eq_left h1, add_zero] at h2
  refine ⟨_, ⟨I.diff.comp diff_mc hm, fun z hz w hw h => ?_, (coord_maps I).comp hm, hlift,
    fun t ht htj => ?_, hnear, fun t ht h => ?_, fun t ht => ?_, fun t ht K hK hKc => ?_⟩, hnear⟩
  · have h1 : pt (localCoord F (mc (-j) (j ^ 2) j z)) = pt (localCoord F (mc (-j) (j ^ 2) j w)) :=
      congrArg pt h
    rw [← hf z hz, ← hf w hw] at h1
    have h2 := I.inj (mb_closure hc (N4_5.pt_mem_closure_half (show 0 < z.im from hz).le))
      (mb_closure hc (N4_5.pt_mem_closure_half (show 0 < w.im from hw).le)) h1
    exact OnePoint.coe_injective (mb_inj hc.ne' h2)
  · obtain ⟨h1, h2⟩ := dn_cases hj0 hj ht htj
    refine coord_value hΦ hf ?_
    show F (dn j (realPt t)) = _
    rw [h1, rl_spec I h2]
  · have h1 : (hat F j j' t).re < -j' := by
      rw [← hhm]
      exact hat_mono I hj hj' ht hmid h
    have h2 := (argDn_lim (j := j') (hhl t ht) (hhH t) h1.ne).add (hA0 t ht)
    rwa [ite_eq_right (not_lt.2 h1.le), add_zero] at h2
  · have h1 := (hA0 t ht) (Metric.ball_mem_nhds 0 one_pos)
    obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhdsWithin_iff.1 (mem_map.1 h1)
    refine ⟨δ, hδ, 2 * π + 1, fun z hz => ?_⟩
    have h2 : |A z| < 1 := by
      have : A z ∈ ball (0 : ℝ) 1 := hb hz
      rwa [mem_ball, Real.dist_eq, sub_zero] at this
    exact (abs_add_le _ _).trans (add_le_add (argDn_abs _ _) h2.le)
  · refine coord_leave hΦ hf ?_ hK hKc
    show F (dn j (realPt t)) ∉ half
    by_cases htj : t = -j
    · rw [htj, dn_pole, I.top]
      exact pole_notMem
    · obtain ⟨h1, h2⟩ := dn_cases hj0 hj ht htj
      rw [h1, rl_spec I h2]
      exact real_notMem _

end IGBlueprint.Lib.N6_4Fin
