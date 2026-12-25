import IGBlueprint.S72ConeData
import IGBlueprint.S72ThresholdData

/-!
IV Theorems 4.1 and 4.6 (arXiv:1302.4738v2): the data. A boundary datum of the form (4.1) is the datum
of a word (`p10e_word`); that word gives an admissible profile, whose disk mean is the datum carried to
the disk by (1.2), less the constant `2πχ` (`p10e_datum`). `p10e_cone` is a range with the two singular
terms which is ours, not the print's: the print gives no range for `α ≠ 0`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedIV

open IGBlueprint

private lemma sqrt_dual {κ : ℝ} : Real.sqrt (dual κ) = 4/Real.sqrt κ := by
  unfold dual
  rw [Real.sqrt_div (by norm_num : (0:ℝ) ≤ 16), show (16:ℝ) = 4^2 by norm_num,
    Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 4)]

private lemma lam_pos' {κ : ℝ} (hκ : 4 < κ) : 0 < lam κ :=
  div_pos Real.pi_pos (Real.sqrt_pos.2 (by linarith))

private lemma chi_dual {κ : ℝ} (hκ : 4 < κ) : chi (dual κ) = (κ-4)*lam κ/(2*π) := by
  have h : 0 < Real.sqrt κ := Real.sqrt_pos.2 (by linarith)
  have hs : Real.sqrt κ^2 = κ := Real.sq_sqrt (by linarith)
  have hl : lam κ = π/Real.sqrt κ := rfl
  have hc : chi (dual κ) = 2/Real.sqrt (dual κ) - Real.sqrt (dual κ)/2 := rfl
  rw [hc, hl, sqrt_dual]
  have hp := Real.pi_ne_zero
  field_simp
  rw [hs]
  ring

private lemma period_dual {κ : ℝ} (hκ : 4 < κ) : period (dual κ) = (κ-4)*lam κ := by
  unfold period
  rw [chi_dual hκ]
  have hp := Real.pi_ne_zero
  field_simp

private lemma circle_ordered (a : CircleWord) (hw : a.w = 0)
    (h : a.data.Pairwise (fun x y => x.1 ≤ y.1))
    (h' : ∀ e ∈ a.data, e.2.2 = 0 ∧ e.1 ∈ Icc 0 (2*π)) : a.ordered := by
  have hg : ∀ i : a.Idx, a.gap i = (a.data.get i).1 := by
    intro i
    have := (h' _ (a.data.get_mem i)).1
    simp only [CircleWord.gap, CircleWord.v, CircleWord.offset, CircleWord.turns, this, hw]
    simp
  refine ⟨fun i j hij => ?_, fun i => ?_⟩
  · rw [hg, hg]
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact List.pairwise_iff_get.1 h i j hlt
  · rw [hg]
    exact (h' _ (a.data.get_mem i)).2

private lemma sites_right {w : Word} (hw : w.ordered) {e : ℝ × ℝ} (he : e ∈ w.right) : 0 ≤ e.1 := by
  obtain ⟨i, rfl⟩ := List.mem_iff_get.1 he
  exact hw.2.2.2 i

private lemma sites_left {w : Word} (hw : w.ordered) {e : ℝ × ℝ} (he : e ∈ w.left) : e.1 ≤ 0 := by
  obtain ⟨i, rfl⟩ := List.mem_iff_get.1 he
  exact hw.2.1 i

private lemma ordered_of {κ r β θ : ℝ} {w : Word} (h0 : 0 < θ) (h1 : θ < fullTurn) (hw : w.ordered)
    (hsR : ∀ x ∈ w.sites .right, x < θ) (hsL : ∀ x ∈ w.sites .left, θ < fullTurn+x) :
    (⟨κ, r, β, w, θ⟩ : ConeProfile).circular.ordered := by
  have hR : ∀ e ∈ w.right, 0 ≤ e.1 ∧ e.1 < θ := fun e he => ⟨sites_right hw he, hsR _ ⟨e.2, he⟩⟩
  have hL : ∀ e ∈ w.left, e.1 ≤ 0 ∧ θ < fullTurn+e.1 := fun e he => ⟨sites_left hw he, hsL _ ⟨e.2, he⟩⟩
  have hft : fullTurn = 2*π := rfl
  have hpR : w.right.Pairwise (fun x y => x.1 ≤ y.1) := by
    refine List.pairwise_iff_get.2 fun i j hij => ?_
    exact hw.2.2.1 hij.le
  have hpL : w.left.Pairwise (fun x y => y.1 ≤ x.1) := by
    refine List.pairwise_iff_get.2 fun i j hij => ?_
    exact hw.1 hij.le
  refine circle_ordered _ rfl ?_ ?_
  · simp only [ConeProfile.circular, List.pairwise_append, List.pairwise_map, List.pairwise_reverse,
      List.pairwise_cons, List.Pairwise.nil, List.mem_map, List.mem_reverse, List.mem_singleton,
      List.not_mem_nil, false_implies, implies_true, and_true, true_and, List.mem_append]
    refine ⟨⟨hpR, ?_⟩, hpL.imp fun h => by linarith, ?_⟩
    · rintro a ⟨e, he, rfl⟩ b rfl
      exact (hR e he).2.le
    · rintro a (⟨e, he, rfl⟩ | rfl) b ⟨e', he', rfl⟩
      · have h1' := (hR e he).2
        have h2' := (hL e' he').2
        dsimp only
        linarith
      · exact (hL e' he').2.le
  · intro e he
    simp only [ConeProfile.circular, List.mem_append, List.mem_map, List.mem_reverse,
      List.mem_singleton] at he
    rcases he with (⟨z, hz, rfl⟩ | rfl) | ⟨z, hz, rfl⟩
    · have := hR z hz
      exact ⟨rfl, this.1, by dsimp only; linarith [this.2]⟩
    · exact ⟨rfl, h0.le, by dsimp only; linarith⟩
    · have := hL z hz
      exact ⟨rfl, by dsimp only; linarith [this.2], by dsimp only; linarith [this.1]⟩

private lemma good_of {κ r β θ : ℝ} {w : Word} (hκ : 4 < κ) (h0 : 0 < θ) (h1 : θ < fullTurn) (hw : w.ordered)
    (hsR : ∀ x ∈ w.sites .right, x < θ) (hsL : ∀ x ∈ w.sites .left, θ < fullTurn+x)
    (hs : ∀ s t, 0 ≤ t → w.cum s t ∈ Ioo (-2) (r/lam κ)) :
    (⟨κ, r, β, w, θ⟩ : ConeProfile).good := by
  have hR : ∀ e ∈ w.right, 0 ≤ e.1 ∧ e.1 < θ := fun e he => ⟨sites_right hw he, hsR _ ⟨e.2, he⟩⟩
  have hL : ∀ e ∈ w.left, e.1 ≤ 0 ∧ θ < fullTurn+e.1 := fun e he => ⟨sites_left hw he, hsL _ ⟨e.2, he⟩⟩
  refine ⟨hκ, h0, h1, hw, ?_, ?_, ?_⟩
  · intro s x hx
    obtain ⟨b, hb⟩ := hx
    cases s
    · have := hL _ hb
      simp only [reduceCtorEq, ite_false]
      exact ⟨by linarith [this.2], by linarith [this.1], this.2⟩
    · have := hR _ hb
      simp only [ite_true]
      exact ⟨by linarith [this.1], by linarith [this.2], this.2⟩
  · exact ordered_of h0 h1 hw hsR hsL
  · intro s t ht
    have : (⟨κ, r, β, w, θ⟩ : ConeProfile).c + 2 = r/lam κ := by
      show r/lam κ - 2 + 2 = r/lam κ
      ring
    rw [this]
    exact hs s t ht

/-- **Ours, not the print's.** With the two singular terms of IV 4.6 (`α ≤ χ/2`) the print only asks for a
fully branchable line and gives no range for `α ≠ 0`. Here the upper end of the partial sums is lower by
`2πα/λ'`, which is where the line reaches the continuation threshold after a turn around the point. -/
theorem p10e_cone (κ α β θ : ℝ) (w : Word) (hκ : 4 < κ) (hα : α ≤ chi (dual κ)/2)
    (h0 : 0 < θ) (h1 : θ < fullTurn) (hw : w.ordered)
    (hsR : ∀ x ∈ w.sites .right, x < θ) (hsL : ∀ x ∈ w.sites .left, θ < fullTurn+x)
    (hs : ∀ s t, 0 ≤ t → w.cum s t ∈ Ioo (-2) (κ-4-2*π*α/lam κ)) :
    let p : ConeProfile := ⟨κ, period (dual κ) - 2*π*α, β, w, θ⟩
    p.good ∧ p.a₀ ≤ p.r := by
  intro p
  have hl := lam_pos' hκ
  refine ⟨good_of hκ h0 h1 hw hsR hsL fun s t ht => ?_, ?_⟩
  · have e : (period (dual κ) - 2*π*α)/lam κ = κ-4-2*π*α/lam κ := by
      rw [period_dual hκ, sub_div, mul_div_cancel_right₀ _ hl.ne']
    rw [e]
    exact hs s t ht
  · show period (dual κ)/2 ≤ period (dual κ) - 2*π*α
    have e : period (dual κ) = 2*π*chi (dual κ) := rfl
    have := mul_le_mul_of_nonneg_left hα (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) Real.pi_pos.le)
    rw [e]
    linarith

private lemma arg_one_sub {u : ℝ} (h0 : 0 < u) (h1 : u < 2*π) :
    (1 - cis u).arg = (u-π)/2 ∧ 1 - cis u ∈ Complex.slitPlane := by
  have hs : 0 < Real.sin (u/2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have e : 1 - cis u = ((2*Real.sin (u/2) : ℝ) : ℂ) *
      (Complex.cos (((u-π)/2 : ℝ) : ℂ) + Complex.sin (((u-π)/2 : ℝ) : ℂ) * Complex.I) := by
    have hu : u = 2*(u/2) := by ring
    have ec : Real.cos ((u-π)/2) = Real.sin (u/2) := by
      rw [show (u-π)/2 = u/2 - π/2 by ring, Real.cos_sub_pi_div_two]
    have es : Real.sin ((u-π)/2) = -Real.cos (u/2) := by
      rw [show (u-π)/2 = u/2 - π/2 by ring, Real.sin_sub_pi_div_two]
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, ec, es]
    unfold cis
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have c2 : Real.cos u = 1 - 2*Real.sin (u/2)^2 := by
      conv_lhs => rw [hu]
      rw [Real.cos_two_mul, Real.cos_sq']
      ring
    have s2 : Real.sin u = 2*Real.sin (u/2)*Real.cos (u/2) := by
      conv_lhs => rw [hu]
      rw [Real.sin_two_mul]
    rw [c2, s2]
    push_cast
    ring
  refine ⟨?_, Complex.mem_slitPlane_iff.2 (Or.inl ?_)⟩
  · rw [e, Complex.arg_mul_cos_add_sin_mul_I (by positivity)]
    exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  · have : (1 - cis u).re = 2*Real.sin (u/2)^2 := by
      rw [e]
      have ec : Real.cos ((u-π)/2) = Real.sin (u/2) := by
        rw [show (u-π)/2 = u/2 - π/2 by ring, Real.cos_sub_pi_div_two]
      rw [Complex.re_ofReal_mul, Complex.add_re, Complex.cos_ofReal_re, Complex.mul_I_re,
        Complex.sin_ofReal_im, ec]
      ring
    rw [this]
    positivity

private lemma cis_mul (a b : ℝ) : cis a * cis b = cis (a+b) := by
  unfold cis
  rw [← Complex.exp_add]
  push_cast
  ring_nf

private lemma tendsto_arg_site {t v : ℝ} (ht : t ∈ Ioo 0 (2*π)) (hv : v ∈ Icc 0 (2*π)) (hne : t ≠ v) :
    Tendsto (fun z => (1 - z*cis (-v)).arg) (𝓝[D] (cis t)) (𝓝 ((t-v-π)/2 + if t < v then π else 0)) := by
  obtain ⟨u, hu0, hu1, hcis, hval⟩ : ∃ u, 0 < u ∧ u < 2*π ∧ cis t * cis (-v) = cis u ∧
      (u-π)/2 = (t-v-π)/2 + if t < v then π else 0 := by
    rcases lt_or_gt_of_ne hne with h | h
    · refine ⟨t-v+2*π, by linarith [ht.1, hv.2], by linarith, ?_, ?_⟩
      · rw [cis_mul]
        unfold cis
        rw [show (((t-v+2*π : ℝ)) : ℂ)*Complex.I = ((t + -v : ℝ) : ℂ)*Complex.I + 2*π*Complex.I by
          push_cast; ring, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
      · rw [ite_eq_left h]; ring
    · refine ⟨t-v, by linarith, by linarith [ht.2, hv.1], ?_, ?_⟩
      · rw [cis_mul, sub_eq_add_neg]
      · rw [ite_eq_right (not_lt.2 h.le)]; ring
  have ha := arg_one_sub hu0 hu1
  have hc : ContinuousAt (fun z => (1 - z*cis (-v)).arg) (cis t) := by
    refine ContinuousAt.comp (g := Complex.arg) (Complex.continuousAt_arg ?_) (by fun_prop)
    rw [hcis]; exact ha.2
  have := hc.tendsto
  rw [hcis, ha.1, hval] at this
  exact this.mono_left nhdsWithin_le_nhds

private lemma get_sum (l : List (ℝ × ℝ × ℤ)) (f : ℝ × ℝ × ℤ → ℝ) :
    ∑ i : Fin l.length, f (l.get i) = (l.map f).sum := by
  simp [← List.sum_ofFn, List.ofFn_getElem_eq_map]

/-- The limit on the circle of the disk mean, for any profile whose circle word is ordered. -/
private lemma tendsto_mean (p : ConeProfile) (hp : p.circular.ordered) {t : ℝ} (ht : t ∈ Ioo 0 (2*π))
    (hne : ∀ e ∈ p.circular.data, t ≠ e.1) (h0 : ∀ e ∈ p.circular.data, e.2.2 = 0) :
    Tendsto p.sourceMean (𝓝[D] (cis t)) (𝓝 (-p.C
      + (2 + (p.circular.data.map fun e => e.2.1).sum)*(t-π)/(2*Real.sqrt p.K)
      + lam p.K * (p.circular.data.map fun e => if t < e.1 then e.2.1 else 0).sum)) := by
  set a := p.circular with ha
  have hw : a.w = 0 := rfl
  have hv : ∀ i : a.Idx, a.v i ∈ Icc 0 (2*π) := by
    intro i
    have h := hp.2 i
    have : a.gap i = a.v i := by
      have := h0 _ (a.data.get_mem i)
      simp only [CircleWord.gap, CircleWord.offset, CircleWord.turns, this, hw]
      simp
    rwa [this] at h
  have hy := tendsto_arg_site ht (v := 0) ⟨le_rfl, by positivity⟩ ht.1.ne'
  have hm : ∀ i : a.Idx, Tendsto (fun z => a.ρ i/Real.sqrt p.K * (1-z*cis (-a.v i)).arg) (𝓝[D] (cis t))
      (𝓝 (a.ρ i/Real.sqrt p.K * ((t-a.v i-π)/2 + if t < a.v i then π else 0))) := fun i =>
    (tendsto_arg_site ht (hv i) (hne _ (a.data.get_mem i))).const_mul _
  have key := ((((tendsto_const_nhds (x := p.C - (a.w + (∑ i, a.ρ i * a.v i)/2)/Real.sqrt p.K)).sub
    (hy.const_mul (2/Real.sqrt p.K))).sub (tendsto_finsetSum Finset.univ fun i _ => hm i))).neg
  have hf : p.sourceMean = fun z => -(p.C - (a.w + (∑ i, a.ρ i * a.v i)/2)/Real.sqrt p.K
      - 2/Real.sqrt p.K * (1-z*cis (-(0:ℝ))).arg
      - ∑ i, a.ρ i/Real.sqrt p.K * (1-z*cis (-a.v i)).arg) := by
    funext z
    show -(a.harmonic p.K p.C z) = _
    unfold CircleWord.harmonic
    rw [hw]
  rw [hf]
  refine key.congr' (Eventually.of_forall fun _ => rfl) |>.trans_eq (congrArg 𝓝 ?_)
  have e1 : (a.data.map fun e => e.2.1).sum = ∑ i, a.ρ i := (get_sum a.data fun e => e.2.1).symm
  have e2 : (a.data.map fun e => if t < e.1 then e.2.1 else 0).sum
      = ∑ i, if t < a.v i then a.ρ i else 0 := (get_sum a.data fun e => if t < e.1 then e.2.1 else 0).symm
  have e3 : ∑ i, a.ρ i/Real.sqrt p.K * ((t-a.v i-π)/2 + if t < a.v i then π else 0)
      = ((t-π)*(∑ i, a.ρ i) - ∑ i, a.ρ i * a.v i)/(2*Real.sqrt p.K)
        + (π/Real.sqrt p.K) * ∑ i, if t < a.v i then a.ρ i else 0 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> ring
  have hl : lam p.K = π/Real.sqrt p.K := rfl
  rw [e1, e2, e3, hw, hl, ite_eq_right (not_lt.2 ht.1.le)]
  ring

private lemma datum_lim (κ θ : ℝ) (w : Word) (hκ : 4 < κ) (h0 : 0 < θ) (h1 : θ < fullTurn) (hw : w.ordered)
    (hsR : ∀ x ∈ w.sites .right, x < θ) (hsL : ∀ x ∈ w.sites .left, θ < fullTurn+x)
    (t : ℝ) (ht : t ∈ Ioo 0 fullTurn) (htθ : t ≠ θ) (hmarks : ∀ s, ∀ x ∈ w.sites s, cis x ≠ cis t) :
    let p : ConeProfile := ⟨κ, period (dual κ), 0, w, θ⟩
    Tendsto p.sourceMean (𝓝[D] (cis t)) (𝓝 (if t < θ
        then chi (dual κ)*t - 3*π*chi (dual κ)/2 - lam κ*(1 + w.cum .right t)
        else chi (dual κ)*t - 7*π*chi (dual κ)/2 + lam κ*(1 + w.cum .left (fullTurn-t)))) := by
  intro p
  have hl := lam_pos' hκ
  have e : p.r / lam κ = κ-4 := by
    show period (dual κ)/lam κ = κ-4
    rw [period_dual hκ, mul_div_cancel_right₀ _ hl.ne']
  have hft : fullTurn = 2*π := rfl
  have hR : ∀ z ∈ w.right, 0 ≤ z.1 ∧ z.1 < θ := fun z hz => ⟨sites_right hw hz, hsR _ ⟨z.2, hz⟩⟩
  have hL : ∀ z ∈ w.left, z.1 ≤ 0 ∧ θ < fullTurn+z.1 := fun z hz => ⟨sites_left hw hz, hsL _ ⟨z.2, hz⟩⟩
  have hmR : ∀ z ∈ w.right, t ≠ z.1 := fun z hz h => hmarks .right z.1 ⟨z.2, hz⟩ (by rw [h])
  have hmL : ∀ z ∈ w.left, t ≠ fullTurn+z.1 := by
    intro z hz h
    refine hmarks .left z.1 ⟨z.2, hz⟩ ?_
    rw [h, hft]
    unfold cis
    rw [show (((2*π+z.1 : ℝ)) : ℂ)*Complex.I = (z.1 : ℂ)*Complex.I + 2*π*Complex.I by push_cast; ring,
      Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have hmem : ∀ q ∈ p.circular.data, t ≠ q.1 ∧ q.2.2 = 0 := by
    intro q hq
    simp only [ConeProfile.circular, List.mem_append, List.mem_map, List.mem_reverse,
      List.mem_singleton] at hq
    rcases hq with (⟨z, hz, rfl⟩ | rfl) | ⟨z, hz, rfl⟩
    · exact ⟨hmR z hz, rfl⟩
    · exact ⟨htθ, rfl⟩
    · exact ⟨hmL z hz, rfl⟩
  have key := tendsto_mean p (ordered_of h0 h1 hw hsR hsL) (hft ▸ ht) (fun q hq => (hmem q hq).1) (fun q hq => (hmem q hq).2)
  refine key.trans_eq (congrArg 𝓝 ?_)
  have htot : ∀ s, w.total s = ((w.atSide s).map fun z => z.2).sum := by
    intro s
    show ∑ i : Fin (w.atSide s).length, ((w.atSide s).get i).2 = _
    simp [← List.sum_ofFn]
  have hcum : ∀ s r, w.cum s r = ((w.atSide s).map fun z => if |z.1| ≤ r then z.2 else 0).sum := by
    intro s r
    show ∑ i : Fin (w.atSide s).length, (if |((w.atSide s).get i).1| ≤ r then ((w.atSide s).get i).2 else 0) = _
    rw [← List.sum_ofFn]
    exact congrArg List.sum (List.ofFn_getElem_eq_map (w.atSide s) fun z => if |z.1| ≤ r then z.2 else 0)
  have hdata : ∀ F : ℝ × ℝ × ℤ → ℝ, (p.circular.data.map F).sum
      = (w.right.map fun z => F (z.1,z.2,0)).sum + F (θ, p.c-w.total .left-w.total .right, 0)
        + (w.left.map fun z => F (fullTurn+z.1,z.2,0)).sum := by
    intro F
    show ((w.right.map (fun z => (z.1,z.2,(0:ℤ))) ++ [(θ, p.c-w.total .left-w.total .right, (0:ℤ))] ++
      w.left.reverse.map (fun z => (fullTurn+z.1,z.2,(0:ℤ)))).map F).sum = _
    simp only [List.map_append, List.map_map, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, List.map_reverse, List.sum_reverse]
    rfl
  have hR' : w.total .right = (w.right.map fun z => z.2).sum := htot .right
  have hL' : w.total .left = (w.left.map fun z => z.2).sum := htot .left
  have htotal : (p.circular.data.map fun q => q.2.1).sum = p.c := by
    rw [hdata, hR', hL']
    ring
  have hc : p.c = κ-6 := by
    show p.r/lam κ - 2 = κ-6
    rw [e]; ring
  have hC : p.C = 3*((κ-4)*lam κ)/4 + (κ-6)*lam κ/2 := by
    show 3*period (dual κ)/4 + p.c*lam κ/2 = _
    rw [period_dual hκ, hc]
  have hsl : (2 + p.c)*(t-π)/(2*Real.sqrt κ) = (κ-4)*lam κ/(2*π)*(t-π) := by
    have hl' : lam κ = π/Real.sqrt κ := rfl
    have hsq : Real.sqrt κ ≠ 0 := (Real.sqrt_pos.2 (by linarith : (0:ℝ) < κ)).ne'
    have hpi := Real.pi_ne_zero
    rw [hc, hl']
    field_simp
    ring
  have hK : p.K = κ := rfl
  rw [htotal, hK, hsl, hdata, hC, chi_dual hκ]
  have hpi := Real.pi_ne_zero
  split_ifs with h
  · have a1 : (w.right.map fun z => if t < z.1 then z.2 else 0).sum = w.total .right - w.cum .right t := by
      rw [hR', hcum, eq_sub_iff_add_eq, show w.atSide .right = w.right from rfl, ← List.sum_map_add]
      refine congrArg List.sum (List.map_congr_left fun z hz => ?_)
      rw [abs_of_nonneg (hR z hz).1]
      split_ifs <;> linarith
    have a2 : (w.left.map fun z => if t < fullTurn+z.1 then z.2 else 0).sum = w.total .left := by
      rw [hL']
      exact congrArg List.sum (List.map_congr_left fun z hz => ite_eq_left (h.trans (hL z hz).2))
    rw [a1, a2, hc]
    dsimp only
    field_simp
    ring
  · have h' : θ < t := lt_of_le_of_ne (not_lt.1 h) (Ne.symm htθ)
    have a1 : (w.right.map fun z => if t < z.1 then z.2 else 0).sum = 0 := by
      refine List.sum_eq_zero fun x hx => ?_
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hx
      exact ite_eq_right (by have := (hR z hz).2; linarith)
    have a2 : (w.left.map fun z => if t < fullTurn+z.1 then z.2 else 0).sum = w.cum .left (fullTurn-t) := by
      rw [hcum, show w.atSide .left = w.left from rfl]
      refine congrArg List.sum (List.map_congr_left fun z hz => ?_)
      have h3 := hmL z hz
      rw [abs_of_nonpos (hL z hz).1]
      by_cases h4 : t < fullTurn+z.1
      · rw [ite_eq_left h4, ite_eq_left (by linarith)]
      · rw [ite_eq_right h4, ite_eq_right]
        intro h5
        exact h3 (le_antisymm (by linarith) (not_lt.1 h4))
    rw [a1, a2]
    field_simp
    ring

/-- **The datum in the disk.** The counterflow line starts at `1` and is aimed at `0`; the other boundary
point is at the angle `θ`; the marks of `w` are angles from `1`. The limits of `sourceMean` on the circle
are the datum of (4.1) carried by (1.2), with `arg φ' = -π/2` at `1` and `φ` onto the half-plane, less the
constant `2πχ`. -/
theorem p10e_datum (κ θ : ℝ) (w : Word) (hκ : 4 < κ) (h0 : 0 < θ) (h1 : θ < fullTurn) (hw : w.ordered)
    (hsR : ∀ x ∈ w.sites .right, x < θ) (hsL : ∀ x ∈ w.sites .left, θ < fullTurn+x)
    (hs : ∀ s t, 0 ≤ t → w.cum s t ∈ Ioo (-2) (κ-4)) :
    let p : ConeProfile := ⟨κ, period (dual κ), 0, w, θ⟩
    p.good ∧ p.a₀ ≤ p.r ∧
    ∀ t ∈ Ioo 0 fullTurn, t ≠ θ → (∀ s, ∀ x ∈ w.sites s, cis x ≠ cis t) →
      Tendsto p.sourceMean (𝓝[D] (cis t)) (𝓝 (if t < θ
        then chi (dual κ)*t - 3*π*chi (dual κ)/2 - lam κ*(1 + w.cum .right t)
        else chi (dual κ)*t - 7*π*chi (dual κ)/2 + lam κ*(1 + w.cum .left (fullTurn-t)))) := by
  intro p
  have hl := lam_pos' hκ
  have e : p.r/lam κ = κ-4 := by
    show period (dual κ)/lam κ = κ-4
    rw [period_dual hκ, mul_div_cancel_right₀ _ hl.ne']
  have hg : p.good := good_of hκ h0 h1 hw hsR hsL fun s t ht => by
    have := hs s t ht
    rwa [← e] at this
  refine ⟨hg, ?_, fun t ht htθ hmarks => datum_lim κ θ w hκ h0 h1 hw hsR hsL t ht htθ hmarks⟩
  show period (dual κ)/2 ≤ period (dual κ)
  have : 0 ≤ period (dual κ) := by
    rw [period_dual hκ]
    exact mul_nonneg (by linarith) hl.le
  linarith

/-- **The datum in the disk with the two singular terms.** The field of the profile carries `α arg + β log`
(its strength is `-α` in the stored disk field, which is minus the field here). The regular part
`sourceMean` plus `α` times the argument, cut at the angle `θ` and with values in `(θ-2π, θ]`, has on the
circle the two limits of `α = 0`. The term `β log` vanishes on the circle. -/
theorem p10f_datum (κ α β θ : ℝ) (w : Word) (hκ : 4 < κ) (h0 : 0 < θ) (h1 : θ < fullTurn) (hw : w.ordered)
    (hsR : ∀ x ∈ w.sites .right, x < θ) (hsL : ∀ x ∈ w.sites .left, θ < fullTurn+x) :
    let p : ConeProfile := ⟨κ, period (dual κ) - 2*π*α, β, w, θ⟩
    p.circular.strength p.K = -α ∧
    ∀ t ∈ Ioo 0 fullTurn, t ≠ θ → (∀ s, ∀ x ∈ w.sites s, cis x ≠ cis t) →
      Tendsto (fun z => p.sourceMean z + α*(Complex.arg (z*cis (π-θ)) + (θ-π))) (𝓝[D] (cis t))
        (𝓝 (if t < θ
          then chi (dual κ)*t - 3*π*chi (dual κ)/2 - lam κ*(1 + w.cum .right t)
          else chi (dual κ)*t - 7*π*chi (dual κ)/2 + lam κ*(1 + w.cum .left (fullTurn-t)))) := by
  intro p
  have hl := lam_pos' hκ
  set p0 : ConeProfile := ⟨κ, period (dual κ), 0, w, θ⟩ with hp0
  have hc : p.c = κ-6-2*π*α/lam κ := by
    show (period (dual κ) - 2*π*α)/lam κ - 2 = _
    rw [sub_div, period_dual hκ, mul_div_cancel_right₀ _ hl.ne']; ring
  have hc0 : p0.c = κ-6 := by
    show period (dual κ)/lam κ - 2 = _
    rw [period_dual hκ, mul_div_cancel_right₀ _ hl.ne']; ring
  have hsq : Real.sqrt κ ≠ 0 := (Real.sqrt_pos.2 (by linarith : (0:ℝ) < κ)).ne'
  have hsq2 : Real.sqrt κ^2 = κ := Real.sq_sqrt (by linarith)
  have hlam : lam κ = π/Real.sqrt κ := rfl
  have hpi := Real.pi_ne_zero
  have htot : (p.circular.data.map fun q => q.2.1).sum = p.c := by
    have h : ∀ s, w.total s = ((w.atSide s).map fun z => z.2).sum := by
      intro s
      show ∑ i : Fin (w.atSide s).length, ((w.atSide s).get i).2 = _
      simp [← List.sum_ofFn]
    have hR : w.total .right = (w.right.map fun z => z.2).sum := h .right
    have hL : w.total .left = (w.left.map fun z => z.2).sum := h .left
    show ((w.right.map (fun z => (z.1,z.2,(0:ℤ))) ++ [(θ, p.c-w.total .left-w.total .right, (0:ℤ))] ++
      w.left.reverse.map (fun z => (fullTurn+z.1,z.2,(0:ℤ)))).map fun q => q.2.1).sum = _
    simp only [List.map_append, List.map_map, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, List.map_reverse, List.sum_reverse, Function.comp_def]
    rw [hR, hL]; ring
  have hstr : p.circular.strength p.K = -α := by
    have e : (∑ i, p.circular.ρ i) = p.c :=
      (get_sum p.circular.data fun q => q.2.1).trans htot
    show chi κ + (2 + ∑ i, p.circular.ρ i)/(2*Real.sqrt κ) = -α
    have hchi : chi κ = 2/Real.sqrt κ - Real.sqrt κ/2 := rfl
    rw [e, hc, hchi, hlam]
    field_simp
    rw [hsq2]; ring
  refine ⟨hstr, fun t ht htθ hmarks => ?_⟩
  have hft : fullTurn = 2*π := rfl
  have hdiff : ∀ z, p.sourceMean z = p0.sourceMean z + (π*α - α*θ - 2*α*(1 - z*cis (-θ)).arg) := by
    intro z
    have hC : p.C = p0.C - π*α := by
      show 3*period (dual κ)/4 + p.c*lam κ/2 = 3*period (dual κ)/4 + p0.c*lam κ/2 - π*α
      rw [hc, hc0]; field_simp; ring
    have key : ∀ q : ConeProfile, q.K = κ → q.word = w → q.closing = θ → ∀ z,
        q.sourceMean z = -(q.C - (0 +
          (((w.right.map fun e => e.2*e.1).sum + (q.c-w.total .left-w.total .right)*θ
            + (w.left.map fun e => e.2*(fullTurn+e.1)).sum)/2))/Real.sqrt κ
          - 2/Real.sqrt κ * (1 - z*cis (-0)).arg
          - ((w.right.map fun e => e.2/Real.sqrt κ * (1 - z*cis (-e.1)).arg).sum
            + (q.c-w.total .left-w.total .right)/Real.sqrt κ * (1 - z*cis (-θ)).arg
            + (w.left.map fun e => e.2/Real.sqrt κ * (1 - z*cis (-(fullTurn+e.1))).arg).sum)) := by
      intro q hK hwq hθq z
      have hsum : ∀ F : ℝ × ℝ × ℤ → ℝ, ∑ i : q.circular.Idx, F (q.circular.data.get i)
          = (w.right.map fun e => F (e.1,e.2,0)).sum + F (θ, q.c-w.total .left-w.total .right, 0)
            + (w.left.map fun e => F (fullTurn+e.1,e.2,0)).sum := by
        intro F
        refine (get_sum q.circular.data F).trans ?_
        show ((q.word.right.map (fun z => (z.1,z.2,(0:ℤ))) ++
            [(q.closing, q.c-q.word.total .left-q.word.total .right, (0:ℤ))] ++
            q.word.left.reverse.map (fun z => (fullTurn+z.1,z.2,(0:ℤ)))).map F).sum = _
        rw [hwq, hθq]
        simp only [List.map_append, List.map_map, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
          List.sum_nil, add_zero, List.map_reverse, List.sum_reverse, Function.comp_def]
      have hv : ∀ i : q.circular.Idx, q.circular.v i = (q.circular.data.get i).1 := by
        intro i
        have hz : (q.circular.data.get i).2.2 = 0 := by
          have := q.circular.data.get_mem i
          revert this
          generalize q.circular.data.get i = e
          intro he
          simp only [ConeProfile.circular, List.mem_append, List.mem_map, List.mem_reverse,
            List.mem_singleton] at he
          rcases he with (⟨z, _, rfl⟩ | rfl) | ⟨z, _, rfl⟩ <;> rfl
        have hw0 : q.circular.w = 0 := rfl
        simp only [CircleWord.v, CircleWord.gap, CircleWord.offset, CircleWord.turns, hz, hw0]
      show -(q.circular.harmonic q.K q.C z) = _
      unfold CircleWord.harmonic
      have hw0 : q.circular.w = 0 := rfl
      have e1 : (∑ i, q.circular.ρ i * q.circular.v i)
          = ∑ i : q.circular.Idx, (fun e => e.2.1*e.1) (q.circular.data.get i) :=
        Finset.sum_congr rfl fun i _ => by rw [hv]; rfl
      have e2 : (∑ i, q.circular.ρ i/Real.sqrt κ * (1 - z*cis (-q.circular.v i)).arg)
          = ∑ i : q.circular.Idx, (fun e => e.2.1/Real.sqrt κ * (1 - z*cis (-e.1)).arg) (q.circular.data.get i) :=
        Finset.sum_congr rfl fun i _ => by rw [hv]; rfl
      rw [hK, hw0, e1, e2, hsum fun e => e.2.1*e.1,
        hsum fun e => e.2.1/Real.sqrt κ * (1 - z*cis (-e.1)).arg]
    rw [key p rfl rfl rfl, key p0 rfl rfl rfl, hC, hc, hc0, hlam]
    field_simp
    ring
  have h0' := datum_lim κ θ w hκ h0 h1 hw hsR hsL t ht htθ hmarks
  have hclose := tendsto_arg_site (t := t) (v := θ) (hft ▸ ht) ⟨h0.le, by rw [← hft]; exact h1.le⟩ htθ
  obtain ⟨u, hu, hcis, hval⟩ : ∃ u ∈ Ioo (-π) π, cis t * cis (π-θ) = cis u ∧
      u = t-θ+π - (if t < θ then 0 else 2*π) := by
    have h2 := hft ▸ ht.2
    have h3 := ht.1
    rcases lt_or_gt_of_ne htθ with h | h
    · refine ⟨t-θ+π, ⟨by linarith [hft ▸ h1], by linarith⟩, ?_, by rw [ite_eq_left h]; ring⟩
      rw [cis_mul]; congr 1; ring
    · refine ⟨t-θ-π, ⟨by linarith, by linarith⟩, ?_, by rw [ite_eq_right (not_lt.2 h.le)]; ring⟩
      rw [cis_mul]
      unfold cis
      rw [show (((t+(π-θ) : ℝ)) : ℂ)*Complex.I = ((t-θ-π : ℝ) : ℂ)*Complex.I + 2*π*Complex.I by
        push_cast; ring, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have harg : (cis u).arg = u := by
    unfold cis
    rw [Complex.exp_mul_I]
    exact Complex.arg_cos_add_sin_mul_I ⟨hu.1, hu.2.le⟩
  have hcut : Tendsto (fun z => Complex.arg (z*cis (π-θ))) (𝓝[D] (cis t)) (𝓝 u) := by
    have hslit : cis t * cis (π-θ) ∈ Complex.slitPlane := by
      rw [hcis, Complex.mem_slitPlane_iff_arg, harg]
      exact ⟨hu.2.ne, Complex.exp_ne_zero _⟩
    have hc' : ContinuousAt (fun z => Complex.arg (z*cis (π-θ))) (cis t) :=
      ContinuousAt.comp (g := Complex.arg) (Complex.continuousAt_arg hslit) (by fun_prop)
    have := hc'.tendsto
    rw [hcis, harg] at this
    exact this.mono_left nhdsWithin_le_nhds
  have htot' := (h0'.add ((tendsto_const_nhds (x := π*α - α*θ)).sub (hclose.const_mul (2*α)))).add
    ((hcut.add_const (θ-π)).const_mul α)
  refine (htot'.congr' (Eventually.of_forall fun z => ?_)).trans_eq (congrArg 𝓝 ?_)
  · rw [hdiff z]
  · rw [hval]
    split_ifs <;> ring

end IGBlueprint.PrintedIV
