import IGBlueprint.Lib.N79_1FedRdr
import IGBlueprint.Lib.N79_1FedSid

/-!
# `follows_edge` of node 79.1: the mean of the disk field at the inner edge

`edgeMean`: the mean of the disk field of the reference, read in the strip with the change of `readHalf` (without its constant). `edgeMean_lim`:
at a height `y` which is no jump it tends to `leftHeight y`. `edgeMean_bound`: it is bounded near the edge.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N79_1Fed

open IGBlueprint IGBlueprint.QLines IGBlueprint.AnnularCut
open IGBlueprint.Lib.N79_1PosSta (jumps)

variable {I : AnnularCut} {p : PairParameters}

/-- The mean of the disk field of the reference. -/
def refMean (p : PairParameters) (I : AnnularCut) : ℂ → ℝ := (refWord p I).harmonic p.q (refC p)

/-- The mean of the disk field, read in the strip. -/
def edgeMean (p : PairParameters) (I : AnnularCut) (w : ℂ) : ℝ :=
  refMean p I (stubMap I w) + ((refWord p I).strength p.q * refArg I w - chi p.q * refTurn I w)

theorem ref_strength (hp : p.good) : (refWord p I).strength p.q = chi p.q + γ p := by
  have htot : (refWord p I).total = p.ρ := by
    change ∑ _i : Fin 1, p.ρ = p.ρ
    exact Fin.sum_univ_one _
  have hq : 0 < Real.sqrt p.q := Real.sqrt_pos.2 hp.1.1
  unfold CircleWord.strength γ fullTurn
  rw [htot]
  congr 1
  unfold PairParameters.ρ PairParameters.left PairParameters.right lam InteractingSLE.sleLambda
  field_simp
  ring

theorem refMean_bound (p : PairParameters) (I : AnnularCut) : ∃ B, ∀ z, |refMean p I z| ≤ B := by
  refine ⟨|refC p| + |((refRay I).w I.time + p.ρ * refForce I / 2) / Real.sqrt p.q| +
    |2 / Real.sqrt p.q| * π + |p.ρ / Real.sqrt p.q| * π, fun z => ?_⟩
  unfold refMean
  rw [collar_ref_eq]
  refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add (abs_sub _ _) ?_)) ?_)
  · rw [abs_mul]; exact mul_le_mul_of_nonneg_left (Complex.abs_arg_le_pi _) (abs_nonneg _)
  · rw [abs_mul]; exact mul_le_mul_of_nonneg_left (Complex.abs_arg_le_pi _) (abs_nonneg _)

/-- The mean is continuous at a point of the circle which is no mark. -/
theorem refMean_cont {β : ℝ} (h1 : (refRay I).w I.time - 2 * π < β) (h2 : β < (refRay I).w I.time)
    (hf : refForce I - (refRay I).w I.time ∈ Ioo (-(2 * π)) 0) (hβ : β ≠ refForce I) : ContinuousAt (refMean p I) (cis β) := by
  have hsl (c : ℝ) (h0 : β - c ≠ 0) (hl : -(2 * π) < β - c) (hr : β - c < 2 * π) :
      ContinuousAt (fun z : ℂ => (1 - z * cis (-c)).arg) (cis β) := by
    have e : cis β * cis (-c) = cis (β - c) := by
      unfold cis; rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hmem : 1 - cis β * cis (-c) ∈ Complex.slitPlane := by
      refine Or.inl ?_
      have hc : Real.cos (β - c) ≠ 1 := fun h => h0 ((Real.cos_eq_one_iff_of_lt_of_lt hl hr).1 h)
      have hre : (cis (β - c)).re = Real.cos (β - c) := Complex.exp_ofReal_mul_I_re _
      rw [e, Complex.sub_re, Complex.one_re, hre, sub_pos]
      exact lt_of_le_of_ne (Real.cos_le_one _) hc
    exact ContinuousAt.comp (g := Complex.arg) (Complex.continuousAt_arg hmem)
      (continuousAt_const.sub (continuousAt_id.mul continuousAt_const))
  have hA := hsl ((refRay I).w I.time) (sub_neg.2 h2).ne (by linarith) (by linarith [Real.two_pi_pos])
  have hB := hsl (refForce I) (sub_ne_zero.2 hβ) (by linarith [hf.2]) (by linarith [hf.1])
  have e1 : refMean p I = fun z => refC p -
      ((refRay I).w I.time + p.ρ * refForce I / 2) / Real.sqrt p.q -
      2 / Real.sqrt p.q * (1 - z * cis (-(refRay I).w I.time)).arg -
      p.ρ / Real.sqrt p.q * (1 - z * cis (-refForce I)).arg := by
    funext z; exact collar_ref_eq p I _ z
  rw [e1]
  exact (continuousAt_const.sub (continuousAt_const.mul hA)).sub (continuousAt_const.mul hB)

/-- The height and its linear part together have the period of the strip. -/
theorem height_period (p : PairParameters) (I : AnnularCut) (y : ℝ) (n : ℤ) :
    I.leftHeight p (y - n * (2 * π)) + γ p * (y - n * (2 * π)) = I.leftHeight p y + γ p * y := by
  have h0 : (2 * π) ≠ 0 := Real.two_pi_pos.ne'
  have hfl : ⌊(y - n * (2 * π) - I.driver) / fullTurn⌋ = ⌊(y - I.driver) / fullTurn⌋ - n := by
    rw [← Int.floor_sub_intCast]
    congr 1
    unfold fullTurn
    field_simp
    ring
  have ht : y - n * (2 * π) - fullTurn * ((⌊(y - I.driver) / fullTurn⌋ - n : ℤ) : ℝ) = y - fullTurn * (⌊(y - I.driver) / fullTurn⌋ : ℝ) := by
    unfold fullTurn; push_cast; ring
  have hg : γ p * (2 * π) = p.r := by unfold γ fullTurn; exact div_mul_cancel₀ _ h0
  unfold AnnularCut.leftHeight
  simp only [hfl, ht]
  push_cast
  linear_combination (-(n : ℝ)) * hg

theorem edge_filter (y : ℝ) (n : ℤ) : Tendsto (fun w : ℂ => w + ((-n : ℤ) * (2 * π) : ℝ) * Complex.I)
    (𝓝[I.openStrip] ((y : ℂ) * Complex.I)) (𝓝[I.openStrip] (((y - n * (2 * π) : ℝ) : ℂ) * Complex.I)) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have hc : Continuous fun w : ℂ => w + ((-n : ℤ) * (2 * π) : ℝ) * Complex.I := by fun_prop
    have h := (hc.tendsto ((y : ℂ) * Complex.I)).mono_left (nhdsWithin_le_nhds (s := I.openStrip))
    convert h using 2
    push_cast; ring
  · filter_upwards [self_mem_nhdsWithin] with w hw using (mem_add_period _).2 hw

theorem im_lim (y : ℝ) : Tendsto (fun w : ℂ => w.im) (𝓝[I.openStrip] ((y : ℂ) * Complex.I)) (𝓝 y) := by
  have h := (Complex.continuous_im.tendsto ((y : ℂ) * Complex.I)).mono_left (nhdsWithin_le_nhds (s := I.openStrip))
  simpa using h

/-- **The mean at the inner edge.** -/
theorem edgeMean_lim (hp : p.good) (hI : I.marked) (hs : I.separated) (ht : TipRead I) {y : ℝ} (hy : y ∉ jumps I) :
    Tendsto (edgeMean p I) (𝓝[I.openStrip] ((y : ℂ) * Complex.I)) (𝓝 (I.leftHeight p y)) := by
  obtain ⟨α, -, hαa, hαp, hαd, hF, hFt, ⟨-, -, -, hap, hal⟩, ⟨-, -, hbp, hbl⟩⟩ := ref_data hI ht
  have hS := (ref_read I hI ht).2.2.1
  have hsep : I.force - I.driver ∈ Ioo (0:ℝ) (2 * π) := hs
  set u : ℂ → ℝ := fun w => edgeMean p I w + γ p * w.im with hu
  have hper : ∀ (j : ℤ) (w : ℂ), w ∈ I.openStrip → u (w + (j * (2 * π) : ℝ) * Complex.I) = u w := by
    refine collar_periodic (m := I.modulus) fun w hw => ?_
    simp only [hu, edgeMean]
    rw [hS w hw, hap w hw, hbp w hw, ref_strength hp]
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one,
      Complex.ofReal_im, Complex.I_re, mul_zero, add_zero]
    ring
  set n : ℤ := ⌊(y - I.driver) / (2 * π)⌋ with hn
  set t := y - n * (2 * π) with htd
  have h1 := Int.floor_le ((y - I.driver) / (2 * π))
  have h2 := Int.lt_floor_add_one ((y - I.driver) / (2 * π))
  rw [← hn, le_div_iff₀ Real.two_pi_pos] at h1
  rw [← hn, div_lt_iff₀ Real.two_pi_pos] at h2
  have htl : I.driver < t := lt_of_le_of_ne (by linarith) fun h => hy ⟨n, Or.inl (by linarith)⟩
  have htr : t < I.driver + 2 * π := by linarith
  have htf : t ≠ I.force := fun h => hy ⟨n, Or.inr (by linarith)⟩
  have hβ1 : (refRay I).w I.time - 2 * π < α t := by rw [← hαd, ← hαp]; exact hαa htr
  have hβ2 : α t < (refRay I).w I.time := by rw [← hαd]; exact hαa htl
  have hβ3 : α t ≠ refForce I := by rw [hF]; exact fun h => htf (hαa.injective h)
  have hfm := (ref_force_mem hI ht).2 hs
  have hval : refMean p I (cis (α t)) = _ := collar_edge_value p I hp hβ1 hβ2 hfm hβ3
  have a1 := ((refMean_cont (p := p) hβ1 hβ2 hfm hβ3).tendsto.comp (hFt t))
  have a3 : Tendsto (refTurn I) (𝓝[I.openStrip] ((t : ℂ) * Complex.I)) (𝓝 (π + α t)) :=
    ((hbl t).add (hal t)).congr fun w => sub_add_cancel _ _
  have a4 : Tendsto u (𝓝[I.openStrip] ((t : ℂ) * Complex.I)) (𝓝 (I.leftHeight p t + γ p * t)) := by
    have h : Tendsto u (𝓝[I.openStrip] ((t : ℂ) * Complex.I)) _ :=
      (a1.add (((hal t).const_mul ((refWord p I).strength p.q)).sub (a3.const_mul (chi p.q)))).add ((im_lim (I := I) t).const_mul (γ p))
    have e := height_zero (p := p) (I := I) htl.le htr
    have hiff : refForce I < α t ↔ t < I.force := by rw [hF]; exact hαa.lt_iff_gt
    simp only [hiff] at hval
    have e2 : refMean p I (cis (α t)) + ((refWord p I).strength p.q * α t - chi p.q * (π + α t)) + γ p * t = I.leftHeight p t + γ p * t := by
      rw [hval, ref_strength hp]
      linear_combination -e
    rwa [e2] at h
  rw [htd, height_period p I y n] at a4
  have a5 : Tendsto u (𝓝[I.openStrip] ((y : ℂ) * Complex.I)) (𝓝 (I.leftHeight p y + γ p * y)) := by
    refine (a4.comp (edge_filter y n)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw using hper _ w hw
  have a6 := a5.sub ((im_lim (I := I) y).const_mul (γ p))
  rw [add_sub_cancel_right] at a6
  exact a6.congr fun w => by simp only [hu]; ring

/-- A continuous function on the strip with limits at the inner edge is bounded on compact sets which stay away from the outer edge. -/
theorem strip_bound {f : ℂ → ℝ} (hf : ContinuousOn f I.openStrip) {g : ℝ → ℝ} (h0 : 0 < I.modulus)
    (hl : ∀ y : ℝ, Tendsto f (𝓝[I.openStrip] ((y : ℂ) * Complex.I)) (𝓝 (g y))) {K : Set ℂ} (hK : IsCompact K)
    (hr : ∀ w ∈ K, 0 ≤ w.re ∧ w.re < I.modulus) : ∃ B, ∀ w ∈ K ∩ I.openStrip, |f w| ≤ B := by
  have hKA : K ⊆ closure I.openStrip := fun w hw => by
    have e : closure I.openStrip = Complex.re ⁻¹' Icc 0 I.modulus := by
      show closure (Complex.re ⁻¹' Ioo 0 I.modulus) = _
      rw [Complex.closure_preimage_re, closure_Ioo h0.ne]
    rw [e]; exact ⟨(hr w hw).1, (hr w hw).2.le⟩
  have hlim : ∀ w ∈ K, ∃ y, Tendsto f (𝓝[I.openStrip] w) (𝓝 y) := fun w hw => by
    rcases (hr w hw).1.eq_or_lt with h | h
    · have e : w = (w.im : ℂ) * Complex.I := Complex.ext (by simp [← h]) (by simp)
      rw [e]; exact ⟨_, hl _⟩
    · exact ⟨f w, hf w ⟨h, (hr w hw).2⟩⟩
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (continuousOn_extendFrom hKA hlim)
  refine ⟨B, fun w hw => ?_⟩
  have h3 := hB w hw.1
  rwa [extendFrom_eq (hKA hw.1) (hf w hw.2), Real.norm_eq_abs] at h3

theorem edgeMean_bound (p : PairParameters) (hI : I.marked) (ht : TipRead I) {K : Set ℂ} (hK : IsCompact K)
    (hr : ∀ w ∈ K, 0 ≤ w.re ∧ w.re < I.modulus) : ∃ B, ∀ w ∈ K ∩ I.openStrip, |edgeMean p I w| ≤ B := by
  obtain ⟨α, -, -, -, -, -, -, ⟨hac, -, -, -, hal⟩, ⟨hbL, -, -, hbl⟩⟩ := ref_data hI ht
  obtain ⟨B₀, h0⟩ := refMean_bound p I
  obtain ⟨B₁, h1⟩ := strip_bound hac hI.2.2.2.1 hal hK hr
  obtain ⟨B₂, h2⟩ := strip_bound (I := I) hbL.1 hI.2.2.2.1 (g := fun y => π + α y)
    (fun y => ((hbl y).add (hal y)).congr fun w => sub_add_cancel _ _) hK hr
  refine ⟨B₀ + (|(refWord p I).strength p.q| * B₁ + |chi p.q| * B₂), fun w hw => ?_⟩
  refine (abs_add_le _ _).trans (add_le_add (h0 _) ((abs_sub _ _).trans (add_le_add ?_ ?_)))
  · rw [abs_mul]; exact mul_le_mul_of_nonneg_left (h1 w hw) (abs_nonneg _)
  · rw [abs_mul]; exact mul_le_mul_of_nonneg_left (h2 w hw) (abs_nonneg _)

end IGBlueprint.Lib.N79_1Fed
