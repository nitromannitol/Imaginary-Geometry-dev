import IGBlueprint.Lib.N79_1CmnInnPts

/-!
# Node 79.1, `InnerEdge`: the edge values of the word of a cut

The computation is the one of `QLines.collar_equivalent`, here for every marked cut, separated or not.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.AnnularCut
open IGBlueprint.QMarkov IGBlueprint.QLines
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1CmnInn

open N79_2 (strip logMap logMap_props)

theorem edge_value (p : PairParameters) (I : AnnularCut) (hp : p.good) {β : ℝ}
    (h1 : (refRay I).w I.time - 2 * π < β) (h2 : β < (refRay I).w I.time)
    (hf : refForce I - (refRay I).w I.time ∈ Icc (-(2 * π)) 0) (hβ : β ≠ refForce I) :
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

/-- the mean of the word against the mean of the cut, read in the strip -/
def gapFun (p : PairParameters) (I : AnnularCut) (w : ℂ) : ℝ :=
  I.regularMean p w - AnnularCut.γ p * w.im - (refWord p I).strength p.q * refArg I w + chi p.q * refTurn I w -
    (refWord p I).harmonic p.q (π * chi p.q / 2 - p.ρ * lam p.q / 2) (stubMap I w)

theorem ref_strength (p : PairParameters) (I : AnnularCut) (hp : p.good) :
    (refWord p I).strength p.q = chi p.q + AnnularCut.γ p := by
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

theorem stub_turn {I : AnnularCut} (j : ℤ) (w : ℂ) : stubMap I (w + (j * (2 * π) : ℝ) * Complex.I) = stubMap I w := by
  have e : I.logPoint (w + (j * (2 * π) : ℝ) * Complex.I) = I.logPoint w := by
    unfold AnnularCut.logPoint
    have e1 : w + (j * (2 * π) : ℝ) * Complex.I - (I.modulus : ℂ) = (w - I.modulus) + j * (2 * π * Complex.I) := by push_cast; ring
    rw [e1, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  show value ((refRay I).j I.time (I.logPoint _)) = value ((refRay I).j I.time (I.logPoint _))
  rw [e]

/-- **At the inner edge the word of a cut has the boundary values of the mean of the cut**, uniformly. -/
theorem gap_uniform (p : PairParameters) (I : AnnularCut) (hp : p.good) (hI : I.marked) (ht : TipRead I) :
    (∀ (j : ℤ) (w : ℂ), w ∈ strip I.modulus → gapFun p I (w + (j * (2 * π) : ℝ) * Complex.I) = gapFun p I w) ∧
      ∀ ε > 0, ∃ δ > 0, ∀ w ∈ strip I.modulus, w.re < δ → |gapFun p I w| < ε := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  have hsopen : IsOpen (strip I.modulus) := (isOpen_Ioo (a := (0 : ℝ)) (b := I.modulus)).preimage Complex.continuous_re
  have hmemj (j : ℤ) (w : ℂ) (hw : w ∈ strip I.modulus) : w + (j * (2 * π) : ℝ) * Complex.I ∈ strip I.modulus := by
    simpa [N79_2.strip] using hw
  obtain ⟨hr1, hr2, -, -, -, -, -, -, -⟩ := ref_read I hI ht
  have hstrip : I.openStrip = strip I.modulus := rfl
  rw [hstrip] at hr1 hr2
  obtain ⟨α, -, hαa, hαp, hαd, hFα, hFt, ⟨hac, -, hah, hap, haα⟩, hbl, hbh, hbp, hbπ⟩ := ref_data hI ht
  have hSj (j : ℤ) (w : ℂ) (_ : w ∈ strip I.modulus) : stubMap I (w + (j * (2 * π) : ℝ) * Complex.I) = stubMap I w := stub_turn j w
  set M := (refWord p I).harmonic p.q (π * chi p.q / 2 - p.ρ * lam p.q / 2) with hMdef
  have hMh : InnerProductSpace.HarmonicOnNhd M (Metric.ball 0 1) := collar_ref_harmonic p I
  have hu := (AnnularCut.harmonicCylinder_iff p I _).1 (AnnularCut.regularMean_spec p hI)
  have hs' := ref_strength p I hp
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
  have hfm := (ref_force_mem hI ht).1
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
    have hβ1 : (refRay I).w I.time - 2 * π < α t := by
      rw [← hαd, ← hαp]; exact hαa htr
    have hβ2 : α t < (refRay I).w I.time := by
      rw [← hαd]; exact hαa htl
    have hβ3 : α t ≠ refForce I := by
      rw [hFα]; exact fun h => htf (hαa.injective h)
    have hval := edge_value p I hp hβ1 hβ2 hfm hβ3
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
  exact ⟨hup, collar_uniform hm hup hall⟩

end IGBlueprint.Lib.N79_1CmnInn
