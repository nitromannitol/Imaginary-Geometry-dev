import IGBlueprint.Lib.N36_3CutRead
import IGBlueprint.Lib.N36_3CutPhi
import IGBlueprint.Lib.N33_1FinDsk
import IGBlueprint.Lib.N35_3FinRebTop
import IGBlueprint.Lib.N35_3FinStpKer
import IGBlueprint.Lib.N35_3FinStpWord

/-!
# Node 36.3: the bare branch to a second target after the cut

`restart_bare`: at a stopping time of a branch at which the gap of the force mark lies in
`(0, 2π)`, the rest of the branch, turned, is the bare branch of the turned field.
`change_field`: the change of the target carries the field after the cut of the first branch to the
field after the stop of the second branch.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory Metric
open scoped Real NNReal ENNReal Classical

namespace IGBlueprint.Lib.N36_3

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N35_3 IGBlueprint.Lib.N35_3.Reb
  IGBlueprint.Lib.N21_1Pair

theorem rotField_rotField (c₁ k₁ c₂ k₂ : ℝ) (F : DiskField) :
    rotField c₁ k₁ (rotField c₂ k₂ F) = rotField (c₁ + c₂) (k₁ + k₂) F := by
  have hd (e : ℝ) : DifferentiableOn ℂ (fun z => cis (-e) * z) (points dWin) :=
    (differentiable_id.const_mul _).differentiableOn
  have hi (e : ℝ) : InjOn (fun z => cis (-e) * z) (points dWin) := by
    intro a _ b _ h
    have h2 := congrArg (fun z => cis e * z) h
    simpa only [cis_mul_neg] using h2
  have hm (e : ℝ) : MapsTo (fun z => cis (-e) * z) (points dWin) (points dWin) :=
    fun z hz => mem_dWin.2 (rot_mem (mem_dWin.1 hz))
  unfold rotField
  rw [N4_6FieldCompose.pullAdd_comp (hd c₂) (hi c₂) (hm c₂) continuousOn_const (hd c₁) (hi c₁)
    (hm c₁) continuousOn_const]
  refine N14_1.pullAdd_congrOn (fun z _ => ?_) (fun z _ => ?_) F
  · show cis (-c₂) * (cis (-c₁) * z) = cis (-(c₁ + c₂)) * z
    rw [neg_add, cadd]
    ring
  · show k₂ + k₁ = k₁ + k₂
    ring

/-! ## The change of target at time zero -/

theorem targetArg {v u : ℂ} (hv : v ∈ H) (hu : u ∈ H) {d : ℂ} (hd : d ∈ D) :
    marg35 (ang0 v u) (cen0 v u) d - 2 * (1 - mob35 (ang0 v u) (cen0 v u) d).arg =
      -(2 * (1 - d).arg) := by
  set θ := ang0 v u with hθ
  set c := cen0 v u with hc
  set a := tgt v u with ha
  have haD : a ∈ D := tgt_mem hv hu
  have hcD : c ∈ D := cen0_mem hv hu
  set E : ℝ → ℝ := fun t => θ - 2 * (1 + star c * ((t : ℂ) * d)).arg
    - 2 * (1 - mob35 θ c ((t : ℂ) * d)).arg + 2 * (1 - (t : ℂ) * d).arg with hE
  have hD (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : (t : ℂ) * d ∈ D := by
    rw [mem_D, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
    have h1 := mem_D.1 hd
    nlinarith [ht.2, norm_nonneg d]
  have hslit {w : ℂ} (hw : w ∈ D) : 1 - w ∈ Complex.slitPlane := by
    have h1 := sub_slit (d := 1) (c := star w) (by rw [mem_D, norm_star]; exact mem_D.1 hw)
      norm_one.le
    rwa [star_star, mul_one] at h1
  have hslit' {w : ℂ} (hw : w ∈ D) : 1 + star c * w ∈ Complex.slitPlane := by
    have h1 := sub_slit (neg_mem hcD) (mem_D.1 hw).le
    rwa [star_neg, neg_mul, sub_neg_eq_add] at h1
  have hmob : ContinuousOn (fun t : ℝ => mob35 θ c ((t : ℂ) * d)) (Icc 0 1) := by
    intro t ht
    exact ((hasDerivAt_mob hcD (mem_D.1 (hD t ht)).le).continuousAt.comp
      (f := fun t : ℝ => (t : ℂ) * d)
      (Complex.continuous_ofReal.mul continuous_const).continuousAt).continuousWithinAt
  have hEc : ContinuousOn E (Icc 0 1) := by
    have htd : Continuous fun t : ℝ => (t : ℂ) * d :=
      Complex.continuous_ofReal.mul continuous_const
    have h1 : ContinuousOn (fun t : ℝ => (1 + star c * ((t : ℂ) * d)).arg) (Icc 0 1) := by
      intro t ht
      exact ((Complex.continuousAt_arg (hslit' (hD t ht))).comp
        (f := fun t : ℝ => 1 + star c * ((t : ℂ) * d))
        (continuous_const.add (continuous_const.mul htd)).continuousAt).continuousWithinAt
    have h2 : ContinuousOn (fun t : ℝ => (1 - mob35 θ c ((t : ℂ) * d)).arg) (Icc 0 1) := by
      intro t ht
      exact ContinuousAt.comp_continuousWithinAt (f := fun t : ℝ => 1 - mob35 θ c ((t : ℂ) * d))
        (g := Complex.arg) (Complex.continuousAt_arg (hslit (mob_lt hcD (hD t ht))))
        (continuousWithinAt_const.sub (hmob t ht))
    have h3 : ContinuousOn (fun t : ℝ => (1 - (t : ℂ) * d).arg) (Icc 0 1) := by
      intro t ht
      exact ((Complex.continuousAt_arg (hslit (hD t ht))).comp
        (f := fun t : ℝ => 1 - (t : ℂ) * d)
        (continuous_const.sub htd).continuousAt).continuousWithinAt
    exact ((continuousOn_const.sub (continuousOn_const.mul h1)).sub
      (continuousOn_const.mul h2)).add (continuousOn_const.mul h3)
  have hP0 : 1 - a ≠ 0 := Complex.slitPlane_ne_zero (hslit haD)
  have hθa : cis θ = (1 - a) ^ 2 / ((‖1 - a‖ ^ 2 : ℝ) : ℂ) := by
    rw [show θ = 2 * (1 - a).arg from rfl]
    exact cis_two_arg_sq hP0
  have hca : cis θ * c = a := by
    rw [show c = cis (-θ) * a from rfl]
    exact cis_mul_neg _ _
  have hcis : ∀ t ∈ Icc (0 : ℝ) 1, cis (E t) = 1 := by
    intro t ht
    set z := (t : ℂ) * d with hz
    have hzD : z ∈ D := hD t ht
    set M := 1 + star c * z with hM
    set A := 1 - z with hA
    set B := 1 - mob35 θ c z with hB
    have hM0 : M ≠ 0 := Complex.slitPlane_ne_zero (hslit' hzD)
    have hA0 : A ≠ 0 := Complex.slitPlane_ne_zero (hslit hzD)
    have hB0 : B ≠ 0 := Complex.slitPlane_ne_zero (hslit (mob_lt hcD hzD))
    have hPs : star (1 - a) ≠ 0 := star_ne_zero.2 hP0
    have hPP : (((‖1 - a‖ ^ 2 : ℝ)) : ℂ) = (1 - a) * star (1 - a) := by
      rw [Complex.star_def, Complex.mul_conj']
      push_cast
      ring
    have hθ' : cis θ = (1 - a) / star (1 - a) := by
      rw [hθa, hPP]
      field_simp
    have hcs : star c = cis θ * star a := by
      have h1 : c = cis (-θ) * a := rfl
      have h2 : star (cis (-θ)) = cis θ := by
        unfold cis
        rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
        push_cast
        ring_nf
      rw [h1, star_mul', h2]
    have hBM : B = (1 - a) * A / M := by
      have h1 : mob35 θ c z = cis θ * (z + c) / M := by
        unfold mob35
        rw [hM]
        ring
      have h2 : M - cis θ * (z + c) = (1 - a) * A := by
        have h3 : cis θ * (z + c) = cis θ * z + a := by rw [mul_add, hca]
        have h4 : star c - cis θ = a - 1 := by
          have h5 : cis θ * star (1 - a) = 1 - a := by
            rw [hθ']
            field_simp
          rw [star_sub, star_one] at h5
          rw [hcs]
          linear_combination -h5
        rw [h3, hM, hA]
        linear_combination z * h4
      rw [hB, h1, ← h2]
      field_simp
    have hs : cis (E t) = cis θ * (cis (2 * M.arg))⁻¹ * (cis (2 * B.arg))⁻¹ * cis (2 * A.arg) := by
      have : E t = θ + -(2 * M.arg) + -(2 * B.arg) + 2 * A.arg := by
        simp only [hE, ← hz, ← hM, ← hB, ← hA]
        ring
      rw [this, cadd, cadd, cadd, cneg, cneg]
    have hn {w : ℂ} (hw : w ≠ 0) : ((‖w‖ : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hw)
    have hPn := hn hP0
    have hAn := hn hA0
    have hMn := hn hM0
    have hBn : ‖B‖ = ‖1 - a‖ * ‖A‖ / ‖M‖ := by rw [hBM, norm_div, norm_mul]
    rw [hs, hθa, cis_two_arg_sq hA0, cis_two_arg_sq hB0, cis_two_arg_sq hM0, hBn, hBM]
    push_cast
    field_simp
  have h0 : E 0 = 0 := by
    have h1 : mob35 θ c 0 = a := by rw [mob_zero, hca]
    have h2 : θ = 2 * (1 - a).arg := rfl
    simp only [hE, Complex.ofReal_zero, zero_mul, mul_zero, add_zero, sub_zero, Complex.arg_one,
      h1]
    linarith
  have h1 := const_of_cis isPreconnected_Icc hEc hcis (left_mem_Icc.2 zero_le_one)
    (right_mem_Icc.2 zero_le_one)
  rw [h0] at h1
  have h2 : E 1 = θ - 2 * (1 + star c * d).arg - 2 * (1 - mob35 θ c d).arg + 2 * (1 - d).arg := by
    simp only [hE, Complex.ofReal_one, one_mul]
  rw [h2] at h1
  unfold marg35
  linarith

theorem target_zero {u y : ℂ} (hu : u ∈ H) (hy : y ∈ H) (K : ℝ) (h : HField) :
    diskTargetField K y h = coordField dWin (mob35 (ang0 u y) (cen0 u y))
      (marg35 (ang0 u y) (cen0 u y)) (chi K) (diskTargetField K u h) := by
  have hcD : cen0 u y ∈ D := cen0_mem hu hy
  obtain ⟨a1, a2, a3, -⟩ := chart_hyp hu K
  obtain ⟨b1, b2, b3, -⟩ := mob_hyp (θ := ang0 u y) hcD K
  have ha : ContinuousOn (fun z : ℂ => π / 2 - 2 * (1 - z).arg) (points dWin) := by
    rw [show points dWin = D from
      (show interior D = D from (Metric.isOpen_ball (x := (0:ℂ)) (ε := 1)).interior_eq)]
    exact IGBlueprint.Lib.N33_1Fin.continuousOn_turn
  have hb : ContinuousOn (marg35 (ang0 u y) (cen0 u y)) (points dWin) := by
    rw [show points dWin = D from
      (show interior D = D from (Metric.isOpen_ball (x := (0:ℂ)) (ε := 1)).interior_eq)]
    refine continuousOn_const.sub (continuousOn_const.mul fun d hd => ?_)
    have h1 := sub_slit (neg_mem hcD) (mem_D.1 hd).le
    rw [star_neg, neg_mul, sub_neg_eq_add] at h1
    exact (ContinuousAt.comp (f := fun d => 1 + star (cen0 u y) * d) (g := Complex.arg)
      (Complex.continuousAt_arg h1)
      (continuous_const.add (continuous_const.mul continuous_id)).continuousAt).continuousWithinAt
  have hj : EqOn (localCoord (diskToHalf u) ∘ mob35 (ang0 u y) (cen0 u y))
      (localCoord (diskToHalf y)) (points dWin) := by
    intro z hz
    have h1 := base_map hu hy (mem_D.1 (mem_dWin.1 hz)).le
    exact (congrArg value h1).symm
  have hc : EqOn (fun z => (π / 2 - 2 * (1 - mob35 (ang0 u y) (cen0 u y) z).arg)
      + marg35 (ang0 u y) (cen0 u y) z) (fun z => π / 2 - 2 * (1 - z).arg) (points dWin) := by
    intro z hz
    have h1 := targetArg hu hy (mem_dWin.1 hz)
    show (π / 2 - 2 * (1 - mob35 (ang0 u y) (cen0 u y) z).arg)
      + marg35 (ang0 u y) (cen0 u y) z = π / 2 - 2 * (1 - z).arg
    linarith
  unfold diskTargetField
  exact (N14_1.coordField_comp_on (chi K) a1 a2 a3 ha b1 b2 b3 hb hj hc h).symm

/-! ## The algebra of the change of target after the cut -/

/-- The point of the half plane whose disk coordinate from `u` is `a`. -/
theorem tgt_dh {u a : ℂ} (hu : u ∈ H) (ha : a ∈ D) : tgt u (N33_1Fin.dh u a) = a := by
  have h1 : a ≠ 1 := by
    intro h
    rw [h, mem_D, norm_one] at ha
    exact lt_irrefl _ ha
  have h2 := backDisk_diskToHalf (u := u) hu (mem_D.1 ha).le
  rw [show diskToHalf u (pt a) = pt (N33_1Fin.dh u a) from if_neg h1] at h2
  exact h2

/-- The bare word of a second target is the pull of the bare word of the first. -/
theorem bare_pull {u y : ℂ} (hu : u ∈ H) (hy : y ∈ H) (K : ℝ) {b : ℝ}
    (hw : (Word.bare.circular K u).w = b) :
    lift35 (ang0 u y) (cen0 u y) b ∈ Ioo 0 (2 * π) ∧
      Word.bare.circular K y =
        Word.bare.circular K (cis (lift35 (ang0 u y) (cen0 u y) b / 2)) := by
  have h1 : (Word.bare.circular K y).w = lift35 (ang0 u y) (cen0 u y) b := by
    rw [circ_pull hu hy Word.bare K, ← hw]
    rfl
  have h2 : (Word.bare.circular K y).w = 2 * y.arg := by
    show 2 * (y - ((0 : ℝ) : ℂ)).arg = 2 * y.arg
    rw [Complex.ofReal_zero, sub_zero]
  have h3 := arg_mem hy
  have h4 : lift35 (ang0 u y) (cen0 u y) b = 2 * y.arg := h1.symm.trans h2
  refine ⟨⟨by rw [h4]; linarith [h3.1], by rw [h4]; linarith [h3.2]⟩, ?_⟩
  have h5 : (cis (y.arg)).arg = y.arg := by
    unfold cis
    rw [Complex.arg_exp_mul_I, toIocMod_eq_self]
    exact ⟨by linarith [Real.pi_pos, h3.1], by linarith [Real.pi_pos, h3.2]⟩
  rw [h4, show 2 * y.arg / 2 = y.arg by ring, circular_bare, circular_bare]
  rw [Complex.ofReal_zero, sub_zero, sub_zero, h5]

theorem change_field {K b W θ C C0 : ℝ} (hK0 : 0 < K) {c u y : ℂ} (hc : c ∈ D) (hu : u ∈ H) (hy : y ∈ H)
    (h : HField) (F : DiskField)
    (hT : diskTargetField K u h = rotField b (-(b * (K - 4) / (2 * Real.sqrt K)))
      (rotField (-W) (C - C0 + W * (K - 4) / (2 * Real.sqrt K)) F))
    (htgt : tgt u y = cis (b - W) * mob35 θ c 0) :
    let β := lift35 (ang0 u y) (cen0 u y) b
    let W2 := lift35 θ c W
    diskTargetField K y h = rotField β (-(β * (K - 4) / (2 * Real.sqrt K)))
      (rotField (-W2) (C - C0 + W2 * (K - 4) / (2 * Real.sqrt K))
        (coordField dWin (mob35 θ c) (marg35 θ c) (chi K) F)) ∧
    W2 + 2 * π - lift35 θ c (W + 2 * π - b) = β ∧
      ∀ z : ℂ, cis (W - b) * mob35 (ang0 u y) (cen0 u y) z = mob35 θ c (cis (W2 - β) * z) := by
  intro β W2
  set θ0 := ang0 u y with hθ0
  set c0 := cen0 u y with hc0
  set a := tgt u y with ha
  have haD : a ∈ D := tgt_mem hu hy
  have hc0D : c0 ∈ D := cen0_mem hu hy
  have haa : a = cis (b - W + θ) * c := by
    rw [htgt, mob_zero, ← mul_assoc, ← cadd]
  set Z := 1 - star c * cis (W - θ) with hZ
  have hconj (x : ℝ) : (starRingEnd ℂ) (cis x) = cis (-x) := by
    unfold cis
    rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    ring_nf
  have hZ0 : 1 - star c0 * cis (b - θ0) = Z := by
    have h1 : star c0 = cis θ0 * star a := by
      rw [show c0 = cis (-θ0) * a from rfl, star_mul', Complex.star_def, hconj, neg_neg]
    have h2 : star a = cis (-(b - W + θ)) * star c := by
      rw [haa, star_mul', Complex.star_def, hconj]
    have h3 : cis θ0 * cis (-(b - W + θ)) * cis (b - θ0) = cis (W - θ) := by
      rw [← cadd, ← cadd]
      congr 1
      ring
    rw [h1, h2, hZ, ← h3]
    ring
  have hβ : β = b - θ0 - 2 * Z.arg := by
    show b - θ0 - 2 * (1 - star c0 * cis (b - θ0)).arg = _
    rw [hZ0]
  have hW2 : W2 = W - θ - 2 * Z.arg := rfl
  have hθ0eq : θ0 = θ + b - W + W2 - β := by
    rw [hβ, hW2]
    ring
  have hc0eq : c0 = cis (β - W2) * c := by
    rw [show c0 = cis (-θ0) * a from rfl, haa, ← mul_assoc, ← cadd]
    congr 2
    rw [hθ0eq]
    ring
  have hrot (z : ℂ) : cis (W - b) * mob35 θ0 c0 z = mob35 θ c (cis (W2 - β) * z) := by
    set e := cis (β - W2) with he
    have hei : cis (W2 - β) = e⁻¹ := by
      rw [he, ← cneg, neg_sub]
    have he0 : e ≠ 0 := cne _
    have hes : star e = e⁻¹ := by
      rw [he, Complex.star_def, hconj, cneg]
    have h1 : cis (W - b) * cis θ0 * e = cis θ := by
      rw [he, ← cadd, ← cadd]
      congr 1
      rw [hθ0eq]
      ring
    have h2 : 1 + star c0 * z = 1 + star c * (e⁻¹ * z) := by
      rw [hc0eq, star_mul', hes]
      ring
    have h3 : z + c0 = e * (e⁻¹ * z + c) := by
      rw [hc0eq, mul_add, ← mul_assoc, mul_inv_cancel₀ he0, one_mul]
    unfold mob35
    rw [h2, hei, h3, ← h1]
    ring
  have hmarg (z : ℂ) : marg35 θ0 c0 z = θ0 - θ + marg35 θ c (cis (W2 - β) * z) := by
    have h2 : star c0 * z = star c * (cis (W2 - β) * z) := by
      rw [hc0eq, star_mul', Complex.star_def, hconj, neg_sub]
      ring
    unfold marg35
    rw [h2]
    ring
  refine ⟨?_, ?_, hrot⟩
  swap
  · have h1 : lift35 θ c (W + 2 * π - b) =
        (W - b) - θ - 2 * (1 - star c * cis (W - b - θ)).arg + 2 * π := by
      rw [show W + 2 * π - b = (W - b) + 2 * π by ring, lift_turn]
      rfl
    have h2 : 1 - a = (starRingEnd ℂ) (1 - star c * cis (W - b - θ)) := by
      have h3 : cis (-(W - b - θ)) = cis (b - W + θ) := by
        congr 1
        ring
      rw [map_sub, map_one, map_mul, Complex.star_def, Complex.conj_conj, hconj, h3, haa]
      ring
    have h4 : θ0 = -(2 * (1 - star c * cis (W - b - θ)).arg) := by
      have h5 : (1 - star c * cis (W - b - θ)).arg ≠ π := by
        have h8 : ‖cis (W - b - θ)‖ ≤ 1 := by
          have h9 := ncis (W - b - θ) (z := 1)
          rw [mul_one, norm_one] at h9
          exact h9.le
        have h6 := arg_half hc h8
        intro h7
        rw [h7, abs_of_pos Real.pi_pos] at h6
        linarith [Real.pi_pos]
      show 2 * (1 - a).arg = _
      rw [h2, Complex.arg_conj, if_neg h5]
      ring
    rw [h1, hβ, hW2, h4]
    ring
  have hχ : chi K = -((K - 4) / (2 * Real.sqrt K)) := by
    have hs : 0 < Real.sqrt K := Real.sqrt_pos.2 hK0
    unfold chi QuantumZipper.chiC
    field_simp
    rw [Real.sq_sqrt hK0.le]
    ring
  have hd (e : ℝ) : DifferentiableOn ℂ (fun z => cis (-e) * z) (points dWin) :=
    (differentiable_id.const_mul _).differentiableOn
  have hi (e : ℝ) : InjOn (fun z => cis (-e) * z) (points dWin) := by
    intro x _ x' _ h
    have h2 := congrArg (fun z => cis e * z) h
    simpa only [cis_mul_neg] using h2
  have hm (e : ℝ) : MapsTo (fun z => cis (-e) * z) (points dWin) (points dWin) :=
    fun z hz => mem_dWin.2 (rot_mem (mem_dWin.1 hz))
  obtain ⟨m1, m2, m3, m4⟩ := mob_hyp (θ := θ) hc K
  obtain ⟨n1, n2, n3, n4⟩ := mob_hyp (θ := θ0) hc0D K
  rw [target_zero hu hy K h, ← hθ0, ← hc0, hT, rotField_rotField, rotField_rotField]
  unfold rotField coordField
  rw [N4_6FieldCompose.pullAdd_comp (hd _) (hi _) (hm _) continuousOn_const n1 n2 n3 n4,
    N4_6FieldCompose.pullAdd_comp m1 m2 m3 m4 (hd _) (hi _) (hm _) continuousOn_const]
  refine N14_1.pullAdd_congrOn (fun z _ => ?_) (fun z _ => ?_) F
  · show cis (-(b + -W)) * mob35 θ0 c0 z = mob35 θ c (cis (-(β + -W2)) * z)
    rw [show -(b + -W) = W - b by ring, show -(β + -W2) = W2 - β by ring]
    exact hrot z
  · show -(b * (K - 4) / (2 * Real.sqrt K)) + (C - C0 + W * (K - 4) / (2 * Real.sqrt K))
        + -chi K * marg35 θ0 c0 z =
      -chi K * marg35 θ c (cis (-(β + -W2)) * z) +
        (-(β * (K - 4) / (2 * Real.sqrt K)) + (C - C0 + W2 * (K - 4) / (2 * Real.sqrt K)))
    rw [show -(β + -W2) = W2 - β by ring, hmarg, hχ, hθ0eq]
    ring

/-! ## The restart into a bare branch -/

/-- The sample of the force word, turned by `β`, is the bare branch of its turned field. -/
theorem force_sample {K β : ℝ} (hK : 4 < K) (hβ : β ∈ Ioo 0 (2 * π)) :
    ∀ᵐ z ∂diskK K 0 (Word.bare.diskConstant K (cis (β / 2))) (forceWord K (2 * π - β)),
      let rb := jointDisk K 0 ((Word.bare.diskConstant K (cis (β / 2)),
        Word.bare.circular K (cis (β / 2))),
        rotField β (-(β * (K - 4) / (2 * Real.sqrt K))) z.2)
      z.1 ∈ RadTransfer.Cont ∧ rb ∈ RadTransfer.Cont ∧ rb.life = ⊤ ∧
        (∀ t, rb.W t = z.1.W t + β) ∧ ∀ t, rb.V 1 t = z.1.V 0 t + β := by
  have hK0 : 0 < K := by linarith
  set u := cis (β / 2) with hudef
  have hu : u ∈ H := cis_half_mem hβ.1 hβ.2
  set ab := Word.bare.circular K u with habdef
  set C := Word.bare.diskConstant K u with hC
  obtain ⟨hab, -, -, -, hlawb, haeb⟩ :=
    N35_3.interiorGraph_of_branching hK (bare_branching K hK) hu
  set μb := Word.bare.field K with hμb
  set Xb := fun h => (radialTarget K .bare u h, diskTargetField K u h) with hXbdef
  have hXbm : AEMeasurable Xb μb := hlawb.1
  have hPb : μb.map Xb = diskK K 0 C ab := hlawb.2
  have habw : ab.w = β := bare_start K hβ.1 hβ.2
  have hd : 2 * π - β ∈ Icc (0 : ℝ) (2 * π) := ⟨by linarith [hβ.2], by linarith [hβ.1]⟩
  have habgap : ab.gap (jbare K u) = 2 * π - β := by
    have h1 : ab.gap (jbare K u) = fullTurn + 2 * π * (((0 : ℤ)) : ℝ) - ab.w := rfl
    rw [h1, habw]
    unfold fullTurn
    push_cast
    ring
  obtain ⟨hbt, hbρ⟩ := bare_marks K u
  have hk := kernel_force (C := C) (C' := C) hK hd hab (jbare K u) habgap hbt hbρ
  set s := forceShift K K (2 * π - β) C C ab.w with hsdef
  have hs : s = β * (K - 4) / (2 * Real.sqrt K) := by
    rw [hsdef, forceShift_eq, habw]
    ring
  set Ψ : DiskPair → DiskPair := fun x =>
    (turnRadial (forceWord K (2 * π - β)) ab (-ab.w) (fun _ => jbare K u) x.1,
      rotField (-ab.w) s x.2) with hΨdef
  have hΨm : Measurable Ψ := ((measurable_turnRadial _ _ _ _).comp measurable_fst).prodMk
    ((measurable_rotField _ _).comp measurable_snd)
  set Z : DiskPair → Radial := fun z => jointDisk K 0 ((C, ab),
    rotField β (-(β * (K - 4) / (2 * Real.sqrt K))) z.2) with hZ
  have hZm : Measurable Z := (N35_3.jointDisk_spec K hK0).1.comp
    (measurable_const.prodMk ((measurable_rotField _ _).comp measurable_snd))
  have hlm : Measurable fun r : Radial => r.life :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp RadTransfer.measurable_obs))
  set S : Set DiskPair := {z | z.1 ∈ RadTransfer.Cont ∧ Z z ∈ RadTransfer.Cont ∧
    (Z z).life = ⊤ ∧ (∀ q : ℚ, (Z z).W (q : ℝ).toNNReal = z.1.W (q : ℝ).toNNReal + β) ∧
    ∀ q : ℚ, (Z z).V 1 (q : ℝ).toNNReal = z.1.V 0 (q : ℝ).toNNReal + β} with hSdef
  have hSm : MeasurableSet S := by
    simp only [hSdef, setOf_and, setOf_forall]
    refine (measurable_fst RadTransfer.measurableSet_cont).inter
      ((hZm RadTransfer.measurableSet_cont).inter
      (((hlm.comp hZm) (measurableSet_singleton ⊤)).inter
      ((MeasurableSet.iInter fun q => ?_).inter (MeasurableSet.iInter fun q => ?_))))
    · exact measurableSet_eq_fun ((RadTransfer.measurable_W _).comp hZm)
        (((RadTransfer.measurable_W _).comp measurable_fst).add_const _)
    · exact measurableSet_eq_fun ((RadTransfer.measurable_V _ _).comp hZm)
        (((RadTransfer.measurable_V _ _).comp measurable_fst).add_const _)
  have hQS : ∀ᵐ z ∂diskK K 0 C (forceWord K (2 * π - β)), z ∈ S := by
    rw [hk, ← hPb, AEMeasurable.map_map_of_aemeasurable hΨm.aemeasurable hXbm]
    refine (ae_map_iff (p := fun z => z ∈ S) (hΨm.comp_aemeasurable hXbm) hSm).2 ?_
    have hL : DiskKernels K 0 C (diskK K 0 C) :=
      Classical.epsilon_spec (exists_diskKernels_all K 0 C hK0)
    have hcont : ∀ᵐ h ∂μb, radialTarget K .bare u h ∈ RadTransfer.Cont := by
      have h1 : ∀ᵐ x ∂diskK K 0 C ab, x.1 ∈ RadTransfer.Cont := by
        obtain ⟨hcoup, -⟩ := hL.2 ab hab.1
        rw [zero_div] at hcoup
        have h2 : ∀ᵐ r ∂radial K 0 ab, r ∈ RadTransfer.Cont := by
          filter_upwards [N24_1.ae_radial_solves_all (μ := 0) hK0 hab] with r hr
          exact ⟨hr.2.1, hr.2.2.1⟩
        rw [← hcoup.1] at h2
        exact ae_of_ae_map measurable_fst.aemeasurable h2
      rw [← hPb] at h1
      exact ae_of_ae_map hXbm h1
    filter_upwards [hcont, haeb] with h hc hl
    have hF : rotField β (-(β * (K - 4) / (2 * Real.sqrt K))) (Ψ (Xb h)).2 =
        diskTargetField K u h := by
      have e := rotField_back (-ab.w) s (diskTargetField K u h)
      rw [neg_neg, habw] at e
      rw [← hs]
      show rotField β (-s) (rotField (-ab.w) s (diskTargetField K u h)) = _
      rw [habw]
      exact e
    have hZe : Z (Ψ (Xb h)) = radialTarget K .bare u h := by
      show jointDisk K 0 ((C, ab), _) = _
      rw [hF]
      rfl
    have hy : (Ψ (Xb h)).1 = turnCore (forceWord K (2 * π - β)) ab (-ab.w) (fun _ => jbare K u)
        (radialTarget K .bare u h) := turnRadial_eq _ _ _ _ hc
    have hyW (t : ℝ≥0) : (Ψ (Xb h)).1.W t = (radialTarget K .bare u h).W t + -ab.w := by
      rw [hy]
      rfl
    have hyV (t : ℝ≥0) : (Ψ (Xb h)).1.V 0 t = (radialTarget K .bare u h).V 1 t + -ab.w := by
      rw [hy]
      unfold turnCore
      dsimp only
      rw [dif_pos (show 0 < (forceWord K (2 * π - β)).data.length from Nat.one_pos)]
      have h1 : ab.offset (jbare K u) = 0 := by
        show 2 * π * (((0 : ℤ)) : ℝ) = 0
        simp
      have h2 : (forceWord K (2 * π - β)).offset ⟨0, Nat.one_pos⟩ = 0 := by
        show 2 * π * (((0 : ℤ)) : ℝ) = 0
        simp
      rw [h1, h2]
      show (radialTarget K .bare u h).V 1 t + (-ab.w + 0 - 0) = _
      ring
    simp only [Function.comp_apply]
    refine ⟨?_, hZe ▸ hc, hZe ▸ hl.1, fun q => ?_, fun q => ?_⟩
    · rw [hy]
      exact turnCore_cont _ _ _ _ hc
    · rw [hZe, hyW, habw]
      ring
    · rw [hZe, hyV, habw]
      ring
  filter_upwards [hQS] with z hz
  obtain ⟨h1, h2, h3, h4, h5⟩ := hz
  have hdense : DenseRange fun q : ℚ => (q : ℝ).toNNReal :=
    (Function.Surjective.denseRange fun x : ℝ≥0 => ⟨(x : ℝ), Real.toNNReal_coe⟩).comp
      Rat.denseRange_cast continuous_real_toNNReal
  have eW : (Z z).W = fun t => z.1.W t + β :=
    hdense.equalizer h2.1 (h1.1.add continuous_const) (funext h4)
  have eV : (Z z).V 1 = fun t => z.1.V 0 t + β :=
    hdense.equalizer (h2.2 1) ((h1.2 0).add continuous_const) (funext h5)
  exact ⟨h1, h2, h3, congrFun eW, congrFun eV⟩

theorem restart_bare {K C0 : ℝ} (hK : 4 < K) {a : CircleWord} (ha : a.legal) (j : a.Idx)
    (ht : a.turns j = 0) (hρ : ∀ i, a.ρ i = if i = j then K - 6 else 0)
    (hlife : ∀ᵐ x ∂diskK K 0 C0 a, x.1.life = ⊤) {τ : Radial → ℝ≥0}
    (hτ : RecordStop (radial K 0 a) Radial.past τ) :
    ∀ᵐ x ∂diskK K 0 C0 a, gapAt x.1 j.val (τ x.1) ∈ Ioo 0 (2 * π) →
      let β := gapAt x.1 j.val (τ x.1)
      let W2 := x.1.W (τ x.1)
      let C := Word.bare.diskConstant K (cis (β / 2))
      let rb := jointDisk K 0 ((C, Word.bare.circular K (cis (β / 2))),
        rotField β (-(β * (K - 4) / (2 * Real.sqrt K)))
          (rotField (-W2) (C - C0 + W2 * (K - 4) / (2 * Real.sqrt K))
            (x.1.rechart (a.strength K) (chi K) 0 (τ x.1) x.2)))
      rb.life = ⊤ ∧ (∀ t, rb.W t = x.1.W (τ x.1 + t) - W2 + β) ∧
        ∀ t, rb.V 1 t = x.1.V j.val (τ x.1 + t) - W2 + β := by
  have hK0 : 0 < K := by linarith
  have hw6 : Word.bare.legal := (bare_branching K hK).1
  set C := Word.bare.diskConstant K Complex.I with hCdef
  have hI : Complex.I ∈ H := by
    show 0 < Complex.I.im
    simp
  have hCu {β : ℝ} (hβ : β ∈ Ioo 0 (2 * π)) : Word.bare.diskConstant K (cis (β / 2)) = C :=
    diskConst35 K Word.bare hK hw6 Complex.I hI _ (cis_half_mem hβ.1 hβ.2)
  -- the bare target as a measurable function of the gap
  set g : ℝ → ℂ := fun β => if 0 < (cis (β / 2)).im then cis (β / 2) else Complex.I with hg
  have hgH (β : ℝ) : g β ∈ H := by
    simp only [hg]
    split_ifs with h
    · exact h
    · exact hI
  have hgm : Measurable g := by
    have hc : Continuous fun β : ℝ => cis (β / 2) := by
      unfold cis
      fun_prop
    exact Measurable.ite (measurableSet_lt measurable_const
      (Complex.measurable_im.comp hc.measurable)) hc.measurable measurable_const
  have hge {β : ℝ} (hβ : β ∈ Ioo 0 (2 * π)) : g β = cis (β / 2) :=
    if_pos (cis_half_mem hβ.1 hβ.2)
  set β : RMk.Rec × DiskPair → ℝ := fun p => p.2.1.W 0 + 2 * π - p.2.1.V j.val 0 with hβdef
  set W2 : RMk.Rec × DiskPair → ℝ := fun p => p.2.1.W 0 with hW2def
  set Z : RMk.Rec × DiskPair → Radial := fun p => jointDisk K 0
    ((C, Word.bare.circular K (g (β p))),
      rotField (β p) (-(β p * (K - 4) / (2 * Real.sqrt K)))
        (rotField (-(W2 p)) (C - C0 + W2 p * (K - 4) / (2 * Real.sqrt K)) p.2.2)) with hZdef
  have hW2m : Measurable W2 :=
    (RadTransfer.measurable_W 0).comp (measurable_fst.comp measurable_snd)
  have hβm : Measurable β :=
    (hW2m.add_const _).sub
      ((RadTransfer.measurable_V _ 0).comp (measurable_fst.comp measurable_snd))
  have hZm : Measurable Z := by
    have h1 : Measurable fun p : RMk.Rec × DiskPair =>
        ((p.2.2 : DiskField), (-(W2 p), C - C0 + W2 p * (K - 4) / (2 * Real.sqrt K))) :=
      (measurable_snd.comp measurable_snd).prodMk (hW2m.neg.prodMk
        (((hW2m.mul_const _).div_const _).const_add _))
    have h2 := Measurable.comp (g := fun p : DiskField × (ℝ × ℝ) => rotField p.2.1 p.2.2 p.1)
      measurable_rotField_joint h1
    have h3 := h2.prodMk (hβm.prodMk (((hβm.mul_const (K - 4)).div_const (2 * Real.sqrt K)).neg))
    have h4 := Measurable.comp (g := fun p : DiskField × (ℝ × ℝ) => rotField p.2.1 p.2.2 p.1)
      measurable_rotField_joint h3
    have h5 : Measurable fun p => Word.bare.circular K (g (β p)) :=
      (measurable_circular_bare K).comp
        (Measurable.subtype_mk (h := fun p => hgH (β p)) (hgm.comp hβm))
    exact (N35_3.jointDisk_spec K hK0).1.comp ((measurable_const.prodMk h5).prodMk h4)
  have hlm : Measurable fun r : Radial => r.life :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp RadTransfer.measurable_obs))
  set P : Set (RMk.Rec × DiskPair) := {p | p.2.1 ∈ RadTransfer.Cont ∧ Z p ∈ RadTransfer.Cont ∧
    (Z p).life = ⊤ ∧
    (∀ q : ℚ, (Z p).W (q : ℝ).toNNReal = p.2.1.W (q : ℝ).toNNReal - W2 p + β p) ∧
    ∀ q : ℚ, (Z p).V 1 (q : ℝ).toNNReal = p.2.1.V j.val (q : ℝ).toNNReal - W2 p + β p} with hPdef
  have hPm : MeasurableSet P := by
    have hr : Measurable fun p : RMk.Rec × DiskPair => p.2.1 := measurable_fst.comp measurable_snd
    simp only [hPdef, setOf_and, setOf_forall]
    refine (hr RadTransfer.measurableSet_cont).inter
      ((hZm RadTransfer.measurableSet_cont).inter
      (((hlm.comp hZm) (measurableSet_singleton ⊤)).inter
      ((MeasurableSet.iInter fun q => ?_).inter (MeasurableSet.iInter fun q => ?_))))
    · exact measurableSet_eq_fun ((RadTransfer.measurable_W _).comp hZm)
        ((((RadTransfer.measurable_W _).comp hr).sub hW2m).add hβm)
    · exact measurableSet_eq_fun ((RadTransfer.measurable_V _ _).comp hZm)
        ((((RadTransfer.measurable_V _ _).comp hr).sub hW2m).add hβm)
  set S : Set (RMk.Rec × DiskPair) := {p | β p ∈ Ioo 0 (2 * π) → p ∈ P} with hSdef
  have hSm : MeasurableSet S := by
    have : S = (β ⁻¹' Ioo 0 (2 * π))ᶜ ∪ P := by
      ext p
      exact imp_iff_not_or
    rw [this]
    exact (hβm measurableSet_Ioo).compl.union hPm
  have htot : -2 < a.total := by
    have h1 : a.total = K - 6 := by
      unfold CircleWord.total
      simp only [hρ]
      rw [Finset.sum_ite_eq' Finset.univ j, if_pos (Finset.mem_univ j)]
    rw [h1]
    linarith
  have hL : DiskKernels K 0 C0 (diskK K 0 C0) :=
    Classical.epsilon_spec (exists_diskKernels_all K 0 C0 hK0)
  have hτ' : RecordStop (radial K (0 / Real.sqrt K) a) Radial.past τ := by
    rw [zero_div]
    exact hτ
  have hgood : ∀ᵐ x ∂diskK K 0 C0 a, Continuous x.1.W ∧ Continuous (x.1.V j.val) ∧
      ∀ t, (x.1.atCut a t).ordered := by
    obtain ⟨hcoup, -⟩ := hL.2 a ha.1
    rw [zero_div] at hcoup
    have hLm : MeasurableSet {r : Radial | r.life = ⊤} := hlm (measurableSet_singleton ⊤)
    have hlr : ∀ᵐ r ∂radial K 0 a, r.life = ⊤ := by
      rw [← hcoup.1, ae_map_iff measurable_fst.aemeasurable hLm]
      exact hlife
    have h : ∀ᵐ r ∂radial K 0 a, Continuous r.W ∧ Continuous (r.V j.val) ∧
        ∀ t, (r.atCut a t).ordered := by
      filter_upwards [N24_1.ae_radial_solves_all (μ := 0) hK0 ha, ae_atCut_ordered hK0 ha, hlr]
        with r h1 h2 hl
      exact ⟨h1.2.1, h1.2.2.1 _, h2 hl⟩
    rw [← hcoup.1] at h
    exact ae_of_ae_map measurable_fst.aemeasurable h
  have hinner : ∀ᵐ x ∂diskK K 0 C0 a, ∀ᵐ y ∂diskK K 0 C0 (x.1.atCut a (τ x.1)),
      (x.1.record a (τ x.1), y) ∈ S := by
    filter_upwards [hgood] with x hx
    obtain ⟨hWc, hVc, hord⟩ := hx
    set t0 := τ x.1 with ht0
    set a' := x.1.atCut a t0 with ha'
    have hlen : a'.data.length = a.data.length := atCut_length _ _ _
    set j' : a'.Idx := j.cast hlen.symm with hj'
    have hρ' (i : a'.Idx) : a'.ρ i = if i = j' then K - 6 else 0 := by
      have h1 : a'.ρ i = a.ρ (i.cast hlen) :=
        congrArg (fun y => y.2.1) (atCut_get x.1 a t0 i)
      have h2 : (i.cast hlen = j) = (i = j') := by
        rw [hj', Fin.ext_iff, Fin.ext_iff]
        rfl
      rw [h1, hρ]
      simp only [h2]
    have ht' : a'.turns j' = 0 := by
      have h1 : a'.turns j' = a.turns (j'.cast hlen) :=
        congrArg (fun y => y.2.2) (atCut_get x.1 a t0 j')
      rw [h1]
      exact ht
    have hleg : a'.legal := legal_of_force hK (hord t0) j' hρ'
    have hgap' : a'.gap j' = 2 * π - gapAt x.1 j.val t0 := by
      have h1 : a'.gap j' = x.1.gap a j t0 := atCut_gap x.1 a t0 j'
      have h3 : a.offset j = 0 := by simp [CircleWord.offset, ht]
      rw [h1]
      unfold gapAt fullTurn Radial.gap
      rw [h3]
      ring
    have hstart : ∀ᵐ y ∂diskK K 0 C0 a', y.1 ∈ RadTransfer.Cont ∧ y.1.W 0 = a'.w ∧
        y.1.V j.val 0 = a'.v j' := by
      obtain ⟨hcoup, -⟩ := hL.2 a' hleg.1
      rw [zero_div] at hcoup
      have h : ∀ᵐ r ∂radial K 0 a', r ∈ RadTransfer.Cont ∧ r.W 0 = a'.w ∧
          r.V j.val 0 = a'.v j' := by
        filter_upwards [N24_1.ae_radial_solves_all (μ := 0) hK0 hleg] with r hr
        exact ⟨⟨hr.2.1, hr.2.2.1⟩, hr.2.2.2.1, hr.2.2.2.2.1 j'⟩
      rw [← hcoup.1] at h
      exact ae_of_ae_map measurable_fst.aemeasurable h
    have hβy : ∀ᵐ y ∂diskK K 0 C0 a', β (x.1.record a t0, y) = gapAt x.1 j.val t0 ∧
        W2 (x.1.record a t0, y) = a'.w ∧ y.1 ∈ RadTransfer.Cont := by
      filter_upwards [hstart] with y hy
      refine ⟨?_, hy.2.1, hy.1⟩
      show y.1.W 0 + 2 * π - y.1.V j.val 0 = _
      have h1 : a'.gap j' = a'.v j' + a'.offset j' - a'.w := rfl
      have h2 : a'.offset j' = 0 := by simp [CircleWord.offset, ht']
      rw [h2, add_zero, hgap'] at h1
      rw [hy.2.1, hy.2.2]
      linarith
    by_cases hβ0 : gapAt x.1 j.val t0 ∈ Ioo 0 (2 * π)
    swap
    · filter_upwards [hβy] with y hy
      intro h
      rw [hy.1] at h
      exact absurd h hβ0
    set β0 := gapAt x.1 j.val t0 with hβ0def
    have hd : 2 * π - β0 ∈ Icc (0 : ℝ) (2 * π) := ⟨by linarith [hβ0.2], by linarith [hβ0.1]⟩
    have hk := kernel_force (C := C) (C' := C0) hK hd hleg j' hgap' ht' hρ'
    have hfs := force_sample hK hβ0
    rw [hCu hβ0, hk] at hfs
    have hΦm : Measurable fun g : DiskPair =>
        (turnRadial (forceWord K (2 * π - β0)) a' (-a'.w) (fun _ => j') g.1,
          rotField (-a'.w) (forceShift K K (2 * π - β0) C C0 a'.w) g.2) :=
      ((measurable_turnRadial _ _ _ _).comp measurable_fst).prodMk
        ((measurable_rotField _ _).comp measurable_snd)
    filter_upwards [ae_of_ae_map hΦm.aemeasurable hfs, hβy] with y hz hy
    intro _
    obtain ⟨hy1, hy2, hyc⟩ := hy
    obtain ⟨-, hrc, hrl, hrW, hrV⟩ := hz
    have hyW2 : y.1.W 0 = a'.w := hy2
    have hZe : Z (x.1.record a t0, y) = jointDisk K 0 ((C, Word.bare.circular K (cis (β0 / 2))),
        rotField β0 (-(β0 * (K - 4) / (2 * Real.sqrt K)))
          (rotField (-a'.w) (forceShift K K (2 * π - β0) C C0 a'.w) y.2)) := by
      show jointDisk K 0 ((C, Word.bare.circular K (g (β (x.1.record a t0, y)))), _) = _
      rw [hy1, hy2, hge hβ0, forceShift_eq]
    have htr : turnRadial (forceWord K (2 * π - β0)) a' (-a'.w) (fun _ => j') y.1 =
        turnCore (forceWord K (2 * π - β0)) a' (-a'.w) (fun _ => j') y.1 :=
      turnRadial_eq _ _ _ _ hyc
    have htW (t : ℝ≥0) :
        (turnRadial (forceWord K (2 * π - β0)) a' (-a'.w) (fun _ => j') y.1).W t =
          y.1.W t + -a'.w := by
      rw [htr]
      rfl
    have htV (t : ℝ≥0) :
        (turnRadial (forceWord K (2 * π - β0)) a' (-a'.w) (fun _ => j') y.1).V 0 t =
          y.1.V j.val t + -a'.w := by
      rw [← turnForce_eq j' ht' y.1]
      unfold turnForce
      rw [if_pos hyc]
      rfl
    refine ⟨hyc, ?_, ?_, fun q => ?_, fun q => ?_⟩
    · rw [hZe]
      exact hrc
    · rw [hZe]
      exact hrl
    · rw [hZe, hrW, htW, hy1, hy2]
      ring
    · rw [hZe, hrV, htV, hy1, hy2]
      show y.1.V j.val _ + -a'.w + β0 = y.1.V j.val _ - a'.w + β0
      ring
  have houter := restart_ae35 (C := C0) hK0 ha htot hτ' hSm hinner
  filter_upwards [houter, hgood] with x hx hg'
  intro hβ0 β0 W3 C1 rb
  set p : RMk.Rec × DiskPair := (x.1.record a (τ x.1),
    (x.1.rest (τ x.1), x.1.rechart (a.strength K) (chi K) 0 (τ x.1) x.2)) with hp
  have hW2p : W2 p = x.1.W (τ x.1) := by
    show x.1.W (τ x.1 + 0) = _
    rw [add_zero]
  have hβp : β p = β0 := by
    show x.1.W (τ x.1 + 0) + 2 * π - x.1.V j.val (τ x.1 + 0) = gapAt x.1 j.val (τ x.1)
    rw [add_zero]
    rfl
  have hP : p ∈ P := hx (show β p ∈ Ioo 0 (2 * π) by rw [hβp]; exact hβ0)
  obtain ⟨hpc, hrc, hrl, hrW, hrV⟩ := hP
  have hZe : Z p = rb := by
    show jointDisk K 0 ((C, Word.bare.circular K (g (β p))), _) = _
    rw [hβp, hW2p, hge hβ0]
    show _ = jointDisk K 0 ((C1, _), _)
    rw [show C1 = C from hCu hβ0]
  have hdense : DenseRange fun q : ℚ => (q : ℝ).toNNReal :=
    (Function.Surjective.denseRange fun x : ℝ≥0 => ⟨(x : ℝ), Real.toNNReal_coe⟩).comp
      Rat.denseRange_cast continuous_real_toNNReal
  have eW : (Z p).W = fun t => p.2.1.W t - W2 p + β p :=
    hdense.equalizer hrc.1 ((hpc.1.sub continuous_const).add continuous_const) (funext hrW)
  have eV : (Z p).V 1 = fun t => p.2.1.V j.val t - W2 p + β p :=
    hdense.equalizer (hrc.2 1) (((hpc.2 j.val).sub continuous_const).add continuous_const)
      (funext hrV)
  rw [hZe] at hrl eW eV
  rw [hW2p, hβp] at eW eV
  exact ⟨hrl, congrFun eW, congrFun eV⟩

end IGBlueprint.Lib.N36_3
