import IGBlueprint.S04Local
import IGBlueprint.Lib.N6_3Nest
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.N5_3LiftCayley
import IGBlueprint.Lib.N4_6PullCongr
import IGBlueprint.Lib.N21_2PullRestrict

/-! Node 6.4, matched charts and the bank views at a real point. A matched
chart carries the coordinate of one chord into the coordinate of another on an
open window, real and data-preserving on an open real set. Small affine half
disks over matched real intervals give two good bank views of the frozen
second clause of 4.6, with matching angle limits and equal readings. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory

namespace IGBlueprint.Lib.N6_4
open IGBlueprint IGBlueprint.Lib

/-- A matched chart from the coordinate of a chord with word `v` to the
coordinate of a chord with word `w`. -/
structure MatchChart (v w : Word) where
  Φ : SphereMap
  f : ℂ → ℂ
  a : ℂ → ℝ
  W : Window
  I : Set ℝ
  W_sub : points W ⊆ H
  I_open : IsOpen I
  collar : ∀ x ∈ I, ∃ ε > 0, ∀ z : ℂ, ‖z - x‖ < ε → 0 < z.im → z ∈ points W
  Φ_pt : ∀ z ∈ points W ∪ Complex.ofReal '' I, Φ (pt z) = pt (f z)
  cont : ContinuousOn f (points W ∪ Complex.ofReal '' I)
  inj : InjOn f (points W ∪ Complex.ofReal '' I)
  diff : DifferentiableOn ℂ f (points W)
  maps : MapsTo f (points W) H
  real : ∀ x ∈ I, (f x).im = 0
  mono : StrictMonoOn (fun x : ℝ => (f x).re) I
  lift : Lift (points W) f a
  arg_lim : ∀ x ∈ I, Tendsto a (𝓝[points W] (x : ℂ)) (𝓝 0)
  side : ∀ x ∈ I, ∀ s : Side, x ∈ s.ray → (f x).re ∈ s.ray
  marks : ∀ x ∈ I, x ∉ v.marks → (f x).re ∉ w.marks
  cum : ∀ x ∈ I, ∀ s : Side, x ∈ s.ray → v.cum s |x| = w.cum s |(f x).re|

/-! ### Cumulative weights are constant between marks -/

theorem mem_marks_left {w : Word} (i : Fin w.left.length) : w.xL i ∈ w.marks :=
  mem_insert_of_mem _ (Or.inl ⟨i, rfl⟩)

theorem mem_marks_right {w : Word} (i : Fin w.right.length) : w.xR i ∈ w.marks :=
  mem_insert_of_mem _ (Or.inr ⟨i, rfl⟩)

/-- On a closed interval of one open ray containing no mark, the cumulative
weight of that side is constant. -/
theorem cum_const_of_noMarks {w : Word} (hw : w.ordered) {s : Side} {p q : ℝ}
    (hs : Icc p q ⊆ s.ray) (hm : Disjoint (Icc p q) w.marks) {y : ℝ} (hy : y ∈ Icc p q) :
    w.cum s |y| = w.cum s |p| := by
  have hp : p ∈ Icc p q := ⟨le_rfl, hy.1.trans hy.2⟩
  obtain ⟨-, hL0, -, hR0⟩ := hw
  cases s with
  | left =>
    have hneg (x : ℝ) (hx : x ∈ Icc p q) : x < 0 := by
      have h := hs hx
      change 0 < (-1 : ℝ) * x at h
      linarith
    have hyn := hneg y hy
    have hpn := hneg p hp
    change (∑ i : Fin w.left.length, if |(w.left.get i).1| ≤ |y| then (w.left.get i).2 else 0) =
      ∑ i : Fin w.left.length, if |(w.left.get i).1| ≤ |p| then (w.left.get i).2 else 0
    refine Finset.sum_congr rfl fun i _ => ?_
    have hxi : (w.left.get i).1 ≤ 0 := hL0 i
    have hmi : (w.left.get i).1 ∉ Icc p q := fun h => disjoint_left.1 hm h (mem_marks_left i)
    have hiff : |(w.left.get i).1| ≤ |y| ↔ |(w.left.get i).1| ≤ |p| := by
      rw [abs_of_nonpos hxi, abs_of_neg hyn, abs_of_neg hpn]
      constructor
      · intro h
        by_contra hc
        linarith [hy.1]
      · intro h
        by_contra hc
        exact hmi ⟨by linarith, by linarith [hy.2]⟩
    exact if_congr hiff rfl rfl
  | right =>
    have hpos (x : ℝ) (hx : x ∈ Icc p q) : 0 < x := by
      have h := hs hx
      change 0 < (1 : ℝ) * x at h
      linarith
    have hyp := hpos y hy
    have hpp := hpos p hp
    change (∑ i : Fin w.right.length, if |(w.right.get i).1| ≤ |y| then (w.right.get i).2 else 0) =
      ∑ i : Fin w.right.length, if |(w.right.get i).1| ≤ |p| then (w.right.get i).2 else 0
    refine Finset.sum_congr rfl fun i _ => ?_
    have hxi : 0 ≤ (w.right.get i).1 := hR0 i
    have hmi : (w.right.get i).1 ∉ Icc p q := fun h => disjoint_left.1 hm h (mem_marks_right i)
    have hiff : |(w.right.get i).1| ≤ |y| ↔ |(w.right.get i).1| ≤ |p| := by
      rw [abs_of_nonneg hxi, abs_of_pos hyp, abs_of_pos hpp]
      constructor
      · intro h
        by_contra hc
        exact hmi ⟨by linarith, by linarith [hy.2]⟩
      · intro h
        exact h.trans hy.1
    exact if_congr hiff rfl rfl

/-! ### The standard cap and the affine bank views -/

/-- The unit half disk cap. -/
def stdCap : Cap := N6_3Nest.semiCap 1

theorem stdCap_valid : stdCap.valid := N6_3Nest.semiCap_valid one_pos

theorem points_stdCap : points stdCap.inside = halfDisk 1 :=
  (N26_2.isOpen_halfDisk 1).interior_eq

theorem closure_stdCap : closure (onSphere stdCap.inside) = pt '' N6_3Nest.cdisk 1 := by
  rw [← N6_3Nest.closure_semi one_pos]
  show closure (pt '' points stdCap.inside) = _
  rw [points_stdCap]

theorem halfDisk_sub_cdisk {q : ℂ} (hq : q ∈ halfDisk 1) : q ∈ N6_3Nest.cdisk 1 ∧ 0 < q.im :=
  ⟨N6_3Nest.halfDisk_sub_cdisk 1 hq, hq.1⟩

/-- The affine cap map `z ↦ ρ z + x`. -/
abbrev capMap (x ρ : ℝ) : SphereMap := N17_2Chart.aff ρ x

/-- The affine coordinate `z ↦ ρ z + x`. -/
def aff (x ρ : ℝ) (z : ℂ) : ℂ := (ρ : ℂ) * z + x

theorem capMap_pt (x ρ : ℝ) (z : ℂ) : capMap x ρ (pt z) = pt (aff x ρ z) := rfl

theorem localCoord_capMap (x ρ : ℝ) : localCoord (capMap x ρ) = aff x ρ := rfl

theorem continuous_aff (x ρ : ℝ) : Continuous (aff x ρ) := by
  unfold aff; fun_prop

theorem differentiable_aff (x ρ : ℝ) : Differentiable ℂ (aff x ρ) := by
  unfold aff; fun_prop

theorem injective_aff {x ρ : ℝ} (hρ : 0 < ρ) : Function.Injective (aff x ρ) := by
  intro z z' he
  have hρ' : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  exact mul_left_cancel₀ hρ' (add_right_cancel he)

theorem deriv_aff (x ρ : ℝ) (z : ℂ) : deriv (aff x ρ) z = ρ := by
  have h := ((hasDerivAt_id' z).const_mul (ρ : ℂ)).add_const (x : ℂ)
  rw [mul_one] at h
  exact h.deriv

theorem aff_real (x ρ y : ℝ) : aff x ρ (y : ℂ) = ((ρ * y + x : ℝ) : ℂ) := by
  unfold aff; push_cast; ring

/-- The bank view of the first chord at the affine cap. -/
def bankA (v : Word) (x ρ : ℝ) : BankView := ⟨v, capMap x ρ, fun _ => 0⟩

/-- The bank view of the second chord at the affine cap. -/
def bankB {v w : Word} (M : MatchChart v w) (x ρ : ℝ) : BankView :=
  ⟨w, M.Φ ∘ capMap x ρ, fun z => M.a (aff x ρ z)⟩

/-- An admissible affine cap over a matched mark-free interval of one ray. -/
structure CapFits {v w : Word} (M : MatchChart v w) (s : Side) (x ρ : ℝ) : Prop where
  pos : 0 < ρ
  ray : Icc (x - ρ) (x + ρ) ⊆ s.ray
  free : Disjoint (Icc (x - ρ) (x + ρ)) v.marks
  flat : Icc (x - ρ) (x + ρ) ⊆ M.I
  disk : ∀ z : ℂ, ‖z - x‖ ≤ ρ → 0 < z.im → z ∈ points M.W

theorem aff_flat {x ρ : ℝ} (hρ : 0 < ρ) {y : ℝ} (hy : y ∈ Icc (-1 : ℝ) 1) :
    ρ * y + x ∈ Icc (x - ρ) (x + ρ) :=
  ⟨by nlinarith [hy.1], by nlinarith [hy.2]⟩

section Fits

variable {v w : Word} {M : MatchChart v w} {s : Side} {x ρ : ℝ}

theorem CapFits.aff_disk (h : CapFits M s x ρ) {q : ℂ} (hq : q ∈ N6_3Nest.cdisk 1)
    (hq0 : 0 < q.im) : aff x ρ q ∈ points M.W := by
  apply h.disk
  · unfold aff
    rw [add_sub_cancel_right, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h.pos]
    nlinarith [hq.2, h.pos]
  · unfold aff
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      add_zero]
    exact mul_pos h.pos hq0

theorem CapFits.aff_half (h : CapFits M s x ρ) {q : ℂ} (hq : q ∈ halfDisk 1) :
    aff x ρ q ∈ points M.W :=
  h.aff_disk (halfDisk_sub_cdisk hq).1 (halfDisk_sub_cdisk hq).2

theorem CapFits.aff_cdisk (h : CapFits M s x ρ) {q : ℂ} (hq : q ∈ N6_3Nest.cdisk 1) :
    aff x ρ q ∈ points M.W ∪ Complex.ofReal '' M.I := by
  rcases hq.1.lt_or_eq with h0 | h0
  · exact Or.inl (h.aff_disk hq h0)
  · right
    have hqr : q = (q.re : ℂ) := Complex.ext (by simp) (by simp [← h0])
    have hre : |q.re| ≤ 1 := by
      have hn : ‖q‖ = |q.re| := by
        rw [hqr, Complex.norm_real, Real.norm_eq_abs, Complex.ofReal_re]
      rw [← hn]
      exact hq.2
    refine ⟨ρ * q.re + x, h.flat (aff_flat h.pos ⟨(abs_le.1 hre).1, (abs_le.1 hre).2⟩), ?_⟩
    rw [hqr, aff_real, Complex.ofReal_re]

theorem CapFits.Φ_aff (h : CapFits M s x ρ) {q : ℂ} (hq : q ∈ N6_3Nest.cdisk 1) :
    (M.Φ ∘ capMap x ρ) (pt q) = pt (M.f (aff x ρ q)) :=
  M.Φ_pt _ (h.aff_cdisk hq)

theorem CapFits.Φ_real (h : CapFits M s x ρ) {y : ℝ} (hy : y ∈ Icc (-1 : ℝ) 1) :
    (M.Φ ∘ capMap x ρ) (realPt y) = pt (M.f ((ρ * y + x : ℝ) : ℂ)) ∧ ρ * y + x ∈ M.I := by
  have hq : (y : ℂ) ∈ N6_3Nest.cdisk 1 := by
    refine ⟨by simp, ?_⟩
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact abs_le.2 hy
  refine ⟨?_, h.flat (aff_flat h.pos hy)⟩
  rw [show realPt y = pt (y : ℂ) from rfl, h.Φ_aff hq, aff_real]

end Fits

/-- **The first bank view is good** over a closed interval of one ray without
marks. -/
theorem bankA_good {v : Word} (hv : v.ready) {s : Side} {x ρ : ℝ} (hρ : 0 < ρ)
    (hs : Icc (x - ρ) (x + ρ) ⊆ s.ray) (hm : Disjoint (Icc (x - ρ) (x + ρ)) v.marks) :
    (bankA v x ρ).good stdCap (v.cum s |x - ρ|) s := by
  simp only [BankView.good]
  refine ⟨hv, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (N17_2Chart.continuous_aff hρ x).continuousOn
  · rw [closure_stdCap]
    rintro _ ⟨z, -, rfl⟩ _ ⟨z', -, rfl⟩ he
    change pt (aff x ρ z) = pt (aff x ρ z') at he
    rw [injective_aff hρ (OnePoint.coe_injective he)]
  · rintro _ ⟨z, hz, rfl⟩
    rw [points_stdCap] at hz
    exact N17_2Chart.mapsTo_aff_half hρ x ⟨z, hz.1, rfl⟩
  · rw [closure_stdCap]
    rintro ⟨_, ⟨z, -, rfl⟩, he⟩
    exact OnePoint.coe_ne_infty _ he
  · exact (differentiable_aff x ρ).differentiableOn
  · refine ⟨continuousOn_const, fun z _ => ?_⟩
    change ArgOf 0 (deriv (aff x ρ) z)
    rw [deriv_aff]
    exact N4_5X.argOf_pos hρ
  · intro a ha b hb hab
    change (aff x ρ (a : ℂ)).re < (aff x ρ (b : ℂ)).re
    rw [aff_real, aff_real, Complex.ofReal_re, Complex.ofReal_re]
    nlinarith
  · intro y hy
    have hy' : y ∈ Icc (-1 : ℝ) 1 := Ioo_subset_Icc_self hy
    have hyI := aff_flat (x := x) hρ hy'
    refine ⟨ρ * y + x, hs hyI, ?_, disjoint_left.1 hm hyI, ?_⟩
    · change pt (aff x ρ (y : ℂ)) = pt ((ρ * y + x : ℝ) : ℂ)
      rw [aff_real]
    · exact cum_const_of_noMarks hv.1 hs hm hyI

/-- **The second bank view is good** over an admissible cap, with the same
cumulative weight. -/
theorem bankB_good {v w : Word} (hv : v.ordered) (hw : w.ready) {M : MatchChart v w}
    {s : Side} {x ρ : ℝ} (h : CapFits M s x ρ) :
    (bankB M x ρ).good stdCap (v.cum s |x - ρ|) s := by
  have hρ := h.pos
  simp only [BankView.good]
  refine ⟨hw, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [closure_stdCap]
    refine (OnePoint.isOpenEmbedding_coe.isInducing.continuousOn_image_iff
      (g := (bankB M x ρ).f) (s := N6_3Nest.cdisk 1)).2 ?_
    refine (OnePoint.continuous_coe.comp_continuousOn
      (M.cont.comp (continuous_aff x ρ).continuousOn fun q hq => h.aff_cdisk hq)).congr ?_
    intro q hq
    exact h.Φ_aff hq
  · rw [closure_stdCap]
    rintro _ ⟨q, hq, rfl⟩ _ ⟨q', hq', rfl⟩ he
    change (M.Φ ∘ capMap x ρ) (pt q) = (M.Φ ∘ capMap x ρ) (pt q') at he
    rw [h.Φ_aff hq, h.Φ_aff hq'] at he
    have e := M.inj (h.aff_cdisk hq) (h.aff_cdisk hq') (OnePoint.coe_injective he)
    rw [injective_aff hρ e]
  · rintro _ ⟨q, hq, rfl⟩
    rw [points_stdCap] at hq
    obtain ⟨hqd, hq0⟩ := halfDisk_sub_cdisk hq
    change (M.Φ ∘ capMap x ρ) (pt q) ∈ half
    rw [h.Φ_aff hqd]
    exact ⟨_, M.maps (h.aff_disk hqd hq0), rfl⟩
  · rw [closure_stdCap]
    rintro ⟨_, ⟨q, hq, rfl⟩, he⟩
    change (M.Φ ∘ capMap x ρ) (pt q) = pole at he
    rw [h.Φ_aff hq] at he
    exact OnePoint.coe_ne_infty _ he
  · rw [points_stdCap]
    refine (M.diff.comp (differentiable_aff x ρ).differentiableOn
      fun q hq => h.aff_half hq).congr ?_
    intro q hq
    change value ((M.Φ ∘ capMap x ρ) (pt q)) = M.f (aff x ρ q)
    rw [h.Φ_aff (halfDisk_sub_cdisk hq).1]
    rfl
  · rw [points_stdCap]
    refine ⟨M.lift.1.comp (continuous_aff x ρ).continuousOn fun q hq => h.aff_half hq,
      fun q hq => ?_⟩
    have heq : EqOn (localCoord (M.Φ ∘ capMap x ρ)) (M.f ∘ aff x ρ) (halfDisk 1) := by
      intro q' hq'
      change value ((M.Φ ∘ capMap x ρ) (pt q')) = M.f (aff x ρ q')
      rw [h.Φ_aff (halfDisk_sub_cdisk hq').1]
      rfl
    have hd : deriv (localCoord (M.Φ ∘ capMap x ρ)) q = deriv M.f (aff x ρ q) * ρ := by
      rw [(heq.eventuallyEq_of_mem ((N26_2.isOpen_halfDisk 1).mem_nhds hq)).deriv_eq]
      have hfa : DifferentiableAt ℂ M.f (aff x ρ q) :=
        (M.diff _ (h.aff_half hq)).differentiableAt (M.W.isOpen.mem_nhds (h.aff_half hq))
      rw [deriv_comp q hfa ((differentiable_aff x ρ) q), deriv_aff]
    change ArgOf (M.a (aff x ρ q)) (deriv (localCoord (M.Φ ∘ capMap x ρ)) q)
    rw [hd, mul_comm]
    exact N5_3LiftCayley.argOf_pos_rescale (M.lift.2 _ (h.aff_half hq)) hρ
  · intro a ha b hb hab
    obtain ⟨ea, ha'⟩ := h.Φ_real ha
    obtain ⟨eb, hb'⟩ := h.Φ_real hb
    change (value ((M.Φ ∘ capMap x ρ) (realPt a))).re <
      (value ((M.Φ ∘ capMap x ρ) (realPt b))).re
    rw [ea, eb]
    exact M.mono ha' hb' (by nlinarith)
  · intro y hy
    have hy' : y ∈ Icc (-1 : ℝ) 1 := Ioo_subset_Icc_self hy
    have hyI := aff_flat (x := x) hρ hy'
    obtain ⟨ey, hyM⟩ := h.Φ_real hy'
    have ht : ρ * y + x ∉ v.marks := disjoint_left.1 h.free hyI
    refine ⟨(M.f ((ρ * y + x : ℝ) : ℂ)).re, M.side _ hyM s (h.ray hyI), ?_,
      M.marks _ hyM ht, ?_⟩
    · change (M.Φ ∘ capMap x ρ) (realPt y) = pt (((M.f ((ρ * y + x : ℝ) : ℂ)).re : ℝ) : ℂ)
      rw [ey]
      congr 1
      exact Complex.ext (Complex.ofReal_re _).symm
        (by rw [Complex.ofReal_im]; exact M.real _ hyM)
    · change w.cum s _ = _
      rw [← M.cum _ hyM s (h.ray hyI)]
      exact cum_const_of_noMarks hv h.ray h.free hyI

/-- The angle limits of the two bank views agree, with limit zero. -/
theorem bank_angle {v w : Word} {M : MatchChart v w} {s : Side} {x ρ : ℝ}
    (h : CapFits M s x ρ) :
    ∀ y ∈ Ioo stdCap.l stdCap.r, ∃ l,
      Tendsto (bankB M x ρ).a (𝓝[points stdCap.inside] (y : ℂ)) (𝓝 l) ∧
      Tendsto (bankA v x ρ).a (𝓝[points stdCap.inside] (y : ℂ)) (𝓝 l) := by
  intro y hy
  have hy' : y ∈ Icc (-1 : ℝ) 1 := Ioo_subset_Icc_self hy
  obtain ⟨-, hyM⟩ := h.Φ_real hy'
  refine ⟨0, ?_, tendsto_const_nhds⟩
  rw [points_stdCap]
  have hmaps : MapsTo (aff x ρ) (halfDisk 1) (points M.W) := fun q hq => h.aff_half hq
  have ht : Tendsto (aff x ρ) (𝓝[halfDisk 1] (y : ℂ)) (𝓝[points M.W] (aff x ρ y)) :=
    (continuous_aff x ρ).continuousWithinAt.tendsto_nhdsWithin hmaps
  rw [aff_real] at ht
  exact (M.arg_lim _ hyM).comp ht

/-- **Equal readings.** If the first field restricted to the window is the
coordinate change of the second, the two bank readings agree. -/
theorem bank_read {k : ℝ} {v w : Word} {M : MatchChart v w} {s : Side} {x ρ : ℝ}
    (h : CapFits M s x ρ) {hv hw : HField}
    (hrel : restrictField M.W hv = coordField M.W M.f M.a (chi k) hw) :
    (bankB M x ρ).read stdCap k hw = (bankA v x ρ).read stdCap k hv := by
  have hρ := h.pos
  have hWU : M.W ≤ hWin := fun z hz => M.W_sub hz
  have hmaps : MapsTo (aff x ρ) (points stdCap.inside) (points M.W) := by
    rw [points_stdCap]
    exact fun q hq => h.aff_half hq
  have hdg : DifferentiableOn ℂ (aff x ρ) (points stdCap.inside) :=
    (differentiable_aff x ρ).differentiableOn
  have hig : InjOn (aff x ρ) (points stdCap.inside) := (injective_aff hρ).injOn
  have hb0 : ContinuousOn (fun _ : ℂ => -chi k * 0) (points stdCap.inside) := continuousOn_const
  have hfW : InjOn M.f (points M.W) := M.inj.mono subset_union_left
  have ha : ContinuousOn (fun z => -chi k * M.a z) (points M.W) :=
    continuousOn_const.mul M.lift.1
  have eA : (bankA v x ρ).read stdCap k hv =
      pullAdd stdCap.inside (aff x ρ) (fun _ => -chi k * 0) (restrictField M.W hv) := by
    rw [← N21_2.pullAdd_id_restrict hWU,
      N4_6FieldCompose.pullAdd_comp differentiableOn_id (injOn_id _) hWU continuousOn_const
        hdg hig hmaps hb0]
    unfold BankView.read coordField
    apply N4_6FieldRead.pullAdd_congr_on
    · intro q _
      rfl
    · intro q _
      change -chi k * 0 = 0 + -chi k * 0
      ring
  have eB : (bankB M x ρ).read stdCap k hw =
      pullAdd stdCap.inside (aff x ρ) (fun _ => -chi k * 0)
        (pullAdd M.W M.f (fun z => -chi k * M.a z) hw) := by
    have hfm : MapsTo M.f (points M.W) (points hWin) := fun z hz => M.maps hz
    rw [N4_6FieldCompose.pullAdd_comp M.diff hfW hfm ha hdg hig hmaps hb0]
    unfold BankView.read coordField
    apply N4_6FieldRead.pullAdd_congr_on
    · intro q hq
      rw [points_stdCap] at hq
      change value ((M.Φ ∘ capMap x ρ) (pt q)) = M.f (aff x ρ q)
      rw [h.Φ_aff (halfDisk_sub_cdisk hq).1]
      rfl
    · intro q _
      change -chi k * M.a (aff x ρ q) = -chi k * M.a (aff x ρ q) + -chi k * 0
      ring
  rw [eA, eB, hrel]
  rfl

end IGBlueprint.Lib.N6_4
