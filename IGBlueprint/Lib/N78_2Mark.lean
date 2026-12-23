import IGBlueprint.Lib.N78_2Host
import IGBlueprint.Lib.N17_2Comp
import IGBlueprint.Lib.SphereTopology
import IGBlueprint.Lib.N1_2Chart

/-!
# 78.2: the chamber re-marked at another point of the far edge

A strip chart re-marked by a Möbius map of the half plane, the word of the re-marked chart (the old word
up to the far edge, the given step values beyond it), the preimage of a boundary arc, and the two measure
steps of the kernel read.
-/

open Set MeasureTheory Topology Filter Metric
open scoped Real

namespace IGBlueprint.Lib.N78_2Mark

open IGBlueprint IGBlueprint.Lib.SphereTopology IGBlueprint.Lib.N78_2Host

/-! ### Re-marking a chart -/

/-- The automorphism `z ↦ x z / (z + x)` of the half plane, on the sphere. -/
noncomputable def markH (x : ℝ) (hx : x ≠ 0) : Sph ≃ₜ Sph :=
  (((Homeomorph.addRight (x:ℂ)).onePointCongr.trans invertHomeo).trans
    (Homeomorph.mulLeft₀ (-((x:ℂ)^2)) (neg_ne_zero.2 (pow_ne_zero 2 (Complex.ofReal_ne_zero.2 hx)))).onePointCongr).trans
      (Homeomorph.addRight (x:ℂ)).onePointCongr

theorem markH_apply (x : ℝ) (hx : x ≠ 0) (p : Sph) :
    markH x hx p = OnePoint.map (fun z : ℂ => z + x)
      (OnePoint.map (fun z : ℂ => -((x:ℂ)^2) * z) (invert (OnePoint.map (fun z : ℂ => z + x) p))) := rfl

theorem markH_pt (x : ℝ) (hx : x ≠ 0) {z : ℂ} (h : z + x ≠ 0) :
    markH x hx (pt z) = pt (x*z/(z+x)) := by
  rw [markH_apply]
  have e : invert (OnePoint.map (fun z : ℂ => z + x) (pt z)) = pt (z+x)⁻¹ := by
    show (if z + (x:ℂ) = 0 then pole else pt (z + (x:ℂ))⁻¹) = _
    rw [if_neg h]
  rw [e]
  show pt (-((x:ℂ)^2) * (z+x)⁻¹ + x) = _
  congr 1
  field_simp
  ring

theorem markH_neg (x : ℝ) (hx : x ≠ 0) : markH x hx (pt (-(x:ℂ))) = pole := by
  rw [markH_apply]
  have e : invert (OnePoint.map (fun z : ℂ => z + x) (pt (-(x:ℂ)))) = pole := by
    show (if -(x:ℂ) + (x:ℂ) = 0 then pole else pt (-(x:ℂ) + (x:ℂ))⁻¹) = _
    rw [if_pos (by ring)]
  rw [e]
  rfl

theorem markH_pole (x : ℝ) (hx : x ≠ 0) : markH x hx pole = pt x := by
  rw [markH_apply]
  have e : invert (OnePoint.map (fun z : ℂ => z + x) pole) = pt 0 := rfl
  rw [e]
  show pt (-((x:ℂ)^2) * 0 + x) = _
  simp

theorem markH_zero (x : ℝ) (hx : x ≠ 0) : markH x hx (pt 0) = pt 0 := by
  rw [markH_pt x hx (by simpa using Complex.ofReal_ne_zero.2 hx)]
  simp

theorem add_real_ne {z : ℂ} (hz : 0 < z.im) (x : ℝ) : z + x ≠ 0 := by
  intro h
  have := congrArg Complex.im h
  simp at this
  linarith

theorem mark_im (x : ℝ) (hx : x ≠ 0) {z : ℂ} (hz : 0 < z.im) : 0 < (x*z/(z+x)).im := by
  have h := add_real_ne hz x
  have hn : 0 < Complex.normSq (z+x) := Complex.normSq_pos.2 h
  have e : (x*z/(z+x)).im = x^2 * z.im / Complex.normSq (z+x) := by
    rw [Complex.div_im]
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
      Complex.add_im]
    ring
  rw [e]
  have hx2 : 0 < x^2 := by positivity
  positivity

theorem mem_half' {z : ℂ} : pt z ∈ half ↔ 0 < z.im := by
  constructor
  · rintro ⟨w, hw, e⟩
    exact (OnePoint.coe_injective e : w = z) ▸ hw
  · intro h; exact ⟨z, h, rfl⟩

theorem mapsTo_markH (x : ℝ) (hx : x ≠ 0) : MapsTo (markH x hx) half half := by
  rintro _ ⟨z, hz, rfl⟩
  rw [markH_pt x hx (add_real_ne hz x)]
  exact mem_half'.2 (mark_im x hx hz)

theorem markH_inv (x : ℝ) (hx : x ≠ 0) {z : ℂ} (hz : 0 < z.im) :
    markH x hx (markH (-x) (neg_ne_zero.2 hx) (pt z)) = pt z := by
  have h := add_real_ne hz (-x)
  have h2 := mark_im (-x) (neg_ne_zero.2 hx) hz
  rw [markH_pt _ _ h, markH_pt x hx (add_real_ne h2 x)]
  congr 1
  have hxc : (x:ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hx
  have key : ((-x : ℝ):ℂ) * z / (z + ((-x:ℝ):ℂ)) + (x:ℂ) = -(x:ℂ)^2 / (z + ((-x:ℝ):ℂ)) := by
    rw [div_add' _ _ _ h]
    congr 1
    push_cast
    ring
  rw [key]
  push_cast at h ⊢
  field_simp

theorem stripChart_markH (x : ℝ) (hx : x ≠ 0) : StripChart (markH x hx) half (pt 0) (pt x) := by
  have hreg := IGBlueprint.Lib.N1_2.isRegion_half
  have hbij : BijOn (markH x hx) half half := by
    refine ⟨mapsTo_markH x hx, (markH x hx).injective.injOn, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨_, mapsTo_markH (-x) (neg_ne_zero.2 hx) ⟨z, hz, rfl⟩, markH_inv x hx hz⟩
  refine ⟨⟨⟨⟨hreg, hreg, hbij, (markH x hx).continuous.continuousOn, ?_⟩,
    (markH x hx).continuous.continuousOn⟩, markH_zero x hx, markH_pole x hx⟩,
    (markH x hx).injective.injOn⟩
  intro z hz _
  have hz' : 0 < z.im := mem_half'.1 hz
  have h : DifferentiableAt ℂ (fun w : ℂ => x*w/(w+x)) z :=
    ((differentiableAt_const _).mul differentiableAt_id).div
      (differentiableAt_id.add (differentiableAt_const _)) (add_real_ne hz' x)
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz'] with w hw
  show value (markH x hx (pt w)) = _
  rw [markH_pt x hx (add_real_ne hw x)]
  rfl

/-- A strip chart re-marked at the image of a real point is a strip chart of the same region. -/
theorem stripChart_remark {f : SphereMap} {U : Region} {a b : Sph} (hf : StripChart f U a b)
    (hU : pole ∉ U) (x : ℝ) (hx : x ≠ 0) : StripChart (f ∘ markH x hx) U a (f (pt x)) := by
  have h := IGBlueprint.Lib.N17_2Comp.stripChart_comp hU hf (stripChart_markH x hx) subset_rfl
  rwa [hf.1.1.1.2.2.1.image_eq, hf.1.2.1] at h

/-! ### A boundary arc -/

theorem chart_image {f : SphereMap} {U : Region} {a b : Sph} (hf : StripChart f U a b) :
    f '' closure half = closure U := by
  have hc : IsCompact (closure half) := (isClosed_closure : IsClosed (closure half)).isCompact
  have hb := hf.1.1.1.2.2.1
  refine Subset.antisymm ?_ ?_
  · have := hf.1.1.2.image_closure
    rwa [hb.image_eq] at this
  · refine closure_minimal ?_ (hc.image_of_continuousOn hf.1.1.2).isClosed
    rw [← hb.image_eq]
    exact image_mono subset_closure

theorem chart_boundary {f : SphereMap} {U : Region} {a b : Sph} (hf : StripChart f U a b) {z : Sph}
    (hz : z ∈ closure half) (hn : z ∉ half) : f z ∉ U := by
  intro h
  obtain ⟨w, hw, e⟩ := hf.1.1.1.2.2.1.surjOn h
  exact hn (hf.2 (subset_closure hw) hz e ▸ hw)

theorem realPt_mem_closure (t : ℝ) : realPt t ∈ closure half := by
  rw [closure_half_eq]
  exact mem_insert_of_mem _ ⟨t, by simp, rfl⟩

theorem realPt_notMem (t : ℝ) : realPt t ∉ half := by
  intro h
  have := mem_half'.1 h
  simp at this

/-- A simple arc in the boundary of the region, from the marked start to the image of a real point `x`
and missing the marked end, is the image of the segment from `0` to `x`. -/
theorem preimage_arc {f : SphereMap} {U : Region} {a b : Sph} (hf : StripChart f U a b)
    (φ : ℝ → Sph) (hφ : ContinuousOn φ (Icc 0 1)) (hinj : InjOn φ (Icc 0 1)) (h0 : φ 0 = a) {x : ℝ}
    (h1 : φ 1 = f (realPt x)) (hmem : ∀ t ∈ Icc (0:ℝ) 1, φ t ∈ closure U ∧ φ t ∉ U)
    (hb : ∀ t ∈ Icc (0:ℝ) 1, φ t ≠ b) {z : Sph} (hz : z ∈ closure half) (hfz : f z ∈ φ '' Icc 0 1) :
    ∃ τ ∈ uIcc 0 x, z = realPt τ := by
  have himg := chart_image hf
  set g := InverseOn f (closure half) with hg
  have gspec : ∀ y ∈ closure U, g y ∈ closure half ∧ f (g y) = y := by
    intro y hy
    rw [← himg] at hy
    exact Classical.epsilon_spec (p := fun w => w ∈ closure half ∧ f w = y) hy
  have guniq : ∀ w ∈ closure half, g (f w) = w := by
    intro w hw
    have h := gspec (f w) (himg ▸ mem_image_of_mem f hw)
    exact hf.2 h.1 hw h.2
  have gcont : ContinuousOn g (closure U) := by
    intro y hy
    have hy' := gspec y hy
    haveI : CompactSpace (closure half) :=
      isCompact_iff_compactSpace.1 ((isClosed_closure : IsClosed (closure half)).isCompact)
    let F : closure half → closure U := fun w => ⟨f w.1, himg ▸ mem_image_of_mem f w.2⟩
    have hFc : Continuous F := (continuousOn_iff_continuous_restrict.1 hf.1.1.2).subtype_mk _
    have hFb : Function.Bijective F := by
      refine ⟨fun v w h => Subtype.ext (hf.2 v.2 w.2 (congrArg Subtype.val h)), fun u => ?_⟩
      exact ⟨⟨g u.1, (gspec u.1 u.2).1⟩, Subtype.ext (gspec u.1 u.2).2⟩
    let e := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective F hFb) hFc
    have he : (fun u : closure U => g u.1) = fun u => (e.symm u).1 := by
      funext u
      have h : f (e.symm u).1 = u.1 := congrArg Subtype.val (e.apply_symm_apply u)
      show g u.1 = _
      rw [← h]
      exact guniq _ (e.symm u).2
    have : ContinuousOn g (closure U) := by
      rw [continuousOn_iff_continuous_restrict]
      show Continuous fun u : closure U => g u.1
      rw [he]
      exact continuous_subtype_val.comp e.symm.continuous
    exact this y hy
  -- the parameter of the arc is real
  have hreal : ∀ t ∈ Icc (0:ℝ) 1, ∃ τ : ℝ, g (φ t) = realPt τ := by
    intro t ht
    have h := gspec _ (hmem t ht).1
    have hn : g (φ t) ∉ half := fun hh => (hmem t ht).2 (h.2 ▸ hf.1.1.1.2.2.1.mapsTo hh)
    have h1 := h.1
    rw [closure_half_eq] at h1
    rcases h1 with hp | ⟨w, hw, e⟩
    · have h2 : f (g (φ t)) = b := by rw [hp]; exact hf.1.2.2
      exact absurd (h.2.symm.trans h2) (hb t ht)
    · refine ⟨w.re, ?_⟩
      rw [← e]
      have hw0 : w.im = 0 := by
        refine le_antisymm (not_lt.1 fun hlt => hn ?_) hw
        rw [← e]; exact mem_half'.2 hlt
      show pt w = pt (w.re : ℂ)
      congr 1
      exact Complex.ext rfl (by simp [hw0])
  set τ : ℝ → ℝ := fun t => (value (g (φ t))).re with hτ
  have hgτ : ∀ t ∈ Icc (0:ℝ) 1, g (φ t) = realPt (τ t) := by
    intro t ht
    obtain ⟨s, hs⟩ := hreal t ht
    have : τ t = s := by simp only [hτ, hs]; rfl
    rw [this, hs]
  have hτc : ContinuousOn τ (Icc 0 1) := by
    refine ContinuousOn.congr (f := fun t => (value (g (φ t))).re) ?_ (fun _ _ => rfl)
    refine Complex.continuous_re.comp_continuousOn ?_
    have hgc : ContinuousOn (g ∘ φ) (Icc 0 1) := gcont.comp hφ fun t ht => (hmem t ht).1
    intro t ht
    have h1 : Tendsto (fun s => pt ((τ s : ℂ))) (𝓝[Icc 0 1] t) (𝓝 (pt ((τ t : ℂ)))) := by
      have := (hgc t ht).tendsto.congr' (eventually_nhdsWithin_of_forall fun s hs => hgτ s hs :
        ∀ᶠ s in 𝓝[Icc (0:ℝ) 1] t, (g ∘ φ) s = pt ((τ s : ℂ)))
      rwa [show (g ∘ φ) t = pt ((τ t : ℂ)) from hgτ t ht] at this
    have h2 : Tendsto (fun s => ((τ s : ℂ))) (𝓝[Icc 0 1] t) (𝓝 (τ t : ℂ)) :=
      OnePoint.isOpenEmbedding_coe.isInducing.tendsto_nhds_iff.2 h1
    have h3 : ∀ s ∈ Icc (0:ℝ) 1, value (g (φ s)) = (τ s : ℂ) := by
      intro s hs
      rw [hgτ s hs]; rfl
    show Tendsto (fun s => value (g (φ s))) (𝓝[Icc 0 1] t) (𝓝 (value (g (φ t))))
    rw [h3 t ht]
    exact h2.congr' (eventually_nhdsWithin_of_forall fun s hs => (h3 s hs).symm)
  have hτi : InjOn τ (Icc 0 1) := by
    intro s hs t ht h
    refine hinj hs ht ?_
    rw [← (gspec _ (hmem s hs).1).2, ← (gspec _ (hmem t ht).1).2, hgτ s hs, hgτ t ht, h]
  have hτ0 : τ 0 = 0 := by
    have h : g (φ 0) = pt 0 := by
      rw [h0, ← hf.1.2.1]
      exact guniq _ (realPt_mem_closure 0)
    simp only [hτ, h]; rfl
  have hτ1 : τ 1 = x := by
    have h : g (φ 1) = realPt x := by
      rw [h1]; exact guniq _ (realPt_mem_closure x)
    simp only [hτ, h]; rfl
  obtain ⟨t, ht, e⟩ := hfz
  have hz' : z = realPt (τ t) := by
    rw [← hgτ t ht, e]; exact (guniq z hz).symm
  refine ⟨τ t, ?_, hz'⟩
  rcases hτc.strictMonoOn_of_injOn_Icc' zero_le_one hτi with hm | hm
  · have a := hm.monotoneOn (left_mem_Icc.2 zero_le_one) ht ht.1
    have c := hm.monotoneOn ht (right_mem_Icc.2 zero_le_one) ht.2
    rw [hτ0] at a; rw [hτ1] at c
    exact Icc_subset_uIcc ⟨a, c⟩
  · have a := hm.antitoneOn (left_mem_Icc.2 zero_le_one) ht ht.1
    have c := hm.antitoneOn ht (right_mem_Icc.2 zero_le_one) ht.2
    rw [hτ0] at a; rw [hτ1] at c
    exact Icc_subset_uIcc' ⟨c, a⟩

/-! ### Cumulative weights -/

theorem cum_eq_sum (w : Word) (s : Side) (r : ℝ) :
    w.cum s r = ((w.atSide s).map fun m => if |m.1| ≤ r then m.2 else 0).sum := by
  unfold Word.cum
  exact Fin.sum_univ_fun_getElem (w.atSide s) (fun m => if |m.1| ≤ r then m.2 else 0)

theorem cum_eq_of_no_mark (w : Word) (s : Side) {r r' : ℝ} (h : r ≤ r')
    (hn : ∀ m ∈ w.atSide s, |m.1| ∉ Ioc r r') : w.cum s r' = w.cum s r := by
  rw [cum_eq_sum, cum_eq_sum]
  congr 1
  refine List.map_congr_left fun m hm => ?_
  have : |m.1| ≤ r' ↔ |m.1| ≤ r :=
    ⟨fun h1 => not_lt.1 fun h2 => hn m hm ⟨h2, h1⟩, fun h1 => h1.trans h⟩
  simp only [this]

theorem cum_right (w : Word) (s : Side) (r : ℝ) : ∀ᶠ r' in 𝓝[≥] r, w.cum s r' = w.cum s r := by
  have h : ∀ᶠ r' in 𝓝[≥] r, ∀ i : Fin (w.atSide s).length,
      |((w.atSide s).get i).1| ≤ r' ↔ |((w.atSide s).get i).1| ≤ r := by
    rw [eventually_all]
    intro i
    by_cases hi : |((w.atSide s).get i).1| ≤ r
    · filter_upwards [self_mem_nhdsWithin] with r' hr'
      exact iff_of_true (hi.trans hr') hi
    · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (not_le.1 hi))] with r' hr'
      exact iff_of_false (not_le.2 hr') hi
  filter_upwards [h] with r' hr'
  unfold Word.cum
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [hr' i]

theorem ready_of {w : Word} (hw : w.ordered) (h : ∀ s, -2 < w.cum s 0) : w.ready := by
  have zero : ∀ e : Side, (∑ i : Fin (w.atSide e).length,
      if |((w.atSide e).get i).1| ≤ 0 then ((w.atSide e).get i).2 else 0) = w.cum e 0 := fun e => rfl
  have hL : (∑ i ∈ Finset.univ.filter (fun i => w.xL i = 0), w.ρL i) = w.cum .left 0 := by
    rw [Finset.sum_filter, ← zero .left]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Word.xL, Word.ρL, abs_nonpos_iff]
    rfl
  have hR : (∑ i ∈ Finset.univ.filter (fun i => w.xR i = 0), w.ρR i) = w.cum .right 0 := by
    rw [Finset.sum_filter, ← zero .right]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Word.xR, Word.ρR, abs_nonpos_iff]
    rfl
  refine ⟨hw, ?_⟩
  rintro (hc | hc)
  · rw [hL] at hc; linarith [h .left]
  · rw [hR] at hc; linarith [h .right]

theorem ready_cum {w : Word} (hw : w.ready) (s : Side) : -2 < w.cum s 0 := by
  have zero : ∀ e : Side, (∑ i : Fin (w.atSide e).length,
      if |((w.atSide e).get i).1| ≤ 0 then ((w.atSide e).get i).2 else 0) = w.cum e 0 := fun e => rfl
  by_contra hc
  rw [not_lt] at hc
  refine hw.2 ?_
  cases s
  · refine Or.inl (le_of_eq_of_le ?_ hc)
    rw [Finset.sum_filter, ← zero .left]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Word.xL, Word.ρL, abs_nonpos_iff]
    rfl
  · refine Or.inr (le_of_eq_of_le ?_ hc)
    rw [Finset.sum_filter, ← zero .right]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Word.xR, Word.ρR, abs_nonpos_iff]
    rfl

/-- Away from its marks the boundary data of a word is read from the cumulative weights. -/
theorem heights_eq_cum {w : Word} (hw : w.ordered) (q : ℝ) {x : ℝ} (hx : x ∉ w.breaks) :
    w.heights q x = if x < 0 then -(π / Real.sqrt q) * (1 + w.cum .left (-x))
      else (π / Real.sqrt q) * (1 + w.cum .right x) := by
  have hne : ∀ m ∈ w.left ++ w.right, m.1 ≠ x := by
    intro m hm e
    exact hx (Finset.mem_insert_of_mem (List.mem_toFinset.2 (List.mem_map.2 ⟨m, hm, e⟩)))
  obtain ⟨-, hL, -, hR⟩ := hw
  show InteractingSLE.forceBoundaryData q w.ρL w.ρR w.xL w.xR x = _
  unfold InteractingSLE.forceBoundaryData
  split
  · next h =>
    congr 2
    show _ = ∑ i : Fin w.left.length, if |(w.left.get i).1| ≤ -x then (w.left.get i).2 else 0
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h0 : (w.left.get i).1 ≤ 0 := hL i
    have h1 : (w.left.get i).1 ≠ x := hne _ (List.mem_append_left _ (List.get_mem _ _))
    have : x < (w.left.get i).1 ↔ |(w.left.get i).1| ≤ -x := by
      rw [abs_of_nonpos h0, neg_le_neg_iff]
      exact ⟨le_of_lt, fun h => lt_of_le_of_ne h (Ne.symm h1)⟩
    show (if x < (w.left.get i).1 then (w.left.get i).2 else 0) = _
    simp only [this]
  · next h =>
    congr 2
    show _ = ∑ i : Fin w.right.length, if |(w.right.get i).1| ≤ x then (w.right.get i).2 else 0
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h0 : 0 ≤ (w.right.get i).1 := hR i
    show (if (w.right.get i).1 ≤ x then (w.right.get i).2 else 0) = _
    simp only [abs_of_nonneg h0]

/-! ### A word with prescribed step weights -/

def jumps (σ : ℝ) (c : ℝ → ℝ) : ℝ → List ℝ → Marks
  | _, [] => []
  | p, a :: t => (σ*a, c a - c p) :: jumps σ c a t

theorem jumps_fst (σ : ℝ) (c : ℝ → ℝ) (p : ℝ) (l : List ℝ) :
    (jumps σ c p l).map Prod.fst = l.map (σ * ·) := by
  induction l generalizing p with
  | nil => rfl
  | cons a t ih => simp [jumps, ih]

theorem jumps_sum {σ : ℝ} (hσ : |σ| = 1) (c : ℝ → ℝ) (r : ℝ) (p : ℝ) (l : List ℝ)
    (hl : (p :: l).Pairwise (· < ·)) (hp : 0 ≤ p) (hr : p ≤ r) :
    ∃ q ∈ p :: l, q ≤ r ∧ (∀ a ∈ l, a ≤ r → a ≤ q) ∧
      ((jumps σ c p l).map fun m => if |m.1| ≤ r then m.2 else 0).sum = c q - c p := by
  induction l generalizing p with
  | nil => exact ⟨p, by simp, hr, by simp, by simp [jumps]⟩
  | cons a t ih =>
    rw [List.pairwise_cons] at hl
    have hpa : p < a := hl.1 a (by simp)
    have ha : 0 ≤ a := hp.trans hpa.le
    have habs : |σ*a| = a := by rw [abs_mul, hσ, one_mul, abs_of_nonneg ha]
    by_cases har : a ≤ r
    · obtain ⟨q, hq, qr, qmax, e⟩ := ih a hl.2 ha har
      have haq : a ≤ q := by
        rcases List.mem_cons.1 hq with rfl | hq'
        · exact le_rfl
        · exact ((List.pairwise_cons.1 hl.2).1 q hq').le
      refine ⟨q, List.mem_cons_of_mem _ hq, qr, fun b hb hbr => ?_, ?_⟩
      · rcases List.mem_cons.1 hb with rfl | hb'
        · exact haq
        · exact qmax b hb' hbr
      · simp only [jumps, List.map_cons, List.sum_cons, habs, if_pos har, e]
        ring
    · have gt : ∀ b ∈ a :: t, r < b := by
        intro b hb
        rcases List.mem_cons.1 hb with rfl | hb'
        · exact not_le.1 har
        · exact (not_le.1 har).trans ((List.pairwise_cons.1 hl.2).1 b hb')
      refine ⟨p, by simp, hr, fun b hb hbr => absurd hbr (not_le.2 (gt b hb)), ?_⟩
      rw [sub_self]
      refine List.sum_eq_zero fun v hv => ?_
      obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hv
      have h1 : m.1 ∈ (a :: t).map (σ * ·) := jumps_fst σ c p (a :: t) ▸ List.mem_map_of_mem hm
      obtain ⟨b, hb, e⟩ := List.mem_map.1 h1
      have hb0 : 0 ≤ b := by
        have := gt b hb
        linarith
      have : ¬ |m.1| ≤ r := by
        rw [← e]
        show ¬ |σ*b| ≤ r
        rw [abs_mul, hσ, one_mul, abs_of_nonneg hb0]
        exact not_le.2 (gt b hb)
      simp [this]

/-- A ready word whose cumulative weights are a given right step function. -/
theorem exists_jumpWord (c : Side → ℝ → ℝ) (J : Side → Finset ℝ) (hJ : ∀ s, ∀ a ∈ J s, 0 < a)
    (hstep : ∀ s r r', 0 ≤ r → r ≤ r' → (∀ a ∈ J s, a ≤ r' → a ≤ r) → c s r' = c s r)
    (h0 : ∀ s, -2 < c s 0) : ∃ w : Word, w.ready ∧ ∀ s r, 0 ≤ r → w.cum s r = c s r := by
  set l : Side → List ℝ := fun s => (J s).sort (· ≤ ·) with hl
  have sorted : ∀ s, (0 :: l s).Pairwise (· < ·) := by
    intro s
    rw [List.pairwise_cons]
    refine ⟨fun a ha => hJ s a ((Finset.mem_sort _).1 ha), ?_⟩
    exact List.sortedLT_iff_pairwise.1 (Finset.sortedLT_sort (J s))
  set w : Word := ⟨(-1*0, c .left 0) :: jumps (-1) (c .left) 0 (l .left),
    (1*0, c .right 0) :: jumps 1 (c .right) 0 (l .right)⟩ with hw
  have hside : ∀ s : Side, w.atSide s = (s.sign*0, c s 0) :: jumps s.sign (c s) 0 (l s) := by
    intro s; cases s <;> rfl
  have hfst : ∀ s : Side, (w.atSide s).map Prod.fst = (0 :: l s).map (s.sign * ·) := by
    intro s
    rw [hside, List.map_cons, jumps_fst, List.map_cons]
  have cum : ∀ s r, 0 ≤ r → w.cum s r = c s r := by
    intro s r hr
    obtain ⟨q, hq, qr, qmax, e⟩ := jumps_sum (sign_abs s) (c s) r 0 (l s) (sorted s) le_rfl hr
    have hq0 : 0 ≤ q := by
      rcases List.mem_cons.1 hq with rfl | hq'
      · exact le_rfl
      · exact ((List.pairwise_cons.1 (sorted s)).1 q hq').le
    rw [cum_eq_sum, hside, List.map_cons, List.sum_cons, e]
    have : |s.sign * (0:ℝ)| ≤ r := by simpa using hr
    rw [if_pos this]
    have key : c s r = c s q := hstep s q r hq0 qr fun a ha har =>
      qmax a ((Finset.mem_sort _).2 ha) har
    rw [key]
    ring
  have ord : w.ordered := by
    have get : ∀ (s : Side) (i : Fin (w.atSide s).length),
        ((w.atSide s).get i).1 = s.sign * (0 :: l s)[i.val]'(by
          have := congrArg List.length (hfst s)
          simp only [List.length_map] at this
          omega) := by
      intro s i
      have h := congrArg (fun L => L[i.val]?) (hfst s)
      simp only [List.getElem?_map] at h
      have h1 : i.val < (0 :: l s).length := by
        have := congrArg List.length (hfst s)
        simp only [List.length_map] at this
        omega
      rw [List.getElem?_eq_getElem i.2, List.getElem?_eq_getElem h1] at h
      exact Option.some.inj h
    have mono : ∀ (s : Side) (i j : ℕ) (hj : j < (0 :: l s).length) (hij : i ≤ j),
        (0 :: l s)[i]'(lt_of_le_of_lt hij hj) ≤ (0 :: l s)[j] := by
      intro s i j hj hij
      rcases eq_or_lt_of_le hij with rfl | h
      · exact le_rfl
      · exact (List.pairwise_iff_getElem.1 (sorted s) i j (lt_of_le_of_lt hij hj) hj h).le
    have nonneg : ∀ (s : Side) (i : ℕ) (hi : i < (0 :: l s).length), 0 ≤ (0 :: l s)[i] := by
      intro s i hi
      exact mono s 0 i hi (Nat.zero_le _)
    refine ⟨fun i j hij => ?_, fun i => ?_, fun i j hij => ?_, fun i => ?_⟩
    · have a := get .left i
      have b := get .left j
      show ((w.atSide .left).get j).1 ≤ ((w.atSide .left).get i).1
      rw [a, b]
      simp only [Side.sign, neg_one_mul]
      exact neg_le_neg (mono .left i.val j.val _ hij)
    · show ((w.atSide .left).get i).1 ≤ 0
      rw [get .left i]
      simp only [Side.sign, neg_one_mul]
      exact neg_nonpos.2 (nonneg .left _ _)
    · show ((w.atSide .right).get i).1 ≤ ((w.atSide .right).get j).1
      rw [get .right i, get .right j]
      simp only [Side.sign, one_mul]
      exact mono .right i.val j.val _ hij
    · show 0 ≤ ((w.atSide .right).get i).1
      rw [get .right i]
      simp only [Side.sign, one_mul]
      exact nonneg .right _ _
  exact ⟨w, ready_of ord fun s => (cum s 0 le_rfl).symm ▸ h0 s, cum⟩

/-- The word which agrees with `v` before `T` and takes the values of `f` after it. -/
theorem exists_retarget_word (v : Word) (hv : v.ready) (T : Side → ℝ) (hT : ∀ s, 0 < T s)
    (J : Side → Finset ℝ) (f : Side → ℝ → ℝ)
    (hf : ∀ s r r', T s ≤ r → r ≤ r' → (∀ a ∈ J s, a ∉ Icc r r') → f s r' = f s r) :
    ∃ w : Word, w.ready ∧ (∀ s r, 0 ≤ r → r < T s → w.cum s r = v.cum s r) ∧
      ∀ s r, T s ≤ r → r ∉ J s → w.cum s r = f s r := by
  classical
  set nx : Side → ℝ → ℝ := fun s r =>
    if h : ((J s).filter (r < ·)).Nonempty then (r + ((J s).filter (r < ·)).min' h) / 2 else r + 1
  have nxgt : ∀ s r, r < nx s r ∧ ∀ a ∈ J s, r < a → nx s r < a := by
    intro s r
    simp only [nx]
    split
    · next h =>
      have hm := (Finset.mem_filter.1 (((J s).filter (r < ·)).min'_mem h)).2
      refine ⟨by linarith, fun a ha hra => ?_⟩
      have := ((J s).filter (r < ·)).min'_le a (Finset.mem_filter.2 ⟨ha, hra⟩)
      linarith
    · next h =>
      exact ⟨by linarith, fun a ha hra => absurd ⟨a, Finset.mem_filter.2 ⟨ha, hra⟩⟩ h⟩
  have gap : ∀ s r u u', T s ≤ r → r < u → r < u' → (∀ a ∈ J s, r < a → u < a) →
      (∀ a ∈ J s, r < a → u' < a) → f s u = f s u' := by
    intro s r u u' hr hu hu' h h'
    rcases le_total u u' with huu | huu
    · refine (hf s u u' (hr.trans hu.le) huu fun a ha hm => ?_).symm
      exact absurd (h' a ha (hu.trans_le hm.1)) (not_lt.2 hm.2)
    · refine hf s u' u (hr.trans hu'.le) huu fun a ha hm => ?_
      exact absurd (h a ha (hu'.trans_le hm.1)) (not_lt.2 hm.2)
  set c : Side → ℝ → ℝ := fun s r => if r < T s then v.cum s r else f s (nx s r) with hc
  set K : Side → Finset ℝ := fun s =>
    (((v.atSide s).map fun m => |m.1|).toFinset.filter fun a => 0 < a ∧ a < T s) ∪ {T s} ∪
      (J s).filter (T s < ·)
  have KT : ∀ s, T s ∈ K s := fun s =>
    Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton_self _))
  obtain ⟨w, hw, cum⟩ := exists_jumpWord c K (by
    intro s a ha
    simp only [K, Finset.mem_union, Finset.mem_filter, Finset.mem_singleton] at ha
    rcases ha with (⟨-, h, -⟩ | rfl) | ⟨-, h⟩
    · exact h
    · exact hT s
    · exact (hT s).trans h) (by
    intro s r r' hr hrr hK
    by_cases h' : r' < T s
    · have h : r < T s := hrr.trans_lt h'
      simp only [hc, if_pos h, if_pos h']
      refine cum_eq_of_no_mark v s hrr fun m hm hmem => ?_
      have : |m.1| ∈ K s := by
        refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨?_, ?_, ?_⟩))
        · exact List.mem_toFinset.2 (List.mem_map.2 ⟨m, hm, rfl⟩)
        · exact hr.trans_lt hmem.1
        · exact hmem.2.trans_lt h'
      exact absurd (hK _ this hmem.2) (not_le.2 hmem.1)
    · have h : ¬ r < T s := fun h => h' <| by
        have := hK _ (KT s)
        by_contra h2
        exact absurd (this (not_lt.1 h')) (not_le.2 h)
      simp only [hc, if_neg h, if_neg h']
      have hTr : T s ≤ r := not_lt.1 h
      have no : ∀ a ∈ J s, r < a → r' < a := by
        intro a ha hra
        by_contra hc'
        have : a ∈ K s :=
          Finset.mem_union_right _ (Finset.mem_filter.2 ⟨ha, hTr.trans_lt hra⟩)
        exact absurd (hK a this (not_lt.1 hc')) (not_le.2 hra)
      refine gap s r _ _ hTr (hrr.trans_lt (nxgt s r').1) (nxgt s r).1 (fun a ha hra => ?_)
        (nxgt s r).2
      exact (nxgt s r').2 a ha (no a ha hra)) (by
    intro s
    simp only [hc, if_pos (hT s)]
    exact ready_cum hv s)
  refine ⟨w, hw, fun s r hr h => ?_, fun s r h hJ => ?_⟩
  · rw [cum s r hr]; simp only [hc, if_pos h]
  · rw [cum s r ((hT s).le.trans h)]
    simp only [hc, if_neg (not_lt.2 h)]
    refine hf s r _ h (nxgt s r).1.le fun a ha hm => ?_
    rcases eq_or_lt_of_le hm.1 with rfl | hlt
    · exact hJ ha
    · exact absurd ((nxgt s r).2 a ha hlt) (not_lt.2 hm.2)

/-! ### The far tails -/

theorem tendsto_realPt_pole (s : Side) :
    Tendsto (fun r : ℝ => realPt (s.sign * r)) atTop (𝓝[closure half] pole) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun r => realPt_mem_closure _⟩
  have h1 : Tendsto (fun r : ℝ => ((s.sign * r : ℝ) : ℂ)) atTop (coclosedCompact ℂ) := by
    rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact, ← comap_norm_atTop,
      tendsto_comap_iff]
    refine tendsto_abs_atTop_atTop.congr fun r => ?_
    show |r| = ‖((s.sign * r : ℝ) : ℂ)‖
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, sign_abs, one_mul]
  exact OnePoint.tendsto_coe_infty.comp h1

/-- If the chart ends inside the far edge, with a half disk of the region there, both boundary rays
are eventually on the far edge. -/
theorem eventually_far {g : SphereMap} {U : Region} {a b : Sph} (hg : StripChart g U a b) {M : ℝ}
    (hU : U ⊆ N78_2Host.band M) {w : ℂ} (hb : b = pt w) (hw : w.re = M)
    (hd : ∃ ρ > 0, ∀ z ∈ ball w ρ, z.re < M → pt z ∈ U) (s : Side) :
    ∀ᶠ r in atTop, g (realPt (s.sign * r)) ∈ line M := by
  obtain ⟨ρ, hρ, hd⟩ := hd
  have hlim : Tendsto (fun r => g (realPt (s.sign * r))) atTop (𝓝 (pt w)) := by
    have h := (hg.1.1.2 pole (by rw [closure_half_eq]; exact mem_insert _ _)).tendsto
    rw [hg.1.2.2, hb] at h
    exact h.comp (tendsto_realPt_pole s)
  have hnb : pt '' ball w ρ ∈ 𝓝 (pt w) :=
    (OnePoint.isOpenMap_coe _ isOpen_ball).mem_nhds ⟨w, mem_ball_self hρ, rfl⟩
  have hcl : closure U ⊆ insert pole (pt '' {z : ℂ | z.re ≤ M}) := by
    refine closure_minimal (fun p hp => ?_) ?_
    · obtain ⟨z, hz, rfl⟩ := hU hp
      exact mem_insert_of_mem _ ⟨z, hz.2.le, rfl⟩
    · rw [← isOpen_compl_iff]
      have e : (insert pole (pt '' {z : ℂ | z.re ≤ M}))ᶜ = pt '' {z : ℂ | M < z.re} := by
        ext p
        induction p using OnePoint.rec with
        | infty =>
          exact iff_of_false (fun h => h (mem_insert _ _))
            (fun ⟨z, _, e⟩ => OnePoint.coe_ne_infty z e)
        | coe u =>
          constructor
          · intro h
            exact ⟨u, (show M < u.re from not_le.1 fun hu => h (mem_insert_of_mem _ ⟨u, hu, rfl⟩)), rfl⟩
          · rintro ⟨z, hz, e⟩ (h | ⟨v, hv, e'⟩)
            · exact OnePoint.coe_ne_infty u h
            · rw [OnePoint.coe_injective e] at hz
              rw [OnePoint.coe_injective e'] at hv
              exact absurd (show M < u.re from hz) (not_lt.2 (show u.re ≤ M from hv))
      rw [e]
      exact OnePoint.isOpenMap_coe _ (isOpen_lt continuous_const Complex.continuous_re)
  filter_upwards [hlim hnb] with r hr
  obtain ⟨z, hz, e⟩ := hr
  have hm : g (realPt (s.sign * r)) ∈ closure U := by
    rw [← chart_image hg]; exact mem_image_of_mem g (realPt_mem_closure _)
  have hn := chart_boundary hg (realPt_mem_closure (s.sign * r)) (realPt_notMem _)
  rcases hcl hm with h | ⟨v, hv, ev⟩
  · exact absurd (e.trans h) (OnePoint.coe_ne_infty z)
  · have hvz : v = z := OnePoint.coe_injective (ev.trans e.symm)
    refine ⟨z, ?_, e⟩
    refine le_antisymm (hvz ▸ hv) (not_lt.1 fun hlt => hn ?_)
    show g (realPt (s.sign * r)) ∈ U
    have e' : g (realPt (s.sign * r)) = pt z := e.symm
    rw [e']; exact hd z hz hlt

/-- The parameters of a boundary ray on the far edge are a closed half line. -/
theorem far_threshold {g : SphereMap} {U : Region} {a b : Sph} (hg : StripChart g U a b) {M : ℝ}
    (hp : pole ∉ closure U) (ha : a ∉ line M) (s : Side)
    (hup : ∀ x t : ℝ, g (realPt x) ∈ line M → 1 ≤ t → g (realPt (t * x)) ∈ line M)
    (hev : ∀ᶠ r in atTop, g (realPt (s.sign * r)) ∈ line M) :
    ∃ T > 0, ∀ r, 0 ≤ r → (g (realPt (s.sign * r)) ∈ line M ↔ T ≤ r) := by
  set S := {r : ℝ | 0 ≤ r ∧ g (realPt (s.sign * r)) ∈ line M} with hS
  have hS0 : (0:ℝ) ∉ S := by
    rintro ⟨-, h⟩
    rw [mul_zero] at h
    exact ha (hg.1.2.1 ▸ h)
  have hne : S.Nonempty := by
    obtain ⟨r, h1, h2⟩ := (hev.and (eventually_ge_atTop 0)).exists
    exact ⟨r, h2, h1⟩
  have hbdd : BddBelow S := ⟨0, fun r h => h.1⟩
  have hcont : Continuous fun r : ℝ => g (realPt (s.sign * r)) :=
    hg.1.1.2.comp_continuous (OnePoint.continuous_coe.comp
      (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)))
      fun r => realPt_mem_closure _
  have hclosed : IsClosed S := by
    have e : S = Ici 0 ∩ (fun r : ℝ => g (realPt (s.sign * r))) ⁻¹' closure (line M) := by
      ext r
      refine and_congr_right fun _ => ⟨fun h => subset_closure h, fun h => ?_⟩
      have h1 : g (realPt (s.sign * r)) ≠ pole := by
        intro e
        refine hp ?_
        rw [← e]
        rw [← chart_image hg]; exact mem_image_of_mem g (realPt_mem_closure _)
      have hsub : closure (line M) ⊆ insert pole (line M) := by
        refine closure_minimal (subset_insert _ _) ?_
        rw [← isOpen_compl_iff]
        have e : (insert pole (line M))ᶜ = pt '' {z : ℂ | z.re ≠ M} := by
          ext p
          induction p using OnePoint.rec with
          | infty =>
            exact iff_of_false (fun h => h (mem_insert _ _))
              (fun ⟨z, _, e⟩ => OnePoint.coe_ne_infty z e)
          | coe u =>
            constructor
            · intro h
              exact ⟨u, (show u.re ≠ M from fun hu => h (mem_insert_of_mem _ ⟨u, hu, rfl⟩)), rfl⟩
            · rintro ⟨z, hz, e⟩ (h | ⟨v, hv, e'⟩)
              · exact OnePoint.coe_ne_infty u h
              · rw [OnePoint.coe_injective e] at hz
                rw [OnePoint.coe_injective e'] at hv
                exact hz hv
        rw [e]
        exact OnePoint.isOpenMap_coe _ (isOpen_ne_fun Complex.continuous_re continuous_const)
      exact (hsub h).resolve_left h1
    rw [e]
    exact isClosed_Ici.inter (isClosed_closure.preimage hcont)
  have hmem := hclosed.csInf_mem hne hbdd
  refine ⟨sInf S, lt_of_le_of_ne hmem.1 fun h => hS0 (h ▸ hmem), fun r hr =>
    ⟨fun h => csInf_le hbdd ⟨hr, h⟩, fun h => ?_⟩⟩
  rcases eq_or_lt_of_le h with e | hlt
  · exact e ▸ hmem.2
  · have h0 : 0 < sInf S := lt_of_le_of_ne hmem.1 fun h => hS0 (h ▸ hmem)
    have h1 := hup (s.sign * sInf S) (r / sInf S) hmem.2 (by
      rw [le_div_iff₀ h0, one_mul]; exact h)
    have e : r / sInf S * (s.sign * sInf S) = s.sign * r := by field_simp
    rwa [e] at h1

/-- **The word of a chart which ends in the far edge**: `v` before the edge, and on the edge the values
`F` of the height, `F` being constant between the points of a locally finite set. -/
theorem exists_farWord {g : SphereMap} {U : Region} {a b : Sph} (hg : StripChart g U a b) {M : ℝ}
    (hp : pole ∉ closure U) (Ch : Set ℝ) (hCh : ∀ R, (Ch ∩ Icc (-R) R).Finite) (F : Side → ℝ → ℝ)
    (hF : ∀ s y y', (∀ z ∈ uIcc y y', z ∉ Ch) → F s y' = F s y) (T : Side → ℝ) (hT0 : ∀ s, 0 < T s)
    (hT : ∀ s r, 0 ≤ r → (g (realPt (s.sign * r)) ∈ line M ↔ T s ≤ r)) (v : Word) (hv : v.ready) :
    ∃ w : Word, w.ready ∧ (∀ s r, 0 ≤ r → g (realPt (s.sign * r)) ∉ line M → w.cum s r = v.cum s r) ∧
      ∀ (s : Side) (r u : ℝ), 0 ≤ r → g (realPt (s.sign * r)) = pt ((M : ℂ) + u * Complex.I) → u ∉ Ch →
        w.cum s r = F s u := by
  set y : Side → ℝ → ℝ := fun (s : Side) (r : ℝ) => (value (g (realPt (s.sign * r)))).im with hy
  have mem : ∀ (s : Side) (r : ℝ), g (realPt (s.sign * r)) ∈ closure U := fun s r => by
    rw [← chart_image hg]; exact mem_image_of_mem g (realPt_mem_closure _)
  have far : ∀ (s : Side) (r : ℝ), T s ≤ r → g (realPt (s.sign * r)) = pt ((M : ℂ) + y s r * Complex.I) := by
    intro s r h
    obtain ⟨z, hz, e⟩ := (hT s r ((hT0 s).le.trans h)).2 h
    have : y s r = z.im := by simp only [hy, ← e]; rfl
    rw [← e, this]
    congr 1
    exact Complex.ext (by simpa using hz) (by simp)
  have hcont : ∀ s : Side, Continuous fun r : ℝ => g (realPt (s.sign * r)) := fun s =>
    hg.1.1.2.comp_continuous (OnePoint.continuous_coe.comp
      (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)))
      fun r => realPt_mem_closure _
  have hinj : ∀ s, InjOn (y s) (Ici (T s)) := by
    intro s r hr r' hr' h
    have e : g (realPt (s.sign * r)) = g (realPt (s.sign * r')) := by
      rw [far s r hr, far s r' hr', h]
    have h1 := hg.2 (realPt_mem_closure _) (realPt_mem_closure _) e
    have h2 : s.sign * r = s.sign * r' := by
      have := OnePoint.coe_injective h1
      exact_mod_cast this
    have hs : s.sign ≠ 0 := by cases s <;> simp [Side.sign]
    exact mul_left_cancel₀ hs h2
  have yc : ∀ s, ContinuousOn (y s) (Ici (T s)) := by
    intro s r hr
    have h1 : Tendsto (fun r' => g (realPt (s.sign * r'))) (𝓝[Ici (T s)] r)
        (𝓝 (pt ((M : ℂ) + y s r * Complex.I))) := by
      rw [← far s r hr]
      exact ((hcont s).tendsto r).mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun r' => (M : ℂ) + y s r' * Complex.I) (𝓝[Ici (T s)] r)
        (𝓝 ((M : ℂ) + y s r * Complex.I)) := by
      refine OnePoint.isOpenEmbedding_coe.isInducing.tendsto_nhds_iff.2 (h1.congr' ?_)
      exact eventually_nhdsWithin_of_forall fun r' hr' => far s r' hr'
    have h3 := (Complex.continuous_im.tendsto _).comp h2
    have e : (Complex.im ∘ fun r' => (M : ℂ) + y s r' * Complex.I) = y s := by
      funext r'; simp
    rw [e] at h3
    have e2 : ((M : ℂ) + y s r * Complex.I).im = y s r := by simp
    rw [e2] at h3
    exact h3
  have bdd : ∃ R, ∀ s r, T s ≤ r → |y s r| ≤ R := by
    have hc : IsCompact (closure U) := isClosed_closure.isCompact
    have h1 : IsCompact (value '' closure U) := by
      refine hc.image_of_continuousOn fun p hpm => ?_
      have hne : p ≠ pole := fun e => hp (e ▸ hpm)
      obtain ⟨z, rfl⟩ := OnePoint.ne_infty_iff_exists.1 hne
      refine (OnePoint.continuousAt_coe.2 ?_).continuousWithinAt
      exact continuousAt_id
    obtain ⟨R, hR⟩ := h1.isBounded.exists_norm_le
    exact ⟨R, fun s r _ => (Complex.abs_im_le_norm _).trans (hR _ (mem_image_of_mem _ (mem s r)))⟩
  obtain ⟨R, hR⟩ := bdd
  have fin : ∀ s, {r | T s ≤ r ∧ y s r ∈ Ch}.Finite := by
    intro s
    refine Set.Finite.of_finite_image (f := y s) ((hCh R).subset ?_) ((hinj s).mono fun r h => h.1)
    rintro _ ⟨r, ⟨h1, h2⟩, rfl⟩
    exact ⟨h2, abs_le.1 (hR s r h1)⟩
  obtain ⟨w, hw, h1, h2⟩ := exists_retarget_word v hv T hT0 (fun s => (fin s).toFinset)
    (fun s r => F s (y s r)) (by
      intro s r r' hr hrr hn
      refine hF s _ _ fun z hz hzc => ?_
      have hsub : uIcc r r' ⊆ Ici (T s) := by
        rw [uIcc_of_le hrr]; exact fun u hu => hr.trans hu.1
      obtain ⟨u, hu, e⟩ := intermediate_value_uIcc ((yc s).mono hsub) hz
      have hu' : u ∈ Icc r r' := uIcc_of_le hrr ▸ hu
      exact hn u ((fin s).mem_toFinset.2 ⟨hr.trans hu'.1, e ▸ hzc⟩) hu')
  refine ⟨w, hw, fun s r hr hn => h1 s r hr (not_le.1 fun h => hn ((hT s r hr).2 h)),
    fun s r u hr he hu => ?_⟩
  have hTr : T s ≤ r := (hT s r hr).1 (he ▸ ⟨_, by simp, rfl⟩)
  have hyu : y s r = u := by
    simp only [hy, he]
    show ((M : ℂ) + u * Complex.I).im = u
    simp
  rw [h2 s r hTr ?_]
  · rw [hyu]
  · rw [(fin s).mem_toFinset]
    exact fun h => hu (hyu ▸ h.2)

/-! ### The two measure steps -/

theorem through_far {M : ℝ} {c : Curve} (h : pole ∉ c.trace) :
    c.through (line M) = c.through (closure (line M)) := by
  have hsub : closure (line M) ⊆ insert pole (line M) := by
    refine closure_minimal (subset_insert _ _) ?_
    have : IsClosed (insert pole (line M)) := by
      rw [← isOpen_compl_iff]
      have e : (insert pole (line M))ᶜ = pt '' {z : ℂ | z.re ≠ M} := by
        ext p
        induction p using OnePoint.rec with
        | infty =>
          exact iff_of_false (fun h => h (mem_insert _ _))
            (fun ⟨z, _, e⟩ => OnePoint.coe_ne_infty z e)
        | coe u =>
          constructor
          · intro h
            exact ⟨u, (show u.re ≠ M from fun hu => h (mem_insert_of_mem _ ⟨u, hu, rfl⟩)), rfl⟩
          · rintro ⟨z, hz, e⟩ (h | ⟨v, hv, e'⟩)
            · exact OnePoint.coe_ne_infty u h
            · rw [OnePoint.coe_injective e] at hz
              rw [OnePoint.coe_injective e'] at hv
              exact hz hv
      rw [e]
      exact OnePoint.isOpenMap_coe _ (isOpen_ne_fun Complex.continuous_re continuous_const)
    exact this
  have key : ∀ t ∈ unitInterval, (c.run t ∈ line M ↔ c.run t ∈ closure (line M)) := by
    intro t ht
    refine ⟨fun h => subset_closure h, fun h1 => (hsub h1).resolve_left fun e => ?_⟩
    exact h ⟨t, ht, e⟩
  have e : c.firstTime (line M) = c.firstTime (closure (line M)) := by
    unfold Curve.firstTime
    congr 2
    ext t
    exact and_congr_right fun ht => key t ht
  unfold Curve.through
  rw [e]

/-- Conditioning on an event which holds on `L` does not change the null sets on `L`. -/
theorem equivalent_normalize (ν : Measure Curve) [IsProbabilityMeasure ν] (E L : Set Curve)
    (hE : 0 < ν E) (h : ∀ᵐ B ∂ν, B ∈ L → B ∈ E) :
    Equivalent ((normalize (ν.restrict E)).restrict L) (ν.restrict L) := by
  have hu : (ν.restrict E) univ = ν E := by rw [Measure.restrict_apply_univ]
  have h0 : ((ν.restrict E) univ)⁻¹ ≠ 0 := by
    rw [hu]; exact ENNReal.inv_ne_zero.2 (measure_ne_top _ _)
  have key : ∀ S, MeasurableSet S →
      ((normalize (ν.restrict E)).restrict L S = 0 ↔ ν.restrict L S = 0) := by
    intro S hS
    rw [Measure.restrict_apply hS, Measure.restrict_apply hS]
    unfold IGBlueprint.normalize
    rw [Measure.smul_apply, smul_eq_mul, mul_eq_zero, or_iff_right h0]
    constructor
    · intro z
      have h1 : ν (S ∩ L ∩ E) = 0 :=
        le_antisymm (le_of_le_of_eq (Measure.le_restrict_apply _ _) z) bot_le
      have h2 : ν ((S ∩ L) \ E) = 0 := by
        refine le_antisymm (le_of_le_of_eq (measure_mono fun B hB => ?_) (ae_iff.1 h)) bot_le
        exact fun hh => hB.2 (hh hB.1.2)
      refine le_antisymm ?_ bot_le
      refine (measure_le_inter_add_sdiff ν (S ∩ L) E).trans ?_
      rw [h1, h2, add_zero]
    · intro z
      exact le_antisymm (le_of_le_of_eq (Measure.restrict_apply_le _ _) z) bot_le
  refine ⟨Measure.AbsolutelyContinuous.mk fun S hS z => (key S hS).2 z,
    Measure.AbsolutelyContinuous.mk fun S hS z => (key S hS).1 z⟩

end IGBlueprint.Lib.N78_2Mark
