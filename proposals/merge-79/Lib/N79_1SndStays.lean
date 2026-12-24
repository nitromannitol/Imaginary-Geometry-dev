import IGBlueprint.Lib.N79_1SndStaysPass

/-!
# Line 2 stays in the closure of the image of the new strip after the point of the force mark

Line 2 ends on the right of a simple path through the point of the force mark, and after that point it cannot come back to
it, so it stays on the right.  It does not run along line 1 or along its translate, so it is a limit of points which are
strictly between the two and on the right.  It remains that such points are read in the new region: this is stated here
as two parts which do not involve line 2.
-/

set_option autoImplicit false

noncomputable section
namespace IGBlueprint.Root79Stays

open IGBlueprint AnnularCut IGBlueprint.QGrow IGBlueprint.Root79Transport IGBlueprint.Root79Line2 IGBlueprint.Root79Tail
open IGBlueprint.Root79XCover
open Set Filter Topology Complex Metric IGBlueprint.Lib.N79_1RingEdge IGBlueprint.Lib.N29_1
open InteractingSLE.Foundations.Schoenflies InteractingSLE.Foundations.ThetaCurve
open scoped Real Classical
open IGBlueprint.Root79Pass

/-! ### The two sides of a path, with the connectedness of the right one -/

theorem gate' {x : ℂ} {Dm Dp : Set ℂ} {hm hp : ℝ → ℂ} {C1 C2 : ℝ} (mc : Continuous hm) (mi : InjOn hm (Iic 0))
    (m0 : hm 0 = x) (mD : ∀ t < 0, hm t ∈ Dm) (mC : ∀ t ≤ 0, |(hm t).re| ≤ C1)
    (mt : Tendsto (fun t => 1 * (hm t).im) atBot atBot) (pc : Continuous hp) (pi : InjOn hp (Iic 0)) (p0 : hp 0 = x)
    (pD : ∀ t < 0, hp t ∈ Dp) (pC : ∀ t ≤ 0, |(hp t).re| ≤ C2) (pt' : Tendsto (fun t => -1 * (hp t).im) atBot atBot)
    (hd : Disjoint Dm Dp) (xm : x ∉ Dm) (xp : x ∉ Dp) :
    ∃ Lf Rt : Set ℂ, IsOpen Lf ∧ IsOpen Rt ∧ Disjoint Lf Rt ∧ (∀ z, z ∉ Dm → z ∉ Dp → z ≠ x → z ∈ Lf ∨ z ∈ Rt) ∧
      IsPreconnected Rt ∧ (∀ t ≤ (0 : ℝ), hm t ∉ Rt ∧ hp t ∉ Rt) ∧
      ∃ C : ℝ, (∀ z : ℂ, z.re < -C → z ∈ Lf) ∧ (∀ z : ℂ, C < z.re → z ∈ Rt) := by
  set L : ℝ → ℂ := fun t => if t ≤ 0 then hm t else hp (-t) with hL
  have L1 : ∀ t ≤ (0 : ℝ), L t = hm t := fun t ht => if_pos ht
  have L2 : ∀ t : ℝ, ¬ t ≤ 0 → L t = hp (-t) := fun t ht => if_neg ht
  have Lc : Continuous L := by
    refine Continuous.if_le mc (pc.comp continuous_neg) continuous_id continuous_const fun t ht => ?_
    subst ht
    rw [neg_zero, m0, p0]
  have mne : ∀ t < (0 : ℝ), hm t ≠ x := fun t ht h => xm (h ▸ mD t ht)
  have pne : ∀ t < (0 : ℝ), hp t ≠ x := fun t ht h => xp (h ▸ pD t ht)
  have cross : ∀ a ≤ (0 : ℝ), ∀ b < (0 : ℝ), hm a ≠ hp b := by
    intro a ha b hb e
    rcases ha.lt_or_eq with h | h
    · exact Set.disjoint_left.1 hd (mD a h) (e ▸ pD b hb)
    · rw [h, m0] at e
      exact pne b hb e.symm
  have Li : Function.Injective L := by
    intro a b e
    by_cases ha : a ≤ 0 <;> by_cases hb : b ≤ 0
    · rw [L1 a ha, L1 b hb] at e
      exact mi ha hb e
    · rw [L1 a ha, L2 b hb] at e
      exact (cross a ha (-b) (by linarith [not_le.1 hb]) e).elim
    · rw [L2 a ha, L1 b hb] at e
      exact (cross b hb (-a) (by linarith [not_le.1 ha]) e.symm).elim
    · rw [L2 a ha, L2 b hb] at e
      exact neg_injective (pi (show -a ≤ 0 by linarith [not_le.1 ha]) (show -b ≤ 0 by linarith [not_le.1 hb]) e)
  set C : ℝ := max C1 C2 with hC
  have Lre : ∀ t, |(L t).re| ≤ C := by
    intro t
    by_cases ht : t ≤ 0
    · rw [L1 t ht]; exact (mC t ht).trans (le_max_left _ _)
    · rw [L2 t ht]; exact (pC (-t) (by linarith [not_le.1 ht])).trans (le_max_right _ _)
  set F : ℝ → ℂ := fun t => -I * L t with hF
  have Fre : ∀ t, (F t).re = (L t).im := fun t => by simp [hF]
  have Fim : ∀ t, (F t).im = -(L t).re := fun t => by simp [hF]
  have pF : ProperLine F := by
    refine ⟨continuous_const.mul Lc, fun a b e => Li (mul_left_cancel₀ (neg_ne_zero.2 I_ne_zero) e), ?_, ?_⟩
    · refine mt.congr' ((eventually_le_atBot (0 : ℝ)).mono fun t ht => ?_)
      show 1 * (hm t).im = (F t).re
      rw [one_mul, Fre, L1 t ht]
    · have := pt'.comp tendsto_neg_atTop_atBot
      have h2 : Tendsto (fun t : ℝ => (hp (-t)).im) atTop atTop := by
        refine (tendsto_neg_atBot_atTop.comp this).congr fun t => ?_
        show -(-1 * (hp (-t)).im) = (hp (-t)).im
        ring
      refine h2.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun t ht => ?_)
      show (hp (-t)).im = (F t).re
      rw [Fre, L2 t (not_le.2 ht)]
  obtain ⟨hU, hD, hdisj, hcov, -, hDc, ⟨Y₁, hY₁⟩, ⟨Y₂, hY₂⟩⟩ := pF.sides
  set k : ℂ → ℂ := fun z => -I * z with hk
  have kc : Continuous k := continuous_const.mul continuous_id
  have kre : ∀ z, (k z).re = z.im := fun z => by simp [hk]
  have kim : ∀ z, (k z).im = -z.re := fun z => by simp [hk]
  have far : ∀ w : ℂ, C < |w.im| → w ∈ (range F)ᶜ := by
    rintro w hw ⟨t, rfl⟩
    rw [Fim, abs_neg] at hw
    exact absurd (Lre t) (not_le.2 hw)
  have C0 : 0 ≤ C := (abs_nonneg _).trans (Lre 0)
  have upper : {w : ℂ | C < w.im} ⊆ upSet F := by
    have pc' : IsPreconnected {w : ℂ | C < w.im} := ((convex_Ioi C).linear_preimage imLm).isPreconnected
    have sub : {w : ℂ | C < w.im} ⊆ upSet F ∪ downSet F := by
      rw [hcov]
      exact fun w hw => far w (lt_of_lt_of_le hw (le_abs_self _))
    refine pc'.subset_left_of_subset_union hU hD hdisj sub ?_
    set y : ℝ := max Y₁ (C + 1) with hy
    have y1 : C < ((y : ℂ) * I).im := by
      simp; exact lt_of_lt_of_le (by linarith) (le_max_right Y₁ (C + 1))
    exact ⟨_, y1, hY₁ y (le_max_left _ _)⟩
  have lower : {w : ℂ | w.im < -C} ⊆ downSet F := by
    have pc' : IsPreconnected {w : ℂ | w.im < -C} := ((convex_Iio (-C)).linear_preimage imLm).isPreconnected
    have sub : {w : ℂ | w.im < -C} ⊆ downSet F ∪ upSet F := by
      rw [union_comm, hcov]
      intro w hw
      have hw' : w.im < -C := hw
      exact far w (lt_of_lt_of_le (by linarith) (neg_le_abs _))
    refine pc'.subset_left_of_subset_union hD hU hdisj.symm sub ?_
    set y : ℝ := min Y₂ (-C - 1) with hy
    have y1 : ((y : ℂ) * I).im < -C := by
      simp; exact lt_of_le_of_lt (min_le_right Y₂ (-C - 1)) (by linarith)
    exact ⟨_, y1, hY₂ y (min_le_left _ _)⟩
  have Rc : IsPreconnected (k ⁻¹' downSet F) := by
    have e : k ⁻¹' downSet F = (fun w : ℂ => I * w) '' downSet F := by
      ext z
      constructor
      · intro hz
        refine ⟨k z, hz, ?_⟩
        simp only [hk]; rw [← mul_assoc, mul_neg, I_mul_I, neg_neg, one_mul]
      · rintro ⟨w, hw, rfl⟩
        have : k (I * w) = w := by
          simp only [hk]; rw [← mul_assoc, neg_mul, I_mul_I, neg_neg, one_mul]
        show k (I * w) ∈ downSet F
        rwa [this]
    rw [e]
    exact hDc.image _ (continuous_const.mul continuous_id).continuousOn
  have miss : ∀ t : ℝ, L t ∉ k ⁻¹' downSet F := fun t h => by
    have : k (L t) ∈ (range F)ᶜ := hcov ▸ Or.inr h
    exact this ⟨t, rfl⟩
  refine ⟨k ⁻¹' upSet F, k ⁻¹' downSet F, hU.preimage kc, hD.preimage kc, hdisj.preimage k, ?_, Rc, fun t ht => ⟨?_, ?_⟩, C, ?_, ?_⟩
  · intro z zm zp zx
    have : k z ∈ (range F)ᶜ := by
      rintro ⟨t, e⟩
      have e' : L t = z := mul_left_cancel₀ (neg_ne_zero.2 I_ne_zero) e
      by_cases ht : t ≤ 0
      · rw [L1 t ht] at e'
        rcases ht.lt_or_eq with h | h
        · exact zm (e' ▸ mD t h)
        · rw [h, m0] at e'
          exact zx e'.symm
      · rw [L2 t ht] at e'
        exact zp (e' ▸ pD (-t) (by linarith [not_le.1 ht]))
    rw [← hcov] at this
    exact this
  · have := miss t
    rwa [L1 t ht] at this
  · rcases ht.lt_or_eq with h | h
    · have := miss (-t)
      rwa [L2 (-t) (by linarith), neg_neg] at this
    · have := miss 0
      rw [L1 0 le_rfl, m0] at this
      rw [h, p0]; exact this
  · intro z hz
    refine upper ?_
    show C < (k z).im
    rw [kim]; linarith
  · intro z hz
    refine lower ?_
    show (k z).im < -C
    rw [kim]; linarith


/-! ### The two open parts

Both are about line 1 and the grown cut only; line 2 enters only through the hypothesis that the lines are ordered.
`a` is the extended line 1 and `c` its translate, and the set considered is the part of the strip above `a` and below
`c`. -/

/-- If the point of the force mark of the grown cut is the point of the old force mark, every point of the strip
between the two lines is read in the new region. -/
def NoPinch : Prop :=
  ∀ (I J : AnnularCut) (A B G : Curve) (T : ℝ) (Φ Φc : ℂ → ℂ), Grown I J A T Φ → Closes I J Φ Φc → Second I A G →
    A.Prefix B → I.ordered (B, G) → LineFinite B →
    Φc (J.force * Complex.I) = I.force * Complex.I →
      ∀ z ∈ upSet (I.extendedLine B).pos, z ∈ downSet ((I.extendedLine B).translate 1).pos → z.re ∈ Ioo 0 I.modulus →
        I.logPoint z ∈ J.region

/-- Otherwise take two simple paths from the point `x` of the force mark, one going to `-i∞` below `a` or in the left
half plane below `x`, the other going to `+i∞` above `c` or in the left half plane above `x`.  Every point between the two
lines which is on the right of the path made of the two is read in the new region. -/
def RightOfCut : Prop :=
  ∀ (I J : AnnularCut) (A B G : Curve) (T : ℝ) (Φ Φc : ℂ → ℂ), Grown I J A T Φ → Closes I J Φ Φc → Second I A G →
    A.Prefix B → I.ordered (B, G) → LineFinite B →
    Φc (J.force * Complex.I) ≠ I.force * Complex.I →
      ∀ (hm hp : ℝ → ℂ) (R : Set ℂ), Continuous hm → Continuous hp → InjOn hm (Iic 0) → InjOn hp (Iic 0) →
        hm 0 = Φc (J.force * Complex.I) → hp 0 = Φc (J.force * Complex.I) →
        (∀ t < (0 : ℝ), hm t ∈ downSet (I.extendedLine B).pos ∨
          ((hm t).re < 0 ∧ (hm t).im ≤ (Φc (J.force * Complex.I)).im ∧ (Φc (J.force * Complex.I)).im < I.force)) →
        (∀ t < (0 : ℝ), hp t ∈ upSet ((I.extendedLine B).translate 1).pos ∨
          ((hp t).re < 0 ∧ (Φc (J.force * Complex.I)).im ≤ (hp t).im ∧ I.force < (Φc (J.force * Complex.I)).im)) →
        (∃ C : ℝ, ∀ t ≤ (0 : ℝ), |(hm t).re| ≤ C ∧ |(hp t).re| ≤ C) →
        Tendsto (fun t => (hm t).im) atBot atBot → Tendsto (fun t => (hp t).im) atBot atTop →
        IsPreconnected R → (∀ t ≤ (0 : ℝ), hm t ∉ R ∧ hp t ∉ R) → (∃ C : ℝ, ∀ z : ℂ, C < z.re → z ∈ R) →
          ∀ z ∈ R, z ∈ upSet (I.extendedLine B).pos → z ∈ downSet ((I.extendedLine B).translate 1).pos →
            z.re ∈ Ioo 0 I.modulus → I.logPoint z ∈ J.region

/-! ### From the set between the two lines to line 2 -/

/-- Line 2 does not run along a line `f` with which it shares no arc. -/
theorem to_image {I J : AnnularCut} {A : Curve} {T : ℝ} {Φ Φc : ℂ → ℂ} (g : Grown I J A T Φ) (hc : Closes I J Φ Φc)
    {a c v : ℝ → ℂ} (pa : ProperLine a) (pc : ProperLine c) (vc : ContinuousOn v (Icc 0 1))
    (vi : InjOn v (Icc 0 1))
    (ga : ∀ t ∈ Icc (0 : ℝ) 1, v t ∈ closure (upSet a) ∧ v t ∈ closure (downSet c))
    (gre : ∀ t ∈ Icc (0 : ℝ) 1, (v t).re ∈ Icc 0 I.modulus ∧ (t < 1 → (v t).re < I.modulus))
    (na : ∀ p q : ℝ, 0 ≤ p → p < q → q ≤ 1 → ¬ ∀ s ∈ Icc p q, v s ∈ range a)
    (nc : ∀ p q : ℝ, 0 ≤ p → p < q → q ≤ 1 → ¬ ∀ s ∈ Icc p q, v s ∈ range c)
    {R : Set ℂ} (Ro : IsOpen R) {T₀ : ℝ} (hT₀ : T₀ ∈ Ico (0 : ℝ) 1) (inR : ∀ s ∈ Ioo T₀ 1, v s ∈ R)
    (reg : ∀ z ∈ R, z ∈ upSet a → z ∈ downSet c → z.re ∈ Ioo 0 I.modulus → I.logPoint z ∈ J.region) :
    ∀ t ∈ Icc T₀ 1, value (pt (v t)) ∈ closure (Φ '' J.openStrip) := by
  intro t ht
  show v t ∈ closure (Φ '' J.openStrip)
  have sI := strip_facts I g.markI
  have sJ := strip_facts J g.markJ
  have hr := g.reads
  obtain ⟨aU, -, -, acov, -⟩ := pa.sides'
  obtain ⟨-, cD, -, ccov, -⟩ := pc.sides'
  have acl : IsClosed (range a) := isOpen_compl_iff.1 (acov ▸ aU.union (pa.sides'.2.1))
  have ccl : IsClosed (range c) := isOpen_compl_iff.1 (ccov ▸ (pc.sides'.1).union cD)
  -- points read in the new region are in the image of the new strip
  have img : ∀ z : ℂ, z.re ∈ Ioo 0 I.modulus → I.logPoint z ∈ J.region → z ∈ Φ '' J.openStrip := by
    intro z zo zr
    obtain ⟨w, hw, e⟩ := sJ.surj _ zr
    have m := hr.2.1 w hw
    have vv : value (I.logPoint (Φ w)) = value (I.logPoint z) := by rw [m.2, e]
    obtain ⟨n, hn⟩ := (sI.inj (Φ w) m.1 z zo).1 vv
    exact ⟨w + n * τ, add_int_mem hw n, by rw [shift_one g hc w hw, hn]⟩
  set O : Set ℂ := R ∩ upSet a ∩ downSet c with hO
  have Oo : IsOpen O := (Ro.inter aU).inter cD
  set Good : Set ℝ := {s | s ∈ Ioo T₀ 1 ∧ v s ∉ range a ∧ v s ∉ range c} with hGood
  have good : ∀ s ∈ Good, v s ∈ closure (Φ '' J.openStrip) := by
    rintro s ⟨hs, sa, sc⟩
    have sI' : s ∈ Icc (0 : ℝ) 1 := ⟨hT₀.1.trans hs.1.le, hs.2.le⟩
    have vO : v s ∈ O :=
      ⟨⟨inR s hs, mem_up pa (ga s sI').1 sa⟩, mem_down pc (ga s sI').2 sc⟩
    obtain ⟨δ, δ0, hδ⟩ := Metric.isOpen_iff.1 Oo (v s) vO
    have m0 := (gre s sI').1.1
    have m1 := (gre s sI').2 hs.2
    rw [Metric.mem_closure_iff]
    intro ε ε0
    set e : ℝ := min (min (δ / 2) (ε / 2)) ((I.modulus - (v s).re) / 2) with he
    have e0 : 0 < e := lt_min (lt_min (by linarith) (by linarith)) (by linarith)
    have e1 : e ≤ δ / 2 := (min_le_left _ _).trans (min_le_left _ _)
    have e2 : e ≤ ε / 2 := (min_le_left _ _).trans (min_le_right _ _)
    have e3 : e ≤ (I.modulus - (v s).re) / 2 := min_le_right _ _
    set z : ℂ := v s + (e : ℂ) with hz
    have dz : dist z (v s) = e := by
      rw [dist_eq_norm, hz, add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg e0.le]
    have zO : z ∈ O := hδ (by rw [mem_ball, dz]; linarith)
    have zre : z.re = (v s).re + e := by simp [hz]
    have zs : z.re ∈ Ioo 0 I.modulus := by rw [zre]; exact ⟨by linarith, by linarith⟩
    refine ⟨z, img z zs (reg z zO.1.1 zO.1.2 zO.2 zs), ?_⟩
    rw [dist_comm, dz]; linarith
  -- such times are dense
  have dense : Icc T₀ 1 ⊆ closure Good := by
    have key : Ioo T₀ 1 ⊆ closure Good := by
      intro s hs
      rw [Metric.mem_closure_iff]
      intro ε ε0
      set p : ℝ := s with hp
      set q : ℝ := min (s + ε / 2) ((s + 1) / 2) with hq
      have pq : p < q := lt_min (by linarith) (by linarith [hs.2])
      have q1 : q < 1 := lt_of_le_of_lt (min_le_right _ _) (by linarith [hs.2])
      have qe : q ≤ s + ε / 2 := min_le_left _ _
      have p0 : 0 ≤ p := hT₀.1.trans hs.1.le
      have sub : Icc p q ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc p0 q1.le
      have h1 : ∃ s₀ ∈ Ioo p q, v s₀ ∉ range a := by
        by_contra h
        push Not at h
        obtain ⟨p', hp1, hp2⟩ := exists_between pq
        obtain ⟨q', hq1, hq2⟩ := exists_between hp2
        exact na p' q' (p0.trans hp1.le) hq1 (hq2.le.trans q1.le) fun r hr =>
          h r ⟨hp1.trans_le hr.1, hr.2.trans_lt hq2⟩
      obtain ⟨s₀, hs₀, ns₀⟩ := h1
      have cv : ContinuousAt v s₀ :=
        vc.continuousAt (Icc_mem_nhds (lt_of_le_of_lt p0 hs₀.1) (hs₀.2.trans q1))
      have ev : ∀ᶠ r in 𝓝 s₀, v r ∉ range a ∧ r ∈ Ioo p q :=
        (cv.eventually (acl.isOpen_compl.mem_nhds ns₀)).and (Ioo_mem_nhds hs₀.1 hs₀.2)
      obtain ⟨d, d0, hd⟩ := Metric.eventually_nhds_iff.1 ev
      have h2 : ∃ r ∈ Icc (s₀ - d / 2) (s₀ + d / 2), v r ∉ range c := by
        by_contra h
        push Not at h
        have mem : ∀ r ∈ Icc (s₀ - d / 2) (s₀ + d / 2), r ∈ Ioo p q := fun r hr => by
          refine (hd ?_).2
          rw [Real.dist_eq, abs_lt]
          exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
        have m1 := mem (s₀ - d / 2) ⟨le_rfl, by linarith⟩
        have m2 := mem (s₀ + d / 2) ⟨by linarith, le_rfl⟩
        exact nc _ _ (p0.trans m1.1.le) (by linarith) (m2.2.le.trans q1.le) h
      obtain ⟨r, hr, nr⟩ := h2
      have hr' : v r ∉ range a ∧ r ∈ Ioo p q := by
        refine hd ?_
        rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
      refine ⟨r, ⟨⟨hs.1.trans hr'.2.1, hr'.2.2.trans q1⟩, hr'.1, nr⟩, ?_⟩
      have a1 := hr'.2.1
      have a2 := hr'.2.2
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith, by linarith⟩
    rw [← closure_Ioo hT₀.2.ne]
    exact closure_minimal key isClosed_closure
  have tI : t ∈ Icc (0 : ℝ) 1 := ⟨hT₀.1.trans ht.1, ht.2⟩
  have GI : Good ⊆ Icc (0 : ℝ) 1 := fun s hs => ⟨hT₀.1.trans hs.1.1.le, hs.1.2.le⟩
  have : v t ∈ closure (v '' Good) := ((vc t tI).mono GI).mem_closure_image (dense ht)
  exact closure_minimal (by rintro _ ⟨s, hs, rfl⟩; exact good s hs) isClosed_closure this

theorem staysImage_of (h1 : NoPinch) (h3 : RightOfCut) : StaysImage := by
  intro I J A B G T Φ Φc hg hc h2 hB ho hfin T₀ hT₀ hxG t ht
  have hNo := h1 I J A B G T Φ Φc hg hc h2 hB ho hfin
  have hRt := h3 I J A B G T Φ Φc hg hc h2 hB ho hfin
  set x : ℂ := Φc (J.force * Complex.I) with hx
  have mI : 0 < I.modulus := hg.markI.2.2.2.1
  have mJ : 0 < J.modulus := hg.markJ.2.2.2.1
  have sI := strip_facts I hg.markI
  obtain ⟨-, -, hpt, -, hre, -, -, htr, -, -⟩ := line_facts I J A T hg.markI hg.line hg.time hg.stub
  have hdf : I.driver ≤ I.force := by
    have := hg.markI.2.2.2.2.2.2.1.1
    linarith
  have hfd : I.force ≤ I.driver + 2 * π := by
    have := hg.markI.2.2.2.2.2.2.1.2
    show I.force ≤ I.driver + fullTurn
    linarith
  have fre : ((J.force : ℂ) * Complex.I).re = 0 := by simp
  have fm : (J.force : ℂ) * Complex.I ∈ closedStrip J.modulus := by
    show ((J.force : ℂ) * Complex.I).re ∈ Icc 0 J.modulus
    rw [fre]; exact ⟨le_rfl, mJ.le⟩
  have xlt : x.re < I.modulus :=
    lt_of_le_of_ne (hc.maps _ fm).2 fun h' => mJ.ne (fre.symm.trans ((hc.edge _ fm).2 h'))
  have x0 : 0 ≤ x.re := (hc.maps _ fm).1
  -- the grown piece is a first part of line 1
  set BT := A.part 0 T with hBT
  set α : ℝ → ℂ := fun u => value (BT.run u) with hα
  have bb := ho.1 false
  simp only [Bool.false_eq_true, if_false] at bb
  obtain ⟨Bsimple, Bstart, Bfinish, Btrace, -, -⟩ := bb
  set β : ℝ → ℂ := fun t => value (B.run t) with hβ
  have pref : ∃ S ∈ Ico (0 : ℝ) 1, α '' Icc 0 1 = β '' Icc 0 S := by
    have p1 : BT.Prefix B := IGBlueprint.Lib.StrongMarkov.prefix_trans
      (show BT.Prefix A from ⟨T, ⟨hg.time.1.le, hg.time.2.le⟩, rfl⟩) hB
    obtain ⟨S, hS, eS⟩ := p1
    have t1 : BT.trace = B.run '' Icc 0 S := by
      rw [← eS]
      exact IGBlueprint.Lib.N15_1.trace_part B le_rfl hS.1 hS.2
    have img : α '' Icc 0 1 = β '' Icc 0 S := by
      have := congrArg (fun s => value '' s) t1
      simp only [Curve.trace, image_image] at this
      exact this
    refine ⟨S, ⟨hS.1, lt_of_le_of_ne hS.2 fun h => ?_⟩, img⟩
    have vB : (β 1).re = I.modulus := by
      obtain ⟨z, hz, e⟩ := Bfinish
      have : value B.finish = z := by rw [← e]; rfl
      show (value B.finish).re = I.modulus
      rw [this]; exact hz
    have : β 1 ∈ α '' Icc 0 1 := by
      rw [img, h]; exact mem_image_of_mem _ (right_mem_Icc.2 zero_le_one)
    obtain ⟨u, hu, e⟩ := this
    have := (hre u hu).2
    change (α u).re < I.modulus at this
    rw [e, vB] at this
    exact lt_irrefl _ this
  obtain ⟨S, hS, img⟩ := pref
  -- the two lines
  have pa : ProperLine (I.extendedLine B).pos := properLine_ext hg.markI Bsimple Bstart Bfinish Btrace hfin
  set a : ℝ → ℂ := (I.extendedLine B).pos with ha
  set b : ℝ → ℂ := (I.extendedLine G).pos with hb
  have pc : ProperLine ((I.extendedLine B).translate 1).pos := IGBlueprint.Lib.N29_2.properLine_deck pa 1
  set c : ℝ → ℂ := ((I.extendedLine B).translate 1).pos with hcd
  have ca : ∀ t, c t = a t + τ := fun t => by
    show deck 1 (a t) = a t + τ
    simp [deck, fullTurn, τ]
  have ord := ho.2.2 0
  simp only [zero_add] at ord
  obtain ⟨low0, low1, ns0, ns1⟩ := ord
  have e0 : ((I.extendedLine B).translate 0).pos = a := by
    funext t
    show deck 0 (a t) = a t
    simp [deck]
  have e0' : ((I.extendedLine G).translate 0).pos = b := by
    funext t
    show deck 0 (b t) = b t
    simp [deck]
  have dn0 : ((I.extendedLine B).translate 0).below = downSet a := by
    show downSet ((I.extendedLine B).translate 0).pos = downSet a
    rw [e0]
  have up0 : ((I.extendedLine B).translate 0).above = upSet a := by
    show upSet ((I.extendedLine B).translate 0).pos = upSet a
    rw [e0]
  have dnb : ((I.extendedLine G).translate 0).below = downSet b := by
    show downSet ((I.extendedLine G).translate 0).pos = downSet b
    rw [e0']
  have upb : ((I.extendedLine G).translate 0).above = upSet b := by
    show upSet ((I.extendedLine G).translate 0).pos = upSet b
    rw [e0']
  have dn1 : ((I.extendedLine B).translate 1).below = downSet c := rfl
  obtain ⟨l1, l2, l3, l4⟩ := low0
  obtain ⟨m1, -, m3, m4⟩ := low1
  rw [dn0, dnb] at l1
  rw [upb, up0] at l2
  rw [e0, dnb] at l3
  rw [e0', up0] at l4
  rw [dnb, dn1] at m1
  rw [e0', dn1] at m3
  rw [upb] at m4
  have dac : downSet a ⊆ downSet c := l1.trans m1
  have a_dc : range a ⊆ closure (downSet c) := l3.trans (closure_mono m1)
  have c_ua : range c ⊆ closure (upSet a) := m4.trans (closure_mono l2)
  have b_ua : range b ⊆ closure (upSet a) := l4
  have b_dc : range b ⊆ closure (downSet c) := m3
  obtain ⟨aU, aD, aUD, acov, aUc, aDc, ⟨Ya, hYa⟩, ⟨Yd, hYd⟩, afr⟩ := pa.sides'
  obtain ⟨cU, cD, cUD, ccov, cUc, cDc, ⟨Za, hZa⟩, ⟨Zd, hZd⟩, cfr⟩ := pc.sides'
  have DmDp : Disjoint (downSet a) (upSet c) := cUD.symm.mono_left dac
  have a_ua : range a ⊆ closure (upSet a) := afr.trans inter_subset_left
  have c_dc : range c ⊆ closure (downSet c) := cfr.trans inter_subset_right
  have notDn : ∀ z ∈ closure (upSet a), z ∉ downSet a := fun z hz h => by
    obtain ⟨q, q1, q2⟩ := mem_closure_iff.1 hz _ aD h
    exact Set.disjoint_left.1 aUD q2 q1
  have notUp : ∀ z ∈ closure (downSet c), z ∉ upSet c := fun z hz h => by
    obtain ⟨q, q1, q2⟩ := mem_closure_iff.1 hz _ cU h
    exact Set.disjoint_left.1 cUD q1 q2
  -- the pieces of line 1
  have v0 : β 0 = (I.driver : ℂ) * Complex.I := by
    show value B.start = _
    rw [Bstart]; rfl
  have a1 : ∀ t < 0, a t = β 0 + t := fun t ht => by
    show (if t < 0 then value B.start + t else if t ≤ 1 then value (B.run t) else value B.finish + (t - 1 : ℝ)) = _
    rw [if_pos ht]; rfl
  have a2 : ∀ t ∈ Icc (0 : ℝ) 1, a t = β t := fun t ht => by
    show (if t < 0 then value B.start + t else if t ≤ 1 then value (B.run t) else value B.finish + (t - 1 : ℝ)) = _
    rw [if_neg (not_lt.2 ht.1), if_pos ht.2]
  have a3 : ∀ t, 1 < t → a t = β 1 + ((t - 1 : ℝ) : ℂ) := fun t ht => by
    show (if t < 0 then value B.start + t else if t ≤ 1 then value (B.run t) else value B.finish + (t - 1 : ℝ)) = _
    rw [if_neg (by linarith), if_neg (not_le.2 ht)]; rfl
  have βre : ∀ t ∈ Icc (0 : ℝ) 1, (β t).re ∈ Icc 0 I.modulus := fun t m => by
    refine re_of_closure ?_
    have h5 := Btrace ⟨t, m, rfl⟩
    rw [hfin t m] at h5
    exact h5
  have vf : (β 1).re = I.modulus := by
    obtain ⟨z, hz, e⟩ := Bfinish
    have : value B.finish = z := by rw [← e]; rfl
    show (value B.finish).re = I.modulus
    rw [this]; exact hz
  have are1 : ∀ t < 0, (a t).re = t := fun t ht => by rw [a1 t ht, v0]; simp
  have are3 : ∀ t, 1 < t → (a t).re = I.modulus + (t - 1) := fun t ht => by rw [a3 t ht]; simp [vf]
  -- an interior point of the strip on line 1 is after time `0`
  have ain : ∀ t, (a t).re ∈ Ioo 0 I.modulus → t ∈ Icc (0 : ℝ) 1 := by
    intro t ht
    constructor
    · by_contra h
      rw [are1 t (not_le.1 h)] at ht
      exact h ht.1.le
    · by_contra h
      rw [are3 t (not_le.1 h)] at ht
      linarith [ht.2, not_le.1 h]
  have old : ∀ t ∈ Icc (0 : ℝ) S, ∃ u ∈ Icc (0 : ℝ) 1, α u = a t := by
    intro t ht
    have : β t ∈ α '' Icc 0 1 := by rw [img]; exact mem_image_of_mem _ ht
    obtain ⟨u, hu, e⟩ := this
    exact ⟨u, hu, e.trans (a2 t ⟨ht.1, ht.2.trans hS.2.le⟩).symm⟩
  have new : ∀ u ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) S, a t = α u := by
    intro u hu
    have : α u ∈ β '' Icc 0 S := by rw [← img]; exact mem_image_of_mem _ hu
    obtain ⟨t, ht, e⟩ := this
    exact ⟨t, ht, (a2 t ⟨ht.1, ht.2.trans hS.2.le⟩).trans e⟩
  -- the pieces are on the inner edge of the new cut
  have stubα : ∀ u ∈ Icc (0 : ℝ) 1, ∀ n : ℤ, I.logPoint (α u + n * τ) ∈ J.stub.trace := by
    intro u hu n
    rw [sI.per, htr]
    exact Or.inr ⟨u, hu, rfl⟩
  have notreg : ∀ z, I.logPoint z ∈ J.stub.trace → I.logPoint z ∉ J.region := fun z hz h =>
    h.2 fun h3 => connectedComponentIn_subset _ _ h3 hz
  have xnot : I.logPoint x ∉ J.region := by
    refine notreg x ?_
    have : I.logPoint x = J.logPoint (J.force * Complex.I) := hc.comm _ fm
    rw [this]
    exact (strip_facts J hg.markJ).edge _ fre
  -- the disjointness of line 1 from the segment below the force mark
  have seg : ∀ t ∈ Ioc (0 : ℝ) 1, ∀ y ∈ Icc (I.force - 2 * π) I.force, β t ≠ (y : ℂ) * Complex.I := by
    intro t ht y hy e
    have m : t ∈ unitInterval := ⟨ht.1.le, ht.2⟩
    have h1 : B.run t ∈ B.trace \ {B.start} := by
      refine ⟨mem_image_of_mem _ m, fun h => ?_⟩
      have : t = 0 := Bsimple m ⟨le_rfl, zero_le_one⟩ h
      exact ht.1.ne' this
    have h2' : B.run t ∈ pt '' (fun y : ℝ => (y : ℂ) * Complex.I) '' Icc (I.force - fullTurn) I.force := by
      refine ⟨_, ⟨y, hy, rfl⟩, ?_⟩
      rw [hfin t m]
      exact congrArg pt e.symm
    exact Set.disjoint_left.1 ho.2.1 h1 h2'
  -- the point is not later on line 1 or on its translate
  -- line 2
  set v : ℝ → ℂ := fun t => value (G.run t) with hv
  have gfin : ∀ t ∈ Icc (0 : ℝ) 1, G.run t = pt (v t) := by
    intro t ht
    exact IGBlueprint.Root79TailDeep.lineFinite_of h2.trace t ht
  have vc : ContinuousOn v (Icc 0 1) := by
    intro t ht
    refine (OnePoint.isOpenEmbedding_coe.isInducing.tendsto_nhds_iff).2 ?_
    have gt : Tendsto G.run (𝓝[Icc 0 1] t) (𝓝 (G.run t)) :=
      ((IGBlueprint.Lib.N17_2Window.continuous_run G).tendsto t).mono_left nhdsWithin_le_nhds
    rw [gfin t ht] at gt
    exact gt.congr' (eventually_mem_nhdsWithin.mono fun s hs => gfin s hs)
  have gv0 : v 0 = (I.force : ℂ) * Complex.I := by
    show value G.start = _
    rw [h2.start]; rfl
  have gv1 : (v 1).re = I.modulus := by
    obtain ⟨z, hz, e⟩ := h2.finish
    have : value G.finish = z := by rw [← e]; rfl
    show (value G.finish).re = I.modulus
    rw [this]; exact hz
  have gre : ∀ t ∈ Icc (0 : ℝ) 1, (v t).re ∈ Icc 0 I.modulus ∧ (t < 1 → (v t).re < I.modulus) := by
    intro t ht
    have mem : G.run t ∈ G.trace := mem_image_of_mem _ ht
    rcases h2.trace mem with (⟨z, hz, ez⟩ | ⟨z, hz, ez⟩) | h1
    · have : v t = z := by show value (G.run t) = z; rw [← ez]; rfl
      rw [this]; exact ⟨⟨hz.1.le, hz.2.le⟩, fun _ => hz.2⟩
    · have : v t = z := by show value (G.run t) = z; rw [← ez]; rfl
      have hz' : z.re = 0 := hz
      rw [this, hz']; exact ⟨⟨le_rfl, mI.le⟩, fun _ => mI⟩
    · obtain ⟨z, hz, ez⟩ := h1
      have : v t = z := by show value (G.run t) = z; rw [← ez]; rfl
      have hz' : z.re = I.modulus := hz
      rw [this, hz']
      refine ⟨⟨mI.le, le_rfl⟩, fun t1 => ?_⟩
      have le : G.firstTime I.oneEdge ≤ t :=
        csInf_le ⟨0, fun y hy => by
          rcases hy with rfl | hy
          · exact zero_le_one
          · exact hy.1.1⟩ (mem_insert_of_mem _ ⟨ht, ez ▸ ⟨z, hz, rfl⟩⟩)
      rw [h2.first] at le
      exact absurd le (not_le.2 t1)
  have bv : ∀ t ∈ Icc (0 : ℝ) 1, b t = v t := fun t ht => by
    show (if t < 0 then value G.start + t else if t ≤ 1 then value (G.run t) else value G.finish + (t - 1 : ℝ)) = _
    rw [if_neg (not_lt.2 ht.1), if_pos ht.2]
  have bneg : ∀ t < 0, b t = v 0 + t := fun t ht => by
    show (if t < 0 then value G.start + t else if t ≤ 1 then value (G.run t) else value G.finish + (t - 1 : ℝ)) = _
    rw [if_pos ht]; rfl
  have bbig : ∀ t, 1 < t → b t = v 1 + ((t - 1 : ℝ) : ℂ) := fun t ht => by
    show (if t < 0 then value G.start + t else if t ≤ 1 then value (G.run t) else value G.finish + (t - 1 : ℝ)) = _
    rw [if_neg (by linarith), if_neg (not_le.2 ht)]; rfl
  have gin : ∀ t ∈ Icc (0 : ℝ) 1, v t ∈ closure (upSet a) ∧ v t ∈ closure (downSet c) := fun t ht =>
    ⟨b_ua ⟨t, bv t ht⟩, b_dc ⟨t, bv t ht⟩⟩
  have gfin0 : ∀ s ∈ Icc (0 : ℝ) 1, b s = v s := bv
  have vi : InjOn v (Icc 0 1) := fun p hp q hq e =>
    h2.simple hp hq (by rw [gfin p hp, gfin q hq, e])
  have vT : v T₀ = x := by
    show value (G.run T₀) = x
    rw [hxG]; rfl
  -- line 2 does not run along line 1 or along its translate
  have clamp : ∀ p q : ℝ, 0 ≤ p → q ≤ 1 → ∃ w : ℝ → ℂ, Continuous w ∧ InjOn w (Icc p q) ∧ ∀ s ∈ Icc p q, w s = v s := by
    intro p q p0 q1
    have sub : Icc p q ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc p0 q1
    set w : ℝ → ℂ := fun s => v (projIcc 0 1 zero_le_one s) with hw
    have we : ∀ s ∈ Icc p q, w s = v s := fun s hs => by
      simp only [hw, projIcc_of_mem zero_le_one (sub hs)]
    refine ⟨w, ?_, fun r hr s hs e => ?_, we⟩
    · exact vc.comp_continuous (continuous_subtype_val.comp continuous_projIcc) fun s => (projIcc 0 1 zero_le_one s).2
    · rw [we r hr, we s hs] at e
      exact vi (sub hr) (sub hs) e
  have cong : ∀ F F' : ℝ → Sph, (∀ u : unitInterval, F u = F' u) → Curve.ofFun F = Curve.ofFun F' := by
    intro F F' h
    unfold Curve.ofFun
    congr 2
    funext p
    simp_rw [h]
  have onI : ∀ p q : ℝ, 0 ≤ p → p < q → q ≤ 1 → ∀ x' : unitInterval, p + (q - p) * (x' : ℝ) ∈ Icc p q := by
    intro p q _ pq _ x'
    have x0 := x'.2.1
    have x1 := x'.2.2
    exact ⟨by nlinarith, by nlinarith⟩
  have bpiece : ∀ p q : ℝ, 0 ≤ p → p < q → q ≤ 1 → ∀ w : ℝ → ℂ, (∀ s ∈ Icc p q, w s = v s) →
      (Curve.ofFun fun x' => pt (w (p + (q - p) * x'))) = (I.extendedLine G).piece p q ∧
      (Curve.ofFun fun x' => pt (w (q + (p - q) * x'))) = (I.extendedLine G).piece q p := by
    intro p q p0 pq q1 w we
    have sub : Icc p q ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc p0 q1
    constructor
    · refine cong _ _ fun x' => ?_
      have m := onI p q p0 pq q1 x'
      show pt (w (p + (q - p) * x')) = pt (b (p + (q - p) * x'))
      rw [we _ m, gfin0 _ (sub m)]
    · refine cong _ _ fun x' => ?_
      have m : q + (p - q) * (x' : ℝ) ∈ Icc p q := by
        have x0 := x'.2.1
        have x1 := x'.2.2
        exact ⟨by nlinarith, by nlinarith⟩
      show pt (w (q + (p - q) * x')) = pt (b (q + (p - q) * x'))
      rw [we _ m, gfin0 _ (sub m)]
  have na : ∀ p q : ℝ, 0 ≤ p → p < q → q ≤ 1 → ¬ ∀ s ∈ Icc p q, v s ∈ range a := by
    intro p q p0 pq q1 hr
    obtain ⟨w, wc, wi, we⟩ := clamp p q p0 q1
    have wr : ∀ s ∈ Icc p q, w s ∈ range a := fun s hs => we s hs ▸ hr s hs
    have bp := bpiece p q p0 pq q1 w we
    obtain ⟨σ, ρ, ne, e1, e2, e⟩ := piece_on_line pa pq wc wi wr
    refine ns0 ?_
    rcases lt_or_gt_of_ne ne with h | h
    · refine ⟨σ, trivial, ρ, trivial, p, trivial, q, trivial, h, pq.ne, ?_⟩
      have ea : ((I.extendedLine B).translate 0).piece σ ρ = Curve.ofFun fun x' => pt (a (σ + (ρ - σ) * x')) := by
        show (Curve.ofFun fun x' => pt (((I.extendedLine B).translate 0).pos (σ + (ρ - σ) * x'))) = _
        rw [e0]
      have eb : ((I.extendedLine G).translate 0).piece p q = (I.extendedLine G).piece p q := by
        show (Curve.ofFun fun x' => pt (((I.extendedLine G).translate 0).pos (p + (q - p) * x'))) = _
        rw [e0']
        rfl
      rw [ea, eb, ← e, bp.1]
    · have wr' : ∀ s ∈ Icc (-q) (-p), (fun s => w (-s)) s ∈ range a := fun s hs =>
        wr (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
      have wi' : InjOn (fun s => w (-s)) (Icc (-q) (-p)) := fun r hr' s hs e' =>
        neg_injective (wi (x₁ := -r) ⟨by linarith [hr'.2], by linarith [hr'.1]⟩
          (x₂ := -s) ⟨by linarith [hs.2], by linarith [hs.1]⟩ e')
      obtain ⟨σ', ρ', -, f1, f2, f⟩ := piece_on_line pa (neg_lt_neg pq) (wc.comp continuous_neg) wi' wr'
      have s1 : σ' = ρ := pa.inj (by rw [f1, e2]; simp)
      have s2 : ρ' = σ := pa.inj (by rw [f2, e1]; simp)
      rw [s1, s2] at f
      refine ⟨ρ, trivial, σ, trivial, q, trivial, p, trivial, h, pq.ne', ?_⟩
      have ea : ((I.extendedLine B).translate 0).piece ρ σ = Curve.ofFun fun x' => pt (a (ρ + (σ - ρ) * x')) := by
        show (Curve.ofFun fun x' => pt (((I.extendedLine B).translate 0).pos (ρ + (σ - ρ) * x'))) = _
        rw [e0]
      have eb : ((I.extendedLine G).translate 0).piece q p = (I.extendedLine G).piece q p := by
        show (Curve.ofFun fun x' => pt (((I.extendedLine G).translate 0).pos (q + (p - q) * x'))) = _
        rw [e0']
        rfl
      have rev : (Curve.ofFun fun x' => pt ((fun s => w (-s)) (-q + (-p - -q) * x'))) =
          Curve.ofFun fun x' => pt (w (q + (p - q) * x')) := by
        refine cong _ _ fun x' => ?_
        show pt (w (-(-q + (-p - -q) * (x' : ℝ)))) = pt (w (q + (p - q) * x'))
        congr 2
        ring
      exact ea.trans (f.symm.trans (rev.trans (bp.2.trans eb.symm)))
  have nc : ∀ p q : ℝ, 0 ≤ p → p < q → q ≤ 1 → ¬ ∀ s ∈ Icc p q, v s ∈ range c := by
    intro p q p0 pq q1 hr
    obtain ⟨w, wc, wi, we⟩ := clamp p q p0 q1
    have wr : ∀ s ∈ Icc p q, w s ∈ range c := fun s hs => we s hs ▸ hr s hs
    have bp := bpiece p q p0 pq q1 w we
    obtain ⟨σ, ρ, ne, -, -, e⟩ := piece_on_line pc pq wc wi wr
    refine ns1 ⟨p, trivial, q, trivial, σ, trivial, ρ, trivial, pq, ne, ?_⟩
    have eb : ((I.extendedLine G).translate 0).piece p q = (I.extendedLine G).piece p q := by
      show (Curve.ofFun fun x' => pt (((I.extendedLine G).translate 0).pos (p + (q - p) * x'))) = _
      rw [e0']
      rfl
    have ec : ((I.extendedLine B).translate 1).piece σ ρ = Curve.ofFun fun x' => pt (c (σ + (ρ - σ) * x')) := rfl
    rw [eb, ec, ← e, bp.1]
  have fin : ∀ R : Set ℂ, IsOpen R → (∀ s ∈ Ioo T₀ 1, v s ∈ R) →
      (∀ z ∈ R, z ∈ upSet a → z ∈ downSet c → z.re ∈ Ioo 0 I.modulus → I.logPoint z ∈ J.region) →
      value (G.run t) ∈ closure (Φ '' J.openStrip) := by
    intro R Ro inR reg
    have tI : t ∈ Icc (0 : ℝ) 1 := ⟨hT₀.1.trans ht.1, ht.2⟩
    have := to_image hg hc pa pc vc vi gin gre na nc Ro hT₀ inR reg t ht
    rwa [← gfin t tI] at this
  by_cases xf : x = (I.force : ℂ) * Complex.I
  · exact fin univ isOpen_univ (fun _ _ => mem_univ _) fun z _ zu zd zs => hNo xf z zu zd zs
  have arms := on_arms hg hc
  rw [← hx] at arms
  have segf : ∀ s : ℝ, x = (s : ℂ) * Complex.I → s ≠ I.force := fun s e h => xf (by rw [e, h])
  have cases : (x ∈ α '' Icc 0 1 ∧ ∃ u ∈ Icc (0 : ℝ) 1, x = α u + τ) ∨
      (x ∈ α '' Icc 0 1 ∧ ∃ s ∈ Ioc I.force (I.driver + 2 * π), x = s * Complex.I) ∨
      ((∃ s ∈ Ico I.driver I.force, x = s * Complex.I) ∧ ∃ u ∈ Icc (0 : ℝ) 1, x = α u + τ) := by
    obtain ⟨h1, h3⟩ := arms
    rcases h1 with ⟨s, hs, es⟩ | ⟨u, hu, eu⟩
    · rcases h3 with ⟨s', hs', es'⟩ | ⟨u', hu', eu'⟩
      · have : s = s' := by
          have := congrArg Complex.im (es.symm.trans es')
          simpa using this
        have : s = I.force := le_antisymm hs.2 (this ▸ hs'.1)
        exact absurd this (segf s es)
      · exact Or.inr (Or.inr ⟨⟨s, ⟨hs.1, lt_of_le_of_ne hs.2 (segf s es)⟩, es⟩, u', hu', eu'⟩)
    · rcases h3 with ⟨s', hs', es'⟩ | ⟨u', hu', eu'⟩
      · exact Or.inr (Or.inl ⟨⟨u, hu, eu.symm⟩, s', ⟨lt_of_le_of_ne hs'.1 (segf s' es').symm, hs'.2⟩, es'⟩)
      · exact Or.inl ⟨⟨u, hu, eu.symm⟩, u', hu', eu'⟩
  have xa : x ∈ α '' Icc 0 1 → ∃ t ∈ Icc (0 : ℝ) S, a t = x := by
    rintro ⟨u, hu, e⟩
    obtain ⟨t, ht, e'⟩ := new u hu
    exact ⟨t, ht, e'.trans e⟩
  have tail_a : ∀ t, S < t → a t ≠ x := by
    intro t ht e
    have t0 : 0 < t := lt_of_le_of_lt hS.1 ht
    have main : x ∈ α '' Icc 0 1 → False := fun h => by
      obtain ⟨s, hs, es⟩ := xa h
      have := pa.inj (e.trans es.symm)
      linarith [hs.2]
    rcases cases with ⟨h, -⟩ | ⟨h, -⟩ | ⟨⟨s, hs, es⟩, -⟩
    · exact main h
    · exact main h
    have xre : x.re = 0 := by rw [es]; simp
    have t1 : t ≤ 1 := by
      by_contra h
      have := are3 t (not_le.1 h)
      rw [e, xre] at this
      linarith [not_le.1 h]
    have : β t = (s : ℂ) * Complex.I := by rw [← a2 t ⟨t0.le, t1⟩, e, es]
    exact seg t ⟨t0, t1⟩ s ⟨by linarith [hs.1], hs.2.le⟩ this
  have tail_c : ∀ t, S < t → c t ≠ x := by
    intro t ht e
    have t0 : 0 < t := lt_of_le_of_lt hS.1 ht
    rw [ca] at e
    have main : ∀ u ∈ Icc (0 : ℝ) 1, x = α u + τ → False := fun u hu eu => by
      obtain ⟨s, hs, es⟩ := new u hu
      have : a t = a s := by rw [es]; exact add_right_cancel (e.trans eu)
      have := pa.inj this
      linarith [hs.2]
    rcases cases with ⟨-, u, hu, eu⟩ | ⟨-, s, hs, es⟩ | ⟨-, u, hu, eu⟩
    · exact main u hu eu
    swap
    · exact main u hu eu
    have ea : a t = ((s - 2 * π : ℝ) : ℂ) * Complex.I := by
      have : a t = x - τ := by rw [← e]; ring
      rw [this, es]
      simp [τ]; ring
    have are : (a t).re = 0 := by rw [ea]; simp
    have t1 : t ≤ 1 := by
      by_contra h
      have := are3 t (not_le.1 h)
      rw [are] at this
      linarith [not_le.1 h]
    have : β t = ((s - 2 * π : ℝ) : ℂ) * Complex.I := by rw [← a2 t ⟨t0.le, t1⟩, ea]
    exact seg t ⟨t0, t1⟩ (s - 2 * π) ⟨by linarith [hs.1], by linarith [hs.2]⟩ this
  -- the path through the point
  have ha_exit : x ∈ range a → Exit 1 (downSet a) x := by
    intro hxa
    have z₀D : (Yd : ℂ) * Complex.I ∈ downSet a := hYd Yd le_rfl
    obtain ⟨γ, γc, γi, γ0, γ1, γD⟩ := access pa aD aU aUD.symm (by rw [union_comm]; exact acov)
      (hYa Ya le_rfl) z₀D hxa
    have xD : x ∉ downSet a := fun h => by
      have : x ∈ (range a)ᶜ := acov ▸ Or.inr h
      exact this hxa
    refine exit_path (Or.inl rfl) γc γi γ0 γ1 γD xD fun z zr zi => ?_
    have zr' : z.re = 0 := by simpa using zr
    have zi' : z.im ≤ Yd := by simpa using zi
    have : z = (z.im : ℂ) * Complex.I := by apply Complex.ext <;> simp [zr']
    rw [this]; exact hYd _ zi'
  have hc_exit : x ∈ range c → Exit (-1) (upSet c) x := by
    intro hxc
    have z₀U : (Za : ℂ) * Complex.I ∈ upSet c := hZa Za le_rfl
    obtain ⟨γ, γc, γi, γ0, γ1, γD⟩ := access pc cU cD cUD ccov (hZd Zd le_rfl) z₀U hxc
    have xU : x ∉ upSet c := fun h => by
      have : x ∈ (range c)ᶜ := ccov ▸ Or.inl h
      exact this hxc
    refine exit_path (Or.inr rfl) γc γi γ0 γ1 γD xU fun z zr zi => ?_
    have zr' : z.re = 0 := by simpa using zr
    have zi' : Za ≤ z.im := by
      have : -z.im ≤ -Za := by simpa using zi
      linarith
    have : z = (z.im : ℂ) * Complex.I := by apply Complex.ext <;> simp [zr']
    rw [this]; exact hZa _ zi'
  have path : ∃ Dm Dp : Set ℂ, Exit 1 Dm x ∧ Exit (-1) Dp x ∧ Disjoint Dm Dp ∧ x ∉ Dm ∧ x ∉ Dp ∧
      (∀ z ∈ Dm, z ∈ downSet a ∨ (z.re < 0 ∧ z.im ≤ x.im ∧ x.im < I.force)) ∧
      (∀ z ∈ Dp, z ∈ upSet c ∨ (z.re < 0 ∧ x.im ≤ z.im ∧ I.force < x.im)) := by
    have xdn : x ∈ range a → x ∉ downSet a := fun h h' => (acov ▸ Or.inr h' : x ∈ (range a)ᶜ) h
    have xup : x ∈ range c → x ∉ upSet c := fun h h' => (ccov ▸ Or.inl h' : x ∈ (range c)ᶜ) h
    have inA : x ∈ α '' Icc 0 1 → x ∈ range a := fun h => by
      obtain ⟨t, -, e⟩ := xa h
      exact ⟨t, e⟩
    have inC : ∀ u ∈ Icc (0 : ℝ) 1, x = α u + τ → x ∈ range c := fun u hu eu => by
      obtain ⟨t, -, e⟩ := new u hu
      exact ⟨t, by rw [ca, e, ← eu]⟩
    rcases cases with ⟨h, u, hu, eu⟩ | ⟨h, s, hs, es⟩ | ⟨⟨s, hs, es⟩, u, hu, eu⟩
    · exact ⟨downSet a, upSet c, ha_exit (inA h), hc_exit (inC u hu eu), DmDp, xdn (inA h), xup (inC u hu eu),
        fun z hz => Or.inl hz, fun z hz => Or.inl hz⟩
    · have xre : x.re = 0 := by rw [es]; simp
      have xim : x.im = s := by rw [es]; simp
      set D : Set ℂ := {z | z.re < 0 ∧ x.im ≤ z.im} with hD
      have Du : D ⊆ upSet a := by
        intro z hz
        refine pa.mem_upSet_of_ray fun t ht ⟨r, er⟩ => ?_
        have rre : (a r).re = z.re := by rw [er]; simp
        have r0 : r < 0 := by
          by_contra h0
          rw [not_lt] at h0
          by_cases h1 : r ≤ 1
          · have m : r ∈ Icc (0 : ℝ) 1 := ⟨h0, h1⟩
            have h4 := βre r m
            rw [a2 r m] at rre
            rw [rre] at h4
            exact absurd h4.1 (not_le.2 hz.1)
          · have := are3 r (not_le.1 h1)
            rw [rre] at this
            linarith [hz.1, not_le.1 h1]
        have him : (a r).im = I.driver := by rw [a1 r r0, v0]; simp
        rw [er] at him
        have : z.im + t = I.driver := by simpa using him
        have := hz.2
        rw [xim] at this
        linarith [hs.1]
      have xD : x ∉ D := fun h' => absurd h'.1 (by rw [xre]; exact lt_irrefl _)
      refine ⟨downSet a, D, ha_exit (inA h), ?_, (aUD.symm.mono_right Du), xdn (inA h), xD, fun z hz => Or.inl hz,
        fun z hz => Or.inr ⟨hz.1, hz.2, by rw [xim]; exact hs.1⟩⟩
      refine exit_left (Or.inr rfl) xre fun z zr zi => ⟨zr, ?_⟩
      have : -z.im ≤ -x.im := by simpa using zi
      linarith
    · have xre : x.re = 0 := by rw [es]; simp
      have xim : x.im = s := by rw [es]; simp
      set D : Set ℂ := {z | z.re < 0 ∧ z.im ≤ x.im} with hD
      have Dd : D ⊆ downSet c := by
        intro z hz
        have key : ∀ t : ℝ, 0 ≤ t → z - (t : ℂ) * Complex.I ∈ (range c)ᶜ := by
          intro t ht ⟨r, er⟩
          have rre : (c r).re = z.re := by rw [er]; simp
          rw [ca] at rre
          have rre' : (a r).re = z.re := by simpa [τ] using rre
          have r0 : r < 0 := by
            by_contra h0
            rw [not_lt] at h0
            by_cases h1 : r ≤ 1
            · have m : r ∈ Icc (0 : ℝ) 1 := ⟨h0, h1⟩
              have h4 := βre r m
              rw [a2 r m] at rre'
              rw [rre'] at h4
              exact absurd h4.1 (not_le.2 hz.1)
            · have := are3 r (not_le.1 h1)
              rw [rre'] at this
              linarith [hz.1, not_le.1 h1]
          have him : (c r).im = I.driver + 2 * π := by
            rw [ca, a1 r r0, v0]; simp [τ]
          rw [er] at him
          have : z.im - t = I.driver + 2 * π := by simpa using him
          have := hz.2
          rw [xim] at this
          linarith [hs.2]
        set ray := (fun t : ℝ => z - (t : ℂ) * Complex.I) '' Ici 0 with hray
        have rp : IsPreconnected ray := isPreconnected_Ici.image _
          (continuous_const.sub (Complex.continuous_ofReal.mul continuous_const)).continuousOn
        have rs : ray ⊆ downSet c ∪ upSet c := by
          rw [union_comm, ccov]
          rintro _ ⟨t, ht, rfl⟩
          exact key t ht
        have zray : z ∈ ray := ⟨0, self_mem_Ici, by simp⟩
        refine rp.subset_left_of_subset_union cD cU cUD.symm rs ?_ zray
        -- far down the ray is in the left half plane below the lower line
        obtain ⟨H, hH⟩ := pc.exists_im_bound (min z.re 0) (max z.re 0)
        set h := -(max (max (-Zd) H) (max (-z.im) 0) + 1) with hh
        have q1 : h ≤ Zd := by
          have := le_max_left (-Zd) H; have := le_max_left (max (-Zd) H) (max (-z.im) 0); linarith
        have q2 : H ≤ |h| := by
          have := le_max_right (-Zd) H; have := le_max_left (max (-Zd) H) (max (-z.im) 0)
          have := le_max_right (-z.im) 0; have := le_max_right (max (-Zd) H) (max (-z.im) 0)
          rw [abs_of_neg (by linarith)]; linarith
        have q3 : h ≤ z.im := by
          have := le_max_left (-z.im) 0; have := le_max_right (max (-Zd) H) (max (-z.im) 0); linarith
        have sg := pc.segment_side hH q2
        rw [← ccov] at sg
        have sD : segment ℝ ((z.re : ℂ) + (h : ℂ) * Complex.I) ((h : ℂ) * Complex.I) ⊆ downSet c := by
          rcases (convex_segment _ _).isPreconnected.subset_or_subset cU cD cUD sg with hs' | hs'
          · exact absurd (hZd h q1) (Set.disjoint_left.1 cUD (hs' (right_mem_segment _ _ _)))
          · exact hs'
        refine ⟨(z.re : ℂ) + (h : ℂ) * Complex.I, ⟨z.im - h, mem_Ici.2 (by linarith), ?_⟩,
          sD (left_mem_segment _ _ _)⟩
        apply Complex.ext <;> simp
      have xD : x ∉ D := fun h' => absurd h'.1 (by rw [xre]; exact lt_irrefl _)
      refine ⟨D, upSet c, ?_, hc_exit (inC u hu eu), (cUD.symm.mono_left Dd), xD, xup (inC u hu eu),
        fun z hz => Or.inr ⟨hz.1, hz.2, by rw [xim]; exact hs.2⟩, fun z hz => Or.inl hz⟩
      refine exit_left (Or.inl rfl) xre fun z zr zi => ⟨zr, ?_⟩
      simpa using zi
  obtain ⟨Dm, Dp, ⟨γm, mc, mi, m0, mD, ⟨C1, mC⟩, mt⟩, ⟨γp, pc', pi, p0, pD, ⟨C2, pC⟩, pt'⟩, dmp, xm, xp,
    hDm, hDp⟩ := path
  obtain ⟨Lf, Rt, Lo, Ro, LR, cov, Rc, miss, C, farL, farR⟩ :=
    gate' mc mi m0 mD mC mt pc' pi p0 pD pC pt' dmp xm xp
  have reg : ∀ z ∈ Rt, z ∈ upSet a → z ∈ downSet c → z.re ∈ Ioo 0 I.modulus → I.logPoint z ∈ J.region := by
    refine hRt xf γm γp Rt mc pc' mi pi m0 p0 (fun s hs => hDm _ (mD s hs)) (fun s hs => hDp _ (pD s hs))
      ⟨max C1 C2, fun s hs => ⟨(mC s hs).trans (le_max_left _ _), (pC s hs).trans (le_max_right _ _)⟩⟩
      (mt.congr fun s => one_mul _) ?_ Rc miss ⟨C, farR⟩
    refine (tendsto_neg_atBot_atTop.comp pt').congr fun s => ?_
    show -(-1 * (γp s).im) = (γp s).im
    ring
  -- a point between the two lines which is in the closed strip is not on the two half paths
  have offD : ∀ z ∈ closure (upSet a), z ∈ closure (downSet c) → 0 ≤ z.re → z ∉ Dm ∧ z ∉ Dp := by
    intro z zu zd z0
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rcases hDm z h with h | h
      · exact notDn z zu h
      · exact absurd h.1 (not_lt.2 z0)
    · rcases hDp z h with h | h
      · exact notUp z zd h
      · exact absurd h.1 (not_lt.2 z0)
  -- the two ends of line 2
  have left0 : ∀ r : ℝ, 0 ≤ r → v 0 - r ∉ Dm ∧ v 0 - r ∉ Dp ∧ v 0 - r ≠ x := by
    intro r r0
    have bm : v 0 - r ∈ range b := by
      rcases r0.lt_or_eq with h | h
      · exact ⟨-r, by rw [bneg _ (by linarith)]; push_cast; ring⟩
      · exact ⟨0, by rw [bv 0 (left_mem_Icc.2 zero_le_one), ← h]; simp⟩
    have him : (v 0 - r).im = I.force := by rw [gv0]; simp
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · rcases hDm _ h with h | h
      · exact notDn _ (b_ua bm) h
      · rw [him] at h
        linarith [h.2.1, h.2.2]
    · rcases hDp _ h with h | h
      · exact notUp _ (b_dc bm) h
      · rw [him] at h
        linarith [h.2.1, h.2.2]
    · have hr : (v 0 - r).re = -r := by rw [gv0]; simp
      rw [h] at hr
      have r00 : r = 0 := by linarith
      apply xf
      rw [← h, r00, gv0]; simp
  have right1 : ∀ r : ℝ, 0 ≤ r → v 1 + r ∉ Dm ∧ v 1 + r ∉ Dp ∧ v 1 + r ≠ x := by
    intro r r0
    have bm : v 1 + r ∈ range b := by
      rcases r0.lt_or_eq with h | h
      · exact ⟨r + 1, by rw [bbig _ (by linarith)]; push_cast; ring⟩
      · exact ⟨1, by rw [bv 1 (right_mem_Icc.2 zero_le_one), ← h]; simp⟩
    have hr : (v 1 + r).re = I.modulus + r := by simp [gv1]
    obtain ⟨o1, o2⟩ := offD _ (b_ua bm) (b_dc bm) (by rw [hr]; linarith)
    refine ⟨o1, o2, fun h => ?_⟩
    rw [h] at hr
    linarith
  have v0L : v 0 ∈ Lf := by
    set ray := (fun r : ℝ => v 0 - r) '' Ici 0 with hray
    have rp : IsPreconnected ray :=
      isPreconnected_Ici.image _ (continuous_const.sub Complex.continuous_ofReal).continuousOn
    have rs : ray ⊆ Lf ∪ Rt := by
      rintro _ ⟨r, hr, rfl⟩
      obtain ⟨o1, o2, o3⟩ := left0 r hr
      exact cov _ o1 o2 o3
    refine rp.subset_left_of_subset_union Lo Ro LR rs ?_ ⟨0, self_mem_Ici, by simp⟩
    set r : ℝ := max (C + 1 + (v 0).re) 0 with hr
    refine ⟨v 0 - r, ⟨r, mem_Ici.2 (le_max_right _ _), rfl⟩, farL _ ?_⟩
    have := le_max_left (C + 1 + (v 0).re) 0
    simp
    linarith
  have v1R : v 1 ∈ Rt := by
    set ray := (fun r : ℝ => v 1 + r) '' Ici 0 with hray
    have rp : IsPreconnected ray :=
      isPreconnected_Ici.image _ (continuous_const.add Complex.continuous_ofReal).continuousOn
    have rs : ray ⊆ Rt ∪ Lf := by
      rintro _ ⟨r, hr, rfl⟩
      obtain ⟨o1, o2, o3⟩ := right1 r hr
      exact (cov _ o1 o2 o3).symm
    refine rp.subset_left_of_subset_union Ro Lo LR.symm rs ?_ ⟨0, self_mem_Ici, by simp⟩
    set r : ℝ := max (C + 1 - (v 1).re) 0 with hr
    refine ⟨v 1 + r, ⟨r, mem_Ici.2 (le_max_right _ _), rfl⟩, farR _ ?_⟩
    have := le_max_left (C + 1 - (v 1).re) 0
    simp
    linarith
  have goff : ∀ t ∈ Icc (0 : ℝ) 1, v t ≠ x → v t ∈ Lf ∨ v t ∈ Rt := fun t ht ne => by
    obtain ⟨o1, o2⟩ := offD _ (gin t ht).1 (gin t ht).2 (gre t ht).1.1
    exact cov _ o1 o2 ne
  have stays : ∀ s ∈ Icc (0 : ℝ) 1, (∀ t ∈ Icc (0 : ℝ) s, v t ≠ x) → v s ∈ Lf := by
    intro s hs ne
    have sub : Icc 0 s ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc le_rfl hs.2
    have pc' : IsPreconnected (v '' Icc 0 s) := isPreconnected_Icc.image _ (vc.mono sub)
    have us : v '' Icc 0 s ⊆ Lf ∪ Rt := by
      rintro _ ⟨t, ht, rfl⟩
      exact goff t (sub ht) (ne t ht)
    exact pc'.subset_left_of_subset_union Lo Ro LR us
      ⟨v 0, mem_image_of_mem _ ⟨le_rfl, hs.1⟩, v0L⟩ (mem_image_of_mem _ ⟨hs.1, le_rfl⟩)
  have vTR : ∀ s ∈ Ioo T₀ 1, v s ∈ Rt := by
    intro s hs
    have s0 : 0 ≤ s := hT₀.1.trans hs.1.le
    have sub : Icc s 1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc s0 le_rfl
    have T0I : T₀ ∈ Icc (0 : ℝ) 1 := ⟨hT₀.1, hT₀.2.le⟩
    have pc'' : IsPreconnected (v '' Icc s 1) := isPreconnected_Icc.image _ (vc.mono sub)
    have us : v '' Icc s 1 ⊆ Rt ∪ Lf := by
      rintro _ ⟨r, hr, rfl⟩
      refine (goff r (sub hr) fun h => ?_).symm
      have : r = T₀ := vi (sub hr) T0I (h.trans vT.symm)
      linarith [hr.1, hs.1]
    exact pc''.subset_left_of_subset_union Ro Lo LR.symm us
      ⟨v 1, mem_image_of_mem _ ⟨hs.2.le, le_rfl⟩, v1R⟩ (mem_image_of_mem _ ⟨le_rfl, hs.2.le⟩)
  exact fin Rt Ro vTR reg

end IGBlueprint.Root79Stays

#check (IGBlueprint.Root79Stays.staysImage_of : IGBlueprint.Root79Stays.NoPinch → IGBlueprint.Root79Stays.RightOfCut →
  IGBlueprint.Root79XCover.StaysImage)
