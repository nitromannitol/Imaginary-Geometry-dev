import IGBlueprint.Lib.PrintedR4AIdent
import InteractingSLE.Spec.Supplement.SB2WzUnb
import InteractingSLE.Spec.Analysis.SchwarzHarmonic

/-!
# Two cutoffs give the same integral

The density of the singular line against the ordinary one is `exp (∫ h ψ)`, where `ψ = testOf K`
comes from a cutoff `K` of the branch `lineK` and `h` is a function harmonic off the hull which
vanishes far out on the real line. It does not depend on the cut or on the cutoff
(`integral_testOf_window_eq`): two cutoffs which equal their branch near the hull differ by an odd
function which vanishes near the hull, and the branches of two cuts agree there, because the hull
hangs on the real line.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology Metric Complex QuantumZipper InteractingSLE
  InnerProductSpace InteractingSLE.Analysis.SchwarzHarmonic
open InteractingSLE.LocalSets (lowerUnion)
open scoped ENNReal NNReal Real ComplexConjugate Laplacian ContDiff Manifold

namespace IGBlueprint.PrintedIV

variable {W : ℝ → ℝ} {t α β R : ℝ} {z w : ℂ} {p p' : ℕ → ℂ} {n n' : ℕ}
  {K K1 K2 h D : ℂ → ℝ} {C C1 C2 U S : Set ℂ}

/-! ### A harmonic function integrates to zero against a Laplacian -/

theorem integral_mul_dir_dir {g D : ℂ → ℝ} (hg : ContDiff ℝ 2 g) (hD : ContDiff ℝ 2 D)
    (hgc : HasCompactSupport g) (hDc : HasCompactSupport D) (v : ℂ) :
    ∫ x, g x * fderiv ℝ (fun y => fderiv ℝ D y v) x v =
      ∫ x, fderiv ℝ (fun y => fderiv ℝ g y v) x v * D x := by
  have hd : ∀ {f : ℂ → ℝ}, ContDiff ℝ 2 f → ContDiff ℝ 1 (fun y => fderiv ℝ f y v) := fun hf =>
    (hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hg1 := hd hg
  have hD1 := hd hD
  have hg1c : HasCompactSupport (fun y => fderiv ℝ g y v) := hgc.fderiv_apply ℝ v
  have hD1c : HasCompactSupport (fun y => fderiv ℝ D y v) := hDc.fderiv_apply ℝ v
  have hcd : ∀ {f : ℂ → ℝ}, ContDiff ℝ 1 f → Continuous (fun y => fderiv ℝ f y v) := fun hf =>
    (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have h1 : ∫ x, g x * fderiv ℝ (fun y => fderiv ℝ D y v) x v =
      -∫ x, fderiv ℝ g x v * fderiv ℝ D x v :=
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (f := g) (g := fun y => fderiv ℝ D y v)
      (v := v)
      ((hg1.continuous.mul hD1.continuous).integrable_of_hasCompactSupport hg1c.mul_right)
      ((hg.continuous.mul (hcd hD1)).integrable_of_hasCompactSupport hgc.mul_right)
      ((hg.continuous.mul hD1.continuous).integrable_of_hasCompactSupport hgc.mul_right)
      (fun x _ => hg.differentiable two_ne_zero x) (fun x _ => hD1.differentiable one_ne_zero x)
  have h2 : ∫ x, fderiv ℝ g x v * fderiv ℝ D x v =
      -∫ x, fderiv ℝ (fun y => fderiv ℝ g y v) x v * D x :=
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (f := fun y => fderiv ℝ g y v) (g := D)
      (v := v)
      (((hcd hg1).mul hD.continuous).integrable_of_hasCompactSupport hDc.mul_left)
      ((hg1.continuous.mul hD1.continuous).integrable_of_hasCompactSupport hg1c.mul_right)
      ((hg1.continuous.mul hD.continuous).integrable_of_hasCompactSupport hg1c.mul_right)
      (fun x _ => hg1.differentiable one_ne_zero x) (fun x _ => hD.differentiable two_ne_zero x)
  rw [h1, h2, neg_neg]

theorem laplacian_eq_dir {f : ℂ → ℝ} (hf : ContDiff ℝ 2 f) (x : ℂ) :
    Δ f x = fderiv ℝ (fun y => fderiv ℝ f y 1) x 1 + fderiv ℝ (fun y => fderiv ℝ f y I) x I := by
  have e : ∀ v : ℂ, fderiv ℝ (fun y => fderiv ℝ f y v) x v = fderiv ℝ (fderiv ℝ f) x v v := by
    intro v
    have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
      (hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x
    rw [fderiv_clm_apply hd (differentiableAt_const v)]
    simp
  rw [congrFun (laplacian_eq_iteratedFDeriv_complexPlane f) x, e, e]
  simp [iteratedFDeriv_two_apply]

theorem integral_mul_laplacian_comm {g D : ℂ → ℝ} (hg : ContDiff ℝ 2 g) (hD : ContDiff ℝ 2 D)
    (hgc : HasCompactSupport g) (hDc : HasCompactSupport D) :
    ∫ x, g x * Δ D x = ∫ x, Δ g x * D x := by
  have hcd : ∀ {f : ℂ → ℝ}, ContDiff ℝ 2 f → ∀ v : ℂ,
      Continuous (fun x => fderiv ℝ (fun y => fderiv ℝ f y v) x v) := fun hf v =>
    (((hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).continuous_fderiv
      one_ne_zero).clm_apply continuous_const
  have i1 : ∀ v : ℂ, Integrable (fun x => g x * fderiv ℝ (fun y => fderiv ℝ D y v) x v) :=
    fun v => (hg.continuous.mul (hcd hD v)).integrable_of_hasCompactSupport hgc.mul_right
  have i2 : ∀ v : ℂ, Integrable (fun x => fderiv ℝ (fun y => fderiv ℝ g y v) x v * D x) :=
    fun v => ((hcd hg v).mul hD.continuous).integrable_of_hasCompactSupport hDc.mul_left
  simp_rw [laplacian_eq_dir hD, laplacian_eq_dir hg, mul_add, add_mul]
  rw [integral_add (i1 1) (i1 I), integral_add (i2 1) (i2 I),
    integral_mul_dir_dir hg hD hgc hDc, integral_mul_dir_dir hg hD hgc hDc]

theorem laplacian_eq_zero_of_eventuallyEq_zero {f : ℂ → ℝ} {x : ℂ} (hf : f =ᶠ[𝓝 x] 0) :
    Δ f x = 0 := by
  rw [(InnerProductSpace.laplacian_congr_nhds hf).self_of_nhds,
    show (0 : ℂ → ℝ) = fun _ => (0 : ℝ) from rfl, laplacian_eq_dir contDiff_const]
  simp

/-- A harmonic function integrates to zero against the Laplacian of a function supported where it
is harmonic. -/
theorem integral_mul_laplacian_eq_zero (hU : IsOpen U) (hh : HarmonicOnNhd h U)
    (hD : ContDiff ℝ 2 D) (hDc : HasCompactSupport D) (hsU : tsupport D ⊆ U) :
    ∫ x, h x * Δ D x = 0 := by
  set S : Set ℂ := tsupport D with hS
  obtain ⟨δ, hδ, hδU⟩ := hDc.isCompact.exists_cthickening_subset_open hU hsU
  obtain ⟨χ, hχ0, hχ1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (I := 𝓘(ℝ, ℂ))
    (n := (⊤ : ℕ∞)) (s := (thickening δ S)ᶜ) (t := cthickening (δ / 2) S)
    isOpen_thickening.isClosed_compl isClosed_cthickening (disjoint_compl_left_iff_subset.2
      (cthickening_subset_thickening' hδ (half_lt_self hδ) S))
  have hχs : ContDiff ℝ ∞ χ := contMDiff_iff_contDiff.1 χ.contMDiff
  have hsupp : tsupport χ ⊆ cthickening δ S := by
    refine closure_minimal (fun x hx => ?_) isClosed_cthickening
    by_contra hc
    have hx' : x ∈ (thickening δ S)ᶜ := fun h' => hc (thickening_subset_cthickening _ _ h')
    exact hx (hχ0.self_of_nhdsSet x hx')
  set g : ℂ → ℝ := fun x => χ x * h x with hg
  have hgs : ContDiff ℝ 2 g := by
    refine contDiff_iff_contDiffAt.2 fun x => ?_
    by_cases hx : x ∈ tsupport χ
    · exact (contDiff_infty.1 hχs 2).contDiffAt.mul (hh x (hδU (hsupp hx))).1
    · have e : g =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hx] with y hy
        simp [hg, hy]
      exact contDiffAt_const.congr_of_eventuallyEq e
  have hgc : HasCompactSupport g :=
    HasCompactSupport.mul_right (f := χ)
      ((hDc.isCompact.cthickening (r := δ)).of_isClosed_subset (isClosed_tsupport _) hsupp)
  have hSt : S ⊆ thickening (δ / 2) S := self_subset_thickening (half_pos hδ) S
  have hgh : ∀ x ∈ S, g =ᶠ[𝓝 x] h := fun x hx => by
    filter_upwards [isOpen_thickening.mem_nhds (hSt hx)] with y hy
    have : χ y = 1 := hχ1.self_of_nhdsSet y (thickening_subset_cthickening _ _ hy)
    simp [hg, this]
  have e1 : ∫ x, h x * Δ D x = ∫ x, g x * Δ D x := by
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ S
    · simp only [(hgh x hx).self_of_nhds]
    · simp only [laplacian_eq_zero_of_eventuallyEq_zero (notMem_tsupport_iff_eventuallyEq.1 hx),
        mul_zero]
  rw [e1, integral_mul_laplacian_comm hgs hD hgc hDc]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun x => ?_)
  by_cases hx : D x = 0
  · simp [hx]
  · have hxS : x ∈ S := subset_tsupport _ hx
    have h1 : Δ g x = 0 := by
      rw [(InnerProductSpace.laplacian_congr_nhds (hgh x hxS)).self_of_nhds]
      exact (hh x (hsU hxS)).2.self_of_nhds
    simp [h1]

/-! ### The hull hangs on the real line -/

theorem isPreconnected_lowerUnion_fwdHull (hW : Continuous W) (ht : 0 ≤ t) :
    IsPreconnected (lowerUnion (fwdHull W t)) := by
  set L : Set ℂ := {v : ℂ | v.im ≤ 0} with hL
  have hLp : IsPreconnected L := (convex_halfSpace_im_le 0).isPreconnected
  have hLs : L ⊆ lowerUnion (fwdHull W t) := subset_union_right
  have h0 : (0 : ℂ) ∈ L := by simp [hL]
  have hb : Bornology.IsBounded (fwdHull W t) := (isHPHull_fwdHull hW ht).2.1
  refine isPreconnected_of_forall 0 fun y hy =>
    ⟨connectedComponentIn (lowerUnion (fwdHull W t)) y, connectedComponentIn_subset _ _, ?_,
      mem_connectedComponentIn hy, isPreconnected_connectedComponentIn⟩
  have hx : ∃ x ∈ connectedComponentIn (lowerUnion (fwdHull W t)) y, x ∈ L := by
    by_contra hc
    push Not at hc
    refine InteractingSLE.Theorem14.SB.Lv.unb_fwdHull hW ht y hy (hb.subset fun x hx => ?_)
    rcases connectedComponentIn_subset _ _ hx with h | h
    · exact h
    · exact absurd h (hc x hx)
  obtain ⟨x, hxc, hxL⟩ := hx
  have hu : IsPreconnected (connectedComponentIn (lowerUnion (fwdHull W t)) y ∪ L) :=
    IsPreconnected.union x hxc hxL isPreconnected_connectedComponentIn hLp
  exact hu.subset_connectedComponentIn (Or.inl (mem_connectedComponentIn hy))
    (union_subset (connectedComponentIn_subset _ _) hLs) (Or.inr h0)

theorem isPreconnected_closure_hull_strip (hW : Continuous W) (ht : 0 ≤ t) {y : ℝ} (hy : 0 ≤ y) :
    IsPreconnected (closure (fwdHull W t ∪ {v : ℂ | -y ≤ v.im ∧ v.im ≤ 0})) := by
  refine IsPreconnected.closure ?_
  set r : ℂ → ℂ := fun v => (v.re : ℂ) + (max v.im (-y) : ℝ) * I with hr
  have hrc : Continuous r := by
    rw [hr]
    exact (continuous_ofReal.comp continuous_re).add
      ((continuous_ofReal.comp (continuous_im.max continuous_const)).mul continuous_const)
  have hfix : ∀ v : ℂ, -y ≤ v.im → r v = v := fun v hv => by
    simp only [hr, max_eq_left hv, re_add_im]
  have him : ∀ v : ℂ, (r v).im = max v.im (-y) := fun v => by simp [hr]
  have e : r '' lowerUnion (fwdHull W t) = fwdHull W t ∪ {v : ℂ | -y ≤ v.im ∧ v.im ≤ 0} := by
    apply Subset.antisymm
    · rintro _ ⟨v, hv | hv, rfl⟩
      · have hvH : 0 < v.im := hv.1
        rw [hfix v (by linarith)]
        exact Or.inl hv
      · refine Or.inr ⟨?_, ?_⟩
        · rw [him]; exact le_max_right _ _
        · rw [him]; exact max_le hv (by linarith)
    · rintro v (hv | hv)
      · have hvH : 0 < v.im := hv.1
        exact ⟨v, Or.inl hv, hfix v (by linarith)⟩
      · exact ⟨v, Or.inr hv.2, hfix v hv.1⟩
  rw [← e]
  exact (isPreconnected_lowerUnion_fwdHull hW ht).image r hrc.continuousOn

/-! ### The branches of two cuts agree near the hull -/

theorem lineArg_eq_of_preconnected (hS : IsPreconnected S) (hd : Disjoint S (cutSet p n))
    (hd' : Disjoint S (cutSet p' n')) (h0p : p 0 = p' 0) {a : ℂ} (ha : a ∈ S)
    (hg0 : lineArg p n a = lineArg p' n' a) : ∀ v ∈ S, lineArg p n v = lineArg p' n' v := by
  intro v hv
  set g : ℂ → ℝ := fun v => lineArg p n v - lineArg p' n' v with hg
  have hgc : ContinuousOn g S := fun x hx =>
    ((harmonicAt_lineArg (disjoint_left.1 hd hx)).1.continuousAt.sub
      (harmonicAt_lineArg (disjoint_left.1 hd' hx)).1.continuousAt).continuousWithinAt
  have hexp : ∀ x ∈ S, exp ((g x : ℂ) * I) = 1 := by
    intro x hx
    have h1 : ∀ k ≤ n, x - p k ≠ 0 := fun k hk =>
      ne_of_notMem_cutSet (disjoint_left.1 hd hx) hk
    have h2 : ∀ k ≤ n', x - p' k ≠ 0 := fun k hk =>
      ne_of_notMem_cutSet (disjoint_left.1 hd' hx) hk
    have hne : unitOf (x - p 0) ≠ 0 := unitOf_ne_zero (h1 0 (Nat.zero_le _))
    rw [hg]
    push_cast
    rw [sub_mul, exp_sub, exp_lineArg h1, exp_lineArg h2, ← h0p, div_self hne]
  have hg00 : g a = 0 := by simp [hg, hg0]
  suffices g v = 0 by
    simp only [hg] at this
    linarith
  by_contra hne
  have h2π : 2 * π ≤ |g v| := by
    obtain ⟨k, hk⟩ := exp_eq_one_iff.1 (hexp v hv)
    have hk' : g v = k * (2 * π) := by
      have := congrArg Complex.im hk
      simpa using this
    have hk0 : k ≠ 0 := fun h => hne (by rw [hk', h]; simp)
    have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
    rw [hk', abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
    exact le_mul_of_one_le_left (by positivity) h1
  have hπ : ∀ c : ℝ, (c = π ∨ c = -π) → c ∈ g '' S → False := by
    rintro c hc ⟨x, hx, hxc⟩
    have h := hexp x hx
    rw [hxc] at h
    have h' : exp ((c : ℂ) * I) = -1 := by
      rcases hc with rfl | rfl
      · exact exp_pi_mul_I
      · rw [ofReal_neg, neg_mul, exp_neg, exp_pi_mul_I, inv_neg, inv_one]
    rw [h'] at h
    norm_num at h
  have hpi := Real.pi_pos
  rcases le_total 0 (g v) with hs | hs
  · rw [abs_of_nonneg hs] at h2π
    refine hπ π (Or.inl rfl) (hS.intermediate_value ha hv hgc ⟨?_, ?_⟩)
    · rw [hg00]; exact hpi.le
    · linarith
  · rw [abs_of_nonpos hs] at h2π
    refine hπ (-π) (Or.inr rfl) (hS.intermediate_value hv ha hgc ⟨?_, ?_⟩)
    · linarith
    · rw [hg00]; linarith

theorem lineK_eventuallyEq_of_preconnected (hS : IsPreconnected S) (h0 : (0 : ℂ) ∈ S)
    (hd : Disjoint S (cutSet p n)) (hd' : Disjoint S (cutSet p' n'))
    (hp : ∀ k ≤ n, 0 < (p k).im) (hp' : ∀ k ≤ n', 0 < (p' k).im) (h0p : p 0 = p' 0)
    {w : ℂ} (hw : w ∈ S) : ∀ᶠ v in 𝓝 w, lineK α β p n v = lineK α β p' n' v := by
  have hg0 : lineArg p n 0 = lineArg p' n' 0 := by
    have h1 := arg_add_lineArg_ofReal hp 0
    have h2 := arg_add_lineArg_ofReal hp' 0
    rw [ofReal_zero] at h1 h2
    rw [h0p] at h1
    linarith
  have hgw := lineArg_eq_of_preconnected hS hd hd' h0p h0 hg0 w hw
  have ho : IsOpen (cutSet p n ∪ cutSet p' n')ᶜ :=
    (isClosed_cutSet.union isClosed_cutSet).isOpen_compl
  have hwo : w ∈ (cutSet p n ∪ cutSet p' n')ᶜ := fun h =>
    h.elim (disjoint_left.1 hd hw) (disjoint_left.1 hd' hw)
  obtain ⟨r, hr, hrb⟩ := Metric.isOpen_iff.1 ho w hwo
  have hb := lineArg_eq_of_preconnected (S := ball w r) (convex_ball w r).isPreconnected
    (disjoint_left.2 fun v hv h => hrb hv (Or.inl h))
    (disjoint_left.2 fun v hv h => hrb hv (Or.inr h)) h0p (mem_ball_self hr) hgw
  filter_upwards [ball_mem_nhds w hr] with v hv
  simp only [lineK, hb v hv, h0p]

/-! ### Windows -/

/-- A cut from `z`, a compact set `C` in the closed half plane off the cut, and an odd cutoff `K`
of the branch which equals it near `C`. -/
structure CutWindow (α β : ℝ) (z : ℂ) (p : ℕ → ℂ) (n : ℕ) (K : ℂ → ℝ) (C : Set ℂ) : Prop where
  start : p 0 = z
  pos : ∀ k ≤ n, 0 < (p k).im
  compact : IsCompact C
  up : ∀ w ∈ C, 0 ≤ w.im
  disj : Disjoint C (cutSet p n)
  smooth : ContDiff ℝ ∞ K
  supp : HasCompactSupport K
  odd : ∀ w, K (conj w) = -K w
  eq : ∀ w ∈ C, ∀ᶠ v in 𝓝 w, 0 ≤ v.im → K v = lineK α β p n v

theorem exists_cutWindow (α β : ℝ) (hp : ∀ k ≤ n, 0 < (p k).im) (hC : IsCompact C)
    (hCH : ∀ w ∈ C, 0 ≤ w.im) (hCp : Disjoint C (cutSet p n)) :
    ∃ K, CutWindow α β (p 0) p n K C := by
  obtain ⟨K, h1, h2, h3, h4⟩ := exists_cutK α β hp hC hCH hCp
  exact ⟨K, rfl, hp, hC, hCH, hCp, h1, h2, h3, h4⟩

theorem CutWindow.eventuallyEq (hw : CutWindow α β z p n K C) {w : ℂ} (hwC : w ∈ C) :
    ∀ᶠ v in 𝓝 w, K v = lineK α β p n v := by
  rcases (hw.up w hwC).lt_or_eq with him | him
  · filter_upwards [hw.eq w hwC, (isOpen_lt continuous_const continuous_im).mem_nhds him]
      with v h1 h2 using h1 (le_of_lt h2)
  · have e : w = (w.re : ℂ) := Complex.ext (by simp) (by simp [← him])
    have ec : conj w = w := by rw [e, conj_ofReal]
    have h1 := hw.eq w hwC
    have h2 : ∀ᶠ v in 𝓝 w, 0 ≤ (conj v).im → K (conj v) = lineK α β p n (conj v) := by
      have t : Tendsto (fun v : ℂ => conj v) (𝓝 w) (𝓝 w) := by
        simpa [ec] using continuous_conj.tendsto w
      exact t.eventually h1
    have h3 : ∀ᶠ v in 𝓝 w, lineK α β p n v + lineK α β p n (conj v) = 0 := by
      rw [e]; exact eventually_lineK_add_conj α β hw.pos w.re
    filter_upwards [h1, h2, h3] with v a b c
    rcases le_or_gt 0 v.im with hv | hv
    · exact a hv
    · have hb := b (by rw [conj_im]; linarith)
      rw [hw.odd] at hb
      linarith

/-- The Laplacian source of the cutoff vanishes near `C`. -/
theorem CutWindow.testOf_eventuallyEq_zero (hw : CutWindow α β z p n K C) {w : ℂ} (hwC : w ∈ C) :
    testOf K =ᶠ[𝓝 w] 0 := by
  have hwo : w ∉ cutSet p n := disjoint_left.1 hw.disj hwC
  have him : -(p 0).im < w.im :=
    lt_of_lt_of_le (neg_neg_of_pos (hw.pos 0 (Nat.zero_le _))) (hw.up w hwC)
  have h1 : Δ K =ᶠ[𝓝 w] Δ (lineK α β p n) :=
    InnerProductSpace.laplacian_congr_nhds (hw.eventuallyEq hwC)
  filter_upwards [h1, (harmonicAt_lineK α β hwo him).2] with v a b
  simp [testOf, a, b]

theorem testOf_conj (hK : ContDiff ℝ ∞ K) (hodd : ∀ w, K (conj w) = -K w) (w : ℂ) :
    testOf K (conj w) = -testOf K w := by
  rw [testOf, testOf, laplacian_conj_of_odd hK hodd]
  ring

theorem testOf_sub (hK1 : ContDiff ℝ ∞ K1) (hK2 : ContDiff ℝ ∞ K2) (w : ℂ) :
    testOf (K1 - K2) w = testOf K1 w - testOf K2 w := by
  have h := (contDiff_infty.1 hK1 2).contDiffAt.laplacian_sub
    (contDiff_infty.1 hK2 2).contDiffAt (x := w)
  simp only [testOf, h]
  ring

/-! ### Integrals of functions which are even under conjugation -/

theorem volume_im_eq_zero : volume {v : ℂ | v.im = 0} = 0 := by
  have h : {v : ℂ | v.im = 0} = (LinearMap.ker Complex.imLm : Set ℂ) := by
    ext v; simp
  rw [h]
  refine Measure.addHaar_submodule _ _ fun htop => ?_
  have : I ∈ LinearMap.ker Complex.imLm := htop ▸ Submodule.mem_top
  simp at this

theorem integral_eq_two_mul_setIntegral_H {f : ℂ → ℝ} (hf : Integrable f)
    (heven : ∀ v, f (conj v) = f v) : ∫ v, f v = 2 * ∫ v in H, f v := by
  have hHm : MeasurableSet H := QuantumZipper.isOpen_H.measurableSet
  have hmp : MeasurePreserving (fun v : ℂ => conj v) volume volume :=
    Complex.conjLIE.measurePreserving
  have hme : MeasurableEmbedding (fun v : ℂ => conj v) :=
    Complex.conjLIE.toHomeomorph.measurableEmbedding
  have h1 := hmp.setIntegral_preimage_emb hme f H
  have h2 : ∫ v in (fun v : ℂ => conj v) ⁻¹' H, f v = ∫ v in H, f v := by
    rw [← h1]
    exact setIntegral_congr_fun (hme.measurable hHm) fun v _ => (heven v).symm
  have h3 : (Hᶜ : Set ℂ) =ᵐ[volume] ((fun v : ℂ => conj v) ⁻¹' H : Set ℂ) := by
    have h0 : ∀ᵐ v : ℂ, v.im ≠ 0 := by
      rw [ae_iff]
      simpa using volume_im_eq_zero
    filter_upwards [h0] with v hv
    change (v ∈ Hᶜ) = (conj v ∈ H)
    have e : (v ∈ Hᶜ) ↔ (conj v ∈ H) := by
      change ¬ (0 < v.im) ↔ 0 < (conj v).im
      rw [conj_im, not_lt, Left.neg_pos_iff]
      exact ⟨fun h => lt_of_le_of_ne h hv, le_of_lt⟩
    exact propext e
  rw [← integral_add_compl hHm hf, setIntegral_congr_set h3, h2, two_mul]

/-! ### Two windows -/

variable {h : ℂ → ℝ}

/-- **Pasting.** Two windows which contain the hull and the real segment `[-R, R]` give the same
integral against a function harmonic off the hull which vanishes on the real line beyond `R`. -/
theorem integral_testOf_window_eq (hW : Continuous W) (ht : 0 ≤ t)
    (w1 : CutWindow α β z p n K1 C1) (w2 : CutWindow α β z p' n' K2 C2)
    (h1 : fwdHull W t ⊆ C1) (h2 : fwdHull W t ⊆ C2)
    (r1 : ∀ x : ℝ, |x| ≤ R → (x : ℂ) ∈ C1) (r2 : ∀ x : ℝ, |x| ≤ R → (x : ℂ) ∈ C2)
    (hh : HarmonicOnNhd h (H \ fwdHull W t))
    (h0 : ∀ x : ℝ, R < |x| → (x : ℂ) ∉ closure (fwdHull W t) → Tendsto h (𝓝[H] (x : ℂ)) (𝓝 0)) :
    IntegrableOn (fun v => h v * testOf K1 v) H ∧ IntegrableOn (fun v => h v * testOf K2 v) H ∧
      ∫ v in H, h v * testOf K1 v = ∫ v in H, h v * testOf K2 v := by
  set A : Set ℂ := closure (fwdHull W t) with hA
  set seg : Set ℂ := (fun x : ℝ => (x : ℂ)) '' Icc (-R) R with hseg
  set E : Set ℂ := A ∪ seg with hE
  have hAC1 : A ⊆ C1 := closure_minimal h1 w1.compact.isClosed
  have hAC2 : A ⊆ C2 := closure_minimal h2 w2.compact.isClosed
  have hEC1 : E ⊆ C1 := union_subset hAC1 (by
    rintro _ ⟨x, hx, rfl⟩; exact r1 x (abs_le.2 ⟨hx.1, hx.2⟩))
  have hEC2 : E ⊆ C2 := union_subset hAC2 (by
    rintro _ ⟨x, hx, rfl⟩; exact r2 x (abs_le.2 ⟨hx.1, hx.2⟩))
  have hEc : IsClosed E :=
    isClosed_closure.union (isCompact_Icc.image continuous_ofReal).isClosed
  set U : Set ℂ := (E ∪ (fun v : ℂ => conj v) ⁻¹' E)ᶜ with hU
  have hUo : IsOpen U := (hEc.union (hEc.preimage continuous_conj)).isOpen_compl
  have hUconj : ∀ v ∈ U, conj v ∈ U := fun v hv hc => by
    rcases hc with hc | hc
    · exact hv (Or.inr hc)
    · rw [mem_preimage, conj_conj] at hc
      exact hv (Or.inl hc)
  have hUH : U ∩ H ⊆ H \ fwdHull W t := fun v hv =>
    ⟨hv.2, fun hK => hv.1 (Or.inl (Or.inl (subset_closure hK)))⟩
  set ht' : ℂ → ℝ := oddExtension h with hht
  have hharm : HarmonicOnNhd ht' U := by
    refine harmonicOnNhd_oddExtension hUo hUconj (hh.mono hUH) fun x hx => ?_
    have hxA : (x : ℂ) ∉ A := fun hxa => hx (Or.inl (Or.inl hxa))
    have hxR : R < |x| := by
      by_contra hc
      rw [not_lt, abs_le] at hc
      exact hx (Or.inl (Or.inr ⟨x, hc, rfl⟩))
    exact (h0 x hxR hxA).mono_left (nhdsWithin_mono _ inter_subset_right)
  -- the sources avoid `E`
  have hsupp : ∀ {p : ℕ → ℂ} {n : ℕ} {K : ℂ → ℝ} {C : Set ℂ}, CutWindow α β z p n K C → E ⊆ C →
      tsupport (testOf K) ⊆ U := by
    intro p n K C hw hEC v hv hc
    refine hv |> fun hv => (notMem_tsupport_iff_eventuallyEq.2 ?_) hv
    rcases hc with hc | hc
    · exact hw.testOf_eventuallyEq_zero (hEC hc)
    · have h' := hw.testOf_eventuallyEq_zero (hEC hc)
      have := (continuous_conj.tendsto v).eventually h'
      filter_upwards [this] with u hu
      have hu' : testOf K (conj u) = 0 := hu
      rw [testOf_conj hw.smooth hw.odd] at hu'
      simpa using hu'
  have hs1 := hsupp w1 hEC1
  have hs2 := hsupp w2 hEC2
  have hint : ∀ {p : ℕ → ℂ} {n : ℕ} {K : ℂ → ℝ} {C : Set ℂ}, CutWindow α β z p n K C →
      tsupport (testOf K) ⊆ U → Integrable (fun v => ht' v * testOf K v) := by
    intro p n K C hw hs
    have hc : ContinuousOn (fun v => ht' v * testOf K v) (tsupport (testOf K)) := fun v hv =>
      ((hharm v (hs hv)).1.continuousAt.mul
        (continuous_testOf hw.smooth).continuousAt).continuousWithinAt
    refine (integrableOn_iff_integrable_of_support_subset ?_).1
      (hc.integrableOn_compact (hasCompactSupport_testOf hw.supp).isCompact)
    exact fun v hv => subset_tsupport _ (right_ne_zero_of_mul hv)
  have hae : ∀ K : ℂ → ℝ, (fun v => h v * testOf K v) =ᵐ[volume.restrict H]
      fun v => ht' v * testOf K v := fun K => by
    filter_upwards [ae_restrict_mem QuantumZipper.isOpen_H.measurableSet] with v hv
    rw [hht, oddExtension_of_pos hv]
  have i1 := hint w1 hs1
  have i2 := hint w2 hs2
  refine ⟨i1.integrableOn.congr (hae K1).symm, i2.integrableOn.congr (hae K2).symm, ?_⟩
  rw [integral_congr_ae (hae K1), integral_congr_ae (hae K2)]
  have heven : ∀ {K : ℂ → ℝ}, ContDiff ℝ ∞ K → (∀ v, K (conj v) = -K v) → ∀ v,
      ht' (conj v) * testOf K (conj v) = ht' v * testOf K v := fun hK ho v => by
    rw [testOf_conj hK ho, hht, oddExtension_conj, neg_mul_neg]
  have e1 := integral_eq_two_mul_setIntegral_H i1 (heven w1.smooth w1.odd)
  have e2 := integral_eq_two_mul_setIntegral_H i2 (heven w2.smooth w2.odd)
  suffices ∫ v, ht' v * testOf K1 v = ∫ v, ht' v * testOf K2 v by linarith
  -- the difference of the two cutoffs vanishes near `E`
  have hDs : ContDiff ℝ ∞ (K1 - K2) := w1.smooth.sub w2.smooth
  have hDc : HasCompactSupport (K1 - K2) := w1.supp.sub w2.supp
  have hz : 0 < z.im := w1.start ▸ w1.pos 0 (Nat.zero_le _)
  have hstrip : ∀ v ∈ E, v ∈ closure (fwdHull W t ∪ {v : ℂ | -(z.im / 2) ≤ v.im ∧ v.im ≤ 0}) := by
    rintro v (hv | ⟨x, -, rfl⟩)
    · exact closure_mono subset_union_left hv
    · exact subset_closure (Or.inr (by simp; linarith))
  set T : Set ℂ := closure (fwdHull W t ∪ {v : ℂ | -(z.im / 2) ≤ v.im ∧ v.im ≤ 0}) with hT
  have hTp : IsPreconnected T := isPreconnected_closure_hull_strip hW ht (by positivity)
  have hT0 : (0 : ℂ) ∈ T := subset_closure (Or.inr (by simp; linarith))
  have hTsub : T ⊆ A ∪ {v : ℂ | v.im ≤ 0} := by
    rw [hT, closure_union]
    refine union_subset_union_right _ (closure_minimal (fun v hv => hv.2) ?_)
    exact isClosed_le continuous_im continuous_const
  have hTd : ∀ {p : ℕ → ℂ} {n : ℕ} {K : ℂ → ℝ} {C : Set ℂ}, CutWindow α β z p n K C → A ⊆ C →
      Disjoint T (cutSet p n) := by
    intro p n K C hw hAC
    refine disjoint_left.2 fun v hv hc => ?_
    rcases hTsub hv with h | h
    · exact disjoint_left.1 hw.disj (hAC h) hc
    · have h' : v.im ≤ 0 := h
      exact absurd (cutSet_subset_H hw.pos v hc) (not_lt.2 h')
  have hDE : ∀ v ∈ E, (K1 - K2) =ᶠ[𝓝 v] 0 := by
    intro v hv
    have hl := lineK_eventuallyEq_of_preconnected (α := α) (β := β) hTp hT0 (hTd w1 hAC1)
      (hTd w2 hAC2) w1.pos w2.pos (w1.start.trans w2.start.symm) (hstrip v hv)
    filter_upwards [hl, w1.eventuallyEq (hEC1 hv), w2.eventuallyEq (hEC2 hv)] with u a b c
    simp [b, c, a]
  have hDU : tsupport (K1 - K2) ⊆ U := by
    intro v hv hc
    refine (notMem_tsupport_iff_eventuallyEq.2 ?_) hv
    rcases hc with hc | hc
    · exact hDE v hc
    · have := (continuous_conj.tendsto v).eventually (hDE _ hc)
      filter_upwards [this] with u hu
      have hu' : K1 (conj u) - K2 (conj u) = 0 := hu
      rw [w1.odd, w2.odd] at hu'
      change K1 u - K2 u = 0
      linarith
  have hW0 := integral_mul_laplacian_eq_zero hUo hharm (contDiff_infty.1 hDs 2) hDc hDU
  have hzero : ∫ v, ht' v * testOf (K1 - K2) v = 0 := by
    have e : (fun v => ht' v * testOf (K1 - K2) v) =
        fun v => -(2 * π)⁻¹ * (ht' v * Δ (K1 - K2) v) := by
      funext v
      rw [testOf]
      ring
    rw [e, integral_const_mul, hW0, mul_zero]
  have hsplit : (fun v => ht' v * testOf (K1 - K2) v) =
      fun v => ht' v * testOf K1 v - ht' v * testOf K2 v := by
    funext v
    rw [testOf_sub w1.smooth w2.smooth, mul_sub]
  rw [hsplit, integral_sub i1 i2] at hzero
  linarith

end IGBlueprint.PrintedIV
