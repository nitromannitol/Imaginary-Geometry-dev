import IGBlueprint.Lib.N37_3Coll
import IGBlueprint.Lib.N5_2
import IGBlueprint.Lib.N4_5B
import IGBlueprint.Lib.N1_1Access
import IGBlueprint.Lib.N37_3Kill
import IGBlueprint.Lib.N15_3Access
import InteractingSLE.Foundations.Complex.Kernel

/-!
# Node 37.3: the complement of a closed cap in `H`

For a valid cap `A` the edge is an injective arc `γ` from `A.l` to `A.r` through `H`. Together
with the real segment `[A.l, A.r]` it is a Jordan curve (`InteractingSLE.Supp7.ArcUnion`). By the
Jordan curve theorem (`InteractingSLE.jordan_curve_components`):

* `cap_arc`: the arc of the edge;
* `isPreconnected_compl_cap`: `{z ∈ H | pt z ∉ closure (onSphere A.inside)}` is preconnected;
* the hull of a path that misses the edge lies in the closed cap.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N37_3Cr

open IGBlueprint

/-- **The edge of a valid cap as an arc.** -/
theorem cap_arc {A : Cap} (hA : A.valid) : ∃ γ : ℝ → ℂ, ContinuousOn γ unitInterval ∧
    InjOn γ unitInterval ∧ γ 0 = A.l ∧ γ 1 = A.r ∧ (∀ t ∈ Ioo (0 : ℝ) 1, 0 < (γ t).im) ∧
    A.edge.trace = (pt ∘ γ) '' unitInterval := by
  obtain ⟨⟨-, hop, -, -⟩, γ, hγc, hγi, hc, -, -, -⟩ := hA.2.2.1
  have hf : ContinuousOn (pt ∘ γ) unitInterval := OnePoint.continuous_coe.comp_continuousOn hγc
  have hstart := hA.2.2.2.1
  have hfinish := hA.2.2.2.2.1
  rw [hc, N4_3Rep.start_ofFun hf] at hstart
  set p : RawCurve := ⟨fun u => pt (γ u), hf.comp_continuous continuous_subtype_val Subtype.prop⟩
    with hp
  have hpe : (Classical.epsilon fun q : RawCurve => ∀ u, q u = (pt ∘ γ) u) = p :=
    ContinuousMap.ext fun u => N1_2.ofFun_spec hf u
  have hcp : Curve.ofFun (pt ∘ γ) = Curve.ofRaw p := by
    show Curve.ofRaw _ = _
    rw [hpe]
  have hpi : Function.Injective p := fun u v h =>
    Subtype.ext (hγi u.2 v.2 (OnePoint.coe_injective h))
  rw [hc, hcp, N4_3Rep.finish_ofRaw] at hfinish
  have hop' := hop
  rw [hc, hcp, N4_5B.openTrace_ofRaw hpi] at hop'
  refine ⟨γ, hγc, hγi, OnePoint.coe_injective hstart, ?_, fun t ht => ?_, ?_⟩
  · have h := OnePoint.coe_injective hfinish
    simpa using h
  · have hm : pt (γ t) ∈ half := hop' ⟨⟨t, Ioo_subset_Icc_self ht⟩, ht, rfl⟩
    exact N1_1.pt_mem_half_iff.1 hm
  · rw [hc]
    exact N5_2.trace_ofFun hf

/-! ### The upper part of an open set that meets `ℝ` in two rays -/

/-- A far region of the upper half `H`. -/
def farUp (R : ℝ) : Set ℂ :=
  {z | R < z.im} ∪ ({z | 0 < z.im ∧ R < z.re} ∪ {z | 0 < z.im ∧ z.re < -R})

/-- The open upper half `H`, as a set. -/
def upH : Set ℂ := {z | 0 < z.im}

theorem convex_upH : Convex ℝ upH :=
  convex_halfSpace_gt (f := fun z : ℂ => z.im) Complex.imLm.isLinear 0

theorem isOpen_upH : IsOpen upH := isOpen_lt continuous_const Complex.continuous_im

theorem isPreconnected_far {R : ℝ} (hR : 0 ≤ R) : IsPreconnected (farUp R) := by
  have c1 : Convex ℝ {z : ℂ | R < z.im} :=
    convex_halfSpace_gt (f := fun z : ℂ => z.im) Complex.imLm.isLinear R
  have c2 : Convex ℝ {z : ℂ | 0 < z.im ∧ R < z.re} :=
    convex_upH.inter (convex_halfSpace_gt (f := fun z : ℂ => z.re) Complex.reLm.isLinear R)
  have c3 : Convex ℝ {z : ℂ | 0 < z.im ∧ z.re < -R} :=
    convex_upH.inter (convex_halfSpace_lt (f := fun z : ℂ => z.re) Complex.reLm.isLinear (-R))
  have h12 : IsPreconnected ({z : ℂ | R < z.im} ∪ {z : ℂ | 0 < z.im ∧ R < z.re}) := by
    refine c1.isPreconnected.union (((R + 1 : ℝ) : ℂ) + ((R + 1 : ℝ) : ℂ) * Complex.I) ?_ ?_
      c2.isPreconnected
    · show R < _; simp
    · refine ⟨?_, ?_⟩ <;> simp <;> linarith
  have h := h12.union (-((R + 1 : ℝ) : ℂ) + ((R + 1 : ℝ) : ℂ) * Complex.I) (Or.inl ?_) ?_
    c3.isPreconnected
  · rwa [farUp, ← union_assoc]
  · show R < _; simp
  · refine ⟨?_, ?_⟩ <;> simp <;> linarith

theorem lt_norm_of_far {R : ℝ} (hR : 0 ≤ R) {z : ℂ} (hz : z ∈ farUp R) : R < ‖z‖ := by
  rcases hz with h | h | h
  · exact lt_of_lt_of_le (lt_of_lt_of_le h (le_abs_self _)) (Complex.abs_im_le_norm z)
  · exact lt_of_lt_of_le (lt_of_lt_of_le h.2 (le_abs_self _)) (Complex.abs_re_le_norm z)
  · refine lt_of_lt_of_le ?_ (Complex.abs_re_le_norm z)
    rw [abs_of_neg (by linarith [h.2] : z.re < 0)]
    linarith [h.2]

theorem im_pos_of_far {R : ℝ} (hR : 0 ≤ R) {z : ℂ} (hz : z ∈ farUp R) : 0 < z.im := by
  rcases hz with h | h | h
  · exact lt_of_le_of_lt hR h
  · exact h.1
  · exact h.1

theorem mem_far_of_norm {R : ℝ} {z : ℂ} (hz : 0 < z.im) (hn : 2 * R < ‖z‖) : z ∈ farUp R := by
  by_contra h
  simp only [farUp, mem_union, mem_setOf_eq, not_or, not_and, not_lt] at h
  have h1 := h.1
  have h2 := h.2.1 hz
  have h3 := h.2.2 hz
  have := Complex.norm_le_abs_re_add_abs_im z
  rw [abs_of_pos hz] at this
  have h4 : |z.re| ≤ R := abs_le.2 ⟨h3, h2⟩
  linarith

/-- In an open `O`, a convex piece of `S` meeting the component `C` lies in `C`. -/
theorem subset_cc {S T : Set ℂ} {w : ℂ} (hT : T ⊆ S) (hTc : IsPreconnected T)
    (hne : (T ∩ connectedComponentIn S w).Nonempty) : T ⊆ connectedComponentIn S w := by
  obtain ⟨y, hyT, hyC⟩ := hne
  rw [connectedComponentIn_eq hyC]
  exact hTc.subset_connectedComponentIn hyT hT

/-- Along a real interval inside `O`, the half balls lie in one component of `O ∩ upH`. -/
theorem ray_subset {O : Set ℂ} (hO : IsOpen O) {w : ℂ} {s : Set ℝ} (hs : IsPreconnected s)
    (hsO : ∀ x ∈ s, (x : ℂ) ∈ O)
    (h0 : ∃ x ∈ s, ∃ ε > 0, ball (x : ℂ) ε ∩ upH ⊆ connectedComponentIn (O ∩ upH) w) :
    ∀ x ∈ s, ∃ ε > 0, ball (x : ℂ) ε ∩ upH ⊆ connectedComponentIn (O ∩ upH) w := by
  set C := connectedComponentIn (O ∩ upH) w
  set u : Set ℝ := {x | ∃ ε > 0, ball (x : ℂ) ε ∩ upH ⊆ C} with hu
  have huo : IsOpen u := by
    rw [Metric.isOpen_iff]
    rintro x ⟨ε, hε, hx⟩
    refine ⟨ε / 2, by positivity, fun x' hx' => ⟨ε / 2, by positivity, fun y hy => hx ⟨?_, hy.2⟩⟩⟩
    have h1 : dist y (x' : ℂ) < ε / 2 := hy.1
    have h2 : dist (x' : ℂ) (x : ℂ) < ε / 2 := by
      rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        ← Real.dist_eq]; exact hx'
    exact (dist_triangle _ _ _).trans_lt (by linarith)
  have key : closure u ∩ s ⊆ u := by
    rintro x ⟨hxc, hxs⟩
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hO _ (hsO x hxs)
    obtain ⟨x', hx'u, hxx'⟩ := Metric.mem_closure_iff.1 hxc (ε / 2) (by positivity)
    obtain ⟨ε', hε', hb'⟩ := hx'u
    refine ⟨ε, hε, subset_cc (fun y hy => ⟨hb hy.1, hy.2⟩)
      ((convex_ball _ _).inter convex_upH).isPreconnected ?_⟩
    set δ := min ε' (ε / 2) / 2
    have hδ : 0 < δ := by positivity
    refine ⟨(x' : ℂ) + (δ : ℂ) * Complex.I, ⟨?_, ?_⟩, hb' ⟨?_, ?_⟩⟩
    · show dist _ _ < ε
      have h1 : dist ((x' : ℂ) + (δ : ℂ) * Complex.I) (x' : ℂ) = δ := by
        rw [Complex.dist_eq, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ]
      have h2 : dist (x' : ℂ) (x : ℂ) < ε / 2 := by
        rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
          ← Real.dist_eq, dist_comm]
        exact hxx'
      have h3 : δ ≤ ε / 4 := by
        have := min_le_right ε' (ε / 2); show min ε' (ε / 2) / 2 ≤ ε / 4; linarith
      exact (dist_triangle _ (x' : ℂ) _).trans_lt (by linarith)
    · show 0 < ((x' : ℂ) + (δ : ℂ) * Complex.I).im; simpa using hδ
    · show dist _ _ < ε'
      rw [Complex.dist_eq, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ]
      have := min_le_left ε' (ε / 2); show min ε' (ε / 2) / 2 < ε'; linarith
    · show 0 < ((x' : ℂ) + (δ : ℂ) * Complex.I).im; simpa using hδ
  obtain ⟨x₀, hx₀s, hx₀⟩ := h0
  exact hs.subset_of_closure_inter_subset huo ⟨x₀, hx₀s, hx₀⟩ key

/-- **The upper part of an open connected set meeting `ℝ` in two rays is preconnected.** -/
theorem isPreconnected_inter_upH {O : Set ℂ} (hO : IsOpen O) (hOc : IsPreconnected O)
    {R l r : ℝ} (hR : 0 ≤ R) (hlR : -R ≤ l) (hrR : r ≤ R) (hfar : ∀ z : ℂ, R < ‖z‖ → z ∈ O)
    (hray : ∀ x : ℝ, (x : ℂ) ∈ O → x < l ∨ r < x) (hrayO : ∀ x : ℝ, x < l ∨ r < x → (x : ℂ) ∈ O) :
    IsPreconnected (O ∩ upH) := by
  set S := O ∩ upH with hS
  have hSo : IsOpen S := hO.inter isOpen_upH
  set w₀ : ℂ := ((R + 1 : ℝ) : ℂ) * Complex.I
  have hw₀ : w₀ ∈ farUp R := Or.inl (by show R < (((R + 1 : ℝ) : ℂ) * Complex.I).im; simp)
  have hfS : farUp R ⊆ S := fun z hz => ⟨hfar z (lt_norm_of_far hR hz), im_pos_of_far hR hz⟩
  set C := connectedComponentIn S w₀ with hCdef
  have hCo : IsOpen C := hSo.connectedComponentIn
  have hCS : C ⊆ S := connectedComponentIn_subset S w₀
  have hFC : farUp R ⊆ C := (isPreconnected_far hR).subset_connectedComponentIn hw₀ hfS
  -- the two rays
  have hfarball : ∀ x : ℝ, (R + 1 < x ∨ x < -(R + 1)) → ball (x : ℂ) 1 ∩ upH ⊆ C := by
    intro x hx y hy
    apply hFC
    have hd : |y.re - x| < 1 := by
      have h1 : dist y (x : ℂ) < 1 := hy.1
      rw [Complex.dist_eq] at h1
      have h2 := Complex.abs_re_le_norm (y - x)
      simp only [Complex.sub_re, Complex.ofReal_re] at h2
      linarith
    rw [abs_lt] at hd
    rcases hx with hx | hx
    · exact Or.inr (Or.inl ⟨hy.2, by linarith⟩)
    · exact Or.inr (Or.inr ⟨hy.2, by linarith⟩)
  have hleft := ray_subset hO isPreconnected_Iio (fun x hx => hrayO x (Or.inl hx))
    ⟨-(R + 2), show -(R + 2) < l by linarith, 1, one_pos, hfarball _ (Or.inr (by linarith))⟩
  have hright := ray_subset hO isPreconnected_Ioi (fun x hx => hrayO x (Or.inr hx))
    ⟨R + 2, show r < R + 2 by linarith, 1, one_pos, hfarball _ (Or.inl (by linarith))⟩
  have hreal : ∀ x : ℝ, (x : ℂ) ∈ O → ∃ ε > 0, ball (x : ℂ) ε ∩ upH ⊆ C := by
    intro x hx
    rcases hray x hx with h | h
    · exact hleft x h
    · exact hright x h
  -- the rest of `S`
  set D := S \ C with hD
  have hDo : IsOpen D := by
    rw [isOpen_iff_mem_nhds]
    intro y hy
    refine Filter.mem_of_superset (hSo.connectedComponentIn.mem_nhds
      (mem_connectedComponentIn hy.1)) fun z hz => ⟨connectedComponentIn_subset S y hz, fun hzC => ?_⟩
    have e1 : connectedComponentIn S w₀ = connectedComponentIn S z := connectedComponentIn_eq hzC
    have e2 : connectedComponentIn S y = connectedComponentIn S z := connectedComponentIn_eq hz
    exact hy.2 (by rw [hCdef, e1, ← e2]; exact mem_connectedComponentIn hy.1)
  have hDcl : ∀ y ∈ O, y ∈ closure D → y ∈ D := by
    intro y hyO hyD
    rcases lt_trichotomy 0 y.im with h | h | h
    · refine ⟨⟨hyO, h⟩, fun hyC => ?_⟩
      obtain ⟨d, hd, hdC⟩ := mem_closure_iff.1 hyD C hCo hyC
      exact hdC.2 hd
    · exfalso
      obtain ⟨x, rfl⟩ : ∃ x : ℝ, (x : ℂ) = y := ⟨y.re, Complex.ext (by simp) (by simp [← h])⟩
      obtain ⟨ε, hε, hb⟩ := hreal x hyO
      obtain ⟨d, hdb, hdD⟩ := mem_closure_iff.1 hyD (ball (x : ℂ) ε) isOpen_ball
        (mem_ball_self hε)
      exact hdD.2 (hb ⟨hdb, hdD.1.2⟩)
    · exfalso
      obtain ⟨d, hdL, hdD⟩ := mem_closure_iff.1 hyD {z : ℂ | z.im < 0}
        (isOpen_lt Complex.continuous_im continuous_const) h
      have : (0 : ℝ) < d.im := hdD.1.2
      exact lt_irrefl _ (lt_trans this hdL)
  have hDe : D = ∅ := by
    rcases isPreconnected_iff_subset_of_disjoint.1 hOc D (closure D)ᶜ hDo isClosed_closure.isOpen_compl
      (fun y hy => by
        by_cases hyc : y ∈ closure D
        · exact Or.inl (hDcl y hy hyc)
        · exact Or.inr hyc)
      (eq_empty_iff_forall_notMem.2 fun y hy => hy.2.2 (subset_closure hy.2.1)) with h | h
    · exfalso
      have hm : -(((R + 1 : ℝ) : ℂ) * Complex.I) ∈ O := hfar _ (by
        rw [norm_neg, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (by linarith)]
        linarith)
      have h1 := (h hm).1.2
      have h2 : (-(((R + 1 : ℝ) : ℂ) * Complex.I)).im = -(R + 1) := by simp
      have h3 : (0 : ℝ) < (-(((R + 1 : ℝ) : ℂ) * Complex.I)).im := h1
      linarith
    · exact eq_empty_iff_forall_notMem.2 fun y hy => h hy.1.1 (subset_closure hy)
  have hSC : S = C := by
    refine Subset.antisymm (fun y hy => ?_) hCS
    by_contra hyC
    have : y ∈ D := ⟨hy, hyC⟩
    rw [hDe] at this
    exact this
  rw [hSC]
  exact isPreconnected_connectedComponentIn

theorem isPreconnected_lt_norm {R : ℝ} (hR : 0 ≤ R) : IsPreconnected {z : ℂ | R < ‖z‖} := by
  have hconn : IsConnected (sphere (0 : ℂ) 1 ×ˢ Ioi R) :=
    (isConnected_sphere (by rw [Complex.rank_real_complex]; exact Nat.one_lt_ofNat) 0
      zero_le_one).prod isConnected_Ioi
  have himg := hconn.image (fun p : ℂ × ℝ => (p.2 : ℂ) * p.1) (by fun_prop)
  convert himg.isPreconnected using 1
  ext z
  constructor
  · intro hz
    have hz0 : ‖z‖ ≠ 0 := by have : R < ‖z‖ := hz; linarith
    refine ⟨(z / (‖z‖ : ℂ), ‖z‖), ⟨?_, hz⟩, ?_⟩
    · rw [mem_sphere_zero_iff_norm, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_norm,
        div_self hz0]
    · have : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast hz0
      field_simp
  · rintro ⟨⟨s, t⟩, ⟨hs, ht⟩, rfl⟩
    have ht' : R < t := ht
    show R < ‖(t : ℂ) * s‖
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith),
      mem_sphere_zero_iff_norm.1 hs, mul_one]
    exact ht'

/-! ### The Jordan curve of a cap -/

/-- **The complement of a closed cap is the unbounded component of the Jordan curve of the
cap**, and that component meets `ℝ` in the two rays outside the flat interval. -/
theorem cap_jordan {A : Cap} (hA : A.valid) : ∃ O : Set ℂ, IsOpen O ∧ IsPreconnected O ∧
    (∃ R : ℝ, 0 ≤ R ∧ -R ≤ A.l ∧ A.r ≤ R ∧ ∀ z : ℂ, R < ‖z‖ → z ∈ O) ∧
    (∀ x : ℝ, (x : ℂ) ∈ O → x < A.l ∨ A.r < x) ∧
    (∀ x : ℝ, x < A.l ∨ A.r < x → (x : ℂ) ∈ O) ∧
    ∀ z : ℂ, pt z ∉ closure (onSphere A.inside) ↔ z ∈ O := by
  obtain ⟨γ, hγc, hγi, hγ0, hγ1, hγH, htr⟩ := cap_arc hA
  have hlr : A.l < A.r := hA.1.trans hA.2.1
  set a : unitInterval → ℂ := fun u => γ u with ha
  set b : unitInterval → ℂ := fun u => ((A.l + (u : ℝ) * (A.r - A.l) : ℝ) : ℂ) with hb
  have hac : Continuous a := hγc.comp_continuous continuous_subtype_val Subtype.prop
  have hbc : Continuous b := by fun_prop
  have hai : Function.Injective a := fun u v h => Subtype.ext (hγi u.2 v.2 h)
  have hbi : Function.Injective b := fun u v h => by
    have h' := Complex.ofReal_injective h
    have : (u : ℝ) * (A.r - A.l) = (v : ℝ) * (A.r - A.l) := by linarith
    exact Subtype.ext (mul_right_cancel₀ (sub_ne_zero.2 hlr.ne') this)
  have hb_re : ∀ u, b u = (((b u).re : ℝ) : ℂ) := fun u => by simp [hb]
  -- a real point of the arc is an endpoint
  have hareal : ∀ u : unitInterval, (a u).im = 0 → a u = A.l ∨ a u = A.r := by
    intro u hu
    rcases eq_or_lt_of_le u.2.1 with h0 | h0
    · left; show γ u = A.l; rw [← h0]; exact hγ0
    rcases eq_or_lt_of_le u.2.2 with h1 | h1
    · right; show γ u = A.r; rw [h1]; exact hγ1
    · exact absurd hu (hγH u ⟨h0, h1⟩).ne'
  have hb0 : b 0 = A.l := by simp [hb]
  have hb1 : b 1 = A.r := by simp [hb]
  have ha0 : a 0 = A.l := hγ0
  have ha1 : a 1 = A.r := hγ1
  have hab : range a ∩ range b = {a 0, a 1} := by
    ext z
    constructor
    · rintro ⟨⟨u, rfl⟩, ⟨v, hv⟩⟩
      have him : (a u).im = 0 := by rw [← hv, hb_re v]; simp
      rcases hareal u him with h | h
      · left; rw [h, ha0]
      · right; rw [h, ha1]; rfl
    · rintro (h | h)
      · exact ⟨⟨0, h.symm⟩, ⟨0, by rw [h, hb0, ha0]⟩⟩
      · exact ⟨⟨1, h.symm⟩, ⟨1, by rw [h, hb1, ha1]⟩⟩
  set Γ := range a ∪ range b with hΓ
  have hJ : LQGMetric.JordanMap.IsJordanCurve Γ :=
    InteractingSLE.Supp7.ArcUnion.jordanCurve_union_of_arcs hac hai hbc hbi
      (by rw [ha0, hb0]) (by rw [ha1, hb1]) hab
  have hΓk : IsCompact Γ := (isCompact_range hac).union (isCompact_range hbc)
  have hΓcl : IsClosed Γ := hΓk.isClosed
  obtain ⟨x₁, hx₁, x₀, hx₀, hBb, hOb, hdisj, hunion, hfrB, -⟩ :=
    InteractingSLE.jordan_curve_components hJ
  set B := connectedComponentIn Γᶜ x₁ with hBdef
  set O := connectedComponentIn Γᶜ x₀ with hOdef
  have hOo : IsOpen O := hΓcl.isOpen_compl.connectedComponentIn
  have hOΓ : O ⊆ Γᶜ := connectedComponentIn_subset _ _
  have hBΓ : B ⊆ Γᶜ := connectedComponentIn_subset _ _
  -- real points
  have hreal_notin : ∀ t : ℝ, t < A.l ∨ A.r < t → (t : ℂ) ∉ Γ := by
    rintro t ht (⟨u, hu⟩ | ⟨v, hv⟩)
    · have him : (a u).im = 0 := by rw [hu]; simp
      rcases hareal u him with h | h
      · rw [hu] at h; have := Complex.ofReal_injective h; rcases ht with ht | ht <;> linarith
      · rw [hu] at h; have := Complex.ofReal_injective h; rcases ht with ht | ht <;> linarith
    · have h := Complex.ofReal_injective hv
      have hv0 := v.2.1
      have hv1 := v.2.2
      have h2 : (v : ℝ) * (A.r - A.l) ≤ 1 * (A.r - A.l) :=
        mul_le_mul_of_nonneg_right hv1 (by linarith)
      have h3 : 0 ≤ (v : ℝ) * (A.r - A.l) := mul_nonneg hv0 (by linarith)
      rcases ht with ht | ht <;> linarith
  have hflat_in : ∀ t : ℝ, A.l ≤ t → t ≤ A.r → (t : ℂ) ∈ Γ := by
    intro t h1 h2
    refine Or.inr ⟨⟨(t - A.l) / (A.r - A.l), ⟨div_nonneg (by linarith) (by linarith),
      (div_le_one (by linarith)).2 (by linarith)⟩⟩, ?_⟩
    show ((A.l + (t - A.l) / (A.r - A.l) * (A.r - A.l) : ℝ) : ℂ) = t
    rw [div_mul_cancel₀ _ (sub_ne_zero.2 hlr.ne')]
    congr 1
    ring
  -- bounds
  obtain ⟨R₀, hR₀⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℂ)).1 hΓk.isBounded
  set R := max (max R₀ 0) (max |A.l| |A.r|) with hR
  have hR0 : 0 ≤ R := le_trans (le_max_right _ _) (le_max_left _ _)
  have hRR₀ : R₀ ≤ R := le_trans (le_max_left _ _) (le_max_left _ _)
  have hlR : -R ≤ A.l := by
    have : |A.l| ≤ R := le_trans (le_max_left _ _) (le_max_right _ _)
    linarith [neg_abs_le A.l]
  have hrR : A.r ≤ R := le_trans (le_abs_self _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hfar : ∀ z : ℂ, R < ‖z‖ → z ∈ O := by
    intro z hz
    have hE : {w : ℂ | R < ‖w‖} ⊆ Γᶜ := fun w hw hwΓ => by
      have := hR₀ hwΓ
      rw [Metric.mem_closedBall, dist_zero_right] at this
      have : R < ‖w‖ := hw
      linarith
    rcases hunion.subset (hE hz) with h | h
    · exfalso
      have hsub := (isPreconnected_lt_norm hR0).subset_connectedComponentIn hz hE
      rw [← connectedComponentIn_eq h] at hsub
      exact InteractingSLE.not_isBounded_setOf_lt_norm R (hBb.subset hsub)
    · exact h
  have hrayO : ∀ x : ℝ, x < A.l ∨ A.r < x → (x : ℂ) ∈ O := by
    intro x hx
    rcases hx with hx | hx
    · set t₀ := min x (-(R + 1))
      have ht₀ : (t₀ : ℂ) ∈ O := hfar _ (by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by
          have := min_le_right x (-(R + 1)); linarith)]
        have := min_le_right x (-(R + 1)); linarith)
      have hP : ((↑) : ℝ → ℂ) '' Iic x ⊆ Γᶜ := by
        rintro _ ⟨t, ht, rfl⟩
        exact hreal_notin t (Or.inl (lt_of_le_of_lt ht hx))
      have hsub := (isPreconnected_Iic.image _ Complex.continuous_ofReal.continuousOn)
        |>.subset_connectedComponentIn ⟨t₀, min_le_left _ _, rfl⟩ hP
      rw [← connectedComponentIn_eq ht₀] at hsub
      exact hsub ⟨x, Set.mem_Iic.2 le_rfl, rfl⟩
    · set t₀ := max x (R + 1)
      have ht₀ : (t₀ : ℂ) ∈ O := hfar _ (by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by
          have := le_max_right x (R + 1); linarith)]
        have := le_max_right x (R + 1); linarith)
      have hP : ((↑) : ℝ → ℂ) '' Ici x ⊆ Γᶜ := by
        rintro _ ⟨t, ht, rfl⟩
        exact hreal_notin t (Or.inr (lt_of_lt_of_le hx ht))
      have hsub := (isPreconnected_Ici.image _ Complex.continuous_ofReal.continuousOn)
        |>.subset_connectedComponentIn ⟨t₀, le_max_left _ _, rfl⟩ hP
      rw [← connectedComponentIn_eq ht₀] at hsub
      exact hsub ⟨x, Set.mem_Ici.2 le_rfl, rfl⟩
  have hray : ∀ x : ℝ, (x : ℂ) ∈ O → x < A.l ∨ A.r < x := by
    intro x hx
    by_contra h
    push Not at h
    exact hOΓ hx (hflat_in x h.1 h.2)
  -- the cap is the bounded component
  set U : Set ℂ := (A.inside : Set ℂ) with hU
  have hUo : IsOpen U := A.inside.isOpen
  have hsph : onSphere A.inside = pt '' U := rfl
  obtain ⟨z₀, hz₀, hcomp⟩ := hA.2.2.2.2.2.1
  have hUc : IsPreconnected U := by
    have h1 : IsPreconnected (pt '' U) := by
      rw [← hsph, hcomp]; exact isPreconnected_connectedComponentIn
    exact (OnePoint.isOpenEmbedding_coe.isInducing.isPreconnected_image).1 h1
  have hUne : U.Nonempty := by
    have : z₀ ∈ onSphere A.inside := by rw [hcomp]; exact mem_connectedComponentIn hz₀
    obtain ⟨u, hu, -⟩ := this
    exact ⟨u, hu⟩
  have hUb : Bornology.IsBounded U := by
    by_contra hnb
    apply hA.2.2.2.2.2.2.2
    rw [hsph]
    refine N15_3Acc.pole_mem_closure fun R' => ?_
    by_contra hall
    push Not at hall
    exact hnb ((Metric.isBounded_iff_subset_closedBall (0 : ℂ)).2 ⟨R', fun z hz => by
      rw [Metric.mem_closedBall, dist_zero_right]; exact hall z hz⟩)
  have hclo : ∀ z : ℂ, pt z ∈ closure (onSphere A.inside) ↔ z ∈ closure U := by
    intro z
    rw [OnePoint.isOpenEmbedding_coe.isInducing.closure_eq_preimage_closure_image U, hsph]
    rfl
  have hfr := hA.2.2.2.2.2.2.1
  have hfrΓ : ∀ z : ℂ, pt z ∈ frontier (onSphere A.inside) ↔ z ∈ Γ := by
    intro z
    rw [hfr, htr]
    constructor
    · rintro (⟨u, hu, hzu⟩ | ⟨x, hx, hxz⟩)
      · exact Or.inl ⟨⟨u, hu⟩, OnePoint.coe_injective hzu⟩
      · have : (x : ℂ) = z := OnePoint.coe_injective hxz
        rw [← this]; exact hflat_in x hx.1 hx.2
    · rintro (⟨u, rfl⟩ | ⟨v, rfl⟩)
      · exact Or.inl ⟨u, u.2, rfl⟩
      · refine Or.inr ⟨A.l + (v : ℝ) * (A.r - A.l), ⟨?_, ?_⟩, rfl⟩
        · have := mul_nonneg v.2.1 (by linarith : (0 : ℝ) ≤ A.r - A.l); linarith
        · have := mul_le_mul_of_nonneg_right v.2.2 (by linarith : (0 : ℝ) ≤ A.r - A.l)
          linarith
  have hopen_sph : IsOpen (onSphere A.inside) := N37_3.isOpen_onSphere _
  have hUΓ : ∀ z ∈ U, z ∉ Γ := fun z hz hzΓ => by
    have h1 := (hfrΓ z).2 hzΓ
    rw [hopen_sph.frontier_eq] at h1
    exact h1.2 ⟨z, hz, rfl⟩
  have hclU : closure U ⊆ U ∪ Γ := by
    intro z hz
    by_cases hzU : z ∈ U
    · exact Or.inl hzU
    · refine Or.inr ((hfrΓ z).1 ?_)
      rw [hopen_sph.frontier_eq]
      refine ⟨(hclo z).2 hz, fun ⟨y, hy, hyz⟩ => hzU ?_⟩
      rwa [← OnePoint.coe_injective hyz]
  obtain ⟨u, hu⟩ := hUne
  have hUQ : U = connectedComponentIn Γᶜ u := by
    refine Subset.antisymm (hUc.subset_connectedComponentIn hu (fun z hz => hUΓ z hz)) ?_
    refine isPreconnected_connectedComponentIn.subset_of_closure_inter_subset hUo
      ⟨u, mem_connectedComponentIn (hUΓ u hu), hu⟩ ?_
    rintro z ⟨hzc, hzQ⟩
    rcases hclU hzc with h | h
    · exact h
    · exact absurd h (connectedComponentIn_subset _ _ hzQ)
  have huB : u ∈ B := by
    rcases hunion.subset (hUΓ u hu) with h | h
    · exact h
    · exfalso
      apply hOb
      rw [hOdef, connectedComponentIn_eq h, ← hUQ]
      exact hUb
  have hUB : U = B := by rw [hUQ, hBdef, connectedComponentIn_eq huB]
  refine ⟨O, hOo, isPreconnected_connectedComponentIn, ⟨R, hR0, hlR, hrR, hfar⟩, hray, hrayO,
    fun z => ?_⟩
  rw [hclo, hUB, closure_eq_self_union_frontier, hfrB]
  constructor
  · intro hz
    have hzΓ : z ∈ Γᶜ := fun h => hz (Or.inr h)
    rcases hunion.subset hzΓ with h | h
    · exact absurd (Or.inl h) hz
    · exact h
  · rintro hzO (hzB | hzΓ)
    · exact Set.disjoint_left.1 hdisj hzB hzO
    · exact hOΓ hzO hzΓ

/-- **The complement in `H` of a closed valid cap is preconnected.** -/
theorem isPreconnected_compl_cap {A : Cap} (hA : A.valid) :
    IsPreconnected {z : ℂ | 0 < z.im ∧ pt z ∉ closure (onSphere A.inside)} := by
  obtain ⟨O, hOo, hOc, ⟨R, hR0, hlR, hrR, hfar⟩, hray, hrayO, hiff⟩ := cap_jordan hA
  have e : {z : ℂ | 0 < z.im ∧ pt z ∉ closure (onSphere A.inside)} = O ∩ upH := by
    ext z
    exact ⟨fun h => ⟨(hiff z).1 h.2, h.1⟩, fun h => ⟨h.2, (hiff z).2 h.1⟩⟩
  rw [e]
  exact isPreconnected_inter_upH hOo hOc hR0 hlR hrR hfar hray hrayO

/-- Far points of `H` are off a closed valid cap. -/
theorem exists_far_compl_cap {A : Cap} (hA : A.valid) :
    ∃ R : ℝ, ∀ z : ℂ, R < ‖z‖ → pt z ∉ closure (onSphere A.inside) := by
  obtain ⟨O, -, -, ⟨R, -, -, -, hfar⟩, -, -, hiff⟩ := cap_jordan hA
  exact ⟨R, fun z hz => (hiff z).2 (hfar z hz)⟩

/-- **The hull of a path that has not met the edge of a valid cap lies in the closed cap.** -/
theorem hull_subset_closure_cap {A : Cap} (hA : A.valid) {a : Stage} (hg : a.generated)
    {t : ℝ≥0} (ht : (t : ℝ≥0∞) < a.life) (hmiss : ∀ u ≤ t, pt (a.η u) ∉ A.edge.trace) :
    ∀ z ∈ QuantumZipper.fwdHull a.realDriver t, pt z ∈ closure (onSphere A.inside) := by
  set Tr := a.η '' Icc 0 t with hTr
  -- the trace lies in the closed cap
  have hηc : ContinuousOn a.η (Icc 0 t) :=
    hg.1.2.1.mono fun u hu => le_trans (by exact_mod_cast hu.2) ht.le
  have htrack : pt '' Tr ⊆ closure (onSphere A.inside) := by
    refine N37_3Kl.subset_closure_inside hA ?_ ?_ ?_ ?_
    · exact ((isPreconnected_Icc.image _ hηc).image _
        OnePoint.continuous_coe.continuousOn)
    · rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      exact N1_1.pt_mem_cl (hg.2.1 u (le_trans (by exact_mod_cast hu.2) ht.le))
    · rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      exact hmiss u hu.2
    · exact ⟨a.η 0, ⟨0, ⟨le_rfl, (show (0 : ℝ≥0) ≤ t from bot_le)⟩, rfl⟩, by rw [hg.1.1]⟩
  obtain ⟨⟨z₁, hz₁, hcc⟩, hunb⟩ := hg.1.2.2 t ht
  obtain ⟨R, hR⟩ := exists_far_compl_cap hA
  set S := {z : ℂ | 0 < z.im ∧ pt z ∉ closure (onSphere A.inside)} with hS
  have hSsub : S ⊆ QuantumZipper.H \ Tr := fun z hz =>
    ⟨hz.1, fun hzT => hz.2 (htrack ⟨z, hzT, rfl⟩)⟩
  -- a far point of the unbounded component
  obtain ⟨w, hwK, hwR⟩ : ∃ w ∈ QuantumZipper.H \ QuantumZipper.fwdHull a.realDriver t,
      R < ‖w‖ := by
    by_contra hno
    push Not at hno
    exact hunb ((Metric.isBounded_iff_subset_closedBall (0 : ℂ)).2 ⟨R, fun z hz => by
      rw [Metric.mem_closedBall, dist_zero_right]; exact hno z hz⟩)
  have hwS : w ∈ S := ⟨hwK.1, hR w hwR⟩
  intro z hzK
  by_contra hz
  have hzH : 0 < z.im := hzK.1
  have hzS : z ∈ S := ⟨hzH, hz⟩
  have hsub := (isPreconnected_compl_cap hA).subset_connectedComponentIn hwS hSsub
  have hw' : w ∈ connectedComponentIn (QuantumZipper.H \ Tr) z₁ := by rw [hcc]; exact hwK
  rw [← connectedComponentIn_eq hw', hcc] at hsub
  exact (hsub hzS).2 hzK

/-- **Item 1 of hobs**: before the inner edge of cap `j` is met, the collar tests of the cut-off
`w j` are supported in the chart domain of the stage. -/
theorem collar_subset_dom {d : RootData} {v : ℂ → ℝ} (hd : d.valid v) {I : Set ℝ}
    (E : N37_3Ed.Exhaust I) {w : ℕ → ℂ → ℝ}
    (hwK : ∀ j, ∀ z ∈ E.K j, 0 < z.im → w j z = v z - d.word.mean d.k z) (j : ℕ)
    (hG : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (w j)) (hGc : HasCompactSupport (w j)) (n : ℕ)
    {a : Stage} (hg : a.generated) (hW : Continuous a.realDriver) (hW0 : a.realDriver 0 = 0)
    {t : ℝ≥0} (ht : (t : ℝ≥0∞) < a.life)
    (hmiss : ∀ u ≤ t, pt (a.η u) ∉ (E.N j).inner.edge.trace) :
    tsupport (N37_3Ob.collarT hG hGc n) ⊆ (N37_3.lchart a.realDriver t).dom :=
  N37_3Co.tsupport_collarT_subset_dom hd E hwK j hG hGc n hW hW0 t.2
    (hull_subset_closure_cap (E.valid j).1 hg ht hmiss)

/-- **The collar pairings are pairings of the active field** before the inner edge of cap `j` is
met. -/
theorem collar_eval_active {d : RootData} {v : ℂ → ℝ} (hd : d.valid v) {I : Set ℝ}
    (E : N37_3Ed.Exhaust I) {w : ℕ → ℂ → ℝ}
    (hwK : ∀ j, ∀ z ∈ E.K j, 0 < z.im → w j z = v z - d.word.mean d.k z) (j : ℕ)
    (hG : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (w j)) (hGc : HasCompactSupport (w j)) (n : ℕ)
    {a : Stage} (hg : a.generated) (hW : Continuous a.toDrive.realDriver)
    (hW0 : a.toDrive.realDriver 0 = 0) {t : ℝ≥0} (ht : (t : ℝ≥0∞) < a.life)
    (hmiss : ∀ u ≤ t, pt (a.η u) ∉ (E.N j).inner.edge.trace) (q : ℝ) (h : HField) :
    h (N37_3Ob.collarT hG hGc n) =
      a.active q h t (N37_3.pullTest (N37_3.isConformal_lchart hW hW0 t.2)
        (N37_3Ob.collarT hG hGc n) (collar_subset_dom hd E hwK j hG hGc n hg hW hW0 ht hmiss)) -
      ∫ x, chi q * N37_3.logTerm a.toDrive.realDriver t x *
        N37_3.pullTest (N37_3.isConformal_lchart hW hW0 t.2) (N37_3Ob.collarT hG hGc n)
          (collar_subset_dom hd E hwK j hG hGc n hg hW hW0 ht hmiss) x :=
  N37_3Ob.eval_eq_active_pull a hW hW0 q h t _ _

end IGBlueprint.Lib.N37_3Cr
