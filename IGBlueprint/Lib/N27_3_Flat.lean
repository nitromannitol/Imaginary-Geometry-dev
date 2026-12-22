import IGBlueprint.Meetings
import IGBlueprint.Lib.N30_1ArcSphereChart

/-! Node 27.3: every point of a local arc has a flattening. A plane
homeomorphism, possibly followed by conjugation, has a symmetric lift of
the argument of its divided difference. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_3
open IGBlueprint IGBlueprint.Lib

/-- A continuous nonvanishing map on a simply connected space has a logarithm. -/
theorem exists_log_lift {X : Type*} [TopologicalSpace X] [SimplyConnectedSpace X]
    [LocallyPathConnectedSpace X] (f : C(X, ℂ)) (h : ∀ x, f x ≠ 0) :
    ∃ F : C(X, ℂ), ∀ x, Complex.exp (F x) = f x := by
  obtain ⟨x₀⟩ : Nonempty X := inferInstance
  let g : C(X, {z : ℂ // z ≠ 0}) := ⟨fun x => ⟨f x, h x⟩, f.continuous.subtype_mk _⟩
  obtain ⟨F, ⟨-, hF⟩, -⟩ := Complex.isCoveringMap_exp.existsUnique_continuousMap_lifts g x₀
    (Complex.log (f x₀)) (Subtype.ext (Complex.exp_log (h x₀)))
  exact ⟨F, fun x => congrArg Subtype.val (congrFun hF x)⟩

/-- Two continuous logarithms of the same map differ by a constant. -/
theorem sub_const_of_exp_eq {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    {A B : X → ℂ} (hA : Continuous A) (hB : Continuous B)
    (h : ∀ x, Complex.exp (A x) = Complex.exp (B x)) (x₀ : X) :
    ∀ x, A x = B x + (A x₀ - B x₀) := by
  have he : Complex.exp (A x₀ - B x₀) = 1 := by
    rw [Complex.exp_sub, h x₀, div_self (Complex.exp_ne_zero _)]
  have h1 : A = fun x => B x + (A x₀ - B x₀) := by
    refine Complex.isCoveringMap_exp.eq_of_comp_eq hA (hB.add continuous_const) ?_ x₀ (by ring)
    funext x
    apply Subtype.ext
    show Complex.exp (A x) = Complex.exp (B x + (A x₀ - B x₀))
    rw [Complex.exp_add, he, mul_one, h x]
  exact fun x => congrFun h1 x

/-- The logarithm of a plane homeomorphism around a point winds `±1` times. -/
theorem winding_unit (G : ℂ ≃ₜ ℂ) :
    ∃ F : C(ℂ, ℂ), (∀ x, Complex.exp (F x) = G (Complex.exp x) - G 0) ∧
      ∃ n : ℤ, (n = 1 ∨ n = -1) ∧
        ∀ x, F (x + 2 * π * Complex.I) = F x + n * (2 * π * Complex.I) := by
  set P : ℂ := 2 * π * Complex.I with hP
  have hP0 : P ≠ 0 := Complex.two_pi_I_ne_zero
  have hper (x : ℂ) : Complex.exp (x + P) = Complex.exp x := Complex.exp_periodic x
  have shift (H : ℂ → ℂ) (K : C(ℂ, ℂ)) (hK : ∀ x, Complex.exp (K x) = H (Complex.exp x)) :
      ∃ m : ℤ, ∀ x, K (x + P) = K x + m * P := by
    have h0 := sub_const_of_exp_eq (A := fun x => K (x + P)) (B := K)
      (K.continuous.comp (continuous_id.add continuous_const)) K.continuous
      (fun x => by rw [hK, hK, hper]) 0
    have h1 : Complex.exp (K (0 + P) - K 0) = 1 := by
      rw [Complex.exp_sub, hK, hK, hper, ← hK, div_self (Complex.exp_ne_zero _)]
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.1 h1
    exact ⟨m, fun x => by rw [h0 x, hm]⟩
  have hne (x : ℂ) : G (Complex.exp x) - G 0 ≠ 0 :=
    sub_ne_zero.2 (G.injective.ne (Complex.exp_ne_zero x))
  obtain ⟨F, hF⟩ := exists_log_lift
    ⟨fun x => G (Complex.exp x) - G 0, (G.continuous.comp Complex.continuous_exp).sub continuous_const⟩
    hne
  have hne' (x : ℂ) : G.symm (Complex.exp x + G 0) ≠ 0 := by
    intro h
    have h2 := congrArg G h
    rw [G.apply_symm_apply] at h2
    exact Complex.exp_ne_zero x (add_eq_right.1 h2)
  obtain ⟨K, hK⟩ := exists_log_lift
    ⟨fun x => G.symm (Complex.exp x + G 0),
      G.symm.continuous.comp (Complex.continuous_exp.add continuous_const)⟩ hne'
  change ∀ x, Complex.exp (F x) = G (Complex.exp x) - G 0 at hF
  change ∀ x, Complex.exp (K x) = G.symm (Complex.exp x + G 0) at hK
  obtain ⟨n, hn⟩ := shift (fun y => G y - G 0) F hF
  obtain ⟨m, hm⟩ := shift (fun y => G.symm (y + G 0)) K hK
  refine ⟨F, hF, n, ?_, hn⟩
  have hcomp (x : ℂ) : Complex.exp (K (F x)) = Complex.exp x := by
    rw [hK, hF, sub_add_cancel, G.symm_apply_apply]
  have hid := sub_const_of_exp_eq (A := fun x => K (F x)) (B := fun x => x)
    (K.continuous.comp F.continuous) continuous_id hcomp 0
  have hint (j : ℤ) (y : ℂ) : K (y + j * P) = K y + j * (m * P) := by
    induction j using Int.induction_on generalizing y with
    | zero => simp
    | succ i ih =>
      rw [show y + ((i + 1 : ℤ) : ℂ) * P = (y + ((i : ℤ) : ℂ) * P) + P by push_cast; ring,
        hm, ih]
      push_cast; ring
    | pred i ih =>
      have h1 := hm (y + ((-(i : ℤ) - 1 : ℤ) : ℂ) * P)
      rw [show y + ((-(i : ℤ) - 1 : ℤ) : ℂ) * P + P = y + ((-(i : ℤ) : ℤ) : ℂ) * P by
        push_cast; ring, ih] at h1
      rw [eq_sub_of_add_eq h1.symm]
      push_cast; ring
  have h1 := hid (0 + P)
  have h2 := hid 0
  rw [hn 0, hint] at h1
  have h3 : ((n * m : ℤ) : ℂ) * P = 1 * P := by
    push_cast
    linear_combination h1 - h2
  have h4 : n * m = 1 := by
    exact_mod_cast mul_right_cancel₀ hP0 h3
  exact Int.eq_one_or_neg_one_of_mul_eq_one h4

/-- A homeomorphism with winding number one has a symmetric pair lift. -/
theorem pairLift_of_winding (G : ℂ ≃ₜ ℂ) (F : C(ℂ, ℂ))
    (hF : ∀ x, Complex.exp (F x) = G (Complex.exp x) - G 0)
    (h1 : ∀ x, F (x + 2 * π * Complex.I) = F x + 2 * π * Complex.I) :
    ∃ L, PairLift univ G L := by
  set P : ℂ := 2 * π * Complex.I with hP
  have hper (x : ℂ) : Complex.exp (x + P) = Complex.exp x := Complex.exp_periodic x
  let q : ℂ × ℂ → ℂ := fun x => (G (x.1 + Complex.exp x.2) - G x.1) / Complex.exp x.2
  have hqc : Continuous q :=
    ((G.continuous.comp (continuous_fst.add (Complex.continuous_exp.comp continuous_snd))).sub
      (G.continuous.comp continuous_fst)).div (Complex.continuous_exp.comp continuous_snd)
      (fun _ => Complex.exp_ne_zero _)
  have hqne (x : ℂ × ℂ) : q x ≠ 0 := by
    refine div_ne_zero (sub_ne_zero.2 (G.injective.ne ?_)) (Complex.exp_ne_zero _)
    exact fun h => Complex.exp_ne_zero _ (add_eq_left.1 h)
  obtain ⟨Λ, hΛ⟩ := exists_log_lift ⟨q, hqc⟩ hqne
  change ∀ x, Complex.exp (Λ x) = q x at hΛ
  -- periodicity in the second variable
  have hΛper (z ζ : ℂ) : Λ (z, ζ + P) = Λ (z, ζ) := by
    have hc := sub_const_of_exp_eq (X := ℂ × ℂ) (A := fun x => Λ (x.1, x.2 + P)) (B := Λ)
      (Λ.continuous.comp (continuous_fst.prodMk (continuous_snd.add continuous_const)))
      Λ.continuous (fun x => by rw [hΛ, hΛ]; simp only [q, hper]) (0, 0)
    have h0 := sub_const_of_exp_eq (A := fun y => Λ (0, y)) (B := fun y => F y - y)
      (Λ.continuous.comp (continuous_const.prodMk continuous_id)) (F.continuous.sub continuous_id)
      (fun y => by rw [hΛ, Complex.exp_sub, hF]; simp [q]) 0
    have hz : Λ (0, 0 + P) = Λ (0, 0) := by
      rw [h0 (0 + P), h1 0, h0 0]; ring
    rw [hc (z, ζ)]
    dsimp only
    rw [hz, sub_self, add_zero]
  -- symmetry
  have hΛsym (z ζ : ℂ) : Λ (z + Complex.exp ζ, ζ + π * Complex.I) = Λ (z, ζ) := by
    have hneg (ξ : ℂ) : Complex.exp (ξ + π * Complex.I) = -Complex.exp ξ := by
      rw [Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]
    have hc := sub_const_of_exp_eq (X := ℂ × ℂ)
      (A := fun x => Λ (x.1 + Complex.exp x.2, x.2 + π * Complex.I)) (B := Λ)
      (Λ.continuous.comp ((continuous_fst.add (Complex.continuous_exp.comp continuous_snd)).prodMk
        (continuous_snd.add continuous_const))) Λ.continuous
      (fun x => by
        rw [hΛ, hΛ]
        simp only [q, hneg, add_neg_cancel_right]
        rw [div_neg, ← neg_div, neg_sub]) (0, 0)
    set c : ℂ := Λ ((0 : ℂ) + Complex.exp 0, 0 + π * Complex.I) - Λ (0, 0) with hcdef
    have hstep (x : ℂ × ℂ) : Λ (x.1 + Complex.exp x.2, x.2 + π * Complex.I) = Λ x + c := hc x
    have h2 := hstep (z + Complex.exp ζ, ζ + π * Complex.I)
    dsimp only at h2
    rw [hstep (z, ζ), hneg, add_neg_cancel_right,
      show ζ + π * Complex.I + π * Complex.I = ζ + P by rw [hP]; ring, hΛper] at h2
    have h3 : c = 0 := by linear_combination -(1/2 : ℂ) * h2
    rw [hstep (z, ζ), h3, add_zero]
  have hΛint (z ζ : ℂ) (j : ℤ) : Λ (z, ζ + j * P) = Λ (z, ζ) :=
    (Function.Periodic.int_mul (f := fun y => Λ (z, y)) (hΛper z) j) ζ
  have hlog (z ζ ζ' : ℂ) (h : Complex.exp ζ = Complex.exp ζ') : Λ (z, ζ) = Λ (z, ζ') := by
    obtain ⟨j, hj⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
    rw [hj, ← hP, hΛint]
  refine ⟨fun z w => (Λ (z, Complex.log (w - z))).im, ?_, fun z _ w _ hzw => ⟨?_, ?_⟩⟩
  · rintro ⟨z0, w0⟩ ⟨-, -, h0 : z0 ≠ w0⟩
    apply ContinuousAt.continuousWithinAt
    set v0 := w0 - z0 with hv0
    have hv : v0 ≠ 0 := sub_ne_zero.2 h0.symm
    let ℓ : ℂ × ℂ → ℂ := fun x => Complex.log ((x.2 - x.1) / v0) + Complex.log v0
    have hℓc : ContinuousAt ℓ (z0, w0) := by
      refine (ContinuousAt.clog ?_ ?_).add continuousAt_const
      · exact ((continuous_snd.sub continuous_fst).div_const _).continuousAt
      · rw [show ((z0, w0).2 - (z0, w0).1) / v0 = 1 from div_self hv]
        exact Complex.one_mem_slitPlane
    have hg : ContinuousAt (fun x : ℂ × ℂ => (Λ (x.1, ℓ x)).im) (z0, w0) :=
      Complex.continuous_im.continuousAt.comp
        (Λ.continuous.continuousAt.comp (continuousAt_fst.prodMk hℓc))
    refine hg.congr ?_
    have hopen : ∀ᶠ x : ℂ × ℂ in 𝓝 (z0, w0), x.1 ≠ x.2 :=
      (isOpen_ne_fun continuous_fst continuous_snd).mem_nhds h0
    filter_upwards [hopen] with x hx
    have hx0 : x.2 - x.1 ≠ 0 := sub_ne_zero.2 (Ne.symm hx)
    refine congrArg Complex.im (hlog _ _ _ ?_)
    rw [Complex.exp_add, Complex.exp_log (div_ne_zero hx0 hv), Complex.exp_log hv,
      div_mul_cancel₀ _ hv, Complex.exp_log hx0]
  · have hv : w - z ≠ 0 := sub_ne_zero.2 hzw.symm
    have he : Complex.exp (Λ (z, Complex.log (w - z))) = (G w - G z) / (w - z) := by
      rw [hΛ]
      simp only [q, Complex.exp_log hv, add_sub_cancel]
    refine ⟨div_ne_zero (sub_ne_zero.2 (G.injective.ne hzw.symm)) hv, ?_⟩
    rw [← he, Complex.norm_exp, cis, Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im]
  · have hv : w - z ≠ 0 := sub_ne_zero.2 hzw.symm
    have hv' : z - w ≠ 0 := sub_ne_zero.2 hzw
    have h2 := hΛsym z (Complex.log (w - z))
    rw [Complex.exp_log hv, add_sub_cancel] at h2
    refine congrArg Complex.im (h2.symm.trans (hlog _ _ _ ?_))
    rw [Complex.exp_add, Complex.exp_log hv, Complex.exp_pi_mul_I, Complex.exp_log hv']
    ring

/-- A plane homeomorphism, or its conjugate, has a symmetric pair lift. -/
theorem exists_pairLift_or_conj (G : ℂ ≃ₜ ℂ) :
    (∃ L, PairLift univ G L) ∨
      ∃ L, PairLift univ (G.trans Complex.conjCLE.toHomeomorph) L := by
  obtain ⟨F, hF, n, hn, hs⟩ := winding_unit G
  rcases hn with rfl | rfl
  · exact Or.inl (pairLift_of_winding G F hF (fun x => by simpa using hs x))
  · refine Or.inr (pairLift_of_winding _ ⟨fun x => (starRingEnd ℂ) (F x),
      Complex.continuous_conj.comp F.continuous⟩ (fun x => ?_) (fun x => ?_))
    · show Complex.exp ((starRingEnd ℂ) (F x)) =
        (starRingEnd ℂ) (G (Complex.exp x)) - (starRingEnd ℂ) (G 0)
      rw [Complex.exp_conj, hF, map_sub]
    · show (starRingEnd ℂ) (F (x + 2 * π * Complex.I)) =
        (starRingEnd ℂ) (F x) + 2 * π * Complex.I
      rw [hs x]
      simp only [Int.reduceNeg, Int.cast_neg, Int.cast_one, neg_mul, one_mul, map_add, map_neg,
        map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
      ring

theorem pairLift_neg (H : ℂ ≃ₜ ℂ) {L : ℂ → ℂ → ℝ} (h : PairLift univ H L) :
    PairLift univ (H.trans (Homeomorph.neg ℂ)) (fun z w => L z w + π) := by
  refine ⟨h.1.add continuousOn_const, fun z hz w hw hne => ?_⟩
  obtain ⟨⟨h0, he⟩, hs⟩ := h.2 z hz w hw hne
  have hq : ((H.trans (Homeomorph.neg ℂ)) w - (H.trans (Homeomorph.neg ℂ)) z) / (w - z) =
      -((H w - H z) / (w - z)) := by
    show (-(H w) - -(H z)) / (w - z) = _
    ring
  rw [hq]
  refine ⟨⟨neg_ne_zero.2 h0, ?_⟩, show L z w + π = L w z + π by rw [hs]⟩
  have hc : cis (L z w + π) = -cis (L z w) := by
    unfold cis
    rw [Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]
  rw [norm_neg, hc, mul_neg, ← he]

/-- Every point of a local arc has a flattening. -/
theorem exists_straight {a : Passage} {s : ℝ} (h : a.localArc s) :
    ∃ F : Flattening, F.straight a s := by
  obtain ⟨d, hd, hI, hc, hi, -⟩ := h
  let τ : ℝ → ℝ := fun u => s - d + 2 * d * u
  have hτ : MapsTo τ (Icc 0 1) (Icc (s - d) (s + d)) := by
    intro u hu
    exact ⟨by dsimp only [τ]; nlinarith [hu.1], by dsimp only [τ]; nlinarith [hu.2]⟩
  have hwc : ContinuousOn (a.pos ∘ τ) (Icc 0 1) :=
    hc.comp (by fun_prop : Continuous τ).continuousOn hτ
  have hwi : InjOn (a.pos ∘ τ) (Icc 0 1) := by
    intro x hx y hy hxy
    have h1 := hi (hτ hx) (hτ hy) hxy
    dsimp only [τ] at h1
    exact mul_left_cancel₀ (by positivity : (2 * d) ≠ 0) (add_left_cancel h1)
  have hτs (t : ℝ) (ht : t ∈ Ioo (s - d) (s + d)) :
      a.pos t ∈ InteractingSLE.Foundations.ThetaCurve.arcInt (a.pos ∘ τ) := by
    refine ⟨(t - (s - d)) / (2 * d), ⟨div_pos (by linarith [ht.1]) (by linarith), ?_⟩, ?_⟩
    · rw [div_lt_one (by linarith)]
      linarith [ht.2]
    · show a.pos (τ _) = a.pos t
      congr 1
      dsimp only [τ]
      field_simp
      ring
  obtain ⟨E, hE0, hE⟩ := N30_1ArcSphereChart.exists_straighten_simple_arc hwc hwi
    (hτs s ⟨by linarith, by linarith⟩)
  have hG (t : ℝ) (ht : t ∈ Ioo (s - d) (s + d)) : (E.symm (a.pos t)).im = 0 := by
    have h1 := hτs t ht
    rw [← hE] at h1
    obtain ⟨_, ⟨x, -, rfl⟩, hx⟩ := h1
    rw [← hx, E.symm_apply_apply, Complex.ofReal_im]
  have hG0 : E.symm (a.pos s) = 0 := E.symm_apply_eq.2 hE0.symm
  -- choose the orientation
  have key : ∃ H : ℂ ≃ₜ ℂ, ∃ L, PairLift univ H L ∧ H (a.pos s) = 0 ∧
      ∀ t ∈ Ioo (s - d) (s + d), (H (a.pos t)).im = 0 := by
    rcases exists_pairLift_or_conj E.symm with ⟨L, hL⟩ | ⟨L, hL⟩
    · exact ⟨_, L, hL, hG0, hG⟩
    · refine ⟨_, L, hL, ?_, fun t ht => ?_⟩
      · show (starRingEnd ℂ) (E.symm (a.pos s)) = 0
        rw [hG0, map_zero]
      · show ((starRingEnd ℂ) (E.symm (a.pos t))).im = 0
        rw [Complex.conj_im, hG t ht, neg_zero]
  obtain ⟨H, L, hL, h0, him⟩ := key
  set N : Set ℝ := Icc (s - d / 2) (s + d / 2) with hN
  have hNI : N ⊆ Ioo (s - d) (s + d) := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hNn : N ∈ 𝓝 s := Icc_mem_nhds (by linarith) (by linarith)
  have hre : ContinuousOn (fun t => (H (a.pos t)).re) N :=
    Complex.continuous_re.comp_continuousOn (H.continuous.comp_continuousOn
      (hc.mono (hNI.trans Ioo_subset_Icc_self)))
  have hrei : InjOn (fun t => (H (a.pos t)).re) N := by
    intro x hx y hy hxy
    refine hi (Ioo_subset_Icc_self (hNI hx)) (Ioo_subset_Icc_self (hNI hy)) (H.injective ?_)
    exact Complex.ext hxy ((him x (hNI hx)).trans (him y (hNI hy)).symm)
  rcases ContinuousOn.strictMonoOn_of_injOn_Icc' (by linarith : s - d / 2 ≤ s + d / 2) hre hrei
    with hm | hm
  · exact ⟨⟨H, L⟩, hL, h0, N, hNn, hm, fun t ht => him t (hNI ht)⟩
  · refine ⟨⟨H.trans (Homeomorph.neg ℂ), fun z w => L z w + π⟩, pairLift_neg H hL, ?_,
      N, hNn, ?_, fun t ht => ?_⟩
    · show -(H (a.pos s)) = 0
      rw [h0, neg_zero]
    · intro x hx y hy hxy
      show (-(H (a.pos x))).re < (-(H (a.pos y))).re
      rw [Complex.neg_re, Complex.neg_re]
      exact neg_lt_neg (hm hx hy hxy)
    · show (-(H (a.pos t))).im = 0
      rw [Complex.neg_im, him t (hNI ht), neg_zero]

end IGBlueprint.Lib.N27_3
