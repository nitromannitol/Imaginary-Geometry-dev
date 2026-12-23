import IGBlueprint.Lib.N63_5FinPar
import IGBlueprint.Lib.N63_5FinRay
import IGBlueprint.Lib.N50_2FinEsc

/-!
# Node 63.5: the ray from the second label in the logarithmic coordinate of the marked point

`ray_lift`: while the ray is in the closed upper disk it has a lift to the logarithmic half-plane. `log_rel`: two lifts which start at one point are at
one point only at one time of the ray (the logarithm of the ray about its seed is injective). `glue`, `seg`: two paths for the crossing.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N63_5Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_7Fin (up up_cont up_ne up_inj up_half exchange_up)
open IGBlueprint.Lib.N50_2Fin (Mh Mh_eq Mh_cont Mh_inj Mh_zero Mh_img exp_cball)

variable {d : Host} {s : Side} {F : Sph → ℂ}

theorem Ch_up (h : Hs d) {τ : ℂ} (hτ : τ.re ≤ 0) : Ch d (up τ) = pt (Mh d (Complex.exp τ) + d.u) := by
  show d.inC (coverIn d.q (up τ)) = _
  rw [N50_2Fin.coverIn_up, Mh_eq h.hc h.S (exp_cball hτ)]

theorem Mh_exp_ne (h : Hs d) {τ : ℂ} (hτ : τ.re ≤ 0) : Mh d (Complex.exp τ) ≠ 0 := fun h0 => by
  rw [← Mh_zero h.hc h.S] at h0
  exact Complex.exp_ne_zero τ (Mh_inj h.hc h.S (exp_cball hτ) (mem_closedBall_self zero_le_one) h0)

/-- **The chart of the upper disk in the two logarithmic coordinates.** -/
theorem exists_psi (h : Hs d) : ∃ Ψ : ℂ → ℂ, Continuous Ψ ∧ ∀ τ : ℂ, τ.re ≤ 0 → Complex.exp (Ψ τ) = Mh d (Complex.exp τ) := by
  have h0 : Mh d (Complex.exp 0) ≠ 0 := Mh_exp_ne h (by simp)
  obtain ⟨Ψ, h1, -, h2⟩ := N50_2Fin.exp_lift (S := {τ : ℂ | τ.re ≤ 0}) (r := fun τ => ((min τ.re 0 : ℝ) : ℂ) + (τ.im : ℂ) * Complex.I)
    (f := fun τ => Mh d (Complex.exp τ)) (by fun_prop) (fun z => by
      show (((min z.re 0 : ℝ) : ℂ) + (z.im : ℂ) * Complex.I).re ≤ 0
      simp) (fun z hz => by
      have hz' : z.re ≤ 0 := hz
      rw [min_eq_left hz', Complex.re_add_im]) ((Mh_cont h.hc h.S).comp Complex.continuous_exp.continuousOn fun z hz => exp_cball hz)
    (fun z hz => Mh_exp_ne h hz) (a := 0) (e := Complex.log (Mh d (Complex.exp 0))) (by simp) (Complex.exp_log h0)
  exact ⟨Ψ, h1, h2⟩

/-- **Two logarithms of a part of the ray differ by a constant.** -/
theorem log_rel (h : Hs d) {Ψ : ℂ → ℂ} (h1 : Continuous Ψ) (h2 : ∀ τ : ℂ, τ.re ≤ 0 → Complex.exp (Ψ τ) = Mh d (Complex.exp τ))
    {A : Curve} {𝓁 : ℝ → ℂ} (l1 : ContinuousOn 𝓁 (Ioo 0 1)) (l3 : ∀ t ∈ Ioo (0 : ℝ) 1, A.run t = pt (Complex.exp (𝓁 t) + d.u))
    {a : ℝ → ℂ} {ρ : ℝ → ℝ} {x y : ℝ} (ha : ContinuousOn a (Icc x y)) (hre : ∀ r ∈ Icc x y, (a r).re ≤ 0) (hρ : ContinuousOn ρ (Icc x y))
    (hρ' : ∀ r ∈ Icc x y, ρ r ∈ Ioo (0 : ℝ) 1) (hr : ∀ r ∈ Icc x y, A.run (ρ r) = Ch d (up (a r))) {r : ℝ} (hrI : r ∈ Icc x y) :
    Ψ (a r) - 𝓁 (ρ r) = Ψ (a x) - 𝓁 (ρ x) := by
  have hxy : x ≤ y := hrI.1.trans hrI.2
  have hm : MapsTo (fun s => x + s) (Icc 0 (y - x)) (Icc x y) := fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hs : ContinuousOn (fun s => x + s) (Icc 0 (y - x)) := by fun_prop
  have := N49_3Fin.lift_const (θ := fun s => 𝓁 (ρ (x + s))) (θ' := fun s => Ψ (a (x + s))) (sub_nonneg.2 hxy)
    ((l1.comp hρ hρ').comp hs hm) ((h1.comp_continuousOn ha).comp hs hm) (fun t ht => by
      show Complex.exp (𝓁 (ρ (x + t))) = Complex.exp (Ψ (a (x + t)))
      have h3 := hm ht
      have h4 := hr _ h3
      rw [l3 _ (hρ' _ h3), Ch_up h (hre _ h3)] at h4
      rw [h2 _ (hre _ h3)]; exact add_right_cancel (OnePoint.coe_injective h4)) (t := r - x) ⟨by linarith [hrI.1], by linarith [hrI.2]⟩
  simp only [add_sub_cancel, add_zero] at this
  exact this

theorem cl_disk (h : Hs d) : closure (onSphere (d.C.window d.z)) ⊆ (fun w => pt (Mh d w + d.u)) '' closedBall 0 1 := by
  have h1 : IsCompact ((fun w => pt (Mh d w + d.u)) '' closedBall 0 1) := (isCompact_closedBall _ _).image_of_continuousOn
    (OnePoint.continuous_coe.comp_continuousOn ((Mh_cont h.hc h.S).add continuousOn_const))
  refine closure_minimal ?_ h1.isClosed
  rintro _ ⟨p, hp, rfl⟩
  have h2 : p - d.u ∈ Mh d '' ball 0 1 := by rw [Mh_img h.hc h.S]; show p - d.u + d.u ∈ points (d.C.window d.z); rw [sub_add_cancel]; exact hp
  obtain ⟨w, hw, e⟩ := h2
  exact ⟨w, ball_subset_closedBall hw, by show pt (Mh d w + d.u) = _; rw [e, sub_add_cancel]⟩

/-- The inverse of an injective map of a compact set. -/
theorem inv_cont {K : Set ℂ} (hK : IsCompact K) {f : ℂ → ℂ} (hf : ContinuousOn f K) (hi : InjOn f K) :
    ContinuousOn (Function.invFunOn f K) (f '' K) := by
  have h1 : ∀ t ∈ K, Function.invFunOn f K (f t) = t := fun t ht => hi.leftInvOn_invFunOn ht
  rw [continuousOn_iff_isClosed]
  intro C hC
  refine ⟨f '' (K ∩ C), ((hK.inter_right hC).image_of_continuousOn (hf.mono inter_subset_left)).isClosed, ?_⟩
  ext x
  constructor
  · rintro ⟨h2, t, ht, rfl⟩
    have h2 : Function.invFunOn f K (f t) ∈ C := h2
    rw [h1 t ht] at h2
    exact ⟨⟨t, ⟨ht, h2⟩, rfl⟩, ⟨t, ht, rfl⟩⟩
  · rintro ⟨⟨t, ⟨ht, h2⟩, rfl⟩, -⟩
    exact ⟨show Function.invFunOn f K (f t) ∈ C by rw [h1 t ht]; exact h2, ⟨t, ht, rfl⟩⟩

/-- **The lift of the ray in the closed upper disk.** -/
theorem ray_lift (h : Hs d) {A : Curve} {𝓁 : ℝ → ℂ} (l1 : ContinuousOn 𝓁 (Ioo 0 1))
    (l3 : ∀ t ∈ Ioo (0 : ℝ) 1, A.run t = pt (Complex.exp (𝓁 t) + d.u)) {e T : ℝ} (e0 : 0 < e) (eT : e ≤ T) (T1 : T < 1)
    (hcl : ∀ r ∈ Icc e T, A.run r ∈ closure (onSphere (d.C.window d.z))) {τ₀ : ℂ} (hτ : τ₀.re ≤ 0) (h0 : Ch d (up τ₀) = A.run e) :
    ∃ L : ℝ → ℂ, ContinuousOn L (Icc 0 1) ∧ L 0 = τ₀ ∧ ∀ t ∈ Icc (0 : ℝ) 1, (L t).re ≤ 0 ∧ Ch d (up (L t)) = A.run (e + (T - e) * t) := by
  have hm : MapsTo (fun t => e + (T - e) * t) (Icc 0 1) (Icc e T) := fun t ht => ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
  have hm' : ∀ r ∈ Icc e T, r ∈ Ioo (0 : ℝ) 1 := fun r hr => ⟨e0.trans_le hr.1, hr.2.trans_lt T1⟩
  -- the inverse of the chart
  have hK : IsCompact (closedBall (0 : ℂ) 1) := isCompact_closedBall _ _
  have hinv : ∃ J : ℂ → ℂ, ContinuousOn J (Mh d '' closedBall 0 1) ∧ ∀ w ∈ closedBall (0 : ℂ) 1, J (Mh d w) = w := by
    refine ⟨Function.invFunOn (Mh d) (closedBall 0 1), ?_, fun w hw => (Mh_inj h.hc h.S).leftInvOn_invFunOn hw⟩
    exact inv_cont hK (Mh_cont h.hc h.S) (Mh_inj h.hc h.S)
  obtain ⟨J, j1, j2⟩ := hinv
  have hv : ∀ r ∈ Icc e T, ∃ w ∈ closedBall (0 : ℂ) 1, Mh d w = Complex.exp (𝓁 r) := fun r hr => by
    obtain ⟨w, hw, e1⟩ := cl_disk h (hcl r hr)
    rw [l3 r (hm' r hr)] at e1
    exact ⟨w, hw, add_right_cancel (OnePoint.coe_injective e1)⟩
  have hc : ContinuousOn (fun t => J (Complex.exp (𝓁 (e + (T - e) * t)))) (Icc 0 1) := by
    refine j1.comp (Complex.continuous_exp.comp_continuousOn (l1.comp (by fun_prop) fun t ht => hm' _ (hm ht))) fun t ht => ?_
    obtain ⟨w, hw, e1⟩ := hv _ (hm ht)
    exact ⟨w, hw, e1⟩
  obtain ⟨L, c1, c2⟩ := N49_3Fin.exists_lift hc fun t ht h1 => by
    obtain ⟨w, hw, e1⟩ := hv _ (hm ht)
    rw [← e1, j2 w hw] at h1
    rw [h1, Mh_zero h.hc h.S] at e1
    exact Complex.exp_ne_zero _ e1.symm
  have c3 : ∀ t ∈ Icc (0 : ℝ) 1, Complex.exp (L t) ∈ closedBall (0 : ℂ) 1 ∧ Mh d (Complex.exp (L t)) = Complex.exp (𝓁 (e + (T - e) * t)) := fun t ht => by
    obtain ⟨w, hw, e1⟩ := hv _ (hm ht)
    rw [c2 t ht, ← e1, j2 w hw]; exact ⟨hw, rfl⟩
  have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have c4 : Complex.exp (τ₀ - L 0) = 1 := by
    rw [Complex.exp_sub, div_eq_one_iff_eq (Complex.exp_ne_zero _)]
    refine Mh_inj h.hc h.S (exp_cball hτ) (c3 0 m0).1 ?_
    rw [Ch_up h hτ, l3 e (hm' e ⟨le_rfl, eT⟩)] at h0
    rw [(c3 0 m0).2, mul_zero, add_zero]; exact add_right_cancel (OnePoint.coe_injective h0)
  have c5 : ∀ t, Complex.exp (L t + (τ₀ - L 0)) = Complex.exp (L t) := fun t => by rw [Complex.exp_add, c4, mul_one]
  refine ⟨fun t => L t + (τ₀ - L 0), (c1.add continuous_const).continuousOn, by ring, fun t ht => ?_⟩
  obtain ⟨a1, a2⟩ := c3 t ht
  have a3 : (L t + (τ₀ - L 0)).re ≤ 0 := by
    have h1 := mem_closedBall_zero_iff.1 (c5 t ▸ a1)
    rw [Complex.norm_exp] at h1
    exact Real.exp_le_one_iff.1 h1
  refine ⟨a3, ?_⟩
  rw [Ch_up h a3, c5, a2, l3 _ (hm' _ (hm ht))]

/-- Two paths, one after the other. -/
theorem glue {f g : ℝ → ℂ} (hf : ContinuousOn f (Icc 0 1)) (hg : ContinuousOn g (Icc 0 1)) (h : f 1 = g 0) :
    ∃ k : ℝ → ℂ, ContinuousOn k (Icc 0 1) ∧ k 0 = f 0 ∧ k 1 = g 1 ∧ ∀ t ∈ Icc (0 : ℝ) 1, (∃ r ∈ Icc (0 : ℝ) 1, k t = f r) ∨ ∃ r ∈ Icc (0 : ℝ) 1, k t = g r := by
  refine ⟨fun t => if t ≤ 1 / 2 then f (2 * t) else g (2 * t - 1), ?_, ?_, ?_, fun t ht => ?_⟩
  · have h1 : Continuous fun t : ℝ => if t ≤ 1 / 2 then f (projIcc 0 1 zero_le_one (2 * t)) else g (projIcc 0 1 zero_le_one (2 * t - 1)) := by
      refine Continuous.if_le ?_ ?_ continuous_id continuous_const fun t ht => ?_
      · exact (hf.comp_continuous continuous_subtype_val fun x => x.2).comp (continuous_projIcc.comp (by fun_prop))
      · exact (hg.comp_continuous continuous_subtype_val fun x => x.2).comp (continuous_projIcc.comp (by fun_prop))
      · rw [ht, show 2 * (1 / 2 : ℝ) - 1 = 0 by norm_num, show 2 * (1 / 2 : ℝ) = 1 by norm_num, projIcc_left, projIcc_right]; exact h
    refine h1.continuousOn.congr fun t ht => ?_
    show (if t ≤ 1 / 2 then f (2 * t) else g (2 * t - 1)) =
      if t ≤ 1 / 2 then f (projIcc 0 1 zero_le_one (2 * t)) else g (projIcc 0 1 zero_le_one (2 * t - 1))
    split_ifs with h2
    · rw [projIcc_of_mem zero_le_one (show 2 * t ∈ Icc (0 : ℝ) 1 from ⟨by linarith [ht.1], by linarith⟩)]
    · rw [projIcc_of_mem zero_le_one (show 2 * t - 1 ∈ Icc (0 : ℝ) 1 from ⟨by linarith, by linarith [ht.2]⟩)]
  · show (if (0 : ℝ) ≤ 1 / 2 then f (2 * 0) else g (2 * 0 - 1)) = _
    rw [ite_eq_left (by norm_num), mul_zero]
  · show (if (1 : ℝ) ≤ 1 / 2 then f (2 * 1) else g (2 * 1 - 1)) = _
    rw [ite_eq_right (by norm_num), show 2 * (1 : ℝ) - 1 = 1 by norm_num]
  · show (∃ r ∈ Icc (0 : ℝ) 1, (if t ≤ 1 / 2 then f (2 * t) else g (2 * t - 1)) = f r) ∨ _
    by_cases h2 : t ≤ 1 / 2
    · exact .inl ⟨2 * t, ⟨by linarith [ht.1], by linarith⟩, ite_eq_left h2⟩
    · push Not at h2
      exact .inr ⟨2 * t - 1, ⟨by linarith, by linarith [ht.2]⟩, ite_eq_right (not_le.2 h2)⟩

/-- **A path in the open half-plane** between two real points. -/
def seg (a x t : ℝ) : Sph := pt (((a + (x - a) * t : ℝ) : ℂ) + ((t * (1 - t) : ℝ) : ℂ) * Complex.I)

theorem seg_cont (a x : ℝ) : Continuous (seg a x) := OnePoint.continuous_coe.comp (by fun_prop)

theorem seg_zero (a x : ℝ) : seg a x 0 = realPt a := by unfold seg realPt; simp
theorem seg_one (a x : ℝ) : seg a x 1 = realPt x := by unfold seg realPt; simp

theorem seg_half {a x t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : seg a x t ∈ half := by
  refine ⟨_, ?_, rfl⟩
  show 0 < (((a + (x - a) * t : ℝ) : ℂ) + ((t * (1 - t) : ℝ) : ℂ) * Complex.I).im
  have h1 := mul_pos ht.1 (sub_pos.2 ht.2)
  rw [Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im]; linarith

theorem seg_cl {a x t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : seg a x t ∈ closure half := by
  refine N9_4Fin.mem_shut.2 ?_
  have h1 := mul_nonneg ht.1 (sub_nonneg.2 ht.2)
  rw [Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im]; linarith

end IGBlueprint.Lib.N63_5Fin
