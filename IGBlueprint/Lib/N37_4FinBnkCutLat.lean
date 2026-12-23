import IGBlueprint.Lib.N37_4FinBnkCutFre

/-!
# Node 37.4: `FreeLater`

`freeLater : FreeLater`. The closed disk is divided by a chord close to the one preimage `ξ` of the new tip: `A` is the image of the part at `ξ`, off
the window, and `B` is the image of the rest. `B` is compact and does not contain the tip, so the ray stays off `B` for a short time. From the later
tip follow the radius of the later chart until it meets `B`, then the chord, then the given path from its last point in `A` on.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal Real ComplexConjugate Classical

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_7Fin (ext_inv later_closure domain_anti)

variable {e : PlaneRay} {T s : ℝ}

/-- The height over the chord. -/
def lev (ξ z : ℂ) : ℝ := (z * conj ξ).re

theorem lev_cont (ξ : ℂ) : Continuous (lev ξ) := Complex.continuous_re.comp (continuous_id.mul continuous_const)

theorem lev_one {ξ z : ℂ} (hξ : ‖ξ‖ = 1) (hz : ‖z‖ ≤ 1) (h : 1 ≤ lev ξ z) : z = ξ := by
  have h1 : ‖z - ξ‖ ^ 2 = ‖z‖ ^ 2 - 2 * lev ξ z + ‖ξ‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_sub]
    unfold lev; ring
  have h2 : ‖z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg z]
  rw [hξ] at h1
  have h3 : ‖z - ξ‖ ^ 2 ≤ 0 := by rw [h1]; linarith
  exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h3 (sq_nonneg _))))

theorem invc_cont (hg : e.generated) (T : ℝ) : ContinuousOn (fun z : ℂ => e.inv T (pt z)) (closedBall 0 1) :=
  (ext_inv hg T).2.comp OnePoint.continuous_coe.continuousOn fun z hz =>
    image_closure_subset_closure_image OnePoint.continuous_coe ⟨z, rad_mem_cl.2 (mem_closedBall_zero_iff.1 hz), rfl⟩

theorem inv_zero (hg : e.generated) (T : ℝ) : e.inv T (pt 0) = pole := (N24_5Ray.atTip_of_generated hg T).1.2.1

theorem pole_domain (e : PlaneRay) (T : ℝ) : pole ∈ e.domain T :=
  mem_connectedComponentIn (fun ⟨z, _, h⟩ => OnePoint.coe_ne_infty z h)

/-- **The chord close to a new tip.** `A` is the side of the tip, off the window; `B` is the other side. -/
structure Chord (e : PlaneRay) (T : ℝ) (C : Set ℂ) (ξ : ℂ) (a : ℝ) (A B : Set Sph) : Prop where
  a0 : 0 < a
  cA : IsClosed A
  cB : IsClosed B
  tip : pt (e.η T) ∉ B
  pole : pole ∉ A
  zero : IGBlueprint.pole ∈ B
  off : ∀ w : ℂ, pt w ∈ A → w ∉ C
  cover : closure (e.domain T) ⊆ A ∪ B
  both : ∀ x ∈ A, x ∈ B → x ∈ e.domain T → ∃ z : ℂ, ‖z‖ < 1 ∧ lev ξ z = a ∧ e.inv T (pt z) = x
  chord : ∀ z : ℂ, ‖z‖ < 1 → lev ξ z = a → e.inv T (pt z) ∈ A ∩ B

theorem exists_chord (hg : e.generated) (h0 : e.η T ≠ 0) (hn : ∀ u < T, e.η u ≠ e.η T) {C : Set ℂ} (hC : IsCompact C) (hTC : e.η T ∉ C) :
    ∃ ξ a A B, Chord e T C ξ a A B := by
  obtain ⟨ξ, hξ, hξT, hu⟩ := tip_unique hg h0 hn
  have hc := invc_cont hg T
  have hb : IsCompact (closedBall (0 : ℂ) 1) := isCompact_closedBall _ _
  set f : ℂ → Sph := fun z => e.inv T (pt z) with hf
  have hK : IsCompact (closedBall (0 : ℂ) 1 ∩ f ⁻¹' (pt '' C)) :=
    hb.of_isClosed_subset (hc.preimage_isClosed_of_isClosed isClosed_closedBall (hC.image OnePoint.continuous_coe).isClosed) inter_subset_left
  have hlt : ∀ z ∈ closedBall (0 : ℂ) 1 ∩ f ⁻¹' (pt '' C), lev ξ z < 1 := fun z ⟨h1, h2⟩ => by
    by_contra h3
    have h4 : z = ξ := lev_one hξ (mem_closedBall_zero_iff.1 h1) (not_lt.1 h3)
    obtain ⟨w, hw, h5⟩ := h2
    rw [h4] at h5
    exact hTC ((OnePoint.coe_injective (h5.trans hξT) : w = e.η T) ▸ hw)
  obtain ⟨a, a0, a1, ha⟩ : ∃ a : ℝ, 0 < a ∧ a < 1 ∧ ∀ z ∈ closedBall (0 : ℂ) 1 ∩ f ⁻¹' (pt '' C), lev ξ z < a := by
    rcases (closedBall (0 : ℂ) 1 ∩ f ⁻¹' (pt '' C)).eq_empty_or_nonempty with h | h
    · exact ⟨1 / 2, by norm_num, by norm_num, fun z hz => by rw [h] at hz; exact absurd hz (notMem_empty _)⟩
    · obtain ⟨z, hz, hm⟩ := hK.exists_isMaxOn h (lev_cont ξ).continuousOn
      refine ⟨(1 + max 0 (lev ξ z)) / 2, by positivity, ?_, fun w hw => ?_⟩
      · have : max 0 (lev ξ z) < 1 := max_lt one_pos (hlt z hz)
        linarith
      · have h1 : lev ξ w ≤ max 0 (lev ξ z) := (hm hw).trans (le_max_right _ _)
        have h2 : max 0 (lev ξ z) < 1 := max_lt one_pos (hlt z hz)
        linarith
  have hclosed : ∀ S : Set ℂ, IsClosed S → IsClosed (f '' (closedBall 0 1 ∩ S)) := fun S hS =>
    ((hb.inter_right hS).image_of_continuousOn (hc.mono inter_subset_left)).isClosed
  have hdom : ∀ z ∈ closedBall (0 : ℂ) 1, f z ∈ e.domain T → ‖z‖ < 1 := fun z hz h =>
    lt_of_le_of_ne (mem_closedBall_zero_iff.1 hz) fun h1 => inv_off hg T h1 h
  refine ⟨ξ, a, f '' (closedBall 0 1 ∩ {z | a ≤ lev ξ z}), f '' (closedBall 0 1 ∩ {z | lev ξ z ≤ a}), a0,
    hclosed _ (isClosed_le continuous_const (lev_cont ξ)), hclosed _ (isClosed_le (lev_cont ξ) continuous_const), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨z, ⟨hz, hz1⟩, h⟩
    have h1 := hu z (mem_closedBall_zero_iff.1 hz) h
    have h2 : lev ξ ξ = 1 := by
      unfold lev; rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hξ]; norm_num
    have hz1 : lev ξ z ≤ a := hz1
    rw [h1, h2] at hz1; linarith
  · rintro ⟨z, ⟨hz, hz1⟩, h⟩
    have h1 : ‖z‖ < 1 := hdom z hz (by rw [h]; exact pole_domain e T)
    have h2 : z = 0 := inv_inj hg T h1 (by simp) (h.trans (inv_zero hg T).symm)
    have hz1 : a ≤ lev ξ z := hz1
    rw [h2] at hz1; unfold lev at hz1; simp at hz1; linarith
  · exact ⟨0, ⟨by simp, by show lev ξ 0 ≤ a; unfold lev; simpa using a0.le⟩, inv_zero hg T⟩
  · rintro w ⟨z, ⟨hz, hz1⟩, h⟩ hw
    exact absurd (ha z ⟨hz, ⟨w, hw, h.symm⟩⟩) (not_lt.2 hz1)
  · have h1 : f '' (closedBall 0 1) ⊆ f '' (closedBall 0 1 ∩ {z | a ≤ lev ξ z}) ∪ f '' (closedBall 0 1 ∩ {z | lev ξ z ≤ a}) := by
      rintro _ ⟨z, hz, rfl⟩
      rcases le_total a (lev ξ z) with h | h
      · exact Or.inl ⟨z, ⟨hz, h⟩, rfl⟩
      · exact Or.inr ⟨z, ⟨hz, h⟩, rfl⟩
    refine (closure_minimal ?_ (hb.image_of_continuousOn hc).isClosed).trans h1
    intro x hx
    obtain ⟨_, ⟨z, hz, rfl⟩, h⟩ := (ext_inv hg T).1.2.2.1.surjOn hx
    exact ⟨z, ball_subset_closedBall hz, h⟩
  · rintro x ⟨z, ⟨hz, hz1⟩, h⟩ ⟨w, ⟨hw, hw1⟩, h'⟩ hx
    have b1 := hdom z hz (by rw [h]; exact hx)
    have b2 : z = w := inv_inj hg T b1 (hdom w hw (by rw [h']; exact hx)) (h.trans h'.symm)
    exact ⟨z, b1, le_antisymm (by rw [b2]; exact hw1) hz1, h⟩
  · intro z hz hz1
    have h1 : z ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hz.le
    exact ⟨⟨z, ⟨h1, hz1.ge⟩, rfl⟩, ⟨z, ⟨h1, hz1.le⟩, rfl⟩⟩

theorem value_cont {f : ℝ → Sph} {S : Set ℝ} (hf : ContinuousOn f S) (h : ∀ x ∈ S, f x ≠ pole) : ContinuousOn (fun x => value (f x)) S :=
  fun x hx => (WindSwap.continuousAt_value (h x hx)).comp_continuousWithinAt (hf x hx)

theorem pt_value {x : Sph} (h : x ≠ pole) : pt (value x) = x := by
  rcases x with _ | y
  · exact absurd rfl h
  · rfl

/-- **The radius of the later chart until it meets `B`.** -/
theorem exists_run (hg : e.generated) {C : Set ℂ} {ξ : ℂ} {a : ℝ} {A B : Set Sph} (K : Chord e T C ξ a A B) (hs : T ≤ s) (hsB : pt (e.η s) ∉ B) :
    ∃ φ : ℝ → ℂ, ContinuousOn φ (Icc 0 1) ∧ φ 0 = e.η s ∧ (∀ x ∈ Ioc (0 : ℝ) 1, φ x ∉ C ∧ φ x ∉ e.trace s) ∧
      pt (φ 1) ∈ A ∧ pt (φ 1) ∈ B ∧ pt (φ 1) ∈ e.domain T := by
  set ψ : ℝ → Sph := fun x => e.inv s (pt (((1 - x : ℝ) : ℂ) * cis (e.w s))) with hψ
  have hn : ∀ x ∈ Icc (0 : ℝ) 1, ‖((1 - x : ℝ) : ℂ) * cis (e.w s)‖ = 1 - x := fun x hx => by
    rw [norm_mul, rad_norm_cis, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith [hx.2])]
  have hc : ContinuousOn ψ (Icc 0 1) := (invc_cont hg s).comp (by fun_prop) fun x hx => by
    rw [mem_closedBall_zero_iff, hn x hx]; linarith [hx.1]
  have h0 : ψ 0 = pt (e.η s) := by
    show e.inv s (pt (((1 - 0 : ℝ) : ℂ) * cis (e.w s))) = _
    rw [sub_zero, Complex.ofReal_one, one_mul]; exact (N24_5Ray.atTip_of_generated hg s).2
  have h1 : ψ 1 = pole := by
    show e.inv s (pt (((1 - 1 : ℝ) : ℂ) * cis (e.w s))) = _
    rw [sub_self, Complex.ofReal_zero, zero_mul]; exact inv_zero hg s
  have hd : ∀ x ∈ Ioc (0 : ℝ) 1, ψ x ∈ e.domain s := fun x hx => inv_in hg s (by rw [hn x ⟨hx.1.le, hx.2⟩]; linarith [hx.1])
  have hS : IsCompact (Icc (0 : ℝ) 1 ∩ ψ ⁻¹' B) :=
    isCompact_Icc.of_isClosed_subset (hc.preimage_isClosed_of_isClosed isClosed_Icc K.cB) inter_subset_left
  obtain ⟨x₁, ⟨hx1, hx2⟩, hx3⟩ := hS.exists_isLeast ⟨1, ⟨zero_le_one, le_rfl⟩, by show ψ 1 ∈ B; rw [h1]; exact K.zero⟩
  have hx0 : 0 < x₁ := lt_of_le_of_ne hx1.1 fun h => hsB (by rw [← h0, h]; exact hx2)
  have hcov : ∀ x ∈ Ioc (0 : ℝ) 1, ψ x ∈ A ∪ B := fun x hx => K.cover (subset_closure (domain_anti e hs (hd x hx)))
  have hA : ∀ x ∈ Icc (0 : ℝ) x₁, ψ x ∈ A := by
    have h2 : MapsTo ψ (Ioo 0 x₁) A := fun x hx => (hcov x ⟨hx.1, hx.2.le.trans hx1.2⟩).resolve_right fun h =>
      absurd (hx3 ⟨⟨hx.1.le, hx.2.le.trans hx1.2⟩, h⟩) (not_le.2 hx.2)
    have h3 := h2.closure_of_continuousOn (by
      rw [closure_Ioo hx0.ne]; exact hc.mono (Icc_subset_Icc_right hx1.2))
    rw [closure_Ioo hx0.ne, K.cA.closure_eq] at h3
    exact h3
  have hp : ∀ x ∈ Icc (0 : ℝ) x₁, ψ x ≠ pole := fun x hx h => K.pole (h ▸ hA x hx)
  have hm : ∀ x ∈ Icc (0 : ℝ) 1, x₁ * x ∈ Icc 0 x₁ := fun x hx => ⟨mul_nonneg hx0.le hx.1, mul_le_of_le_one_right hx0.le hx.2⟩
  have hφ : ∀ x ∈ Icc (0 : ℝ) 1, pt (value (ψ (x₁ * x))) = ψ (x₁ * x) := fun x hx => pt_value (hp _ (hm x hx))
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  refine ⟨fun x => value (ψ (x₁ * x)), ?_, ?_, fun x hx => ?_, ?_, ?_, ?_⟩
  · exact (value_cont (hc.mono (Icc_subset_Icc_right hx1.2)) hp).comp (by fun_prop) hm
  · show value (ψ (x₁ * 0)) = _
    rw [mul_zero, h0]; rfl
  · have hx' : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1.le, hx.2⟩
    refine ⟨K.off _ (by rw [hφ x hx']; exact hA _ (hm x hx')), fun h => ?_⟩
    have h2 := hd (x₁ * x) ⟨mul_pos hx0 hx.1, (hm x hx').2.trans hx1.2⟩
    rw [← hφ x hx'] at h2
    exact connectedComponentIn_subset _ _ h2 (mem_image_of_mem pt h)
  · show pt (value (ψ (x₁ * 1))) ∈ A
    rw [hφ 1 h11]; exact hA _ (hm 1 h11)
  · show pt (value (ψ (x₁ * 1))) ∈ B
    rw [hφ 1 h11, mul_one]; exact hx2
  · show pt (value (ψ (x₁ * 1))) ∈ e.domain T
    rw [hφ 1 h11, mul_one]; exact domain_anti e hs (hd _ ⟨hx0, hx1.2⟩)

/-- **The last point of the given path in `A`.** -/
theorem chord_last {C : Set ℂ} {ξ : ℂ} {a : ℝ} {A B : Set Sph} (K : Chord e T C ξ a A B) (hg : e.generated) {γ : ℝ → ℂ} (g1 : Continuous γ)
    (g2 : γ 0 = e.η T) (g3 : Tendsto γ atTop (Bornology.cobounded ℂ)) (g4 : ∀ x > 0, pt (γ x) ∈ e.domain T) :
    ∃ y > 0, pt (γ y) ∈ A ∧ ∀ x ≥ y, pt (γ x) ∈ B := by
  have hc : Continuous fun x => pt (γ x) := OnePoint.continuous_coe.comp g1
  obtain ⟨Y, hY⟩ := eventually_atTop.1 ((N24_5Ray.tendsto_pt_cobounded.comp g3).eventually (K.cA.isOpen_compl.mem_nhds K.pole))
  have hS : IsCompact (Icc (0 : ℝ) (max Y 0) ∩ (fun x => pt (γ x)) ⁻¹' A) := isCompact_Icc.inter_right (K.cA.preimage hc)
  have h0 : pt (γ 0) ∈ A := by
    rw [g2]; exact (K.cover (later_closure hg le_rfl)).resolve_right K.tip
  obtain ⟨y, ⟨hy1, hy2⟩, hy3⟩ := hS.exists_isGreatest ⟨0, ⟨le_rfl, le_max_right _ _⟩, h0⟩
  have h1 : MapsTo (fun x => pt (γ x)) (Ioi y) B := fun x hx => by
    have hx0 : 0 < x := hy1.1.trans_lt hx
    refine (K.cover (subset_closure (g4 x hx0))).resolve_left fun h => ?_
    rcases le_total x (max Y 0) with h2 | h2
    · exact absurd (hy3 ⟨⟨hx0.le, h2⟩, h⟩) (not_le.2 hx)
    · exact hY x ((le_max_left _ _).trans h2) h
  have h2 := h1.closure hc
  rw [closure_Ioi, K.cB.closure_eq] at h2
  refine ⟨y, lt_of_le_of_ne hy1.1 fun h => K.tip ?_, hy2, h2⟩
  have := h2 (self_mem_Ici (a := y))
  rw [← h] at this
  rw [← g2]; exact this

/-- **A free position stays free for a short time.** -/
theorem freeLater : FreeLater := by
  intro e hg T V hV h0 hTC hn ⟨γ, g1, g2, g3, g4⟩
  obtain ⟨ξ, a, A, B, K⟩ := exists_chord hg h0 hn hV.isCompact_closure hTC
  have hη : Continuous e.η := (N20_0.continuous_of_generated hg).2
  have ho : IsOpen {u | pt (e.η u) ∉ B ∧ e.η u ∉ closure (points V)} :=
    (K.cB.preimage (OnePoint.continuous_coe.comp hη)).isOpen_compl.inter (isClosed_closure.preimage hη).isOpen_compl
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (ho.mem_nhds ⟨K.tip, hTC⟩)
  refine ⟨δ, hδ, fun s hs => ?_⟩
  have hnew : ∀ u ∈ Icc T s, pt (e.η u) ∉ B ∧ e.η u ∉ closure (points V) := fun u hu => hball (by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (by linarith [hu.1])]; linarith [hu.2, hs.2])
  refine ⟨?_, fun u hu => (hnew u hu).2⟩
  have hB : ∀ w : ℂ, pt w ∈ B → pt w ∈ e.domain T → w ∉ e.trace s := by
    rintro w h1 h2 (rfl | ⟨u, hu, rfl⟩)
    · exact connectedComponentIn_subset _ _ h2 (mem_image_of_mem pt (Or.inl rfl))
    · rcases le_total u T with h | h
      · exact connectedComponentIn_subset _ _ h2 (mem_image_of_mem pt (Or.inr ⟨u, h, rfl⟩))
      · exact (hnew u ⟨h, hu⟩).1 h1
  have hγ := path_domain (e := e) (T := T) g1 g3 fun x hx => (g4 x hx).2
  obtain ⟨φ, p1, p2, p3, p4, p5, p6⟩ := exists_run hg K hs.1.le (hnew s ⟨hs.1.le, le_rfl⟩).1
  obtain ⟨y, y0, y1, y2⟩ := chord_last K hg g1 g2 g3 hγ
  obtain ⟨z, z1, z2, z3⟩ := K.both _ p4 p5 p6
  obtain ⟨z', z1', z2', z3'⟩ := K.both _ y1 (y2 y le_rfl) (hγ y y0)
  let Q : Set ℂ := ball 0 1 ∩ {z | lev ξ z = a}
  have hQc : Convex ℝ Q := by
    refine (convex_ball 0 1).inter fun u hu v hv b c hb hc hbc => ?_
    show lev ξ (b • u + c • v) = a
    have h1 : lev ξ (b • u + c • v) = b * lev ξ u + c * lev ξ v := by
      unfold lev; rw [add_mul, Complex.add_re, smul_mul_assoc, smul_mul_assoc, Complex.smul_re, Complex.smul_re]; rfl
    rw [h1, show lev ξ u = a from hu, show lev ξ v = a from hv, ← add_mul, hbc, one_mul]
  have hQ : ∀ z ∈ Q, e.inv T (pt z) ∈ A ∩ B ∧ e.inv T (pt z) ∈ e.domain T ∧ e.inv T (pt z) ≠ pole := fun z hz => by
    have h1 : ‖z‖ < 1 := mem_ball_zero_iff.1 hz.1
    have h2 := K.chord z h1 hz.2
    exact ⟨h2, inv_in hg T h1, fun h => K.pole (h ▸ h2.1)⟩
  have hcT : ContinuousOn (fun z : ℂ => e.inv T (pt z)) Q := (invc_cont hg T).mono fun z hz => ball_subset_closedBall hz.1
  have hcQ : ContinuousOn (fun z : ℂ => value (e.inv T (pt z))) Q := fun z hz =>
    ContinuousAt.comp_continuousWithinAt (f := fun z : ℂ => e.inv T (pt z)) (g := value) (WindSwap.continuousAt_value (hQ z hz).2.2) (hcT z hz)
  have hj : JoinedIn {w | w ∉ closure (points V) ∧ w ∉ e.trace s} (φ 1) (γ y) := by
    have h1 : JoinedIn Q z z' := (hQc.isPathConnected ⟨z, mem_ball_zero_iff.2 z1, z2⟩).joinedIn _ ⟨mem_ball_zero_iff.2 z1, z2⟩ _
      ⟨mem_ball_zero_iff.2 z1', z2'⟩
    have h2 := h1.map hcQ
    rw [show value (e.inv T (pt z)) = φ 1 by rw [z3]; rfl, show value (e.inv T (pt z')) = γ y by rw [z3']; rfl] at h2
    refine h2.mono ?_
    rintro _ ⟨q, hq, rfl⟩
    obtain ⟨h3, h4, h5⟩ := hQ q hq
    rw [← pt_value h5] at h3 h4
    exact ⟨K.off _ h3.1, hB _ h3.2 h4⟩
  obtain ⟨Γ, q1, q2, q3, q4⟩ := free_join (G := {w | w ∉ closure (points V) ∧ w ∉ e.trace s}) p1 p3 hj g1
    (fun x hx => ⟨(g4 x (y0.trans_le hx)).1, hB _ (y2 x hx) (hγ x (y0.trans_le hx))⟩) g3
  exact ⟨Γ, q1, q2.trans p2, q3, q4⟩

end IGBlueprint.Lib.N37_4Fin
