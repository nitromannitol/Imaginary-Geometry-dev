import IGBlueprint.Lib.N11_4LrwTau

/-!
# Node 11.4, the short curve at a label: from the face to the wall

`ToWall`: a path from a face of the box to a wall, in the half plane until its last time, in the ring, off the arc and the closed first patch.
`rim`: the points of the half plane close to a wall.  `Across.exits`: such paths exist for both walls, from different faces; if the arc misses the wall, to every
point of the wall in the ring.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex

namespace IGBlueprint.Lib.N11_4Lrw
open IGBlueprint IGBlueprint.Lib
open N11_4Md
open IGBlueprint.Lib.N11_4Lrs (door door_ball patchRect rect_ball pt_half glue glue_cont glue_left glue_right)

local notation "I" => unitInterval

/-- A path from the face `σ` of the box to the point `y` of the wall `s`, in the ring, off the arc and the closed first patch. -/
structure ToWall (μ : Curve) (H : ℂ ≃ₜ ℂ) (r R σ : ℝ) (s : Side) (y : ℝ) (p : ℝ → Sph) : Prop where
  cont : ContinuousOn p (Icc 0 1)
  start : p 0 = pt (H (door σ))
  half : ∀ u ∈ Ico (0 : ℝ) 1, p u ∈ half
  pos : 0 < y
  fin : p 1 = realPt (s.sign * y)
  ring : ∀ u ∈ Icc (0 : ℝ) 1, p u ∈ pt '' dom r R
  arc : ∀ u ∈ Icc (0 : ℝ) 1, p u ∉ μ.trace
  patch : ∀ u ∈ Icc (0 : ℝ) 1, p u ∉ firstPatch H

/-- The points of the half plane between the distances `y₀` and `y₁`, at an angle less than `ε` from the wall `s`. -/
def rim (s : Side) (ε y₀ y₁ : ℝ) : Set Sph := (fun q : ℝ × ℝ => pt (turned s q.1 (-q.2))) '' (Ioo y₀ y₁ ×ˢ Ioo 0 ε)

theorem rim_cont (s : Side) : Continuous fun q : ℝ × ℝ => pt (turned s q.1 (-q.2)) :=
  OnePoint.continuous_coe.comp ((turned_cont s).comp (by fun_prop : Continuous fun q : ℝ × ℝ => (q.1, -q.2)))

theorem rim_conn (s : Side) (ε y₀ y₁ : ℝ) : IsPreconnected (rim s ε y₀ y₁) :=
  (isPreconnected_Ioo.prod isPreconnected_Ioo).image _ (rim_cont s).continuousOn

theorem turned_im (s : Side) {ρ φ : ℝ} (hρ : 0 < ρ) (h : φ ∈ Ioo 0 Real.pi) : 0 < (turned s ρ (-φ)).im := by
  change 0 < -(ρ * Real.sin (-φ))
  rw [Real.sin_neg, mul_neg, neg_neg]
  exact mul_pos hρ (Real.sin_pos_of_pos_of_lt_pi h.1 h.2)

theorem rim_half (s : Side) {ε y₀ y₁ : ℝ} (hy : 0 ≤ y₀) (hε : ε ≤ Real.pi) : rim s ε y₀ y₁ ⊆ half := by
  rintro _ ⟨⟨ρ, φ⟩, ⟨h1, h2⟩, rfl⟩
  exact pt_half.2 (turned_im s (hy.trans_lt h1.1) ⟨h2.1, h2.2.trans_le hε⟩)

theorem turned_zero (s : Side) (y : ℝ) : turned s y (-0) = ((s.sign * y : ℝ) : ℂ) := by
  apply Complex.ext <;> simp [turned]

/-- A point of the half plane near the wall lies on the rim. -/
theorem mem_rim (s : Side) {ε y₀ y₁ : ℝ} (hε : 0 < ε) (hε' : ε ≤ Real.pi / 2) {z : ℂ} (h1 : 0 < z.im) (h2 : 0 < s.sign * z.re) (h3 : ‖z‖ ∈ Ioo y₀ y₁)
    (h4 : z.im < ‖z‖ * Real.sin ε) : pt z ∈ rim s ε y₀ y₁ := by
  have z0 : 0 < ‖z‖ := norm_pos_iff.2 fun h => by rw [h] at h1; exact lt_irrefl _ h1
  have hc : (starRingEnd ℂ) z ∈ lowq s (‖z‖ / 2) (‖z‖ + 1) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Complex.norm_conj]; linarith
    · rw [Complex.norm_conj]; linarith
    · rw [Complex.conj_im]; linarith
    · rw [Complex.conj_re]; exact h2
  obtain ⟨φ, hφ, e⟩ := lowq_turned s hc
  rw [Complex.norm_conj] at e
  have e1 : z = turned s ‖z‖ (-φ) := by
    have h5 := congrArg (starRingEnd ℂ) e
    rw [Complex.conj_conj] at h5
    refine h5.trans ?_
    apply Complex.ext <;> simp [turned]
  have e2 : z.im = ‖z‖ * Real.sin φ := by
    have h5 := congrArg Complex.im e1
    refine h5.trans ?_
    change -(‖z‖ * Real.sin (-φ)) = _
    rw [Real.sin_neg]; ring
  refine ⟨(‖z‖, φ), ⟨h3, hφ.1, ?_⟩, congrArg pt e1.symm⟩
  by_contra hn
  have h5 : Real.sin ε ≤ Real.sin φ := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hφ.2.le (not_lt.1 hn)
  rw [e2] at h4
  exact absurd h4 (not_lt.2 (mul_le_mul_of_nonneg_left h5 z0.le))

/-- A closed set which misses a wall misses a rim, with the wall. -/
theorem exists_rim (s : Side) {O : Set Sph} (hO : IsClosed O) (y₀ y₁ : ℝ) (h : ∀ y ∈ Icc y₀ y₁, realPt (s.sign * y) ∉ O) :
    ∃ ε > 0, ε ≤ Real.pi / 2 ∧ ∀ ρ ∈ Icc y₀ y₁, ∀ φ ∈ Icc 0 ε, pt (turned s ρ (-φ)) ∉ O := by
  obtain ⟨U, V, -, oV, hU, hV, hUV⟩ := generalized_tube_lemma (s := Icc y₀ y₁) isCompact_Icc (t := {(0 : ℝ)}) isCompact_singleton
    (hO.isOpen_compl.preimage (rim_cont s)) (by
      rintro ⟨y, φ⟩ ⟨hy, hφ⟩
      obtain rfl : φ = 0 := hφ
      change pt (turned s y (-0)) ∉ O
      rw [turned_zero]; exact h y hy)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 oV 0 (hV rfl)
  refine ⟨min (ε / 2) (Real.pi / 2), lt_min (by linarith) (by linarith [Real.pi_pos]), min_le_right _ _, fun ρ hρ φ hφ => ?_⟩
  refine hUV (show (ρ, φ) ∈ U ×ˢ V from ⟨hU hρ, hball ?_⟩)
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hφ.1]
  exact (hφ.2.trans (min_le_left _ _)).trans_lt (by linarith)

/-- A path of the half plane which ends at the wall enters every rim there. -/
theorem enters_rim (s : Side) {ε y₀ y₁ y : ℝ} (hε : 0 < ε) (hε' : ε ≤ Real.pi / 2) (hy0 : 0 ≤ y₀) (hy : y ∈ Ioo y₀ y₁) {p : ℝ → Sph}
    (cp : ContinuousOn p (Icc 0 1)) (hp : ∀ u ∈ Ico (0 : ℝ) 1, p u ∈ half) (h1 : p 1 = realPt (s.sign * y)) :
    ∃ u ∈ Ioo (0 : ℝ) 1, p u ∈ rim s ε y₀ y₁ := by
  have yp : 0 < y := hy0.trans_lt hy.1
  have sε : 0 < Real.sin ε := Real.sin_pos_of_pos_of_lt_pi hε (by linarith [Real.pi_pos])
  set N : Set ℂ := {z | 0 < s.sign * z.re ∧ y₀ < ‖z‖ ∧ ‖z‖ < y₁ ∧ z.im < ‖z‖ * Real.sin ε} with hN
  have oN : IsOpen N := by
    refine (isOpen_lt continuous_const (continuous_const.mul Complex.continuous_re)).inter
      ((isOpen_lt continuous_const continuous_norm).inter ((isOpen_lt continuous_norm continuous_const).inter ?_))
    exact isOpen_lt Complex.continuous_im (continuous_norm.mul continuous_const)
  have n : ‖((s.sign * y : ℝ) : ℂ)‖ = y := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos yp]
    cases s <;> simp [Side.sign]
  have hyN : ((s.sign * y : ℝ) : ℂ) ∈ N := by
    refine ⟨?_, by rw [n]; exact hy.1, by rw [n]; exact hy.2, ?_⟩
    · rw [Complex.ofReal_re, ← mul_assoc, sgn_sq, one_mul]; exact yp
    · rw [n, Complex.ofReal_im]; exact mul_pos yp sε
  have h2 : p 1 ∈ pt '' N := by rw [h1]; exact ⟨_, hyN, rfl⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1
    ((cp 1 ⟨zero_le_one, le_rfl⟩).preimage_mem_nhdsWithin ((OnePoint.isOpenEmbedding_coe.isOpenMap _ oN).mem_nhds h2))
  set u := max (1 / 2) (1 - δ / 2) with hu
  have u0 : 1 / 2 ≤ u := le_max_left _ _
  have u1 : u < 1 := max_lt (by norm_num) (by linarith)
  have u2 := le_max_right (1 / 2) (1 - δ / 2)
  obtain ⟨z, hz, e⟩ := hball (show u ∈ ball (1 : ℝ) δ ∩ Icc 0 1 from ⟨by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith, by linarith, u1.le⟩)
  have hh := hp u ⟨by linarith, u1⟩
  have e' : p u = pt z := e.symm
  refine ⟨u, ⟨by linarith, u1⟩, ?_⟩
  rw [e'] at hh ⊢
  exact mem_rim s hε hε' (pt_half.1 hh) hz.1 ⟨hz.2.1, hz.2.2.1⟩ hz.2.2.2

/-- From a connecting set which meets the rim to a point of the wall. -/
theorem to_wall (s : Side) {O : Set Sph} (hO : IsClosed O) {E : Set Sph} (hE : IsPreconnected E) (hEh : E ⊆ half) (hd : Disjoint E O) {p : Sph} (hp : p ∈ E)
    {ε y₀ y₁ : ℝ} (hε : 0 < ε) (hε' : ε ≤ Real.pi / 2) (hy0 : 0 ≤ y₀) (hrim : ∀ ρ ∈ Ioo y₀ y₁, ∀ φ ∈ Ico 0 ε, pt (turned s ρ (-φ)) ∉ O)
    (hm : (E ∩ rim s ε y₀ y₁).Nonempty) {y : ℝ} (hy : y ∈ Ioo y₀ y₁) :
    ∃ g : ℝ → Sph, ContinuousOn g (Icc 0 1) ∧ g 0 = p ∧ (∀ u ∈ Ico (0 : ℝ) 1, g u ∈ half) ∧ (∀ u ∈ Icc (0 : ℝ) 1, g u ∉ O) ∧
      g 1 = realPt (s.sign * y) := by
  obtain ⟨q, hq1, hq2⟩ := hm
  have hπ := Real.pi_pos
  have hr : rim s ε y₀ y₁ ⊆ half := rim_half s hy0 (by linarith)
  have dr : Disjoint (rim s ε y₀ y₁) O := by
    rw [disjoint_left]
    rintro _ ⟨⟨ρ, φ⟩, ⟨h1, h2⟩, rfl⟩
    exact hrim ρ h1 φ ⟨h2.1.le, h2.2⟩
  have hf : pt (turned s y (-(ε / 2))) ∈ rim s ε y₀ y₁ := ⟨(y, ε / 2), ⟨hy, by linarith, by linarith⟩, rfl⟩
  obtain ⟨g, g1, g2, g3, g4⟩ := N11_4Lrs.path_of_conn hO (hE.union q hq1 hq2 (rim_conn s ε y₀ y₁)) (union_subset hEh hr) (hd.union_left dr)
    (Or.inl hp) (Or.inr hf)
  let h : ℝ → Sph := fun u => pt (turned s y (-(ε / 2 * (1 - u))))
  have ch : ContinuousOn h (Icc 0 1) := ((rim_cont s).comp (by fun_prop : Continuous fun u : ℝ => (y, ε / 2 * (1 - u)))).continuousOn
  have e0 : g 1 = h 0 := by rw [g3]; simp only [h]; rw [sub_zero, mul_one]
  refine ⟨glue g h, glue_cont g1 ch e0, ?_, ?_, ?_, ?_⟩
  · rw [glue_left (by norm_num), mul_zero, g2]
  · intro u hu
    rcases le_total u (1 / 2) with h3 | h3
    · rw [glue_left h3]; exact (g4 _ ⟨by linarith [hu.1], by linarith⟩).1
    · rw [glue_right e0 h3]
      refine pt_half.2 (turned_im s (hy0.trans_lt hy.1) ⟨mul_pos (by linarith) (by linarith [hu.2]), ?_⟩)
      nlinarith [hu.2]
  · intro u hu
    rcases le_total u (1 / 2) with h3 | h3
    · rw [glue_left h3]; exact (g4 _ ⟨by linarith [hu.1], by linarith⟩).2
    · rw [glue_right e0 h3]
      exact hrim y hy _ ⟨mul_nonneg (by linarith) (by linarith [hu.2]), by nlinarith [hu.2]⟩
  · rw [glue_right e0 (by norm_num)]
    have e1 : h (2 * 1 - 1) = pt (turned s y (-0)) := by simp only [h]; norm_num
    rw [e1, turned_zero]; rfl

namespace Across
variable {μ : Curve} {H : ℂ ≃ₜ ℂ} {θ : ℝ → ℝ} {r r' R' R a b : ℝ} (A : Across μ H θ r r' R' R a b)
include A

/-- The first point of the wall on a way below it. -/
theorem first_wall (s : Side) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {ρ : ℝ} (hρ : ρ ∈ Ioo r' R') {E : Set Sph} (kE : IsPreconnected E) (pE : pt (under s ρ) ∈ E)
    (fE : pt (H (door σ)) ∈ E) (dE : Disjoint E ((frame r R ∪ μ.trace) ∪ firstPatch H)) : ∃ x ∈ Ioo r R, ∃ p, ToWall μ H r R σ s x p := by
  have cO : IsClosed ((frame r R ∪ μ.trace) ∪ firstPatch H) :=
    ((frame_closed r R).union (N19_2.isCompact_trace μ).isClosed).union (firstPatch_closed H)
  set O := (frame r R ∪ μ.trace) ∪ firstPatch H with hO
  have hρ' : ρ ∈ Ioo r R := ⟨A.r1.trans hρ.1, hρ.2.trans A.R1⟩
  obtain ⟨g, cg, g0, g1, gU⟩ := path_off (U := pt ⁻¹' Oᶜ) (cO.isOpen_compl.preimage OnePoint.continuous_coe) kE (fun q hq => by
    obtain ⟨z, -, rfl⟩ := in_dom dE hq
    exact ⟨z, disjoint_left.1 dE hq, rfl⟩) fE pE
  have gd : ∀ u ∈ Icc (0 : ℝ) 1, g u ∈ dom r R := fun u hu => by
    by_contra hn
    exact gU u hu (Or.inl (Or.inl (mem_frame.2 hn)))
  have cg' : ContinuousOn (fun u => pt (g u)) (Icc 0 1) := OnePoint.continuous_coe.comp_continuousOn cg
  have ci : ContinuousOn (fun u => (g u).im) (Icc 0 1) := Complex.continuous_im.comp_continuousOn cg
  set S : Set ℝ := Icc 0 1 ∩ (fun u => (g u).im) ⁻¹' Iic 0 with hS
  have cS : IsClosed S := ci.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have nS : (1 : ℝ) ∈ S := ⟨⟨zero_le_one, le_rfl⟩, by
    change (g 1).im ≤ 0; rw [g1]; exact (under_lowq s A.r0 hρ').2.2.1.le⟩
  have bS : BddBelow S := ⟨0, fun u hu => hu.1.1⟩
  set u₀ := sInf S with hu₀
  have u₀S : u₀ ∈ S := cS.csInf_mem ⟨1, nS⟩ bS
  have early : ∀ u ∈ Ico 0 u₀, 0 < (g u).im := fun u hu => by
    by_contra hn
    exact absurd (csInf_le bS (show u ∈ S from ⟨⟨hu.1, hu.2.le.trans u₀S.1.2⟩, not_lt.1 hn⟩)) (not_le.2 hu.2)
  have u₀0 : 0 < u₀ := by
    refine lt_of_le_of_ne u₀S.1.1 fun h => ?_
    have h1 : (g u₀).im ≤ 0 := u₀S.2
    rw [← h, g0] at h1
    exact absurd (A.chart.im _ (door_ball hσ)) (not_lt.2 h1)
  have im0 : (g u₀).im = 0 := by
    refine le_antisymm u₀S.2 ?_
    have h1 : Tendsto (fun u => (g u).im) (𝓝[<] u₀) (𝓝 (g u₀).im) := by
      refine (ci u₀ u₀S.1).tendsto.mono_left ?_
      rw [← nhdsWithin_Ioo_eq_nhdsLT u₀0]
      exact nhdsWithin_mono _ fun u hu => ⟨hu.1.le, hu.2.le.trans u₀S.1.2⟩
    refine ge_of_tendsto h1 ?_
    rw [← nhdsWithin_Ioo_eq_nhdsLT u₀0]
    exact eventually_nhdsWithin_of_forall fun u hu => (early u ⟨hu.1.le, hu.2⟩).le
  have hd := gd u₀ u₀S.1
  have re0 : (g u₀).re ≠ 0 := by
    rcases hd.2.2 with h | h
    · exact absurd im0 h.ne'
    · exact h
  obtain ⟨t, x, hx, e⟩ : ∃ t : Side, ∃ x : ℝ, 0 < x ∧ g u₀ = ((t.sign * x : ℝ) : ℂ) := by
    rcases lt_or_gt_of_ne re0 with h | h
    · exact ⟨.left, -(g u₀).re, by linarith, Complex.ext (by simp [Side.sign]) (by simp [im0])⟩
    · exact ⟨.right, (g u₀).re, h, Complex.ext (by simp [Side.sign]) (by simp [im0])⟩
  have n : ‖g u₀‖ = x := by
    rw [e, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hx]
    cases t <;> simp [Side.sign]
  have hxR : x ∈ Ioo r R := ⟨n ▸ hd.1, n ▸ hd.2.1⟩
  have ts : t = s := by
    by_contra hne
    obtain rfl : t = s.opp := by cases s <;> cases t <;> first | rfl | exact absurd rfl hne
    have sub : Icc u₀ 1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc u₀0.le le_rfl
    set P : Set Sph := (fun u => pt (g u)) '' Icc u₀ 1 with hP
    set Q : Set Sph := insert (pt (g u₀)) (pt '' lowq s.opp r R) with hQ
    have kP : IsPreconnected P := isPreconnected_Icc.image _ (cg'.mono sub)
    have kQ : IsPreconnected Q := by
      refine ((lowq_conn s.opp A.r0).image _ OnePoint.continuous_coe.continuousOn).subset_closure (subset_insert _ _) (insert_subset ?_ subset_closure)
      rw [e]
      exact image_closure_subset_closure_image OnePoint.continuous_coe ⟨_, wall_closure s.opp A.r0 hxR, rfl⟩
    have m1 : pt (g u₀) ∈ P := ⟨u₀, ⟨le_rfl, u₀S.1.2⟩, rfl⟩
    have m2 : pt (under s ρ) ∈ P := ⟨1, ⟨u₀S.1.2, le_rfl⟩, congrArg pt g1⟩
    refine A.apart hρ' s (kP.union _ m1 (mem_insert _ _) kQ) (union_subset ?_ (insert_subset ⟨_, hd, rfl⟩ (image_mono (lowq_dom _ _ _)))) ?_
      (Or.inl m2) (Or.inr (mem_insert_of_mem _ ⟨_, under_lowq _ A.r0 hρ', rfl⟩))
    · rintro _ ⟨u, hu, rfl⟩; exact ⟨_, gd u (sub hu), rfl⟩
    · refine Disjoint.union_left ?_ (disjoint_left.2 ?_)
      · rw [disjoint_left]
        rintro _ ⟨u, hu, rfl⟩ h
        exact gU u (sub hu) (Or.inl (Or.inr h))
      · rintro q (rfl | ⟨z, hz, rfl⟩) h
        · exact gU u₀ u₀S.1 (Or.inl (Or.inr h))
        · exact A.below_off hz h
  subst ts
  have maps : MapsTo (fun u : ℝ => u₀ * u) (Icc 0 1) (Icc 0 1) := fun u hu =>
    ⟨mul_nonneg u₀0.le hu.1, (mul_le_of_le_one_right u₀0.le hu.2).trans u₀S.1.2⟩
  refine ⟨x, hxR, fun u => pt (g (u₀ * u)), cg'.comp (by fun_prop) maps, by simp only [mul_zero, g0], fun u hu => ?_, hx, ?_, fun u hu => ⟨_, gd _ (maps hu), rfl⟩,
    fun u hu h => gU _ (maps hu) (Or.inl (Or.inr h)), fun u hu h => gU _ (maps hu) (Or.inr h)⟩
  · exact pt_half.2 (early _ ⟨mul_nonneg u₀0.le hu.1, mul_lt_of_lt_one_right u₀0 hu.2⟩)
  · simp only [mul_one, e]; rfl

/-- **The ways from the box to the two walls.**  One sign `τ` tells which face belongs to which wall. -/
theorem exits : ∃ τ : ℝ, (τ = 1 ∨ τ = -1) ∧ ∀ s : Side, (∃ x ∈ Ioo r R, ∃ p, ToWall μ H r R (τ * s.sign) s x p) ∧
    (Disjoint μ.trace s.physicalRay → ∀ y ∈ Ioo r R, ∃ p, ToWall μ H r R (τ * s.sign) s y p) := by
  obtain ⟨ρ, hρ⟩ := exists_between A.rR
  obtain ⟨τ, hτ, h⟩ := A.sided hρ
  have hσ : ∀ s : Side, τ * s.sign = 1 ∨ τ * s.sign = -1 := fun s => by
    rcases hτ with rfl | rfl <;> cases s <;> simp [Side.sign]
  refine ⟨τ, hτ, fun s => ?_⟩
  obtain ⟨E, kE, pE, fE, dE⟩ := h s
  obtain ⟨x, hx, p, P⟩ := A.first_wall s (hσ s) hρ kE pE fE dE
  refine ⟨⟨x, hx, p, P⟩, fun free y hy => ?_⟩
  -- a rim around the part of the wall between `x` and `y`
  obtain ⟨y₀, h1, h2⟩ := exists_between (lt_min hx.1 hy.1)
  obtain ⟨y₁, h3, h4⟩ := exists_between (max_lt hx.2 hy.2)
  have cO : IsClosed ((frame r R ∪ μ.trace) ∪ firstPatch H) :=
    ((frame_closed r R).union (N19_2.isCompact_trace μ).isClosed).union (firstPatch_closed H)
  have y00 : 0 < y₀ := A.r0.trans h1
  obtain ⟨ε, hε, hε', hrim⟩ := exists_rim s cO y₀ y₁ (by
    rintro z hz ((h | h) | ⟨w, hw, e⟩)
    · have z0 : 0 < z := y00.trans_le hz.1
      refine mem_frame.1 h ⟨?_, ?_, Or.inr ?_⟩
      · rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos z0]
        have : |s.sign| = 1 := by cases s <;> simp [Side.sign]
        rw [this, one_mul]; exact h1.trans_le hz.1
      · rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos z0]
        have : |s.sign| = 1 := by cases s <;> simp [Side.sign]
        rw [this, one_mul]; exact hz.2.trans_lt h4
      · rw [Complex.ofReal_re]
        exact mul_ne_zero (by cases s <;> simp [Side.sign]) z0.ne'
    · refine disjoint_left.1 free h ⟨s.sign * z, ?_, rfl⟩
      change 0 < s.sign * (s.sign * z)
      rw [← mul_assoc, sgn_sq, one_mul]; exact y00.trans_le hz.1
    · have h5 := A.chart.im w (rect_ball hw)
      have h6 : H w = ((s.sign * z : ℝ) : ℂ) := OnePoint.coe_injective e
      rw [h6, Complex.ofReal_im] at h5
      exact lt_irrefl _ h5)
  obtain ⟨u, hu, hur⟩ := enters_rim s (y₀ := y₀) (y₁ := y₁) hε hε' y00.le ⟨h2.trans_le (min_le_left _ _), (le_max_left _ _).trans_lt h3⟩ P.cont P.half P.fin
  have sub : Icc 0 u ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc le_rfl hu.2.le
  obtain ⟨g, g1, g2, g3, g4, g5⟩ := to_wall s cO (E := p '' Icc 0 u) (isPreconnected_Icc.image _ (P.cont.mono sub))
    (by rintro _ ⟨v, hv, rfl⟩; exact P.half v ⟨hv.1, hv.2.trans_lt hu.2⟩)
    (by
      rw [disjoint_left]
      rintro _ ⟨v, hv, rfl⟩ ((h | h) | h)
      exacts [h (P.ring v (sub hv)), P.arc v (sub hv) h, P.patch v (sub hv) h])
    ⟨0, ⟨le_rfl, hu.1.le⟩, rfl⟩ hε hε' y00.le (fun ρ hρ φ hφ => hrim ρ (Ioo_subset_Icc_self hρ) φ (Ico_subset_Icc_self hφ)) ⟨_, ⟨u, ⟨hu.1.le, le_rfl⟩, rfl⟩, hur⟩
    (y := y) ⟨h2.trans_le (min_le_right _ _), (le_max_right _ _).trans_lt h3⟩
  exact ⟨g, g1, g2.trans P.start, g3, A.r0.trans hy.1, g5, fun v hv => not_not.1 fun h => g4 v hv (Or.inl (Or.inl h)),
    fun v hv h => g4 v hv (Or.inl (Or.inr h)), fun v hv h => g4 v hv (Or.inr h)⟩

end Across
end IGBlueprint.Lib.N11_4Lrw
