import IGBlueprint.Lib.N11_4AcoDefs
import IGBlueprint.Lib.N11_4AcoWnd
import IGBlueprint.Lib.N11_4RtwShp

/-!
# Node 11.4, `AccessOrder`: the region between two chords

For `IsBetween c U`: `U` is the inside of the Jordan curve of the two chords (`Bet.closure_sub`), its complement stays connected without a point of the curve
(`Bet.punct`), and the loop of the chords turns `-1` times about the points of `U` and `0` times about the other points of the half plane (`Bet.turn`).
`same_side`: two such regions whose chords match in the open set `Z` agree near each point of the chords in `Z`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology

namespace IGBlueprint.Lib.N11_4Aco

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4
open InteractingSLE.Orientation

/-! ### The disc -/

theorem mz_zero : mz (pt 0) = -Complex.I := by
  rw [mz_pt (ne_neg_I (by simp)), zero_add, Complex.inv_I]

theorem mz_real_re (x : ℝ) : (mz (realPt x)).re = x / (x ^ 2 + 1) := by
  show (mz (pt (x : ℂ))).re = _
  rw [mz_pt (ne_neg_I (by simp)), Complex.inv_re, Complex.normSq_apply]
  simp; ring

theorem mz_real_norm (x : ℝ) : ‖mz (realPt x) - mc‖ = 1 / 2 := by
  show ‖mz (pt (x : ℂ)) - mc‖ = _
  have h0 : (x : ℂ) ≠ -Complex.I := ne_neg_I (by simp)
  rw [mz_pt h0, norm_sq_mc h0]
  have h1 : ‖(x : ℂ) - Complex.I‖ = ‖(x : ℂ) + Complex.I‖ := by
    rw [Complex.norm_def, Complex.norm_def]; congr 1; simp [Complex.normSq_apply]
  rw [h1]
  have := norm_pos_iff.2 (add_I_ne h0)
  field_simp

theorem mz_half {p : Sph} (hp : p ∈ half) : ‖mz p - mc‖ < 1 / 2 := by
  obtain ⟨z, hz, rfl⟩ := hp
  have hz' : 0 < z.im := hz
  have h0 := ne_neg_I hz'.le
  have h1 := norm_pos_iff.2 (add_I_ne h0)
  rw [mz_pt h0, norm_sq_mc h0, div_lt_div_iff₀ (by positivity) (by norm_num)]
  have : ‖z - Complex.I‖ < ‖z + Complex.I‖ := by
    rw [Complex.norm_def, Complex.norm_def]
    refine Real.sqrt_lt_sqrt (Complex.normSq_nonneg _) ?_
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.I_re, Complex.I_im]
    nlinarith
  linarith

/-- The way back from the disc. -/
def bk (b : ℂ) : Sph := N4_5E.Θ (pt b)

theorem bk_cont : Continuous bk := N4_5E.Θ.continuous.comp OnePoint.continuous_coe

theorem bk_mz {p : Sph} (hp : p ∈ closure half) : bk (mz p) = p := Θ_mz hp

theorem mz_bk (b : ℂ) : mz (bk b) = b := by
  show value (N4_5E.Θ.symm (N4_5E.Θ (pt b))) = b
  rw [Homeomorph.symm_apply_apply]; rfl

theorem bk_half {b : ℂ} (hb : ‖b - mc‖ < 1 / 2) : bk b ∈ half := by
  have hv0 : b ≠ 0 := by rintro rfl; simp [mc] at hb
  refine ⟨b⁻¹ - Complex.I, ?_, (N4_5E.Θ_pt hv0).symm⟩
  set z := b⁻¹ - Complex.I with hz
  have hvz : b = (z + Complex.I)⁻¹ := by rw [hz, sub_add_cancel, inv_inv]
  have hz0 : z ≠ -Complex.I := by
    intro h
    rw [h, neg_add_cancel, inv_zero] at hvz
    exact hv0 hvz
  rw [hvz, norm_sq_mc hz0] at hb
  have hpos : 0 < ‖z + Complex.I‖ := norm_pos_iff.2 (add_I_ne hz0)
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)] at hb
  by_contra hcon
  have hle : z.im ≤ 0 := not_lt.1 hcon
  have : ‖z + Complex.I‖ ≤ ‖z - Complex.I‖ := by
    rw [Complex.norm_def, Complex.norm_def]
    apply Real.sqrt_le_sqrt
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.I_re, Complex.I_im]
    nlinarith
  linarith

/-! ### The Jordan curve -/

/-- The two chords. -/
def cur (c : Side → Curve) : Set Sph := ⋃ s, (c s).trace

theorem isOpen_half' : IsOpen half := OnePoint.isOpenEmbedding_coe.isOpenMap _ N1_1.isOpen_H

section
variable {c : Side → Curve} {U : Set Sph}

theorem Bet.chd (h : N11_4.IsBetween c U) (s : Side) : Chd (c s) := ⟨h.chord s, h.simple s⟩

theorem cur_eq (c : Side → Curve) : cur c = (c .left).trace ∪ (c .right).trace := by
  ext q
  constructor
  · intro h
    obtain ⟨s, hs⟩ := mem_iUnion.1 h
    cases s
    exacts [Or.inl hs, Or.inr hs]
  · rintro (h | h)
    exacts [mem_iUnion.2 ⟨.left, h⟩, mem_iUnion.2 ⟨.right, h⟩]

theorem Bet.cl (h : N11_4.IsBetween c U) : cur c ⊆ closure half := iUnion_subset fun s => (h.chord s).2.2

theorem cur_closed (c : Side → Curve) : IsClosed (cur c) := isClosed_iUnion_of_finite fun _ => (N4_1.isCompact_trace _).isClosed

theorem ray_re {s : Side} {q : Sph} (h : q ∈ closure s.physicalRay) (h0 : q ≠ pt 0) (h1 : q ≠ pole) : q ∈ s.physicalRay := by
  have hcl : q ∈ closure half := closure_minimal (fun p hp => (ray_in_bdry s hp).1) isClosed_closure h
  have hb : q ∈ closure half \ half := closure_minimal (ray_in_bdry s) (isClosed_closure.sdiff isOpen_half') h
  rcases N11_4F.boundary_cases hb.1 hb.2 with e | e | ⟨t, y, hy, rfl⟩
  · exact absurd e h0
  · exact absurd e h1
  · refine ⟨y, ?_, rfl⟩
    have hy0 : y ≠ 0 := fun e => by rw [e] at hy; simp [Side.ray] at hy
    have k : (mz (realPt y)) ∈ closure (mz '' s.physicalRay) :=
      ContinuousWithinAt.mem_closure_image ((mz_cont _ hcl).mono fun p hp => (ray_in_bdry s hp).1) h
    have k2 : 0 ≤ s.sign * (mz (realPt y)).re := by
      refine closure_minimal (t := {b : ℂ | 0 ≤ s.sign * b.re}) ?_ (isClosed_le continuous_const (by fun_prop)) k
      rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      show 0 ≤ s.sign * _
      rw [mz_real_re, ← mul_div_assoc]
      have : 0 < s.sign * x := hx
      positivity
    rw [mz_real_re, ← mul_div_assoc] at k2
    have h3 : 0 < y ^ 2 + 1 := by positivity
    have h4 : 0 ≤ s.sign * y := by
      by_contra hc
      exact absurd k2 (not_le.2 (div_neg_of_neg_of_pos (not_le.1 hc) h3))
    exact h4.lt_of_ne fun e => by
      rcases mul_eq_zero.1 e.symm with e1 | e1
      · cases s <;> norm_num [Side.sign] at e1
      · exact hy0 e1

/-- The chords meet only at their ends. -/
theorem Bet.meet (h : N11_4.IsBetween c U) {q : Sph} (hl : q ∈ (c .left).trace) (hr : q ∈ (c .right).trace) : q = pt 0 ∨ q = pole := by
  by_contra hn
  rw [not_or] at hn
  have h1 : q ∉ half := fun hh => (h.apart.subset ⟨⟨hl, hr⟩, hh⟩ : q ∈ (∅ : Set Sph))
  obtain ⟨x, hx, e⟩ := ray_re (h.wall .left ⟨hl, h1⟩) hn.1 hn.2
  obtain ⟨y, hy, e'⟩ := ray_re (h.wall .right ⟨hr, h1⟩) hn.1 hn.2
  have e2 : x = y := Complex.ofReal_injective (OnePoint.coe_injective (e.trans e'.symm))
  have h2 : 0 < Side.left.sign * x := hx
  have h3 : 0 < Side.right.sign * y := hy
  rw [← e2] at h3
  norm_num [Side.sign] at h2 h3
  linarith

theorem Bet.jordan (h : N11_4.IsBetween c U) : LQGMetric.JordanMap.IsJordanCurve (mz '' cur c) := by
  rw [cur_eq]
  refine jordan_of (Bet.chd h .left) (Bet.chd h .right) (disjoint_left.2 fun q h1 h2 => ?_)
  rw [(Bet.chd h _).open_eq] at h1 h2
  exact h1.2 ((Bet.meet h h1.1 h2.1).elim Or.inr Or.inl)

theorem Bet.open (h : N11_4.IsBetween c U) : IsOpen U := by
  obtain ⟨z, -, e⟩ := h.comp
  exact e ▸ (isOpen_half'.sdiff (cur_closed c)).connectedComponentIn

theorem Bet.sub (h : N11_4.IsBetween c U) : U ⊆ half \ cur c := by
  obtain ⟨z, -, e⟩ := h.comp
  exact e ▸ connectedComponentIn_subset _ _

theorem Bet.max (h : N11_4.IsBetween c U) {S : Set Sph} (hS : IsPreconnected S) (hSs : S ⊆ half \ cur c) {u : Sph} (hu : u ∈ S) (huU : u ∈ U) : S ⊆ U := by
  obtain ⟨z, -, e⟩ := h.comp
  rw [e] at huU ⊢
  rw [connectedComponentIn_eq huU]
  exact hS.subset_connectedComponentIn hu hSs

theorem Bet.nonempty (h : N11_4.IsBetween c U) : U.Nonempty := by
  obtain ⟨z, hz, e⟩ := h.comp
  exact ⟨z, e ▸ mem_connectedComponentIn hz⟩

/-! ### Parametrizations -/

/-- Parametrizations of the two chords, from `0` to the pole. -/
structure Par (c : Side → Curve) (f : Side → ℝ → Sph) : Prop where
  cont : ∀ s, ContinuousOn (f s) (Icc 0 1)
  zero : ∀ s, f s 0 = pt 0
  one : ∀ s, f s 1 = pole
  img : ∀ s, f s '' Icc 0 1 = (c s).trace

theorem Bet.par (h : N11_4.IsBetween c U) : Par c fun s => (c s).run :=
  ⟨fun _ => (N17_2Window.continuous_run _).continuousOn, fun s => (h.chord s).1, fun s => (h.chord s).2.1, fun _ => rfl⟩

/-- The loop of the two chords in the disc. -/
def lop (f : Side → ℝ → Sph) : ℝ → ℂ := lp (fun t => mz (f .left t)) fun t => mz (f .right t)

variable {f : Side → ℝ → Sph}

theorem Par.arc (P : Par c f) (hc : cur c ⊆ closure half) (s : Side) : ContinuousOn (fun t => mz (f s t)) (Icc 0 1) ∧ mz (f s 0) = -Complex.I ∧
    mz (f s 1) = 0 ∧ (fun t => mz (f s t)) '' Icc 0 1 = mz '' (c s).trace ∧ mz '' (c s).trace ⊆ closedBall mc (1 / 2) := by
  have h1 : (c s).trace ⊆ closure half := (subset_iUnion (fun s => (c s).trace) s).trans hc
  refine ⟨mz_cont.comp (P.cont s) fun t ht => h1 (P.img s ▸ mem_image_of_mem _ ht), by rw [P.zero, mz_zero], by rw [P.one, mz_pole], ?_, ?_⟩
  · rw [← P.img s, image_image]
  · rintro _ ⟨p, hp, rfl⟩; exact mz_mem_closedBall (h1 hp)

theorem Par.loop (P : Par c f) (hc : cur c ⊆ closure half) : ContinuousOn (lop f) (Icc 0 1) ∧ lop f 0 = lop f 1 ∧ lop f '' Icc 0 1 ⊆ mz '' cur c := by
  obtain ⟨a1, a2, a3, a4, -⟩ := P.arc hc .left
  obtain ⟨b1, b2, b3, b4, -⟩ := P.arc hc .right
  have e : mz (f .left 1) = mz (f .right 1) := a3.trans b3.symm
  refine ⟨lp_cont a1 b1 e, by rw [lop, lp_zero, lp_one e, a2, b2], ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  rw [cur_eq, image_union, ← a4, ← b4]
  exact lp_mem e ht

theorem mz_off {A B : Set Sph} (hA : A ⊆ closure half) (hB : B ⊆ closure half) (h : Disjoint A B) : Disjoint (mz '' A) (mz '' B) := by
  rw [disjoint_left]
  rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, e⟩
  exact disjoint_left.1 h hp (mz_injOn (hB hq) (hA hp) e ▸ hq)

theorem Bet.turn_in (h : N11_4.IsBetween c U) (P : Par c f) {u : Sph} (hu : u ∈ U) : windNum (lop f) (mz u) = -1 := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := P.arc (Bet.cl h) .left
  obtain ⟨b1, b2, b3, b4, b5⟩ := P.arc (Bet.cl h) .right
  have key : ∀ s t : Side, s ≠ t → ∃ S : Set ℂ, IsPreconnected S ∧ S ⊆ closedBall mc (1 / 2) ∧ Disjoint S (mz '' (c s).trace) ∧ mz u ∈ S ∧
      ∃ q ∈ S, ‖q - mc‖ = 1 / 2 ∧ 0 < t.sign * q.re := fun s t hst => by
    obtain ⟨q, ⟨x, hx, rfl⟩, γ, hγ⟩ := h.sides u hu s t hst
    have h1 : range γ ⊆ closure half := by rintro _ ⟨r, rfl⟩; exact (hγ r).1
    refine ⟨mz '' range γ, (isPreconnected_range γ.continuous).image _ (mz_cont.mono h1), ?_, mz_off h1 (h.chord s).2.2 ?_, ⟨u, ⟨0, γ.source⟩, rfl⟩,
      mz (realPt x), ⟨_, ⟨1, γ.target⟩, rfl⟩, mz_real_norm x, ?_⟩
    · rintro _ ⟨p, hp, rfl⟩; exact mz_mem_closedBall (h1 hp)
    · rw [disjoint_left]; rintro _ ⟨r, rfl⟩; exact (hγ r).2
    · rw [mz_real_re, ← mul_div_assoc]
      have : 0 < t.sign * x := hx
      positivity
  obtain ⟨S, s1, s2, s3, s4, q, s5, s6, s7⟩ := key .left .right (by decide)
  obtain ⟨T, t1, t2, t3, t4, r, t5, t6, t7⟩ := key .right .left (by decide)
  norm_num [Side.sign] at s7 t7
  exact wind_in a1 b1 a2 a3 b2 b3 (a4 ▸ a5) (b4 ▸ b5) s1 t1 s2 t2 (a4 ▸ s3) (b4 ▸ t3) s4 t4 s5 t5 s6 t6 s7 t7 (mz_half (Bet.sub h hu).1)

/-- The two sides of the curve, on the sphere. -/
theorem Bet.sidesJ (h : N11_4.IsBetween c U) : ∃ B X : Set ℂ, IsPreconnected X ∧ ¬ IsBounded X ∧ Disjoint X (mz '' cur c) ∧ Disjoint B X ∧ (mz '' cur c)ᶜ = B ∪ X ∧
    mz '' cur c ⊆ closure X ∧ (∀ u ∈ U, mz u ∈ B) ∧ (∀ b ∈ B, bk b ∈ U) ∧ closure B ⊆ B ∪ mz '' cur c := by
  obtain ⟨x₁, hx₁, x₀, hx₀, hb, hu, hd, hun, hf1, hf0⟩ := InteractingSLE.Foundations.Jordan.jordan_curve_components_complex (Bet.jordan h)
  set Γ := mz '' cur c with hΓ
  set B := connectedComponentIn Γᶜ x₁ with hB
  set X := connectedComponentIn Γᶜ x₀ with hX
  have hXΓ : X ⊆ Γᶜ := connectedComponentIn_subset _ _
  have hBΓ : B ⊆ Γᶜ := connectedComponentIn_subset _ _
  have P := Bet.par h
  obtain ⟨l1, l2, l3⟩ := P.loop (Bet.cl h)
  have hUB : ∀ u ∈ U, mz u ∈ B := fun u hu' => by
    have h1 : mz u ∈ Γᶜ := fun ⟨p, hp, e⟩ => (Bet.sub h hu').2 (mz_injOn (Bet.cl h hp) (subset_closure (Bet.sub h hu').1) e ▸ hp)
    rw [hun] at h1
    refine h1.resolve_right fun h2 => ?_
    have h3 := windNum_eq_zero_of_isPreconnected l1 l2 isPreconnected_connectedComponentIn hu (disjoint_left.2 fun v hv hv' => hXΓ hv (l3 hv')) h2
    rw [Bet.turn_in h P hu'] at h3
    omega
  have hΓc : IsClosed Γ := ((cur_closed c).isCompact.image_of_continuousOn (mz_cont.mono (Bet.cl h))).isClosed
  have hBo : IsOpen B := hΓc.isOpen_compl.connectedComponentIn
  have hΓb : Γ ⊆ closedBall mc (1 / 2) := by rintro _ ⟨p, hp, rfl⟩; exact mz_mem_closedBall (Bet.cl h hp)
  have hout : outer ⊆ Γᶜ := fun v hv h => by
    have := hΓb h
    rw [mem_closedBall, dist_eq_norm] at this
    exact absurd hv (not_lt.2 this)
  have hBb : B ⊆ ball mc (1 / 2) := by
    have h1 : B ⊆ closedBall mc (1 / 2) := by
      intro v hv
      by_contra hcon
      rw [mem_closedBall, dist_eq_norm, not_le] at hcon
      have h2 : outer ⊆ connectedComponentIn Γᶜ v := outer_preconnected.subset_connectedComponentIn hcon hout
      rw [← connectedComponentIn_eq hv] at h2
      exact outer_unbounded (hb.subset h2)
    have := interior_maximal h1 hBo
    rwa [interior_closedBall _ (by norm_num : (1 / 2 : ℝ) ≠ 0)] at this
  have hBU : ∀ b ∈ B, bk b ∈ U := fun b hb' => by
    obtain ⟨u, hu'⟩ := Bet.nonempty h
    refine Bet.max h (S := bk '' B) (isPreconnected_connectedComponentIn.image _ bk_cont.continuousOn) ?_ (u := u)
      ⟨mz u, hUB u hu', bk_mz (subset_closure (Bet.sub h hu').1)⟩ hu' ⟨b, hb', rfl⟩
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨bk_half (by simpa [dist_eq_norm] using hBb hv), fun hc => hBΓ hv ⟨_, hc, mz_bk v⟩⟩
  refine ⟨B, X, isPreconnected_connectedComponentIn, hu, disjoint_left.2 fun v hv hv' => hXΓ hv hv', hd, hun, ?_, hUB, hBU, ?_⟩
  · rw [← hf0]; exact frontier_subset_closure
  · rw [closure_eq_self_union_frontier, hf1]

theorem Bet.turn_out (h : N11_4.IsBetween c U) (P : Par c f) {v : Sph} (hv : v ∈ half) (hvc : v ∉ cur c) (hvU : v ∉ U) : windNum (lop f) (mz v) = 0 := by
  obtain ⟨B, X, h1, h2, h3, h4, h5, h6, h7, h8, -⟩ := Bet.sidesJ h
  obtain ⟨l1, l2, l3⟩ := P.loop (Bet.cl h)
  have m : mz v ∈ (mz '' cur c)ᶜ := fun ⟨p, hp, e⟩ => hvc (mz_injOn (Bet.cl h hp) (subset_closure hv) e ▸ hp)
  rw [h5] at m
  have m' := m.resolve_left fun k => hvU (bk_mz (subset_closure hv) ▸ h8 _ k)
  exact windNum_eq_zero_of_isPreconnected l1 l2 h1 h2 (h3.mono_right l3) m'

theorem Bet.closure_sub (h : N11_4.IsBetween c U) : closure U ⊆ U ∪ cur c := by
  obtain ⟨B, X, -, -, -, -, -, -, h7, h8, h9⟩ := Bet.sidesJ h
  intro q hq
  have hs : U ⊆ closure half := fun p hp => subset_closure (Bet.sub h hp).1
  have hcl : q ∈ closure half := closure_minimal hs isClosed_closure hq
  have h1 : mz q ∈ closure B := closure_mono (image_subset_iff.2 h7) (((mz_cont q hcl).mono hs).mem_closure_image hq)
  rcases h9 h1 with h2 | ⟨p, hp, e⟩
  · exact Or.inl (bk_mz hcl ▸ h8 _ h2)
  · exact Or.inr (mz_injOn (Bet.cl h hp) hcl e ▸ hp)

/-- **The complement of the region is connected, also without a point of the curve.** -/
theorem Bet.punct (h : N11_4.IsBetween c U) {p : Sph} (hp : p ∈ cur c) : IsPreconnected (Uᶜ \ {p}) := by
  obtain ⟨B, X, h1, h2, h3, h4, h5, h6, h7, h8, -⟩ := Bet.sidesJ h
  refine (h1.image bk bk_cont.continuousOn).subset_closure ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    refine ⟨fun hU => disjoint_left.1 h4 (mz_bk x ▸ h7 _ hU) hx, fun e => disjoint_left.1 h3 hx ⟨p, hp, ?_⟩⟩
    rw [← mem_singleton_iff.1 e, mz_bk]
  · rintro y ⟨hy, -⟩
    by_cases hc : y ∈ cur c
    · rw [← bk_mz (Bet.cl h hc)]
      exact image_closure_subset_closure_image bk_cont ⟨_, h6 ⟨y, hc, rfl⟩, rfl⟩
    · have ey : y = N4_5E.Θ (MH y) := (N4_5E.Θ.apply_symm_apply y).symm
      have key : MH y ∈ closure (pt '' X) := by
        generalize hq : MH y = q
        induction q using OnePoint.rec with
        | infty =>
          rw [mem_closure_iff_nhds]
          intro O hO
          obtain ⟨K, hK, hKO⟩ := (OnePoint.hasBasis_nhds_infty (X := ℂ)).mem_iff.1 hO
          obtain ⟨x, hx, hxK⟩ : ∃ x ∈ X, x ∉ K := by
            by_contra hcon
            exact h2 (hK.2.isBounded.subset fun x hx => by by_contra hxK; exact hcon ⟨x, hx, hxK⟩)
          exact ⟨pt x, hKO (Or.inl ⟨x, hxK, rfl⟩), ⟨x, hx, rfl⟩⟩
        | coe x =>
          have ex : bk x = y := by rw [ey, hq]; rfl
          have m : x ∈ (mz '' cur c)ᶜ := fun ⟨p, hp, e⟩ => hc (by rw [← ex, ← e, bk_mz (Bet.cl h hp)]; exact hp)
          rw [h5] at m
          exact subset_closure ⟨x, m.resolve_left fun k => hy (ex ▸ h8 _ k), rfl⟩
      rw [ey]
      have := image_closure_subset_closure_image N4_5E.Θ.continuous (mem_image_of_mem _ key)
      rwa [image_image] at this

end

/-! ### Two regions with matching chords -/

/-- **The two regions agree near a common point of the chords.** -/
theorem same_side {c d : Side → Curve} {U V : Set Sph} (h : N11_4.IsBetween c U) (h' : N11_4.IsBetween d V) {Z : Region} (hZ : IsOpen Z)
    (hm : ∀ s, OrderedMatch Z (c s) (d s)) {p : Sph} (hp : p ∈ cur c) (hpZ : p ∈ Z) : ∀ᶠ v in 𝓝[half] p, v ∈ U ↔ v ∈ V := by
  choose u hu using hm
  have P := Bet.par h
  -- the chords `d` with the times of `c`
  let f' : Side → ℝ → Sph := fun s t => (d s).rep (u s (projIcc 0 1 zero_le_one t))
  have ev : ∀ s, ∀ t (ht : t ∈ Icc (0 : ℝ) 1), f' s t = (d s).rep (u s ⟨t, ht⟩) := fun s t ht => by
    show (d s).rep (u s (projIcc 0 1 zero_le_one t)) = _
    rw [projIcc_of_mem zero_le_one ht]
  have P' : Par d f' := by
    refine ⟨fun s => (((d s).rep.continuous.comp (u s).continuous).comp continuous_projIcc).continuousOn, fun s => ?_, fun s => ?_, fun s => ?_⟩
    · rw [ev s 0 ⟨le_rfl, zero_le_one⟩, show (⟨0, ⟨le_rfl, zero_le_one⟩⟩ : unitInterval) = ⊥ from rfl, (u s).map_bot, ← (h'.chord s).1]
      exact (N17_2Chart.run_coe (d s) ⊥).symm
    · rw [ev s 1 ⟨zero_le_one, le_rfl⟩, show (⟨1, ⟨zero_le_one, le_rfl⟩⟩ : unitInterval) = ⊤ from rfl, (u s).map_top, ← (h'.chord s).2.1]
      exact (N17_2Chart.run_coe (d s) ⊤).symm
    · ext q
      constructor
      · rintro ⟨t, ht, rfl⟩
        rw [ev s t ht]; exact N17_2Chart.rep_mem_trace _ _
      · rintro ⟨t, ht, rfl⟩
        refine ⟨((u s).symm ⟨t, ht⟩ : ℝ), ((u s).symm ⟨t, ht⟩).2, ?_⟩
        rw [ev s _ ((u s).symm ⟨t, ht⟩).2, Subtype.coe_eta, OrderIso.apply_symm_apply]
        exact (N17_2Chart.run_coe (d s) ⟨t, ht⟩).symm
  have match' : ∀ s, ∀ t ∈ Icc (0 : ℝ) 1, (c s).run t ∈ Z ∨ f' s t ∈ Z → f' s t = (c s).run t := fun s t ht hz => by
    have e1 : (c s).run t = (c s).rep ⟨t, ht⟩ := N17_2Chart.run_coe (c s) ⟨t, ht⟩
    rw [e1, ev s t ht] at hz ⊢
    exact (hu s ⟨t, ht⟩ hz).symm
  have curZ : ∀ q ∈ Z, q ∈ cur c ↔ q ∈ cur d := fun q hq => by
    constructor
    · intro hc
      obtain ⟨s, t, ht, e⟩ := mem_iUnion.1 hc
      refine mem_iUnion.2 ⟨s, P'.img s ▸ ⟨t, ht, ?_⟩⟩
      rw [match' s t ht (Or.inl (e.symm ▸ hq)), e]
    · intro hd
      obtain ⟨s, hs⟩ := mem_iUnion.1 hd
      rw [← P'.img s] at hs
      obtain ⟨t, ht, e⟩ := hs
      exact mem_iUnion.2 ⟨s, t, ht, by rw [← match' s t ht (Or.inr (e.symm ▸ hq)), e]⟩
  obtain ⟨l1, l2, l3⟩ := P.loop (Bet.cl h)
  obtain ⟨m1, m2, m3⟩ := P'.loop (Bet.cl h')
  have hpc := Bet.cl h hp
  have clc : ∀ s, ∀ t ∈ Icc (0 : ℝ) 1, (c s).run t ∈ closure half := fun s t ht => (h.chord s).2.2 ⟨t, ht, rfl⟩
  have cld : ∀ s, ∀ t ∈ Icc (0 : ℝ) 1, f' s t ∈ closure half := fun s t ht => (h'.chord s).2.2 (P'.img s ▸ ⟨t, ht, rfl⟩)
  have one' : ∀ s, ∀ t ∈ Icc (0 : ℝ) 1, mz ((c s).run t) ∈ bk ⁻¹' Z ∨ mz (f' s t) ∈ bk ⁻¹' Z → mz (f' s t) = mz ((c s).run t) := fun s t ht hz => by
    rw [mem_preimage, mem_preimage, bk_mz (clc s t ht), bk_mz (cld s t ht)] at hz
    rw [match' s t ht hz]
  obtain ⟨r, hr, key⟩ := wind_same (hZ.preimage bk_cont) (P := mz p) (by rw [mem_preimage, bk_mz hpc]; exact hpZ) l1 m1 l2 m2 (fun t ht hz => by
    have e1 : mz ((c .left).run 1) = mz ((c .right).run 1) := by rw [P.one .left, P.one .right]
    have e2 : mz (f' .left 1) = mz (f' .right 1) := by rw [P'.one, P'.one]
    rcases le_total t (1 / 2) with k | k
    · have m : 2 * t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith⟩
      rw [lop, lop, lp_low k, lp_low k] at hz ⊢
      exact one' _ _ m hz
    · have m : 2 - 2 * t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith⟩
      rw [lop, lop, lp_high (f := fun t => mz ((c .left).run t)) (g := fun t => mz ((c .right).run t)) e1 k,
        lp_high (f := fun t => mz (f' .left t)) (g := fun t => mz (f' .right t)) e2 k] at hz ⊢
      exact one' _ _ m hz)
  -- near `p`
  have near : ∀ᶠ v in 𝓝[half] p, v ∈ half ∧ v ∈ Z ∧ mz v ∈ ball (mz p) r := by
    have k1 : ∀ᶠ v in 𝓝[half] p, v ∈ Z := nhdsWithin_le_nhds (hZ.mem_nhds hpZ)
    have k2 : ∀ᶠ v in 𝓝[half] p, mz v ∈ ball (mz p) r := ((mz_cont p hpc).mono subset_closure).eventually (ball_mem_nhds _ hr)
    exact eventually_mem_nhdsWithin.and (k1.and k2)
  have sub : ∀ v, v ∈ half → v ∉ cur c → mz v ∉ lop (fun s => (c s).run) '' Icc 0 1 := fun v hv hc hl => by
    obtain ⟨q, hq, e⟩ := l3 hl
    exact hc (mz_injOn (Bet.cl h hq) (subset_closure hv) e ▸ hq)
  have pick : ∀ W : Set Sph, W ⊆ half → p ∈ closure W → ∃ v ∈ W, v ∈ half ∧ v ∈ Z ∧ mz v ∈ ball (mz p) r := fun W hW hpW => by
    have : (𝓝[W] p).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hpW
    have k1 : ∀ᶠ v in 𝓝[W] p, v ∈ half ∧ v ∈ Z ∧ mz v ∈ ball (mz p) r := nhdsWithin_mono p hW near
    obtain ⟨v, h1, h2⟩ := (k1.and (eventually_mem_nhdsWithin (a := p) (s := W))).exists
    exact ⟨v, h2, h1⟩
  have pU : p ∈ closure U := by obtain ⟨s, hs⟩ := mem_iUnion.1 hp; exact h.adjacent s hs
  have pV : p ∈ closure V := by obtain ⟨s, hs⟩ := mem_iUnion.1 ((curZ p hpZ).1 hp); exact h'.adjacent s hs
  obtain ⟨v₂, a1, a2, a3, a4⟩ := pick U (fun q hq => (Bet.sub h hq).1) pU
  obtain ⟨v₃, b1, b2, b3, b4⟩ := pick V (fun q hq => (Bet.sub h' hq).1) pV
  have Nc : ∀ v ∈ half, v ∉ cur c → (v ∈ U ∧ windNum (lop fun s => (c s).run) (mz v) = -1) ∨ (v ∉ U ∧ windNum (lop fun s => (c s).run) (mz v) = 0) :=
    fun v hv hc => by
      by_cases hU : v ∈ U
      · exact Or.inl ⟨hU, Bet.turn_in h P hU⟩
      · exact Or.inr ⟨hU, Bet.turn_out h P hv hc hU⟩
  have Nd : ∀ v ∈ half, v ∉ cur d → (v ∈ V ∧ windNum (lop f') (mz v) = -1) ∨ (v ∉ V ∧ windNum (lop f') (mz v) = 0) := fun v hv hc => by
    by_cases hU : v ∈ V
    · exact Or.inl ⟨hU, Bet.turn_in h' P' hU⟩
    · exact Or.inr ⟨hU, Bet.turn_out h' P' hv hc hU⟩
  have c2 := (Bet.sub h a1).2
  have d2 := fun k => c2 ((curZ _ a3).2 k)
  have d3 := (Bet.sub h' b1).2
  have c3 := fun k => d3 ((curZ _ b3).1 k)
  have t2 := Bet.turn_in h P a1
  have t3 := Bet.turn_in h' P' b1
  have k23 := key _ a4 _ b4 (sub _ a2 c2) (sub _ b2 c3)
  have n2 := Nd _ a2 d2
  have n3 := Nc _ b2 c3
  have t2' : windNum (lop f') (mz v₂) = -1 := by omega
  filter_upwards [near] with v hv
  by_cases hc : v ∈ cur c
  · exact ⟨fun k => absurd hc (Bet.sub h k).2, fun k => absurd ((curZ v hv.2.1).1 hc) (Bet.sub h' k).2⟩
  · have k := key _ hv.2.2 _ a4 (sub _ hv.1 hc) (sub _ a2 c2)
    rcases Nc v hv.1 hc with ⟨x1, x2⟩ | ⟨x1, x2⟩ <;> rcases Nd v hv.1 (fun k => hc ((curZ _ hv.2.1).2 k)) with ⟨y1, y2⟩ | ⟨y1, y2⟩
    · exact ⟨fun _ => y1, fun _ => x1⟩
    · omega
    · omega
    · exact ⟨fun k => absurd k x1, fun k => absurd k y1⟩

/-- In `Z` the two pairs of chords are the same set. -/
theorem cur_match {c d : Side → Curve} {Z : Region} (hm : ∀ s, OrderedMatch Z (c s) (d s)) {q : Sph} (hq : q ∈ Z) : q ∈ cur c ↔ q ∈ cur d := by
  constructor
  · intro hc
    obtain ⟨s, t, ht, e⟩ := mem_iUnion.1 hc
    obtain ⟨u, hu⟩ := hm s
    have e1 : (c s).rep ⟨t, ht⟩ = q := (N17_2Chart.run_coe (c s) ⟨t, ht⟩).symm.trans e
    refine mem_iUnion.2 ⟨s, ?_⟩
    rw [← e1, hu ⟨t, ht⟩ (Or.inl (e1.symm ▸ hq))]; exact N17_2Chart.rep_mem_trace _ _
  · intro hc
    obtain ⟨s, t, ht, e⟩ := mem_iUnion.1 hc
    obtain ⟨u, hu⟩ := hm s
    have e1 : (d s).rep (u (u.symm ⟨t, ht⟩)) = q := by rw [OrderIso.apply_symm_apply]; exact (N17_2Chart.run_coe (d s) ⟨t, ht⟩).symm.trans e
    refine mem_iUnion.2 ⟨s, ?_⟩
    rw [← e1, ← hu _ (Or.inr (e1.symm ▸ hq))]; exact N17_2Chart.rep_mem_trace _ _

end IGBlueprint.Lib.N11_4Aco
