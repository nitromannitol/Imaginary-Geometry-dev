import IGBlueprint.Lib.N31_8FinArc
import IGBlueprint.Lib.N28_4FinBase

/-!
# Node 31.8: a function which jumps on two countable families of paths

`near_arc`: a simple arc in the chart which straightens it at one of its points. `jumpArc`: the points without a flat
neighborhood form a closed set, covered by countably many closed sets, each on one simple arc of each family. By Baire one of them
contains a piece of it. In the chart of the arc of the first family the function is constant on both sides. If the two values
differ, then the arc is in the set, so it is an arc of the second family too.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N31_8Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin

variable {x y : ℝ → ℂ} {s a b : ℝ} {g : ℂ → ℝ}

/-- A simple arc in a chart which straightens it at the time `s`. -/
theorem near_arc {a' b' : ℝ} (ha : a' < a) (hb : b < b') (hs : s ∈ Icc a b) (hc : ContinuousOn x (Icc a' b'))
    (hi : InjOn x (Icc a' b')) {F : Flattening} (hF : F.straight (pass x) s) {W : Set ℂ} (hW : IsOpen W) (hsW : x s ∈ W) :
    ∃ R > 0, ∃ δ > 0, (∀ v, ‖F.F v‖ < R → v ∈ W) ∧ (∀ v ∈ x '' Icc a b, ‖F.F v‖ < R → (F.F v).im = 0) ∧
      (∀ v, ‖F.F v‖ < R → (F.F v).im = 0 → v ∈ range x) ∧ Icc (s - δ) (s + δ) ⊆ Icc a' b' ∧
        ∀ r ∈ Icc (s - δ) (s + δ), ‖F.F (x r)‖ < R ∧ (F.F (x r)).im = 0 := by
  obtain ⟨-, h0, N, hN, hm, hre⟩ := hF
  change F.F (x s) = 0 at h0
  change StrictMonoOn (fun t => (F.F (x t)).re) N at hm
  change ∀ t ∈ N, (F.F (x t)).im = 0 at hre
  have hs' : Icc a' b' ∈ 𝓝 s := Icc_mem_nhds (by linarith [hs.1]) (by linarith [hs.2])
  obtain ⟨ε, hε, hεN⟩ := Metric.mem_nhds_iff.1 (inter_mem hN hs')
  set δ := ε / 2 with hδ
  have hδ0 : 0 < δ := half_pos hε
  have hD : Icc (s - δ) (s + δ) ⊆ N ∩ Icc a' b' := fun r hr => hεN (by
    rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hr.1, hr.2])
  have hcF : ContinuousOn (fun r => F.F (x r)) (Icc a' b') := F.F.continuous.comp_continuousOn hc
  -- into the window
  obtain ⟨R₁, hR₁, h1⟩ : ∃ R > 0, ∀ v, ‖F.F v‖ < R → v ∈ W := by
    have h2 : F.F.symm ⁻¹' W ∈ 𝓝 (0 : ℂ) := (hW.preimage F.F.symm.continuous).mem_nhds (by
      rw [mem_preimage, ← h0, F.F.symm_apply_apply]; exact hsW)
    obtain ⟨R, hR, hRW⟩ := Metric.mem_nhds_iff.1 h2
    refine ⟨R, hR, fun v hv => ?_⟩
    have := hRW (mem_ball_zero_iff.2 hv)
    rwa [mem_preimage, F.F.symm_apply_apply] at this
  -- the rest of the arc is far
  obtain ⟨R₂, hR₂, h2⟩ : ∃ R > 0, ∀ v ∈ x '' Icc a b, ‖F.F v‖ < R → (F.F v).im = 0 := by
    set C := (fun r => F.F (x r)) '' (Icc a b \ Ioo (s - δ) (s + δ)) with hC
    have hCc : IsClosed C := ((isCompact_Icc.diff isOpen_Ioo).image_of_continuousOn
      (hcF.mono (sdiff_subset.trans (Icc_subset_Icc ha.le hb.le)))).isClosed
    have h0C : (0 : ℂ) ∈ Cᶜ := by
      rintro ⟨r, ⟨hr, hr'⟩, he⟩
      have h3 : x r = x s := F.F.injective (he.trans h0.symm)
      have h4 := hi (Icc_subset_Icc ha.le hb.le hr) (Icc_subset_Icc ha.le hb.le hs) h3
      exact hr' (h4 ▸ ⟨by linarith, by linarith⟩)
    obtain ⟨R, hR, hRC⟩ := Metric.mem_nhds_iff.1 (hCc.isOpen_compl.mem_nhds h0C)
    refine ⟨R, hR, ?_⟩
    rintro _ ⟨r, hr, rfl⟩ hv
    by_contra him
    refine hRC (mem_ball_zero_iff.2 hv) ⟨r, ⟨hr, fun hr' => him (hre r (hD (Ioo_subset_Icc_self hr')).1)⟩, rfl⟩
  -- the segment is covered
  set f : ℝ → ℝ := fun r => (F.F (x r)).re with hf
  have hfc : ContinuousOn f (Icc (s - δ) (s + δ)) :=
    Complex.continuous_re.comp_continuousOn (hcF.mono fun r hr => (hD hr).2)
  have m0 : s ∈ N := mem_of_mem_nhds hN
  have m1 : s - δ ∈ Icc (s - δ) (s + δ) := ⟨le_rfl, by linarith⟩
  have m2 : s + δ ∈ Icc (s - δ) (s + δ) := ⟨by linarith, le_rfl⟩
  have hfs : f s = 0 := by rw [hf]; show (F.F (x s)).re = 0; rw [h0]; rfl
  have f1 : f (s - δ) < 0 := by rw [← hfs]; exact hm (hD m1).1 m0 (by linarith)
  have f2 : 0 < f (s + δ) := by rw [← hfs]; exact hm m0 (hD m2).1 (by linarith)
  have h3 : ∀ v, ‖F.F v‖ < min (-f (s - δ)) (f (s + δ)) → (F.F v).im = 0 → v ∈ range x := by
    intro v hv him
    have h4 := (abs_le.1 ((Complex.abs_re_le_norm (F.F v)).trans hv.le))
    have h5 : (F.F v).re ∈ Icc (f (s - δ)) (f (s + δ)) :=
      ⟨by linarith [h4.1, min_le_left (-f (s - δ)) (f (s + δ))], h4.2.trans (min_le_right _ _)⟩
    obtain ⟨r, hr, hre'⟩ := intermediate_value_Icc (by linarith) hfc h5
    exact ⟨r, F.F.injective (Complex.ext hre' ((hre r (hD hr).1).trans him.symm))⟩
  set R := min R₁ (min R₂ (min (-f (s - δ)) (f (s + δ)))) with hR
  have hR0 : 0 < R := lt_min hR₁ (lt_min hR₂ (lt_min (by linarith) f2))
  have r1 : R ≤ R₁ := min_le_left _ _
  have r2 : R ≤ R₂ := (min_le_right _ _).trans (min_le_left _ _)
  have r3 : R ≤ min (-f (s - δ)) (f (s + δ)) := (min_le_right _ _).trans (min_le_right _ _)
  -- short times
  have hca : ContinuousAt (fun r => ‖F.F (x r)‖) s := (hcF.continuousAt hs').norm
  have h6 : ∀ᶠ r in 𝓝 s, ‖F.F (x r)‖ < R := hca.eventually (gt_mem_nhds (by
    show ‖F.F (x s)‖ < R; rw [h0, norm_zero]; exact hR0))
  obtain ⟨η, hη, hηR⟩ := Metric.eventually_nhds_iff.1 h6
  have hmin : 0 < min δ (η / 2) := lt_min hδ0 (half_pos hη)
  have hsub : Icc (s - min δ (η / 2)) (s + min δ (η / 2)) ⊆ Icc (s - δ) (s + δ) :=
    Icc_subset_Icc (by linarith [min_le_left δ (η / 2)]) (by linarith [min_le_left δ (η / 2)])
  refine ⟨R, hR0, min δ (η / 2), hmin, fun v hv => h1 v (hv.trans_le r1), fun v hv hv' => h2 v hv (hv'.trans_le r2),
    fun v hv => h3 v (hv.trans_le r3), fun r hr => (hD (hsub hr)).2, fun r hr => ⟨hηR ?_, hre r (hD (hsub hr)).1⟩⟩
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [hr.1, hr.2, min_le_right δ (η / 2)]

/-- A rational interval of times. -/
def seg (c : ℚ) (n : ℕ) (r : ℝ) : Set ℝ := Icc (c - r / (n + 1)) (c + r / (n + 1))

/-- A closed piece of a path, inside a simple arc. -/
def piece (x : ℝ → ℂ) (q : ℚ × ℕ) : Set ℂ :=
  {p | ContinuousOn x (seg q.1 q.2 2) ∧ InjOn x (seg q.1 q.2 2) ∧ p ∈ x '' seg q.1 q.2 1}

theorem seg_sub (c : ℚ) (n : ℕ) : seg c n 1 ⊆ seg c n 2 := by
  have : (1 : ℝ) / (n + 1) ≤ 2 / (n + 1) := by gcongr; norm_num
  exact Icc_subset_Icc (by linarith) (by linarith)

theorem piece_closed (x : ℝ → ℂ) (q : ℚ × ℕ) : IsClosed (piece x q) := by
  by_cases h : ContinuousOn x (seg q.1 q.2 2) ∧ InjOn x (seg q.1 q.2 2)
  · have : piece x q = x '' seg q.1 q.2 1 := by
      ext p; exact ⟨fun h1 => h1.2.2, fun h1 => ⟨h.1, h.2, h1⟩⟩
    rw [this]
    exact (isCompact_Icc.image_of_continuousOn (h.1.mono (seg_sub _ _))).isClosed
  · have : piece x q = ∅ := eq_empty_of_forall_notMem fun p hp => h ⟨hp.1, hp.2.1⟩
    rw [this]; exact isClosed_empty

theorem piece_cover (h : LocArc x s) : ∃ q, x s ∈ piece x q := by
  obtain ⟨d, hd, hc, hi⟩ := h
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show 0 < d / 3 by positivity)
  have hn0 : (0 : ℝ) < 1 / (n + 1) := by positivity
  obtain ⟨c, hc1, hc2⟩ := exists_rat_btwn (show s - 1 / ((n : ℝ) + 1) < s by linarith)
  have h2 : (2 : ℝ) / (n + 1) = 2 * (1 / (n + 1)) := by ring
  have hsub : seg c n 2 ⊆ Icc (s - d) (s + d) := Icc_subset_Icc (by rw [h2]; linarith) (by rw [h2]; linarith)
  exact ⟨(c, n), hc.mono hsub, hi.mono hsub, s, ⟨by show (c : ℝ) - _ ≤ s; linarith, by show s ≤ (c : ℝ) + _; linarith⟩, rfl⟩

theorem side_preconnected (F : Flattening) (e : Side) (R : ℝ) : IsPreconnected (incidentSide F e R) := by
  have h1 : incidentSide F e R = F.F.symm '' (ball 0 R ∩ {v : ℂ | e.sign * v.im < 0}) := by
    ext v; constructor
    · rintro ⟨h2, h3⟩
      exact ⟨F.F v, ⟨mem_ball_zero_iff.2 h2, h3⟩, F.F.symm_apply_apply v⟩
    · rintro ⟨u, ⟨h2, h3⟩, rfl⟩
      refine ⟨?_, ?_⟩
      · rw [F.F.apply_symm_apply]; exact mem_ball_zero_iff.1 h2
      · rw [F.F.apply_symm_apply]; exact h3
  rw [h1]
  refine (Convex.isPreconnected ((convex_ball 0 R).inter ?_)).image _ F.F.symm.continuous.continuousOn
  have h2 : IsLinearMap ℝ fun v : ℂ => e.sign * v.im :=
    ⟨fun u v => by simp [mul_add], fun c v => by simp; ring⟩
  exact convex_halfSpace_lt h2 0

/-- Real points of the chart are limits of each side. -/
theorem side_near (F : Flattening) (e : Side) {R : ℝ} {v : ℂ} (hv : ‖F.F v‖ < R) (him : (F.F v).im = 0) {W : Set ℂ}
    (hW : IsOpen W) (hvW : v ∈ W) : (W ∩ incidentSide F e R).Nonempty := by
  have hc : Continuous fun t : ℝ => F.F.symm (F.F v + ((-e.sign * t : ℝ) : ℂ) * Complex.I) := by
    refine F.F.symm.continuous.comp ?_; fun_prop
  have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), F.F.symm (F.F v + ((-e.sign * t : ℝ) : ℂ) * Complex.I) ∈ W :=
    hc.continuousAt.eventually (hW.mem_nhds (by simpa using hvW))
  have hc2 : Continuous fun t : ℝ => ‖F.F v + ((-e.sign * t : ℝ) : ℂ) * Complex.I‖ := by fun_prop
  have h2 : ∀ᶠ t in 𝓝 (0 : ℝ), ‖F.F v + ((-e.sign * t : ℝ) : ℂ) * Complex.I‖ < R :=
    hc2.continuousAt.eventually (gt_mem_nhds (by simpa using hv))
  obtain ⟨t, ⟨ht1, ht2⟩, ht0⟩ := ((h1.and h2).filter_mono nhdsWithin_le_nhds |>.and
    (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
  refine ⟨_, ht1, ?_, ?_⟩
  · rw [F.F.apply_symm_apply]; exact ht2
  · rw [F.F.apply_symm_apply]
    have h3 : e.sign * e.sign = 1 := by cases e <;> simp [Side.sign]
    have h4 : (F.F v + ((-e.sign * t : ℝ) : ℂ) * Complex.I).im = -e.sign * t := by
      rw [Complex.add_im, him, zero_add, Complex.mul_im]; simp
    rw [h4]
    have : e.sign * (-e.sign * t) = -t := by linear_combination (-t) * h3
    rw [this]; exact neg_neg_of_pos ht0

/-- The chart at a point of the jump set which lies near one arc of each family. -/
theorem jump_of_piece {B : Set ℂ} (hB : IsOpen B) (hx : ∀ s, LocArc x s) (hnull : volume (range x) = 0) {W : Set ℂ}
    (hW : IsOpen W) {q q' : ℚ × ℕ} (hsub : ∀ v ∈ B ∩ W, ¬ Flat g v → v ∈ piece x q ∩ piece y q') {p : ℂ} (hp : p ∈ B ∩ W)
    (hpf : ¬ Flat g p) : Jump B g x y := by
  obtain ⟨⟨hc, hi, s, hs, rfl⟩, hcy, hiy, -⟩ := hsub p hp hpf
  obtain ⟨F, hF⟩ := exists_flat (hx s)
  have h12 : (1 : ℝ) / ((q.2 : ℝ) + 1) < 2 / (q.2 + 1) := by
    have : (0 : ℝ) < q.2 + 1 := by positivity
    gcongr; norm_num
  obtain ⟨R, hR, δ, hδ, h1, h2, h3, h4, h5⟩ := near_arc (a := q.1 - 1 / (q.2 + 1)) (b := q.1 + 1 / (q.2 + 1))
    (a' := q.1 - 2 / (q.2 + 1)) (b' := q.1 + 2 / (q.2 + 1)) (by linarith) (by linarith) hs hc hi hF (hB.inter hW) hp
  -- both sides
  have hsB : ∀ e, incidentSide F e R ⊆ B := fun e v hv => (h1 v hv.1).1
  have hflat : ∀ e, ∀ v ∈ incidentSide F e R, Flat g v := fun e v hv => by
    by_contra hn
    have h6 := h2 v (hsub v (h1 v hv.1) hn).1.2.2 hv.1
    have h7 : e.sign * (F.F v).im < 0 := hv.2
    rw [h6, mul_zero] at h7
    exact lt_irrefl _ h7
  choose c hc' using fun e => flat_const (side_open F e R) (side_preconnected F e R) (hflat e)
  have hball : IsOpen {v | ‖F.F v‖ < R} := isOpen_lt F.F.continuous.norm continuous_const
  have h0 : ‖F.F (x s)‖ < R := (h5 s ⟨by linarith, by linarith⟩).1
  have hne : c .left ≠ c .right := by
    intro he
    refine hpf ⟨c .left, _, hball.mem_nhds h0, ?_⟩
    have hl := (ae_restrict_iff' (side_open F .left R).measurableSet).1 (hc' .left)
    have hr := (ae_restrict_iff' (side_open F .right R).measurableSet).1 (hc' .right)
    have hn : ∀ᵐ w ∂(volume : Measure ℂ), w ∉ range x := measure_eq_zero_iff_ae_notMem.1 hnull
    rw [ae_restrict_iff' hball.measurableSet]
    filter_upwards [hl, hr, hn] with w w1 w2 w3 hw
    rcases lt_trichotomy (F.F w).im 0 with him | him | him
    · rw [w2 ⟨hw, by simpa [Side.sign] using him⟩, he]
    · exact absurd (h3 w hw him) w3
    · exact w1 ⟨hw, by simpa [Side.sign] using him⟩
  -- the arc belongs to the jump set
  have harc : ∀ v, ‖F.F v‖ < R → (F.F v).im = 0 → v ∈ piece y q' := by
    intro v hv him
    refine (hsub v (h1 v hv) fun hfl => hne ?_).2
    obtain ⟨c₀, W₀, hW₀, hvW, hc₀⟩ := hfl.exists_open
    have key : ∀ e, c e = c₀ := fun e => value_unique (hW₀.inter (side_open F e R)) (side_near F e hv him hW₀ hvW)
      (ae_restrict_of_ae_restrict_of_subset inter_subset_right (hc' e))
      (ae_restrict_of_ae_restrict_of_subset inter_subset_left hc₀)
    rw [key, key]
  obtain ⟨u, v, hal, hj⟩ := along_of_subset (y := y) (a := q'.1 - 1 / (q'.2 + 1)) (b := q'.1 + 1 / (q'.2 + 1))
    (by linarith : s - δ < s + δ) (hc.mono h4) (hi.mono h4) (hcy.mono (seg_sub _ _)) (hiy.mono (seg_sub _ _))
    fun r hr => (harc _ (h5 r hr).1 (h5 r hr).2).2.2
  obtain ⟨j, hj, hij⟩ := hj s ⟨by linarith, by linarith⟩
  exact ⟨s - δ, s + δ, u, v, hal, s, ⟨by linarith, by linarith⟩, j, hj, hij, F, hF, R, hR, c, hne, fun e => ⟨hsB e, hc' e⟩⟩

/-- **Step 4.** -/
theorem jumpArc : JumpArc := by
  intro B hB hBc g Z₁ Z₂ x₁ x₂ hZ₁ hZ₂ h₁ h₂ f₁ f₂
  set J := B ∩ {p | Flat g p}ᶜ with hJ
  rcases J.eq_empty_or_nonempty with hJ0 | hJn
  · refine .inl (flat_const hB hBc fun p hp => ?_)
    by_contra hn
    exact (hJ0 ▸ (⟨hp, hn⟩ : p ∈ J) : p ∈ (∅ : Set ℂ))
  right
  have : Nonempty J := hJn.to_subtype
  have : LocallyCompactSpace J := (hB.isLocallyClosed.inter flat_open.isClosed_compl.isLocallyClosed).locallyCompactSpace
  have := hZ₁.to_subtype
  have := hZ₂.to_subtype
  let f : (Z₁ × (ℚ × ℕ)) × (Z₂ × (ℚ × ℕ)) → Set J := fun i =>
    Subtype.val ⁻¹' (piece (x₁ i.1.1) i.1.2 ∩ piece (x₂ i.2.1) i.2.2)
  have hfc : ∀ i, IsClosed (f i) := fun i => ((piece_closed _ _).inter (piece_closed _ _)).preimage continuous_subtype_val
  have hfU : ⋃ i, f i = univ := by
    refine eq_univ_of_forall fun p => ?_
    have m1 : (p : ℂ) ∈ ⋃ z ∈ Z₁, range (x₁ z) := by by_contra hn; exact p.2.2 (f₁ p p.2.1 hn)
    have m2 : (p : ℂ) ∈ ⋃ z ∈ Z₂, range (x₂ z) := by by_contra hn; exact p.2.2 (f₂ p p.2.1 hn)
    obtain ⟨z, hz, s, hs⟩ := mem_iUnion₂.1 m1
    obtain ⟨w, hw, t, ht⟩ := mem_iUnion₂.1 m2
    obtain ⟨q, hq⟩ := piece_cover ((h₁ z hz).1 s)
    obtain ⟨q', hq'⟩ := piece_cover (h₂ w hw t)
    exact mem_iUnion.2 ⟨((⟨z, hz⟩, q), (⟨w, hw⟩, q')), ⟨hs ▸ hq, ht ▸ hq'⟩⟩
  obtain ⟨⟨⟨z, q⟩, ⟨w, q'⟩⟩, p, hp⟩ := nonempty_interior_of_iUnion_of_closed hfc hfU
  obtain ⟨O, hO, hOo, hpO⟩ := mem_interior.1 hp
  obtain ⟨W, hW, rfl⟩ := isOpen_induced_iff.1 hOo
  refine ⟨z, z.2, w, w.2, jump_of_piece hB (h₁ z z.2).1 (h₁ z z.2).2 hW (q := q) (q' := q') (fun v hv hvf => ?_)
    (p := p) ⟨p.2.1, hpO⟩ p.2.2⟩
  exact hO (show (⟨v, hv.1, hvf⟩ : J) ∈ Subtype.val ⁻¹' W from hv.2)

end IGBlueprint.Lib.N31_8Fin
