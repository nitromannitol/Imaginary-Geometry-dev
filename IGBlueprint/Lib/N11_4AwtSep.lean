import IGBlueprint.Lib.N11_4AwtTop
import IGBlueprint.Lib.N11_4ArwChd
import IGBlueprint.Lib.N11_4AvcBnk
import IGBlueprint.Lib.N11_4RbaSep

/-!
# Node 11.4, B4: the two sides of the chord near the end (`SidesA`)

`cross_arc`: a simple arc off the region between values on the two sides of a chord meets every connected set off the region which holds the
values at `0` and at `pole` (`N11_4Rch.crosscut`). Here the connected set is the path so far with the open lower half plane and the end.
A shore is a simple arc `G` from the end (`shore_arc`); if a point `p` of it, joined to the end along the shore off the path, were a value on the other side,
then the part of `G` from `p` to a value near the end on the right side would be such an arc.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex Metric

namespace IGBlueprint
namespace Lib.N11_4Awt

open IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4R IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Fre IGBlueprint.Lib.N11_4Arv
  IGBlueprint.Lib.N11_4Arw
open IGBlueprint.Lib.N11_4Rdg (bar flk shoreOf FlankFacts)
open IGBlueprint.Lib.N11_4Wlk (Fit)
open IGBlueprint.Lib.N11_4Rba (Mid mid_of)

variable {J : Junction} {P V : Set Sph} {x : ArrChord} {r : Side → ℝ} {N₀ : ℕ} {B₀ : ℝ}

/-- `crosscut` for a part of an arc in the sphere, run through in either direction. -/
theorem cross_arc {f : SphereMap} {V N : Set Sph} (hf : Extended f half V) (hV : pole ∉ V) {a c : ℝ} (ha : a < 0) (hc : 0 < c)
    {G : ℝ → Sph} (hG : ContinuousOn G (Icc 0 1)) (hi : InjOn G (Icc 0 1)) {α β : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) (hβ : β ∈ Icc (0 : ℝ) 1)
    (hαβ : α ≠ β) (h0 : f (realPt a) = G α) (h1 : f (realPt c) = G β) (hoff : ∀ w ∈ uIcc α β, G w ∉ V ∧ G w ∉ N ∧ G w ≠ pole)
    (hN : IsPreconnected N) (hNV : Disjoint N V) (hb : f (pt 0) ∈ N) (hd : f pole ∈ N) : False := by
  have hm : ∀ t ∈ Icc (0 : ℝ) 1, α + (β - α) * t ∈ uIcc α β := fun t ht => by
    rw [mem_uIcc]
    rcases le_total α β with h | h
    · exact Or.inl ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
    · exact Or.inr ⟨by nlinarith [ht.2], by nlinarith [ht.1]⟩
  have hs : uIcc α β ⊆ Icc (0 : ℝ) 1 := uIcc_subset_Icc hα hβ
  have hv : ∀ t ∈ Icc (0 : ℝ) 1, pt (value (G (α + (β - α) * t))) = G (α + (β - α) * t) := fun t ht =>
    SectorSeparation.pt_value_of_ne (hoff _ (hm t ht)).2.2
  have e0 : realPt 0 = pt 0 := by simp [realPt]
  refine N11_4Rch.crosscut hf hV ha hc (τ := fun t => value (G (α + (β - α) * t))) ?_ ?_ ?_ ?_ (fun t ht => ?_) hN hNV (fun t ht => ?_)
    (e0 ▸ hb) hd
  · refine OnePoint.isOpenEmbedding_coe.isInducing.continuousOn_iff.2 (ContinuousOn.congr ?_ hv)
    exact hG.comp (by fun_prop) fun t ht => hs (hm t ht)
  · intro t ht u hu h
    have h2 : G (α + (β - α) * t) = G (α + (β - α) * u) := by rw [← hv t ht, ← hv u hu]; exact congrArg pt h
    have h3 := hi (hs (hm t ht)) (hs (hm u hu)) h2
    exact mul_left_cancel₀ (sub_ne_zero.2 hαβ.symm) (by linarith)
  · rw [hv 0 ⟨le_rfl, zero_le_one⟩, mul_zero, add_zero]; exact h0
  · rw [hv 1 ⟨zero_le_one, le_rfl⟩, mul_one, add_sub_cancel]; exact h1
  · show pt (value (G (α + (β - α) * t))) ∉ V
    rw [hv t ht]; exact (hoff _ (hm t ht)).1
  · show pt (value (G (α + (β - α) * t))) ∉ N
    rw [hv t ht]; exact (hoff _ (hm t ht)).2.1

/-- A connected part of an arc which holds two of its points holds all between. -/
theorem arc_fill {G : ℝ → Sph} (hG : ContinuousOn G (Icc 0 1)) (hi : InjOn G (Icc 0 1)) {T : Set Sph} (hT : IsPreconnected T)
    (hTG : T ⊆ G '' Icc 0 1) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) (h0 : G 0 ∈ T) (h1 : G v ∈ T) {w : ℝ} (hw : w ∈ Icc 0 v) : G w ∈ T := by
  have hwI : w ∈ Icc (0 : ℝ) 1 := ⟨hw.1, hw.2.trans hv.2⟩
  have s1 : Icc 0 w ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_right hwI.2
  have s2 : Icc w 1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_left hwI.1
  obtain ⟨q, hq, ⟨a, ha, ea⟩, b, hb, eb⟩ := isPreconnected_closed_iff.1 hT (G '' Icc 0 w) (G '' Icc w 1)
    (isCompact_Icc.image_of_continuousOn (hG.mono s1)).isClosed (isCompact_Icc.image_of_continuousOn (hG.mono s2)).isClosed
    (by rw [← image_union, Icc_union_Icc_eq_Icc hwI.1 hwI.2]; exact hTG)
    ⟨_, h0, mem_image_of_mem _ ⟨le_rfl, hw.1⟩⟩ ⟨_, h1, mem_image_of_mem _ ⟨hw.2, hv.2⟩⟩
  have hab : a = b := hi (s1 ha) (s2 hb) (ea.trans eb.symm)
  rw [show w = a from le_antisymm (hab ▸ hb.1) ha.2, ea]
  exact hq

/-- The part of a ray at the end is a simple arc from the end. -/
theorem ray_arc (e : End) (t : Side) (d : ℝ) : ∃ G : ℝ → Sph, ContinuousOn G (Icc 0 1) ∧ InjOn G (Icc 0 1) ∧ G 0 = e.turn (pt 0) ∧
    (∀ u ∈ Icc (0 : ℝ) 1, G u ∈ closure half ∧ G u ∉ half) ∧ closure t.physicalRay ∩ e.near (-d) ⊆ G '' Icc 0 1 := by
  have hR : 0 < Real.exp d := Real.exp_pos d
  obtain ⟨σ, hσ, hσt⟩ : ∃ σ : ℝ, |σ| = 1 ∧ ∀ y : ℝ, 0 ≤ t.sign * y → (e.turn (realPt y) = pole ∨ e.turn (realPt y) = pt 0 ∨
      ∃ c : ℝ, 0 < c ∧ e.turn (realPt y) = realPt (σ * c)) := by
    cases e
    · refine ⟨t.sign, by cases t <;> simp [Side.sign], fun y hy => ?_⟩
      rcases hy.eq_or_lt with h | h
      · have hy0 : y = 0 := by cases t <;> simp [Side.sign] at h <;> linarith
        exact Or.inr (Or.inl (by rw [hy0]; simp [realPt, End.turn]))
      · refine Or.inr (Or.inr ⟨t.sign * y, h, ?_⟩)
        show realPt y = _
        congr 1
        cases t <;> simp [Side.sign]
    · refine ⟨-t.sign, by cases t <;> simp [Side.sign], fun y hy => ?_⟩
      rcases hy.eq_or_lt with h | h
      · have hy0 : y = 0 := by cases t <;> simp [Side.sign] at h <;> linarith
        refine Or.inl ?_
        rw [hy0]
        show exchange (realPt 0) = pole
        rw [show realPt 0 = pt 0 by simp [realPt]]
        exact N33_1Fin.exchange_zero
      · have hy0 : y ≠ 0 := by rintro rfl; simp at h
        refine Or.inr (Or.inr ⟨(t.sign * y)⁻¹, inv_pos.2 h, ?_⟩)
        show exchange (realPt y) = _
        rw [N11_4Avc.exch_real hy0]
        congr 1
        cases t <;> simp [Side.sign]
  have hσ0 : σ ≠ 0 := by rintro rfl; simp at hσ
  refine ⟨fun u => e.turn (realPt (σ * (u * Real.exp d))), ?_, ?_, ?_, fun u _ => ⟨?_, ?_⟩, ?_⟩
  · have h1 : Continuous realPt := OnePoint.continuous_coe.comp Complex.continuous_ofReal
    exact ((turnHomeo e).continuous.comp (h1.comp (by fun_prop))).continuousOn
  · intro u _ v _ h
    have h1 : σ * (u * Real.exp d) = σ * (v * Real.exp d) :=
      Complex.ofReal_injective (OnePoint.coe_injective ((turnHomeo e).injective h))
    exact mul_right_cancel₀ hR.ne' (mul_left_cancel₀ hσ0 h1)
  · show e.turn (realPt (σ * (0 * Real.exp d))) = _
    rw [zero_mul, mul_zero]; simp [realPt]
  · exact N11_4FrC.turn_cl e (N2_9.realPt_mem_closure_half _)
  · exact fun h => N11_4FrC.line_off _ ((turn_mem_half e _).1 h)
  · rintro p ⟨h1, h2⟩
    have key : ∀ c : ℝ, 0 ≤ c → p = e.turn (realPt (σ * c)) → p ∈ (fun u => e.turn (realPt (σ * (u * Real.exp d)))) '' Icc 0 1 := by
      intro c hc hp
      rw [hp, N11_4Avc.turn_near, abs_mul, hσ, one_mul, abs_of_nonneg hc] at h2
      refine ⟨c / Real.exp d, ⟨div_nonneg hc hR.le, (div_le_one hR).2 h2.le⟩, ?_⟩
      show e.turn (realPt (σ * (c / Real.exp d * Real.exp d))) = p
      rw [div_mul_cancel₀ _ hR.ne', hp]
    have h0 : ∀ q : Sph, e.turn p = q → p = e.turn q := fun q h => by rw [← h, N11_4Avc.turn_turn]
    have hne : e.turn p ≠ pole := fun h => goal_out e d (h0 _ h ▸ h2)
    have hz : e.turn p = pt 0 → p = e.turn (realPt (σ * 0)) := fun h => by
      rw [h0 _ h, mul_zero]; simp [realPt]
    rcases N14_1.closure_physicalRay t h1 with rfl | ⟨y, hy, rfl⟩
    · cases e
      · exact absurd rfl hne
      · exact key 0 le_rfl (hz N33_1Fin.exchange_pole)
    · rcases hσt y hy with h | h | ⟨c, hc, h⟩
      · exact absurd h hne
      · exact key 0 le_rfl (hz h)
      · exact key c hc.le (h0 _ h)

/-- The shore of a side near the end is a simple arc from the end, off the region of the chord. -/
theorem shore_arc (ok : ChdA J x r N₀ B₀) (F : FlankFacts J P (dep x)) (t : Side)
    (hE : J.e.wallValue (J.p.wall t) ≠ 0 → ∃ g : ℝ → Sph, ContinuousOn g (Icc 0 1) ∧ InjOn g (Icc 0 1) ∧ g '' Icc 0 1 = flk J (dep x) t ∧
      g 0 = J.e.turn (pt 0)) :
    ∃ G : ℝ → Sph, ContinuousOn G (Icc 0 1) ∧ InjOn G (Icc 0 1) ∧ G 0 = J.e.turn (pt 0) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, G u ∈ closure half ∧ G u ∉ (x.zoomed J .redraw).region) ∧
      flk J (dep x) t ∩ J.e.near (-(20 * J.L)) ⊆ G '' Icc 0 1 ∧
      shoreOf J (x.key J .redraw) t ∩ J.e.near (-(20 * J.L)) ⊆ G '' Icc 0 1 := by
  by_cases h : J.e.wallValue (J.p.wall t) = 0
  · obtain ⟨G, g1, g2, g3, g4, g5⟩ := ray_arc J.e t (20 * J.L)
    refine ⟨G, g1, g2, g3, fun u hu => ⟨(g4 u hu).1, fun k => (g4 u hu).2 (ok.good.2.2 k)⟩,
      fun p hp => g5 ⟨(F.wall t h).1 hp, hp.2⟩, ?_⟩
    unfold shoreOf
    rwa [ite_eq_left h]
  · obtain ⟨G, g1, g2, g3, g4⟩ := hE h
    refine ⟨G, g1, g2, g4, fun u hu => ?_, g3 ▸ inter_subset_left, ?_⟩
    · have h1 : G u ∈ flk J (dep x) t := g3 ▸ mem_image_of_mem _ hu
      refine ⟨(F.arc t h).2.1 h1, fun k => ?_⟩
      obtain ⟨z, -, e⟩ := chd_isComp ok
      rw [e] at k
      exact connectedComponentIn_subset _ _ k (flk_arrCut' x t h1)
    · unfold shoreOf
      rw [ite_eq_right h, g3]
      exact inter_subset_left.trans (F.sub t h).1
where
  flk_arrCut' (x : ArrChord) (t : Side) : flk J (dep x) t ⊆ arrCut J .redraw x := by
    rintro _ ⟨q, hq, rfl⟩
    exact mem_image_of_mem (arrShift J .redraw x) (Or.inr (Or.inl (mem_iUnion.2 ⟨t, hq⟩)))

/-- The open lower half plane. -/
def lowPlane : Set Sph := pt '' {z : ℂ | z.im < 0}

theorem lowPlane_conn : IsPreconnected lowPlane :=
  (convex_halfSpace_im_lt 0).isPreconnected.image _ OnePoint.continuous_coe.continuousOn

theorem lowPlane_off : Disjoint lowPlane (closure half) := by
  rw [disjoint_left]
  rintro _ ⟨z, hz, rfl⟩ h
  exact absurd (N9_3.im_nonneg_of_mem_closure_half h) (not_le.2 hz)

theorem lowPlane_closure : halfᶜ ⊆ closure lowPlane := by
  have h1 : halfᶜ \ {pole} ⊆ closure lowPlane := by
    rintro q ⟨hq, hq0⟩
    induction q using OnePoint.rec with
    | infty => exact absurd rfl hq0
    | coe w =>
      have hw : w.im ≤ 0 := not_lt.1 fun h => hq (mem_image_of_mem pt h)
      refine image_closure_subset_closure_image OnePoint.continuous_coe (mem_image_of_mem pt ?_)
      rw [Complex.closure_setOfPred_im_lt]
      exact hw
  have h2 : pole ∈ closure lowPlane := by
    have h3 : N11_4Rba.Axis ⊆ closure lowPlane := by
      have h4 : pole ∈ closure ((fun y : ℝ => pt ((-y : ℝ) * I)) '' Ioi 0) := by
        refine mem_closure_of_tendsto (f := fun y : ℝ => pt ((-y : ℝ) * I)) (b := atTop) ?_
          ((eventually_gt_atTop 0).mono fun y hy => mem_image_of_mem _ hy)
        have h1 : Tendsto (fun y : ℝ => ((-y : ℝ) * I : ℂ)) atTop (Bornology.cobounded ℂ) := by
          rw [← tendsto_norm_atTop_iff_cobounded]
          refine tendsto_abs_atTop_atTop.congr fun y => ?_
          simp
        rw [Metric.cobounded_eq_cocompact, ← coclosedCompact_eq_cocompact] at h1
        exact OnePoint.tendsto_coe_infty.comp h1
      rintro q (rfl | ⟨y, hy, rfl⟩)
      · refine closure_mono ?_ h4
        rintro _ ⟨y, hy, rfl⟩
        exact ⟨_, by simpa using hy, rfl⟩
      · refine h1 ⟨fun h => ?_, OnePoint.coe_ne_infty _⟩
        have h5 := (N11_4FrD.half_eq _).1 h
        simp at h5
        exact absurd h5 (not_lt.2 hy)
    exact h3 (Or.inl rfl)
  intro q hq
  by_cases h : q = pole
  · exact h ▸ h2
  · exact h1 ⟨hq, h⟩

/-- The path so far: connected, with a point off the half plane, off the region; what of it lies within `6L` is on the slit. -/
theorem path_facts (ok : ChdA J x r N₀ B₀) (R : RestA J x) : IsClosed (arrPath J .redraw x) ∧ IsPreconnected (arrPath J .redraw x) ∧
    (∃ q ∈ arrPath J .redraw x, q ∉ half) ∧ Disjoint (arrPath J .redraw x) (x.zoomed J .redraw).region ∧
    ∀ p ∈ arrPath J .redraw x, p ∈ J.e.near (-(6 * J.L)) → p ∈ (x.key J .redraw).2.trace := by
  have hc := (arrShift J .redraw x).continuous
  refine ⟨(arrShift J .redraw x).isClosedMap _ (isClosed_trace _), (N11_4Avt.slit_conn _).image _ hc.continuousOn,
    ⟨_, mem_image_of_mem _ (start_mem _), fun h => ok.path_base ((dilationHomeo_mem_half (Real.exp_pos _) _).1 h)⟩, ?_, ?_⟩
  · rw [disjoint_left]
    rintro _ ⟨q, hq, rfl⟩ k
    obtain ⟨z, -, e⟩ := chd_isComp ok
    rw [e] at k
    exact connectedComponentIn_subset _ _ k (mem_image_of_mem _ (Or.inr (Or.inr hq)))
  · obtain ⟨h, -, -, h3, h4, -⟩ := R.rest
    rw [← h3]
    rintro p (hp | ⟨u, hu, rfl⟩) hn
    · exact hp
    · exact absurd hn (h4 u hu)

/-- **The two sides of the chord near the end.** -/
theorem sidesA (hJ : Fit J) (ok : ChdA J x r N₀ B₀) (F : FlankFacts J P (dep x)) (hE : EarlyA J V x)
    (R : RestA J x) : SidesA J x := by
  intro s T hT hTs hTn hTk h0 p hp hpe hpb
  have hL := hJ.pos
  obtain ⟨W1, W2, ⟨q₀, hq₀, hq₀h⟩, W3, W4⟩ := path_facts ok R
  obtain ⟨G, g1, g2, g3, g4, g5, g6⟩ := shore_arc ok F (arriveSide J.e s) fun h => by
    obtain ⟨g, -, -, -, a1, a2, a3, a4, -⟩ := hE _ h
    exact ⟨g, a1, a2, a3, a4⟩
  set f := (x.zoomed J .redraw).f with hfd
  have hf : Extended f half (x.zoomed J .redraw).region := ok.good.2.1
  have hVh : (x.zoomed J .redraw).region ⊆ half := ok.good.2.2
  have hgoal : f pole = J.e.turn (pt 0) := ok.goal
  have hTG : T ⊆ G '' Icc 0 1 := fun q hq => g6 ⟨hTs hq, near_sub _ (by linarith) (hTn hq)⟩
  have hTW : ∀ q ∈ T, q ∉ arrPath J .redraw x := fun q hq h => disjoint_left.1 hTk hq (W4 q h (hTn hq))
  obtain ⟨v, hv, rfl⟩ := hTG hp
  have hv0 : 0 < v := hv.1.lt_of_ne fun h => hpe (by rw [← h]; exact g3)
  have hfill : ∀ w ∈ Icc 0 v, G w ∈ T := fun w hw => arc_fill g1 g2 hT hTG hv (g3.symm ▸ h0) hp hw
  -- a value near the end on the side `s`
  have I0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have sv : Icc v 1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_left hv.1
  have hO : ((G '' Icc v 1)ᶜ ∩ (arrPath J .redraw x)ᶜ) ∩ J.e.near (-(20 * J.L)) ∈ 𝓝 (f pole) := by
    rw [hgoal]
    refine inter_mem (inter_mem ?_ (W1.isOpen_compl.mem_nhds (hTW _ h0))) (near_mem_nhds _ _)
    refine (isCompact_Icc.image_of_continuousOn (g1.mono sv)).isClosed.isOpen_compl.mem_nhds ?_
    rintro ⟨w, hw, e⟩
    exact absurd (g2 (sv hw) I0 (e.trans g3.symm)) (hv0.trans_le hw.1).ne'
  have hfar : Tendsto (fun η : ℝ => f (realPt (s.sign * η))) atTop (𝓝 (f pole)) :=
    (hf.2 pole pole_mem_closure_half).tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨(N77_3Fin.real_far s).mono_right nhdsWithin_le_nhds, Eventually.of_forall fun η => N2_9.realPt_mem_closure_half _⟩)
  obtain ⟨M, hM⟩ := eventually_atTop.1 (hfar hO)
  set m := max M 0 with hm
  obtain ⟨y, hy, hyne⟩ := fibre_no_interval hf hVh (J.e.turn (pt 0)) (x₀ := s.sign * (m + 1)) one_pos
  have hs2 : s.sign * s.sign = 1 := by cases s <;> simp [Side.sign]
  have hym : m < s.sign * y := by
    cases s <;> simp only [Side.sign] at hy ⊢ <;> [linarith [hy.2]; linarith [hy.1]]
  have hys : y = s.sign * (s.sign * y) := by rw [← mul_assoc, hs2, one_mul]
  have hyr : y ∈ s.ray := show 0 < s.sign * y from (le_max_right M 0).trans_lt hym
  obtain ⟨⟨o1, o2⟩, o3⟩ := hM (s.sign * y) ((le_max_left M 0).trans hym.le)
  simp only [← hys] at o1 o2 o3
  have hfl : f (realPt y) ∈ flk J (dep x) (arriveSide J.e s) := by
    rcases ok.banks s (mem_image_of_mem _ (mem_image_of_mem _ hyr)) with h | h
    · exact mem_image_of_mem (arrShift J .redraw x) h
    · exact absurd (mem_image_of_mem (arrShift J .redraw x) h) o2
  obtain ⟨w, hw, ew⟩ := g5 ⟨hfl, o3⟩
  have hwv : w < v := not_le.1 fun h => o1 ⟨w, ⟨h, hw.2⟩, ew⟩
  have hw0 : 0 < w := hw.1.lt_of_ne fun h => hyne (by rw [← ew, ← h]; exact g3)
  -- the value `p` on the other side
  obtain ⟨_, ⟨u, hu, rfl⟩, eu⟩ := hpb
  -- the connected set
  set N : Set Sph := insert (J.e.turn (pt 0)) (insert q₀ lowPlane) ∪ arrPath J .redraw x with hN
  have hNc : IsPreconnected N := by
    refine IsPreconnected.union q₀ (Or.inr (Or.inl rfl)) hq₀ (lowPlane_conn.subset_closure
      ((subset_insert _ _).trans (subset_insert _ _)) (insert_subset (lowPlane_closure (N11_4FrC.turn_ne _))
        (insert_subset (lowPlane_closure hq₀h) subset_closure))) W2
  have hNV : Disjoint N (x.zoomed J .redraw).region := by
    rw [disjoint_left]
    rintro q ((rfl | rfl | h) | h) k
    · exact N11_4FrC.turn_ne _ (hVh k)
    · exact hq₀h (hVh k)
    · exact disjoint_left.1 lowPlane_off h (subset_closure (hVh k))
    · exact disjoint_left.1 W3 h k
  have hoff : ∀ z ∈ Icc w v, G z ∉ (x.zoomed J .redraw).region ∧ G z ∉ N ∧ G z ≠ pole := by
    intro z hz
    have hzI : z ∈ Icc (0 : ℝ) 1 := ⟨hw0.le.trans hz.1, hz.2.trans hv.2⟩
    have hzT := hfill z ⟨hzI.1, hz.2⟩
    have hz0 : G z ≠ J.e.turn (pt 0) := fun h => (hw0.trans_le hz.1).ne' (g2 hzI I0 (h.trans g3.symm))
    refine ⟨(g4 z hzI).2, ?_, (mid_of hz0 fun h => goal_out J.e (6 * J.L) (h ▸ hTn hzT)).2⟩
    rintro ((h | h | h) | h)
    · exact hz0 h
    · exact hTW _ hzT (h ▸ hq₀)
    · exact disjoint_left.1 lowPlane_off h (g4 z hzI).1
    · exact hTW _ hzT h
  have hpV : pole ∉ (x.zoomed J .redraw).region := fun h => N11_4FrC.pole_off (hVh h)
  have hb : f (pt 0) ∈ N := by
    refine Or.inr ?_
    obtain ⟨h, -, -, h3, -, -⟩ := R.rest
    rw [show f (pt 0) = (x.key J .redraw).2.start from R.tip.symm, ← h3]
    exact Or.inl (start_mem _)
  have hd : f pole ∈ N := by rw [hgoal]; exact Or.inl (Or.inl rfl)
  cases s
  · have a1 : y < 0 := by have : 0 < Side.left.sign * y := hyr; simp [Side.sign] at this; exact this
    have a2 : 0 < u := by have : 0 < Side.right.sign * u := hu; simp [Side.sign] at this; exact this
    exact cross_arc hf hpV a1 a2 g1 g2 hw hv hwv.ne ew.symm eu (by rwa [uIcc_of_le hwv.le]) hNc hNV hb hd
  · have a1 : 0 < y := by have : 0 < Side.right.sign * y := hyr; simp [Side.sign] at this; exact this
    have a2 : u < 0 := by have : 0 < Side.left.sign * u := hu; simp [Side.sign] at this; exact this
    exact cross_arc hf hpV a2 a1 g1 g2 hv hw hwv.ne' eu ew.symm (by rwa [uIcc_of_ge hwv.le]) hNc hNV hb hd

end Lib.N11_4Awt
end IGBlueprint
