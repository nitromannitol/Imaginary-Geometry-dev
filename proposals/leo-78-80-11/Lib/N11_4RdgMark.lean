import IGBlueprint.Lib.N11_4RdgSep
import IGBlueprint.Lib.S2_N11_4FrCLft

/-!
# Node 11.4, the redrawn chord: the marks, uniformly (`MarkStepU`)

The end, the two marks and the goal of the alternative chart are far apart in the disc coordinate centred over
`F (1, 0)`, by the common modulus at the wall; with the right mark at `1` this bounds the centre and the left mark.
The completed fronts lie in the hull and in a thin part of the box, away from the marks.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex OnePoint MeasureTheory
open scoped Real NNReal ENNReal ComplexConjugate

namespace IGBlueprint.Lib.N11_4Rdg

open IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4R IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Fre
open IGBlueprint.Lib.N11_4FrW IGBlueprint.Lib.N11_4FrC

/-- A completed front lies in the hull and in a closed thin part of the box, for every domain. -/
theorem front_thin {J : Junction} (hJ : J.OK) {r₀ : ℝ} {K₁ U₀ S : Set Sph} (D : FreeDomain J r₀ K₁ U₀ S) :
    ∃ η : ℝ, 0 < η ∧ ∀ z : Curve, z.trace ⊆ closure half → z ∈ (J.box .free).F.startEvent →
      (J.box .free).F.small.follows ((J.box .free).F.box.fromW z) →
      z.trace ⊆ S ∪ (J.box .free).F.box.F '' {z : ℂ | z.re ∈ Icc (1 : ℝ) (9 / 2) ∧ |z.im| ≤ 1 - η} := by
  have hE := box_valid hJ
  obtain ⟨η, hη, hn, hp, -⟩ := (hJ.models.midInner J.i).corridor
  refine ⟨η, hη.1, fun z hzh hst hsm => ?_⟩
  refine (trace_cut hE _).trans (union_subset_union ?_ ?_)
  · exact front_hull hJ D hst ((toW_sub hE _).trans hzh)
  · obtain ⟨t, ⟨ht0, ht1, -⟩, h⟩ := hsm
    change (J.mid J.i).small.n = 1 at hn
    have h0 := h 0 (by show 0 < (J.mid J.i).small.n; rw [hn]; exact Nat.one_pos)
    have ht1' : t 1 = 1 := by
      have : t (J.mid J.i).small.n = 1 := ht1
      rwa [hn] at this
    rw [zero_add, ht0, ht1', StrongMarkov.part_zero_one'] at h0
    refine h0.trans ?_
    show (J.mid J.i).small.patch 0 ⊆ _
    rw [hp]
    exact image_mono fun z hz => ⟨⟨hz.1.1.le, hz.1.2.le⟩, hz.2.le⟩

/-- **R6: the marks lie in `[δ, δ⁻¹]` and away from the completed fronts, with `δ` chosen before the domain.** -/
theorem markStepU : MarkStepU := by
  intro J hJ r₀ K₁ U₀ S D r
  have hE := box_valid hJ
  obtain ⟨η, hη, hthin⟩ := front_thin hJ D
  set E := (J.box .free).F.box with hEd
  set Mc : Set ℂ := {z : ℂ | z.re ∈ Icc (1 : ℝ) (9 / 2) ∧ |z.im| ≤ 1 - η} with hMc
  have hMf : Mc ⊆ EndBox.frame := fun z hz =>
    ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, by linarith [hz.2]⟩
  have hMk : IsCompact Mc := by
    have h1 : IsClosed Mc := (isClosed_Icc.preimage Complex.continuous_re).inter
      (isClosed_le (Complex.continuous_im.abs) continuous_const)
    have h2 := N11_4Cut.isCompact_frame.inter_right h1
    rwa [inter_eq_self_of_subset_right hMf] at h2
  set M : Set Sph := E.F '' Mc with hM
  have hMcl : IsClosed M := (hMk.image_of_continuousOn (hE.1.mono hMf)).isClosed
  set W2 : Set Sph := {E.F ⟨r₀, 5 / 4⟩, E.F ⟨r₀, -(5 / 4)⟩} with hW2
  have hfr : ∀ y : ℝ, |y| < 8 / 5 → (⟨r₀, y⟩ : ℂ) ∈ EndBox.frame := fun y hy => wall_frame D (hy.le.trans (by norm_num))
  have hwh : ∀ y : ℝ, |y| < 8 / 5 → E.F ⟨r₀, y⟩ ∈ closure half := fun y hy =>
    subset_closure (frame_half hE (hfr y hy))
  have hwS : ∀ y : ℝ, |y| < 8 / 5 → E.F ⟨r₀, y⟩ ∉ S := fun y hy h =>
    disjoint_left.1 D.hull_off h (wall_mem hJ D hy).2.1
  have hWy : ∀ p ∈ W2, ∃ y : ℝ, |y| = 5 / 4 ∧ p = E.F ⟨r₀, y⟩ := by
    rintro p (h | h)
    · exact ⟨5 / 4, by norm_num, h⟩
    · exact ⟨-(5 / 4), by norm_num, h⟩
  have hW2k : IsCompact W2 := (toFinite W2).isCompact
  -- the three margins in the box
  obtain ⟨ε1, hε1, H1⟩ := sep (A := {E.F ⟨r₀, 0⟩}) (O := W2ᶜ) isCompact_singleton
    (singleton_subset_iff.2 (hwh 0 (by norm_num))) hW2k.isClosed.isOpen_compl (singleton_subset_iff.2 fun h => by
      obtain ⟨y, hy, e⟩ := hWy _ h
      have h1 := hE.2.1 (hfr 0 (by norm_num)) (hfr y (by rw [hy]; norm_num)) e
      have h2 : (0 : ℝ) = y := congrArg Complex.im h1
      rw [← h2] at hy
      norm_num at hy)
  obtain ⟨ε2, hε2, H2⟩ := sep (A := {E.F ⟨r₀, 0⟩}) (O := Sᶜ) isCompact_singleton
    (singleton_subset_iff.2 (hwh 0 (by norm_num))) D.hull.isClosed.isOpen_compl
    (singleton_subset_iff.2 (hwS 0 (by norm_num)))
  obtain ⟨ε3, hε3, H3⟩ := sep (A := W2) (O := (S ∪ M)ᶜ) hW2k (by
      intro p hp
      obtain ⟨y, hy, rfl⟩ := hWy p hp
      exact hwh y (by rw [hy]; norm_num))
    (D.hull.isClosed.union hMcl).isOpen_compl (by
      rintro p hp hp'
      obtain ⟨y, hy, rfl⟩ := hWy p hp
      have hy' : |y| < 8 / 5 := by rw [hy]; norm_num
      rcases hp' with h | ⟨z, hz, e⟩
      · exact hwS y hy' h
      · have h1 : z = ⟨r₀, y⟩ := hE.2.1 (hMf hz) (hfr y hy') e
        have h2 := hz.2
        rw [h1] at h2
        have h3 : |y| ≤ 1 - η := h2
        rw [hy] at h3
        linarith)
  set ε := min ε1 (min ε2 ε3) with hεd
  have hε : 0 < ε := lt_min hε1 (lt_min hε2 hε3)
  have l1 : ε ≤ ε1 := min_le_left _ _
  have l2 : ε ≤ ε2 := (min_le_right _ _).trans (min_le_left _ _)
  have l3 : ε ≤ ε3 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨δ₁, hδ₁, HM⟩ := wall_modulus hJ D r hε
  -- the constants
  set c := min (δ₁ / 4) 1 with hcd
  set R := max (4 / δ₁ ^ 2) 1 with hRd
  have hc : 0 < c := lt_min (by positivity) one_pos
  have hR : 1 ≤ R := le_max_right _ _
  set L := 9 * R ^ 3 / c ^ 2 with hL
  have hL0 : 0 < L := by positivity
  set δ := min 1 (min (δ₁ ^ 2 / 8) (δ₁ / L)) with hδd
  have hδ : 0 < δ := lt_min one_pos (lt_min (by positivity) (by positivity))
  have d1 : δ ≤ 1 := min_le_left _ _
  have d2 : δ ≤ δ₁ ^ 2 / 8 := (min_le_right _ _).trans (min_le_left _ _)
  have d3 : δ ≤ δ₁ / L := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨δ, hδ, fun U a b hUs hUi C hb1 => ?_⟩
  obtain ⟨z₁, hz1, e1⟩ := exists_base D hUi C
  have HM' := HM U a b hUs hUi C z₁ hz1 e1
  have hcl : ∀ {u : Sph}, u ∈ closure half → a.f u ∈ closure half := fun hu => f_closure C.good hu
  have hpolecl : pole ∈ closure half := by
    have := Ez_mem (ζ := I) I_im_pos.le (x := 1) (by simp)
    rwa [Ez_one] at this
  have hgoal : a.f pole = E.F ⟨r₀, 0⟩ := C.goal.trans D.launch
  have h0S : a.f (realPt 0) ∈ S := by
    have e0 : (pt 0 : Sph) = realPt 0 := by simp [realPt]
    have h : a.f (pt 0) = J.e.turn (pt 0) :=
      C.launch.trans (congrArg (fun e => End.turn e (pt 0)) (hJ.models.midBox J.i).side)
    rw [← e0, h]
    exact D.base
  have hmk : ∀ s : Side, a.f (realPt (s.sign * b s)) ∈ W2 := C.mark
  -- the separations in the disc
  have s1 : ∀ s : Side, δ₁ ≤ ‖mob z₁ (realPt (s.sign * b s)) - 1‖ := by
    intro s
    by_contra! h
    rw [norm_sub_rev, ← mob_pole (ζ := z₁)] at h
    have h1 := HM' 0 (by norm_num) pole hpolecl hgoal _ (line_cl _) h
    rw [norm_sub_rev, hgoal] at h1
    exact H1 _ (mem_singleton _) _ (hcl (line_cl _)) (h1.trans l1) (hmk s)
  have s2 : δ₁ ≤ ‖mob z₁ (realPt 0) - 1‖ := by
    by_contra! h
    rw [norm_sub_rev, ← mob_pole (ζ := z₁)] at h
    have h1 := HM' 0 (by norm_num) pole hpolecl hgoal _ (line_cl _) h
    rw [norm_sub_rev, hgoal] at h1
    exact H2 _ (mem_singleton _) _ (hcl (line_cl _)) (h1.trans l2) h0S
  have s3 : ∀ (s : Side) (v : Sph), v ∈ closure half → a.f v ∈ S ∪ M →
      δ₁ ≤ ‖mob z₁ (realPt (s.sign * b s)) - mob z₁ v‖ := by
    intro s v hv hvS
    by_contra! h
    obtain ⟨y, hy, e⟩ := hWy _ (hmk s)
    have h1 := HM' y hy.le _ (line_cl _) e v hv h
    rw [norm_sub_rev] at h1
    exact H3 _ (hmk s) _ (hcl hv) (h1.trans l3) hvS
  have hsr : (Side.right).sign * b .right = 1 := by rw [hb1]; simp [Side.sign]
  have hsl : (Side.left).sign * b .left = -b .left := by simp [Side.sign]
  obtain ⟨c1, c2, c3, c4⟩ := marks_calc hz1 (C.pos .left) hδ₁ s2 (hsr ▸ s1 .right) (hsl ▸ s1 .left)
    (hsr ▸ s3 .right _ (line_cl 0) (Or.inl h0S)) (hsl ▸ s3 .left _ (line_cl 0) (Or.inl h0S))
  refine ⟨fun s => ?_, fun k hk _ hst hsm s => ?_⟩
  · cases s
    · refine ⟨d2.trans c3, c4.trans ?_⟩
      rw [le_inv_comm₀ (by positivity) hδ, inv_div]
      exact d2
    · rw [hb1]
      exact ⟨d1, (one_le_inv₀ hδ).2 d1⟩
  · have hch : k.trace ⊆ closure half := hk.2.2
    have htr : (k.map a.f).trace = a.f '' k.trace := N53_2Fin.trace_map_on (C.good.2.1.2.mono hch)
    have hzS := hthin (k.map a.f) (by
      rw [htr]
      rintro _ ⟨u, hu, rfl⟩
      exact hcl (hch hu)) hst hsm
    refine disjoint_left.2 fun u hu hub => ?_
    have h1 := s3 s u (hch hu) (hzS (htr ▸ mem_image_of_mem _ hu))
    have h2 := mob_mod_of hc (min_le_right _ _) hR ((min_le_left _ _).trans c1) (c2.trans (le_max_left _ _))
      (line_cl (s.sign * b s)) (hch hu)
    have h3 : sdist (realPt (s.sign * b s)) u < δ := hub
    have h4 : L * sdist (realPt (s.sign * b s)) u < δ₁ := by
      calc _ < L * δ := mul_lt_mul_of_pos_left h3 hL0
        _ ≤ L * (δ₁ / L) := mul_le_mul_of_nonneg_left d3 hL0.le
        _ = δ₁ := mul_div_cancel₀ _ hL0.ne'
    linarith

#print axioms markStepU

end IGBlueprint.Lib.N11_4Rdg
