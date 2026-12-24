/-
Copyright (c) 2026 InteractingSLE contributors. All rights reserved.
-/
import IGBlueprint.Lib.PrintedP8aBetween
import IGBlueprint.Lib.PrintedP8aEnds

/-!
# A line and the initial piece of another one

The initial piece of a line which meets a second line only at its tip, together with the second
line, bounds components with only finitely many exceptional prime ends.
-/

set_option autoImplicit false

noncomputable section

open Set Filter Topology Metric Complex Bornology Function
open scoped NNReal ENNReal
open QuantumZipper (H Hbar)
open QuantumZipper.CA (cayley cayleyInv)
open SupercriticalConformalCovariance (IsConformalBijection)
open InteractingSLE InteractingSLE.Foundations.ThetaCurve
open InteractingSLE.WangWu (jordanIn jordanOut)
open LQGMetric.JordanMap (IsJordanCurve)
open IGBlueprint.PrintedIV.ArcPocket (DiscArc isArcFrom_sub exists_arc_extend arc_pocket
  two_arc_pocket)

namespace IGBlueprint.PrintedIV

open P8a

/-- **A line and the initial piece of another one** which meets it only at its tip. Every component of
the complement has finitely many exceptional prime ends. -/
theorem slit_finite_exceptional_ends {η η' : ℝ≥0 → ℂ} {ζ ζ' : ℝ≥0∞} {x y : ℝ}
    (hη : GoodLine η ζ x) (hη' : GoodLine η' ζ' y) {s₀ : ℝ≥0} (hs₀ : (s₀ : ℝ≥0∞) ≤ ζ)
    (hmeet : η '' Iic s₀ ∩ trace η' ζ' = {η s₀}) {z₀ : ℂ}
    (hz₀ : z₀ ∈ H \ (η '' Iic s₀ ∪ trace η' ζ')) {f : ℂ → ℂ}
    (hf : IsConformalBijection f (ball 0 1)
      (connectedComponentIn (H \ (η '' Iic s₀ ∪ trace η' ζ')) z₀)) :
    ∃ E : Set ℂ, E.Finite ∧ ∀ q ∈ sphere (0 : ℂ) 1, q ∉ E →
      ∃ p : ℂ, Tendsto f (𝓝[ball 0 1] q) (𝓝 p) ∧
        ((p ∈ trace η' ζ' ∪ {z : ℂ | z.im = 0} ∧
            ∃ r > 0, η '' Iic s₀ ∩ ball p r ⊆ trace η' ζ') ∨
          (p ∈ η '' Iic s₀ ∪ {z : ℂ | z.im = 0} ∧
            ∃ r > 0, trace η' ζ' ∩ ball p r ⊆ η '' Iic s₀)) := by
  obtain ⟨gA, hgA, hgA0, hgAe⟩ := exists_discArc hη
  obtain ⟨gB, hgB, hgB0, hgBe⟩ := exists_discArc hη'
  obtain ⟨a₀, ha₀, hAa, hAi⟩ := discArc_initial hη hgA hgA0 hgAe hs₀
  have hIim : η '' Iic s₀ ⊆ {z : ℂ | 0 ≤ z.im} := by
    rintro _ ⟨t, ht, rfl⟩
    exact hη.im_nonneg (le_life ht hs₀)
  set gI : ℝ → ℂ := fun u => gA (a₀ * u) with hgI
  have hgIa : arc gI = gA '' Icc 0 a₀ := by
    show (fun u => gA (a₀ * u)) '' Icc 0 1 = _
    rw [← image_image gA (fun u => a₀ * u), image_mul_left_Icc ha₀.1 zero_le_one, mul_zero,
      mul_one]
  have hgIe : arc gI = cayley '' (η '' Iic s₀) ∪ {w | w = 1 ∧ (s₀ : ℝ≥0∞) = ⊤} := by
    have e : {w : ℂ | w = 1 ∧ (s₀ : ℝ≥0∞) = ⊤} = ∅ := by ext w; simp
    rw [e, union_empty, hgIa, hAi]
  have hmI : ∀ a ∈ H, cayley a ∈ arc gI ↔ a ∈ η '' Iic s₀ := by
    intro a ha
    rw [hgIa, hAi]
    refine ⟨?_, mem_image_of_mem _⟩
    rintro ⟨b, hb, e⟩
    exact cayley_injOn (hIim hb) (le_of_lt (show 0 < a.im from ha)) e ▸ hb
  have hmB : ∀ a ∈ H, cayley a ∈ arc gB ↔ a ∈ trace η' ζ' := fun a ha =>
    cayley_mem_arc_iff hη' hgBe ha
  -- the slit meets the arc of the second line only at its tip
  have hmeet' : ∀ w ∈ arc gI, w ∈ arc gB → w = gA a₀ := by
    intro w hwI hwB
    rw [hgIa, hAi] at hwI
    obtain ⟨b, hb, rfl⟩ := hwI
    rw [hgBe] at hwB
    rcases hwB with ⟨c, hc, e⟩ | ⟨e, -⟩
    · have hbc : c = b := cayley_injOn (hη'.trace_subset_im hc) (hIim hb) e
      have : b ∈ ({η s₀} : Set ℂ) := hmeet ▸ ⟨hb, hbc ▸ hc⟩
      rw [this, hAa]
    · exact absurd e (QuantumZipper.CA.cayley_ne_one (im_nonneg_add_I (hIim hb)))
  set z : ℂ := cayley z₀ with hz
  have himg : cayley '' (H \ (η '' Iic s₀ ∪ trace η' ζ')) = ball 0 1 \ (arc gI ∪ arc gB) :=
    image_cayley_sdiff fun a ha => or_congr (hmI a ha) (hmB a ha)
  have hzD : z ∈ ball 0 1 \ (arc gI ∪ arc gB) := himg ▸ mem_image_of_mem _ hz₀
  -- the component is a Jordan domain
  obtain ⟨J, hJ, hD, hJs⟩ : ∃ J : Set ℂ, IsJordanCurve J ∧
      connectedComponentIn (ball 0 1 \ (arc gI ∪ arc gB)) z = jordanIn J ∧
      J ⊆ arc gI ∪ arc gB ∪ sphere 0 1 := by
    have hzB : z ∉ arc gB := fun h => hzD.2 (Or.inr h)
    have one : connectedComponentIn (ball 0 1 \ (arc gI ∪ arc gB)) z =
        connectedComponentIn (ball 0 1 \ arc gB) z → ∃ J : Set ℂ, IsJordanCurve J ∧
        connectedComponentIn (ball 0 1 \ (arc gI ∪ arc gB)) z = jordanIn J ∧
        J ⊆ arc gI ∪ arc gB ∪ sphere 0 1 := by
      intro he
      obtain ⟨c, d, k, hc, hcd, hd, -, hks, -, hJ, hD⟩ := arc_pocket hgB hzD.1 hzB
      refine ⟨_, hJ, he.trans hD, ?_⟩
      rintro w (h | h)
      · exact Or.inl (Or.inr (image_mono (Icc_subset_Icc hc hd) h))
      · exact Or.inr (hks h)
    rcases eq_or_ne s₀ 0 with h0 | h0
    · refine one (congrArg (fun X => connectedComponentIn X z) ?_)
      refine Subset.antisymm (sdiff_subset_sdiff_right subset_union_right)
        fun w hw => ⟨hw.1, fun h => h.elim (fun h => ?_) hw.2⟩
      rw [hgIa, hAi, h0, show Iic (0 : ℝ≥0) = {0} by ext; simp, image_singleton,
        image_singleton, hη.zero] at h
      have h1 := cayley_real_mem_sphere (z := (x : ℂ)) (ofReal_im x)
      rw [← mem_singleton_iff.1 h] at h1
      exact (mem_ball.1 hw.1).ne (mem_sphere.1 h1)
    have hs0 : 0 < s₀ := pos_iff_ne_zero.2 h0
    -- a point of the slit in the disc off the second arc
    obtain ⟨t, ht, htH⟩ : ∃ t ∈ Ioc 0 (s₀ / 2), η t ∈ H := by
      obtain ⟨t, ht, h⟩ := hη.fresh 0 (s₀ / 2) (half_pos hs0) (le_life (half_le_self zero_le) hs₀)
      exact ⟨t, ht, h.1⟩
    have hts : t < s₀ := ht.2.trans_lt (half_lt_self hs0)
    have hta : cayley (η t) ∈ gA '' Icc 0 a₀ :=
      hAi ▸ mem_image_of_mem _ (mem_image_of_mem _ hts.le)
    have htB : cayley (η t) ∉ arc gB := by
      intro h
      have h1 := (hmB _ htH).1 h
      have : η t ∈ ({η s₀} : Set ℂ) := hmeet ▸ ⟨mem_image_of_mem _ (show t ∈ Iic s₀ from hts.le), h1⟩
      exact hts.ne (hη.inj (le_life hts.le hs₀) hs₀ this)
    have ha0 : 0 < a₀ := by
      refine lt_of_le_of_ne ha₀.1 fun h => ?_
      obtain ⟨u, hu, e⟩ := hta
      have hu0 : u = 0 := le_antisymm (h ▸ hu.2) hu.1
      rw [hu0, hgA0] at e
      have h1 := cayley_real_mem_sphere (z := (x : ℂ)) (ofReal_im x)
      rw [e] at h1
      exact (mem_ball.1 (cayley_mem_ball' htH)).ne (mem_sphere.1 h1)
    have hoff : ∀ a ∈ Ico 0 a₀, gA a ∉ arc gB := by
      intro a ha h
      have haI : a ∈ Icc (0 : ℝ) 1 := ⟨ha.1, ha.2.le.trans ha₀.2⟩
      exact ha.2.ne (hgA.inj haI ha₀
        (hmeet' _ (hgIa ▸ mem_image_of_mem _ ⟨ha.1, ha.2.le⟩) h))
    set S : Set ℂ := gA '' Ico 0 a₀ with hSdef
    have hSp : IsPreconnected S :=
      isPreconnected_Ico.image _ (hgA.cont.mono fun a ha => ⟨ha.1, ha.2.le.trans ha₀.2⟩)
    have hSs : S ⊆ closedBall 0 1 \ arc gB := by
      rintro _ ⟨a, ha, rfl⟩
      exact ⟨hgA.mem a ⟨ha.1, ha.2.le.trans ha₀.2⟩, hoff a ha⟩
    have htS : cayley (η t) ∈ S := by
      obtain ⟨u, hu, e⟩ := hta
      refine ⟨u, ⟨hu.1, lt_of_le_of_ne hu.2 fun h => htB ?_⟩, e⟩
      rw [← e, h, hAa, hgBe]
      exact Or.inl (mem_image_of_mem _ (hmeet.symm.subset (mem_singleton (η s₀))).2)
    -- the side of the second arc away from the slit
    obtain ⟨M, N, hMo, hNo, hMN, hMNu, hNad, hNS⟩ : ∃ M N : Set ℂ, IsOpen M ∧ IsOpen N ∧
        Disjoint N M ∧ N ∪ M = ball 0 1 \ arc gB ∧ arc gB ∩ ball 0 1 ⊆ closure N ∧
        Disjoint S (closure N) := by
      obtain ⟨L, R, hS⟩ : ∃ L R, Sides (trace η' ζ') L R := by
        obtain ⟨E, hE, hEη, hEr, -⟩ := hη'.exists_proper
        exact ⟨_, _, sides_of_proper hη' hE hEη fun s hs => (hEr s hs).choose_spec.2.1⟩
      obtain ⟨hLo, hRo, hd, hun, hadL⟩ := sides_image hS hmB
      have hadR := (sides_image hS.symm hmB).2.2.2.2
      have h1 : cayley (η t) ∈ cayley '' L ∪ cayley '' R :=
        hun ▸ ⟨cayley_mem_ball' htH, htB⟩
      rcases h1 with h1 | h1
      · refine ⟨_, _, hLo, hRo, hd.symm, (union_comm _ _).trans hun, hadR, ?_⟩
        exact disjoint_side hgB.isClosed hRo hLo hd.symm ((union_comm _ _).trans hun) hSp hSs
          ⟨_, htS, h1⟩
      · refine ⟨_, _, hRo, hLo, hd, hun, hadL, ?_⟩
        exact disjoint_side hgB.isClosed hLo hRo hd hun hSp hSs ⟨_, htS, h1⟩
    -- the slit followed by the rest of the second arc
    obtain ⟨b₀, hb₀, hp⟩ : gA a₀ ∈ arc gB := by
      have h1 : η s₀ ∈ η '' Iic s₀ ∩ trace η' ζ' := hmeet ▸ rfl
      rw [hAa, hgBe]
      exact Or.inl (mem_image_of_mem _ h1.2)
    have hsl : uIcc (0 : ℝ) a₀ = Icc 0 a₀ := uIcc_of_le ha₀.1
    have I0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
    have I1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
    have hAs : gA '' Icc 0 a₀ = arc gI := hgIa.symm
    obtain ⟨r, hrD, hr1, hr2⟩ : ∃ r : ℝ → ℂ, DiscArc r ∧ arc gI ⊆ arc r ∧
        arc r ⊆ arc gI ∪ arc gB := by
      have mk : ∀ (r : ℝ → ℂ) (w : ℂ), IsArcFrom r (gA 0) w → w ∈ sphere (0 : ℂ) 1 →
          arc r ⊆ closedBall 0 1 → DiscArc r := fun r w hr hw hsub =>
        ⟨hr.1, hr.2.1, fun t ht => hsub (mem_image_of_mem r ht), hr.2.2.1 ▸ hgA.left,
          hr.2.2.2 ▸ hw⟩
      have hIb : arc gI ⊆ closedBall 0 1 := by
        rw [← hAs]
        rintro _ ⟨a, ha, rfl⟩
        exact hgA.mem a ⟨ha.1, ha.2.trans ha₀.2⟩
      have hBb : arc gB ⊆ closedBall 0 1 := by
        rintro _ ⟨a, ha, rfl⟩
        exact hgB.mem a ha
      rcases hb₀.2.eq_or_lt with hb1 | hb1
      · obtain ⟨h1, h2⟩ := isArcFrom_sub hgA.cont hgA.inj I0 ha₀ ha0.ne
        have hra : arc (fun s => gA (0 + (a₀ - 0) * s)) = arc gI := by rw [h2, hsl, hAs]
        refine ⟨_, mk _ _ h1 ?_ (hra ▸ hIb), hra.symm.subset, hra.subset.trans subset_union_left⟩
        rw [← hp, hb1]
        exact hgB.right
      · obtain ⟨hq, hqa⟩ := isArcFrom_sub hgB.cont hgB.inj hb₀ I1 hb1.ne
        rw [hp] at hq
        rw [uIcc_of_le hb₀.2] at hqa
        have hBs : gB '' Icc b₀ 1 ⊆ arc gB := image_mono (Icc_subset_Icc_left hb₀.1)
        obtain ⟨r, hr, hra⟩ := exists_arc_extend hgA.cont hgA.inj I0 ha₀ hq
          (by
            rw [hsl, hqa, hAs]
            exact fun w hw => hmeet' w hw.1 (hBs hw.2))
        rw [hsl, hqa, hAs] at hra
        have hsub : arc r ⊆ arc gI ∪ arc gB := hra ▸ union_subset_union_right _ hBs
        exact ⟨r, mk r _ hr hgB.right (hsub.trans (union_subset hIb hBb)),
          hra ▸ subset_union_left, hsub⟩
    have he : arc gB ∪ arc r = arc gI ∪ arc gB := by
      refine Subset.antisymm (union_subset subset_union_right hr2) ?_
      exact union_subset (hr1.trans subset_union_right) subset_union_left
    by_cases h1 : connectedComponentIn (ball 0 1 \ (arc gI ∪ arc gB)) z =
        connectedComponentIn (ball 0 1 \ arc gB) z
    · exact one h1
    have hNr : closure N ∩ arc r ⊆ arc gB := by
      rintro w ⟨hwN, hwr⟩
      by_contra hwB
      have hwI : w ∈ arc gI := (hr2 hwr).resolve_right hwB
      rw [← hAs] at hwI
      obtain ⟨a, ha, rfl⟩ := hwI
      refine disjoint_left.1 hNS ⟨a, ⟨ha.1, lt_of_le_of_ne ha.2 fun h => hwB ?_⟩, rfl⟩ hwN
      rw [h, ← hp]
      exact mem_image_of_mem _ hb₀
    obtain ⟨J, hJ, hD, hJs, -⟩ := two_arc_pocket hgB hrD hNo hMo hMN hMNu hNad hNr (z := z)
      (he.symm ▸ hzD) (by rwa [he])
    rw [he] at hD
    refine ⟨J, hJ, hD, hJs.trans (union_subset_union_left _ ?_)⟩
    exact he.subset
  have hCH : connectedComponentIn (H \ (η '' Iic s₀ ∪ trace η' ζ')) z₀ ⊆ H :=
    (connectedComponentIn_subset _ _).trans sdiff_subset
  refine carry_back hIim hη'.trace_subset_im hgIe hgBe hCH
    ⟨z₀, mem_connectedComponentIn hz₀⟩ hJ (F := {gA a₀}) ?_ (finite_singleton _)
    (fun p hp hpF => ?_) hf
  · refine (image_cayley_component sdiff_subset hz₀).trans ?_
    show connectedComponentIn (cayley '' (H \ (η '' Iic s₀ ∪ trace η' ζ'))) z = _
    rw [himg, hD]
  have hIc : IsClosed (arc gI) := hgIa ▸
    (isCompact_Icc.image_of_continuousOn (hgA.cont.mono (Icc_subset_Icc_right ha₀.2))).isClosed
  by_cases hpI : p ∈ arc gI
  · have hpB : p ∉ arc gB := fun h => hpF (hmeet' p hpI h)
    obtain ⟨ρ, hρ, hsub⟩ := Metric.isOpen_iff.1 hgB.isClosed.isOpen_compl p hpB
    exact Or.inr ⟨Or.inl hpI, ρ, hρ, fun w hw => absurd hw.1 (hsub hw.2)⟩
  · obtain ⟨ρ, hρ, hsub⟩ := Metric.isOpen_iff.1 hIc.isOpen_compl p hpI
    refine Or.inl ⟨?_, ρ, hρ, fun w hw => absurd hw.1 (hsub hw.2)⟩
    rcases hJs hp with (h | h) | h
    · exact absurd h hpI
    · exact Or.inl h
    · exact Or.inr h

end IGBlueprint.PrintedIV
