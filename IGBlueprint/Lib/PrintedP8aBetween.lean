/-
Copyright (c) 2026 InteractingSLE contributors. All rights reserved.
-/
import IGBlueprint.Lib.PrintedP8aBetweenDisc
import IGBlueprint.Lib.PrintedP8aDisc

/-!
# The components between two lines of the half plane

Two good lines whose common points come after a first one, each keeping to one side of the other
from then on, bound components between them with only finitely many exceptional prime ends.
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
open IGBlueprint.PrintedIV.ArcPocket (DiscArc exists_halfDisc isArcFrom_sub exists_arc_extend)

namespace IGBlueprint.PrintedIV.P8a

/-! ## Parts of arcs -/

/-- A connected part of an arc contains the part of the arc between any two of its points. -/
theorem arc_between_subset {g : ℝ → ℂ} (hc : ContinuousOn g (Icc 0 1))
    (hi : InjOn g (Icc 0 1)) {K : Set ℂ} (hK : IsPreconnected K) (hKg : K ⊆ g '' Icc 0 1)
    {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) (haK : g a ∈ K)
    (hbK : g b ∈ K) : g '' Icc a b ⊆ K := by
  set h : Icc (0 : ℝ) 1 → ℂ := (Icc (0 : ℝ) 1).domRestrict g with hh
  have hemb : IsEmbedding h := (hc.domRestrict.isClosedEmbedding hi.injective).isEmbedding
  have hpre : IsPreconnected (h ⁻¹' K) := by
    rw [← hemb.isInducing.isPreconnected_image,
      image_preimage_eq_of_subset (by rw [hh, range_domRestrict]; exact hKg)]
    exact hK
  have h2 : IsPreconnected (Subtype.val '' (h ⁻¹' K)) :=
    hpre.image _ continuous_subtype_val.continuousOn
  have h3 := h2.Icc_subset (a := a) (b := b) ⟨⟨a, ha⟩, haK, rfl⟩ ⟨⟨b, hb⟩, hbK, rfl⟩
  rintro _ ⟨u, hu, rfl⟩
  obtain ⟨v, hv, e⟩ := h3 hu
  rw [← e]
  exact hv

/-- The initial part of a line is the initial part of its arc in the disc. -/
theorem discArc_initial {η : ℝ≥0 → ℂ} {ζ : ℝ≥0∞} {x : ℝ} {g : ℝ → ℂ} (hη : GoodLine η ζ x)
    (hg : DiscArc g) (hg0 : g 0 = cayley x)
    (hge : arc g = cayley '' trace η ζ ∪ {w | w = 1 ∧ ζ = ⊤}) {s : ℝ≥0} (hs : (s : ℝ≥0∞) ≤ ζ) :
    ∃ a ∈ Icc (0 : ℝ) 1, g a = cayley (η s) ∧ g '' Icc 0 a = cayley '' (η '' Iic s) := by
  have him : ∀ t ≤ s, 0 ≤ (η t).im := fun t ht => hη.im_nonneg (le_life ht hs)
  have htr : cayley '' (η '' Iic s) ⊆ arc g := by
    rw [hge]
    refine (image_mono ?_).trans subset_union_left
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨t, le_life ht hs, rfl⟩
  obtain ⟨a, ha, hga⟩ : cayley (η s) ∈ arc g :=
    htr (mem_image_of_mem _ (mem_image_of_mem _ self_mem_Iic))
  refine ⟨a, ha, hga, ?_⟩
  rcases eq_or_ne s 0 with rfl | hs0
  · have : a = 0 := hg.inj ha (left_mem_Icc.2 zero_le_one) (by rw [hga, hη.zero, hg0])
    rw [this, Icc_self, image_singleton, show Iic (0 : ℝ≥0) = {0} by ext; simp, image_singleton,
      image_singleton, hη.zero, hg0]
  have hs0' : (0 : ℝ) < s := by exact_mod_cast pos_iff_ne_zero.2 hs0
  set h : ℝ → ℂ := fun u => cayley (η (Real.toNNReal (u * s))) with hh
  have hτ : ∀ u ∈ Icc (0 : ℝ) 1, Real.toNNReal (u * s) ≤ s := fun u hu =>
    Real.toNNReal_le_iff_le_coe.2 (mul_le_of_le_one_left s.coe_nonneg hu.2)
  have hτv : ∀ u ∈ Icc (0 : ℝ) 1, (Real.toNNReal (u * s) : ℝ) = u * s := fun u hu =>
    Real.coe_toNNReal _ (mul_nonneg hu.1 s.coe_nonneg)
  have himg : h '' Icc 0 1 = cayley '' (η '' Iic s) := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨u, hu, rfl⟩
      exact mem_image_of_mem _ (mem_image_of_mem _ (hτ u hu))
    · rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      have htu : (t : ℝ) / s ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg t.coe_nonneg s.coe_nonneg, (div_le_one hs0').2 (by exact_mod_cast ht)⟩
      refine ⟨_, htu, ?_⟩
      show cayley (η (Real.toNNReal ((t : ℝ) / s * s))) = _
      rw [div_mul_cancel₀ _ hs0'.ne', Real.toNNReal_coe]
  have hhc : ContinuousOn h (Icc 0 1) := by
    intro u hu
    have h1 : ContinuousWithinAt (fun u : ℝ => η (Real.toNNReal (u * s))) (Icc 0 1) u :=
      (hη.cont.comp (continuous_real_toNNReal.comp (by fun_prop)).continuousOn
        (fun v hv => le_life (hτ v hv) hs)) u hu
    exact ContinuousAt.comp_continuousWithinAt (g := cayley)
      (cayley_continuousAt (him _ (hτ u hu))) h1
  have hhi : InjOn h (Icc 0 1) := by
    intro u hu v hv e
    have h1 := hη.inj (le_life (hτ u hu) hs) (le_life (hτ v hv) hs)
      (cayley_injOn (him _ (hτ u hu)) (him _ (hτ v hv)) e)
    have h2 := congrArg (fun q : ℝ≥0 => (q : ℝ)) h1
    simp only [hτv u hu, hτv v hv] at h2
    exact mul_right_cancel₀ hs0'.ne' h2
  have h0 : h 0 = g 0 := by simp [hh, hη.zero, hg0]
  have h1 : h 1 = g a := by simp [hh, hga]
  have I0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have I1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hsub : h '' Icc 0 1 ⊆ g '' Icc 0 1 := himg ▸ htr
  have hgh : g '' Icc 0 a ⊆ h '' Icc 0 1 :=
    arc_between_subset hg.cont hg.inj (isPreconnected_Icc.image _ hhc) hsub I0 ha
      ⟨0, I0, h0⟩ ⟨1, I1, h1⟩
  have hhg : h '' Icc 0 1 ⊆ g '' Icc 0 a :=
    arc_between_subset hhc hhi
      (isPreconnected_Icc.image _ (hg.cont.mono (Icc_subset_Icc_right ha.2))) hgh I0 I1
      ⟨0, left_mem_Icc.2 ha.1, h0.symm⟩ ⟨a, right_mem_Icc.2 ha.1, h1.symm⟩
  rw [← himg]
  exact Subset.antisymm hgh hhg

/-- The points of a line in the half plane are dense in its arc. -/
theorem arc_subset_closure_inter_ball {η : ℝ≥0 → ℂ} {ζ : ℝ≥0∞} {x : ℝ} {g : ℝ → ℂ}
    (hη : GoodLine η ζ x) (hge : arc g = cayley '' trace η ζ ∪ {w | w = 1 ∧ ζ = ⊤}) :
    arc g ⊆ closure (arc g ∩ ball 0 1) := fun p hp => by
  refine mem_closure_iff_nhds.2 fun V hV => ?_
  obtain ⟨b, hb, hbH, hbV⟩ := exists_cayley_mem_of_mem_arc hη hge hp hV
  exact ⟨cayley b, hbV, (cayley_mem_arc_iff hη hge hbH).2 hb, cayley_mem_ball' hbH⟩

/-! ## Sides near the circle -/

/-- A connected set of the closed disc off an arc which meets one side is not adherent to the
other one. -/
theorem disjoint_side {g : ℝ → ℂ} (hg : IsClosed (arc g)) {L R : Set ℂ} (hLo : IsOpen L)
    (hRo : IsOpen R) (hd : Disjoint L R) (hun : L ∪ R = ball 0 1 \ arc g) {S : Set ℂ}
    (hS : IsPreconnected S) (hSs : S ⊆ closedBall 0 1 \ arc g) (hne : (S ∩ R).Nonempty) :
    Disjoint S (closure L) := by
  have hLb : L ⊆ ball (0 : ℂ) 1 := fun w hw => (hun ▸ Or.inl hw : w ∈ ball 0 1 \ arc g).1
  have hRb : R ⊆ ball (0 : ℂ) 1 := fun w hw => (hun ▸ Or.inr hw : w ∈ ball 0 1 \ arc g).1
  have key : ∀ p ∈ closedBall (0 : ℂ) 1 \ arc g,
      p ∈ closure L ∧ p ∉ closure R ∨ p ∈ closure R ∧ p ∉ closure L := by
    intro p hp
    obtain ⟨ρ, hρ, hpc, hdis, hcl⟩ := exists_halfDisc hg hp.2
    have hmem : p ∈ closure (ball p ρ ∩ ball 0 1) := hcl ⟨mem_ball_self hρ, hp.1⟩
    have far : ∀ {M N : Set ℂ}, Disjoint M N → N ⊆ ball 0 1 → ball p ρ ∩ ball 0 1 ⊆ M →
        p ∉ closure N := by
      intro M N hMN hN hsub h
      obtain ⟨r, hr, hpr⟩ := Metric.mem_closure_iff.1 h ρ hρ
      exact disjoint_left.1 hMN (hsub ⟨mem_ball'.2 hpr, hN hr⟩) hr
    rcases hpc.subset_or_subset hLo hRo hd
      (fun w hw => hun ▸ ⟨hw.2, fun h => disjoint_left.1 hdis hw h⟩) with h | h
    · exact Or.inl ⟨closure_mono h hmem, far hd hRb h⟩
    · exact Or.inr ⟨closure_mono h hmem, far hd.symm hLb h⟩
  refine disjoint_left.2 fun p hpS hpL => ?_
  obtain ⟨q, hqS, hqR⟩ := hne
  have hcov : S ⊆ closure L ∪ closure R := fun w hw =>
    (key w (hSs hw)).imp And.left And.left
  obtain ⟨w, hwS, hwL, hwR⟩ := isPreconnected_closed_iff.1 hS _ _ isClosed_closure
    isClosed_closure hcov ⟨p, hpS, hpL⟩ ⟨q, hqS, subset_closure hqR⟩
  rcases key w (hSs hwS) with h | h
  · exact h.2 hwR
  · exact h.2 hwL

/-- A point of a second arc off the first one, away from where the second arc meets one side, is
not adherent to that side. -/
theorem not_mem_closure_side {g b : ℝ → ℂ} (hg : IsClosed (arc g)) {L R : Set ℂ}
    (hLo : IsOpen L) (hRo : IsOpen R) (hd : Disjoint L R) (hun : L ∪ R = ball 0 1 \ arc g)
    (hbc : arc b ⊆ closure (arc b ∩ ball 0 1)) {K : Set ℂ} (hK : IsClosed K)
    (hbR : arc b ∩ R ⊆ K) {p : ℂ} (hpb : p ∈ arc b) (hpK : p ∉ K) (hpg : p ∉ arc g) :
    p ∉ closure R := by
  obtain ⟨ρ, hρ, hpc, hdis, -⟩ := exists_halfDisc (q := p) (hg.union hK)
    (fun h => h.elim hpg hpK)
  obtain ⟨q, hqb, hpq⟩ := Metric.mem_closure_iff.1 (hbc hpb) ρ hρ
  rcases hpc.subset_or_subset hLo hRo hd
    (fun w hw => hun ▸ ⟨hw.2, fun h => disjoint_left.1 hdis hw (Or.inl h)⟩) with h | h
  · intro hc
    obtain ⟨r, hr, hpr⟩ := Metric.mem_closure_iff.1 hc ρ hρ
    have hrb : r ∈ ball (0 : ℂ) 1 := (hun ▸ Or.inr hr : r ∈ ball 0 1 \ arc g).1
    exact disjoint_left.1 hd (h ⟨mem_ball'.2 hpr, hrb⟩) hr
  · have hq : q ∈ ball p ρ ∩ ball 0 1 := ⟨mem_ball'.2 hpq, hqb.2⟩
    exact absurd (Or.inr (hbR ⟨hqb.1, h hq⟩)) (disjoint_left.1 hdis hq)

/-- The Cayley transform of the complement of a set of the half plane. -/
theorem image_cayley_sdiff {X S : Set ℂ} (h : ∀ a ∈ H, cayley a ∈ S ↔ a ∈ X) :
    cayley '' (H \ X) = ball 0 1 \ S := by
  refine Subset.antisymm ?_ fun w ⟨hw, hwS⟩ => ?_
  · rintro _ ⟨a, ha, rfl⟩
    exact ⟨cayley_mem_ball' ha.1, fun hc => ha.2 ((h a ha.1).1 hc)⟩
  · have hH : cayleyInv w ∈ H := QuantumZipper.CA.cayleyInv_mem_H hw
    refine ⟨cayleyInv w, ⟨hH, fun hc => hwS ?_⟩, cayley_inv_of_mem_ball hw⟩
    rw [← cayley_inv_of_mem_ball hw]
    exact (h _ hH).2 hc

/-! ## The splice -/

/-- **The splice.** `L`, `R` are the sides of the first line, and the second line meets `R` only
before the time `t₀` of the first common point. The initial part of the first arc followed by the
rest of the second, or one of the two arcs, contains the part of the second arc in `L`, stays off
`R`, and agrees with the second arc near the later common points. -/
theorem exists_splice {η η' : ℝ≥0 → ℂ} {ζ ζ' : ℝ≥0∞} {x y : ℝ} (hη : GoodLine η ζ x)
    (hη' : GoodLine η' ζ' y) {s₀ t₀ : ℝ≥0} (hs₀ : (s₀ : ℝ≥0∞) ≤ ζ) (ht₀ : (t₀ : ℝ≥0∞) ≤ ζ')
    (hstart : s₀ = 0 ∧ t₀ = 0 ∨ η s₀ = η' t₀)
    (hfirst : ∀ s t : ℝ≥0, (s : ℝ≥0∞) ≤ ζ → (t : ℝ≥0∞) ≤ ζ' → η s = η' t → s₀ ≤ s ∧ t₀ ≤ t)
    {L R : Set ℂ} (hS : Sides (trace η ζ) L R) (hBR : trace η' ζ' ∩ R ⊆ η' '' Iic t₀)
    {A B : ℝ → ℂ} (hA : DiscArc A) (hA0 : A 0 = cayley x)
    (hAe : arc A = cayley '' trace η ζ ∪ {w | w = 1 ∧ ζ = ⊤})
    (hB : DiscArc B) (hB0 : B 0 = cayley y)
    (hBe : arc B = cayley '' trace η' ζ' ∪ {w | w = 1 ∧ ζ' = ⊤}) :
    ∃ B' : ℝ → ℂ, DiscArc B' ∧ arc B' ⊆ arc A ∪ arc B ∧
      closure (cayley '' R) ∩ arc B' ⊆ arc A ∧ arc B ∩ cayley '' L ⊆ arc B' ∧
      ∀ p ∈ arc A, p ∈ arc B → (0 < t₀ → p ≠ cayley (η' t₀)) → ∃ r > 0, ∀ z ∈ ball p r,
        (z ∈ arc B' ↔ z ∈ arc B) ∧ (z ∈ arc B → z ∉ cayley '' R) := by
  have hmA : ∀ a ∈ H, cayley a ∈ arc A ↔ a ∈ trace η ζ := fun a ha =>
    cayley_mem_arc_iff hη hAe ha
  have hmB : ∀ a ∈ H, cayley a ∈ arc B ↔ a ∈ trace η' ζ' := fun a ha =>
    cayley_mem_arc_iff hη' hBe ha
  obtain ⟨hLo, hRo, hd, hun, -⟩ := sides_image hS hmA
  have hBc := arc_subset_closure_inter_ball hη' hBe
  have hRH : R ⊆ H := fun r hr => (hS.union ▸ Or.inr hr : r ∈ H \ trace η ζ).1
  have hRB : arc B ∩ cayley '' R ⊆ cayley '' (η' '' Iic t₀) := by
    rintro _ ⟨hw, r, hr, rfl⟩
    exact mem_image_of_mem _ (hBR ⟨(hmB r (hRH hr)).1 hw, hr⟩)
  have hoff : ∀ w ∈ cayley '' R, w ∈ ball (0 : ℂ) 1 ∧ w ∉ arc A := fun w hw =>
    (hun ▸ Or.inr hw : w ∈ ball 0 1 \ arc A)
  rcases (arc B ∩ cayley '' R).eq_empty_or_nonempty with he | ⟨w₁, hw₁B, hw₁R⟩
  · have hno : ∀ z ∈ arc B, z ∉ cayley '' R := fun z hz h =>
      (he ▸ ⟨hz, h⟩ : z ∈ (∅ : Set ℂ))
    refine ⟨B, hB, subset_union_right, fun w ⟨hwc, hwB⟩ => ?_, inter_subset_left,
      fun p _ _ _ => ⟨1, one_pos, fun z _ => ⟨Iff.rfl, hno z⟩⟩⟩
    by_contra hwA
    exact not_mem_closure_side hA.isClosed hLo hRo hd hun hBc isClosed_empty he.subset hwB
      (notMem_empty _) hwA hwc
  obtain ⟨b₀, hb₀, hBb, hBi⟩ := discArc_initial hη' hB hB0 hBe ht₀
  have ht0 : 0 < t₀ := pos_iff_ne_zero.2 fun h => by
    obtain ⟨_, ⟨t, ht, rfl⟩, e⟩ := hRB ⟨hw₁B, hw₁R⟩
    have : t = 0 := le_antisymm (h ▸ ht) zero_le
    rw [this, hη'.zero] at e
    have h1 := cayley_real_mem_sphere (z := (y : ℂ)) (ofReal_im y)
    have h2 := (hoff _ hw₁R).1
    rw [← e] at h2
    exact (mem_ball.1 h2).ne (mem_sphere.1 h1)
  have heq : η s₀ = η' t₀ := hstart.resolve_left fun h => ht0.ne' h.2
  have hAsub : cayley '' (η '' Iic s₀) ⊆ arc A := by
    rw [hAe]
    refine (image_mono ?_).trans subset_union_left
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨t, le_life ht hs₀, rfl⟩
  have hp₀A : B b₀ ∈ arc A := by
    rw [hBb, ← heq]
    exact hAsub (mem_image_of_mem _ (mem_image_of_mem _ self_mem_Iic))
  -- a common point is the image of a common point of the half plane
  have hcommon : ∀ s ≤ s₀, cayley (η s) ∈ arc B → cayley (η s) = B b₀ := by
    intro s hs h
    have hsz := le_life hs hs₀
    have hne1 : cayley (η s) ≠ 1 :=
      QuantumZipper.CA.cayley_ne_one (im_nonneg_add_I (hη.im_nonneg hsz))
    rw [hBe] at h
    rcases h with ⟨_, ⟨t, ht, rfl⟩, e⟩ | ⟨e, -⟩
    · have h1 : η s = η' t := (cayley_injOn (hη'.im_nonneg ht) (hη.im_nonneg hsz) e).symm
      rw [hBb, ← heq, le_antisymm hs (hfirst s t hsz ht h1).1]
    · exact absurd e hne1
  have hoffA : ∀ b ∈ Ico 0 b₀, B b ∉ arc A := by
    intro b hb h
    have hbI : b ∈ Icc (0 : ℝ) 1 := ⟨hb.1, hb.2.le.trans hb₀.2⟩
    obtain ⟨_, ⟨t, ht, rfl⟩, e⟩ : B b ∈ cayley '' (η' '' Iic t₀) :=
      hBi ▸ mem_image_of_mem _ ⟨hb.1, hb.2.le⟩
    have htz := le_life ht ht₀
    rw [hAe] at h
    rcases h with ⟨_, ⟨s, hs, rfl⟩, e'⟩ | ⟨e', -⟩
    · have h1 : η s = η' t := cayley_injOn (hη.im_nonneg hs) (hη'.im_nonneg htz) (e'.trans e.symm)
      have h2 : t = t₀ := le_antisymm ht (hfirst s t hs htz h1).2
      refine hb.2.ne (hB.inj hbI hb₀ ?_)
      rw [hBb, ← e, h2]
    · exact QuantumZipper.CA.cayley_ne_one (im_nonneg_add_I (hη'.im_nonneg htz)) (e.trans e')
  have hS₀L : Disjoint (B '' Ico 0 b₀) (cayley '' L) := by
    refine Disjoint.mono_right subset_closure (disjoint_side hA.isClosed hLo hRo hd hun
      (isPreconnected_Ico.image _ (hB.cont.mono fun b hb => ⟨hb.1, hb.2.le.trans hb₀.2⟩)) ?_ ?_)
    · rintro _ ⟨b, hb, rfl⟩
      exact ⟨hB.mem b ⟨hb.1, hb.2.le.trans hb₀.2⟩, hoffA b hb⟩
    · obtain ⟨b, hb, rfl⟩ : w₁ ∈ B '' Icc 0 b₀ := hBi ▸ hRB ⟨hw₁B, hw₁R⟩
      refine ⟨_, mem_image_of_mem _ ⟨hb.1, lt_of_le_of_ne hb.2 fun h => ?_⟩, hw₁R⟩
      exact (hoff _ hw₁R).2 (h ▸ hp₀A)
  have hK : ∀ w ∈ B '' Icc 0 b₀, w ∈ cayley '' L → False := by
    rintro _ ⟨b, hb, rfl⟩ hwL
    rcases hb.2.lt_or_eq with h | rfl
    · exact disjoint_left.1 hS₀L (mem_image_of_mem _ ⟨hb.1, h⟩) hwL
    · exact ((hun ▸ Or.inl hwL : B b ∈ ball 0 1 \ arc A)).2 hp₀A
  have hpK : ∀ p ∈ arc A, p ≠ B b₀ → p ∉ B '' Icc 0 b₀ := by
    rintro _ hpA hp ⟨b, hb, rfl⟩
    exact hoffA b ⟨hb.1, lt_of_le_of_ne hb.2 fun h => hp (h ▸ rfl)⟩ hpA
  have hp₀ : B b₀ = cayley (η' t₀) := hBb
  rcases hb₀.2.eq_or_lt with hb1 | hb1
  · refine ⟨A, hA, subset_union_left, inter_subset_right, fun w ⟨hwB, hwL⟩ => ?_,
      fun p hpA hpB hp => ?_⟩
    · exact (hK w (hb1 ▸ hwB) hwL).elim
    · exact absurd (hb1 ▸ hpB : p ∈ B '' Icc 0 b₀) (hpK p hpA (hp₀ ▸ hp ht0))
  obtain ⟨a₀, ha₀, hAa, hAi⟩ := discArc_initial hη hA hA0 hAe hs₀
  have hAB : B b₀ = A a₀ := by rw [hBb, hAa, heq]
  have I1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  obtain ⟨hq, hqa⟩ := isArcFrom_sub hB.cont hB.inj hb₀ I1 hb1.ne
  rw [hAB] at hq
  rw [uIcc_of_le hb₀.2] at hqa
  have hua : uIcc (0 : ℝ) a₀ = Icc 0 a₀ := uIcc_of_le ha₀.1
  have hbsub : Icc b₀ 1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_left hb₀.1
  have hmeet : ∀ w ∈ A '' Icc 0 a₀, w ∈ B '' Icc b₀ 1 → w = A a₀ := by
    intro w hw hwB
    obtain ⟨_, ⟨s, hs, rfl⟩, rfl⟩ : w ∈ cayley '' (η '' Iic s₀) := hAi ▸ hw
    exact (hcommon s hs (image_mono hbsub hwB)).trans hAB
  obtain ⟨r, hr, hra⟩ := exists_arc_extend hA.cont hA.inj (left_mem_Icc.2 zero_le_one) ha₀ hq
    (by rw [hua, hqa]; exact fun w hw => hmeet w hw.1 hw.2)
  rw [hua, hqa] at hra
  have hAs : A '' Icc 0 a₀ ⊆ arc A := image_mono (Icc_subset_Icc_right ha₀.2)
  have hBs : B '' Icc b₀ 1 ⊆ arc B := image_mono hbsub
  have hrs : arc r ⊆ arc A ∪ arc B := hra ▸ union_subset_union hAs hBs
  have hrD : DiscArc r := by
    refine ⟨hr.1, hr.2.1, fun t ht => ?_, hr.2.2.1 ▸ hA.left, hr.2.2.2 ▸ hB.right⟩
    rcases hrs (mem_image_of_mem r ht) with ⟨u, hu, e⟩ | ⟨u, hu, e⟩
    · exact e ▸ hA.mem u hu
    · exact e ▸ hB.mem u hu
  have htail : ∀ p ∈ arc B, p ∉ B '' Icc 0 b₀ → p ∈ B '' Icc b₀ 1 := by
    rintro _ ⟨b, hb, rfl⟩ h
    exact ⟨b, ⟨le_of_not_ge fun h' => h ⟨b, ⟨hb.1, h'⟩, rfl⟩, hb.2⟩, rfl⟩
  have hKc : IsClosed (B '' Icc 0 b₀) :=
    (isCompact_Icc.image_of_continuousOn (hB.cont.mono (Icc_subset_Icc_right hb₀.2))).isClosed
  refine ⟨r, hrD, hrs, ?_, ?_, ?_⟩
  · rintro w ⟨hwc, hw⟩
    rcases hra ▸ hw with h | ⟨b, hb, rfl⟩
    · exact hAs h
    by_contra hwA
    refine not_mem_closure_side hA.isClosed hLo hRo hd hun hBc hKc
      (by rw [hBi]; exact hRB) (hBs (mem_image_of_mem _ hb)) ?_ hwA hwc
    rintro ⟨c, hc, e⟩
    have : c = b := hB.inj ⟨hc.1, hc.2.trans hb₀.2⟩ (hbsub hb) e
    have hbb : b = b₀ := le_antisymm (this ▸ hc.2) hb.1
    exact hwA (hbb ▸ hp₀A)
  · rintro w ⟨hwB, hwL⟩
    rw [hra]
    exact Or.inr (htail w hwB fun h => hK w h hwL)
  · intro p hpA hpB hp
    have hpp : p ≠ B b₀ := hp₀ ▸ hp ht0
    have h1 : p ∉ B '' Icc 0 b₀ := hpK p hpA hpp
    have h2 : p ∉ A '' Icc 0 a₀ := fun h => hpp ((hmeet p h (htail p hpB h1)).trans hAB.symm)
    have hAc : IsClosed (A '' Icc 0 a₀) :=
      (isCompact_Icc.image_of_continuousOn (hA.cont.mono (Icc_subset_Icc_right ha₀.2))).isClosed
    obtain ⟨ρ, hρ, hsub⟩ := Metric.isOpen_iff.1 (hKc.union hAc).isOpen_compl p
      (fun h => h.elim h1 h2)
    refine ⟨ρ, hρ, fun z hz => ?_⟩
    have hz1 : z ∉ B '' Icc 0 b₀ := fun h => hsub hz (Or.inl h)
    have hz2 : z ∉ A '' Icc 0 a₀ := fun h => hsub hz (Or.inr h)
    refine ⟨⟨fun h => ?_, fun h => ?_⟩, fun h hzR => ?_⟩
    · rcases hra ▸ h with h | h
      · exact absurd h hz2
      · exact hBs h
    · rw [hra]
      exact Or.inr (htail z h hz1)
    · exact hz1 (hBi ▸ hRB ⟨h, hzR⟩)

end IGBlueprint.PrintedIV.P8a

namespace IGBlueprint.PrintedIV

open P8a

/-- **The components between two lines.** Every common point of the two lines comes after the
first one, and each line meets the far side of the other only before it. Then a component in `LA`
and in `RB` has finitely many exceptional prime ends. -/
theorem between_finite_exceptional_ends {η η' : ℝ≥0 → ℂ} {ζ ζ' : ℝ≥0∞} {x y : ℝ}
    (hη : GoodLine η ζ x) (hη' : GoodLine η' ζ' y) {s₀ t₀ : ℝ≥0} (hs₀ : (s₀ : ℝ≥0∞) ≤ ζ)
    (ht₀ : (t₀ : ℝ≥0∞) ≤ ζ') (hstart : s₀ = 0 ∧ t₀ = 0 ∨ η s₀ = η' t₀)
    (hfirst : ∀ s t : ℝ≥0, (s : ℝ≥0∞) ≤ ζ → (t : ℝ≥0∞) ≤ ζ' → η s = η' t → s₀ ≤ s ∧ t₀ ≤ t)
    {LA RA LB RB : Set ℂ} (hA : Sides (trace η ζ) LA RA) (hB : Sides (trace η' ζ') LB RB)
    (hAB : trace η ζ ∩ LB ⊆ η '' Iic s₀) (hBA : trace η' ζ' ∩ RA ⊆ η' '' Iic t₀)
    {z₀ : ℂ} (hzA : z₀ ∈ LA) (hzB : z₀ ∈ RB) {f : ℂ → ℂ} (hf : IsConformalBijection f (ball 0 1)
      (connectedComponentIn (H \ (trace η ζ ∪ trace η' ζ')) z₀)) :
    ∃ E : Set ℂ, E.Finite ∧ ∀ q ∈ sphere (0 : ℂ) 1, q ∉ E →
      ∃ p : ℂ, Tendsto f (𝓝[ball 0 1] q) (𝓝 p) ∧
        ((p ∈ trace η' ζ' ∪ {z : ℂ | z.im = 0} ∧ ∃ r > 0, trace η ζ ∩ ball p r ⊆ trace η' ζ') ∨
          (p ∈ trace η ζ ∪ {z : ℂ | z.im = 0} ∧
            ∃ r > 0, trace η' ζ' ∩ ball p r ⊆ trace η ζ)) := by
  obtain ⟨gA, hgA, hgA0, hgAe⟩ := exists_discArc hη
  obtain ⟨gB, hgB, hgB0, hgBe⟩ := exists_discArc hη'
  have hmA : ∀ a ∈ H, cayley a ∈ arc gA ↔ a ∈ trace η ζ := fun a ha =>
    cayley_mem_arc_iff hη hgAe ha
  have hmB : ∀ a ∈ H, cayley a ∈ arc gB ↔ a ∈ trace η' ζ' := fun a ha =>
    cayley_mem_arc_iff hη' hgBe ha
  obtain ⟨hLAo, hRAo, hLRA, hLRAu, -⟩ := sides_image hA hmA
  have hAR := (sides_image hA.symm hmA).2.2.2.2
  obtain ⟨hLBo, hRBo, hLRB, hLRBu, hBL⟩ := sides_image hB hmB
  obtain ⟨B', hB', hB's, hB'R, hB'L, hloc1⟩ :=
    exists_splice hη hη' hs₀ ht₀ hstart hfirst hA hBA hgA hgA0 hgAe hgB hgB0 hgBe
  obtain ⟨A', hA', hA's, hA'L, hA'R, hloc2⟩ :=
    exists_splice hη' hη ht₀ hs₀ (hstart.imp And.symm Eq.symm)
      (fun t s ht hs h => (hfirst s t hs ht h.symm).symm) hB.symm hAB hgB hgB0 hgBe hgA hgA0 hgAe
  have hz₀H : z₀ ∈ H \ trace η ζ := hA.union ▸ Or.inl hzA
  have hz₀B : z₀ ∈ H \ trace η' ζ' := hB.union ▸ Or.inr hzB
  have hz₀ : z₀ ∈ H \ (trace η ζ ∪ trace η' ζ') :=
    ⟨hz₀H.1, fun h => h.elim hz₀H.2 hz₀B.2⟩
  have himg : cayley '' (H \ (trace η ζ ∪ trace η' ζ')) = ball 0 1 \ (arc gA ∪ arc gB) :=
    image_cayley_sdiff fun a ha => or_congr (hmA a ha) (hmB a ha)
  have hloc : ∀ p ∈ arc gA, p ∈ arc gB → p ≠ cayley (η s₀) → ∃ r > 0, ∀ z ∈ ball p r,
      (z ∈ arc A' ↔ z ∈ arc gA) ∧ (z ∈ arc B' ↔ z ∈ arc gB) ∧
        (z ∈ arc gB → z ∉ cayley '' RA) ∧ (z ∈ arc gA → z ∉ cayley '' LB) := by
    intro p hpA hpB hp
    obtain ⟨r₁, hr₁, h1⟩ := hloc1 p hpA hpB fun ht => by
      rcases hstart with h | h
      · exact absurd h.2 ht.ne'
      · exact h ▸ hp
    obtain ⟨r₂, hr₂, h2⟩ := hloc2 p hpB hpA fun _ => hp
    refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun z hz => ?_⟩
    have hz1 := h1 z (ball_subset_ball (min_le_left _ _) hz)
    have hz2 := h2 z (ball_subset_ball (min_le_right _ _) hz)
    exact ⟨hz2.1, hz1.1, hz1.2, hz2.2⟩
  obtain ⟨J, hJ, hD, F, hF, hgood⟩ :=
    exists_finite_exceptional_between hgA hgB hA' hB' hLAo hRAo hLRA hLRAu hAR hLBo hRBo hLRB
      hLRBu hBL (arc_subset_closure_inter_ball hη hgAe) (arc_subset_closure_inter_ball hη' hgBe)
      hB's hB'R hB'L (hA's.trans (union_comm _ _).subset) hA'L hA'R hloc
      (z := cayley z₀) (himg ▸ mem_image_of_mem _ hz₀) (mem_image_of_mem _ hzA)
      (mem_image_of_mem _ hzB)
  have hCH : connectedComponentIn (H \ (trace η ζ ∪ trace η' ζ')) z₀ ⊆ H :=
    (connectedComponentIn_subset _ _).trans sdiff_subset
  refine carry_back hη.trace_subset_im hη'.trace_subset_im hgAe hgBe hCH
    ⟨z₀, mem_connectedComponentIn hz₀⟩ hJ ?_ hF hgood hf
  rw [image_cayley_component sdiff_subset hz₀, himg, hD]

end IGBlueprint.PrintedIV
