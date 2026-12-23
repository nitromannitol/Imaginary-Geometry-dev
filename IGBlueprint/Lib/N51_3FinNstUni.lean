import IGBlueprint.Lib.N51_3FinOrd
import IGBlueprint.Lib.N49_2FinPro
import IGBlueprint.Lib.N36_2FinBlo

/-!
# A curve whose parts in large domains have blocks

`uni_of_charts`: let each compact part of the half-plane be in a domain in which the curve is one block, the image of a filling with blocks. Then
the curve visits each component of the rest without interruption. Two points of one component are joined by a path, and this path is in one domain.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N51_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N36_2Fin (Past Sv isClosed_past Uni Cvx)
open IGBlueprint.Lib.N49_2Fin (Bl half_of_img)
open IGBlueprint.Lib.N51_1Fin.Tre (trace_past)

local notation "I" => unitInterval

theorem path_in {V : Set Sph} (hV : IsOpen V) (hc : IsPreconnected V) (hs : V ⊆ half) {p q : Sph} (hp : p ∈ V) (hq : q ∈ V) :
    ∃ Γ : Set Sph, IsCompact Γ ∧ IsPreconnected Γ ∧ Γ ⊆ V ∧ p ∈ Γ ∧ q ∈ Γ := by
  obtain ⟨a, -, rfl⟩ := hs hp
  obtain ⟨b, -, rfl⟩ := hs hq
  have h1 : IsOpen (pt ⁻¹' V) := hV.preimage OnePoint.continuous_coe
  have h2 : IsPreconnected (pt ⁻¹' V) := hc.preimage_of_isOpenMap OnePoint.coe_injective OnePoint.isOpenEmbedding_coe.isOpenMap fun x hx => by
    obtain ⟨w, -, rfl⟩ := hs hx; exact ⟨w, rfl⟩
  obtain ⟨γ, hγ⟩ := (h1.isConnected_iff_isPathConnected.1 ⟨⟨a, hp⟩, h2⟩).joinedIn a hp b hq
  have hγc : Continuous fun t => pt (γ t) := OnePoint.continuous_coe.comp γ.continuous
  exact ⟨range fun t => pt (γ t), isCompact_range hγc, isPreconnected_range hγc, by rintro _ ⟨t, rfl⟩; exact hγ t, ⟨0, by simp⟩, ⟨1, by simp⟩⟩

/-- **A curve whose parts in large domains have blocks.** -/
theorem uni_of_charts {X : Curve} (h : ∀ Γ : Set Sph, IsCompact Γ → Γ ⊆ half → ∃ (f : SphereMap) (U : Region) (B : Curve) (ι : I → I),
    Bl f U X B ι ∧ Continuous ι ∧ B.start = pt 0 ∧ B.blocks half ∧ Γ ⊆ U) : Uni X := by
  rintro s hs - V ⟨x, hx, rfl⟩
  have hP := isClosed_past X s
  rw [show X.remaining half s = half \ Past X s by show half \ (X.part 0 s).trace = _; rw [trace_past X hs]] at hx ⊢
  set V := connectedComponentIn (half \ Past X s) x with hV
  have hVs : V ⊆ half \ Past X s := connectedComponentIn_subset _ _
  have hVo : IsOpen V := (N36_2Fin.isOpen_half.sdiff hP).connectedComponentIn
  refine ⟨fun α hα γ hγ β hβ => ?_⟩
  by_contra hn
  obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 (isClosed_closure (s := {t : I | X.run t ∈ V})).isOpen_compl β hn
  have far : ∀ t : I, X.run t ∈ V → δ ≤ |(t : ℝ) - β| := fun t ht => by
    by_contra! h1
    exact hb (show t ∈ Metric.ball β δ from h1) (subset_closure ht)
  have near : ∀ α ∈ closure {t : I | X.run t ∈ V}, ∃ t : I, X.run t ∈ V ∧ |(t : ℝ) - α| < δ := fun α hα => by
    obtain ⟨t, h1, h2⟩ := Metric.mem_closure_iff.1 hα δ hδ
    exact ⟨t, h1, by rw [abs_sub_comm]; exact h2⟩
  obtain ⟨α', hα', a1⟩ := near α hα
  obtain ⟨γ', hγ', a2⟩ := near γ hγ
  have b1 : (α : ℝ) ≤ β := hβ.1
  have b2 : (β : ℝ) ≤ γ := hβ.2
  have c1 : α' < β := by
    have h1 := far α' hα'
    rw [abs_lt] at a1
    rcases le_abs.1 h1 with h2 | h2
    · linarith
    · exact show (α' : ℝ) < β by linarith
  have c2 : β < γ' := by
    have h1 := far γ' hγ'
    rw [abs_lt] at a2
    rcases le_abs.1 h1 with h2 | h2
    · exact show (β : ℝ) < γ' by linarith
    · linarith
  obtain ⟨Γ, g1, g2, g3, g4, g5⟩ := path_in hVo isPreconnected_connectedComponentIn (hVs.trans sdiff_subset) hα' hγ'
  obtain ⟨f, U, B, ι, hB, hι, hst, hbl, hΓ⟩ := h Γ g1 (g3.trans (hVs.trans sdiff_subset))
  obtain ⟨a, rfl⟩ := hB.mem α' (hΓ g4)
  obtain ⟨c, rfl⟩ := hB.mem γ' (hΓ g5)
  obtain ⟨b, rfl⟩ : β ∈ range ι := mem_range_of_exists_le_of_exists_ge hι ⟨a, c1.le⟩ ⟨c, c2.le⟩
  have hsa : s < ι a := by
    by_contra! h1; exact (hVs hα').2 ⟨ι a, ⟨(ι a).2.1, h1⟩, rfl⟩
  have hU : IsOpen U := hB.ext.1.2.1.1
  have inH : ∀ r : I, X.run (ι r) ∈ U → B.run r ∈ half := fun r hr => half_of_img hB.ext hB.sub (hB.tr.subset ⟨r, r.2, rfl⟩) (hB.run r ▸ hr)
  -- the time in the block
  obtain ⟨ρ, hρ⟩ : ∃ ρ : I, U ∩ Past X s = f '' (half ∩ Past B ρ) := by
    have up : ∀ y ∈ U ∩ Past X s, ∃ r : I, (ι r : ℝ) ≤ s ∧ y = f (B.run r) ∧ B.run r ∈ half := by
      rintro _ ⟨h1, t, ht, rfl⟩
      obtain ⟨r, hr⟩ := hB.mem ⟨t, ht.1, ht.2.trans hs.2⟩ h1
      have hr' : (ι r : ℝ) = t := congrArg Subtype.val hr
      exact ⟨r, hr'.trans_le ht.2, by rw [← hB.run, hr'], inH r (by rw [hr']; exact h1)⟩
    rcases lt_or_ge s (ι 0 : ℝ) with h1 | h1
    · refine ⟨0, Subset.antisymm (fun y hy => ?_) ?_⟩
      · obtain ⟨r, h2, -⟩ := up y hy
        have : ι 0 ≤ ι r := hB.mono.monotone r.2.1
        exact absurd (h1.trans_le (show (ι 0 : ℝ) ≤ ι r from this)) (not_lt.2 h2)
      · rintro _ ⟨w, ⟨hw, t, ht, rfl⟩, rfl⟩
        have h2 : t = 0 := le_antisymm ht.2 ht.1
        rw [h2, show B.run 0 = pt 0 from hst] at hw
        obtain ⟨w, hw, e⟩ := hw
        exact absurd (OnePoint.coe_injective e) (N49_2Fin.ne_zero_H hw)
    · obtain ⟨ρ, hρ⟩ : (⟨s, hs⟩ : I) ∈ range ι := mem_range_of_exists_le_of_exists_ge hι ⟨0, h1⟩ ⟨a, hsa.le⟩
      have hρ' : (ι ρ : ℝ) = s := congrArg Subtype.val hρ
      refine ⟨ρ, Subset.antisymm (fun y hy => ?_) ?_⟩
      · obtain ⟨r, h2, rfl, h3⟩ := up y hy
        have : r ≤ ρ := hB.mono.le_iff_le.1 (show (ι r : ℝ) ≤ ι ρ by rw [hρ']; exact h2)
        exact ⟨_, ⟨h3, r, ⟨r.2.1, this⟩, rfl⟩, rfl⟩
      · rintro _ ⟨w, ⟨hw, t, ht, rfl⟩, rfl⟩
        refine ⟨hB.ext.1.2.2.1.mapsTo hw, ι ⟨t, ht.1, ht.2.trans ρ.2.2⟩, ⟨(ι _).2.1, ?_⟩, hB.run _⟩
        rw [← hρ']; exact hB.mono.monotone (show (⟨t, _⟩ : I) ≤ ρ from ht.2)
  -- the component in the domain
  have hQ := isClosed_past B ρ
  have hP' : IsClosed (Past X s ∪ Uᶜ) := hP.union hU.isClosed_compl
  have ha := inH a (hΓ g4)
  have hc := inH c (hΓ g5)
  obtain ⟨v, hv, ev⟩ := ha
  have ha : B.run a ∈ half := ⟨v, hv, ev⟩
  have ea : X.run (ι a) = f (pt v) := by rw [hB.run, ← ev]
  obtain ⟨i1, i2⟩ := chart_sv hB.ext hB.sub hP' hQ (by rw [inter_union_distrib_left, inter_compl_self, union_empty, hρ]) hv
    fun S _ _ h3 y hy => by_contra fun h4 => (h3 hy).2 (Or.inr h4)
  have hΓ' : Γ ⊆ half \ (Past X s ∪ Uᶜ) := fun y hy => ⟨(hVs (g3 hy)).1, fun h' => h'.elim (hVs (g3 hy)).2 fun h'' => h'' (hΓ hy)⟩
  have na : pt v ∉ Past B ρ := fun h' => (hΓ' g4).2 (ea ▸ i1.2 h')
  have eV := i2 na
  have hg : X.run (ι c) ∈ Sv (Past X s ∪ Uᶜ) (f (pt v)) := by
    rw [← ea, sv_half hP' (hΓ' g4).1 (hΓ' g4).2]; exact g2.subset_connectedComponentIn g4 hΓ' g5
  have hvh : pt v ∈ half := ⟨v, hv, rfl⟩
  obtain ⟨y, hy, ey⟩ := eV.subset hg
  have hy' : B.run c ∈ Sv (Past B ρ) (pt v) := by
    rwa [← hB.ext.1.2.2.1.injOn (sv_sub hQ hvh na hy).1 hc (ey.trans (hB.run c))]
  have hcomp : IsComp (B.remaining half ρ) (Sv (Past B ρ) (pt v)) := by
    rw [show B.remaining half ρ = half \ Past B ρ by show half \ (B.part 0 ρ).trace = _; rw [trace_past B ρ.2], sv_half hQ hvh na]
    exact ⟨pt v, ⟨hvh, na⟩, rfl⟩
  obtain ⟨⟨-, hcl, -⟩, -⟩ := hbl ρ ρ.2 _ hcomp
  have mb : (b : ℝ) ∈ closure (B.inRegion (Sv (Past B ρ) (pt v))) := by
    have ma := hcl ▸ subset_closure (show (a : ℝ) ∈ B.inRegion (Sv (Past B ρ) (pt v)) from ⟨a.2, by rw [← ev]; exact sv_self hQ hvh na⟩)
    have mc := hcl ▸ subset_closure (show (c : ℝ) ∈ B.inRegion (Sv (Past B ρ) (pt v)) from ⟨c.2, hy'⟩)
    rw [hcl]
    exact ⟨ma.1.trans (hB.mono.lt_iff_lt.1 c1).le, (show (b : ℝ) ≤ c from (hB.mono.lt_iff_lt.1 c2).le).trans mc.2⟩
  obtain ⟨O, hO, eO⟩ := isOpen_induced_iff.1 ((Metric.isOpen_ball (x := ι b) (ε := δ)).preimage hι)
  have hbO : (b : ℝ) ∈ O := by
    have : b ∈ Subtype.val ⁻¹' O := by rw [eO]; exact Metric.mem_ball_self hδ
    exact this
  obtain ⟨r, hr, hrI, hr'⟩ := mem_closure_iff.1 mb O hO hbO
  have h1 : (⟨r, hrI⟩ : I) ∈ ι ⁻¹' Metric.ball (ι b) δ := by rw [← eO]; exact hr
  refine hb h1 (subset_closure ?_)
  show X.run (ι ⟨r, hrI⟩) ∈ V
  have h2 : X.run (ι ⟨r, hrI⟩) ∈ Sv (Past X s ∪ Uᶜ) (f (pt v)) := by rw [hB.run, eV]; exact mem_image_of_mem f hr'
  rw [← ea] at h2
  have h3 := sv_anti hP hP' subset_union_left (hΓ' g4).1 (hΓ' g4).2 h2
  rwa [sv_half hP (hVs hα').1 (hVs hα').2, ← connectedComponentIn_eq hα'] at h3

end IGBlueprint.Lib.N51_3Fin
