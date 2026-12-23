import IGBlueprint.Lib.N51_3FinStp
import IGBlueprint.Lib.N47_2FinRnd

/-!
# Node 51.3: small suffixes in the metric of the sphere

`suffixStep`: 51.2 for the round chart of the half-plane gives `Sfx`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N51_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N1_1 (Lc Lc_part Lc_nonneg)

attribute [local instance] CurveBorel.sphMetric

variable {S : Set Sph} {B : Sph → Curve}

/-- A chart which is one to one keeps points apart. -/
theorem apart {f : SphereMap} (hc : ContinuousOn f (closure half)) (hi : InjOn f (closure half)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x ∈ closure half, ∀ y ∈ closure half, sdist (f x) (f y) < δ → dist x y ≤ ε := by
  obtain ⟨K, hKd⟩ : ∃ K, K = (closure half ×ˢ closure half) ∩ {p : Sph × Sph | ε ≤ dist p.1 p.2} := ⟨_, rfl⟩
  have hmem : ∀ x ∈ closure half, ∀ y ∈ closure half, ε ≤ dist x y → (x, y) ∈ K := fun x hx y hy h => by rw [hKd]; exact ⟨⟨hx, hy⟩, h⟩
  have hmem' : ∀ p ∈ K, p.1 ∈ closure half ∧ p.2 ∈ closure half ∧ ε ≤ dist p.1 p.2 := fun p hp => by
    rw [hKd] at hp; exact ⟨hp.1.1, hp.1.2, hp.2⟩
  have hK : IsCompact K := by
    rw [hKd]; exact (isClosed_closure.isCompact.prod isClosed_closure.isCompact).inter_right (isClosed_le continuous_const continuous_dist)
  have hcf : ContinuousOn (fun p : Sph × Sph => dist (f p.1) (f p.2)) K :=
    continuous_dist.comp_continuousOn ((hc.comp continuousOn_fst fun p hp => (hmem' p hp).1).prodMk
      (hc.comp continuousOn_snd fun p hp => (hmem' p hp).2.1))
  rcases Set.eq_empty_or_nonempty K with h | h
  · refine ⟨1, one_pos, fun x hx y hy _ => ?_⟩
    by_contra! h1
    have := hmem x hx y hy h1.le
    rw [h] at this; exact this
  · obtain ⟨p, hp, hm⟩ := hK.exists_isMinOn h hcf
    obtain ⟨p1, p2, p3⟩ := hmem' p hp
    have h0 : 0 < dist (f p.1) (f p.2) := by
      refine dist_pos.2 fun e => ?_
      rw [hi p1 p2 e, dist_self] at p3; linarith
    refine ⟨_, h0, fun x hx y hy hd => ?_⟩
    by_contra! h1
    have h2 := isMinOn_iff.1 hm (x, y) (hmem x hx y hy h1.le)
    simp only at h2
    linarith [CurveBorel.dist_le_sdist (f x) (f y)]

/-- **The suffixes** are small in the metric of the sphere. -/
theorem BTree.sfx (h : BTree S B) (h0 : pt 0 ∈ S → B (pt 0) = Curve.const (pt 0)) {e : BoundaryList} (he : range e = S) {U : Region}
    {f : SphereMap} (hc : ContinuousOn f (closure half)) (hi : InjOn f (closure half))
    (hs : BoundaryTree.smallSuffixes (fun n => B (e n)) U f) : Sfx S B := by
  intro ε hε
  obtain ⟨δ, hδ, hap⟩ := apart hc hi hε
  obtain ⟨m, hm⟩ := (hs.1 δ hδ).exists
  refine ⟨{v | ∃ j < m, e j = v}, ?_, ?_⟩
  · have : ((fun v : Lab S => (v : Sph)) '' {v | ∃ j < m, e j = v}).Finite := by
      refine ((finite_Iio m).image e).subset ?_
      rintro _ ⟨v, ⟨j, hj, h1⟩, rfl⟩; exact ⟨j, hj, h1⟩
    exact this.of_finite_image Subtype.val_injective.injOn
  intro i ℓ ℓ' h1 h2 h3 h4 g1 g2
  obtain ⟨n, hn⟩ : (i : Sph) ∈ range e := he ▸ i.2.1
  have hL := h.len' i
  rcases lt_or_ge n m with h5 | h5
  · have a1 := g1 i ⟨n, h5, hn⟩
    have a2 := g2 i ⟨n, h5, hn⟩
    rw [BTree.com_self] at a1 a2
    rw [le_antisymm h3 a1, le_antisymm h4 a2, dist_self]; exact hε.le
  have hce : ∀ ℓ, 0 ≤ ℓ → (∀ g ∈ {v : Lab S | ∃ j < m, e j = v}, com B i g ≤ ℓ) →
      BoundaryTree.commonEnd (fun n => B (e n)) m n ≤ ℓ / Lc (B i) := by
    intro ℓ hℓ g
    refine csSup_le ⟨0, mem_insert _ _⟩ ?_
    rintro s (rfl | ⟨hsI, j, hj, hp⟩)
    · exact div_nonneg hℓ hL.le
    · simp only [hn] at hp
      by_cases hj0 : e j = pt 0
      · by_contra! h6
        have hs0 : 0 < s := (div_nonneg hℓ hL.le).trans_lt h6
        obtain ⟨r, hr, hr1, -⟩ := h.fresh i i.2.1 i.2.2 0 s le_rfl hs0 hsI.2
        rw [hj0, h0 (hj0 ▸ he ▸ mem_range_self j)] at hp
        have h7 : ((B i).part 0 r).Prefix (Curve.const (pt 0)) :=
          StrongMarkov.prefix_trans (StrongMarkov.prefix_part ⟨hr.1.le, hr.2.le.trans hsI.2⟩ hsI hr.2.le) hp
        have h8 := prefix_const h7
        rw [N1_1J.part_finish] at h8
        rw [h8] at hr1
        exact N7_3Fin.realPt_not_half 0 (by rw [N7_3Fin.realPt_zero]; exact hr1)
      · have hjS : e j ∈ S := he ▸ mem_range_self j
        have h6 := g ⟨e j, hjS, hj0⟩ ⟨j, hj, rfl⟩
        rw [le_div_iff₀ hL]
        refine le_trans ?_ h6
        have h7 := Lc_part (B i) hsI
        rw [← h7]
        refine h.le_com (u := i) (v := ⟨e j, hjS, hj0⟩) (Lc_nonneg _) (len_le ⟨s, hsI, rfl⟩) (len_le hp) ?_
        rw [← eq_bg hL ⟨s, hsI, rfl⟩, ← eq_bg (h.len hjS hj0) hp]
  have hmem : ∀ ℓ, 0 ≤ ℓ → ℓ ≤ Lc (B i) → (∀ g ∈ {v : Lab S | ∃ j < m, e j = v}, com B i g ≤ ℓ) →
      f (at' B i ℓ) ∈ f '' (BoundaryTree.suffix (fun n => B (e n)) m n).trace := by
    intro ℓ h6 h7 h8
    refine mem_image_of_mem _ ?_
    unfold BoundaryTree.suffix
    have h9 := hce ℓ h6 h8
    have h10 : 0 ≤ BoundaryTree.commonEnd (fun n => B (e n)) m n := by
      refine le_csSup ⟨1, ?_⟩ (mem_insert _ _)
      rintro s (rfl | hs); exacts [zero_le_one, hs.1.2]
    have h11 := frac_mem hL h6 h7
    simp only [hn]
    rw [N15_1.trace_part _ h10 (h9.trans h11.2) le_rfl]
    exact ⟨_, ⟨h9, h11.2⟩, rfl⟩
  have cl : ∀ ℓ, 0 ≤ ℓ → ℓ ≤ Lc (B i) → at' B i ℓ ∈ closure half := fun ℓ h6 h7 => h.trace i i.2.1 i.2.2 (h.at_mem i h6 h7)
  refine hap _ (cl ℓ h1 h3) _ (cl ℓ' h2 h4) ?_
  exact (N17_2Far.sdist_le_sDiam (hmem ℓ h1 h3 g1) (hmem ℓ' h2 h4 g2)).trans_lt (hm n h5)

theorem suffixStep (hb : BranchStep) : SuffixStep := by
  intro hI K w e hK hw he
  have hf := N47_2Fin.strip_roundIn (u := Complex.I) (by show 0 < Complex.I.im; simp)
  have e1 : onSphere dWin = disc := by
    show pt '' (interior D) = pt '' D
    rw [show interior D = D from Metric.isOpen_ball.interior_eq]
  rw [← e1] at hf
  filter_upwards [hb hI K w e hK hw he, hI.2.2.2 K w e dWin _ _ _ hK hw he
    ((Metric.isBounded_ball (x := (0 : ℂ)) (r := 1)).subset interior_subset) hf] with g g1 g2
  exact g1.sfx (fun _ => if_pos rfl) rfl hf.1.1.2 hf.2 g2

end IGBlueprint.Lib.N51_3Fin
