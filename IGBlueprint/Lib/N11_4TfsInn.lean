import IGBlueprint.Lib.N11_4TfsCut
import IGBlueprint.Lib.N11_4RbaTop
import IGBlueprint.Lib.N16_1FinMob

/-! # Node 11.4, the two sides of a chord: the points near the end

`inner`: a point of the disc of radius `r` which is joined to the domain off the two whole paths lies in the domain between the near arcs. The late
parts of the paths miss the disc and are joined through infinity, so Janiszewski's theorem gives a joining off the near arcs and off the outer arcs of
the circle. -/

set_option autoImplicit false
open Set Filter Topology Metric Complex

noncomputable section

namespace IGBlueprint.Lib.N11_4Tfs
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4
open IGBlueprint.Lib.N11_4Rch (pt_half)

/-- The real points of modulus at least `R`, and infinity. -/
def Tail (R : ℝ) : Set Sph := (fun x : ℝ => exchange (realPt x)) '' Icc (-R⁻¹) R⁻¹

theorem tail_cont : Continuous fun x : ℝ => exchange (realPt x) :=
  N17_2Rev.continuous_exchange.comp (OnePoint.continuous_coe.comp Complex.continuous_ofReal)

theorem tail_pole {R : ℝ} (h : 0 < R) : pole ∈ Tail R :=
  ⟨0, ⟨neg_nonpos.2 (inv_pos.2 h).le, (inv_pos.2 h).le⟩, by
    show exchange (realPt 0) = pole
    rw [show realPt 0 = pt 0 by simp [realPt]]; exact N17_2Ends.exchange_pt_zero⟩

theorem tail_off (R : ℝ) : Tail R ⊆ halfᶜ := by
  rintro _ ⟨x, -, rfl⟩ h
  have := N16_1Fin.mob_exchange.half.mapsTo h
  rw [N3_2.exchange_exchange] at this
  exact real_off x this

theorem tail_real {R x : ℝ} (h : 0 < R) (hx : R ≤ |x|) : realPt x ∈ Tail R := by
  have hx0 : x ≠ 0 := fun e => by rw [e, abs_zero] at hx; linarith
  refine ⟨-x⁻¹, ?_, ?_⟩
  · rw [mem_Icc, ← abs_le, abs_neg, abs_inv]; exact inv_anti₀ h hx
  · show exchange (pt ((-x⁻¹ : ℝ) : ℂ)) = pt (x : ℂ)
    rw [N17_2Raw.exchange_pt (Complex.ofReal_ne_zero.2 (neg_ne_zero.2 (inv_ne_zero hx0)))]
    congr 1
    have : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hx0
    push_cast
    field_simp

/-- A point of an arc of the closed half circle which is not in the half plane. -/
theorem cr_tail {R θ : ℝ} (hR : 0 < R) (h : θ ∈ Icc 0 Real.pi) (h' : cr R θ ∉ half) : cr R θ ∈ Tail R := by
  have h1 : 0 ≤ R * Real.sin θ := mul_nonneg hR.le (Real.sin_nonneg_of_nonneg_of_le_pi h.1 h.2)
  have h2 : R * Real.sin θ = 0 := le_antisymm (not_lt.1 fun k => h' (pt_half.2 k)) h1
  have e : cr R θ = realPt (R * Real.cos θ) := congrArg pt (Complex.ext rfl h2)
  have h3 := cr_norm hR θ
  rw [e] at h3 ⊢
  refine tail_real hR ?_
  have h3 : ‖((R * Real.cos θ : ℝ) : ℂ)‖ = R := h3
  rw [norm_real, Real.norm_eq_abs] at h3
  exact h3.ge

variable {R r : ℝ} {c : Side → ℝ → Sph} {u : Side → ℝ} {φ : SphereMap} {U : Set Sph}

/-- The late part of a path. -/
def LA (c : Side → ℝ → Sph) (u : Side → ℝ) (s : Side) : Set Sph := c s '' Icc (u s) 1

namespace Pln
variable (P : Pln R r c u φ U)
include P

/-- **The points near the end which are joined to the domain lie between the near arcs.** -/
theorem inner {i : Side} {A B : ℝ} (hA : 0 ≤ A) (hAB : A < B) (hB : B ≤ Real.pi) (ei : c i (u i) = cr R A) (eo : c i.opp (u i.opp) = cr R B)
    {b : Sph} (hb : b ∈ U) : connectedComponentIn (half \ ⋃ s, c s '' Icc 0 1) b ∩ Dsk r ⊆ Cm R (full R c u A B) := by
  have hR := P.Rpos
  rintro p ⟨hp, hpr⟩
  obtain ⟨X, x1, x2, ⟨s, hs⟩, x4⟩ := P.germ
  have hrR : Dsk r ⊆ Dsk R := image_mono (ball_subset_ball P.rR.le)
  obtain ⟨pf, hX⟩ := P.germ_in hA hAB hB ei eo x1 (fun p hp => ⟨(x2 hp).1, hrR (x2 hp).2⟩) x4 ⟨s, hs⟩
  have hsub : U ⊆ connectedComponentIn (half \ ⋃ s, c s '' Icc 0 1) b := P.chart.1.2.1.2.isPreconnected.subset_connectedComponentIn hb P.sub
  have la1 : ∀ s, LA c u s ⊆ c s '' Icc 0 1 := fun s => image_mono (Icc_subset_Icc (P.mem s).1.le le_rfl)
  have la_cont : ∀ s, ContinuousOn (c s) (Icc (u s) 1) := fun s => (P.cont s).mono (Icc_subset_Icc (P.mem s).1.le le_rfl)
  have la_pole : ∀ s, pole ∈ LA c u s := fun s => ⟨1, ⟨(P.mem s).2.le, le_rfl⟩, P.one s⟩
  have la_conn : ∀ s, IsPreconnected (LA c u s) := fun s => isPreconnected_Icc.image _ (la_cont s)
  have la_cl : ∀ s, IsClosed (LA c u s) := fun s => (isCompact_Icc.image_of_continuousOn (la_cont s)).isClosed
  have c_cl : ∀ s, IsClosed (c s '' Icc 0 1) := fun s => (isCompact_Icc.image_of_continuousOn (P.cont s)).isClosed
  have na1 : ∀ s, NA c u s ⊆ c s '' Icc 0 1 := fun s => image_mono (Icc_subset_Icc le_rfl (P.mem s).2.le)
  have rc : ∀ a b, IsClosed (Rnd R a b) := fun a b => (isCompact_Icc.image (cr_cont R)).isClosed
  set S : Set Sph := halfᶜ ∪ c .left '' Icc 0 1 ∪ c .right '' Icc 0 1 with hS
  set L : Set Sph := LA c u .left ∪ LA c u .right ∪ Tail R with hL
  set T : Set Sph := L ∪ (Rnd R 0 A ∪ Rnd R B Real.pi) with hT
  have cS : ∀ s, c s '' Icc 0 1 ⊆ S := by
    rintro (_ | _) q hq
    · exact Or.inl (Or.inr hq)
    · exact Or.inr hq
  have lL : ∀ s, LA c u s ⊆ L := by
    rintro (_ | _) q hq
    · exact Or.inl (Or.inl hq)
    · exact Or.inl (Or.inr hq)
  have hLS : L ⊆ S := union_subset (union_subset ((la1 _).trans (cS _)) ((la1 _).trans (cS _))) ((tail_off R).trans fun q hq => Or.inl (Or.inl hq))
  have hc : ∀ θ ∈ Icc 0 Real.pi, cr R θ ∈ S → cr R θ ∈ L := by
    intro θ hθ h
    have k : ∀ s, cr R θ ∈ c s '' Icc 0 1 → cr R θ ∈ L := by
      rintro s ⟨t, ht, e⟩
      refine lL s ⟨t, ⟨not_lt.1 fun k => ?_, ht.2⟩, e⟩
      have h1 := P.first s t ⟨ht.1, k⟩
      rw [e] at h1
      exact (mem_dsk.1 h1).ne (cr_norm hR θ)
    rcases h with (h | h) | h
    · exact Or.inr (cr_tail hR hθ h)
    · exact k _ h
    · exact k _ h
  have hST : S ∩ T = L := by
    refine Subset.antisymm ?_ fun q hq => ⟨hLS hq, Or.inl hq⟩
    rintro q ⟨h1, h2 | ⟨θ, hθ, rfl⟩ | ⟨θ, hθ, rfl⟩⟩
    · exact h2
    · exact hc θ ⟨hθ.1, hθ.2.trans (hAB.le.trans hB)⟩ h1
    · exact hc θ ⟨hA.trans (hAB.le.trans hθ.1), hθ.2⟩ h1
  have Lconn : IsPreconnected L :=
    ((la_conn .left).union pole (la_pole _) (la_pole _) (la_conn .right)).union pole (Or.inl (la_pole _)) (tail_pole hR)
      (isPreconnected_Icc.image _ tail_cont.continuousOn)
  have hQ : IsPreconnected (half ∩ Dsk r) := by
    have e : half ∩ Dsk r = pt '' ({z : ℂ | 0 < z.im} ∩ ball 0 r) := by
      ext q; constructor
      · rintro ⟨h1, z, hz, rfl⟩; exact ⟨z, ⟨pt_half.1 h1, hz⟩, rfl⟩
      · rintro ⟨z, hz, rfl⟩; exact ⟨pt_half.2 hz.1, z, hz.2, rfl⟩
    rw [e]
    exact ((convex_halfSpace_im_gt 0).inter (convex_ball 0 r)).isPreconnected.image _ OnePoint.continuous_coe.continuousOn
  have hQT : Disjoint (half ∩ Dsk r) T := by
    refine disjoint_left.2 ?_
    have kl : ∀ s, ∀ q ∈ Dsk r, q ∉ LA c u s := by rintro s q hq ⟨t, ht, rfl⟩; exact P.late s t ht hq
    have kr : ∀ a b, ∀ q ∈ Dsk r, q ∉ Rnd R a b := by
      rintro a b q hq ⟨θ, -, rfl⟩
      exact (mem_dsk.1 (hrR hq)).ne (cr_norm hR θ)
    rintro q ⟨h1, h2⟩ (((h | h) | h) | h | h)
    · exact kl _ q h2 h
    · exact kl _ q h2 h
    · exact tail_off R h h1
    · exact kr _ _ q h2 h
    · exact kr _ _ q h2 h
  have hsP := hsub (x2 hs).1
  have hpP := connectedComponentIn_subset _ _ hp
  obtain ⟨E, E1, E2, E3, E4⟩ := N11_4Rba.jan_join (A := S) (B := T) ((N15_3Acc.isClosed_compl_half.union (c_cl _)).union (c_cl _))
    ((((la_cl _).union (la_cl _)).union (isCompact_Icc.image tail_cont).isClosed).union ((rc _ _).union (rc _ _))) (hST ▸ Lconn)
    isPreconnected_connectedComponentIn hQ (disjoint_left.2 fun q h1 h2 => by
      have h3 := connectedComponentIn_subset _ _ h1
      rcases h2 with (h | h) | h
      · exact h h3.1
      · exact h3.2 (mem_iUnion.2 ⟨_, h⟩)
      · exact h3.2 (mem_iUnion.2 ⟨_, h⟩)) hQT hsP hp ⟨(P.sub (x2 hs).1).1, (x2 hs).2⟩ ⟨hpP.1, hpr⟩
  refine (pf.off hR).grow E1 (fun q hq h => disjoint_left.1 E4 hq ?_) E2 (hX hs) E3
  rcases h with (((h | h) | h) | h) | h
  · exact Or.inl (Or.inl (Or.inl h))
  · exact Or.inl (cS _ (na1 _ h))
  · exact Or.inl (cS _ (na1 _ h))
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))

end Pln
end IGBlueprint.Lib.N11_4Tfs
