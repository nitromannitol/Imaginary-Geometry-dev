import IGBlueprint.Lib.N11_4RotTip
import IGBlueprint.Lib.S2_N11_4FrWRoot

/-!
# Node 11.4: `TrackStep`

The route from the tip to the last patch but one is a `Track`, with constants which do not depend on the chord.
`pre_all`: finitely many crossings are enough (`N11_4FrW.cover`), so the margins of `Pre` are uniform. `joined_near`: near the path
the complement of the region is bounded by the crossing only, and the crossings form a compact family of simple arcs.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex

namespace IGBlueprint.Lib.N11_4Rot

open IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Fix IGBlueprint.Lib.N11_4FrW IGBlueprint.R11w.Rom
open IGBlueprint.Lib.N11_4F (arrCut isComp_arrCut)

variable {J : Junction} {κ : Shape} {r : Side → ℝ} {N₀ : ℕ} {B₀ : ℝ} {x : ArrChord}

/-- The path of every chord, with one triple of margins. -/
theorem pre_all (hs : R11w.Rom.Site J κ) : ∃ c₀ ε m : ℝ, 0 < c₀ ∧ 0 < ε ∧ 0 < m ∧ ∀ (r : Side → ℝ) (N₀ : ℕ) (B₀ : ℝ)
    (x : ArrChord), x.OK J κ r N₀ B₀ → LongFlanks J κ x → ∃ (lam : ℝ → ℂ) (u₀ : ℝ) (al : ℕ → ℝ), Pre J κ x c₀ ε m lam u₀ al := by
  have hv := (site_box hs).1.valid
  have loc := fun x₀ (hx : x₀ ∈ (J.box κ).F.K) => pre_near hs hx
  choose! η c ε m hη hc hε hm h using loc
  obtain ⟨t, htK, ht⟩ := cover hv.2.2.2.2.2.2.1 hη
  have low : ∀ f : Curve → ℝ, (∀ x ∈ (J.box κ).F.K, 0 < f x) → ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ t, δ ≤ f x := by
    intro f hf
    rcases t.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, by simp [h]⟩
    · obtain ⟨x, hx, h1⟩ := t.exists_min_image f h
      exact ⟨f x, hf x (htK x hx), h1⟩
  obtain ⟨c', hc', c1⟩ := low c hc
  obtain ⟨ε', hε', e1⟩ := low ε hε
  obtain ⟨m', hm', m1⟩ := low m hm
  refine ⟨c', ε', m', hc', hε', hm', fun r N₀ B₀ x ok hlong => ?_⟩
  obtain ⟨x₀, hx₀, hxk⟩ := ht (crs J κ x) ok.crossing
  obtain ⟨lam, u₀, al, H⟩ := h x₀ (htK x₀ hx₀) r N₀ B₀ x ok hlong hxk
  exact ⟨lam, u₀, al, H.anti (c1 x₀ hx₀) (e1 x₀ hx₀) (m1 x₀ hx₀)⟩

/-- **The complement of the region near a point of it which is away from the bad points.** -/
theorem joined_near (hs : R11w.Rom.Site J κ) (ok : x.OK J κ r N₀ B₀) (hlong : LongFlanks J κ x) {ε' ρ ℓ1 m ℓ : ℝ}
    (hmod : ∀ σ σ' : unitInterval, σ ≤ σ' → sdist ((crs J κ x).rep σ) ((crs J κ x).rep σ') < ρ →
      ∀ τ τ' : unitInterval, τ ∈ Icc σ σ' → τ' ∈ Icc σ σ' → sdist ((crs J κ x).rep τ) ((crs J κ x).rep τ') < 2 * (ε' / 72))
    (L1 : ∀ p ∈ closure half, ∀ q ∈ closure half, ‖mob I p - mob I q‖ ≤ ℓ1 → sdist p q < ρ) (hℓ : 0 < ℓ)
    (k1 : ℓ ≤ ε' / 2) (k2 : ℓ ≤ ℓ1 / 2) (k3 : ℓ ≤ m) {q : ℂ} (hbad : ∀ p ∈ closure half, Bad J κ p → m < ‖mob I p - q‖)
    (hq : q ∈ mob I '' (x.zoomed J κ).region) : Joined (mob I '' (x.zoomed J κ).region) q ℓ ε' := by
  have hv := (site_box hs).1.valid
  have hd : (x.zoomed J κ).good := ok.good
  set U := (x.zoomed J κ).region with hU
  have hUh : U ⊆ half := hd.2.2
  have hUo : IsOpen U := isOpen_image_uniform hd.2.1 hd.2.2 (Subset.refl half) N17_2Far.isOpen_half
  have hkh := (cross_half hv ok.crossing).trans subset_closure
  refine joined_of (G := mob I '' (crs J κ x).trace) (mob_open hUo hUh) hq (by linarith) ?_ ?_
  · intro y hy hyn hyq
    have h1 : ‖y‖ ≤ 1 := by
      have h2 : mob I '' U ⊆ closedBall 0 1 := by
        rintro _ ⟨p, hp, rfl⟩
        exact mem_closedBall_zero_iff.2 (dsc_lt (hUh hp)).le
      exact mem_closedBall_zero_iff.1 (closure_minimal h2 isClosed_closedBall hy)
    have h3 : MapsTo (Ez I) (mob I '' U) U := by
      rintro _ ⟨p, hp, rfl⟩
      rw [Ez_mob I_im_pos (subset_closure (hUh hp))]
      exact hp
    have h4 : Ez I y ∈ closure U := h3.closure (Ez_cont I_im_pos) hy
    have h5 : Ez I y ∉ U := fun h => hyn ⟨_, h, mob_Ez I_im_pos y⟩
    have h6 := not_not.1 (comp_edge (cut_closed x).isOpen_compl (isComp_arrCut ok) h4 h5)
    rcases cut_cases hs ok hlong h6 with h7 | h7
    · exact ⟨_, h7, mob_Ez I_im_pos y⟩
    · have h8 := hbad _ (Ez_mem I_im_pos.le h1) h7
      rw [mob_Ez I_im_pos] at h8
      linarith
  · rintro _ ⟨p, hp, rfl⟩ _ ⟨p', hp', rfl⟩ h h'
    have h1 : ‖mob I p - mob I p'‖ ≤ ℓ1 := by
      have := norm_sub_le_norm_sub_add_norm_sub (mob I p) q (mob I p')
      rw [norm_sub_rev q] at this
      linarith
    obtain ⟨B, cB, pB, b1, b2, b3, b4⟩ := arc_join hkh hmod hp hp' (L1 p (hkh hp) p' (hkh hp') h1)
    refine ⟨B, cB, pB, ?_, b1, b2, fun v hvB => ?_⟩
    · refine Disjoint.mono_left b3 (mob_disj hkh (hUh.trans subset_closure) ?_)
      exact disjoint_left.2 fun p hp hpU => region_off ok hpU (crs_cut hs hp)
    · have h5 := b4 hvB
      rw [mem_closedBall, dist_eq_norm] at h5 ⊢
      have := norm_sub_le_norm_sub_add_norm_sub v (mob I p) q
      linarith

/-- **Open step 1 of the room lemma.** -/
theorem trackStep : TrackStep := by
  intro J κ hL hs r N₀ B₀
  have hv := (site_box hs).1.valid
  obtain ⟨c₀, ε, m, hc₀, hε, hm, H⟩ := pre_all hs
  set ε' := min (min (ε / 2) (m / 2)) (min (1 / 2) (c₀ / 4)) with hε'
  have hε'0 : 0 < ε' := lt_min (lt_min (by positivity) (by positivity)) (lt_min (by norm_num) (by positivity))
  have a1 : ε' ≤ ε / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have a4 : ε' ≤ m / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have a2 : ε' ≤ 1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have a3 : ε' ≤ c₀ / 4 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨ρ, hρ, hmod⟩ := N74_1Mod.arc_modulus' (K_compact hv.2.2.2.2.2.2.1) (fun A hA => (hv.2.2.2.2.2.2.2.1 A hA).1)
    (show (0:ℝ) < ε' / 72 by positivity)
  obtain ⟨ℓ1, hℓ1, L1⟩ := ez_unif hρ
  set ℓ := min (ε' / 2) (ℓ1 / 2) with hℓ
  have hℓ0 : 0 < ℓ := lt_min (by positivity) (by positivity)
  have b1 : ℓ ≤ ε' / 2 := min_le_left _ _
  have b2 : ℓ ≤ ℓ1 / 2 := min_le_right _ _
  set ε₂ := min ε m with hε₂
  have hε₂0 : 0 < ε₂ := lt_min hε hm
  have c1 : 2 * ε' ≤ ε₂ := le_min (by linarith) (by linarith)
  refine ⟨c₀, ℓ, ε', ε₂, hℓ0, hε₂0, by linarith, c1, a2, by linarith, by linarith, fun x ok hlong => ?_⟩
  obtain ⟨lam, u₀, al, P⟩ := H r N₀ B₀ x ok hlong
  have hpole : pole ∈ closure half := by
    have := Ez_mem (ζ := I) I_im_pos.le (x := 1) (by simp)
    rwa [Ez_one] at this
  refine ⟨lam, u₀, al, ⟨ok.good, (site_tube hs).1, P.path, P.inj, P.start, tip_inj ok, P.inside, fun u hu => ?_, P.time, P.base,
    fun u hu => ?_, P.first, P.last, P.mono, fun i hi u hu z hz h => P.patches i hi u hu z hz (h.trans (min_le_left _ _)),
    fun s y hy h => ?_⟩⟩
  · exact joined_near hs ok hlong (hmod _ ok.crossing) L1 hℓ0 b1 b2 (by linarith)
      (P.bad u (Ioo_subset_Icc_self hu)) (P.inside u ⟨hu.1, hu.2.le⟩)
  · rw [norm_sub_rev]
    exact (min_le_right _ _).trans_lt (P.bad u hu _ (f_closure ok.good hpole) (goal_bad ok))
  · rw [P.start] at h
    refine tip_read hs ok hlong hε₂0 (fun p hp hpq hb => ?_) s y hy h
    have h1 := P.bad 0 ⟨le_rfl, zero_le_one⟩ p hp hb
    rw [P.start, norm_sub_rev] at h1
    exact not_lt.2 (hpq.trans (min_le_right _ _)) h1

end IGBlueprint.Lib.N11_4Rot
