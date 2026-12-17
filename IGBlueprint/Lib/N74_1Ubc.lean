import IGBlueprint.Lib.N74_1Gap
import IGBlueprint.Lib.N74_1Collar

/-!
# Node 74.1, (D3): uniform boundary continuity of the cut maps

(IG.tex, proof of Lemma "The derivative at the seed": "Disk maps onto these arc complements
converge uniformly on the closed disk in spherical distance … Explicitly at any circle point a
concentric crosscut of radius between `ε` and `√ε` has image length `O(1/√|log ε|)` by
Cauchy–Schwarz and the spherical area bound. Close by the short subarc between its ends, possibly a
point. The two crosscut components are on opposite sides of this small Jordan curve since the arc
has empty interior. Thus the one away from the normalizing point shrinks uniformly.")

* `cap_small`: the crosscut argument of `N74_1Jordan.crosscut_contra` at any circle point: the
  side of a short crosscut away from the pole lies in a small disc;
* `ubc_zero`: for rays whose paths lie in a compact family of simple curves, the extension of the
  map of cut `0` to the closed disc is uniformly equicontinuous at the circle;
* `ubc`: the same at every cut, at the scale of the cut;
* `clear_of`: clearance of a collar of an arc from distances between the image of the arc, the
  future of the cut and the centre of the chart;
* `arcData_of_geom`: `N74_1Collar.ArcData` from its metric form `ArcGeom`.
-/

noncomputable section

open Set Filter Topology Metric Bornology MeasureTheory
open scoped ENNReal Real

namespace IGBlueprint.Lib.N74_1Ubc

open IGBlueprint IGBlueprint.Lib.CurveBorel IGBlueprint.Lib.N74_1Jordan IGBlueprint.Lib.N74_1Gap

attribute [local instance] IGBlueprint.Lib.CurveBorel.sphMetric

local notation "D" => ball (0 : ℂ) 1

theorem cap_small {K : Set ℂ} {F : SphereMap} {s : ℝ} (hF : reciprocalDisk K s F)
    (h0 : (0 : ℂ) ∈ K) (hU : unboundedComp K = (pt '' K)ᶜ) (hint : interior K = ∅) {R₀ : ℝ}
    (hR₀ : 0 ≤ R₀) (hKR : K ⊆ closedBall 0 R₀) {o : ℂ} (ho : ‖o‖ = 1)
    {r : ℝ} (hr0 : 0 < r) (hr : r < 1 / 2) {δ₁ δ₂ δ : ℝ} (hδ₁ : δ₁ ≤ δ) (hδ₂ : δ₂ ≤ δ)
    (hδ : (1 + R₀) * δ ≤ 1 / 2)
    (hC : ∀ θ ∈ Icc (-gam r) (gam r), ∀ θ' ∈ Icc (-gam r) (gam r),
      sdist (F (pt (cc o r θ))) (F (pt (cc o r θ'))) ≤ δ₁)
    (hArc : ∀ x ∈ K, ∀ y ∈ K, x ≠ y → sdist (pt x) (pt y) ≤ δ₁ → ∃ v : ℝ → ℂ,
      ContinuousOn v (Icc 0 1) ∧ InjOn v (Icc 0 1) ∧ v 0 = x ∧ v 1 = y ∧ v '' Icc 0 1 ⊆ K ∧
      ∀ t ∈ Icc (0 : ℝ) 1, sdist (pt (v t)) (pt x) ≤ δ₂) :
    ∃ x' : ℂ, ∀ ζ z : ℂ, ‖ζ‖ ≤ 1 → ‖ζ - o‖ < r → F (pt ζ) = pt z →
      ‖z - x'‖ ≤ 2 * (1 + R₀) ^ 2 * δ := by
  classical
  have hr1 : r < 1 := by linarith
  have hD : ∀ {w : ℂ}, w ∈ D ↔ ‖w‖ < 1 := fun {w} => mem_ball_zero_iff
  have hbij := hF.1.1.2.2.1
  have hFcl := hF.1.2
  have hpole : F (pt 0) = pole := hF.2.1
  have hpt : Continuous pt := OnePoint.continuous_coe
  have hptinj : Function.Injective pt := OnePoint.coe_injective
  set Φ : ℂ → ℂ := fun w => value (F (pt w)) with hΦ
  have hcl : ∀ {w : ℂ}, ‖w‖ ≤ 1 → pt w ∈ closure disc := fun {w} hw =>
    image_closure_subset_closure_image hpt ⟨w, by
      show w ∈ closure (ball (0 : ℂ) 1)
      rw [closure_ball _ one_ne_zero]
      exact mem_closedBall_zero_iff.2 hw, rfl⟩
  have hne_pole : ∀ {w : ℂ}, ‖w‖ ≤ 1 → w ≠ 0 → F (pt w) ≠ pole := by
    intro w hw hw0 h
    rcases hw.lt_or_eq with hw1 | hw1
    · have := hbij.injOn (mem_image_of_mem pt (hD.2 hw1))
        (mem_image_of_mem pt (hD.2 (by rw [norm_zero]; exact one_pos))) (h.trans hpole.symm)
      exact hw0 (hptinj this)
    · obtain ⟨q, -, hq⟩ := N74_1Kernel.mem_of_norm_eq_one hF h0 hU hw1
      rw [← hq] at h
      exact OnePoint.coe_ne_infty q h
  have hcontΦ : ContinuousOn Φ (closedBall 0 1 \ {0}) := by
    rintro w ⟨hw, hw0⟩
    have hw1 : ‖w‖ ≤ 1 := mem_closedBall_zero_iff.1 hw
    have h1 : ContinuousWithinAt (fun w => F (pt w)) (closedBall 0 1 \ {0}) w :=
      (hFcl (pt w) (hcl hw1)).comp hpt.continuousWithinAt
        (fun w' hw' => hcl (mem_closedBall_zero_iff.1 hw'.1))
    exact ContinuousAt.comp_continuousWithinAt (g := value) (f := fun w => F (pt w))
      (N74_1Arc.continuousAt_value' (hne_pole hw1 hw0)) h1
  have hin : ∀ {w : ℂ}, w ∈ D → F (pt w) ∈ unboundedComp K := fun hw =>
    hbij.mapsTo (mem_image_of_mem pt hw)
  have hΦpt : ∀ {w : ℂ}, ‖w‖ ≤ 1 → w ≠ 0 → pt (Φ w) = F (pt w) := fun hw hw0 =>
    N17_2Chart.pt_value (hne_pole hw hw0)
  have hΦK : ∀ {w : ℂ}, w ∈ D → w ≠ 0 → Φ w ∉ K := by
    intro w hw hw0 hK
    have := hin hw
    rw [hU, ← hΦpt (hD.1 hw).le hw0] at this
    exact this (mem_image_of_mem pt hK)
  have hΦinj : ∀ {w w' : ℂ}, w ∈ D → w ≠ 0 → w' ∈ D → w' ≠ 0 → Φ w = Φ w' → w = w' := by
    intro w w' hw hw0 hw' hw0' h
    have h1 : F (pt w) = F (pt w') := by
      rw [← hΦpt (hD.1 hw).le hw0, ← hΦpt (hD.1 hw').le hw0', h]
    exact hptinj (hbij.injOn (mem_image_of_mem pt hw) (mem_image_of_mem pt hw') h1)
  -- the crosscut
  set γ := gam r with hγdef
  have hγ0 : 0 < γ := gam_pos hr0 hr1
  have hγπ : γ < π / 2 := gam_lt hr0
  set Kf : ℝ → ℂ := fun θ => Φ (cc o r θ) with hKf
  have hccD : ∀ θ ∈ Ioo (-γ) γ, cc o r θ ∈ D := fun θ hθ => cc_mem_D hr0 hr1 ho hθ
  have hcc0 : ∀ θ, cc o r θ ≠ 0 := cc_ne_zero ho hr0.le hr1
  have hcc1 : ∀ θ ∈ Icc (-γ) γ, ‖cc o r θ‖ ≤ 1 := fun θ hθ => norm_cc_le hr0 hr1 ho hθ
  obtain ⟨hend1, hend2⟩ := norm_cc_end hr0 hr1 ho
  have hKfpt : ∀ θ ∈ Icc (-γ) γ, pt (Kf θ) = F (pt (cc o r θ)) := fun θ hθ =>
    hΦpt (hcc1 θ hθ) (hcc0 θ)
  have hendK : ∀ θ, ‖cc o r θ‖ = 1 → Kf θ ∈ K := by
    intro θ hθ
    obtain ⟨q, hq, hqe⟩ := N74_1Kernel.mem_of_norm_eq_one hF h0 hU hθ
    have : pt (Kf θ) = pt q := by rw [hΦpt hθ.le (hcc0 θ), hqe]
    rw [hptinj this]
    exact hq
  have hγmem : -γ ∈ Icc (-γ) γ ∧ γ ∈ Icc (-γ) γ := ⟨⟨le_rfl, by linarith⟩, ⟨by linarith, le_rfl⟩⟩
  set x' := Kf (-γ) with hx'
  set y' := Kf γ with hy'
  have hx'K : x' ∈ K := hendK _ hend1
  have hy'K : y' ∈ K := hendK _ hend2
  have hKfD : ∀ θ ∈ Ioo (-γ) γ, Kf θ ∉ K := fun θ hθ => hΦK (hccD θ hθ) (hcc0 θ)
  have hKfinj : ∀ θ ∈ Ioo (-γ) γ, ∀ θ' ∈ Ioo (-γ) γ, Kf θ = Kf θ' → θ = θ' := by
    intro θ hθ θ' hθ' h
    exact cc_injOn hr0 ho (Ioo_subset_Icc_self hθ) (Ioo_subset_Icc_self hθ')
      (hΦinj (hccD θ hθ) (hcc0 θ) (hccD θ' hθ') (hcc0 θ') h)
  have hKfdist : ∀ θ ∈ Icc (-γ) γ, sdist (pt (Kf θ)) (pt x') ≤ δ₁ := fun θ hθ => by
    rw [hKfpt θ hθ, hx', hKfpt _ hγmem.1]
    exact hC θ hθ _ hγmem.1
  have hKfcont : ContinuousOn Kf (Icc (-γ) γ) :=
    hcontΦ.comp (continuous_cc o r).continuousOn fun θ hθ =>
      ⟨mem_closedBall_zero_iff.2 (hcc1 θ hθ), hcc0 θ⟩
  -- the parametrization on `[0, 1]`
  set κ : ℝ → ℂ := fun t => Kf (γ * (2 * t - 1)) with hκ
  have hθI : ∀ t ∈ Icc (0 : ℝ) 1, γ * (2 * t - 1) ∈ Icc (-γ) γ := fun t ht =>
    ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
  have hθO : ∀ t ∈ Ioo (0 : ℝ) 1, γ * (2 * t - 1) ∈ Ioo (-γ) γ := fun t ht =>
    ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
  have hκ0 : κ 0 = x' := by simp only [κ, hx']; ring_nf
  have hκ1 : κ 1 = y' := by simp only [κ, hy']; ring_nf
  have hκcont : ContinuousOn κ (Icc 0 1) :=
    hKfcont.comp (by fun_prop) fun t ht => hθI t ht
  have hκK : ∀ t ∈ Icc (0 : ℝ) 1, κ t ∈ K → t = 0 ∨ t = 1 := by
    intro t ht hK
    by_contra hne
    push Not at hne
    exact hKfD _ (hθO t ⟨lt_of_le_of_ne ht.1 (Ne.symm hne.1), lt_of_le_of_ne ht.2 hne.2⟩) hK
  have hκeq : ∀ t₁ ∈ Icc (0 : ℝ) 1, ∀ t₂ ∈ Icc (0 : ℝ) 1, κ t₁ = κ t₂ →
      t₁ = t₂ ∨ (x' = y' ∧ (t₁ = 0 ∨ t₁ = 1) ∧ (t₂ = 0 ∨ t₂ = 1)) := by
    intro t₁ h₁ t₂ h₂ h
    by_cases hK : κ t₁ ∈ K
    · have hK2 : κ t₂ ∈ K := h ▸ hK
      rcases hκK t₁ h₁ hK with rfl | rfl <;> rcases hκK t₂ h₂ hK2 with rfl | rfl
      · exact Or.inl rfl
      · rw [hκ0, hκ1] at h; exact Or.inr ⟨h, Or.inl rfl, Or.inr rfl⟩
      · rw [hκ0, hκ1] at h; exact Or.inr ⟨h.symm, Or.inr rfl, Or.inl rfl⟩
      · exact Or.inl rfl
    · have hK2 : κ t₂ ∉ K := h ▸ hK
      have ho1 : t₁ ∈ Ioo (0 : ℝ) 1 := by
        refine ⟨lt_of_le_of_ne h₁.1 fun h' => hK ?_, lt_of_le_of_ne h₁.2 fun h' => hK ?_⟩
        · rw [← h', hκ0]; exact hx'K
        · rw [h', hκ1]; exact hy'K
      have ho2 : t₂ ∈ Ioo (0 : ℝ) 1 := by
        refine ⟨lt_of_le_of_ne h₂.1 fun h' => hK2 ?_, lt_of_le_of_ne h₂.2 fun h' => hK2 ?_⟩
        · rw [← h', hκ0]; exact hx'K
        · rw [h', hκ1]; exact hy'K
      have := hKfinj _ (hθO t₁ ho1) _ (hθO t₂ ho2) h
      left
      have hγ' : γ ≠ 0 := hγ0.ne'
      have := mul_left_cancel₀ hγ' this
      linarith
  have hκP2 : ∀ t ∈ Icc (0 : ℝ) 1, κ t ∈ K ∨ ∃ θ ∈ Ioo (-γ) γ, κ t = Kf θ := by
    intro t ht
    by_cases h1 : t = 0
    · left; rw [h1, hκ0]; exact hx'K
    by_cases h2 : t = 1
    · left; rw [h2, hκ1]; exact hy'K
    exact Or.inr ⟨_, hθO t ⟨lt_of_le_of_ne ht.1 (Ne.symm h1), lt_of_le_of_ne ht.2 h2⟩, rfl⟩
  have hκP3 : ∀ θ ∈ Ioo (-γ) γ, ∃ t ∈ Icc (0 : ℝ) 1, κ t = Kf θ := by
    intro θ hθ
    refine ⟨(θ / γ + 1) / 2, ⟨?_, ?_⟩, ?_⟩
    · have : -1 < θ / γ := by rw [lt_div_iff₀ hγ0]; linarith [hθ.1]
      linarith
    · have : θ / γ < 1 := by rw [div_lt_iff₀ hγ0]; linarith [hθ.2]
      linarith
    · simp only [κ]
      congr 1
      field_simp
      ring
  -- the Jordan curve
  obtain ⟨Γ, hΓJ, hP1, hP2, hP3⟩ : ∃ Γ : Set ℂ, LQGMetric.JordanMap.IsJordanCurve Γ ∧
      (∀ q ∈ Γ, sdist (pt q) (pt x') ≤ δ) ∧ (∀ q ∈ Γ, q ∈ K ∨ ∃ θ ∈ Ioo (-γ) γ, q = Kf θ) ∧
      ∀ θ ∈ Ioo (-γ) γ, Kf θ ∈ Γ := by
    by_cases hxy : x' = y'
    · refine ⟨κ '' Icc 0 1, jordan_of_loop hκcont ?_ (by rw [hκ0, hκ1, hxy]), ?_, ?_, ?_⟩
      · intro t₁ h₁ t₂ h₂ h
        rcases hκeq t₁ (Ico_subset_Icc_self h₁) t₂ (Ico_subset_Icc_self h₂) h with h | ⟨-, ha, hb⟩
        · exact h
        · rcases ha with ha | ha <;> rcases hb with hb | hb
          · rw [ha, hb]
          · exact absurd hb (ne_of_lt h₂.2)
          · exact absurd ha (ne_of_lt h₁.2)
          · exact absurd ha (ne_of_lt h₁.2)
      · rintro _ ⟨t, ht, rfl⟩
        exact (hKfdist _ (hθI t ht)).trans hδ₁
      · rintro _ ⟨t, ht, rfl⟩
        rcases hκP2 t ht with h | ⟨θ, hθ, he⟩
        · exact Or.inl h
        · exact Or.inr ⟨θ, hθ, he⟩
      · intro θ hθ
        obtain ⟨t, ht, he⟩ := hκP3 θ hθ
        exact ⟨t, ht, he⟩
    · have hd : sdist (pt x') (pt y') ≤ δ₁ := by
        have := hKfdist γ hγmem.2
        rw [← hy', CurveBorel.sdist_comm] at this
        exact this
      obtain ⟨v, hvc, hvi, hv0, hv1, hvK, hvd⟩ := hArc x' hx'K y' hy'K hxy hd
      have hκinj : InjOn κ (Icc 0 1) := by
        intro t₁ h₁ t₂ h₂ h
        rcases hκeq t₁ h₁ t₂ h₂ h with h | ⟨h', -⟩
        · exact h
        · exact absurd h' hxy
      refine ⟨κ '' Icc 0 1 ∪ v '' Icc 0 1, InteractingSLE.Sec7.isJordanCurve_image_union hκcont hvc
        hκinj hvi (by rw [hκ0, hv0]) (by rw [hκ1, hv1]) ?_, ?_, ?_, ?_⟩
      · rintro _ ⟨⟨t, ht, rfl⟩, hv⟩
        rcases hκK t ht (hvK hv) with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro _ (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
        · exact (hKfdist _ (hθI t ht)).trans hδ₁
        · rw [← hv0] at hvd ⊢
          exact ((hvd t ht).trans hδ₂).trans_eq' (by rw [hv0])
      · rintro _ (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
        · rcases hκP2 t ht with h | ⟨θ, hθ, he⟩
          · exact Or.inl h
          · exact Or.inr ⟨θ, hθ, he⟩
        · exact Or.inl (hvK (mem_image_of_mem v ht))
      · intro θ hθ
        obtain ⟨t, ht, he⟩ := hκP3 θ hθ
        exact Or.inl ⟨t, ht, he⟩
  -- the two sides
  set U := Φ '' (D ∩ ball o r) with hUdef
  set S := (D \ closedBall o r) \ {0} with hSdef
  set V := Φ '' S with hVdef
  have h0ball : (0 : ℂ) ∉ ball o r := fun h => by
    rw [mem_ball, dist_eq_norm, zero_sub, norm_neg, ho] at h
    linarith
  have hUsub : D ∩ ball o r ⊆ closedBall 0 1 \ {0} := fun w hw =>
    ⟨mem_closedBall_zero_iff.2 (hD.1 hw.1).le, fun h => h0ball (mem_singleton_iff.1 h ▸ hw.2)⟩
  have hSsub : S ⊆ closedBall 0 1 \ {0} := fun w hw =>
    ⟨mem_closedBall_zero_iff.2 (hD.1 hw.1.1).le, hw.2⟩
  have hUc : IsPreconnected U :=
    ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected.image _ (hcontΦ.mono hUsub)
  have hVc : IsPreconnected V := (isPreconnected_outer ho hr0 hr).image _ (hcontΦ.mono hSsub)
  have hΦ0 : ∀ {w : ℂ}, w ∈ D → w ≠ 0 → Φ w ≠ 0 := by
    intro w hw hw0 h
    have := hin hw
    rw [← hΦpt (hD.1 hw).le hw0, h] at this
    exact N74_1Ray.pt_zero_notMem_unboundedComp h0 this
  have hVb : ¬ IsBounded V := by
    intro hb
    obtain ⟨R, hR⟩ := hb.subset_closedBall 0
    have hrc : ContinuousAt (N74_1Ray.recip F) 0 :=
      (N74_1Ray.differentiableOn_recip hF h0).continuousOn.continuousAt
        (isOpen_ball.mem_nhds (by rw [mem_ball_zero_iff, norm_zero]; exact one_pos))
    rw [Metric.continuousAt_iff] at hrc
    obtain ⟨δ', hδ', hδ'b⟩ := hrc (1 / (|R| + 1)) (by positivity)
    set ε' := min δ' (1 - r) / 2 with hε'
    have hε'0 : 0 < ε' := by
      rw [hε']
      exact half_pos (lt_min hδ' (by linarith))
    have hε'1 : ε' < min δ' (1 - r) := by rw [hε']; linarith
    set w : ℂ := (ε' : ℂ) with hw
    have hwn : ‖w‖ = ε' := by rw [hw, Complex.norm_real, Real.norm_of_nonneg hε'0.le]
    have hw0 : w ≠ 0 := by
      intro h
      rw [h, norm_zero] at hwn
      linarith
    have hwS : w ∈ S := ball_subset_outer ho hr0.le
      ⟨by rw [mem_ball_zero_iff, hwn]; linarith [min_le_right δ' (1 - r)], hw0⟩
    have h1 := hδ'b (show dist w 0 < δ' by
      rw [dist_zero_right, hwn]; linarith [min_le_left δ' (1 - r)])
    rw [N74_1Ray.recip_zero hF, dist_zero_right, N74_1Ray.recip_apply, norm_inv] at h1
    have hΦw0 : Φ w ≠ 0 := hΦ0 hwS.1.1 hw0
    have h2 : ‖Φ w‖ ≤ R := mem_closedBall_zero_iff.1 (hR ⟨w, hwS, rfl⟩)
    have hpos : 0 < ‖Φ w‖ := norm_pos_iff.2 hΦw0
    have h3 : 1 / (|R| + 1) * ‖Φ w‖ > 1 := by
      have := mul_lt_mul_of_pos_right h1 hpos
      rwa [inv_mul_cancel₀ hpos.ne'] at this
    have h4 : 1 / (|R| + 1) * ‖Φ w‖ ≤ 1 := by
      rw [div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]
      linarith [le_abs_self R]
    linarith
  -- cover and disjointness
  have hcover : Kᶜ ⊆ U ∪ V ∪ Γ := by
    intro q hq
    have hq' : pt q ∈ unboundedComp K := by
      rw [hU]
      rintro ⟨q', hq'K, hqq⟩
      exact hq (hptinj hqq ▸ hq'K)
    obtain ⟨_, ⟨w, hw, rfl⟩, hwq⟩ := hbij.surjOn hq'
    have hw0 : w ≠ 0 := by
      rintro rfl
      rw [hpole] at hwq
      exact OnePoint.coe_ne_infty q hwq.symm
    have hΦw : Φ w = q := by simp only [Φ]; rw [hwq]; rfl
    rcases lt_trichotomy (‖w - o‖) r with h | h | h
    · exact Or.inl (Or.inl ⟨w, ⟨hw, by rwa [mem_ball, dist_eq_norm]⟩, hΦw⟩)
    · obtain ⟨θ, -, hθw, hθo⟩ := exists_cc hr0 hr1 ho h (hD.1 hw).le
      rw [← hΦw, hθw]
      exact Or.inr (hP3 θ (hθo (hD.1 hw)))
    · exact Or.inl (Or.inr ⟨w, ⟨⟨hw, by rw [mem_closedBall, dist_eq_norm]; linarith⟩, hw0⟩, hΦw⟩)
  have hUΓ : Disjoint U Γ := by
    rw [disjoint_left]
    rintro _ ⟨w, ⟨hw, hwo⟩, rfl⟩ hΓ
    have hw0 : w ≠ 0 := fun h => h0ball (h ▸ hwo)
    rcases hP2 _ hΓ with hK | ⟨θ, hθ, he⟩
    · exact hΦK hw hw0 hK
    · have := hΦinj hw hw0 (hccD θ hθ) (hcc0 θ) he
      rw [mem_ball, dist_eq_norm, this, norm_cc_sub ho hr0.le] at hwo
      exact lt_irrefl _ hwo
  have hVΓ : Disjoint V Γ := by
    rw [disjoint_left]
    rintro _ ⟨w, ⟨⟨hw, hwo⟩, hw0⟩, rfl⟩ hΓ
    rcases hP2 _ hΓ with hK | ⟨θ, hθ, he⟩
    · exact hΦK hw hw0 hK
    · have := hΦinj hw hw0 (hccD θ hθ) (hcc0 θ) he
      apply hwo
      rw [mem_closedBall, dist_eq_norm, this, norm_cc_sub ho hr0.le]
  -- the side of the crosscut away from the pole is small
  set ρ' := 2 * (1 + R₀) ^ 2 * δ with hρ'
  have hx'R : ‖x'‖ ≤ R₀ := mem_closedBall_zero_iff.1 (hKR hx'K)
  have hΓρ : Γ ⊆ closedBall x' ρ' := fun q hq => by
    rw [mem_closedBall, dist_eq_norm]
    exact euclid hR₀ hx'R (hP1 q hq) hδ
  have hUρ := N74_1Cross.crosscut_inside hΓJ hΓρ hint hcover hUc hVc hUΓ hVΓ hVb
  have hclU : ∀ {w : ℂ}, ‖w‖ ≤ 1 → ‖w - o‖ < r → Φ w ∈ closure U := by
    intro w hw1 hwo
    have hw0 : w ≠ 0 := fun h => by
      rw [h, zero_sub, norm_neg, ho] at hwo
      linarith
    have hmem : w ∈ closure (D ∩ ball o r) := by
      have := (isOpen_ball (x := o) (ε := r)).inter_closure
        ⟨mem_ball.2 (by rwa [dist_eq_norm]), (show w ∈ closure (ball (0 : ℂ) 1) by
          rw [closure_ball _ one_ne_zero]; exact mem_closedBall_zero_iff.2 hw1)⟩
      rwa [inter_comm] at this
    exact ((hcontΦ w ⟨mem_closedBall_zero_iff.2 hw1, hw0⟩).mono hUsub).mem_closure_image hmem
  have hcb : closure U ⊆ closedBall x' ρ' := closure_minimal hUρ isClosed_closedBall
  refine ⟨x', fun ζ z hζ1 hζo hζz => ?_⟩
  have hzU : z ∈ closure U := by
    have := hclU hζ1 hζo
    rwa [show Φ ζ = z by simp only [Φ]; rw [hζz]; rfl] at this
  have := mem_closedBall.1 (hcb hzU)
  rwa [dist_eq_norm] at this

/-- **Uniform boundary continuity at cut `0`.** Near every circle point, the closed half disc of
radius `ρ` is mapped by the map of cut `0` into a disc of radius `ε`, uniformly over the family. -/
theorem ubc_zero (B : Set Curve) (hB : @IsCompact Curve IGBlueprint.curveTopology B)
    (hs : B ⊆ properCurves ∩ {c | c.Simple}) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ > (0 : ℝ), ∀ e : PlaneRay, e.generated → Tendsto e.η atTop (Bornology.cobounded ℂ) →
      e.path.Simple → e.path ∈ B → ∀ o : ℂ, ‖o‖ = 1 → ∃ x' : ℂ, ∀ ζ z : ℂ, ‖ζ‖ ≤ 1 →
        ‖ζ - o‖ < ρ → e.inv 0 (pt ζ) = pt z → ‖z - x'‖ ≤ ε := by
  set c₀ := QuantumZipper.CA.Koebe.koebeCovConst
  have hc₀ : 0 < c₀ := QuantumZipper.CA.Koebe.koebeCovConst_pos
  set R₀ := Real.exp 0 / c₀ with hR₀def
  have hR₀ : 0 < R₀ := div_pos (Real.exp_pos 0) hc₀
  set δ := min (1 / (2 * (1 + R₀))) (ε / (2 * (1 + R₀) ^ 2)) with hδdef
  have hδ0 : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ : (1 + R₀) * δ ≤ 1 / 2 := by
    have := min_le_left (1 / (2 * (1 + R₀))) (ε / (2 * (1 + R₀) ^ 2))
    rw [← hδdef] at this
    calc (1 + R₀) * δ ≤ (1 + R₀) * (1 / (2 * (1 + R₀))) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = 1 / 2 := by field_simp
  have hδ' : 2 * (1 + R₀) ^ 2 * δ ≤ ε := by
    have := min_le_right (1 / (2 * (1 + R₀))) (ε / (2 * (1 + R₀) ^ 2))
    rw [← hδdef] at this
    calc 2 * (1 + R₀) ^ 2 * δ ≤ 2 * (1 + R₀) ^ 2 * (ε / (2 * (1 + R₀) ^ 2)) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = ε := by field_simp
  obtain ⟨δa, hδa, hmod⟩ := N74_1Mod.arc_modulus' hB (fun A hA => (hs hA).2) (half_pos hδ0)
  set δc := min δ δa / 2 with hδcdef
  have hδc0 : 0 < δc := half_pos (lt_min hδ0 hδa)
  have hδcδ : δc ≤ δ := by
    have := min_le_left δ δa
    rw [hδcdef]
    linarith
  have hδca : δc < δa := by
    have := min_le_right δ δa
    rw [hδcdef]
    linarith
  set ε₂ := δc / (4 * π) with hε₂
  have hε₂0 : 0 < ε₂ := div_pos hδc0 (by positivity)
  have h4π : 4 * π * ε₂ = δc := by rw [hε₂]; field_simp
  obtain ⟨ρ₀, hρ₀, hρ₀1, hgood⟩ := N74_1Sph.exists_good_radius' hε₂0
  set ρ := min (ρ₀ / 2) (1 / 4) with hρdef
  have hρ0 : 0 < ρ := lt_min (half_pos hρ₀) (by norm_num)
  have hρρ₀ : ρ < ρ₀ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hρ₀)
  have hρ4 : ρ ≤ 1 / 4 := min_le_right _ _
  refine ⟨ρ ^ 2, by positivity, fun e hg ht hsimp heB => ?_⟩
  intro o ho
  set F := e.inv 0 with hFdef
  set K := e.trace 0 with hKdef
  have hF : reciprocalDisk K 0 F := (N74_1Scale.inv_spec hg 0).1
  have hU := N74_1Kernel.unboundedComp_trace hg ht hsimp 0
  have hint := N74_1Kernel.interior_trace hg ht hsimp 0
  have hKR : K ⊆ closedBall 0 R₀ := N74_1Kernel.trace_subset hg ht hsimp 0
  have h0 : (0 : ℂ) ∈ K := N74_1Ray.zero_mem_trace e 0
  -- a good radius
  obtain ⟨r, hr, hell⟩ := hgood ρ hρ0 hρρ₀ (N74_1Sph.wt (N74_1Gap.H F o) D)
    (N74_1Sph.measurable_wt isOpen_ball (differentiableOn_H hF h0 ho))
    (N74_1Sph.lintegral_sq_le isOpen_ball (differentiableOn_H hF h0 ho) (injOn_H hF h0 ho)) (-1)
  have hr0 : 0 < r := lt_trans (by positivity) hr.1
  have hr2 : r < 1 / 2 := by linarith [hr.2]
  have hr1 : r < 1 := by linarith
  have hC := chord_crosscut hF h0 ho hr0 hr1 hε₂0.le hell
  rw [h4π] at hC
  -- short subarcs of the trace
  have hS : IsPreconnected (pt '' K) := by
    rw [hKdef, ← N74_1Ray.image_arcFun e 0]
    exact ((isPreconnected_Icc).image _ (N74_1Ray.continuousOn_arcFun hg 0)).image _
      OnePoint.continuous_coe.continuousOn
  have hSr : pt '' K ⊆ range e.path.rep := by
    rw [hKdef, ← N74_1Prefix.image_half hg ht]
    exact (image_subset_range _ _).trans (range_rawPath_subset hg ht)
  have hSp : pole ∉ pt '' K := fun ⟨q, _, hq⟩ => OnePoint.coe_ne_infty q hq
  have hArc : ∀ x ∈ K, ∀ y ∈ K, x ≠ y → sdist (pt x) (pt y) ≤ δc → ∃ v : ℝ → ℂ,
      ContinuousOn v (Icc 0 1) ∧ InjOn v (Icc 0 1) ∧ v 0 = x ∧ v 1 = y ∧ v '' Icc 0 1 ⊆ K ∧
      ∀ t ∈ Icc (0 : ℝ) 1, sdist (pt (v t)) (pt x) ≤ δ := by
    intro x hx y hy hxy hd
    obtain ⟨σ₁, σ₂, hσ₁, hσ₂, v, hvc, hvi, hv0, hv1, hv⟩ :=
      arc_in hsimp hS hSr hSp (mem_image_of_mem pt hx) (mem_image_of_mem pt hy) hxy
    have hdm : sdist (e.path.rep (min σ₁ σ₂)) (e.path.rep (max σ₁ σ₂)) < δa := by
      rcases le_total σ₁ σ₂ with h | h
      · rw [min_eq_left h, max_eq_right h, hσ₁, hσ₂]
        exact lt_of_le_of_lt hd hδca
      · rw [min_eq_right h, max_eq_left h, hσ₁, hσ₂, CurveBorel.sdist_comm]
        exact lt_of_le_of_lt hd hδca
    refine ⟨v, hvc, hvi, hv0, hv1, ?_, fun t ht => ?_⟩
    · rintro _ ⟨t, ht, rfl⟩
      obtain ⟨q, hq, hqe⟩ := (hv t ht).1
      rw [← OnePoint.coe_injective hqe]
      exact hq
    · obtain ⟨-, τ, hτ, hτe⟩ := hv t ht
      have hσ₁m : σ₁ ∈ Icc (min σ₁ σ₂) (max σ₁ σ₂) := ⟨min_le_left _ _, le_max_left _ _⟩
      have := hmod e.path heB (min σ₁ σ₂) (max σ₁ σ₂) min_le_max hdm τ σ₁ hτ hσ₁m
      rw [hτe, ← hσ₁]
      linarith
  obtain ⟨x', hx'⟩ := cap_small hF h0 hU hint hR₀.le hKR ho hr0 hr2 hδcδ (le_refl δ) hδ hC
    (fun x hx y hy hxy hd => by
      obtain ⟨v, h1, h2, h3, h4, h5, h6⟩ := hArc x hx y hy hxy hd
      exact ⟨v, h1, h2, h3, h4, h5, h6⟩)
  refine ⟨x', fun ζ z hζ1 hζo hζz => (hx' ζ z hζ1 (hζo.trans hr.1) hζz).trans hδ'⟩

/-- **Uniform boundary continuity at every cut**, at the scale `exp u` of the cut. -/
theorem ubc (B : Set Curve) (hB : @IsCompact Curve IGBlueprint.curveTopology B)
    (hs : B ⊆ properCurves ∩ {c | c.Simple}) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ > (0 : ℝ), ∀ u : ℝ, ∀ e : PlaneRay, e.generated →
      Tendsto e.η atTop (Bornology.cobounded ℂ) → e.path.map (dilation (Real.exp (-u))) ∈ B →
      ∀ o : ℂ, ‖o‖ = 1 → ∃ x' : ℂ, ∀ ζ z : ℂ, ‖ζ‖ ≤ 1 → ‖ζ - o‖ < ρ →
        e.inv u (pt ζ) = pt z → ‖z - x'‖ ≤ ε * Real.exp u := by
  obtain ⟨ρ, hρ, h⟩ := ubc_zero B hB hs hε
  refine ⟨ρ, hρ, fun u e hg ht heB o ho => ?_⟩
  rw [← N74_1Scale.viewedAt_path hg ht u] at heB
  obtain ⟨x', hx'⟩ := h (e.viewedAt u) (N74_1Scale.viewedAt_generated u hg)
    (N74_1Scale.transient_viewedAt ht u) (hs heB).2 heB o ho
  refine ⟨(Real.exp u : ℂ) * x', fun ζ z hζ1 hζo hζz => ?_⟩
  have hv : (e.viewedAt u).inv 0 (pt ζ) = pt (((Real.exp (-u) : ℝ) : ℂ) * z) := by
    rw [N74_1Scale.inv_viewedAt u hg, Function.comp_apply, zero_add, hζz]; rfl
  have h1 := hx' ζ _ hζ1 hζo hv
  have hz : z - (Real.exp u : ℂ) * x' =
      ((Real.exp u : ℝ) : ℂ) * (((Real.exp (-u) : ℝ) : ℂ) * z - x') := by
    rw [mul_sub, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
      Complex.ofReal_one, one_mul]
  rw [hz, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos u).le, mul_comm]
  exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos u).le

/-! ### Clearance of a collar from distances -/

/-- **Clearance from distances.** If every point of the arc is carried by the map of cut `v` to a
point at distance at least `d · exp v` from the future of the cut and from the centre of the chart,
then so is every point of the inner collar of width `r`, off the whole trace and off the centre. -/
theorem clear_of (B : Set Curve) (hB : @IsCompact Curve IGBlueprint.curveTopology B)
    (hs : B ⊆ properCurves ∩ {c | c.Simple}) {d : ℝ} (hd : 0 < d) :
    ∃ r > (0 : ℝ), ∀ v : ℝ, ∀ e : PlaneRay, e.generated →
      Tendsto e.η atTop (Bornology.cobounded ℂ) → e.path.Simple →
      e.path.map (dilation (Real.exp (-v))) ∈ B → ∀ G : SphereMap, ∀ α β : ℝ,
      (∀ φ ∈ Icc α β, ∃ w : ℂ, e.inv v (pt (cis φ)) = pt w ∧
        (∀ u, v ≤ u → d * Real.exp v ≤ ‖e.η u - w‖) ∧
        (∀ g, G (pt 0) = pt g → d * Real.exp v ≤ ‖g - w‖)) →
      ∀ z ∈ D ∩ N74_1Collar.V α β r,
        e.inv v (pt z) ∈ e.path.traceᶜ ∧ e.inv v (pt z) ≠ G (pt 0) := by
  obtain ⟨ρ, hρ, hU⟩ := ubc B hB hs (ε := d / 3) (by positivity)
  refine ⟨min ρ (1 / 4), lt_min hρ (by norm_num), fun v e hg ht hsimp heB G α β hgeom z hz => ?_⟩
  obtain ⟨φ, hφ, hzφ⟩ := mem_iUnion₂.1 hz.2
  have hzφ' : ‖z - cis φ‖ < min ρ (1 / 4) := by rw [← dist_eq_norm]; exact hzφ
  have ho : ‖cis φ‖ = 1 := N74_1Full.norm_cis' φ
  obtain ⟨x', hx'⟩ := hU v e hg ht heB (cis φ) ho
  obtain ⟨w, hw, hfut, hG⟩ := hgeom φ hφ
  have hz1 : ‖z‖ ≤ 1 := (mem_ball_zero_iff.1 hz.1).le
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [zero_sub, norm_neg, ho] at hzφ'
    linarith [min_le_right ρ (1 / 4)]
  have hnp : e.inv v (pt z) ≠ pole := N74_1Refl.ne_pole hg ht hsimp v hz1 hz0
  set zz := value (e.inv v (pt z)) with hzzdef
  have hzz : e.inv v (pt z) = pt zz := (N74_1Full.pt_value hnp).symm
  have e1 := hx' z zz hz1 (hzφ'.trans_le (min_le_left _ _)) hzz
  have e2 := hx' (cis φ) w ho.le (by rw [sub_self, norm_zero]; exact hρ) hw
  have hev := Real.exp_pos v
  have hclose : ‖zz - w‖ < d * Real.exp v := by
    have : ‖zz - w‖ ≤ ‖zz - x'‖ + ‖w - x'‖ := by
      calc ‖zz - w‖ = ‖(zz - x') - (w - x')‖ := by ring_nf
        _ ≤ _ := norm_sub_le _ _
    nlinarith
  have hdom : e.inv v (pt z) ∉ pt '' e.trace v :=
    (N74_1Refl.bij hg ht hsimp v).mapsTo (N74_1Full.mem_disc hz.1)
  refine ⟨fun hmem => ?_, fun hGe => ?_⟩
  · rcases N74_1Chart.mem_path_trace hg ht hmem with h | h | ⟨u, h⟩
    · exact hnp h
    · exact hdom (h ▸ mem_image_of_mem pt (N74_1Ray.zero_mem_trace e v))
    · rcases le_total u v with huv | hvu
      · exact hdom (h ▸ mem_image_of_mem pt (mem_insert_of_mem _ ⟨u, huv, rfl⟩))
      · rw [hzz] at h
        have := hfut u hvu
        rw [← OnePoint.coe_injective h] at this
        linarith
  · have := hG zz (hGe.symm.trans hzz)
    linarith

/-! ### Separated ends from spread images -/

theorem chord_ge {α β : ℝ} (hab : α ≤ β) (h2 : β - α ≤ 2 * π) :
    2 / π * min (β - α) (2 * π - (β - α)) ≤ ‖cis β - cis α‖ := by
  set x := β - α with hx
  have h : cis β - cis α = cis α * (Complex.exp (Complex.I * (x : ℂ)) - 1) := by
    unfold cis
    rw [mul_sub, mul_one, ← Complex.exp_add, hx]
    congr 2
    push_cast
    ring
  rw [h, norm_mul, N74_1Full.norm_cis', one_mul, Complex.norm_exp_I_mul_ofReal_sub_one,
    norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_two]
  have hx0 : 0 ≤ x := by rw [hx]; linarith
  have hπ := Real.pi_pos
  rcases le_total x π with hle | hle
  · have := Real.mul_le_sin (x := x / 2) (by linarith) (by linarith)
    calc 2 / π * min x (2 * π - x) ≤ 2 / π * x :=
          mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
      _ = 2 * (2 / π * (x / 2)) := by ring
      _ ≤ 2 * |Real.sin (x / 2)| := by
          have := le_abs_self (Real.sin (x / 2)); linarith
  · have hs : Real.sin (x / 2) = Real.sin (π - x / 2) := (Real.sin_pi_sub _).symm
    have := Real.mul_le_sin (x := π - x / 2) (by linarith) (by linarith)
    calc 2 / π * min x (2 * π - x) ≤ 2 / π * (2 * π - x) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ = 2 * (2 / π * (π - x / 2)) := by ring
      _ ≤ 2 * |Real.sin (x / 2)| := by
          rw [hs]; have := le_abs_self (Real.sin (π - x / 2)); linarith

/-- The image of the arc `cis '' [a, b]` under the map of cut `v` has two points at distance at
least `d · exp v`. -/
def Spread (e : PlaneRay) (v d a b : ℝ) : Prop :=
  ∃ φ₁ ∈ Icc a b, ∃ φ₂ ∈ Icc a b, ∃ w₁ w₂ : ℂ, e.inv v (pt (cis φ₁)) = pt w₁ ∧
    e.inv v (pt (cis φ₂)) = pt w₂ ∧ d * Real.exp v ≤ ‖w₁ - w₂‖

/-- **Separated ends.** If the images of an arc and of its complementary arc are both spread out,
the ends of the arc are a uniform distance apart. -/
theorem sep_of (B : Set Curve) (hB : @IsCompact Curve IGBlueprint.curveTopology B)
    (hs : B ⊆ properCurves ∩ {c | c.Simple}) {d : ℝ} (hd : 0 < d) :
    ∃ δ > (0 : ℝ), ∀ v : ℝ, ∀ e : PlaneRay, e.generated →
      Tendsto e.η atTop (Bornology.cobounded ℂ) →
      e.path.map (dilation (Real.exp (-v))) ∈ B → ∀ α β : ℝ, α ≤ β → β - α ≤ 2 * π →
      Spread e v d α β → Spread e v d β (α + 2 * π) → δ ≤ ‖cis β - cis α‖ := by
  obtain ⟨ρ, hρ, hU⟩ := ubc B hB hs (ε := d / 3) (by positivity)
  have hπ := Real.pi_pos
  refine ⟨ρ / π, by positivity, fun v e hg ht heB α β hab h2 h1s h2s => ?_⟩
  by_contra hlt
  push Not at hlt
  have hmin : min (β - α) (2 * π - (β - α)) < ρ / 2 := by
    have := (chord_ge hab h2).trans_lt hlt
    have e1 : 2 / π * min (β - α) (2 * π - (β - α)) < 2 / π * (ρ / 2) := by
      calc _ < ρ / π := this
        _ = 2 / π * (ρ / 2) := by ring
    exact lt_of_mul_lt_mul_left e1 (by positivity)
  have hev := Real.exp_pos v
  -- a short arc has a small image
  have hshort : ∀ a b : ℝ, a ≤ b → b - a < ρ / 2 → ¬ Spread e v d a b := by
    intro a b hab' hba ⟨φ₁, h₁, φ₂, h₂, w₁, w₂, hw₁, hw₂, hdw⟩
    obtain ⟨x', hx'⟩ := hU v e hg ht heB (cis a) (N74_1Full.norm_cis' a)
    have hnear : ∀ φ ∈ Icc a b, ‖cis φ - cis a‖ < ρ := fun φ hφ => by
      refine (N74_1Chart.norm_cis_sub_le φ a).trans_lt ?_
      rw [abs_of_nonneg (by linarith [hφ.1])]; linarith [hφ.2]
    have e1 := hx' _ w₁ (N74_1Full.norm_cis' φ₁).le (hnear φ₁ h₁) hw₁
    have e2 := hx' _ w₂ (N74_1Full.norm_cis' φ₂).le (hnear φ₂ h₂) hw₂
    have : ‖w₁ - w₂‖ ≤ ‖w₁ - x'‖ + ‖w₂ - x'‖ := by
      calc ‖w₁ - w₂‖ = ‖(w₁ - x') - (w₂ - x')‖ := by ring_nf
        _ ≤ _ := norm_sub_le _ _
    nlinarith
  rcases min_lt_iff.1 hmin with h | h
  · exact hshort α β hab h h1s
  · exact hshort β (α + 2 * π) (by linarith) (by linarith) h2s

/-! ### `ArcData` from its metric form -/

/-- The metric form of `N74_1Collar.ArcAt`: the clearance of the collar is replaced by distances
from the image of the arc to the future of the cut and to the centre of the chart, and the
separation of the ends by the spread of the images of the arc and of its complement. -/
def ArcGeomAt (e : PlaneRay) (G : SphereMap) (v d α β θ : ℝ) : Prop :=
  α ≤ θ ∧ θ ≤ β ∧ β - α ≤ 2 * π ∧ cis θ = N74_1Ray.seed e v ∧
    Spread e v d α β ∧ Spread e v d β (α + 2 * π) ∧
    ∀ φ ∈ Icc α β, ∃ w : ℂ, e.inv v (pt (cis φ)) = pt w ∧
      (∀ u, v ≤ u → d * Real.exp v ≤ ‖e.η u - w‖) ∧
      (∀ g, G (pt 0) = pt g → d * Real.exp v ≤ ‖g - w‖)

/-- **(D3), metric form.** `N74_1Collar.ArcData` with `ArcGeomAt` in place of `ArcAt`. -/
def ArcGeom (B : Set Curve) : Prop :=
  ∃ d > (0 : ℝ), ∃ c > (0 : ℝ), ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ e : PlaneRay,
    e.generated → Tendsto e.η atTop (Bornology.cobounded ℂ) → e.path.Simple →
    e.path.map (dilation (Real.exp n)) ∈ B →
    e.path.map (dilation (Real.exp (-(n : ℝ)))) ∈ B →
    ∃ (G : SphereMap) (p₁ p₂ b₁ b₂ : ℂ), N74_1Chart.ChartData e n G p₁ p₂ b₁ b₂ ∧
      c ≤ ‖b₁ - b₂‖ ∧ c ≤ ‖p₁ - b₁‖ ∧ c ≤ ‖p₂ - b₂‖ ∧
      (∃ α β θ : ℝ, ArcGeomAt e G (-(n : ℝ)) d α β θ ∧
        ((Tendsto (localCoord (InverseOn G disc ∘ e.inv (-(n : ℝ)))) (𝓝[D] (cis α)) (𝓝 p₁) ∧
          Tendsto (localCoord (InverseOn G disc ∘ e.inv (-(n : ℝ)))) (𝓝[D] (cis β)) (𝓝 p₂)) ∨
         (Tendsto (localCoord (InverseOn G disc ∘ e.inv (-(n : ℝ)))) (𝓝[D] (cis α)) (𝓝 p₂) ∧
          Tendsto (localCoord (InverseOn G disc ∘ e.inv (-(n : ℝ)))) (𝓝[D] (cis β)) (𝓝 p₁)))) ∧
      (∃ α β θ : ℝ, ArcGeomAt e G n d α β θ ∧ ∃ q₁ q₂ : ℂ,
        Tendsto (localCoord (InverseOn G disc ∘ e.inv n)) (𝓝[D] (cis α)) (𝓝 q₁) ∧
        Tendsto (localCoord (InverseOn G disc ∘ e.inv n)) (𝓝[D] (cis β)) (𝓝 q₂) ∧
        c ≤ ‖q₁ - q₂‖)

theorem arcAt_of_geom (B : Set Curve) (hB : @IsCompact Curve IGBlueprint.curveTopology B)
    (hs : B ⊆ properCurves ∩ {c | c.Simple}) {d : ℝ} (hd : 0 < d) :
    ∃ δ > (0 : ℝ), ∀ v : ℝ, ∀ e : PlaneRay, e.generated →
      Tendsto e.η atTop (Bornology.cobounded ℂ) → e.path.Simple →
      e.path.map (dilation (Real.exp (-v))) ∈ B → ∀ (G : SphereMap) (α β θ : ℝ),
      ArcGeomAt e G v d α β θ → N74_1Collar.ArcAt e G v δ α β θ := by
  obtain ⟨r, hr, hclr⟩ := clear_of B hB hs hd
  obtain ⟨δ₀, hδ₀, hsep⟩ := sep_of B hB hs hd
  refine ⟨min δ₀ (r / 3), lt_min hδ₀ (by positivity),
    fun v e hg ht hsimp heB G α β θ h => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨h1, h2, h3, h4, (min_le_left _ _).trans
    (hsep v e hg ht heB α β (h1.trans h2) h3 h5 h6), fun z hz => ?_⟩
  refine hclr v e hg ht hsimp heB G α β h7 z ⟨hz.1, N74_1Collar.V_mono ?_ hz.2⟩
  linarith [min_le_right δ₀ (r / 3)]

/-- **`ArcData` from `ArcGeom`.** -/
theorem arcData_of_geom (B : Set Curve) (hB : @IsCompact Curve IGBlueprint.curveTopology B)
    (hs : B ⊆ properCurves ∩ {c | c.Simple}) (h : ArcGeom B) : N74_1Collar.ArcData B := by
  obtain ⟨d, hd, c, hc, N, hD⟩ := h
  obtain ⟨δ, hδ, hA⟩ := arcAt_of_geom B hB hs hd
  refine ⟨δ, hδ, c, hc, N, fun n hn e hg ht hsimp h1 h2 => ?_⟩
  obtain ⟨G, p₁, p₂, b₁, b₂, hdat, hb, hpb1, hpb2, ⟨α, β, θ, hs', hp⟩,
    ⟨α', β', θ', ht', q₁, q₂, hq1, hq2, hq⟩⟩ := hD n hn e hg ht hsimp h1 h2
  have h1' : e.path.map (dilation (Real.exp (-(-(n : ℝ))))) ∈ B := by rwa [neg_neg]
  exact ⟨G, p₁, p₂, b₁, b₂, hdat, hb, hpb1, hpb2,
    ⟨α, β, θ, hA _ e hg ht hsimp h1' G α β θ hs', hp⟩,
    ⟨α', β', θ', hA _ e hg ht hsimp h2 G α' β' θ' ht', q₁, q₂, hq1, hq2, hq⟩⟩

end IGBlueprint.Lib.N74_1Ubc
