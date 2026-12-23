import IGBlueprint.Lib.N11_4RgaUni
import IGBlueprint.Lib.N11_4RomFar

/-!
# Node 11.4, the uniform gate: one `δ` and one `H` for all charts

`uniform_gate`: the constants depend on the sets `S`, `O5`, `B`, `O`, the point `P` and the radius `σ` in the target only.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex Metric
open scoped Real

namespace IGBlueprint.Lib.N11_4Rga

open Lib.N11_4 Lib.N11_4FrG
open IGBlueprint.Lib.N11_4Fre (seg)

variable {S O5 B O : Set Sph} {P : ℂ} {σ : ℝ}

/-- The derivative and the size of the chart at the centre, against the point `z`. -/
theorem center_bounds {K l : ℝ} (hl : 0 < l) (hσ : 0 < σ) {d : ChordData} {ℓ : Side → ℝ} {z q : ℂ}
    (F : Facts S O5 B O P σ d ℓ z) (hzl : ‖z‖ ≤ l) (hq : 0 < q.im)
    (hK : ∀ g : ℂ → ℂ, DifferentiableOn ℂ g {z : ℂ | 0 < z.im} → InjOn g {z : ℂ | 0 < z.im} → (∀ z : ℂ, 0 < z.im → g z ≠ 0) →
      (‖g q‖ ≤ K * ‖g ((l : ℂ)⁻¹ * z)‖ ∧ ‖deriv g ((l : ℂ)⁻¹ * z)‖ ≤ K * ‖deriv g q‖) ∧ ‖g ((l : ℂ)⁻¹ * z)‖ ≤ K * ‖g q‖) :
    ‖localCoord d.f (l * q)‖ ≤ K * ‖P‖ ∧ ‖P‖ ≤ K * ‖localCoord d.f (l * q)‖ ∧
      σ / 2 ≤ K * (‖deriv (localCoord d.f) (l * q)‖ * l) := by
  obtain ⟨hf1, hf2, hf3⟩ := good_conf F.good
  have hlc : (l : ℂ) ≠ 0 := ofReal_ne_zero.2 hl.ne'
  have him : ∀ w : ℂ, 0 < ((l : ℂ) * w).im ↔ 0 < w.im := fun w => by rw [im_ofReal_mul]; exact mul_pos_iff_of_pos_left hl
  set g : ℂ → ℂ := fun w => localCoord d.f (l * w) with hg
  have hgd : ∀ w : ℂ, 0 < w.im → HasDerivAt g (deriv (localCoord d.f) (l * w) * l) w := fun w hw => by
    have h1 := (hf1.differentiableAt ((isOpen_lt continuous_const continuous_im).mem_nhds ((him w).2 hw))).hasDerivAt
    have h2 : HasDerivAt (fun w : ℂ => (l : ℂ) * w) (l : ℂ) w := by simpa using (hasDerivAt_id w).const_mul (l : ℂ)
    exact h1.comp w h2
  have hgD : DifferentiableOn ℂ g {z : ℂ | 0 < z.im} := fun w hw => (hgd w hw).differentiableAt.differentiableWithinAt
  have hgi : InjOn g {z : ℂ | 0 < z.im} := fun v hv w hw e => mul_left_cancel₀ hlc (hf2 ((him v).2 hv) ((him w).2 hw) e)
  have hg0 : ∀ w : ℂ, 0 < w.im → g w ≠ 0 := fun w hw => hf3 _ ((him w).2 hw)
  obtain ⟨⟨k1, k2⟩, k3⟩ := hK g hgD hgi hg0
  have hz' : 0 < ((l : ℂ)⁻¹ * z).im := by rw [← him, mul_inv_cancel_left₀ hlc]; exact F.im
  have hgz : g ((l : ℂ)⁻¹ * z) = P := by
    show value (d.f (pt (l * ((l : ℂ)⁻¹ * z)))) = P
    rw [mul_inv_cancel_left₀ hlc, F.val]
    rfl
  rw [hgz] at k1 k3
  have hsub : ball (g ((l : ℂ)⁻¹ * z)) σ ⊆ g '' {z : ℂ | 0 < z.im} := by
    rw [hgz]
    intro y hy
    obtain ⟨p, ⟨w, hw, rfl⟩, e⟩ := F.ball ⟨y, hy, rfl⟩
    refine ⟨(l : ℂ)⁻¹ * w, ?_, ?_⟩
    · show 0 < ((l : ℂ)⁻¹ * w).im
      rw [← him, mul_inv_cancel_left₀ hlc]
      exact hw
    · show value (d.f (pt (l * ((l : ℂ)⁻¹ * w)))) = y
      rw [mul_inv_cancel_left₀ hlc, e]
      rfl
  have h4 := QuantumZipper.CA.Koebe.radius_le_of_ball_subset_image_halfPlane hgD hgi hz' hσ hsub
  have h5 : ((l : ℂ)⁻¹ * z).im ≤ 1 := by
    refine (le_abs_self _).trans ((abs_im_le_norm _).trans ?_)
    rw [norm_mul, norm_inv, norm_real, Real.norm_of_nonneg hl.le, inv_mul_le_iff₀ hl, mul_one]
    exact hzl
  refine ⟨k1, k3, ?_⟩
  have h6 : ‖deriv g q‖ = ‖deriv (localCoord d.f) (l * q)‖ * l := by
    rw [(hgd q hq).deriv, norm_mul, norm_real, Real.norm_of_nonneg hl.le]
  rw [← h6]
  have h7 : 2 * ((l : ℂ)⁻¹ * z).im * ‖deriv g ((l : ℂ)⁻¹ * z)‖ ≤ 2 * 1 * ‖deriv g ((l : ℂ)⁻¹ * z)‖ := by gcongr
  linarith

theorem uniform_gate (hS : IsClosed S) (hO5 : IsClosed O5) (hSO : Disjoint S O5) (hB : IsClosed B) (hO : IsOpen O) (hBO : B ⊆ O)
    (hσ : 0 < σ) (hP : P ≠ 0) : ∃ δ H : ℝ, 0 < δ ∧ 0 < H ∧ ∀ (d : ChordData) (ℓ : Side → ℝ) (z : ℂ), Facts S O5 B O P σ d ℓ z →
      ∃ (core : SphereMap) (gate : Fin 1 → Gate), let Q : Partition 1 := ⟨d, core, gate⟩
        (∀ N B, d.bounded N B → Partition.validW Q N B δ) ∧ fitDom Q ⊆ half ∪ seg ℓ ∧ pole ∉ closure Q.common ∧ Q.inCap 0 pole ∧
        (∀ Y : Set Sph, IsPreconnected Y → Y ⊆ closure half → pt 0 ∈ Y → d.f '' Y ⊆ S → Y ⊆ closure Q.common ∧ Disjoint Y Q.excluded) ∧
        (∀ W : Set Sph, IsPreconnected W → W ⊆ closure half → (∃ u ∈ W, u ∉ half ∧ u ∉ seg ℓ) → d.f '' W ⊆ O5 → Disjoint W (fitDom Q)) ∧
        |level (d.f (gate 0 rCenter))| ≤ H := by
  obtain ⟨u₁, E₁, c₀, c₁, h1, hc, h1S, h1O⟩ := R11w.Rom.sep_fn hS hO5 hSO
  obtain ⟨u₂, E₂, b₀, b₁, h2, hb, h2B, h2O⟩ := R11w.Rom.sep_fn hB hO.isClosed_compl
    (disjoint_left.2 fun p hp hn => hn (hBO hp))
  obtain ⟨ι, hι, L, r, hL, hserve⟩ := uniform (relC_pos E₁)
  choose ρ a hρ hρ1 ha ha1 hout hin hrρ using fun i => radius_params (hL i).2.1 (hL i).2.2.1
  choose C hC1 hC2 hC3 hC4 hC5 using fun i => (hL i).2.2.2 (ρ i) (hρ i) (hρ1 i)
  set q : ι → ℂ := fun i => L i (ρ i * I) with hq
  have hqb : ∀ i, (ρ i : ℂ) * I ∈ ball (0 : ℂ) 1 := fun i => mem_ball_I (hρ i) (hρ1 i)
  have hqi : ∀ i, 0 < (q i).im := fun i => ((hL i).1.up _ (hqb i)).2 (by simpa using hρ i)
  have hdL : ∀ i, 0 < ‖deriv (L i) (ρ i * I)‖ * (ρ i * Real.pi) := fun i => mul_pos (norm_pos_iff.2
    (QuantumZipper.CA.deriv_ne_zero_of_injOn isOpen_ball (hL i).1.diff (hL i).1.inj (hqb i))) (mul_pos (hρ i) Real.pi_pos)
  obtain ⟨m1, hm1, hm1'⟩ := fin_lower (fun i => (q i).im) hqi
  obtain ⟨m2, hm2, hm2'⟩ := fin_lower _ hdL
  obtain ⟨m3, hm3, hm3'⟩ := fin_lower a ha
  obtain ⟨R, hR1, hR⟩ := fin_upper fun i => ‖q i‖
  have hκ : 0 < relC E₂ * relC E₁ := mul_pos (relC_pos _) (relC_pos _)
  obtain ⟨K, hK1, hK⟩ := chain (m := min m1 (relC E₂ * relC E₁)) (R := R) (lt_min hm1 hκ) (by linarith)
  have hK0 : 0 < K := by linarith
  have hP0 : 0 < ‖P‖ := norm_pos_iff.2 hP
  refine ⟨min m3 (σ / 2 / K * m2 / (K * ‖P‖)), Real.log K + |Real.log ‖P‖| + 1, lt_min hm3 (by positivity),
    by have := Real.log_nonneg hK1; positivity, fun d ℓ z F => ?_⟩
  obtain ⟨l, hl, hA, hz1, hz2⟩ := scaled hS hSO h1 hc h1S h1O h2 hb h2B h2O F
  obtain ⟨i, hi⟩ := hserve _ _ hA
  have hlc : (l : ℂ) ≠ 0 := ofReal_ne_zero.2 hl.ne'
  have hD : Dsk fun w => (l : ℂ) * L i w := (hL i).1.scale hl
  have hdil : ∀ w, lsph (fun w => (l : ℂ) * L i w) w = dilationHomeo hl.ne' (lsph (L i) w) := fun w => rfl
  have hcl : dilationHomeo hl.ne' '' closure half ⊆ closure half := by
    rw [← (dilationHomeo hl.ne').isClosedEmbedding.closure_image_eq half]
    exact closure_mono (by rintro _ ⟨p, hp, rfl⟩; exact (dilationHomeo_mem_half hl p).2 hp)
  -- the centre
  obtain ⟨n1, n2, n3⟩ := center_bounds hl hσ F hz2 (hqi i) fun g g1 g2 g3 => by
    have i1 : min m1 (relC E₂ * relC E₁) ≤ ((l : ℂ)⁻¹ * z).im := by
      refine (min_le_right _ _).trans ?_
      rw [← ofReal_inv, im_ofReal_mul, ← div_eq_inv_mul, le_div_iff₀ hl]
      linarith
    have i2 : min m1 (relC E₂ * relC E₁) ≤ (q i).im := (min_le_left _ _).trans (hm1' i)
    have i3 : ‖(l : ℂ)⁻¹ * z‖ ≤ R := by
      rw [norm_mul, norm_inv, norm_real, Real.norm_of_nonneg hl.le, inv_mul_le_iff₀ hl]
      nlinarith
    exact ⟨hK g g1 g2 g3 _ _ i1 i2 i3 (hR i), (hK g g1 g2 g3 _ _ i2 i1 (hR i) i3).1⟩
  have hfp : 0 < ‖localCoord d.f (l * q i)‖ := by
    by_contra h
    have : ‖localCoord d.f (l * q i)‖ = 0 := le_antisymm (not_lt.1 h) (norm_nonneg _)
    rw [this, mul_zero] at n2
    linarith
  -- the line beyond `ℓ`
  have hpF : ∀ u ∈ closure half, u ∉ half → u ∉ seg ℓ → u ∈ closure half ∩ d.f ⁻¹' O5 := fun u h1 h2 h3 => ⟨h1, F.rest u h1 h2 h3⟩
  have hrW : ∀ u ∈ closure half, u ∉ half → u ∉ seg ℓ → u ∈ Wset d O5 := fun u h1 h2 h3 => rest_sub hpF h1 h2 h3
  have hoff : ∀ w : ℂ, ‖w‖ < 1 → lsph (fun w => (l : ℂ) * L i w) w ∉ Wset d O5 := fun w hw h =>
    disjoint_left.1 hi.off (show lsph (L i) w ∈ dilationHomeo hl.ne' ⁻¹' Wset d O5 from h) ⟨w, mem_ball_zero_iff.2 hw, rfl⟩
  obtain ⟨g1, g2, g3, g4, g5⟩ := gate_of (r := r i) (δ := min m3 (σ / 2 / K * m2 / (K * ‖P‖))) hD (hρ i) (hρ1 i) (ha i) (ha1 i)
    (hout i) (hin i) (hrρ i) F.good
    (fun x hx ⟨w, hw, e⟩ => F.marks x hx (by
      by_contra k
      exact hoff w (mem_ball_zero_iff.1 hw) (e ▸ hrW _ (realPt_cl x) (realPt_not_half x) k)))
    ((min_le_left _ _).trans ((min_le_left _ _).trans (hm3' i)))
    (by
      refine (min_le_right _ _).trans ?_
      have e1 : deriv (fun w => (l : ℂ) * L i w) (ρ i * I) = l * deriv (L i) (ρ i * I) :=
        (((hL i).1.diff.differentiableAt (isOpen_ball.mem_nhds (hqb i))).hasDerivAt.const_mul _).deriv
      rw [e1, norm_mul, norm_real, Real.norm_of_nonneg hl.le]
      have e2 : ‖deriv (localCoord d.f) ((l : ℂ) * L i (ρ i * I))‖ * (l * ‖deriv (L i) (ρ i * I)‖ * (ρ i * Real.pi)) =
        ‖deriv (localCoord d.f) (l * q i)‖ * l * (‖deriv (L i) (ρ i * I)‖ * (ρ i * Real.pi)) := by rw [hq]; ring
      rw [e2]
      have h5 : σ / 2 / K ≤ ‖deriv (localCoord d.f) (l * q i)‖ * l := by rw [div_le_iff₀ hK0]; linarith
      exact div_le_div₀ (mul_nonneg (by positivity) (hdL i).le) (mul_le_mul h5 (hm2' i) hm2.le (by positivity)) hfp n1)
    ((hC1 i).image _ (dilationHomeo hl.ne').continuous.continuousOn) ⟨pole, hC2 i, rfl⟩
    ((image_mono (hC3 i)).trans hcl)
    (by
      have e3 : lsph (fun w => (l : ℂ) * L i w) '' {w | 0 ≤ w.im ∧ ‖w‖ = ρ i} =
        dilationHomeo hl.ne' '' (lsph (L i) '' {w | 0 ≤ w.im ∧ ‖w‖ = ρ i}) := by rw [image_image]; rfl
      rw [e3]
      exact (disjoint_image_iff (dilationHomeo hl.ne').injective).2 (hC4 i))
    (by rintro _ ⟨w, hw, rfl⟩; exact ⟨_, hC5 i ⟨w, hw, rfl⟩, rfl⟩)
  refine ⟨_, _, g1, fun p hp => ?_, g3, g4, fun Y h3 h4 h5 h6 => ?_, fun W h3 h4 ⟨u, hu, h5, h6⟩ h7 => ?_, ?_⟩
  · obtain ⟨w, ⟨hw1, hw2⟩, rfl⟩ := g2 hp
    by_cases k : lsph (fun w => (l : ℂ) * L i w) w ∈ half
    · exact Or.inl k
    · refine Or.inr (by_contra fun k' => hoff w hw2 (hrW _ (lsph_mem_cl hD hw2 hw1) k k'))
  · have hYT : Y ⊆ Tset d S := h3.subset_connectedComponentIn h5 fun p hp => ⟨h4 hp, h6 ⟨p, hp, rfl⟩⟩
    have key : ∀ p ∈ Y, ∃ w : ℂ, 0 ≤ w.im ∧ ‖w‖ ≤ r i ∧ lsph (fun w => (l : ℂ) * L i w) w = p := by
      intro p hp
      have hp1 := hYT hp
      induction p using OnePoint.rec with
      | infty =>
        have hpp := (connectedComponentIn_subset _ _ hp1).2
        exact absurd (hpF _ N17_2Chart.pole_mem N17_2Comp.pole_not_mem_half (pole_notMem_seg ℓ)).2 (disjoint_left.1 hSO hpp)
      | coe v =>
        obtain ⟨w, w1, w2, w3⟩ := hi.hold ((l : ℂ)⁻¹ * v) (by
          show pt (l * ((l : ℂ)⁻¹ * v)) ∈ Tset d S
          rw [mul_inv_cancel_left₀ hlc]
          exact hp1)
        refine ⟨w, w1, w2, ?_⟩
        show pt (l * L i w) = pt v
        rw [w3, mul_inv_cancel_left₀ hlc]
    refine ⟨fun p hp => ?_, disjoint_left.2 fun p hp => ?_⟩
    · obtain ⟨w, w1, w2, rfl⟩ := key p hp
      exact (g5 w w1 w2).1
    · obtain ⟨w, w1, w2, rfl⟩ := key p hp
      exact (g5 w w1 w2).2
  · have hu1 : u ∈ Wset d O5 := hrW u (h4 hu) h5 h6
    have hWW : W ⊆ Wset d O5 := by
      have h8 := h3.subset_connectedComponentIn hu (F := closure half ∩ d.f ⁻¹' O5) fun p hp => ⟨h4 hp, h7 ⟨p, hp, rfl⟩⟩
      rwa [← connectedComponentIn_eq hu1] at h8
    refine disjoint_left.2 fun p hp k => ?_
    obtain ⟨w, ⟨-, hw2⟩, rfl⟩ := g2 k
    exact hoff w hw2 (hWW hp)
  · have e4 : level (d.f (lgate (fun w => (l : ℂ) * L i w) (ρ i) (a i) rCenter)) = Real.log ‖localCoord d.f (l * q i)‖ := by
      show Real.log ‖value (d.f (pt (l * L i (semiPt 0 (ρ i) 1 (a i) rCenter))))‖ = _
      rw [semi_center']
      rfl
    show |level (d.f (lgate (fun w => (l : ℂ) * L i w) (ρ i) (a i) rCenter))| ≤ _
    rw [e4]
    have l1 := Real.log_le_log hfp n1
    have l2 := Real.log_le_log hP0 n2
    rw [Real.log_mul hK0.ne' hP0.ne'] at l1
    rw [Real.log_mul hK0.ne' hfp.ne'] at l2
    have l3 := neg_abs_le (Real.log ‖P‖)
    have l4 := le_abs_self (Real.log ‖P‖)
    exact abs_le.2 ⟨by linarith, by linarith⟩

end IGBlueprint.Lib.N11_4Rga
