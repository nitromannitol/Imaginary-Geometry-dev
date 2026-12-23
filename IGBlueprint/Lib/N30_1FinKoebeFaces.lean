import IGBlueprint.Lib.N30_1FinKoebeDefs
import IGBlueprint.Lib.N30_1WindowConnectivity
import InteractingSLE.Foundations.Topology.PathComplement.Torhorst
import QuantumZipper.Proofs.Complex.BasicsUnivalent

/-!
# Node 30.1: circular uniformization of the faces

`goalFaces : GoalKoebe → GoalBoundary → GoalCharts → GoalFaces`.

1. `faces_inv_ball`, `faces_exists_circular`: `w ↦ ρ / (w - c₀)` maps the outside of finitely many disjoint
   closed discs, one of them of centre `c₀` and radius `ρ`, onto a circular domain without `0`.
2. `faces_chart_of_round`: a face `A ∋ p` whose image under `z ↦ 1 / (z - p)` is the domain with holes `K`,
   with `Round K`, is the conformal image of a circular domain; `p` corresponds to `0`.
3. `faces_exists_config`: the holes are the images of the complementary components of `A` in the sphere.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex

namespace IGBlueprint.Lib.N30_1FinKoebe

open IGBlueprint
open SphereTopology (toPole toPole_apply_pt toPole_self invert_pt_of_ne invert_pole
  image_preimage_pt isConnected_preimage_pt)

/-! ### Discs under an inversion -/

/-- The inversion which maps the outside of the disc of centre `c₀` and radius `ρ` onto the unit
disc maps a closed disc without `c₀` onto a closed disc without `0`. -/
theorem faces_inv_ball {c₀ c : ℂ} {ρ r : ℝ} (hρ : 0 < ρ) (hr : 0 < r) (hc : c₀ ∉ closedBall c r) :
    ∃ (a : ℂ) (s : ℝ), 0 < s ∧ (0 : ℂ) ∉ closedBall a s ∧
      ∀ w, w ≠ c₀ → ((ρ : ℂ) / (w - c₀) ∈ closedBall a s ↔ w ∈ closedBall c r) := by
  set b : ℂ := c - c₀ with hb
  have hbr : r < ‖b‖ := by
    rw [mem_closedBall, not_le, dist_comm, dist_eq_norm] at hc
    exact hc
  set N : ℝ := ‖b‖ ^ 2 - r ^ 2 with hN
  have hN0 : 0 < N := by rw [hN]; nlinarith
  have key : ∀ u : ℂ, u ≠ 0 →
      ((ρ : ℂ) / u ∈ closedBall ((ρ / N : ℝ) * starRingEnd ℂ b) (ρ * r / N) ↔ ‖u - b‖ ≤ r) := by
    intro u hu
    have hu0 : 0 < ‖u‖ := norm_pos_iff.mpr hu
    have hNc : (N : ℂ) ≠ 0 := ofReal_ne_zero.mpr hN0.ne'
    have e1 : (ρ : ℂ) / u - (ρ / N : ℝ) * starRingEnd ℂ b
        = ((ρ / N : ℝ) : ℂ) * ((N - starRingEnd ℂ b * u) / u) := by
      push_cast
      field_simp
    have e2 : ‖(N : ℂ) - starRingEnd ℂ b * u‖ ^ 2 - (r * ‖u‖) ^ 2 = N * (‖u - b‖ ^ 2 - r ^ 2) := by
      have h1 : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z => by
        rw [← normSq_eq_norm_sq, normSq_apply]; ring
      rw [mul_pow, hN, h1, h1, h1, h1]
      simp only [sub_re, sub_im, mul_re, mul_im, ofReal_re, ofReal_im, conj_re, conj_im]
      ring
    rw [mem_closedBall, dist_eq_norm, e1, norm_mul, norm_real, Real.norm_of_nonneg (by positivity),
      norm_div, show ρ * r / N = ρ / N * r by ring, mul_le_mul_iff_right₀ (by positivity),
      div_le_iff₀ hu0]
    constructor
    · intro h
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
      have h3 : ‖u - b‖ ^ 2 - r ^ 2 ≤ 0 := by
        by_contra h4
        nlinarith [mul_pos hN0 (not_le.mp h4)]
      exact (sq_le_sq₀ (norm_nonneg _) hr.le).mp (by linarith)
    · intro h
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
      refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
      nlinarith [mul_nonneg hN0.le (sub_nonneg.mpr h2)]
  refine ⟨(ρ / N : ℝ) * starRingEnd ℂ b, ρ * r / N, by positivity, ?_, fun w hw => ?_⟩
  · rw [mem_closedBall, dist_eq_norm, zero_sub, norm_neg, norm_mul, norm_real,
      Real.norm_of_nonneg (by positivity), RCLike.norm_conj, not_le,
      show ρ * r / N = ρ / N * r by ring]
    exact mul_lt_mul_of_pos_left hbr (by positivity)
  · rw [key _ (sub_ne_zero.mpr hw), mem_closedBall, dist_eq_norm, hb, sub_sub_sub_cancel_right]

/-- The outside of finitely many disjoint closed discs is a circular domain in the coordinate in
which one of the discs is the outside of the unit disc. -/
theorem faces_exists_circular {n : ℕ} (c : Fin n → ℂ) (r : Fin n → ℝ) (hr : ∀ j, 0 < r j)
    (hd : ∀ i j, i ≠ j → Disjoint (closedBall (c i) (r i)) (closedBall (c j) (r j))) (j₀ : Fin n) :
    ∃ O : Set ℂ, circularDomain O ∧ (0 : ℂ) ∈ O ∧ ∀ w, w ≠ c j₀ →
      ((r j₀ : ℂ) / (w - c j₀) ∈ O ↔ w ∈ dom fun j => closedBall (c j) (r j)) := by
  obtain _ | l := n
  · exact j₀.elim0
  have hc : ∀ k : Fin l, c j₀ ∉ closedBall (c (j₀.succAbove k)) (r (j₀.succAbove k)) := fun k h =>
    disjoint_left.mp (hd j₀ (j₀.succAbove k) (Fin.succAbove_ne j₀ k).symm)
      (mem_closedBall_self (hr j₀).le) h
  choose a s hs h0 hiff using fun k : Fin l => faces_inv_ball (hr j₀) (hr (j₀.succAbove k)) (hc k)
  have hρ : (r j₀ : ℂ) ≠ 0 := ofReal_ne_zero.mpr (hr j₀).ne'
  -- every point `ζ ≠ 0` is `ρ / (w - c₀)`
  have hw : ∀ ζ : ℂ, ζ ≠ 0 → c j₀ + r j₀ / ζ ≠ c j₀ ∧
      (r j₀ : ℂ) / (c j₀ + r j₀ / ζ - c j₀) = ζ := fun ζ hζ =>
    ⟨fun h => div_ne_zero hρ hζ (by simpa using h), by rw [add_sub_cancel_left]; field_simp⟩
  have hne : ∀ k ζ, ζ ∈ closedBall (a k) (s k) → ζ ≠ 0 := fun k ζ h e => h0 k (e ▸ h)
  have hback : ∀ k ζ, ζ ∈ closedBall (a k) (s k) →
      c j₀ + r j₀ / ζ ∈ closedBall (c (j₀.succAbove k)) (r (j₀.succAbove k)) := fun k ζ h => by
    obtain ⟨h1, h2⟩ := hw ζ (hne k ζ h)
    exact (hiff k _ h1).mp (h2.symm ▸ h)
  have hunit : ∀ w, w ≠ c j₀ → ((r j₀ : ℂ) / (w - c j₀) ∈ D ↔ w ∉ closedBall (c j₀) (r j₀)) := by
    intro w hw
    have h1 : 0 < ‖w - c j₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hw)
    rw [D, mem_ball_zero_iff, norm_div, norm_real, Real.norm_of_nonneg (hr j₀).le, div_lt_one h1,
      mem_closedBall, dist_eq_norm, not_le]
  refine ⟨D \ ⋃ k, closedBall (a k) (s k), ⟨l, a, s, fun k => ⟨hs k, fun ζ hζ => ?_⟩,
    fun i k hik => disjoint_left.mpr fun ζ h1 h2 => ?_, rfl⟩, ⟨?_, ?_⟩, fun w hwc => ?_⟩
  · obtain ⟨h1, h2⟩ := hw ζ (hne k ζ hζ)
    rw [← h2, hunit _ h1]
    exact fun h => disjoint_left.mp (hd _ _ (Fin.succAbove_ne j₀ k)) (hback k ζ hζ) h
  · exact disjoint_left.mp (hd _ _ fun h => hik (Fin.succAbove_right_injective h))
      (hback i ζ h1) (hback k ζ h2)
  · exact mem_ball_self one_pos
  · simpa only [mem_iUnion, not_exists] using h0
  · simp only [dom, Set.mem_sdiff, mem_compl_iff, mem_iUnion, not_exists]
    rw [hunit w hwc, Fin.forall_iff_succAbove j₀]
    exact and_congr Iff.rfl (forall_congr' fun k => not_congr (hiff k w hwc))

/-! ### The chart of a face -/

/-- Koebe's map for the inverted face gives a conformal map from a circular domain. -/
theorem faces_chart_of_round {n : ℕ} {K : Fin n → Set ℂ} (hK : Round K) (j₀ : Fin n) {A : Set ℂ}
    (hA : IsOpen A) {p : ℂ} (hp : p ∈ A) (hKA : ∀ w, w ∈ dom K ↔ w ≠ 0 ∧ w⁻¹ + p ∈ A) :
    ∃ (O : Set ℂ) (φ : ℂ → ℂ), circularDomain O ∧ DifferentiableOn ℂ φ O ∧ BijOn φ O A := by
  obtain ⟨c, r, f, hr, hd, hf, hbij, hinf⟩ := hK
  obtain ⟨O, hO, h0, hiff⟩ := faces_exists_circular c r hr hd j₀
  have hρ : (r j₀ : ℂ) ≠ 0 := ofReal_ne_zero.mpr (hr j₀).ne'
  have hne : ∀ w ∈ dom (fun j => closedBall (c j) (r j)), w ≠ c j₀ := fun w hw h =>
    hw (mem_iUnion.mpr ⟨j₀, h ▸ mem_closedBall_self (hr j₀).le⟩)
  have hmem : ∀ z ∈ A, z ≠ p → (z - p)⁻¹ ∈ dom K := fun z hz hzp =>
    (hKA _).mpr ⟨inv_ne_zero (sub_ne_zero.mpr hzp), by rwa [inv_inv, sub_add_cancel]⟩
  let g : ℂ → ℂ := fun z => if z = p then 0 else (r j₀ : ℂ) / (f (z - p)⁻¹ - c j₀)
  have gp : g p = 0 := ite_eq_left rfl
  have gz : ∀ z, z ≠ p → g z = (r j₀ : ℂ) / (f (z - p)⁻¹ - c j₀) := fun z hz => ite_eq_right hz
  have hfne : ∀ z ∈ A, z ≠ p → f (z - p)⁻¹ - c j₀ ≠ 0 := fun z hz hzp =>
    sub_ne_zero.mpr (hne _ (hbij.mapsTo (hmem z hz hzp)))
  have hgd : DifferentiableOn ℂ g A := by
    refine (differentiableOn_compl_singleton_and_continuousAt_iff (hA.mem_nhds hp)).mp ⟨?_, ?_⟩
    · have h1 : DifferentiableOn ℂ (fun z => (z - p)⁻¹) (A \ {p}) := fun z hz =>
        ((differentiableAt_id.sub_const p).inv (sub_ne_zero.mpr hz.2)).differentiableWithinAt
      have h2 : DifferentiableOn ℂ (fun z => f (z - p)⁻¹) (A \ {p}) :=
        hf.comp h1 fun z hz => hmem z hz.1 hz.2
      exact ((differentiableOn_const _).div (h2.sub_const _) fun z hz => hfne z hz.1 hz.2).congr
        fun z hz => gz z hz.2
    · rw [← continuousWithinAt_compl_self, ContinuousWithinAt, gp]
      have h1 : Tendsto (fun z : ℂ => z - p) (𝓝[≠] p) (𝓝[≠] 0) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
        · exact ((continuous_id.sub continuous_const).tendsto' p 0 (sub_self p)).mono_left
            nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with z hz using sub_ne_zero.mpr hz
      have h2 := hinf.comp (tendsto_inv₀_nhdsNE_zero.comp h1)
      have h3 : Tendsto (fun w : ℂ => (r j₀ : ℂ) / (w - c j₀)) (Bornology.cobounded ℂ) (𝓝 0) := by
        have h4 : Tendsto (fun w : ℂ => w - c j₀) (Bornology.cobounded ℂ) (Bornology.cobounded ℂ) := by
          simpa only [sub_eq_add_neg] using tendsto_add_const_cobounded (-c j₀)
        simpa only [div_eq_mul_inv, mul_zero, Function.comp_def] using
          (tendsto_inv₀_cobounded.comp h4).const_mul (r j₀ : ℂ)
      refine (h3.comp h2).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z hz using (gz z hz).symm
  have hgi : InjOn g A := by
    intro z hz z' hz' h
    by_cases h1 : z = p <;> by_cases h2 : z' = p
    · rw [h1, h2]
    · rw [h1, gp, gz z' h2] at h
      exact absurd h.symm (div_ne_zero hρ (hfne z' hz' h2))
    · rw [h2, gp, gz z h1] at h
      exact absurd h (div_ne_zero hρ (hfne z hz h1))
    · rw [gz z h1, gz z' h2, div_eq_div_iff (hfne z hz h1) (hfne z' hz' h2)] at h
      have h3 := hbij.injOn (hmem z' hz' h2) (hmem z hz h1) (sub_left_inj.mp (mul_left_cancel₀ hρ h))
      exact (sub_left_inj.mp (inv_injective h3)).symm
  have hgO : g '' A = O := by
    ext ζ
    constructor
    · rintro ⟨z, hz, rfl⟩
      by_cases h : z = p
      · rwa [h, gp]
      · rw [gz z h]
        have h1 := hbij.mapsTo (hmem z hz h)
        exact (hiff _ (hne _ h1)).mpr h1
    · intro hζ
      by_cases h : ζ = 0
      · exact ⟨p, hp, gp.trans h.symm⟩
      · have h1 : c j₀ + r j₀ / ζ ≠ c j₀ := fun e => div_ne_zero hρ h (by simpa using e)
        have h2 : (r j₀ : ℂ) / (c j₀ + r j₀ / ζ - c j₀) = ζ := by
          rw [add_sub_cancel_left]; field_simp
        obtain ⟨w, hw, hwf⟩ := hbij.surjOn ((hiff _ h1).mp (h2.symm ▸ hζ))
        obtain ⟨hw0, hwA⟩ := (hKA w).mp hw
        refine ⟨w⁻¹ + p, hwA, ?_⟩
        rw [gz _ (by simpa using hw0), add_sub_cancel_right, inv_inv, hwf, h2]
  let G := QuantumZipper.CA.univalentOPH hA hgd hgi
  have hGt : G.target = O := hgO
  refine ⟨O, G.symm, hO, ?_, ?_⟩
  · rw [← hgO]
    exact QuantumZipper.CA.differentiableOn_univalentOPH_symm hA hgd hgi
  · rw [← hGt]
    exact G.symm.bijOn

/-! ### The holes of the inverted face -/

/-- The complementary components of a face in the sphere, seen from a point `p` of the face. -/
theorem faces_exists_config {A : Set ℂ} (hA : IsOpen A) (hAc : IsConnected A) {p : ℂ} (hp : p ∈ A)
    (hfin : (componentsOf (pt '' A)ᶜ).Finite)
    (hC : ∀ C ∈ componentsOf (pt '' A)ᶜ, IsCompact C ∧ IsConnected C ∧ C.Nontrivial) :
    ∃ (n : ℕ) (K : Fin n → Set ℂ), Nonempty (Fin n) ∧ Config K ∧
      ∀ w, w ∈ dom K ↔ w ≠ 0 ∧ w⁻¹ + p ∈ A := by
  have : Finite (componentsOf (pt '' A)ᶜ) := hfin
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin (componentsOf (pt '' A)ᶜ)
  let C : Fin n → Set Sph := fun j => (e.symm j : Set Sph)
  have hCj : ∀ j, C j ∈ componentsOf (pt '' A)ᶜ := fun j => (e.symm j).2
  have hsub : ∀ j, C j ⊆ (pt '' A)ᶜ := fun j => SphereTopology.isComp_subset (hCj j)
  have hmem : ∀ x ∈ (pt '' A)ᶜ, ∃ j, x ∈ C j := fun x hx =>
    ⟨e ⟨_, x, hx, rfl⟩, by
      simp only [C, Equiv.symm_apply_apply]; exact mem_connectedComponentIn hx⟩
  have hpC : ∀ j, pole ∉ toPole p '' C j := by
    rintro j ⟨x, hx, he⟩
    rw [← toPole_self p] at he
    exact hsub j ((toPole p).injective he ▸ hx) (mem_image_of_mem pt hp)
  let K : Fin n → Set ℂ := fun j => pt ⁻¹' (toPole p '' C j)
  have hKi : ∀ j, pt '' K j = toPole p '' C j := fun j => image_preimage_pt (hpC j)
  have hval : ∀ w : ℂ, w ≠ 0 → toPole p (pt (w⁻¹ + p)) = pt w := fun w hw => by
    rw [toPole_apply_pt, add_sub_cancel_right, invert_pt_of_ne (inv_ne_zero hw), inv_inv]
  have hval0 : toPole p pole = pt 0 := rfl
  have hKA : ∀ w, w ∈ dom K ↔ w ≠ 0 ∧ w⁻¹ + p ∈ A := by
    intro w
    have h1 : ∀ x : Sph, toPole p x = pt w → (w ∈ dom K ↔ x ∈ pt '' A) := by
      intro x hx
      rw [← not_iff_not]
      simp only [dom, mem_compl_iff, not_not, mem_iUnion]
      constructor
      · rintro ⟨j, y, hy, he⟩
        exact hsub j ((toPole p).injective (he.trans hx.symm) ▸ hy)
      · intro h
        obtain ⟨j, hj⟩ := hmem x h
        exact ⟨j, x, hj, hx⟩
    by_cases hw : w = 0
    · rw [h1 pole (hw ▸ hval0)]
      exact iff_of_false (fun ⟨z, _, hz⟩ => OnePoint.coe_ne_infty z hz) fun h => h.1 hw
    · rw [h1 _ (hval w hw)]
      exact ⟨fun ⟨z, hz, he⟩ => ⟨hw, OnePoint.coe_injective he ▸ hz⟩,
        fun h => mem_image_of_mem pt h.2⟩
  refine ⟨n, K, ?_, ⟨fun j => ?_, fun j => ?_, fun j => ?_, fun i j hij => ?_, ?_⟩, hKA⟩
  · obtain ⟨j, -⟩ := hmem pole fun ⟨z, _, hz⟩ => OnePoint.coe_ne_infty z hz
    exact ⟨j⟩
  · have h := OnePoint.isOpenEmbedding_coe.isInducing.isCompact_iff (s := K j)
    exact h.mpr ((hKi j).symm ▸ (hC _ (hCj j)).1.image (toPole p).continuous)
  · exact isConnected_preimage_pt
      ((hC _ (hCj j)).2.1.image _ (toPole p).continuous.continuousOn) (hpC j)
  · have h : (pt '' K j).Nontrivial := (hKi j).symm ▸ (hC _ (hCj j)).2.2.image (toPole p).injective
    exact nontrivial_of_image _ _ h
  · refine disjoint_left.mpr fun w h1 h2 => hij ?_
    obtain ⟨x, hx, hxw⟩ := h1
    obtain ⟨y, hy, hyw⟩ := h2
    have hxy : y = x := (toPole p).injective (hyw.trans hxw.symm)
    rw [hxy] at hy
    obtain ⟨a, ha, hCa⟩ := hCj i
    obtain ⟨b, hb, hCb⟩ := hCj j
    have h3 : C i = C j := by
      rw [hCa] at hx ⊢
      rw [hCb] at hy ⊢
      rw [connectedComponentIn_eq hx, connectedComponentIn_eq hy]
    exact e.symm.injective (Subtype.ext h3)
  · obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp hA p hp
    have hEq : dom K = (fun z : ℂ => (z - p)⁻¹) '' (A \ {p}) := by
      ext w
      rw [hKA]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨w⁻¹ + p, ⟨h2, by simpa using h1⟩, by simp⟩
      · rintro ⟨z, ⟨hz, hzp⟩, rfl⟩
        exact ⟨inv_ne_zero (sub_ne_zero.mpr hzp), by simpa using hz⟩
    rw [hEq]
    refine ⟨Nonempty.image _ ⟨p + (ρ / 2 : ℝ), hball ?_, ?_⟩, ?_⟩
    · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_real, Real.norm_of_nonneg (by positivity)]
      linarith
    · simpa using hρ.ne'
    · refine (InteractingSLE.isPreconnected_diff_singleton_of_ball_subset hAc.isPreconnected hρ
        hball).image _ fun z hz => ContinuousAt.continuousWithinAt ?_
      exact (continuousAt_id.sub continuousAt_const).inv₀ (sub_ne_zero.mpr hz.2)

/-- **Circular uniformization of the faces**, from Koebe's circle domain theorem, the boundary
extension and the charts of the filled faces. -/
theorem goalFaces : GoalKoebe → GoalBoundary → GoalCharts → GoalFaces := by
  intro hk hb hch V hV hVc m w hwc hwi A hA
  have hopen : IsOpen (points V \ ⋃ i, w i '' Icc 0 1) :=
    V.isOpen.sdiff (isClosed_iUnion_of_finite fun i =>
      (isCompact_Icc.image_of_continuousOn (hwc i)).isClosed)
  obtain ⟨hAo, hAc⟩ := SphereTopology.isRegion_of_isComp hopen hA
  have hAcl : IsCompact (closure A) := hVc.of_isClosed_subset isClosed_closure
    (closure_mono ((SphereTopology.isComp_subset hA).trans sdiff_subset))
  obtain ⟨hfin, hC⟩ :=
    N30_1WindowConnectivity.finite_complementary_components_of_window_arcs hV w hwc hwi hA hAcl
  obtain ⟨p, hp⟩ := hAc.nonempty
  obtain ⟨n, K, ⟨j₀⟩, hK, hKA⟩ := faces_exists_config hAo hAc hp hfin hC
  obtain ⟨O, φ, hO, hφ, hbij⟩ := faces_chart_of_round (hk n K hK) j₀ hAo hp hKA
  obtain ⟨F, hF⟩ := hb O A φ hO hAo hAc hAcl hφ hbij (hch V hV m w hwc hwi A hA hAcl)
  exact ⟨O, F, hO, hF⟩

end IGBlueprint.Lib.N30_1FinKoebe
