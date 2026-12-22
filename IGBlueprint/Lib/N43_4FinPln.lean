import IGBlueprint.Lib.N43_2FinCtc
import IGBlueprint.Lib.N43_4FinDefs

/-!
# Node 43.4: two rays from interior seeds, in positions

For `k ≤ 2`: rays of opposite angles never meet (`half_opp`), rays of the same angle go on together after a common point
(`half_same`), and a ray misses a given point (`half_ne`). First in the plane, then in the half-plane by `copy_plane`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N43_4Fin

open IGBlueprint IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N43_2Fin

variable {k θ : ℝ} {b : Steps} {z w : ℂ} {F : WPField (sd k).r → PlaneRay}

/-- Below two no odd multiple of half a period is an allowed gap. -/
theorem no_half_gap (hk : flowing k) (hk' : k ≤ 2) {j : ℤ} {Δ : ℝ} (hj : Δ = (2 * j + 1) * (π * chi k))
    (h1 : -π * chi k < Δ) (h2 : Δ < 2 * lam k - π * chi k) : False := by
  have hχ := chi_pos' hk
  have hs := (N28_3.sqrt_facts hk.1).1
  have hl : (4 - k) * lam k = fullTurn * chi k := N28_3.four_sub_mul_lam hk.1
  have hlam : 0 < lam k := div_pos Real.pi_pos hs
  have hp : 0 < π * chi k := mul_pos Real.pi_pos hχ
  have h3 : 2 * lam k ≤ 2 * (π * chi k) := by
    unfold fullTurn at hl
    nlinarith
  have hj1 : (2 * j + 1 : ℝ) < 1 := by
    by_contra hcon
    have := mul_le_mul_of_nonneg_right (not_lt.1 hcon) hp.le
    linarith
  have hj2 : (-1 : ℝ) < 2 * j + 1 := by
    by_contra hcon
    have := mul_le_mul_of_nonneg_right (not_lt.1 hcon) hp.le
    linarith
  have hj1' : 2 * j + 1 < 1 := by exact_mod_cast hj1
  have hj2' : -1 < 2 * j + 1 := by exact_mod_cast hj2
  omega

theorem apart_pi (θ : ℝ) : Apart θ (θ + π) := fun j hj => by
  have h1 : (1 : ℝ) = j * 2 := mul_right_cancel₀ Real.pi_ne_zero (by linarith)
  have h2 : (1 : ℤ) = j * 2 := by exact_mod_cast h1
  omega

/-- **Opposite angles in the plane.** -/
theorem plane_opp (hk : flowing k) (hk' : k ≤ 2) (hF : PlaneVersion (sd k) F) (θ : ℝ) (z w : ℂ) :
    ∀ᵐ g ∂plaw (sd k), ∀ s t, ln F θ z g s ≠ ln F (θ + π) w g t := by
  have h27 : N28_4Fin.Frozen27_5 := N29_12Fin.frozen27_5
  have h83 : k ≤ 8 / 3 := by linarith
  obtain ⟨S, -, hS, hS'⟩ := exists_ray_sample hk hF θ z
  obtain ⟨T, -, hT, hT'⟩ := exists_ray_sample hk hF (θ + π) w
  filter_upwards [ae_fresh_local2 h27 hk hF θ (θ + π) hS hS' hT hT', hS', hT', ae_ray hk hF θ z, ae_ray hk hF (θ + π) w,
    ae_injective hk h83 hF θ z, ae_injective hk h83 hF (θ + π) w] with h h1 ⟨i, hi⟩ ⟨j, hj⟩ hx hy i1 i2 s t hst
  have hfx := hx.fine i z
  have hfy := hy.fine j w
  rw [← hi] at hfx
  rw [← hj] at hfy
  have hsA : s ∈ N25_6Fin.Alive (around ⊤ z) (S h) := by rw [hi, hx.alive]; trivial
  have htA : t ∈ N25_6Fin.Alive (around ⊤ w) (T h) := by rw [hj, hy.alive]; trivial
  have hpa : ∀ r, (Passage.fromRay ⊤ z (S h) (sd k) θ 0).pos r = ln F θ z h r := fun r => by rw [hi]; exact hx.pos_eq r
  have hpb : ∀ r, (Passage.fromRay ⊤ w (T h) (sd k) (θ + π) 0).pos r = ln F (θ + π) w h r := fun r => by rw [hj]; exact hy.pos_eq r
  have hs : Fr (ln F θ z h) s := fr_of_ridge (hx.ridge z) (hx.ne_seed s) fun r hr he => hr.ne (i1 he)
  have ht : Fr (ln F (θ + π) w h) t := fr_of_ridge (hy.ridge w) (hy.ne_seed t) fun r hr he => hr.ne (i2 he)
  have hfr : (Passage.fromRay ⊤ z (S h) (sd k) θ 0).freshAt (Passage.fromRay ⊤ w (T h) (sd k) (θ + π) 0) s t := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hi]; exact hx.fresh_iff.2 hs
    · rw [hj]; exact hy.fresh_iff.2 ht
    · rw [hpa, hpb]; exact hst
  obtain ⟨O, H, hrule⟩ := h1 s t hfr
  have la := hfx.isPath (p := sd k) (θ := θ) (j := 0)
  have lb := hfy.isPath (p := sd k) (θ := θ + π) (j := 0)
  have hout : ¬ (Passage.fromRay ⊤ z (S h) (sd k) θ 0).matchedOut (Passage.fromRay ⊤ w (T h) (sd k) (θ + π) 0) k s t := fun h2 =>
    not_raises hk (apart_pi θ) (raises_of_out (la.arc s hsA) (lb.arc t htA) ((N28_2Fin.matchedOut_iff la lb hsA htA).1 h2))
  obtain ⟨-, ⟨e, d, hd⟩, h2, -⟩ := hrule.2.1 fun h2 => hout (hrule.1 h2).2
  obtain ⟨h3, ⟨m, hm⟩, -⟩ := h2 e d hd
  change d = (-(θ + π) * chi k - (0 : ℤ) * (sd k).r) - (-θ * chi k - (0 : ℤ) * (sd k).r) + m * period k at hm
  unfold period at hm
  push_cast at hm
  cases e
  · refine no_half_gap hk hk' (j := -m) (Δ := Side.sign .left * d) ?_ h3.1 h3.2
    show (-1 : ℝ) * d = _
    rw [hm]; push_cast; ring
  · refine no_half_gap hk hk' (j := m - 1) (Δ := Side.sign .right * d) ?_ h3.1 h3.2
    show (1 : ℝ) * d = _
    rw [hm]; push_cast; ring

/-- Two half-plane rays up to given live times are plane rays of one field. -/
theorem copy_two (hk : flowing k) (hF : PlaneVersion (sd k) F) (hb : b.valid) (hz : z ∈ H) (hw : w ∈ H) (θ φ : ℝ)
    {Q : Set PlaneField} (hQ : ∀ᵐ g ∂plaw (sd k), g ∈ Q) :
    ∀ᵐ h ∂b.law, ∀ s ∈ Lv k θ b z h, ∀ t ∈ Lv k φ b w h, ∃ g ∈ Q, Xr k θ b z h s = ln F θ z g s ∧ Xr k φ b w h t = ln F φ w g t := by
  have h1 := copy_plane (ι := Bool) hk hF hb (fun i => if i then z else w) (fun i => if i then θ else φ)
    (fun i => by cases i <;> simpa) hQ
  filter_upwards [h1, ae_fine_half (θ := θ) hk hb hz, ae_fine_half (θ := φ) hk hb hw] with h h2 h3 h4 s hs t ht
  obtain ⟨n₁, hn₁⟩ := before_exit hz h3 hs
  obtain ⟨n₂, hn₂⟩ := before_exit hw h4 ht
  obtain ⟨g, hg, -, h5⟩ := h2 (max n₁ n₂)
  obtain ⟨z1, a1⟩ := hn₁ _ (le_max_left _ _)
  obtain ⟨w1, a2⟩ := hn₂ _ (le_max_right _ _)
  obtain ⟨T, -, -, b2, b3⟩ := h5 true z1
  obtain ⟨T', -, -, c2, c3⟩ := h5 false w1
  exact ⟨g, hg, b3 s (a1 T b2).le, c3 t (a2 T' c2).le⟩

theorem exists_version (hk : flowing k) : ∃ F, PlaneVersion (sd k) F :=
  (graph28_3 N29_12Fin.frozen27_5 N28_2Proof.n28_2 hk).2.1

/-- **Opposite angles in the half-plane.** -/
theorem half_opp (hk : flowing k) (hk' : k ≤ 2) (hb : b.valid) (hz : z ∈ H) (hw : w ∈ H) :
    ∀ᵐ h ∂b.law, ∀ s ∈ Lv k θ b z h, ∀ t ∈ Lv k (θ + π) b w h, Xr k θ b z h s ≠ Xr k (θ + π) b w h t := by
  obtain ⟨F, hF⟩ := exists_version hk
  filter_upwards [copy_two hk hF hb hz hw θ (θ + π) (plane_opp hk hk' hF θ z w)] with h h1 s hs t ht
  obtain ⟨g, hg, e1, e2⟩ := h1 s hs t ht
  rw [e1, e2]; exact hg s t

/-- **A ray misses a given point.** -/
theorem half_ne (hk : flowing k) (hb : b.valid) (hz : z ∈ H) (hzw : z ≠ w) :
    ∀ᵐ h ∂b.law, ∀ s ∈ Lv k θ b z h, Xr k θ b z h s ≠ w := by
  obtain ⟨F, hF⟩ := exists_version hk
  filter_upwards [copy_two hk hF hb hz hz θ θ (ae_ne hk hF θ hzw)] with h h1 s hs
  obtain ⟨g, hg, e1, -⟩ := h1 s hs s hs
  rw [e1]; exact hg s

/-- **The same angle in the half-plane.** -/
theorem half_same (hk : flowing k) (hk' : k ≤ 2) (hb : b.valid) (hz : z ∈ H) (hw : w ∈ H) :
    ∀ᵐ h ∂b.law, ∀ s ∈ Lv k θ b w h, ∀ t ∈ Lv k θ b z h, Xr k θ b w h s = Xr k θ b z h t →
      ∀ s' ∈ Lv k θ b w h, s ≤ s' → ∃ t' ∈ Lv k θ b z h, t ≤ t' ∧ Xr k θ b z h t' = Xr k θ b w h s' := by
  obtain ⟨F, hF⟩ := exists_version hk
  have hQ : ∀ᵐ g ∂plaw (sd k), ∀ s t, ln F θ w g s = ln F θ z g t → Mat (ln F θ w g) (ln F θ z g) s t := by
    filter_upwards [ae_contact N29_12Fin.frozen27_5 N28_2Proof.n28_2 hk (graph28_3 N29_12Fin.frozen27_5 N28_2Proof.n28_2 hk).1 hF θ w z,
      ae_ray hk hF θ w, ae_ray hk hF θ z] with g h1 h2 h3 s t hst
    exact mat_of_rule (h2.ridge w) (h3.ridge z) (fun s t hst => (h1 s t hst).1) ((h1 s t hst).2 (by linarith))
  have h1 := copy_plane (ι := Bool) hk hF hb (fun i => if i then w else z) (fun _ => θ) (fun i => by cases i <;> simpa) hQ
  filter_upwards [h1, ae_fine_half (θ := θ) hk hb hz, ae_fine_half (θ := θ) hk hb hw] with h h2 h3 h4 s hs t ht hst s' hs' hss
  have P1 := path_of_fine h3
  obtain ⟨n₂, hn₂⟩ := before_exit hz h3 ht
  obtain ⟨n₃, hn₃⟩ := before_exit hw h4 hs'
  obtain ⟨g, hg, -, h5⟩ := h2 (max n₂ n₃)
  obtain ⟨z1, a2⟩ := hn₂ _ (le_max_left _ _)
  obtain ⟨w1, a3⟩ := hn₃ _ (le_max_right _ _)
  obtain ⟨T, hT, b1, b2, b3⟩ := h5 true w1
  obtain ⟨T', hT', c1, c2, c3⟩ := h5 false z1
  simp only [ite_true] at hT b1 b2 b3
  simp only [Bool.false_eq_true, ite_false] at hT' c1 c2 c3
  have d2 := a2 T' c2
  have d3 := a3 T b2
  obtain ⟨e, he⟩ := hg s t (by rw [← b3 s (hss.trans d3.le), ← c3 t d2.le]; exact hst)
  have hlt : ((e ⟨s', hss⟩ : Ici t) : ℝ) < T' := by
    by_contra hcon
    have h7 : t ≤ T' := d2.le
    have h8 : e.symm ⟨T', h7⟩ ≤ ⟨s', hss⟩ := by
      rw [← e.symm_apply_apply ⟨s', hss⟩]
      exact e.symm.monotone (not_lt.1 hcon)
    have h9 : ((e.symm ⟨T', h7⟩ : Ici s) : ℝ) ≤ s' := h8
    refine c2 ?_
    rw [c3 T' le_rfl]
    have h10 := he (e.symm ⟨T', h7⟩)
    rw [e.apply_symm_apply] at h10
    change ln F θ z g T' = _ at h10
    rw [h10, ← b3 _ (h9.trans d3.le)]
    exact b1 _ (h9.trans_lt d3)
  refine ⟨e ⟨s', hss⟩, P1.oc.out ht hT' ⟨(e ⟨s', hss⟩).2, hlt.le⟩, (e ⟨s', hss⟩).2, ?_⟩
  rw [c3 _ hlt.le, b3 _ d3.le]
  exact he ⟨s', hss⟩

end IGBlueprint.Lib.N43_4Fin
