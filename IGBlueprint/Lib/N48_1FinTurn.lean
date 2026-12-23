import IGBlueprint.Lib.N48_1FinPos
import IGBlueprint.Lib.N36_2FinAsmA
import IGBlueprint.Lib.N36_2FinWidSht

/-!
# Node 48.1: the field with the exchanged colors

`Turn`: the walls, the section of the field and the contour of `h`, and those of `swp k h`. The left ray of `swp k h` is the right ray of
`h`; the section changes by the constant `π χ - (N+1) r`. `turn_ae`: this holds almost surely. `geo4`: the contour and the rays from the
points of a list, from 34.4 alone.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N48_1Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
open IGBlueprint.Lib.N32_1Fin hiding CodeStep
open IGBlueprint.Lib.N32_3Fin (ctr Smp id_law seeds)
open IGBlueprint.Lib.N34_5Fin (wls Geo Sites Open34_4)
open IGBlueprint.Lib.N36_2Fin (swp measurable_swp law_swp ray_swp side_swp open_swp nf_swp per)

variable {k : ℝ} {F : WPField (sd k).r → PlaneRay} {z : ℂ}

/-- The walls, the section and the contour of a field and of the field with the exchanged colors. -/
structure Turn (k : ℝ) (z : ℂ) (L R : PlaneField → Ray) (h : PlaneField) : Prop where
  walls : ∃ (A B : PlaneRay) (N : ℤ), Nice A ∧ Nice B ∧ wls (L h) (R h) = (A.sequence, (B.addIndex N).sequence) ∧
    wls (L (swp k h)) (R (swp k h)) = (B.sequence, (A.addIndex (-N - 1)).sequence) ∧
    wallSection k L id (swp k h) = shift (wallSection k L id h) (π * chi k + ((-N - 1 : ℤ) : ℝ) * (sd k).r)
  left : (ctr k (swp k h)).side z .right = ((ctr k h).side z .left).rev
  right : (ctr k h).side z .right = ((ctr k (swp k h)).side z .left).rev
  opn : (ctr k (swp k h)).openSide z .right = (ctr k h).openSide z .left

/-- The change of the colors, twice. -/
theorem ctr_two (hk : flowing k) (h : PlaneField) : ctr k (swp k (swp k h)) = ctr k h := by
  unfold ctr
  congr 1
  rw [per hk]
  have h0 : ∀ g : PlaneField, reduceField (sd k).r g = nf (sd k).r 0 0 g := fun g => by
    show _ = reduceField _ (moveField ⊤ 0 0 g)
    congr 1
    refine N25_2.fld_ext fun φ => ?_
    rw [moveField_apply (maps_top 0)]
    have : bk 0 (maps_top 0) φ = φ := by ext w; rw [bk_apply, sub_zero]
    rw [this]; ring
  rw [h0, h0, nf_swp hk, nf_swp hk]
  show reduceField _ _ = reduceField _ _
  have e2 : moveField ⊤ 0 (0 + (sd k).r / 2 + (sd k).r / 2) h = shift (moveField ⊤ 0 0 h) ((1 : ℤ) * (sd k).r) := by
    refine N25_2.fld_ext fun φ => ?_
    rw [N25_2Pin.shift_apply, moveField_apply (maps_top 0), moveField_apply (maps_top 0)]; push_cast; ring
  rw [e2, reduce_shift_int]

/-- The index of the ray of the field with the exchanged colors. -/
theorem al_swp (hk : flowing k) {θ φ : ℝ} {h : PlaneField} {m n i i' : ℤ} (hm : swp k h = shift h ((sd k).r / 2 + m * (sd k).r))
    (e : θ * (sd k).σ + (sd k).r / 2 = φ * (sd k).σ + n * (sd k).r) (hr : ray F θ z (swp k h) = ray F φ z h) (hn : Nice (ray F φ z h))
    (hi : Al F φ z h i) (hi' : Al F θ z (swp k h) i') : i' = i + (n + m) := by
  unfold Al at hi hi'
  rw [hr] at hi'
  refine N29_1.aligned_index_add (nice_tip hn) (N21_2.seed_r_pos (good hk)) hi (k := n + m) ?_
  convert hi' using 1
  refine N25_2.fld_ext fun ψ => ?_
  rw [N25_2Pin.shift_apply, moveField_apply (maps_top z), moveField_apply (maps_top z), hm, N25_2Pin.shift_apply, mass_bk]
  have : θ * (sd k).σ = φ * (sd k).σ + n * (sd k).r - (sd k).r / 2 := by linarith
  rw [this]; push_cast; ring

/-- **Almost surely the field with the exchanged colors has these walls and this contour.** -/
theorem turn_ae (hk : flowing k) {L R : PlaneField → Ray} (hL : Smp k z (π / 2) L) (hR : Smp k z (-π / 2) R) :
    ∀ᵐ h ∂plaw (sd k), Turn k z L R h := by
  obtain ⟨F, hF⟩ := N36_2Fin.exists_version hk
  have hr0 := N21_2.seed_r_pos (good hk)
  have hL' : ordinarySample (plaw (sd k)) (.plane (sd k).r) k z (π / 2) id L := by rw [← per hk]; exact hL
  have hR' : ordinarySample (plaw (sd k)) (.plane (sd k).r) k z (-π / 2) id R := by rw [← per hk]; exact hR
  have h1 := ae_two hk hF hL' hR'
  have h2 := side_swp hk hF z
  have h1' := h1
  have h2' := h2
  rw [← law_swp hk] at h1' h2'
  have hms := (measurable_swp hk).aemeasurable (μ := plaw (sd k))
  filter_upwards [h1, h2, open_swp hk hF z, ae_of_ae_map hms h1', ae_of_ae_map hms h2'] with h ⟨i, j, T⟩ s1 s2 ⟨i', j', T'⟩ s1'
  rw [ctr_two hk] at s1'
  refine ⟨?_, s1, s1', s2⟩
  obtain ⟨r1, r2⟩ := ray_swp (F := F) hk h
  have r1 : ray F (π / 2) z (swp k h) = ray F (-π / 2) z h := congrFun r1 z
  have r2 : ray F (-π / 2) z (swp k h) = ray F (π / 2) z h := congrFun r2 z
  have hr : (sd k).r = 2 * π * chi k := sd_r hk
  have hσ : (sd k).σ = chi k := sd_σ k
  obtain ⟨m, hm⟩ : ∃ m : ℤ, swp k h = shift h ((sd k).r / 2 + m * (sd k).r) := by
    obtain ⟨m, hm⟩ := rep_nf hr0 0 ((sd k).r / 2) h
    refine ⟨m, hm.trans ?_⟩
    refine N25_2.fld_ext fun φ => ?_
    rw [N25_2Pin.shift_apply, moveField_apply (maps_top 0), N25_2Pin.shift_apply]
    have : bk 0 (maps_top 0) φ = φ := by ext w; rw [bk_apply, sub_zero]
    rw [this]; ring
  have ei : i' = j + (1 + m) := al_swp hk (n := 1) hm (by rw [hr, hσ]; push_cast; ring) r1 T.nB T.aR T'.aL
  have ej : j' = i + (0 + m) := al_swp hk (n := 0) hm (by rw [hr, hσ]; push_cast; ring) r2 T.nA T.aL T'.aR
  have w' := T'.walls
  simp only [id] at w'
  rw [r1, r2] at w'
  refine ⟨_, _, j - i, T.nA, T.nB, T.walls, ?_, ?_⟩
  · rw [show -(j - i) - 1 = j' - i' by rw [ei, ej]; ring]; exact w'
  · show shift (swp k h) (((L (swp k h)).groundIndex : ℝ) * (sd k).r) = shift (shift h (((L h).groundIndex : ℝ) * (sd k).r)) _
    have g1 : (L h).groundIndex = -i := by rw [T.eL]; exact N29_7Fin.groundIndex_sequence T.nA i
    have g2 : (L (swp k h)).groundIndex = -i' := by rw [T'.eL]; exact N29_7Fin.groundIndex_sequence T'.nA i'
    rw [g1, g2, hm, N25_2Pin.shift_shift, N25_2Pin.shift_shift, ei]
    congr 1
    push_cast
    rw [hr]; ring

/-- **The contour and the rays from the points of a list**, from 34.4. -/
theorem geo4 (h4 : Open34_4) (hk : flowing k) (h2 : 2 < k) {u : ℂ} {q : ℕ → ℂ} {L R : ℕ → PlaneField → Ray} (hq : Sites q u)
    (h : ∀ i, N36_2Fin.Two k (q i) (L i) (R i)) : ∀ᵐ x ∂plaw (sd k), Geo k q (L · x) (R · x) (ctr k x) := by
  obtain ⟨F, hF⟩ := N36_2Fin.exists_version hk
  have hP := isProb_plaw (good hk)
  have fam : ∀ (θ : ℝ) (A : ℕ → PlaneField → Ray), (∀ i, Smp k (q i) θ (A i)) →
      planeSamples k θ (plaw (sd k)) q id fun h i => A i h := fun θ A hA =>
    ⟨hk, (hA 0).1, hP, by rw [per hk]; exact id_law k, fun i => (hA i).2.2⟩
  filter_upwards [worldStep hk hF (range q) (countable_range q),
    ae_all_iff.2 fun i => sample_ray hk hF (id_law k) ((h i).1.ray hk), ae_all_iff.2 fun i => sample_ray hk hF (id_law k) ((h i).2.ray hk),
    (N32_2Fin.n32_2 k hk).1.2 (plaw (sd k)) q id (fun h i => L i h) (fun h i => R i h)
      ⟨hq.dense, fam _ L fun i => (h i).1, fam _ R fun i => (h i).2⟩,
    ae_all_iff.2 fun i => (h4 k (plaw (sd k)) (q i) id (L i) (R i) h2 hk.2 hP (h i).1 (h i).2).1] with x W eL eR hc b
  choose J hJ using eL
  choose J' hJ' using eR
  exact ⟨⟨_, _, W, N32_3Fin.full_of_realizes W hq.dense rfl hJ hJ' hc, fun i => ⟨J i, hJ i⟩, fun i => ⟨J' i, hJ' i⟩⟩,
    fun h => absurd h (not_le.2 h2), fun _ i => (b i).2⟩

end IGBlueprint.Lib.N48_1Fin
