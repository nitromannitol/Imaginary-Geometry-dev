import IGBlueprint.Lib.N48_1FinFour
import IGBlueprint.Lib.N48_1FinAt

/-!
# Node 48.1: clean disks occur with positive probability

`clean_pos`: the last clause of the law of the lower block, for a sample of the two rays from `z`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N48_1Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
open IGBlueprint.Lib.N29_1 (ProperLine)
open IGBlueprint.Lib.N29_5Fin (Below)
open IGBlueprint.Lib.N29_12Fin (con)

variable {k : ℝ} {F : WPField (sd k).r → PlaneRay} {z : ℂ}

theorem pull_ae {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y] {P : Measure Ω} {J : Measure Y} {Φ : Ω → Y}
    (h : HasLawOn P Φ J) {p : Y → Prop} (hp : ∀ᵐ y ∂J, p y) : ∀ᵐ x ∂P, p (Φ x) := by
  rw [← h.2] at hp
  exact ae_of_ae_map h.1 hp

/-- The limit of contacts determines the relative index. -/
theorem lim_index {A B : PlaneRay} (hA : Nice A) (hB : Nice B) {n m : ℤ} {s : ℝ} (h : Lim A B n s) (ho : Ord A B m) : n = m := by
  have lA := properLine hA 0
  have lB := fun j => properLine hB j
  have e : ∀ (A : PlaneRay) (m n : ℤ), deck n ∘ line A m = line A (m + n) := fun A m n => by
    funext t
    show deck n (deck m _) = deck (m + n) _
    unfold deck; push_cast; ring
  have hBB : ∀ i j : ℤ, i ≤ j → Below (line B i) (line B j) := by
    have h1 := N29_9Fin.below_shift (lB m) (lB (m + 1)) (ho.1.trans ho.2) (-m)
    rw [e, e, add_neg_cancel, show m + 1 + -m = 0 + 1 by ring, ← e] at h1
    intro i j hij
    have h2 := below_all (lB 0) h1 hij
    rwa [e, e, zero_add, zero_add] at h2
  rcases lt_trichotomy n m with h1 | h1 | h1
  · exfalso
    obtain ⟨r, -, hr⟩ := h.na 0 1 one_pos
    exact hr (squeeze_mem lA (lB (n + 1)) lA h.fg ((hBB _ _ (by omega)).trans ho.1) ⟨r, rfl⟩)
  · exact h1
  · exfalso
    have h2 : Below (line B n) (line A 0) := by
      have h3 := N29_9Fin.below_shift (lB (n + 1)) (N29_2.properLine_deck lA 1) h.gf (-1)
      rw [N29_9Fin.deck_comp, show (1 : ℤ) + -1 = 0 by norm_num, N29_7Fin.deck_zero_fun, e] at h3
      rwa [show n + 1 + -1 = n by ring] at h3
    refine h.spot.low ?_
    show line A 0 s ∈ range (deck (-1) ∘ line B (n + 1))
    rw [e, show n + 1 + -1 = n by ring]
    exact squeeze_mem lA (lB n) lA (ho.2.trans (hBB _ _ (by omega))) h2 ⟨s, rfl⟩

theorem nf_rep {r : ℝ} (hr : 0 < r) (z : ℂ) (c d : ℝ) (h : PlaneField) : nf r 0 d (nf r z c h).rep = nf r z (c + d) h := by
  obtain ⟨m, hm⟩ := rep_nf hr z c h
  rw [hm]
  have h1 : moveField (⊤ : Window) 0 d (shift (moveField ⊤ z c h) (m * r)) = shift (moveField ⊤ z (c + d) h) (m * r) := by
    refine N25_2.fld_ext fun φ => ?_
    rw [N25_2Pin.shift_apply, moveField_apply (maps_top 0), moveField_apply (maps_top z),
      N25_2Pin.shift_apply, moveField_apply (maps_top z), mass_bk]
    have : bk z (maps_top z) (bk 0 (maps_top 0) φ) = bk z (maps_top z) φ := by
      ext w
      rw [bk_apply, bk_apply, bk_apply]
      congr 1; ring
    rw [this]; ring
  show reduceField r _ = reduceField r _
  rw [h1, reduce_shift_int]

theorem gap_weight (hk : 0 < k) : π * chi k / lam k = 2 - k / 2 := by
  have h1 : 0 < √k := Real.sqrt_pos.2 hk
  have h2 : √k * √k = k := Real.mul_self_sqrt hk.le
  simp only [chi, QuantumZipper.chiC, lam, InteractingSLE.sleLambda]
  field_simp
  nlinarith [h2]

/-- The angles of the four rays. -/
theorem exists_angle (hk : flowing k) (h2 : 2 < k) : ∃ δ : ℝ, 0 < δ ∧ π + 2 * δ < 2 * π ∧
    Touch (sd k) ![0, π + δ, π + 2 * δ] ∧ Touch (sd k) ![0, π, π + δ] := by
  have hχ : 0 < chi k := chi_pos' hk
  have hl : 0 < lam k := N29_8Fib.lam_pos (good hk)
  have hπ := Real.pi_pos
  have hw := gap_weight hk.1
  set δ := min (π / 4) ((k - 2) * lam k / (2 * chi k)) with hδ
  have h0 : 0 < δ := lt_min (by positivity) (by have := sub_pos.2 h2; positivity)
  have h3 : δ ≤ π / 4 := min_le_left _ _
  have h4 : δ * chi k / lam k ≤ (k - 2) / 2 := by
    rw [div_le_iff₀ hl]
    calc δ * chi k ≤ (k - 2) * lam k / (2 * chi k) * chi k := mul_le_mul_of_nonneg_right (min_le_right _ _) hχ.le
      _ = (k - 2) / 2 * lam k := by field_simp
  have h5 : 0 < δ * chi k / lam k := by positivity
  have h6 := hk.2
  refine ⟨δ, h0, by linarith, ⟨hk, ?_, ?_, ?_⟩, ⟨hk, ?_, ?_, ?_⟩⟩
  · show -2 < (π + 2 * δ - (π + δ)) * chi k / lam k - 2
    rw [show π + 2 * δ - (π + δ) = δ by ring]; linarith
  · show -2 < (π + δ - 0) * chi k / lam k - 2
    rw [show (π + δ - 0) * chi k / lam k = π * chi k / lam k + δ * chi k / lam k by ring]; linarith
  · show (π + δ - 0) * chi k / lam k - 2 < avoid k
    rw [show (π + δ - 0) * chi k / lam k = π * chi k / lam k + δ * chi k / lam k by ring]; unfold avoid; linarith
  · show -2 < (π + δ - π) * chi k / lam k - 2
    rw [show π + δ - π = δ by ring]; linarith
  · show -2 < (π - 0) * chi k / lam k - 2
    rw [sub_zero]; linarith
  · show (π - 0) * chi k / lam k - 2 < avoid k
    rw [sub_zero]; unfold avoid; linarith

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → PlaneField} {L R : Ω → Ray} {c : Ω → Contour}

/-- What is known about the two rays of a sample at one realization. -/
structure Two (F : WPField (sd k).r → PlaneRay) (z : ℂ) (h : PlaneField) (L R : Ray) (i j : ℤ) : Prop where
  nA : Nice (ray F (π / 2) z h)
  nB : Nice (ray F (-π / 2) z h)
  aL : Al F (π / 2) z h i
  aR : Al F (-π / 2) z h j
  eL : L = ((ray F (π / 2) z h).addIndex i).sequence
  eR : R = ((ray F (-π / 2) z h).addIndex j).sequence
  ord : Ord (ray F (π / 2) z h) (ray F (-π / 2) z h) (j - i)

theorem Two.walls {h : PlaneField} {L R : Ray} {i j : ℤ} (T : Two F z h L R i j) :
    N34_5Fin.wls L R = ((ray F (π / 2) z h).sequence, ((ray F (-π / 2) z h).addIndex (j - i)).sequence) := by
  rw [T.eL, T.eR]; exact N34_5Fin.wls_eq T.nA i j

theorem ae_two (hk : flowing k) (hF : PlaneVersion (sd k) F) (hl : ordinarySample P (.plane (sd k).r) k z (π / 2) h L)
    (hr : ordinarySample P (.plane (sd k).r) k z (-π / 2) h R) : ∀ᵐ x ∂P, ∃ i j, Two F z (h x) (L x) (R x) i j := by
  have hh : HasLawOn P h (plaw (sd k)) := hl.2.1
  filter_upwards [sample_at hF hl.2.2, sample_at hF hr.2.2, pull_ae hh (ae_index hk hF z),
    pull_ae hh (ae_ray hk hF (π / 2) z), pull_ae hh (ae_ray hk hF (-π / 2) z)] with x ⟨i, h1, h2⟩ ⟨j, h3, h4⟩ h5 h6 h7
  exact ⟨i, j, h6, h7, h1, h3, h2, h4, h5 i j h1 h3⟩

/-- **Clean disks occur with positive probability.** -/
theorem clean_pos (hk : flowing k) (h2 : 2 < k) (hF : PlaneVersion (sd k) F)
    (hl : ordinarySample P (.plane (sd k).r) k z (π / 2) h L) (hr : ordinarySample P (.plane (sd k).r) k z (-π / 2) h R)
    (hc : ∀ᵐ x ∂P, (c x).onDisks k (wallData L R x) z .left) :
    ∃ w : ℂ, 0 < P {x | w ∈ points ((c x).openSide z .left) ∧
      (diskAt k (wallData L R x) .left (w - z)).cleanLower k z (wallData L R x)} := by
  have hh : HasLawOn P h (plaw (sd k)) := hl.2.1
  obtain ⟨δ, h0, h1, W₁, W₂⟩ := exists_angle hk h2
  have hπ := Real.pi_pos
  have hrσ : (sd k).r / (sd k).σ = 2 * π := by
    rw [sd_r hk, sd_σ, mul_div_assoc, div_self (chi_pos' hk).ne', mul_one]
  obtain ⟨N, hN, hN0, hN1⟩ := spot_pos (good hk) hk.2 hF le_rfl hπ (by linarith) (by linarith) (by rw [hrσ]; exact h1) W₁ W₂
  set g : PlaneField → PlaneField := fun h => (nf (sd k).r z (π / 2 * (sd k).σ) h).rep with hg
  have hr0 := N21_2.seed_r_pos (good hk)
  have hgm : Measurable g := (N21_2.measurable_rep hr0).comp (measurable_nf _ _ _)
  have hG : HasLawOn P (fun x => g (h x)) (plaw (sd k)) := by
    refine ⟨hgm.comp_aemeasurable hh.1, ?_⟩
    have h3 := AEMeasurable.map_map_of_aemeasurable hgm.aemeasurable hh.1
    rw [hh.2, law_rep_nf (good hk)] at h3
    exact h3.symm
  have e0 : ∀ h, con F 0 (g h) = ray F (π / 2) z h := fun h => by
    show F _ = F _
    rw [hg, nf_rep hr0]; congr 2; ring
  have e1 : ∀ h, con F π (g h) = ray F (-π / 2) z h := fun h => by
    have h3 : con F π (g h) = ray F (-π / 2 + (1 : ℤ) * (2 * π)) z h := by
      show F _ = F _
      rw [hg, nf_rep hr0]; congr 2; push_cast; ring
    rw [h3, ray_turn hk]
  obtain ⟨S, hSc, hSd⟩ := TopologicalSpace.exists_countable_dense ℂ
  by_contra hn
  push Not at hn
  refine hN0 ?_
  rw [← hG.2]
  refine (ae_map_iff hG.1 hN.compl).2 ?_
  have h4 : ∀ᵐ x ∂P, ∀ w ∈ S, ¬ (w ∈ points ((c x).openSide z .left) ∧
      (diskAt k (wallData L R x) .left (w - z)).cleanLower k z (wallData L R x)) :=
    (ae_ball_iff hSc).2 fun w _ => by
      rw [ae_iff]; simpa only [not_not] using nonpos_iff_eq_zero.1 (hn w)
  filter_upwards [h4, hc, pull_ae hG hN1, ae_two hk hF hl hr] with x a1 a2 a3 ⟨i, j, T⟩ hx
  obtain ⟨n, s, a4⟩ := a3 hx
  rw [e0, e1] at a4
  have hw : wallData L R x = _ := T.walls
  rw [hw] at a1 a2
  have hnn := lim_index T.nA T.nB a4 T.ord
  rw [← hnn] at a1 a2
  obtain ⟨w, hw, b1, b2⟩ := clean_of_spot T.nA T.nB a4.fg a4.gf a4.na a4.spot a2 hSd
  exact a1 w hw ⟨b1, b2⟩

end IGBlueprint.Lib.N48_1Fin
