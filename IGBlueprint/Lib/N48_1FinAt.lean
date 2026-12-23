import IGBlueprint.Lib.N29_11FinPlane
import IGBlueprint.Lib.N29_9FinDet
import IGBlueprint.Lib.N29_2Closed
import IGBlueprint.Lib.N27_5Closed
import IGBlueprint.Lib.N28_2Proof

/-!
# Node 48.1: the relative index of the two rays of a sample

`sample_at`: the ray of a sample is the canonical ray with its aligned index. `ae_index`: the aligned indices of the rays of
the angles `±π/2` from one seed determine the order of all their lifts.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N48_1Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
open IGBlueprint.Lib.N28_2Fin
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.N29_5Fin (Below below_of_up below_of_down)

variable {k θ : ℝ} {F : WPField (sd k).r → PlaneRay} {z : ℂ}

/-- The canonical ray with index `i` is aligned with the field seen from `z`. -/
def Al (F : WPField (sd k).r → PlaneRay) (θ : ℝ) (z : ℂ) (h : PlaneField) (i : ℤ) : Prop :=
  ((ray F θ z h).addIndex i).aligned (sd k) (moveField ⊤ z (θ * (sd k).σ) h)

theorem sample_at (hF : PlaneVersion (sd k) F) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {h : Ω → PlaneField} {γ : Ω → Ray} (hs : RaySample (.plane (sd k).r) (sd k) P z θ h γ) :
    ∀ᵐ x ∂P, ∃ i : ℤ, Al F θ z (h x) i ∧ γ x = ((ray F θ z (h x)).addIndex i).sequence := by
  obtain ⟨e, he, hal⟩ := (ite_eq_left (show (Background.plane (sd k).r).U = ⊤ from rfl) ▸ hs.2.2 :
    ∃ e : Ω → PlaneRay, _)
  have h2 : ∀ᵐ y ∂entrance (sd k), F y.2 = y.1 := hF.2
  rw [← he.2] at h2
  filter_upwards [hal, ae_of_ae_map he.1 h2] with x ⟨j, hj', hj⟩ hx
  have hx' : ray F θ z (h x) = e x := hx
  exact ⟨j, by unfold Al; rw [hx']; exact hj', by rw [hx']; exact hj⟩

theorem nice_tip {e : PlaneRay} (hn : Nice e) : reciprocalDisk (e.trace 0) 0 (e.inv 0) :=
  (N24_5Ray.atTip_of_generated (fun T => (hn.full.can.2 T).1) 0).1

/-- The order of the lifts for the relative index `n`. -/
def Ord (A B : PlaneRay) (n : ℤ) : Prop := Below (line B n) (line A 0) ∧ Below (line A 0) (line B (n + 1))

theorem ae_index_zero (hk : flowing k) (hF : PlaneVersion (sd k) F) : ∀ᵐ g ∂plaw (sd k), ∀ i j,
    Al F (π / 2) 0 g i → Al F (-π / 2) 0 g j → Ord (ray F (π / 2) 0 g) (ray F (-π / 2) 0 g) (j - i) := by
  have h29 : Frozen29_2 := N29_2Closed.n29_2_of @N27_5Closed.n27_5 @N28_2Proof.n28_2
  obtain ⟨S, hSm, hS, hS'⟩ := exists_sample (good hk) hF 0 (-π / 2)
  obtain ⟨T, hTm, hT, hT'⟩ := exists_sample (good hk) hF 0 (π / 2)
  have := isProb_plaw (good hk)
  have hγ : Measurable fun h : PlaneField => (![S h, T h] : Fin 2 → Ray) :=
    measurable_pi_iff.2 fun i => by
      fin_cases i
      · exact hSm
      · exact hTm
  have hr : (sd k).r / (sd k).σ = 2 * π := by
    rw [sd_r hk, sd_σ, mul_div_assoc, div_self (chi_pos' hk).ne', mul_one]
  have h1 := h29 (sd k) (plaw (sd k)) ![-π / 2, π / 2] id (fun h => ![S h, T h]) (good hk) hk.2
    ⟨fits_plane hk, inferInstance, ⟨aemeasurable_id, Measure.map_id⟩, fun i => by
      fin_cases i
      · exact hS
      · exact hT, indep_graph measurable_id hγ⟩ (by
        rw [hr]
        show π / 2 - -π / 2 ∈ _
        constructor <;> linarith [Real.pi_pos])
  filter_upwards [h1, hS', hT', ae_ray hk hF (π / 2) 0, ae_ray hk hF (-π / 2) 0] with h h2 h3 h4 hx hy i j hi hj
  have h3 : S h = ((ray F (-π / 2) 0 h).addIndex j).sequence := h3 j hj
  have h4 : T h = ((ray F (π / 2) 0 h).addIndex i).sequence := h4 i hi
  have h5 : range (Passage.logLine ⊤ (T h) (sd k) (π / 2) 0).pos ⊆
      closure (N29_1.upSet (Passage.logLine ⊤ (S h) (sd k) (-π / 2) 0).pos) ∩
        closure (N29_1.downSet (Passage.logLine ⊤ (S h) (sd k) (-π / 2) 1).pos) := h2
  rw [h3, h4, N29_1.logLine_pos (logProps hx).toTipProps i 0 ⊤ rfl,
    N29_1.logLine_pos (logProps hy).toTipProps j 0 ⊤ rfl,
    N29_1.logLine_pos (logProps hy).toTipProps j 1 ⊤ rfl, add_zero, add_zero] at h5
  have pA := properLine hx i
  have pB := fun j => properLine hy j
  have b1 : Below (line (ray F (-π / 2) 0 h) j) (line (ray F (π / 2) 0 h) i) := below_of_up (pB j) pA fun _ hz => (h5 hz).1
  have b2 : Below (line (ray F (π / 2) 0 h) i) (line (ray F (-π / 2) 0 h) (j + 1)) :=
    below_of_down pA (pB (j + 1)) fun _ hz => (h5 hz).2
  have e : ∀ (A : PlaneRay) (m n : ℤ), deck n ∘ line A m = line A (m + n) := fun A m n => by
    funext t
    show deck n (deck m _) = deck (m + n) _
    unfold deck; push_cast; ring
  have c1 := N29_9Fin.below_shift (pB j) pA b1 (-i)
  have c2 := N29_9Fin.below_shift pA (pB (j + 1)) b2 (-i)
  rw [e, e] at c1 c2
  rw [add_neg_cancel] at c1 c2
  exact ⟨by rwa [sub_eq_add_neg], by rwa [show j - i + 1 = j + 1 + -i by ring]⟩

theorem al_move (hk : flowing k) {h : PlaneField} (hn : Nice (ray F θ z h)) {m : ℤ} {g : PlaneField}
    (hg : g = shift (moveField ⊤ z 0 h) (m * (sd k).r)) (hr : ray F θ 0 g = ray F θ z h) {i : ℤ} (hi : Al F θ z h i) :
    Al F θ 0 g (i + m) := by
  unfold Al at hi ⊢
  rw [hr]
  have h1 := N29_1.aligned_add_int (nice_tip hn) hi m
  convert h1 using 1
  rw [hg]
  refine N25_2.fld_ext fun φ => ?_
  rw [N25_2Pin.shift_apply, moveField_apply (maps_top z), moveField_apply (maps_top 0), N25_2Pin.shift_apply,
    moveField_apply (maps_top z), mass_bk]
  have : bk z (maps_top z) (bk 0 (maps_top 0) φ) = bk z (maps_top z) φ := by
    ext w
    rw [bk_apply, bk_apply, bk_apply]
    congr 1; ring
  rw [this]; ring

/-- **The relative index of the two rays from a seed.** -/
theorem ae_index (hk : flowing k) (hF : PlaneVersion (sd k) F) (z : ℂ) : ∀ᵐ h ∂plaw (sd k), ∀ i j,
    Al F (π / 2) z h i → Al F (-π / 2) z h j → Ord (ray F (π / 2) z h) (ray F (-π / 2) z h) (j - i) := by
  have h1 := ae_index_zero hk hF
  have hm : Measurable fun h : PlaneField => (nf (sd k).r z 0 h).rep :=
    (N21_2.measurable_rep (N21_2.seed_r_pos (good hk))).comp (measurable_nf _ _ _)
  rw [← law_rep_nf (good hk) z 0] at h1
  filter_upwards [ae_of_ae_map hm.aemeasurable h1, ae_ray hk hF (π / 2) z, ae_ray hk hF (-π / 2) z] with h h2 hx hy i j hi hj
  obtain ⟨m, hm⟩ := rep_nf (N21_2.seed_r_pos (good hk)) z 0 h
  have h3 := h2 (i + m) (j + m) (al_move hk hx hm (ray_move hk z h) hi) (al_move hk hy hm (ray_move hk z h) hj)
  rwa [ray_move hk, ray_move hk, add_sub_add_right_eq_sub] at h3

end IGBlueprint.Lib.N48_1Fin
