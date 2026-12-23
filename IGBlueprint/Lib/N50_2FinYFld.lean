import IGBlueprint.Lib.N50_2FinYCtr
import IGBlueprint.Lib.N32_3FinBase

/-!
# Node 50.2, step `LowStep`: similarities of the plane field

`sP k a b h`: the field `h` in the coordinate `z ↦ a z + b`. It has the same law (`sP_law`), its rays are the rays of `h` in this coordinate (`ray_sP`),
and so is its contour, up to an affine clock (`ctr_sP`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N50_2Fin.LowY
open IGBlueprint IGBlueprint.Lib N24_5 N21_2
open IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N32_1Fin IGBlueprint.Lib.N29_11Fin
open IGBlueprint.Lib.N32_2Fin (Full)
open IGBlueprint.Lib.N32_3Fin (ctr full_of_realizes)

variable {k : ℝ} {a b : ℂ}

/-- The field in the coordinate `z ↦ a z + b`. -/
def sP (k : ℝ) (a b : ℂ) (h : PlaneField) : PlaneField := (fa (sd k) a (nf (sd k).r b 0 h)).rep

/-- The same without a choice of the representative. -/
def sQ (k : ℝ) (a b : ℂ) (h : PlaneField) : PlaneField := pullAdd ⊤ (fun z => a * z) (fun _ => ca (sd k) a) (moveField ⊤ b 0 h)

theorem sP_rep (hk : flowing k) (ha : a ≠ 0) (b : ℂ) (h : PlaneField) : ∃ m : ℤ, sP k a b h = shift (sQ k a b h) (m * (sd k).r) := by
  have hr := seed_r_pos (good hk)
  obtain ⟨m₁, h1⟩ := rep_nf hr b 0 h
  obtain ⟨m₂, h2⟩ := rep_reduce_ex hr (pullAdd ⊤ (fun z => a * z) (fun _ => ca (sd k) a) (nf (sd k).r b 0 h).rep)
  refine ⟨m₁ + m₂, ?_⟩
  show (reduceField (sd k).r (pullAdd ⊤ (fun z => a * z) (fun _ => ca (sd k) a) (nf (sd k).r b 0 h).rep)).rep = _
  rw [h2, h1, pull_shift ha, N25_2Pin.shift_shift]
  congr 1; push_cast; ring

theorem nf_shift (r : ℝ) (z : ℂ) (c : ℝ) (h : PlaneField) (m : ℤ) : nf r z c (shift h (m * r)) = nf r z c h := by
  have e1 : moveField (⊤ : Window) z c (shift h (m * r)) = shift (moveField ⊤ z c h) (m * r) := by
    refine N25_2.fld_ext fun φ => ?_
    rw [N25_2Pin.shift_apply, moveField_apply (maps_top z), moveField_apply (maps_top z), N25_2Pin.shift_apply, mass_bk]; ring
  show reduceField r _ = _
  rw [e1, reduce_shift_int]; rfl

theorem move_sQ (ha : a ≠ 0) (b z : ℂ) (c : ℝ) (h : PlaneField) :
    moveField ⊤ z c (sQ k a b h) = pullAdd ⊤ (fun z => a * z) (fun _ => ca (sd k) a) (moveField ⊤ (a * z + b) c h) := by
  refine N25_2.fld_ext fun φ => ?_
  unfold sQ
  rw [moveField_apply (maps_top z), pullAdd_scale_apply ha, pullAdd_scale_apply ha, moveField_apply (maps_top b), moveField_apply (maps_top (a * z + b)),
    mass_push, mass_push, mass_bk]
  have : bk (a * z + b) (maps_top (a * z + b)) (push ha φ) = bk b (maps_top b) (push ha (bk z (maps_top z) φ)) := by
    ext w
    rw [bk_apply, bk_apply, push_apply, push_apply, bk_apply]
    congr 2
    field_simp
    ring
  rw [this]; ring

theorem nf_sP (hk : flowing k) (ha : a ≠ 0) (b z : ℂ) (c : ℝ) (h : PlaneField) :
    nf (sd k).r z c (sP k a b h) = fa (sd k) a (nf (sd k).r (a * z + b) c h) := by
  obtain ⟨m, hm⟩ := sP_rep hk ha b h
  rw [hm, nf_shift]
  show reduceField _ (moveField ⊤ z c (sQ k a b h)) = _
  rw [move_sQ ha]
  exact (chart_reduce (seed_r_pos (good hk)) ha _ _).symm

theorem sP_law (hk : flowing k) (ha : a ≠ 0) (b : ℂ) : MeasurePreserving (sP k a b) (plaw (sd k)) (plaw (sd k)) := by
  have h1 : MeasurePreserving (nf (sd k).r b 0) (plaw (sd k)) (wpField (sd k).r) := ⟨measurable_nf _ _ _, law_nf (good hk) b 0⟩
  have h2 : MeasurePreserving (ModField.rep (U := ⊤) (r := (sd k).r)) (wpField (sd k).r) (plaw (sd k)) :=
    ⟨measurable_rep (seed_r_pos (good hk)), (N28_3.plane_background_law (good hk)).symm⟩
  exact h2.comp ((fa_law (good hk) ha).comp h1)

/-- **The rays of the field in the new coordinate.** -/
theorem ray_sP {F : WPField (sd k).r → PlaneRay} (hk : flowing k) (hF : PlaneVersion (sd k) F) (ha : a ≠ 0) (b : ℂ) (θ : ℝ) (z : ℂ) :
    ∀ᵐ h ∂plaw (sd k), ray F θ z (sP k a b h) = va a (ray F θ (a * z + b) h) := by
  have h1 := va_ae hk hF ha
  rw [← law_nf (good hk) (a * z + b) (θ * (sd k).σ)] at h1
  filter_upwards [ae_of_ae_map (measurable_nf _ _ _).aemeasurable h1] with h h2
  unfold ray
  rw [nf_sP hk ha, h2]

theorem list_of {S : Set ℂ} (hc : S.Countable) (hd : Dense S) : ∃ q : ℕ → ℂ, distinctDense q ∧ range q = S := by
  have hi : S.Infinite := by
    intro hf
    have h1 : S = univ := by rw [← hf.isClosed.closure_eq]; exact hd.closure_eq
    exact Set.infinite_univ (h1 ▸ hf)
  have := hc.to_subtype
  have := hi.to_subtype
  obtain ⟨e⟩ := nonempty_equiv_of_countable (α := ℕ) (β := S)
  have hr : range (fun n => (e n : ℂ)) = S := by
    rw [show (fun n => (e n : ℂ)) = Subtype.val ∘ e from rfl, e.surjective.range_comp, Subtype.range_coe]
  refine ⟨fun n => e n, ⟨?_, Subtype.val_injective.comp e.injective⟩, hr⟩
  show Dense (range fun n => (e n : ℂ))
  rw [hr]; exact hd

/-- **The contour passes through each countable dense set.** -/
theorem full_set {F : WPField (sd k).r → PlaneRay} (hk : flowing k) (hF : PlaneVersion (sd k) F) {S : Set ℂ} (hc : S.Countable) (hd : Dense S) :
    ∀ᵐ h ∂plaw (sd k), World k (rays F (π / 2) h) (rays F (-π / 2) h) S ∧
      Full (rays F (π / 2) h) (rays F (-π / 2) h) S (ctr k h) (ctr k h).through := by
  obtain ⟨q, hq, hr⟩ := list_of hc hd
  choose L _ hL hL' using fun i => exists_ray_sample hk hF (π / 2) (q i)
  choose R _ hR hR' using fun i => exists_ray_sample hk hF (-π / 2) (q i)
  have fam : ∀ (θ : ℝ) (A : ℕ → PlaneField → Ray), (∀ i, RaySample (.plane (sd k).r) (sd k) (plaw (sd k)) (q i) θ id (A i)) →
      planeSamples k θ (plaw (sd k)) q id fun h i => A i h := fun θ A hA => by
    have : SameField (.plane (sd k).r) k (plaw (sd k)) q (fun _ => θ) id fun h i => A i h :=
      ⟨hk, fits_plane hk, isProb_plaw (good hk), ⟨aemeasurable_id, Measure.map_id⟩, hA⟩
    rw [sd_r hk] at this
    exact this
  filter_upwards [worldStep hk hF S hc, ae_all_iff.2 hL', ae_all_iff.2 hR',
    (N32_2Fin.n32_2 k hk).1.2 (plaw (sd k)) q id (fun h i => L i h) (fun h i => R i h) ⟨hq, fam _ L hL, fam _ R hR⟩] with h W eL eR hc
  choose J hJ using eL
  choose J' hJ' using eR
  exact ⟨W, full_of_realizes W hq hr hJ hJ' hc⟩

/-- **The contour of the field in the new coordinate.** -/
theorem ctr_sP (hk : flowing k) (ha : a ≠ 0) (b : ℂ) :
    ∀ᵐ h ∂plaw (sd k), ∃ τ : ℝ, ∀ t, a * (ctr k (sP k a b h)).η t + b = (ctr k h).η (‖a‖ ^ 2 * t + τ) := by
  obtain ⟨F, hF⟩ : ∃ F, PlaneVersion (sd k) F := (graph28_3 (@IGBlueprint.n27_5) (@IGBlueprint.n28_2) hk).2.1
  let S' : Set ℂ := dyadicSeeds ⊤
  have hc : S'.Countable := N31_2Fin.dy_countable
  have hd : Dense S' := dense_dy
  have hS : Dense ((fun x => a * x + b) '' S') := by
    have h1 : (fun x : ℂ => a * x + b) = ((Homeomorph.mulLeft₀ a ha).trans (Homeomorph.addRight b)) := rfl
    rw [h1]
    exact (Homeomorph.surjective _).denseRange.dense_image (Homeomorph.continuous _) hd
  obtain ⟨q, hq, hr⟩ := list_of hc hd
  filter_upwards [full_set hk hF (hc.image _) hS, (sP_law hk ha b).quasiMeasurePreserving.ae (full_set hk hF hc hd),
    (ae_ball_iff hc).2 fun v _ => ray_sP hk hF ha b (π / 2) v, (ae_ball_iff hc).2 fun v _ => ray_sP hk hF ha b (-π / 2) v] with h W W' h1 h2
  exact ctr_sim (d := Real.log ‖a‖) ha W.1 W'.1 W.2 W'.2 hq.2 hr rfl (fun v hv t => by
    show a * (ray F _ v (sP k a b h)).η t = _; rw [h1 v hv, va_eta ha]) fun v hv t => by
    show a * (ray F _ v (sP k a b h)).η t = _; rw [h2 v hv, va_eta ha]

end IGBlueprint.Lib.N50_2Fin.LowY
