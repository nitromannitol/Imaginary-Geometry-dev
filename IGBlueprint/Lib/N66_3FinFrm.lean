import IGBlueprint.Lib.N66_3FinDet
import IGBlueprint.Lib.N66_3FinInc
import IGBlueprint.Lib.N66_3FinChr
import IGBlueprint.Lib.N66_3FinJnt
import IGBlueprint.Lib.N66_1FinGeo
import IGBlueprint.Lib.N51_1FinLaw

/-!
# Node 66.3: the frame of a disk at one time

`Grd.frm`: the facts `Frm` hold for the traversal of a disk at a time inside of it. `bank_comp`: the cell is a component off the banks.
`rad_comp`: the domain behind the past is a component off the past. `rad_val`: the mean given the past in the disc behind it.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N66_3Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N64_8Fin (Tra)
open IGBlueprint.Lib.N66_2Fin
open IGBlueprint.Lib.N66_1Fin (trc gc cel cel_comp cht Tame)
open IGBlueprint.Lib.N29_4Fin (Kf)
open IGBlueprint.Lib.N29_8Fin (Fi Fi_conf)
open IGBlueprint.Lib.N42_1Fin (Conf)
open IGBlueprint.Lib.N43_5Fin (word Grows)
open IGBlueprint.Lib.N51_1Fin.Tre (Ck)
open IGBlueprint.Lib.N33_1Fin (hasDerivAt_dh hd dh dh_hd hd_dh dh_mem trn)
open IGBlueprint.Lib.N23_1Fin (AllGen ForceEq)
open IGBlueprint.Lib.N57_2Fin (gi Cht)

/-- The image of a component under a map with a continuous inverse. -/
theorem comp_img {S U : Set ℂ} (h : IsComp S U) {f g : ℂ → ℂ} (hf : ContinuousOn f S) (hg : ContinuousOn g (f '' S)) (hgf : ∀ z ∈ S, g (f z) = z) :
    IsComp (f '' S) (f '' U) := by
  obtain ⟨z, hz, rfl⟩ := h
  have hsub := connectedComponentIn_subset S z
  refine ⟨f z, ⟨z, hz, rfl⟩, Subset.antisymm ?_ fun y hy => ?_⟩
  · exact (isPreconnected_connectedComponentIn.image _ (hf.mono hsub)).subset_connectedComponentIn ⟨z, mem_connectedComponentIn hz, rfl⟩ (image_mono hsub)
  · have h1 : g '' connectedComponentIn (f '' S) (f z) ⊆ connectedComponentIn S z :=
      (isPreconnected_connectedComponentIn.image _ (hg.mono (connectedComponentIn_subset _ _))).subset_connectedComponentIn
        ⟨f z, mem_connectedComponentIn ⟨z, hz, rfl⟩, hgf z hz⟩ (by
          rintro _ ⟨x, hx, rfl⟩
          obtain ⟨v, hv, rfl⟩ := connectedComponentIn_subset _ _ hx
          rw [hgf v hv]; exact hv)
    obtain ⟨v, hv, rfl⟩ := connectedComponentIn_subset _ _ hy
    exact ⟨v, hgf v hv ▸ h1 ⟨f v, hy, rfl⟩, rfl⟩

variable {K : ℝ} {w : Word} {u : ℂ} {d : RoundCell} {Z : BankPair} {C : Chamber}

theorem nii (z : ℂ) : -(-z⁻¹)⁻¹ = z := by rw [_root_.inv_neg, inv_inv, neg_neg]

/-- The cell in the frame of the path. -/
theorem rh_img (hu : u ∈ H) {X : Curve} (h : Z.occupiedAt u X) (hC : C ∈ Z.disks) (hf : Z.fits C d.f) : rh d u '' H = (fun z : ℂ => -z⁻¹) '' cel d u := by
  unfold cel
  rw [image_image]
  have h1 : ∀ z ∈ H, -(gc d u z)⁻¹ = gi u (localCoord d.f z) := fun z hz => by
    rw [(N66_1Fin.gc_pt hu h hC hf hz).2, nii]
  rw [image_congr h1]
  ext x; constructor
  · rintro ⟨z, hz, rfl⟩; exact ⟨-z⁻¹, N57_2Fin.neg_inv_mem hz, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨-z⁻¹, N57_2Fin.neg_inv_mem hz, by show gi u (localCoord d.f (-(-z⁻¹)⁻¹)) = gi u (localCoord d.f z); rw [nii]⟩

/-- **The cell is a component off the banks.** -/
theorem bank_comp (hu : u ∈ H) {X : Curve} (h : Z.occupiedAt u X) (hC : C ∈ Z.disks) (hf : Z.fits C d.f) {A : Set ℂ}
    (hA : A = (fun z : ℂ => -z⁻¹) '' (H \ trc u Z)) : IsComp A (rh d u '' H) := by
  rw [hA, rh_img hu h hC hf]
  have hc : ContinuousOn (fun z : ℂ => -z⁻¹) H := N47_2FinLaw.conf_neginv.hol.continuousOn
  refine comp_img (cel_comp hu h hC hf) (hc.mono sdiff_subset) (g := fun z => -z⁻¹) (hc.mono ?_) fun z _ => nii z
  rintro _ ⟨z, hz, rfl⟩; exact N57_2Fin.neg_inv_mem hz.1

variable {r : Radial} {s : ℝ≥0}

/-- **The domain behind the past is a component off the past.** -/
theorem rad_comp (hu : u ∈ H) (hv : r.valid) (hl : r.life = ⊤) (hW : Continuous r.W) (s : ℝ≥0) : IsComp (dh u '' r.residual s) (Od u r.W s) := by
  have hs : (s : ℝ≥0∞) < r.life := hl ▸ ENNReal.coe_lt_top
  have hWc := RadSew.contW hW s
  have hD : r.residual s ⊆ D := sdiff_subset
  have hcomp : IsComp (r.residual s) (r.dom s) := by
    obtain ⟨-, -, g3, -, -, g6⟩ := hv.2 s hs
    have g7 : r.dom s = connectedComponentIn (r.residual s) 0 := g6
    refine ⟨0, ?_, g7⟩
    by_contra hn
    have h1 : radialInv r.W s 0 ∈ r.dom s := g3.mapsTo (by simp [D])
    rw [g7, connectedComponentIn_eq_empty hn] at h1
    exact h1
  refine comp_img hcomp (fun z hz => (hasDerivAt_dh (N33_1Fin.one_sub_ne (hD hz))).continuousAt.continuousWithinAt) (g := hd u) ((hd_diff hu).continuousOn.mono ?_)
    fun z hz => hd_dh hu (N33_1Fin.one_sub_ne (hD hz))
  rintro _ ⟨z, hz, rfl⟩; exact dh_mem hu (hD hz)

/-- **The mean given the past**, in the disc behind the past. -/
theorem rad_val (hu : u ∈ H) (hl : r.life = ⊤) (hW : Continuous r.W) {a : CircleWord} {c : ℝ} {M : ℝ≥0 → DiskField}
    (hM : r.sealedMeans a K 0 c M) (ha : a.strength K = 0) {p : ℂ} (hp : p ∈ D) :
    hvalue (Ed K hu (M s)) (dh u (radialInv r.W s p)) = (r.atCut a s).harmonic K c p + chi K * dA r.W s p := by
  have hs : (s : ℝ≥0∞) < r.life := hl ▸ ENNReal.coe_lt_top
  have hWc := RadSew.contW hW s
  have hq : radialInv r.W s p ∈ r.dom s := (RadGen.bijOn_radialInv hWc).mapsTo hp
  have ho : IsOpen (r.dom s) := RadGen.isOpen_radialDomain hWc
  have hD : r.dom s ⊆ D := fun z hz => by
    obtain ⟨y, hy, rfl⟩ := (RadGen.bijOn_radialInv hWc).surjOn hz
    exact RadSew.radialInv_mem_D hW hy
  have hh := N21_1Pair.survivorMean_harmonic r hW a K 0 c s
  have h1 := (hM s hs).1
  rw [(ed_harm (K := K) hu ho hD ⟨_, hh, h1⟩).2 _ hh h1 _ hq]
  have e1 : r.g s (radialInv r.W s p) = p := (RadGen.invOn_radial hWc).1 hp
  have e2 : logDeriv (r.dom s) (r.g s) s (radialInv r.W s p) = -N51_1Fin.Krn.ldW r.W s p := N21_1Pair.radial_logDeriv_inverse_cancel hW s hp
  show (r.atCut a s).harmonic K c (r.g s (radialInv r.W s p)) + a.strength K * _ - chi K * (logDeriv (r.dom s) (r.g s) s (radialInv r.W s p)).im + 0 * _ + chi K * trn _ = _
  rw [e1, e2, ha]
  unfold dA trn
  rw [Complex.neg_im]; ring

end IGBlueprint.Lib.N66_3Fin
