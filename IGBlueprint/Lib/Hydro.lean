import IGBlueprint.Geometry
import InteractingSLE.Foundations.Loewner.Hull
import InteractingSLE.Foundations.Loewner.HullFilling
import InteractingSLE.Foundations.Loewner.HullKernel
import InteractingSLE.Foundations.Loewner.CapacityEstimates

/-!
# Hydrodynamic uniformization of hull complements

For a compact `ℍ`-hull `K` (Leo's `InteractingSLE.IsHPHull`) with mapping-out function `g`
(`IsMapOut K g`: `g : ℍ \ K → ℍ` conformal, `g z − z → 0`):

* `tendsto_hcap_inv`: any right inverse `F : ℍ → ℍ \ K` of `g` satisfies `z (z − F z) → hcap K`;
* `exists_inv`: such an `F` exists and is a conformal bijection `ℍ → ℍ \ K` (the hydro map on `ℍ`);
* `hydro_core`: conversely, any conformal bijection `F : ℍ → ℍ \ K` with `z (z − F z) → c` is the
  inverse of every mapping-out function, and `c = hcap K` (uniqueness of the hydro map and of `c`);
* `IsHydro E c f` is the clause list of the package's `HalfPath.hydro` for an exterior `E`;
  `isHydro_unique`: if `E = ℍ \ K` then `2c = hcap K` and `localCoord f` is the inverse map-out on `ℍ`,
  so two hydro maps agree on `ℍ`;
* exteriors of fillings: `H \ ε(IsFilling · A) = H \ fillH A` for compact `A`, a hull for path ranges;
* capacity: `0 ≤ hcap`, `hcap = 0 ↔ K = ∅`, monotone in `K` (Leo's `HPHull` API).
-/

set_option autoImplicit false

noncomputable section

open Set Filter Topology Bornology
open SupercriticalConformalCovariance (IsConformalBijection)

namespace IGBlueprint.Lib.Hydro

open IGBlueprint InteractingSLE

local notation "QH" => QuantumZipper.H

/-- The capacity of a hull given as a set. -/
def hcapOf (K : Set ℂ) (hK : IsHPHull K) : ℝ := HPHull.hcap ⟨K, hK⟩

theorem ne_zero_of_mem {w : ℂ} (hw : w ∈ QH) : w ≠ 0 := by
  rintro rfl
  exact absurd (show (0 : ℝ) < (0 : ℂ).im from hw) (by simp)

/-- A map of `ℍ` into `ℍ \ K` that moves points by a bounded amount near `∞` sends `∞` to `∞`. -/
theorem tendsto_cobounded_of_disp {K : Set ℂ} {F : ℂ → ℂ} (hmaps : ∀ z ∈ QH, F z ∈ QH \ K)
    {M : ℝ} (hM : ∀ᶠ z in cobounded ℂ ⊓ 𝓟 QH, ‖F z - z‖ ≤ M) :
    Tendsto F (cobounded ℂ ⊓ 𝓟 QH) (cobounded ℂ ⊓ 𝓟 (QH \ K)) := by
  refine tendsto_inf.2 ⟨tendsto_norm_atTop_iff_cobounded.1 ?_, tendsto_principal.2 ?_⟩
  · refine tendsto_atTop_mono' _ ?_ (tendsto_atTop_add_const_right _ (-M)
      (tendsto_norm_cobounded_atTop.mono_left inf_le_left))
    filter_upwards [hM] with z h1
    have h2 : ‖z‖ ≤ ‖F z - z‖ + ‖F z‖ := by
      calc ‖z‖ = ‖-(F z - z) + F z‖ := by ring_nf
        _ ≤ ‖-(F z - z)‖ + ‖F z‖ := norm_add_le _ _
        _ = _ := by rw [norm_neg]
    linarith
  · filter_upwards [mem_inf_of_right (mem_principal_self QH)] with z hz
    exact hmaps z hz

/-- **Expansion of the inverse map-out**: `z (z − F z) → hcap K`. -/
theorem tendsto_hcap_inv {K : Set ℂ} (hK : IsHPHull K) {g F : ℂ → ℂ} (hg : IsMapOut K g)
    (hmaps : ∀ z ∈ QH, F z ∈ QH \ K) (hright : ∀ z ∈ QH, g (F z) = z) :
    Tendsto (fun z => z * (z - F z)) (cobounded ℂ ⊓ 𝓟 QH) (𝓝 (hcapOf K hK : ℂ)) := by
  obtain ⟨M, hM⟩ := hg.exists_norm_sub_le hK
  have hdisp : ∀ᶠ z in cobounded ℂ ⊓ 𝓟 QH, ‖F z - z‖ ≤ M := by
    filter_upwards [mem_inf_of_right (mem_principal_self QH)] with z hz
    have h := hM (F z) (hmaps z hz)
    rw [hright z hz, norm_sub_rev] at h
    exact h
  have hFi := tendsto_cobounded_of_disp hmaps hdisp
  have hFne : ∀ z ∈ QH, F z ≠ 0 := fun z hz => ne_zero_of_mem (hmaps z hz).1
  have hG : Tendsto (fun z => F z * (z - F z)) (cobounded ℂ ⊓ 𝓟 QH)
      (𝓝 (hcapOf K hK : ℂ)) := by
    refine ((HPHull.tendsto_hcap ⟨K, hK⟩ hg).comp hFi).congr' ?_
    filter_upwards [mem_inf_of_right (mem_principal_self QH)] with z hz
    simp only [Function.comp_apply, hright z hz]
  have hinv : Tendsto (fun z => (F z)⁻¹) (cobounded ℂ ⊓ 𝓟 QH) (𝓝 0) :=
    tendsto_inv₀_cobounded.comp (hFi.mono_right inf_le_left)
  have hdiff : Tendsto (fun z => z - F z) (cobounded ℂ ⊓ 𝓟 QH) (𝓝 0) := by
    have h := hinv.mul hG
    rw [zero_mul] at h
    refine h.congr' ?_
    filter_upwards [mem_inf_of_right (mem_principal_self QH)] with z hz
    rw [← mul_assoc, inv_mul_cancel₀ (hFne z hz), one_mul]
  have hratio : Tendsto (fun z => z * (F z)⁻¹) (cobounded ℂ ⊓ 𝓟 QH) (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℂ))).add (hdiff.mul hinv)
    rw [zero_mul, add_zero] at h
    refine h.congr' ?_
    filter_upwards [mem_inf_of_right (mem_principal_self QH)] with z hz
    rw [sub_mul, mul_inv_cancel₀ (hFne z hz)]
    ring
  have h := hratio.mul hG
  rw [one_mul] at h
  refine h.congr' ?_
  filter_upwards [mem_inf_of_right (mem_principal_self QH)] with z hz
  rw [mul_assoc, ← mul_assoc (F z)⁻¹, inv_mul_cancel₀ (hFne z hz), one_mul]

/-- **Existence of the hydro map on `ℍ`**: the inverse of the mapping-out function. -/
theorem exists_inv {K : Set ℂ} (hK : IsHPHull K) :
    ∃ F : ℂ → ℂ, IsConformalBijection F QH (QH \ K) ∧
      Tendsto (fun z => z * (z - F z)) (cobounded ℂ ⊓ 𝓟 QH) (𝓝 (hcapOf K hK : ℂ)) ∧
      ∀ g, IsMapOut K g → ∀ z ∈ QH, g (F z) = z := by
  obtain ⟨g, hg⟩ := hK.exists_isMapOut
  have hF := isConformalBijection_invFunOn hK.isOpen hg.1
  have hright : ∀ z ∈ QH, g (Function.invFunOn g (QH \ K) z) = z := fun z hz =>
    hg.1.2.invOn_invFunOn.2 hz
  refine ⟨Function.invFunOn g (QH \ K), hF,
    tendsto_hcap_inv hK hg (fun z hz => hF.2.mapsTo hz) hright, fun g' hg' z hz => ?_⟩
  rw [← IsMapOut.eqOn hK hg hg' (hF.2.mapsTo hz)]
  exact hright z hz

theorem neBot_H : (cobounded ℂ ⊓ 𝓟 QH).NeBot := by
  have h := isHPHull_empty.neBot
  rwa [diff_empty] at h

/-- **Uniqueness of the hydro map and of its capacity** on `ℍ`: a conformal bijection
`F : ℍ → ℍ \ K` with `z (z − F z) → c` inverts every mapping-out function, and `c = hcap K`. -/
theorem hydro_core {K : Set ℂ} (hK : IsHPHull K) {F : ℂ → ℂ}
    (hF : IsConformalBijection F QH (QH \ K)) {c : ℂ}
    (hT : Tendsto (fun z => z * (z - F z)) (cobounded ℂ ⊓ 𝓟 QH) (𝓝 c)) :
    (∀ g, IsMapOut K g → ∀ z ∈ QH, g (F z) = z) ∧ c = (hcapOf K hK : ℂ) := by
  have hzinv : Tendsto (fun z : ℂ => z⁻¹) (cobounded ℂ ⊓ 𝓟 QH) (𝓝 0) :=
    tendsto_inv₀_cobounded.mono_left inf_le_left
  have hdiff : Tendsto (fun z => F z - z) (cobounded ℂ ⊓ 𝓟 QH) (𝓝 0) := by
    have h := (hzinv.mul hT).neg
    rw [zero_mul, neg_zero] at h
    refine h.congr' ?_
    filter_upwards [mem_inf_of_right (mem_principal_self QH)] with z hz
    rw [← mul_assoc, inv_mul_cancel₀ (ne_zero_of_mem hz), one_mul, neg_sub]
  have hdisp : ∀ᶠ z in cobounded ℂ ⊓ 𝓟 QH, ‖F z - z‖ ≤ 1 := by
    filter_upwards [hdiff.eventually (Metric.closedBall_mem_nhds (0 : ℂ) one_pos)] with z hz
    simpa [Metric.mem_closedBall, dist_zero_right] using hz
  have hFi := tendsto_cobounded_of_disp (fun z hz => hF.2.mapsTo hz) hdisp
  have hinv : ∀ g, IsMapOut K g → ∀ z ∈ QH, g (F z) = z := by
    intro g hg
    have hφ : IsMapOut ∅ (g ∘ F) := by
      refine ⟨?_, ?_⟩
      · rw [diff_empty]
        exact isConformalBijection_comp hg.1 hF
      · rw [diff_empty]
        have h := (hg.2.comp hFi).add hdiff
        rw [add_zero] at h
        refine h.congr fun z => ?_
        simp only [Function.comp_apply]
        ring
    intro z hz
    have h := IsMapOut.eqOn isHPHull_empty hφ isMapOut_empty_id (show z ∈ QH \ ∅ from ⟨hz, id⟩)
    simpa using h
  refine ⟨hinv, ?_⟩
  obtain ⟨g, hg⟩ := hK.exists_isMapOut
  haveI := neBot_H
  exact tendsto_nhds_unique hT
    (tendsto_hcap_inv hK hg (fun z hz => hF.2.mapsTo hz) (hinv g hg))

/-! ### The package's hydro clauses -/

/-- The clauses of `HalfPath.hydro` for an exterior `E` (so `a.hydro t c f ↔ IsHydro (a.exterior t) c f`
by definition). -/
def IsHydro (E : Set ℂ) (c : NNReal) (f : SphereMap) : Prop :=
  Extended f half (pt '' E) ∧ f pole = pole ∧
  Tendsto (fun z => z * (z - localCoord f z)) (cocompact ℂ ⊓ 𝓟 H) (𝓝 (2*(c : ℂ)))

theorem localCoord_pt {f : SphereMap} {z w : ℂ} (h : f (pt z) = pt w) : localCoord f z = w := by
  show value (f (pt z)) = w
  rw [h]
  rfl

/-- The local coordinate of a uniformization of `half` onto `pt '' E` is a conformal bijection
`ℍ → E`. -/
theorem isConformalBijection_localCoord {E : Set ℂ} {f : SphereMap}
    (hf : IsUniformization f half (pt '' E)) : IsConformalBijection (localCoord f) QH E := by
  obtain ⟨-, -, hbij, -, hdiff⟩ := hf
  have hval : ∀ z ∈ QH, ∃ w ∈ E, f (pt z) = pt w := fun z hz => by
    obtain ⟨w, hw, h⟩ := hbij.mapsTo (show pt z ∈ half from ⟨z, hz, rfl⟩)
    exact ⟨w, hw, h.symm⟩
  refine ⟨fun z hz => ?_, ⟨fun z hz => ?_, fun z₁ h₁ z₂ h₂ h => ?_, fun w hw => ?_⟩⟩
  · obtain ⟨w, -, hw⟩ := hval z hz
    refine (hdiff z ⟨z, hz, rfl⟩ ?_).differentiableWithinAt
    rw [hw]
    exact OnePoint.coe_ne_infty w
  · obtain ⟨w, hwE, hw⟩ := hval z hz
    rw [localCoord_pt hw]
    exact hwE
  · obtain ⟨w₁, -, hw₁⟩ := hval z₁ h₁
    obtain ⟨w₂, -, hw₂⟩ := hval z₂ h₂
    rw [localCoord_pt hw₁, localCoord_pt hw₂] at h
    have hpt : f (pt z₁) = f (pt z₂) := by rw [hw₁, hw₂, h]
    exact OnePoint.coe_injective (hbij.injOn ⟨z₁, h₁, rfl⟩ ⟨z₂, h₂, rfl⟩ hpt)
  · obtain ⟨x, ⟨z, hz, rfl⟩, hx⟩ := hbij.surjOn (show pt w ∈ pt '' E from ⟨w, hw, rfl⟩)
    exact ⟨z, hz, localCoord_pt hx⟩

/-- **Uniqueness for the package's hydro clauses.** If the exterior is `ℍ \ K` for a hull `K`, then
`2c = hcap K`, and on `ℍ` the hydro map inverts every mapping-out function of `K`. -/
theorem isHydro_unique {K E : Set ℂ} (hK : IsHPHull K) (hE : E = QH \ K) {c : NNReal}
    {f : SphereMap} (hf : IsHydro E c f) :
    2 * (c : ℝ) = hcapOf K hK ∧ ∀ g, IsMapOut K g → ∀ z ∈ QH, g (localCoord f z) = z := by
  obtain ⟨hext, -, hT⟩ := hf
  have hF : IsConformalBijection (localCoord f) QH (QH \ K) := by
    rw [← hE]; exact isConformalBijection_localCoord hext.1
  have hT' : Tendsto (fun z => z * (z - localCoord f z)) (cobounded ℂ ⊓ 𝓟 QH)
      (𝓝 (2 * (c : ℂ))) := by
    rw [Metric.cobounded_eq_cocompact]; exact hT
  obtain ⟨hinv, hc⟩ := hydro_core hK hF hT'
  refine ⟨?_, hinv⟩
  exact_mod_cast hc

/-- Two hydro maps of the same exterior agree on `ℍ` and have the same capacity. -/
theorem isHydro_eq {K E : Set ℂ} (hK : IsHPHull K) (hE : E = QH \ K) {c c' : NNReal}
    {f f' : SphereMap} (hf : IsHydro E c f) (hf' : IsHydro E c' f') :
    c = c' ∧ ∀ z ∈ QH, localCoord f z = localCoord f' z := by
  obtain ⟨h1, hinv⟩ := isHydro_unique hK hE hf
  obtain ⟨h1', hinv'⟩ := isHydro_unique hK hE hf'
  refine ⟨NNReal.eq (by linarith), fun z hz => ?_⟩
  obtain ⟨g, hg⟩ := hK.exists_isMapOut
  have hF := isConformalBijection_localCoord (E := E) hf.1.1
  have hF' := isConformalBijection_localCoord (E := E) hf'.1.1
  rw [hE] at hF hF'
  refine hg.1.2.injOn (hF.2.mapsTo hz) (hF'.2.mapsTo hz) ?_
  rw [hinv g hg z hz, hinv' g hg z hz]

/-! ### Exteriors of fillings and the capacity API -/

/-- The exterior read through `Classical.epsilon` is the complement of Leo's filling. -/
theorem diff_epsilon_isFilling {A : Set ℂ} (hA : IsCompact A) :
    QH \ Classical.epsilon (fun K => InteractingSLE.IsFilling K A) = QH \ fillH A := by
  have hex : ∃ K, InteractingSLE.IsFilling K A :=
    ⟨fillH A, (fillH_eq_iff_isFilling_of_isClosed hA.isBounded hA.isClosed
      (fillH_subset_H A)).2 rfl⟩
  have hspec : InteractingSLE.IsFilling (Classical.epsilon (fun K => InteractingSLE.IsFilling K A)) A :=
    Classical.epsilon_spec hex
  have h := (isFilling_iff_inter_H_eq_fillH hA.isBounded hA.isClosed).1 hspec
  rw [← h]
  ext z
  simp only [mem_diff, mem_inter_iff]
  tauto

/-- The filling of a path range started in the closed lower half-plane is a hull. -/
theorem isHPHull_fillH_track {η : NNReal → ℂ} {t : NNReal} (hη : ContinuousOn η (Icc 0 t))
    (h0 : (η 0).im ≤ 0) : IsHPHull (fillH (η '' Icc 0 t)) :=
  isHPHull_fillH_of_isPreconnected (isCompact_Icc.image_of_continuousOn hη).isBounded
    ((isPreconnected_Icc.image _ hη).union (η 0) ⟨0, ⟨le_rfl, bot_le⟩, rfl⟩ h0
      (convex_halfSpace_le (f := fun z : ℂ => z.im) Complex.imLm.isLinear 0).isPreconnected)

theorem hcapOf_nonneg (K : Set ℂ) (hK : IsHPHull K) : 0 ≤ hcapOf K hK :=
  HPHull.hcap_nonneg ⟨K, hK⟩

theorem hcapOf_eq_zero_iff (K : Set ℂ) (hK : IsHPHull K) : hcapOf K hK = 0 ↔ K = ∅ :=
  HPHull.hcap_eq_zero_iff ⟨K, hK⟩

theorem hcapOf_mono {K L : Set ℂ} (hK : IsHPHull K) (hL : IsHPHull L) (hKL : K ⊆ L) :
    hcapOf K hK ≤ hcapOf L hL :=
  HPHull.hcap_mono (A := ⟨K, hK⟩) (B := ⟨L, hL⟩) hKL

/-- Capacities of path fillings are monotone in time. -/
theorem hcapOf_fillH_mono {η : NNReal → ℂ} {t u : NNReal} (htu : t ≤ u)
    (hK : IsHPHull (fillH (η '' Icc 0 t))) (hL : IsHPHull (fillH (η '' Icc 0 u))) :
    hcapOf _ hK ≤ hcapOf _ hL :=
  hcapOf_mono hK hL (fillH_mono (image_mono (Icc_subset_Icc le_rfl htu)))

end IGBlueprint.Lib.Hydro
