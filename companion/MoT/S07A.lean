import MoT.S07AB
import MoT.S07AC

/-!
#, piece 7.1: the reverse marked driver (deterministic)

Text §7, "Half-plane" (`paper/parts/10-reverse.tex`, lines 20 to 98): the maps `g_{s,t}`, `F_{s,t}`,
their composition, "the inverse of the usual forward chordal mapping-out function with driver
`U_{T-t}` on `[0,T]` is `g_{0,T}`", "the same holds on subintervals", and "the reversed `V` has
derivative `2/Z`". No probability here. `U` is only assumed continuous on `[0,T]`.
Theorems: (a) `reverse_flow`, `reverse_conformal`, (b) `reverse_comp`,
(c) `reverse_is_inverse`, (d) `reverse_marked`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set
open QuantumZipper (H revMap fwdMap fwdMapInv fwdHull revHull)
open InteractingSLE (IsHPHull)
open SupercriticalConformalCovariance (IsConformalBijection)

namespace MoT.S07A

variable {U V : ℝ → ℝ} {T s t u : ℝ}

/-- **(a), the equation.** For `z ∈ ℍ` the path `t ↦ g_{s,t}(z)` starts at `z`, stays in `ℍ`,
solves `∂_t g = -2/(g - U_t)` on `[s,T]`, is the only solution, and its height increases. -/
theorem reverse_flow (hU : ContinuousOn U (Icc 0 T)) (hs : 0 ≤ s) (hsT : s ≤ T) {z : ℂ}
    (hz : z ∈ H) :
    gRev U s s z = z ∧
    (∀ t ∈ Icc s T, gRev U s t z ∈ H ∧
      HasDerivWithinAt (fun t => gRev U s t z) (-2 / (gRev U s t z - U t)) (Icc s T) t) ∧
    (∀ v : ℝ → ℂ, v s = z →
      (∀ t ∈ Icc s T, HasDerivWithinAt v (-2 / (v t - U t)) (Icc s T) t) →
      EqOn v (fun t => gRev U s t z) (Icc s T)) ∧
    StrictMonoOn (fun t => (gRev U s t z).im) (Icc s T) := by
  obtain ⟨W, hW, h⟩ := exists_ext hU (hs.trans hsT)
  have hg : ∀ t ∈ Icc s T, gRev U s t = gRev W s t := fun t ht => gRev_congr h hs ht.1 ht.2
  have hd : ∀ t ∈ Icc s T, U t = W t := fun t ht => h ⟨hs.trans ht.1, ht.2⟩
  have hsm : s ∈ Icc s T := ⟨le_rfl, hsT⟩
  refine ⟨by rw [hg s hsm, gRev_self hW hz], fun t ht => ⟨?_, ?_⟩, fun v hv0 hv => ?_, ?_⟩
  · rw [hg t ht]; exact gRev_mem hW ht.1 hz
  · rw [hg t ht, hd t ht]
    exact (gRev_deriv hW hsT hz ht).congr (fun r hr => by rw [hg r hr]) (by rw [hg t ht])
  · have h1 := gRev_unique hW hz hv0 fun t ht => by rw [← hd t ht]; exact hv t ht
    exact fun t ht => (h1 ht).trans (by simp only [hg t ht])
  · exact (gRev_im_mono hW hz).congr fun t ht => by simp only [hg t ht]

/-- **(a), the maps.** `g_{s,t}` and `F_{s,t}` map `ℍ` conformally onto `ℍ` minus a compact hull,
and `(Im g_{s,t}(z))² ≤ (Im z)² + 4(t-s)`. -/
theorem reverse_conformal (hU : ContinuousOn U (Icc 0 T)) (hs : 0 ≤ s) (hst : s ≤ t)
    (htT : t ≤ T) :
    (∃ K, IsHPHull K ∧ IsConformalBijection (gRev U s t) H (H \ K)) ∧
    (∃ K, IsHPHull K ∧ IsConformalBijection (FRev U s t) H (H \ K)) ∧
    ∀ z ∈ H, (gRev U s t z).im ^ 2 ≤ z.im ^ 2 + 4 * (t - s) := by
  obtain ⟨W, hW, h⟩ := exists_ext hU (hs.trans (hst.trans htT))
  rw [gRev_congr h hs hst htT, FRev_congr h hs hst htT]
  exact ⟨⟨_, isHPHull_shift hW hst, gRev_conformal hW hst⟩,
    ⟨_, InteractingSLE.isHPHull_fwdHull (continuous_revDrive hW s t) (sub_nonneg.2 hst),
      FRev_conformal hW hst⟩, fun z hz => gRev_im_sq hW hst hz⟩

/-- **(b)** `g_{t,u} ∘ g_{s,t} = g_{s,u}` and `F_{t,u} ∘ F_{s,t} = F_{s,u}` on `ℍ`. -/
theorem reverse_comp (hU : ContinuousOn U (Icc 0 T)) (hs : 0 ≤ s) (hst : s ≤ t) (htu : t ≤ u)
    (huT : u ≤ T) :
    EqOn (gRev U t u ∘ gRev U s t) (gRev U s u) H ∧
    EqOn (FRev U t u ∘ FRev U s t) (FRev U s u) H := by
  obtain ⟨W, hW, h⟩ := exists_ext hU (hs.trans (hst.trans (htu.trans huT)))
  rw [gRev_congr h hs hst (htu.trans huT), gRev_congr h (hs.trans hst) htu huT,
    gRev_congr h hs (hst.trans htu) huT, FRev_congr h hs hst (htu.trans huT),
    FRev_congr h (hs.trans hst) htu huT, FRev_congr h hs (hst.trans htu) huT]
  exact ⟨fun z hz => gRev_comp hW hst htu hz, fun z hz => FRev_comp hW hst htu hz⟩

/-- **(c)** Let `Û_v = U_{t-v} - U_t`, `0 ≤ v ≤ t-s`. Then `F_{s,t}` is the inverse of the centered
forward map of the driver `Û` at time `t-s`, and the hull left out by `F_{s,t}` is the forward hull
of `Û`. For `s = 0`, `t = T` this is the statement for the whole interval. -/
theorem reverse_is_inverse (hU : ContinuousOn U (Icc 0 T)) (hs : 0 ≤ s) (hst : s ≤ t)
    (htT : t ≤ T) :
    Continuous (revDrive U s t) ∧
    (∀ v ∈ Icc 0 (t - s), revDrive U s t v = U (t - v) - U t) ∧
    FRev U s t '' H = H \ fwdHull (revDrive U s t) (t - s) ∧
    (∀ z ∈ H, fwdMap (revDrive U s t) (t - s) (FRev U s t z) = z) ∧
    (∀ w ∈ H \ fwdHull (revDrive U s t) (t - s),
      fwdMap (revDrive U s t) (t - s) w ∈ H ∧
        FRev U s t (fwdMap (revDrive U s t) (t - s) w) = w) ∧
    EqOn (fwdMapInv (revDrive U s t) (t - s)) (FRev U s t) H := by
  obtain ⟨W, hW, h⟩ := exists_ext hU (hs.trans (hst.trans htT))
  have hv : ∀ v ∈ Icc 0 (t - s), revDrive U s t v = U (t - v) - U t :=
    fun v hv => revDrive_of_mem hv
  refine ⟨?_, hv, ?_⟩
  · rw [revDrive_congr h hs hst htT]; exact continuous_revDrive hW s t
  rw [revDrive_congr h hs hst htT, FRev_congr h hs hst htT]
  refine ⟨image_FRev hW hst, fun z hz => fwdMap_FRev hW hst hz, fun w hw => ?_,
    fwdMapInv_eq_FRev hW hst⟩
  rw [← image_FRev hW hst] at hw
  obtain ⟨z, hz, rfl⟩ := hw
  rw [fwdMap_FRev hW hst hz]
  exact ⟨hz, rfl⟩

/-- **(d)** A marked reverse driver `(U,V)` on `[s,t]`, read backwards and centered at `U_t`, is a
marked forward driver: `V̂_v = V_{t-v} - U_t` satisfies `V̂_v = V̂_0 + 2∫₀ᵛ dx/(V̂_x - Û_x)`. Its gap
is the old gap read backwards. -/
theorem reverse_marked (h : RevMarked U V s t) :
    FwdMarked (revDrive U s t) (fun v => V (t - v) - U t) (t - s) ∧
    ∀ v ∈ Icc 0 (t - s), (V (t - v) - U t) - revDrive U s t v = V (t - v) - U (t - v) :=
  marked_rev h

end MoT.S07A
