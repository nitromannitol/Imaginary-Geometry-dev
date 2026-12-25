import MoT.S11JF
import MoT.S11JC
import MoT.S11JE

/-! # Piece 11-J: two charts, of a slit and of the whole curve

It replaces 11.5 of the text.
`F` is the chart of the component of `ℍ \ η` on the side `s`, `F_t` the chart of `ℍ \ η[0,t]`; `ψ_t = F_t⁻¹ ∘ F`.
Both sides, `F(-1) = -p` on the left and `F(1) = p` on the right, for any `p > 0` (the plan has `p = 1` on the left). -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Bornology QuantumZipper QuantumZipper.CA
open IGBlueprint (Side)
open QuantumZipper.CA.Uniformizer (refl refl_refl refl_injective isSimpleChord_refl_comp)

namespace MoT.S11J

/-- **11-J, the chart of one side of the curve.** `F` extends continuously and injectively to the closed half-plane; it maps the real ray on
the side `s` onto itself, and the other ray onto the curve: `F(-s u(t)) = η(t)` with `u` continuous, increasing, `u(0) = 0`,
`u(t) → ∞`. For every `t > 0` and every slit chart `F_t` with the same normalization the transition `ψ_t = F_t⁻¹ ∘ F` has the
properties `Transition`, with `u = u(t)`: in particular `|ψ_t(z) - z| ≤ 32 |z| (1 + |z|) / u(t)` for `u(t) ≥ 32`, `|z| ≤ u(t)/4`. -/
theorem two_charts {η : ℝ → ℂ} (hη : IsSimpleChord η) (s : Side) {p : ℝ} (hp : 0 < p) {F : ℂ → ℂ}
    (hF : Chart (sideComp η s) s.sign (s.sign * p) F) :
    ContinuousOn (extendFrom H F) Hbar ∧ InjOn (extendFrom H F) Hbar ∧ EqOn (extendFrom H F) F H ∧
    (fun x : ℝ => extendFrom H F x) '' s.ray = (fun x : ℝ => (x : ℂ)) '' s.ray ∧
    ∃ u : ℝ → ℝ, ContinuousOn u (Ici 0) ∧ StrictMonoOn u (Ici 0) ∧ u 0 = 0 ∧ Tendsto u atTop atTop ∧
      (∀ t, 0 ≤ t → extendFrom H F ((-(s.sign * u t) : ℝ) : ℂ) = η t) ∧
      ∀ t, 0 < t → ∀ Ft, SlitChart η t s p Ft → ∃ ψ, Transition s (u t) F Ft ψ := by
  -- the left side, with the extension called `G`
  have left : ∀ {η : ℝ → ℂ}, IsSimpleChord η → ∀ {F : ℂ → ℂ}, Chart (leftComponent η) (-1) (-p) F →
      ∃ G : ℂ → ℂ, (∀ z ∈ Hbar, Tendsto F (𝓝[H] z) (𝓝 (G z))) ∧ ContinuousOn G Hbar ∧ InjOn G Hbar ∧ EqOn G F H ∧
        (fun x : ℝ => G x) '' Iio 0 = (fun x : ℝ => (x : ℂ)) '' Iio 0 ∧
        ∃ u : ℝ → ℝ, ContinuousOn u (Ici 0) ∧ StrictMonoOn u (Ici 0) ∧ u 0 = 0 ∧ Tendsto u atTop atTop ∧
          (∀ t, 0 ≤ t → G (u t) = η t) ∧
          ∀ t, 0 < t → ∀ Ft, SlitChart η t .left p Ft → ∃ ψ, Transition .left (u t) F Ft ψ := by
    intro η hη F hF
    obtain ⟨G, hGF, hGc, hGi, hG0, hG1, hray, u, huc, hum, hu0, hut, huη⟩ := corr_left hη hp hF
    refine ⟨G, fun z hz => Car.tendsto_nhdsWithin_H_of_extension hGF hGc hz, hGc, hGi, hGF, hray, u, huc, hum, hu0, hut, huη,
      fun t ht Ft hFt => ?_⟩
    have hU : 0 < u t := by rw [← hu0]; exact hum (mem_Ici.2 le_rfl) (mem_Ici.2 ht.le) ht
    refine transition_left hη hp hU hF.diff hF.bij.injOn (fun z hz => ?_) hGF hGc hGi hG0 hG1 (fun x hx => ?_) hFt
    · have h1 := (hF.bij.mapsTo hz).1
      exact ⟨h1.1, fun h => h1.2 (image_mono (fun _ hx => hx.1) h)⟩
    · rcases lt_or_ge x 0 with h | h
      · obtain ⟨y, -, hy⟩ := hray.subset ⟨x, h, rfl⟩
        rintro ⟨h1, -⟩
        have h2 : 0 < (G x).im := h1
        rw [← show (y : ℂ) = G x from hy] at h2; simp at h2
      · obtain ⟨r, hr, hrx⟩ := intermediate_value_Icc ht.le (huc.mono fun _ hx => hx.1) (show x ∈ Icc (u 0) (u t) by
          rw [hu0]; exact ⟨h, hx.le⟩)
        rintro ⟨-, h1⟩
        exact h1 ⟨r, hr, by rw [← huη r hr.1, hrx]⟩
  cases s with
  | left =>
    have e : Side.left.ray = Iio 0 := by ext x; simp [Side.ray, Side.sign]
    obtain ⟨G, hG, hGc, hGi, hGF, hray, u, huc, hum, hu0, hut, huη, hψ⟩ := left hη (F := F) (by
      simpa [sideComp, Side.select, Side.sign] using hF)
    have hE := extendFrom_eqOn hG
    have hER : ∀ x : ℝ, extendFrom H F x = G x := fun x => hE (Car.ofReal_mem_Hbar x)
    refine ⟨hGc.congr hE, hGi.congr hE.symm, fun z hz => (hE (H_subset_Hbar hz)).trans (hGF hz), ?_, u, huc, hum, hu0, hut,
      fun t ht => ?_, hψ⟩
    · simp only [hER]; rw [e]; exact hray
    · rw [hER, ← huη t ht]; simp [Side.sign]
  | right =>
    have e : ∀ x : ℝ, x ∈ Side.right.ray ↔ -x ∈ Iio (0 : ℝ) := fun x => by simp [Side.ray, Side.sign]
    have hF' : Chart (rightComponent η) 1 p F := by simpa [sideComp, Side.select, Side.sign] using hF
    have h1 := hF'.refl
    rw [preimage_right] at h1
    obtain ⟨G', hG', hGc, hGi, hGF, hray, u, huc, hum, hu0, hut, huη, hψ⟩ := left (isSimpleChord_refl_comp hη) h1
    set G : ℂ → ℂ := fun v => refl (G' (refl v)) with hGdef
    have hG : ∀ z ∈ Hbar, Tendsto F (𝓝[H] z) (𝓝 (G z)) := fun z hz => by
      have h2 := tendsto_reflMap (z := z) (w := G z) (by
        rw [hGdef, refl_refl]; exact hG' _ (refl_mem_Hbar' hz))
      simpa only [refl_refl] using h2
    have hE := extendFrom_eqOn hG
    have hER : ∀ x : ℝ, extendFrom H F x = G x := fun x => hE (Car.ofReal_mem_Hbar x)
    refine ⟨(continuousOn_reflMap hGc).congr hE, InjOn.congr (fun a ha b hb hab => ?_) hE.symm, fun z hz => ?_, ?_, u, huc, hum, hu0, hut,
      fun t ht => ?_, fun t ht Ft hFt => ?_⟩
    · exact refl_injective (hGi (refl_mem_Hbar' ha) (refl_mem_Hbar' hb) (refl_injective hab))
    · rw [hE (H_subset_Hbar hz)]
      show refl (G' (refl z)) = F z
      rw [hGF (Uniformizer.refl_mem_H_iff.2 hz), refl_refl, refl_refl]
    · simp only [hER]
      apply Subset.antisymm
      · rintro _ ⟨x, hx, rfl⟩
        obtain ⟨y, hy, hyx⟩ := hray.subset ⟨-x, (e x).1 hx, rfl⟩
        refine ⟨-y, (e _).2 (by rwa [neg_neg]), ?_⟩
        show ((-y : ℝ) : ℂ) = refl (G' (refl x))
        rw [refl_real, ← show (y : ℂ) = G' ((-x : ℝ) : ℂ) from hyx, refl_real]
      · rintro _ ⟨y, hy, rfl⟩
        obtain ⟨x, hx, hxy⟩ := hray.superset ⟨-y, (e y).1 hy, rfl⟩
        refine ⟨-x, (e _).2 (by rwa [neg_neg]), ?_⟩
        show refl (G' (refl ((-x : ℝ) : ℂ))) = y
        rw [refl_real, neg_neg, show G' (x : ℂ) = ((-y : ℝ) : ℂ) from hxy, refl_real, neg_neg]
    · rw [hER]
      show refl (G' (refl _)) = _
      rw [refl_real, neg_neg, show Side.right.sign * u t = u t by simp [Side.sign], huη t ht]
      exact refl_refl _
    · obtain ⟨ψ, h2⟩ := hψ t ht _ hFt.refl
      exact ⟨_, Transition.refl hG h2⟩

/-- **11-J, convergence.** `ψ_t → id` uniformly on bounded sets of the closed half-plane (even of the plane), as `t → ∞`, uniformly in the
choice of the slit chart. -/
theorem transition_tendsto {s : Side} {F : ℂ → ℂ} {u : ℝ → ℝ} (hu : Tendsto u atTop atTop) (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in atTop, ∀ Ft ψ : ℂ → ℂ, Transition s (u t) F Ft ψ → ∀ z : ℂ, ‖z‖ ≤ R → ‖ψ z - z‖ ≤ ε := by
  filter_upwards [hu.eventually_ge_atTop 32, hu.eventually_ge_atTop (4 * R), hu.eventually_ge_atTop (32 * R * (1 + R) / ε)]
    with t h1 h2 h3 Ft ψ h z hz
  have hR : 0 ≤ R := (norm_nonneg z).trans hz
  refine (h.bound h1 z (by linarith)).trans ?_
  have hu0 : 0 < u t := by linarith
  rw [div_le_iff₀ hε] at h3
  rw [div_le_iff₀ hu0]
  calc 32 * ‖z‖ * (1 + ‖z‖) ≤ 32 * R * (1 + R) := by gcongr
    _ ≤ ε * u t := by linarith

end MoT.S11J
