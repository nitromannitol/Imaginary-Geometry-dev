import IGBlueprint.Lib.N43_3FinSli
import IGBlueprint.Lib.N4_1AdaptHull

/-!
# Node 43.3: the slit chart and the mapping-out function of the first arc

`hull_of`: the first arc is a hull. `shift_of`: the mapping-out function of this hull after the slit chart is a real
translation. So the slit chart is known, up to a real shift, from the first arc.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Bornology
open SupercriticalConformalCovariance (IsConformalBijection)
open InteractingSLE (IsHPHull IsMapOut)

namespace IGBlueprint.Lib.N43_3Fin

open IGBlueprint IGBlueprint.Lib

variable {a : ArmInput}

/-- The part of the first arc in the half-plane. -/
def body (c : Curve) : Set ℂ := c.finiteTrace ∩ H

theorem diff_body (c : Curve) : H \ body c = H \ c.finiteTrace := by
  ext z; exact ⟨fun h => ⟨h.1, fun h' => h.2 ⟨h', h.1⟩⟩, fun h => ⟨h.1, fun h' => h.2 h'.1⟩⟩

/-- **The first arc is a hull.** -/
theorem hull_of (h : Arc a) : IsHPHull (body a.first) := by
  obtain ⟨hB, -, hT⟩ := back_facts h
  have hy := N59_2Fin.hydroAt_of hB.trace_sub hB.start_im
  have hE : QuantumZipper.H \ N29_4Fin.Kf (back a).halfCut 1 = H \ (back a).finiteTrace := by
    rw [← hB.ext_eq]; exact N59_2Fin.ext_eq hB.trace_sub
  have hK : N29_4Fin.Kf (back a).halfCut 1 = body (back a) := by
    have h1 : N29_4Fin.Kf (back a).halfCut 1 ⊆ QuantumZipper.H := hy.hull.1
    ext z
    constructor
    · intro hz
      refine ⟨by_contra fun h' => ?_, h1 hz⟩
      have : z ∈ QuantumZipper.H \ N29_4Fin.Kf (back a).halfCut 1 := by rw [hE]; exact ⟨h1 hz, h'⟩
      exact this.2 hz
    · intro hz
      by_contra h'
      have : z ∈ H \ (back a).finiteTrace := by rw [← hE]; exact ⟨hz.2, h'⟩
      exact this.2 hz.1
  have h2 : IsHPHull (body (back a)) := hK ▸ hy.hull
  have h3 := InteractingSLE.Sec5.CrossRestart.isHPHull_image_add h2 a.x
  have e : (fun z : ℂ => z + (a.x : ℂ)) '' body (back a) = body a.first := by
    ext z
    constructor
    · rintro ⟨w, ⟨hw, hw'⟩, rfl⟩
      exact ⟨(hT w).1 hw, by show 0 < (w + (a.x : ℂ)).im; simpa using (show 0 < w.im from hw')⟩
    · rintro ⟨hz, hz'⟩
      refine ⟨z - a.x, ⟨(hT _).2 (by simpa using hz), ?_⟩, by simp⟩
      show 0 < (z - (a.x : ℂ)).im
      simpa using (show 0 < z.im from hz')
  exact e ▸ h3

/-- **The mapping-out function after the slit chart is a real translation.** -/
theorem shift_of (h : Arc a) {Φ : ℂ → ℂ} {τ : ℂ → ℝ} {op sd ot : ℝ} (P : Pln a Φ τ op sd ot) :
    ∃ β : ℝ, ∀ z ∈ H, InteractingSLE.ConformalImage.mapOut (body a.first) (Φ z) = z + β := by
  have hg := InteractingSLE.ConformalImage.isMapOut_mapOut (hull_of h)
  set g := InteractingSLE.ConformalImage.mapOut (body a.first)
  have hd : QuantumZipper.H \ body a.first = H \ a.first.finiteTrace := diff_body _
  have hconf : IsConformalBijection (g ∘ Φ) H H := InteractingSLE.isConformalBijection_comp hg.1 (hd ▸ P.conf)
  obtain ⟨c, hc⟩ := P.near
  have hΦ : Tendsto Φ (cobounded ℂ ⊓ 𝓟 H) (cobounded ℂ ⊓ 𝓟 (QuantumZipper.H \ body a.first)) := by
    refine tendsto_inf.2 ⟨tendsto_of_near hc, tendsto_principal.2 ?_⟩
    filter_upwards [mem_inf_of_right (mem_principal_self H)] with z hz
    rw [hd]; exact P.conf.2.mapsTo hz
  have hn : Tendsto (fun z => (g ∘ Φ) z - z) (cobounded ℂ ⊓ 𝓟 H) (𝓝 (c : ℂ)) := by
    have h1 := (hg.2.comp hΦ).add hc
    rw [zero_add] at h1
    refine h1.congr fun z => ?_
    simp only [Function.comp_apply]; ring
  have hid : IsConformalBijection (id : ℂ → ℂ) H H := ⟨differentiableOn_id, bijOn_id _⟩
  obtain ⟨α, β, hα, hαβ⟩ := exists_aff hid ⟨0, fun z _ => by simp⟩ hconf (tendsto_of_near hn)
  have hα1 : α = 1 := by
    have e2 : Tendsto (fun z : ℂ => ((α : ℂ) - 1) * z) (cobounded ℂ ⊓ 𝓟 H) (𝓝 (c - β)) := by
      refine (hn.sub_const (β : ℂ)).congr' ?_
      filter_upwards [mem_inf_of_right (mem_principal_self H)] with z hz
      rw [← (hαβ z hz).1, id]; ring
    by_contra hne
    have hne' : ((α : ℂ) - 1) ≠ 0 := by
      intro e; exact hne (by exact_mod_cast sub_eq_zero.1 e)
    have := Hydro.neBot_H
    have e3 : Tendsto (fun z : ℂ => ((α : ℂ) - 1) * z) (cobounded ℂ ⊓ 𝓟 QuantumZipper.H) (cobounded ℂ) :=
      (tendsto_mul_left_cobounded hne').mono_left inf_le_left
    exact not_tendsto_nhds_of_tendsto_atTop (tendsto_norm_cobounded_atTop.comp e3) _ e2.norm
  refine ⟨β, fun z hz => ?_⟩
  have := (hαβ z hz).1
  rw [hα1, id] at this
  rw [← show (g ∘ Φ) z = g (Φ z) from rfl, ← this]
  push_cast; ring

end IGBlueprint.Lib.N43_3Fin
