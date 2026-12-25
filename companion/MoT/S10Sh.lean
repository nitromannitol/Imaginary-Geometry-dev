import IGBlueprint.Lib.N25_6WindowReadMeas
import IGBlueprint.S76QuantumData
import Mathlib

/-!
# S10, part h: the two preimages of the launch point at all times

For a driver whose reverse hull at time `T` is a simple curve: at each time `t ∈ (0,T]` the boundary map
of `F_{0,t}` vanishes at exactly two points `a_t < 0 < b_t`, and `F_{0,T}` identifies them.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open QuantumZipper (revMap revHull revMapBdry zeroMinus zeroPlus IsSimpleCurveHull Hbar weldingHom)
open QuantumZipper.Blueprint (IsCaratheodoryRevExt WeldingRel)

local notation "ℍu" => QuantumZipper.H

namespace MoT.S10

variable {W : ℝ → ℝ} {T : ℝ} {F : ℂ → ℂ}

theorem hull_ne (h : IsSimpleCurveHull (revHull W T)) : (revHull W T).Nonempty := by
  obtain ⟨g, -, -, -, -, h⟩ := h
  rw [h]; exact ⟨g 1, 1, ⟨one_pos, le_rfl⟩, rfl⟩

theorem car_plus (hF : IsCaratheodoryRevExt W T F) : F (zeroPlus W T) = 0 := by
  have hm := QuantumZipper.WeldingUniqueness.zeroMinus_nonpos W T
  have h := (hF.2.2.2.2.2.2 (zeroPlus W T) (QuantumZipper.Thm14WeldingData.hbar_ofReal _) (zeroMinus W T)
    (QuantumZipper.Thm14WeldingData.hbar_ofReal _)).2 (Or.inr ⟨zeroMinus W T, ⟨le_rfl, hm⟩,
      Or.inr ⟨by rw [hF.2.2.2.2.1], rfl⟩⟩)
  rw [h, hF.2.2.2.1]

/-- The boundary zeros. -/
theorem car_zeros (hF : IsCaratheodoryRevExt W T F) {x : ℝ} (h0 : F x = 0) :
    x = zeroMinus W T ∨ x = zeroPlus W T := by
  have hm := QuantumZipper.WeldingUniqueness.zeroMinus_nonpos W T
  have h := (hF.2.2.2.2.2.2 x (QuantumZipper.Thm14WeldingData.hbar_ofReal _) (zeroMinus W T)
    (QuantumZipper.Thm14WeldingData.hbar_ofReal _)).1 (by rw [h0, hF.2.2.2.1])
  rcases h with h | ⟨s, hs, ⟨hws, hφ⟩ | ⟨hws, hs'⟩⟩
  · exact Or.inl (Complex.ofReal_injective h)
  · have hφ0 : 0 ≤ weldingHom W T s := Real.sInf_nonneg fun _ hy => hy.1
    have : zeroMinus W T = 0 := le_antisymm hm (by rw [Complex.ofReal_inj] at hφ; linarith)
    have hs0 : s = 0 := le_antisymm hs.2 (by linarith [hs.1])
    left; rw [Complex.ofReal_injective hws, this, hs0]
  · right
    have hs'' : s = zeroMinus W T := (Complex.ofReal_injective hs').symm
    rw [Complex.ofReal_injective hws, hs'', hF.2.2.2.2.1]

/-- A boundary point goes to the closed hull or to the line, not into the image of the open half-plane. -/
theorem car_hull (hF : IsCaratheodoryRevExt W T F) {x : ℝ} (hx : F x ∈ ℍu) : F x ∈ revHull W T := by
  refine ⟨hx, ?_⟩
  rintro ⟨z, hz, hzx⟩
  have hz' : (0 : ℝ) < z.im := hz
  rw [← hF.1 hz] at hzx
  have h := (hF.2.2.2.2.2.2 z (le_of_lt hz') x (QuantumZipper.Thm14WeldingData.hbar_ofReal _)).1 hzx
  rcases h with h | ⟨s, hs, ⟨h, -⟩ | ⟨h, -⟩⟩ <;> rw [h, Complex.ofReal_im] at hz' <;> exact lt_irrefl _ hz'

/-- **The geometry at all times.** -/
theorem slit_points (hW : Continuous W) (hW0 : W 0 = 0) (hT : 0 < T) (hK : IsSimpleCurveHull (revHull W T))
    {t : ℝ} (ht : t ∈ Ioc 0 T) : zeroMinus W t < 0 ∧ 0 < zeroPlus W t ∧
      (∀ x : ℝ, revMapBdry W t x = 0 ↔ x = zeroMinus W t ∨ x = zeroPlus W t) ∧
      revMapBdry W T (zeroMinus W t) = revMapBdry W T (zeroPlus W t) ∧
      revMapBdry W T (zeroMinus W t) ∈ insert 0 (revHull W T) := by
  have hKt := QuantumZipper.B5.isSimpleCurveHull_of_le hW hW0 hT hK ht.1 ht.2
  obtain ⟨Ft, hFt⟩ := QuantumZipper.CaraR.revMapCaratheodory W hW hW0 t ht.1 hKt
  obtain ⟨FT, hFT⟩ := QuantumZipper.CaraR.revMapCaratheodory W hW hW0 T hT hK
  have b1 := fun x : ℝ => QuantumZipper.Thm14WeldingData.revMapBdry_eq_of_car hFt x
  have b2 := fun x : ℝ => QuantumZipper.Thm14WeldingData.revMapBdry_eq_of_car hFT x
  obtain ⟨h1, h2, -⟩ := QuantumZipper.WeldingConsistency.car_basic hW ht.1 hFt (hull_ne hKt)
  refine ⟨h1, h2, fun x => ?_, ?_⟩
  · rw [b1]
    refine ⟨car_zeros hFt, ?_⟩
    rintro (h | h)
    · rw [h]; exact hFt.2.2.2.1
    · rw [h]; exact car_plus hFt
  rw [b2, b2]
  rcases eq_or_lt_of_le ht.2 with h | h
  · subst h
    rw [hFT.2.2.2.1, car_plus hFT]; exact ⟨rfl, Or.inl rfl⟩
  · obtain ⟨hK', hne⟩ := QuantumZipper.WeldingConsistency.base_simple QuantumZipper.CoreArc.loewnerSubhullsOfArc
      hW hW0 hT hK ht.1 h
    have hWs : Continuous fun r => W (t + r) - W t := by fun_prop
    obtain ⟨FG, hFG⟩ := QuantumZipper.CaraR.revMapCaratheodory _ hWs (by simp) (T - t) (sub_pos.2 h) hK'
    have hc := QuantumZipper.WeldingConsistency.car_comp hW hW0 ht.1 h hFT hFt hFG
    have e1 : FT (zeroMinus W t) = FG 0 := by rw [hc, hFt.2.2.2.1]
    have e2 : FT (zeroPlus W t) = FG 0 := by rw [hc, car_plus hFt]
    obtain ⟨-, -, h3⟩ := QuantumZipper.WeldingConsistency.car_basic hWs (sub_pos.2 h) hFG hne
    exact ⟨e1.trans e2.symm, Or.inr (car_hull hFT (by rw [e1]; exact h3))⟩

end MoT.S10
