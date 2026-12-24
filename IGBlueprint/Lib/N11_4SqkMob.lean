import IGBlueprint.Lib.N16_1FinMob
import IGBlueprint.Lib.N17_1FinScale
import IGBlueprint.Lib.N11_4CupEx

/-! # Node 11.4, the middle of a walk, `RoomStep`: the change of the coordinates

`mb y A B` is `w ↦ y - A / (w - B)`. `trans`: two charts of one region differ by a real Moebius map. `change`: after one of countably many maps
`mb r 1 s` any chart `f` is `f₀ ∘ mb y A B` with `y` beyond a given place `p₂` of the line of `f₀`, up to the line. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex
open QuantumZipper.CA (realMobius exists_realMobius_of_bijOn_H realMobius_mem_H univalentOPH
  univalentOPH_apply_symm_apply univalentOPH_symm_apply_apply differentiableOn_univalentOPH_symm)

namespace IGBlueprint.Lib.N11_4Sqk

open IGBlueprint IGBlueprint.Lib InteractingSLE InteractingSLE.Theorem14
open IGBlueprint.Lib.N16_1Fin (Mob mob_translate mob_dilation mob_exchange)

local notation "QH" => QuantumZipper.H

/-- `w ↦ y - A / (w - B)`. -/
def mb (y A B : ℝ) : SphereMap := translate (y : ℂ) ∘ dilation A ∘ exchange ∘ translate ((-B : ℝ) : ℂ)

variable {y A B : ℝ}

theorem mb_mob (hA : 0 < A) : Mob (mb y A B) :=
  (mob_translate y).comp ((mob_dilation hA).comp (mob_exchange.comp (mob_translate (-B))))

theorem mb_pt {w : ℂ} (h : w ≠ B) : mb y A B (pt w) = pt ((y : ℂ) - A / (w - B)) := by
  have h1 : w + ((-B : ℝ) : ℂ) ≠ 0 := by push_cast; rw [← sub_eq_add_neg]; exact sub_ne_zero.2 h
  show translate (y : ℂ) (dilation A (exchange (pt (w + ((-B : ℝ) : ℂ))))) = _
  rw [N11_4.exchange_pt_ne h1]
  show pt ((A : ℂ) * -(w + ((-B : ℝ) : ℂ))⁻¹ + y) = _
  congr 1
  push_cast
  rw [← sub_eq_add_neg w, div_eq_mul_inv]; ring

theorem mb_pole : mb y A B pole = pt (y : ℂ) := by
  show translate (y : ℂ) (dilation A (exchange pole)) = _
  rw [N17_2Ends.exchange_pole]
  show pt ((A : ℂ) * 0 + y) = _
  rw [mul_zero, zero_add]

theorem mb_B : mb y A B (pt (B : ℂ)) = pole := by
  show translate (y : ℂ) (dilation A (exchange (pt ((B : ℂ) + ((-B : ℝ) : ℂ))))) = _
  rw [show (B : ℂ) + ((-B : ℝ) : ℂ) = 0 by push_cast; ring, N17_2Ends.exchange_pt_zero]
  rfl

theorem mb_real {x : ℝ} (h : x ≠ B) : mb y A B (realPt x) = realPt (y - A / (x - B)) := by
  show mb y A B (pt (x : ℂ)) = pt ((y - A / (x - B) : ℝ) : ℂ)
  rw [mb_pt (by exact_mod_cast h)]; push_cast; rfl

/-- **Two charts of one region differ by a real Moebius map.** -/
theorem trans {f f₀ : SphereMap} {O : Region} (hO : O ⊆ half) (hf : Extended f half O) (hf₀ : Extended f₀ half O) :
    ∃ a b c d : ℝ, 0 < a * d - b * c ∧ ∀ z ∈ QH, f₀ (pt z) = f (pt (realMobius a b c d z)) := by
  have hHo : IsOpen QH := isOpen_lt continuous_const Complex.continuous_im
  have hm : ∀ {z : ℂ}, z ∈ QH → pt z ∈ half := fun hz => ⟨_, hz, rfl⟩
  have key : ∀ g : SphereMap, Extended g half O → (∀ z ∈ QH, g (pt z) = pt (localCoord g z)) ∧ DifferentiableOn ℂ (localCoord g) QH ∧
      InjOn (localCoord g) QH ∧ localCoord g '' QH = pt ⁻¹' O := fun g hg => by
    obtain ⟨⟨-, -, hb, -, hd⟩, -⟩ := hg
    have h1 : ∀ z ∈ QH, g (pt z) = pt (localCoord g z) := fun z hz => by
      obtain ⟨w, -, e⟩ := hO (hb.mapsTo (hm hz))
      show _ = pt (value (g (pt z)))
      rw [← e]; rfl
    refine ⟨h1, fun z hz => (hd z (hm hz) (by rw [h1 z hz]; exact OnePoint.coe_ne_infty _)).differentiableWithinAt, fun z hz w hw e => ?_, ?_⟩
    · exact OnePoint.coe_injective (hb.injOn (hm hz) (hm hw) (((h1 z hz).trans (congrArg pt e)).trans (h1 w hw).symm))
    · ext w
      constructor
      · rintro ⟨z, hz, rfl⟩
        show pt (localCoord g z) ∈ O
        rw [← h1 z hz]; exact hb.mapsTo (hm hz)
      · intro hw
        obtain ⟨_, ⟨z, hz, rfl⟩, e⟩ := hb.surjOn hw
        exact ⟨z, hz, OnePoint.coe_injective ((h1 z hz).symm.trans e)⟩
  obtain ⟨hlc, hd, hi, hs⟩ := key f hf
  obtain ⟨hlc₀, hd₀, hi₀, hs₀⟩ := key f₀ hf₀
  set e := univalentOPH hHo hd hi
  have hmem : ∀ z ∈ QH, localCoord f₀ z ∈ localCoord f '' QH := fun z hz => by rw [hs, ← hs₀]; exact mem_image_of_mem _ hz
  have hh : ∀ z ∈ QH, localCoord f (e.symm (localCoord f₀ z)) = localCoord f₀ z := fun z hz =>
    univalentOPH_apply_symm_apply hHo hd hi (hmem z hz)
  have hhH : ∀ z ∈ QH, e.symm (localCoord f₀ z) ∈ QH := fun z hz => (univalentOPH hHo hd hi).map_target (hmem z hz)
  have hhd : DifferentiableOn ℂ (fun z => e.symm (localCoord f₀ z)) QH :=
    (differentiableOn_univalentOPH_symm hHo hd hi).comp hd₀ fun z hz => hmem z hz
  have hbij : BijOn (fun z => e.symm (localCoord f₀ z)) QH QH := by
    refine ⟨fun z hz => hhH z hz, fun z hz w hw he => ?_, fun w hw => ?_⟩
    · exact hi₀ hz hw (by rw [← hh z hz, ← hh w hw]; exact congrArg _ he)
    · obtain ⟨z, hz, h⟩ : localCoord f w ∈ localCoord f₀ '' QH := by rw [hs₀, ← hs]; exact mem_image_of_mem _ hw
      refine ⟨z, hz, ?_⟩
      show e.symm (localCoord f₀ z) = w
      rw [h]; exact univalentOPH_symm_apply_apply hHo hd hi hw
  obtain ⟨a, b, c, d, hdet, hM⟩ := exists_realMobius_of_bijOn_H hhd hbij
  refine ⟨a, b, c, d, hdet, fun z hz => ?_⟩
  rw [← hM hz, hlc _ (hhH z hz), hh z hz, hlc₀ z hz]

/-- The algebra of `change`. -/
theorem alg {a b c d y s : ℝ} (hdet : 0 < a * d - b * c) (hD : c * y + d ≠ 0) {w : ℂ} (hw : 0 < w.im) :
    realMobius a b c d ((y : ℂ) - ((c * y + d) ^ 2 / (a * d - b * c) : ℝ) / (w - (s - c * (c * y + d) / (a * d - b * c) : ℝ))) =
      (((a * y + b) / (c * y + d) : ℝ) : ℂ) - (1 : ℝ) / (w - s) := by
  set Δ := a * d - b * c with hΔ
  set D := c * y + d with hDD
  have hΔ' : (Δ : ℂ) ≠ 0 := by exact_mod_cast hdet.ne'
  have hD' : (D : ℂ) ≠ 0 := by exact_mod_cast hD
  set u : ℂ := w - s with hu
  have hui : 0 < u.im := by rw [hu, sub_im, ofReal_im, sub_zero]; exact hw
  have hu0 : u ≠ 0 := fun h => by rw [h] at hui; exact lt_irrefl _ hui
  have hE : (Δ : ℂ) * u + c * D ≠ 0 := fun h => by
    have := congrArg Complex.im h
    rw [add_im, im_ofReal_mul, im_ofReal_mul, ofReal_im, mul_zero, add_zero, zero_im] at this
    exact (mul_pos hdet hui).ne' this
  have e1 : w - ((s - c * D / Δ : ℝ) : ℂ) = ((Δ : ℂ) * u + c * D) / Δ := by
    rw [hu]; push_cast; field_simp; ring
  have e2 : (y : ℂ) - ((D ^ 2 / Δ : ℝ) : ℂ) / (w - ((s - c * D / Δ : ℝ) : ℂ)) = (y : ℂ) - D ^ 2 / ((Δ : ℂ) * u + c * D) := by
    rw [e1]; push_cast; field_simp
  have e3 : (c : ℂ) * ((y : ℂ) - D ^ 2 / ((Δ : ℂ) * u + c * D)) + d = D * Δ * u / ((Δ : ℂ) * u + c * D) := by
    rw [eq_div_iff hE, add_mul, mul_sub, sub_mul, mul_assoc (c : ℂ) (_ / _), div_mul_cancel₀ _ hE, hDD]; push_cast; ring
  have e4 : (a : ℂ) * ((y : ℂ) - D ^ 2 / ((Δ : ℂ) * u + c * D)) + b = ((a * y + b) * Δ * u - Δ * D) / ((Δ : ℂ) * u + c * D) := by
    rw [eq_div_iff hE, add_mul, mul_sub, sub_mul, mul_assoc (a : ℂ) (_ / _), div_mul_cancel₀ _ hE, hDD, hΔ]; push_cast; ring
  rw [e2]
  unfold realMobius
  rw [e3, e4, div_div_div_cancel_right₀ hE]
  push_cast
  field_simp

/-- **Any chart in good coordinates**: `y` lies beyond `p₂`, and the place `p₁` of the line of `f₀` is on the positive side. -/
theorem change {f f₀ : SphereMap} {O : Region} (hO : O ⊆ half) (hf : Extended f half O) (hf₀ : Extended f₀ half O) (p₁ p₂ : ℝ) :
    ∃ (r s : ℚ) (y A B : ℝ), p₂ < y ∧ 0 < A ∧ 0 < A / (y - p₁) + B ∧ EqOn (f ∘ mb r 1 s) (f₀ ∘ mb y A B) (closure half) := by
  obtain ⟨a, b, c, d, hdet, h⟩ := trans hO hf hf₀
  set y₀ := max p₂ (-d / c) + 1 with hy₀
  have hden : ∀ y, y₀ ≤ y → c * y + d ≠ 0 := fun y hy e => by
    have h1 : -d / c < y := by linarith [le_max_right p₂ (-d / c)]
    rcases eq_or_ne c 0 with rfl | hc
    · rw [zero_mul, zero_add] at e
      rw [e] at hdet; simp at hdet
    · exact h1.ne (by rw [div_eq_iff hc]; linarith)
  set M : ℝ → ℝ := fun y => (a * y + b) / (c * y + d) with hM
  have hMc : ContinuousOn M (Icc y₀ (y₀ + 1)) := ContinuousOn.div (by fun_prop) (by fun_prop) fun y hy => hden y hy.1
  have hlt : M y₀ < M (y₀ + 1) := by
    have h0 := hden y₀ le_rfl
    have h1 := hden (y₀ + 1) (by linarith)
    have hpos : 0 < (c * y₀ + d) * (c * (y₀ + 1) + d) := by
      by_contra hn
      have hcc : ContinuousOn (fun y => c * y + d) (Icc y₀ (y₀ + 1)) := by fun_prop
      have hz : (0 : ℝ) ∈ uIcc (c * y₀ + d) (c * (y₀ + 1) + d) := by
        rcases mul_nonpos_iff.1 (not_lt.1 hn) with h | h
        · exact mem_uIcc.2 (Or.inr ⟨h.2, h.1⟩)
        · exact mem_uIcc.2 (Or.inl ⟨h.1, h.2⟩)
      have hle : y₀ ≤ y₀ + 1 := by linarith
      obtain ⟨x, hx, e⟩ := intermediate_value_uIcc (by rwa [uIcc_of_le hle]) hz
      rw [uIcc_of_le hle] at hx
      exact hden x hx.1 e
    have : M (y₀ + 1) - M y₀ = (a * d - b * c) / ((c * y₀ + d) * (c * (y₀ + 1) + d)) := by
      show (a * (y₀ + 1) + b) / (c * (y₀ + 1) + d) - (a * y₀ + b) / (c * y₀ + d) = _
      rw [div_sub_div _ _ h1 h0]
      congr 1 <;> ring
    have := div_pos hdet hpos
    linarith
  obtain ⟨r, hr0, hr1⟩ := exists_rat_btwn hlt
  obtain ⟨y, hy, hyr⟩ := intermediate_value_Icc (by linarith) hMc ⟨hr0.le, hr1.le⟩
  have hy2 : p₂ < y := by linarith [le_max_left p₂ (-d / c), hy.1]
  have hD := hden y hy.1
  obtain ⟨s, hs⟩ := exists_rat_gt (-((c * y + d) ^ 2 / (a * d - b * c) / (y - p₁)) + c * (c * y + d) / (a * d - b * c))
  have hA : 0 < (c * y + d) ^ 2 / (a * d - b * c) := div_pos (by positivity) hdet
  refine ⟨r, s, y, (c * y + d) ^ 2 / (a * d - b * c), s - c * (c * y + d) / (a * d - b * c), hy2, hA, by linarith, ?_⟩
  have m1 : Mob (mb r 1 s) := mb_mob one_pos
  have m2 : Mob (mb y ((c * y + d) ^ 2 / (a * d - b * c)) (s - c * (c * y + d) / (a * d - b * c))) := mb_mob hA
  refine EqOn.of_subset_closure ?_ (hf.2.comp m1.cont.continuousOn m1.closed) (hf₀.2.comp m2.cont.continuousOn m2.closed) subset_closure subset_rfl
  rintro _ ⟨w, hw, rfl⟩
  have hw' : 0 < w.im := hw
  have hne : ∀ x : ℝ, w ≠ x := fun x e => by rw [e, ofReal_im] at hw'; exact lt_irrefl _ hw'
  have h2 := m2.half.mapsTo ⟨w, hw, rfl⟩
  show f (mb r 1 s (pt w)) = f₀ (mb y _ _ (pt w))
  rw [mb_pt (hne _)] at h2 ⊢
  obtain ⟨z, hz, ez⟩ := h2
  rw [mb_pt (hne _)]
  have h3 := h z hz
  rw [ez] at h3
  rw [h3]
  have ez' := OnePoint.coe_injective ez
  rw [ez', alg hdet hD hw', ← hyr]

end IGBlueprint.Lib.N11_4Sqk
