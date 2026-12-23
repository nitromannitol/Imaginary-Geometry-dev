import IGBlueprint.Lib.N63_6FinAut

/-!
# Node 63.6: the transition after the landing is a scaling
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N63_6Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin
open IGBlueprint.Lib.N27_4Fin (zipMap)
open QuantumZipper (Hbar)
open QuantumZipper.CA (realMobius)

variable {k r s : ℝ} {φ θ φ' θ' : ℂ → ℂ} {w w' : Word} {a a' : Stage} {f f' : HField} {V : Set (Word × (Curve × HField))}
  {τ τ' : ℝ≥0} {x x' : ℝ}

namespace Pair

variable (P : Pair k r s φ θ φ' θ' w w' a a' f f' V τ τ' x x')
include P

/-- The two landing points correspond. -/
theorem jp_zero : P.jp P.two.S 0 = a'.η τ' := by
  have T := P.two
  obtain ⟨c, hc, hφ, hφ'⟩ := T.cor
  have hc1 : c ∈ Ioo (-1:ℝ) 1 := ⟨hc.1, hc.2.trans one_pos⟩
  obtain ⟨v, hv, h0, h1, u', hu', h2⟩ := P.same.fwd τ le_rfl
  rw [P.jp_eq hv (by rw [← h1, P.land.lmap.zero]), ← h2, ti_tm T.spos (P.land'.pastne hu')]
  have hvr : v.im = 0 := im_zero_of (of_sym T.S) hv (by rw [← h1, P.land.place, tm_real]; exact ofReal_im _)
  have hv1 : v.re ∈ Ioo (-1:ℝ) 1 := abs_lt.1 ((abs_re_le_norm v).trans_lt (mem_ball_zero_iff.1 hv))
  have ev : v = ((v.re:ℝ):ℂ) := Complex.ext rfl (by simp [hvr])
  have hlt : v.re < c := by
    have h3 : (φ v).re < -r := by
      rw [← h1, P.land.place, tm_real, ofReal_re, div_lt_iff_of_neg (by linarith [P.land.far])]
      nlinarith [P.land.far, P.land.pos]
    by_contra hn
    have h4 := T.S.mono.monotoneOn hc1 hv1 (not_lt.1 hn)
    simp only [hφ, ofReal_re, ← ev] at h4
    linarith
  have hy : (φ' v).re < -s := by
    have h4 := T.S'.mono hv1 hc1 hlt
    simpa only [hφ', ofReal_re, ← ev] using h4
  have hyr : (φ' v).im = 0 := by rw [ev, T.S'.real hv1]; exact ofReal_im _
  rcases hu'.lt_or_eq with h3 | h3
  · exfalso
    have h4 := tm_im_zero T.spos (P.land'.pastne hu') (by rw [h2]; exact hyr)
    have h5 := P.land'.first u' h3 h4
    have h6 : a'.η u' = (((a'.η u').re:ℝ):ℂ) := Complex.ext rfl (by simp [h4])
    rw [← h2, h6, tm_real, ofReal_re, div_lt_iff₀ (by linarith)] at hy
    nlinarith [T.spos]
  · rw [h3]

/-- **The transition is a scaling.** -/
theorem scale : ∃ l : ℝ, 0 < l ∧ ∀ ζ ∈ Hbar, zipMap a' τ' (l*ζ) = P.jp P.two.S ζ := by
  have T := P.two
  have hH : IsOpen QuantumZipper.H := QuantumZipper.isOpen_H
  have hP' := P.land'.lmap.plate
  have hP := P.land.lmap.plate
  choose! S hS1 hS2 using P.into
  choose! R hR1 hR2 using P.symm.into
  have key : ∀ (Q : Pair k r s φ θ φ' θ' w w' a a' f f' V τ τ' x x'), ∀ ζ ∈ QuantumZipper.H, ∀ ξ, zipMap a' τ' ξ = Q.jp Q.two.S ζ →
      Q.symm.jp Q.symm.two.S ξ = zipMap a τ ζ := by
    intro Q ζ hζ ξ h
    obtain ⟨v, hv, h0, h1, h2⟩ := Q.val (H_Hbar hζ)
    rw [Q.jp_eq hv h1] at h
    rw [Q.symm.jp_eq (v := v) hv (by rw [h, tm_ti Q.two.spos h2]), h1, ti_tm Q.two.rpos (Q.land.ne (H_Hbar hζ))]
  have hRS : ∀ ζ ∈ QuantumZipper.H, R (S ζ) = ζ := fun ζ hζ =>
    hP.inj (hR1 _ (hS1 ζ hζ)) hζ ((hR2 _ (hS1 ζ hζ)).trans (key P ζ hζ _ (hS2 ζ hζ)))
  have hSR : ∀ ξ ∈ QuantumZipper.H, S (R ξ) = ξ := by
    intro ξ hξ
    refine hP'.inj (hS1 _ (hR1 ξ hξ)) hξ ((hS2 _ (hR1 ξ hξ)).trans ?_)
    obtain ⟨v, hv, h0, h1, h2⟩ := P.symm.val (H_Hbar hξ)
    have h := hR2 ξ hξ
    rw [P.symm.jp_eq hv h1] at h
    rw [P.jp_eq (v := v) hv (by rw [h, tm_ti T.rpos h2]), h1, ti_tm T.spos (P.land'.ne (H_Hbar hξ))]
  have hb : BijOn S QuantumZipper.H QuantumZipper.H :=
    ⟨hS1, fun ζ hζ ξ hξ h => by rw [← hRS ζ hζ, h, hRS ξ hξ], fun ξ hξ => ⟨R ξ, hR1 ξ hξ, hSR ξ hξ⟩⟩
  have hd : DifferentiableOn ℂ S QuantumZipper.H := by
    intro ζ hζ
    set e := QuantumZipper.CA.univalentOPH hH hP'.hol hP'.inj
    have h1 : ∀ y ∈ QuantumZipper.H, S y = e.symm (P.jp T.S y) := fun y hy => by
      rw [← hS2 y hy]
      exact (QuantumZipper.CA.univalentOPH_symm_apply_apply hH hP'.hol hP'.inj (hS1 y hy)).symm
    have h2 : DifferentiableAt ℂ e.symm (P.jp T.S ζ) :=
      (QuantumZipper.CA.differentiableOn_univalentOPH_symm hH hP'.hol hP'.inj).differentiableAt
        ((QuantumZipper.CA.isOpen_image_of_injOn' hH hP'.hol hP'.inj).mem_nhds ⟨S ζ, hS1 ζ hζ, hS2 ζ hζ⟩)
    exact (h2.comp_differentiableWithinAt ζ (P.jp_diff ζ hζ)).congr h1 (h1 ζ hζ)
  obtain ⟨p, q, c, d, hdet, hM⟩ := QuantumZipper.CA.exists_realMobius_of_bijOn_H hd hb
  have hc0 : c = 0 := by
    by_contra hc
    have h2 : Tendsto (fun n : ℕ => ((n:ℂ)+1)*I) atTop (Bornology.cobounded ℂ) := by
      refine tendsto_norm_atTop_iff_cobounded.1 ?_
      have : ∀ n : ℕ, ‖((n:ℂ)+1)*I‖ = n+1 := fun n => by
        rw [norm_mul, norm_I, mul_one]
        have := Complex.norm_natCast (n+1); push_cast at this; exact this
      simp only [this]
      exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    have hnH : ∀ n : ℕ, ((n:ℂ)+1)*I ∈ QuantumZipper.H := fun n => by show (0:ℝ) < _; simp; positivity
    have h3 := P.jp_far.comp (tendsto_inf.2 ⟨h2, tendsto_principal.2 (Eventually.of_forall fun n => H_Hbar (hnH n))⟩)
    have hcC : (c:ℂ) ≠ 0 := ofReal_ne_zero.2 hc
    have h4 : Tendsto (fun n : ℕ => S (((n:ℂ)+1)*I)) atTop (𝓝 ((p/c:ℝ):ℂ)) := by
      have h5 : Tendsto (fun n : ℕ => (p/c:ℂ) + ((q*c-p*d)/c)*((c:ℂ)*(((n:ℂ)+1)*I)+d)⁻¹) atTop (𝓝 ((p/c:ℂ) + ((q*c-p*d)/c)*0)) :=
        tendsto_const_nhds.add ((tendsto_inv₀_cobounded.comp ((InteractingSLE.tendsto_affine_cobounded hcC).comp h2)).const_mul _)
      rw [mul_zero, add_zero] at h5
      push_cast
      refine h5.congr fun n => ?_
      rw [hM (hnH n)]
      have h6 := QuantumZipper.CA.realMobius_denom_ne_zero hdet (hnH n)
      unfold realMobius
      rw [eq_div_iff h6, add_mul, mul_assoc, inv_mul_cancel₀ h6, mul_one]
      field_simp; ring
    have h5 : Tendsto (fun n : ℕ => zipMap a' τ' (S (((n:ℂ)+1)*I))) atTop (𝓝 (zipMap a' τ' ((p/c:ℝ):ℂ))) :=
      (hP'.cont _ (real_bar _)).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨h4, Eventually.of_forall fun n => H_Hbar (hS1 _ (hnH n))⟩)
    have h6 : Tendsto (fun n : ℕ => P.jp T.S (((n:ℂ)+1)*I)) atTop (𝓝 (zipMap a' τ' ((p/c:ℝ):ℂ))) := h5.congr fun n => hS2 _ (hnH n)
    exact (tendsto_norm_atTop_iff_cobounded.2 h3).not_tendsto (disjoint_nhds_atTop _).symm h6.norm
  rw [hc0, mul_zero, sub_zero] at hdet
  have hd0 : d ≠ 0 := fun h => by rw [h, mul_zero] at hdet; exact lt_irrefl _ hdet
  have hl : 0 < p/d := by
    have : p/d = p*d/d^2 := by field_simp
    rw [this]; positivity
  have hSl : ∀ ζ ∈ QuantumZipper.H, S ζ = ((p/d:ℝ):ℂ)*ζ + ((q/d:ℝ):ℂ) := fun ζ hζ => by
    rw [hM hζ]; unfold realMobius
    rw [hc0]; push_cast
    have : (d:ℂ) ≠ 0 := ofReal_ne_zero.2 hd0
    rw [zero_mul, zero_add]; field_simp
  have hE : ∀ ζ ∈ Hbar, ((p/d:ℝ):ℂ)*ζ + ((q/d:ℝ):ℂ) ∈ Hbar := fun ζ hζ => by
    show (0:ℝ) ≤ _
    have h1 : (0:ℝ) ≤ ζ.im := hζ
    rw [add_im, ofReal_im, im_ofReal_mul, add_zero]; positivity
  have hcl : ∀ ζ ∈ Hbar, zipMap a' τ' (((p/d:ℝ):ℂ)*ζ + ((q/d:ℝ):ℂ)) = P.jp T.S ζ := by
    have h1 : EqOn (fun ζ => zipMap a' τ' (((p/d:ℝ):ℂ)*ζ + ((q/d:ℝ):ℂ))) (P.jp T.S) QuantumZipper.H := fun ζ hζ => by
      show zipMap a' τ' _ = _
      rw [← hSl ζ hζ, hS2 ζ hζ]
    exact h1.of_subset_closure (hP'.cont.comp (by fun_prop) hE) P.jp_cont H_Hbar (by rw [cl_H])
  have hq : ((q/d:ℝ):ℂ) = 0 := by
    refine tip_only P.land'.reg P.land'.life P.land'.time (real_bar _) ?_
    have := hcl 0 (by simpa using real_bar 0)
    rw [mul_zero, zero_add] at this
    rw [this, P.jp_zero]
  refine ⟨p/d, hl, fun ζ hζ => ?_⟩
  have := hcl ζ hζ
  rwa [hq, add_zero] at this

end Pair

end IGBlueprint.Lib.N63_6Fin
