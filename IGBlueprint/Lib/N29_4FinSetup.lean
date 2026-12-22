import IGBlueprint.Lib.N29_4FinRight

/-! # Node 29.4: from the observed formula to the continuous driver and fair expectations -/

set_option autoImplicit false
noncomputable section

open Set Metric Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal Real Classical

namespace IGBlueprint.Lib.N29_4Fin

open InteractingSLE InteractingSLE.Restart InteractingSLE.Ito
local notation "QH" => QuantumZipper.H

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 mΩ}
  {X : Ω → HalfPath} {w : Word} {G : Set Ω} {ω : Ω} {t : ℝ≥0} {q b p : ℝ}
  {hf : Ω → HField} {Mf : ChordMeans Ω} {S : Ω → Set ℝ≥0} {W : Ω → ℝ≥0 → ℝ} {n : Ω → ℝ≥0 → ℤ}
  {Wb : Ω → ℝ≥0 → ℝ} {e : Ω → ℝ}

/-- What the continuous driver `Wb` and the constant shift `e` do at a single outcome. -/
structure Rd (a : HalfPath) (q : ℝ) (w : Word) (b p : ℝ) (m : ℝ≥0 → HTest → ℝ) (S : Set ℝ≥0)
    (W : ℝ≥0 → ℝ) (n : ℝ≥0 → ℤ) (Wb : ℝ≥0 → ℝ) (e : ℝ) : Prop where
  c : Continuous Wb
  eq : ∀ t ∈ S, Wb t = W t
  shift : ∃ ν : ℤ, e = ν * p ∧ ∀ t ∈ S, 0 < a.cap t → n t = ν
  p0 : p = 0 → ∀ t ∈ S, n t = 0
  A : ∀ t, Abar q w b (m t) = Ap a w t (Wb t) e
  dense : Dense S
  form : ∀ t ∈ S, a.formula q w b t (W t) (n t * p) (m t)
  high : ∀ k : ℕ, HighCont a m (((k : ℝ) : ℂ) * Complex.I)

theorem Rd.hs {a : HalfPath} {m : ℝ≥0 → HTest → ℝ} {S : Set ℝ≥0} {W Wb : ℝ≥0 → ℝ} {n : ℝ≥0 → ℤ} {e : ℝ}
    (h : Rd a q w b p m S W n Wb e) : ∀ t ∈ S, 0 < a.cap t → (n t : ℝ) * p = e := by
  obtain ⟨ν, h1, h2⟩ := h.shift
  intro t ht hc; rw [h2 t ht hc, h1]

section
variable (hX : ∀ᵐ ω ∂P, (X ω).valid) (hA : ∀ t, Measurable[F t] fun ω => (X ω).η t) (hw : w.legal) (hq : 0 < q)
  (hs : ∀ᵐ x ∂P, Dense (S x) ∧ 0 ∈ S x ∧
      ∀ t ∈ S x, (X x).formula q w b t (W x t) (n x t * p) (Mf x t))
include hX hw hq hs

omit hq in
/-- The tested means are continuous at high points, in both cases. -/
theorem highCont_ae (hc : GreenBrackets P F X Mf ∨
      (p = 0 ∧ ExteriorCovariance P F X hf Mf ∧
        ∀ᵐ x ∂P, Function.Injective (X x).η ∧ (X x).driven (W x) ∧ S x = univ)) (z : ℂ) :
    ∀ᵐ ω ∂P, HighCont (X ω) (Mf ω) z := by
  by_cases hz : 1 < z.im
  · rcases hc with hg | ⟨rfl, -, hd⟩
    · filter_upwards [hX, (hg.1 (tst z (ball_win hz))).1] with ω ha h
      exact highCont_of ha (ball_win hz) h
    · filter_upwards [hX, hd, hs] with ω ha h h2
      obtain ⟨-, ⟨-, ⟨c, hc, hcW⟩, -⟩, hS⟩ := h
      have hWc : Continuous (W ω) := by
        rw [hcW]; exact hc.comp_continuous (cap_cont ha) fun t => ⟨t, rfl⟩
      intro T M hM0 hM hzM
      refine (Nz_cont (q := q) (b := b) ha hw hM0 hM hzM hWc 0).congr fun t ht => ?_
      have h3 := h2.2.2 t (by rw [hS]; exact mem_univ t)
      rw [mul_zero] at h3
      exact Mb_eq ha hM0 (fun s hs => hM s (hs.trans ht)) (by linarith) h3
  · exact ae_of_all _ fun ω T M hM0 _ hzM => absurd (show 1 < z.im by linarith) hz

include hA in
/-- **The continuous driver.** -/
theorem exists_reading {hf : Ω → HField} (hm : IsMeanProcess P F X hf Mf) (hp : AllowedShifts P F X w S W n p)
    (hH : ∀ z, ∀ᵐ ω ∂P, HighCont (X ω) (Mf ω) z) :
    ∃ Wb : Ω → ℝ≥0 → ℝ, ∃ e : Ω → ℝ, (∀ᵐ ω ∂P, Rd (X ω) q w b p (Mf ω) (S ω) (W ω) (n ω) (Wb ω) (e ω)) ∧
      (∀ t, Ver P F t fun ω => Wb ω t) ∧ (∀ t, Ver P F t fun ω => Al X w Wb e ω t) ∧
      (p ≠ 0 → ∀ᵐ ω ∂P, ∀ s t, (X ω).cap s = (X ω).cap t → Wb ω s = Wb ω t) := by
  have hHk : ∀ᵐ ω ∂P, ∀ k : ℕ, HighCont (X ω) (Mf ω) (((k : ℝ) : ℂ) * Complex.I) :=
    ae_all_iff.2 fun k => hH _
  have hAb : ∀ t, Ver P F t fun ω => Abar q w b (Mf ω t) := fun t => ver_Abar hX hm t (by
    filter_upwards [hX, hs, hHk] with ω ha h1 h2
    exact (Abar_spec ha hw hq h1.1 h1.2.2 h2).1 t)
  rcases hp with ⟨rfl, hn⟩ | ⟨hp, -, Y, hY, hK⟩
  · refine ⟨fun ω t => W0 (X ω) q w b (Mf ω t) t, fun _ => 0, ?_, fun t => ?_, fun t => ?_, fun h => absurd rfl h⟩
    · filter_upwards [hX, hs, hHk, hn] with ω ha h1 h2 h3
      obtain ⟨h4, h5⟩ := W0_spec ha hw hq h1.1 h1.2.2 (fun t _ => mul_zero _) h2
      exact ⟨h4, h5, ⟨0, by simp, fun t ht _ => h3 t ht⟩, fun _ => h3, fun t => by unfold W0 Ap AA; ring,
        h1.1, h1.2.2, h2⟩
    · have h1 : Ver P F t fun ω => ∑ i, rr w i * VV (X ω) w t i := by
        choose g h2 h3 using ver_VV hX hA hw t
        refine ⟨fun ω => ∑ i, rr w i * g i ω, Finset.measurable_sum (m := nullAugmented F P t) _
          fun i _ => (h2 i).const_mul _, ?_⟩
        filter_upwards [ae_all_iff.2 h3] with ω h4
        exact Finset.sum_congr rfl fun i _ => by rw [h4 i]
      obtain ⟨g, h2, h3⟩ := h1
      refine (hAb t).sub ⟨fun ω => g ω / 2, h2.div_const _, ?_⟩
      filter_upwards [h3] with ω h4
      rw [h4]
    · refine (hAb t).congr (ae_of_all _ fun ω => ?_)
      simp only [Al, W0, Ap, AA]; ring
  · have key : ∀ᵐ ω ∂P, ∃ ν : ℤ, (∀ t ∈ S ω, 0 < (X ω).cap t → n ω t = ν) ∧
        ∀ t, Abar q w b (Mf ω t) = Ap (X ω) w t (Y ω t) (ν * p) := by
      filter_upwards [hX, hs, hHk, hY] with ω ha h1 h2 h3
      obtain ⟨⟨c, hc, hcY⟩, h4⟩ := h3
      exact int_const ha hw hq h1.1 hp h1.2.2 h2
        (by rw [hcY]; exact hc.comp_continuous (cap_cont ha) fun t => ⟨t, rfl⟩) h4
    set ν : Ω → ℤ := fun ω => if h : ∃ ν : ℤ, (∀ t ∈ S ω, 0 < (X ω).cap t → n ω t = ν) ∧
        ∀ t, Abar q w b (Mf ω t) = Ap (X ω) w t (Y ω t) (ν * p) then h.choose else 0 with hν
    have key' : ∀ᵐ ω ∂P, (∀ t ∈ S ω, 0 < (X ω).cap t → n ω t = ν ω) ∧
        ∀ t, Abar q w b (Mf ω t) = Ap (X ω) w t (Y ω t) (ν ω * p) := by
      filter_upwards [key] with ω h
      simp only [hν, dif_pos h]; exact h.choose_spec
    refine ⟨Y, fun ω => ν ω * p, ?_, fun t => ?_, fun t => ?_, fun _ => ?_⟩
    · filter_upwards [hX, hs, hHk, hY, key'] with ω ha h1 h2 h3 h5
      obtain ⟨⟨c, hc, hcY⟩, h4⟩ := h3
      exact ⟨by rw [hcY]; exact hc.comp_continuous (cap_cont ha) fun t => ⟨t, rfl⟩, h4, ⟨ν ω, rfl, h5.1⟩,
        fun h => absurd h hp.ne', h5.2, h1.1, h1.2.2, h2⟩
    · refine ver_right hX hA (hY.mono fun ω h => h.1) ?_ hK t
      filter_upwards [hX, hs, hY] with ω ha h1 h3
      have h4 := (h1.2.2 0 h1.2.1).1
      rw [edge_flat ha (cap_zero ha), edge_flat ha (cap_zero ha)] at h4
      rw [h3.2 h1.2.1]; exact le_antisymm h4.2 h4.1
    · refine (hAb t).congr ?_
      filter_upwards [key'] with ω h; exact h.2 t
    · filter_upwards [hY] with ω h s t hst
      obtain ⟨⟨c, -, hcY⟩, -⟩ := h
      rw [hcY, Function.comp_apply, Function.comp_apply, hst]

include hA in
/-- **Fair expectations along the continuous driver**, for both forms of the hypothesis on the field. -/
theorem exists_core [IsProbabilityMeasure P] {μ : ℂ → ℝ} (hh : GFF P hf μ) (hm : IsMeanProcess P F X hf Mf)
    (hp : AllowedShifts P F X w S W n p)
    (hc : GreenBrackets P F X Mf ∨
      (p = 0 ∧ ExteriorCovariance P F X hf Mf ∧
        ∀ᵐ x ∂P, Function.Injective (X x).η ∧ (X x).driven (W x) ∧ S x = univ)) :
    ∃ G Wb e, Core P F X q w b G Wb e ∧ FlatW X G Wb ∧
      ∀ ω ∈ G, Rd (X ω) q w b p (Mf ω) (S ω) (W ω) (n ω) (Wb ω) (e ω) := by
  have hH := highCont_ae hX hw hs hc
  obtain ⟨Wb, e, h1, h2, h3, h4⟩ := exists_reading hX hA hw hq hs hm hp hH
  obtain ⟨G, hP, hG⟩ := pre_of hX hA hw (h1.mono fun ω h => h.c) (by
    filter_upwards [hX, h1] with ω ha h
    exact mem_all ha h.dense h.form h.c h.eq) h2 h3 h1
  have hHi : High P X q w b Wb e Mf := fun z => by
    filter_upwards [hX, h1, hH z] with ω ha h h5 t M hM0 hM hz
    exact high_formula ha hw h.dense h.form h.c h.eq h.hs h5 hM0 hM hz
  have hC : Core P F X q w b G Wb e := by
    rcases hc with hg | ⟨-, hc, -⟩
    · exact core_of_green hP hw hq hHi hg
    · exact core_of_cov hh hP hw hq hm hc hHi
  have hfl : ∀ᵐ ω ∂P, ∀ s t, (X ω).cap s = (X ω).cap t → Wb ω s = Wb ω t := by
    by_cases hp0 : p = 0
    · filter_upwards [hC.ae, flatA hC hw hq] with ω hω h s t hst
      have h5 := h s t hst
      obtain ⟨ν, h6, -⟩ := (hG ω hω).shift
      rw [hp0, mul_zero] at h6
      have h7 : ∀ i, VV (X ω) w s i = VV (X ω) w t i := fun i => by
        obtain ⟨c, -, hc⟩ := (((n29_3 _ (hC.val ω hω)).2.2.2.2.2.1 (sd w i)).2.2.2 _ (sign_xx hw i)).2.1
        unfold VV; rw [hc, Function.comp_apply, Function.comp_apply, hst]
      simp only [Al, Ap, AA, h6, h7] at h5
      linarith
    · exact h4 hp0
  obtain ⟨G', hs', hC', hG'⟩ := hC.refine hw hfl
  exact ⟨G', Wb, e, hC', hG', fun ω hω => hG ω (hs' hω)⟩

end

end IGBlueprint.Lib.N29_4Fin
