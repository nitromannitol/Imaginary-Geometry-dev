import IGBlueprint.Lib.N62_8FinDetHgt
import IGBlueprint.Lib.N27_4FinGate

/-!
# Node 65.3: the height gap at a corner

`corner_signed`: a passage `C` comes to the wall `A`, and one chart `Ψ` of a half disc is straight along both: on one side of `0` it runs along `A`
after the contact, on the other side along `C` before the contact, with one constant `κ` between the secants and the lift of the chart. Then the
height gap is the difference of the offsets: `C` and `A` go on together.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Real

namespace IGBlueprint.Lib.N65_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N27_3Fin (pairLift_mono pairLift_comp argOf_diff)
open IGBlueprint.Lib.N62_8Fin

theorem half_neg {σ : Side} {w : ℂ} (h0 : w ≠ 0) (h : 0 ≤ σ.opp.sign * w.im) :
    Flattening.halfArg σ (-w) = Flattening.halfArg σ.opp w + σ.opp.select π (-π) := by
  cases σ
  · have h' : 0 ≤ w.im := by simpa [Side.opp, Side.sign] using h
    show -(star (-w)).arg = w.arg + -π
    rw [arg_star_neg h0 h']; ring
  · have h' : 0 ≤ (star w).im := by
      have : 0 ≤ -1 * w.im := h
      show 0 ≤ (starRingEnd ℂ w).im
      rw [Complex.conj_im]; linarith
    have h1 := arg_star_neg (star_ne_zero.2 h0) h'
    have e : star (-star w) = -w := by rw [star_neg, star_star]
    rw [e] at h1
    show (-w).arg = -(star w).arg + π
    rw [h1]; ring

variable {k κ r : ℝ} {σ : Side} {A C : Passage} {s' t' : ℝ} {Ψ : ℂ → ℂ} {L : ℂ → ℂ → ℝ}

theorem side_arg (σ : Side) {x : ℝ} (hx : 0 < x) : ((σ.sign * x : ℝ) : ℂ).arg = σ.select π 0 := by
  cases σ
  · show ((-1 * x : ℝ) : ℂ).arg = π
    exact Complex.arg_ofReal_of_neg (by linarith)
  · show ((1 * x : ℝ) : ℂ).arg = 0
    exact Complex.arg_ofReal_of_nonneg (by linarith)

theorem side_mem (σ : Side) {x r : ℝ} (hx : x ∈ Ioo 0 r) : ((σ.sign * x : ℝ) : ℂ) ∈ base r ∧ ((σ.sign * x : ℝ) : ℂ) ≠ 0 := by
  have h0 : 0 < r := hx.1.trans hx.2
  cases σ <;> simp only [Side.sign] <;> refine ⟨real_mem_base ⟨by linarith [hx.1, hx.2], by linarith [hx.1, hx.2]⟩, ?_⟩ <;>
    exact Complex.ofReal_ne_zero.2 (by linarith [hx.1])

/-- **The height gap at a corner.** -/
theorem corner_signed (hr : 0 < r) (hc : ContinuousOn Ψ (base r)) (hL : PairLift (base r) Ψ L)
    (hA : A.localArc s') (hC : C.localArc t') (hpos : A.pos s' = C.pos t') (h0 : Ψ 0 = A.pos s')
    (hAr : ∀ ε > 0, ∀ᶠ u in 𝓝[>] s', ∃ x ∈ Ioo 0 ε, A.pos u = Ψ ((σ.opp.sign * x : ℝ) : ℂ) ∧ A.arg s' u = L 0 ((σ.opp.sign * x : ℝ) : ℂ) + κ)
    (hCr : ∀ ε > 0, ∀ᶠ u in 𝓝[<] t', ∃ x ∈ Ioo 0 ε, C.pos u = Ψ ((σ.sign * x : ℝ) : ℂ) ∧ C.arg u t' = L 0 ((σ.sign * x : ℝ) : ℂ) + κ)
    (hsd : ∀ f : Flattening, f.straight A s' → ∃ ρ ∈ Ioc 0 r, ∀ z ∈ base ρ, 0 ≤ σ.opp.sign * (f.F (Ψ z)).im)
    (hsu : ∀ f : Flattening, f.straight A s' → ∃ ρ ∈ Ioc 0 r, ∀ x ∈ Ioo 0 ρ, 0 < σ.opp.sign * (f.F (Ψ ((σ.sign * x : ℝ) : ℂ))).im) :
    A.signed C k s' t' σ (C.offset - A.offset) := by
  obtain ⟨f, hf⟩ := N27_3Fin.exists_straight hA
  obtain ⟨f1, f2, N, hN, f3, f4⟩ := id hf
  obtain ⟨ρ₁, hρ₁, s1⟩ := hsd f hf
  obtain ⟨ρ₂, hρ₂, s2⟩ := hsu f hf
  have hho : ∀ (P : Passage) (u : ℝ) (z : ℂ), P.pos u = Ψ z → f.height σ P u = σ.opp.sign * (f.F (Ψ z)).im := fun P u z e => by
    unfold Flattening.height; rw [e]; cases σ <;> simp [Side.opp, Side.sign]
  have h0b : (0 : ℂ) ∈ base r := by simpa using real_mem_base (r := r) (x := 0) ⟨by linarith, hr⟩
  -- the lift of the argument in the half disc
  let U : Set ℂ := {z | z ∈ base ρ₁ ∧ z ≠ 0}
  let G : ℂ → ℂ := fun z => f.F (Ψ z)
  let B : ℂ → ℝ := fun z => L 0 z + f.L (Ψ 0) (Ψ z) + z.arg
  have hsub : ∀ z ∈ U, z ∈ base r := fun z hz => base_mono hρ₁.2 hz.1
  have hP := pairLift_comp hL hc f1 (mapsTo_univ _ _)
  have hG0 : f.F (Ψ 0) = 0 := by rw [h0]; exact f2
  have hBl : ∀ z ∈ U, ArgOf (B z) (G z) := fun z hz => by
    have h1 := (hP.2 0 h0b z (hsub z hz) hz.2.symm).1
    have h2 := N27_3Fin.argOf_mul h1 (N27_1Fin.argOf_arg hz.2)
    have e : (((f.F : ℂ → ℂ) ∘ Ψ) z - ((f.F : ℂ → ℂ) ∘ Ψ) 0) / (z - 0) * z = G z := by
      simp only [Function.comp, hG0, sub_zero]; exact div_mul_cancel₀ _ hz.2
    rw [e] at h2; exact h2
  have hBc : ContinuousOn B U := by
    have h1 : ContinuousOn (fun z : ℂ => ((0 : ℂ), z)) U := by fun_prop
    have h2 := hP.1.comp h1 fun z hz => ⟨h0b, hsub z hz, hz.2.symm⟩
    exact ContinuousOn.add h2 (N27_5Fin.arg_contOn.mono fun z hz => ⟨hz.1.1, hz.2⟩)
  have hconst := fun {u v : ℂ} (hu : u ∈ U) (hv : v ∈ U) =>
    N27_4Fin.half_const (e := σ.opp) (base_punctured ρ₁) hBc hBl (fun z hz => s1 z hz.1) hu hv
  obtain ⟨d, hd, hdI, -, -, hsec⟩ := id hA
  -- the wall
  have hwall : ∀ u x, x ∈ Ioo 0 ρ₁ → A.pos u = Ψ ((σ.opp.sign * x : ℝ) : ℂ) → A.arg s' u = L 0 ((σ.opp.sign * x : ℝ) : ℂ) + κ → u ∈ N →
      u ∈ Ioo s' (s' + d) →
      f.angle A s' u = B ((σ.opp.sign * x : ℝ) : ℂ) - Flattening.halfArg σ.opp (G ((σ.opp.sign * x : ℝ) : ℂ)) - σ.opp.select π 0 + κ ∧
        ∃ m : ℤ, f.angle A s' u = fullTurn * m := fun u x hx e1 e2 hu hsu' => by
    have hre : 0 < (f.F (A.pos u)).re := by
      have := f3 (mem_of_mem_nhds hN) hu hsu'.1
      simp only [f2] at this; simpa using this
    have him := f4 u hu
    have e3 : f.F (A.pos u) = (((f.F (A.pos u)).re : ℝ) : ℂ) := Complex.ext rfl (by simpa using him)
    have hG : G ((σ.opp.sign * x : ℝ) : ℂ) = (((f.F (A.pos u)).re : ℝ) : ℂ) := by rw [← e3, e1]
    have hne : A.pos s' ≠ A.pos u := fun e => by rw [← e, f2] at hre; simp at hre
    have h5 : Flattening.halfArg σ.opp (G ((σ.opp.sign * x : ℝ) : ℂ)) = 0 := by
      rw [hG]
      have a1 : (((f.F (A.pos u)).re : ℝ) : ℂ).arg = 0 := Complex.arg_ofReal_of_nonneg hre.le
      have a2 : star (((f.F (A.pos u)).re : ℝ) : ℂ) = (((f.F (A.pos u)).re : ℝ) : ℂ) := Complex.conj_ofReal _
      cases σ <;> simp only [Flattening.halfArg, Side.opp, sel_left, sel_right, a2, a1, neg_zero]
    refine ⟨?_, ?_⟩
    · show A.arg s' u + f.L (A.pos s') (A.pos u) = _
      rw [h5, e2, ← h0, e1]
      simp only [B]
      rw [side_arg σ.opp hx.1]; ring
    · have h6 : ArgOf (f.angle A s' u) (f.F (A.pos u)) := by
        have h9 := (f1.2 _ (mem_univ (A.pos s')) _ (mem_univ (A.pos u)) hne).1
        have h10 : ArgOf (A.arg s' u) (A.pos u - A.pos s') :=
          hsec.2 (s', u) ⟨⟨by linarith, by linarith⟩, ⟨by linarith [hsu'.1], hsu'.2.le⟩, hsu'.1⟩
        have h12 := N27_3Fin.argOf_mul h9 h10
        rwa [div_mul_cancel₀ _ (sub_ne_zero.2 hne.symm), f2, sub_zero, add_comm] at h12
      have h7 : ArgOf 0 (f.F (A.pos u)) := by
        have := N27_1Fin.argOf_arg (w := f.F (A.pos u)) (fun e => by rw [e] at hre; simp at hre)
        rwa [e3, Complex.arg_ofReal_of_nonneg hre.le, ← e3] at this
      obtain ⟨j, hj⟩ := argOf_diff h6 h7
      exact ⟨j, by linarith⟩
  have hNs : N ∩ Ioo s' (s' + d) ∈ 𝓝[>] s' := inter_mem (mem_nhdsWithin_of_mem_nhds hN) (Ioo_mem_nhdsGT (by linarith))
  obtain ⟨u₀, ⟨x₀, hx₀, a1, a2⟩, a3, a4⟩ := ((hAr ρ₁ hρ₁.1).and hNs).exists
  obtain ⟨b1, m, b2⟩ := hwall u₀ x₀ hx₀ a1 a2 a3 a4
  have hx₀' := side_mem σ.opp hx₀
  refine ⟨⟨hA, hC, hpos⟩, f, hf, ⟨?_, ?_⟩, m, m, ⟨?_, ?_⟩, by simp⟩
  · filter_upwards [hCr ρ₁ hρ₁.1] with u ⟨x, hx, e, _⟩
    rw [hho C u _ e]; exact s1 _ (side_mem σ hx).1
  · refine Eventually.frequently ?_
    filter_upwards [hCr ρ₂ hρ₂.1] with u ⟨x, hx, e, _⟩
    rw [hho C u _ e]; exact s2 x hx
  · filter_upwards [hAr ρ₁ hρ₁.1, hNs] with u ⟨x, hx, e1, e2⟩ hu
    have h1 := (hwall u x hx e1 e2 hu.1 hu.2).1
    have hx' := side_mem σ.opp hx
    rw [← b2, h1, b1, hconst ⟨hx'.1, hx'.2⟩ ⟨hx₀'.1, hx₀'.2⟩]
  · filter_upwards [hCr ρ₁ hρ₁.1] with u ⟨x, hx, e1, e2⟩
    have hx' := side_mem σ hx
    have hU : ((σ.sign * x : ℝ) : ℂ) ∈ U := ⟨hx'.1, hx'.2⟩
    have hw0 : G ((σ.sign * x : ℝ) : ℂ) ≠ 0 := (hBl _ hU).1
    have hne : A.pos s' ≠ C.pos u := fun e => hw0 (by show f.F (Ψ _) = 0; rw [← e1, ← e, f2])
    have h1 : f.L (C.pos u) (C.pos t') = f.L (Ψ 0) (Ψ ((σ.sign * x : ℝ) : ℂ)) := by
      rw [← hpos, ← e1, h0]; exact ((f1.2 _ (mem_univ _) _ (mem_univ _) hne).2).symm
    show C.arg u t' + f.L (C.pos u) (C.pos t') = _
    rw [e1, half_neg hw0 (s1 _ hx'.1), ← b2, b1, ← hconst hU ⟨hx₀'.1, hx₀'.2⟩, e2, ← e1, h1]
    simp only [B]
    rw [side_arg σ hx.1]
    cases σ <;> simp only [Side.opp, sel_left, sel_right] <;> ring

end IGBlueprint.Lib.N65_3Fin
