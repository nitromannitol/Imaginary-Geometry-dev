import IGBlueprint.Lib.N62_7FinLft
import InteractingSLE.Spec.Sec7.Aux57Square

/-!
# Node 62.7: the clock of a bank

`bank_clock`: along the bank from the seam to a corner the slit chart runs through a final part of the stem, with a
nondecreasing continuous clock. `seed_only`: the slit chart takes the value of the seed only at the seam.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N62_7Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N59_2Fin

variable {A : Curve} {z : ℂ} {x : ℝ} {e : Side → ℝ} {p : ℝ} {T : ℝ → ℂ}

/-- The stem is constant on no interval. -/
theorem LogLift.nonconst (hT : LogLift z A T) {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b ≤ 1) :
    ∃ s ∈ Icc a b, A.run s ≠ A.run a := by
  by_contra hn
  push Not at hn
  have hsub : Icc a b ⊆ Ioc 0 1 := fun s hs => ⟨ha.trans_le hs.1, hs.2.trans hb⟩
  have ha' : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have hb' : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  obtain ⟨n, h⟩ := InteractingSLE.Sec7.exists_int_eqOn_of_exp_eq (isPreconnected_Icc (a := a) (b := b))
    (f₁ := T) (f₂ := fun _ => T a) (hT.cont.mono hsub) continuousOn_const fun s hs => by
      rw [hT.exp s (hsub hs), hT.exp a (hsub ha'), hn s hs]
  have h1 := h a ha'
  have h2 := h b hb'
  exact hab.ne' (hT.inj (hsub hb') (hsub ha') (h2.trans h1.symm))

/-- The clock of a bank. -/
structure BankClock (A : Curve) (p q τ : ℝ) (σ : ℝ → ℝ) : Prop where
  tau : τ ∈ Ico (0:ℝ) 1
  part : A.part τ 1 = (linePiece p q).map A.hydroChart
  mono : MonotoneOn σ (Icc 0 1)
  maps : MapsTo σ (Icc 0 1) (Icc τ 1)
  cont : ContinuousOn σ (Icc 0 1)
  surj : SurjOn σ (Icc 0 1) (Icc τ 1)
  zero : σ 0 = τ
  one : σ 1 = 1
  run : ∀ θ ∈ Icc (0:ℝ) 1, A.hydroChart (realPt (p + θ * (q - p))) = A.run (σ θ)

theorem Slit.corner_ne (S : Slit A z x e p) (s : Side) : e s ≠ p := by
  cases s
  · exact S.mid.1.ne
  · exact S.mid.2.ne'

theorem Slit.seam_ne (S : Slit A z x e p) : A.hydroChart (realPt p) ≠ realPt x := fun h => by
  rcases (S.corner p).1 h with h | h
  · exact S.corner_ne .left h.symm
  · exact S.corner_ne .right h.symm

theorem bank_clock (S : Slit A z x e p) (hT : LogLift z A T) (s : Side) : ∃ τ σ, BankClock A p (e s) τ σ := by
  obtain ⟨τ, hτ, hpart⟩ := S.bank s
  set f₁ : ℝ → Sph := fun θ => A.hydroChart (realPt (p + θ * (e s - p))) with hf₁
  set f₂ : ℝ → Sph := fun r => A.run (τ + (1 - τ) * r) with hf₂
  have hl : ContinuousOn (fun θ : ℝ => realPt (p + θ * (e s - p))) (Icc 0 1) :=
    (N43_3Fin.continuous_realPt.comp (by fun_prop)).continuousOn
  have hc₁ : ContinuousOn f₁ (Icc 0 1) := S.contF.comp hl fun θ _ => Slit.realPt_closure _
  have hc₂ : ContinuousOn f₂ (Icc 0 1) := ((continuous_run A).comp (by fun_prop)).continuousOn
  have hb : (linePiece p (e s)).map A.hydroChart = Curve.ofFun f₁ := map_ofFun hl hc₁
  have he : Curve.ofFun f₂ = Curve.ofFun f₁ := by rw [← hb, ← hpart]; rfl
  obtain ⟨φ₁, h₁⟩ := exists_clocked hc₁
  obtain ⟨φ₂, h₂⟩ := exists_clocked hc₂
  have h0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hτ1 : τ < 1 := by
    refine lt_of_le_of_ne hτ.2 fun h => S.seam_ne ?_
    have h3 : f₁ 0 ∈ (Curve.ofFun f₂).trace := by rw [he, h₁.trace]; exact ⟨0, h0, rfl⟩
    rw [h₂.trace] at h3
    obtain ⟨r, -, hr⟩ := h3
    have h4 : f₁ 0 = A.hydroChart (realPt p) := by simp [hf₁]
    rw [← h4, ← hr]
    show A.run (τ + (1 - τ) * r) = _
    rw [h, sub_self, zero_mul, add_zero, S.run_one]
  have hd : 0 < 1 - τ := by linarith
  have hs₂ : StrictMonoOn φ₂ (Icc 0 1) := h₂.strict fun a b ha hab hb => by
    by_cases h3 : f₂ ((a+b)/2) = f₂ a
    · have g1 : τ + (1 - τ) * ((a+b)/2) < τ + (1 - τ) * b := by nlinarith
      have g0 : 0 < τ + (1 - τ) * ((a+b)/2) := add_pos_of_nonneg_of_pos hτ.1 (mul_pos hd (by linarith))
      obtain ⟨u, hu, hu'⟩ := hT.nonconst g0 g1 (by nlinarith)
      refine ⟨(u - τ)/(1 - τ), ⟨?_, ?_⟩, ?_⟩
      · rw [le_div_iff₀ hd]; nlinarith [hu.1]
      · rw [div_le_iff₀ hd]; nlinarith [hu.2]
      · rw [← h3]
        show A.run (τ + (1 - τ) * ((u - τ)/(1 - τ))) ≠ _
        rw [mul_div_cancel₀ _ hd.ne', add_sub_cancel]
        exact hu'
    · exact ⟨(a+b)/2, ⟨by linarith, by linarith⟩, h3⟩
  -- the inverse of the second clock
  set ψ := Function.invFunOn φ₂ (Icc 0 1)
  have hψ : ∀ u ∈ Icc (0:ℝ) 1, ψ u ∈ Icc (0:ℝ) 1 ∧ φ₂ (ψ u) = u := fun u hu =>
    ⟨Function.invFunOn_mem (h₂.surj hu), Function.invFunOn_eq (h₂.surj hu)⟩
  have hψl : ∀ r ∈ Icc (0:ℝ) 1, ψ (φ₂ r) = r := fun r hr => hs₂.injOn.leftInvOn_invFunOn hr
  have hk : Clk fun θ => ψ (φ₁ θ) := by
    refine ⟨fun a ha b hb hab => ?_, fun a ha => (hψ _ (h₁.maps ha)).1, fun r hr => ?_⟩
    · by_contra hn
      have h3 := hs₂ (hψ _ (h₁.maps hb)).1 (hψ _ (h₁.maps ha)).1 (not_le.1 hn)
      rw [(hψ _ (h₁.maps hb)).2, (hψ _ (h₁.maps ha)).2] at h3
      exact absurd (h₁.mono ha hb hab) (not_le.2 h3)
    · obtain ⟨θ, hθ, hθ'⟩ := h₁.surj (h₂.maps hr)
      exact ⟨θ, hθ, by show ψ (φ₁ θ) = r; rw [hθ', hψl r hr]⟩
  have ha : ∀ r ∈ Icc (0:ℝ) 1, τ + (1 - τ) * r ∈ Icc τ 1 := fun r hr => ⟨by nlinarith [hr.1], by nlinarith [hr.2]⟩
  refine ⟨τ, fun θ => τ + (1 - τ) * ψ (φ₁ θ), ⟨hτ.1, hτ1⟩, hpart, ?_, fun θ hθ => ha _ (hk.maps hθ), ?_, ?_, ?_, ?_, ?_⟩
  · intro a h3 b h4 hab
    have := hk.mono h3 h4 hab
    show τ + (1 - τ) * ψ (φ₁ a) ≤ τ + (1 - τ) * ψ (φ₁ b)
    have h5 : ψ (φ₁ a) ≤ ψ (φ₁ b) := this
    nlinarith
  · exact continuousOn_const.add (continuousOn_const.mul hk.cont)
  · intro u hu
    obtain ⟨θ, hθ, hθ'⟩ := hk.surj (show (u - τ)/(1 - τ) ∈ Icc (0:ℝ) 1 from
      ⟨div_nonneg (by linarith [hu.1]) hd.le, (div_le_one hd).2 (by linarith [hu.2])⟩)
    refine ⟨θ, hθ, ?_⟩
    have h5 : ψ (φ₁ θ) = (u - τ)/(1 - τ) := hθ'
    show τ + (1 - τ) * ψ (φ₁ θ) = u
    rw [h5, mul_div_cancel₀ _ hd.ne', add_sub_cancel]
  · have h5 : ψ (φ₁ 0) = 0 := hk.zero
    show τ + (1 - τ) * ψ (φ₁ 0) = τ
    rw [h5]; ring
  · have h5 : ψ (φ₁ 1) = 1 := hk.one
    show τ + (1 - τ) * ψ (φ₁ 1) = 1
    rw [h5]; ring
  · intro θ hθ
    have h5 := h₂.run _ (hψ _ (h₁.maps hθ)).1
    rw [(hψ _ (h₁.maps hθ)).2, he, h₁.run θ hθ] at h5
    exact h5

/-- The points of an open bank. -/
theorem Slit.line_mem (S : Slit A z x e p) (s : Side) {θ : ℝ} (hθ : θ ∈ Ioo (0:ℝ) 1) : p + θ * (e s - p) ∈ uIoo p (e s) := by
  have h := S.mid
  cases s
  · rw [uIoo_of_gt h.1]
    have := h.1
    constructor <;> nlinarith [hθ.1, hθ.2]
  · rw [uIoo_of_lt h.2]
    have := h.2
    constructor <;> nlinarith [hθ.1, hθ.2]

/-- **On an open bank the clock is strictly increasing.** -/
theorem BankClock.eq_of (S : Slit A z x e p) {s : Side} {τ : ℝ} {σ : ℝ → ℝ} (h : BankClock A p (e s) τ σ) {θ θ' : ℝ}
    (hθ : θ ∈ Ioo (0:ℝ) 1) (hθ' : θ' ∈ Ioo (0:ℝ) 1) (he : A.run (σ θ) = A.run (σ θ')) : θ = θ' := by
  rw [← h.run θ ⟨hθ.1.le, hθ.2.le⟩, ← h.run θ' ⟨hθ'.1.le, hθ'.2.le⟩] at he
  have h1 := N43_3Fin.realPt_injective (S.inj s ⟨_, S.line_mem s hθ, rfl⟩ ⟨_, S.line_mem s hθ', rfl⟩ he)
  exact mul_right_cancel₀ (sub_ne_zero.2 (S.corner_ne s)) (add_left_cancel h1)

theorem BankClock.pos (S : Slit A z x e p) {s : Side} {τ : ℝ} {σ : ℝ → ℝ} (h : BankClock A p (e s) τ σ) {θ : ℝ}
    (hθ : θ ∈ Ioc (0:ℝ) 1) : σ θ ∈ Ioc (0:ℝ) 1 := by
  have h0 := h.maps ⟨hθ.1.le, hθ.2⟩
  refine ⟨lt_of_le_of_ne (h.tau.1.trans h0.1) fun h1 => ?_, h0.2⟩
  have h2 : ∀ θ' ∈ Ioo (0:ℝ) θ, σ θ' = 0 := fun θ' hθ' => by
    have h3 := h.mono ⟨hθ'.1.le, hθ'.2.le.trans hθ.2⟩ ⟨hθ.1.le, hθ.2⟩ hθ'.2.le
    have h4 := h.maps ⟨hθ'.1.le, hθ'.2.le.trans hθ.2⟩
    exact le_antisymm (h3.trans h1.symm.le) (h.tau.1.trans h4.1)
  have g1 : θ/2 ∈ Ioo (0:ℝ) θ := ⟨by linarith [hθ.1], by linarith [hθ.1]⟩
  have g2 : θ/3 ∈ Ioo (0:ℝ) θ := ⟨by linarith [hθ.1], by linarith [hθ.1]⟩
  have h5 := h.eq_of S ⟨g1.1, g1.2.trans_le hθ.2⟩ ⟨g2.1, g2.2.trans_le hθ.2⟩ (by rw [h2 _ g1, h2 _ g2])
  linarith [hθ.1]

theorem mem_line {a b v : ℝ} (hv : v ∈ uIcc a b) : ∃ θ ∈ Icc (0:ℝ) 1, v = a + θ * (b - a) := by
  rw [← segment_eq_uIcc, segment_eq_image'] at hv
  obtain ⟨θ, hθ, rfl⟩ := hv
  exact ⟨θ, hθ, by simp⟩

/-- **The slit chart takes the value of the seed only at the seam.** -/
theorem seed_only (S : Slit A z x e p) (hT : LogLift z A T) {q : Sph} (hq : q ∈ closure half) (h : A.hydroChart q = pt z) :
    q = realPt p := by
  induction q using OnePoint.rec with
  | infty => exact absurd (S.f_pole.symm.trans h).symm (OnePoint.coe_ne_infty _)
  | coe v =>
    have hv := closure_half_im hq
    have h1 : pt (hf A v) = pt z := (S.f_pt hv).symm.trans h
    have h2 := pt_inj h1
    have hzt : z ∈ A.finiteTrace := ⟨0, ⟨le_rfl, zero_le_one⟩, S.start⟩
    rcases hv.eq_or_lt with h3 | h3
    · have e1 : v = ((v.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [← h3])
      show pt v = realPt p
      rw [e1] at h2 ⊢
      by_cases hin : v.re ∈ Icc (e .left) (e .right)
      · obtain ⟨s, hs⟩ := S.mem_inner hin
        obtain ⟨θ, hθ, hθ'⟩ := mem_line hs
        obtain ⟨τ, σ, hσ⟩ := bank_clock S hT s
        rcases hθ.1.eq_or_lt with h4 | h4
        · rw [hθ', ← h4, zero_mul, add_zero]; rfl
        · exfalso
          refine hT.run_ne (hσ.pos S ⟨h4, hθ.2⟩) ?_
          rw [← hσ.run θ hθ, ← hθ', S.f_real, h2]
      · exfalso
        have h4 := (S.out_real hin).2
        rw [h2] at h4
        have h5 : (0:ℝ) < z.im := S.seed
        rw [h4] at h5; simp at h5
    · exfalso
      have h4 := S.ext_sub_H (S.bij.mapsTo (show v ∈ H from h3))
      rw [h2] at h4
      exact h4.2 hzt

end IGBlueprint.Lib.N62_7Fin
