import IGBlueprint.Lib.N69_2FinPsi

/-!
# Node 69.2: the lifted chart is injective

`clk_inj`: the clock of a bank is injective. `off_bank`: the slit chart meets the stem only on the banks. `psi_inj`: the lifted chart is injective on the closed
half-plane: the two banks are lifted to different sheets, so they meet only at the seam.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N69_2Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N62_7Fin IGBlueprint.Lib.N59_2Fin

variable {A : Curve} {z : ℂ} {x : ℝ} {e : Side → ℝ} {p : ℝ} {T : ℝ → ℂ} {Λ : ℂ → ℂ} {τ : Side → ℝ} {σ : Side → ℝ → ℝ} {N : ℤ}

/-- **The clock of a bank is injective.** -/
theorem clk_inj (S : Slit A z x e p) {s : Side} {t : ℝ} {ρ : ℝ → ℝ} (h : BankClock A p (e s) t ρ) : StrictMonoOn ρ (Icc 0 1) := by
  intro θ hθ θ' hθ' hlt
  refine lt_of_le_of_ne (h.mono hθ hθ' hlt.le) fun he => ?_
  have hc : ∀ r ∈ Icc θ θ', ρ r = ρ θ := fun r hr => by
    have hr' : r ∈ Icc (0:ℝ) 1 := ⟨hθ.1.trans hr.1, hr.2.trans hθ'.2⟩
    exact le_antisymm (he ▸ h.mono hr' hθ' hr.2) (h.mono hθ hr' hr.1)
  have h1 : (2*θ+θ')/3 ∈ Ioo θ θ' := ⟨by linarith, by linarith⟩
  have h2 : (θ+2*θ')/3 ∈ Ioo θ θ' := ⟨by linarith, by linarith⟩
  have h3 := h.eq_of S (θ := (2*θ+θ')/3) (θ' := (θ+2*θ')/3) ⟨hθ.1.trans_lt h1.1, h1.2.trans_le hθ'.2⟩
    ⟨hθ.1.trans_lt h2.1, h2.2.trans_le hθ'.2⟩ (by rw [hc _ (Ioo_subset_Icc_self h1), hc _ (Ioo_subset_Icc_self h2)])
  linarith

/-- The point of a bank. -/
def bk (p : ℝ) (e : Side → ℝ) (s : Side) (θ : ℝ) : ℝ := p + θ * (e s - p)

theorem exists_bk (S : Slit A z x e p) {s : Side} {v : ℝ} (hv : v ∈ uIcc p (e s)) : ∃ θ ∈ Icc (0:ℝ) 1, v = bk p e s θ := by
  have h0 := sub_ne_zero.2 (S.corner_ne s)
  refine ⟨(v - p)/(e s - p), ?_, by unfold bk; rw [div_mul_cancel₀ _ h0]; ring⟩
  cases s
  · rw [uIcc_of_ge S.mid.1.le] at hv
    have h1 : e .left - p < 0 := sub_neg.2 S.mid.1
    exact ⟨div_nonneg_of_nonpos (by linarith [hv.2]) h1.le, (div_le_one_of_neg h1).2 (by linarith [hv.1])⟩
  · rw [uIcc_of_le S.mid.2.le] at hv
    have h1 : 0 < e .right - p := sub_pos.2 S.mid.2
    exact ⟨div_nonneg (by linarith [hv.1]) h1.le, (div_le_one h1).2 (by linarith [hv.2])⟩

/-- **The slit chart meets the stem only on the banks.** -/
theorem off_bank (S : Slit A z x e p) {q : Sph} (hq : q ∈ closure half) (h : A.hydroChart q ∈ A.trace) :
    ∃ s, ∃ θ ∈ Icc (0:ℝ) 1, q = realPt (bk p e s θ) := by
  induction q using OnePoint.rec with
  | infty => exact absurd (S.trace_sub h).2 (not_not.2 S.f_pole)
  | coe v =>
    have hv : 0 ≤ v.im := closure_half_im hq
    rcases hv.eq_or_lt with h0 | h0
    · have h1 : (v : Sph) = realPt v.re := by
        show pt v = pt _
        congr 1; exact Complex.ext rfl h0.symm
      rw [h1] at h ⊢
      by_cases h2 : v.re ∈ Icc (e .left) (e .right)
      · obtain ⟨s, h3⟩ := S.mem_inner h2
        obtain ⟨θ, hθ, h4⟩ := exists_bk S h3
        exact ⟨s, θ, hθ, by rw [h4]⟩
      · obtain ⟨y, hy, h3⟩ := (geomStep A z x e p S).2.1 _ h2
        rw [h3] at h
        obtain ⟨r, hr, h4⟩ := h
        exact absurd (S.run_real hr h4).2 hy
    · have h1 := S.ext_sub_H (S.bij.mapsTo h0)
      have h2 : A.hydroChart (pt v) = pt (hf A v) := S.f_pt hv
      exact absurd (show pt (hf A v) ∈ A.trace from h2 ▸ h) h1.2

theorem off_geom (S : Slit A z x e p) {q : Sph} (hq : q ∈ closure half) (h : A.hydroChart q ∉ A.trace) :
    q ∈ closure half \ realPt '' dropped p (e .left) (e .left) := by
  refine ⟨hq, ?_⟩
  rintro ⟨v, hv, rfl⟩
  refine h (S.bank_mem .left ?_)
  rcases hv with hv | hv
  · exact hv.1
  · rw [mem_singleton_iff.1 hv]; exact right_mem_uIcc

namespace Shs

variable (h : Shs A z x e p T Λ τ σ N)
include h

/-- The two lifted banks meet only at the seam. -/
theorem bank_meet {θ θ' : ℝ} (hθ : θ ∈ Icc (0:ℝ) 1) (hθ' : θ' ∈ Icc (0:ℝ) 1)
    (he : lm T 1 (σ .left θ) = lm T 0 (σ .right θ')) : θ = 0 ∧ θ' = 0 := by
  have S := h.slit
  have hl := (h.clk .left).maps hθ
  have hr := (h.clk .right).maps hθ'
  have hl0 : σ .left θ ∈ Icc (0:ℝ) 1 := ⟨(h.clk _).tau.1.trans hl.1, hl.2⟩
  have hr0 : σ .right θ' ∈ Icc (0:ℝ) 1 := ⟨(h.clk _).tau.1.trans hr.1, hr.2⟩
  have tl : τ .left ∈ Icc (0:ℝ) 1 := ⟨(h.clk _).tau.1, (h.clk _).tau.2.le⟩
  have tr : τ .right ∈ Icc (0:ℝ) 1 := ⟨(h.clk _).tau.1, (h.clk _).tau.2.le⟩
  have z0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hA : A.run (σ .left θ) = A.run (σ .right θ') := by
    rw [← lm_cover S h.log 1 hl0, ← lm_cover S h.log 0 hr0, he]
  have key : σ .left θ = τ .left ∧ σ .right θ' = τ .right := by
    rcases lt_trichotomy (σ .left θ) (σ .right θ') with h1 | h1 | h1
    · have h2 := bank_two S (h.clk .left) hl ⟨hl.1.trans h1.le, hr.2⟩ h1 hA
      rw [h2, h.seam_eq] at he
      exact ⟨h2, (lm_inj h.log 0 tr hr0 he).symm⟩
    · rcases hl0.1.eq_or_lt with h0 | h0
      · exact ⟨le_antisymm (h0 ▸ tl.1) hl.1, le_antisymm (h1 ▸ h0 ▸ tr.1) hr.1⟩
      · exfalso
        rw [← h1, lm_pos _ h0, lm_pos _ h0] at he
        exact one_ne_zero (two_pi_I_inj rfl (up_inj he))
    · have h2 := bank_two S (h.clk .right) hr ⟨hr.1.trans h1.le, hl.2⟩ h1 hA.symm
      rw [h2, ← h.seam_eq] at he
      exact ⟨lm_inj h.log 1 hl0 tl he, h2⟩
  exact ⟨(clk_inj S (h.clk .left)).injOn hθ z0 (by rw [key.1, (h.clk _).zero]),
    (clk_inj S (h.clk .right)).injOn hθ' z0 (by rw [key.2, (h.clk _).zero])⟩

/-- **The lifted chart is injective.** -/
theorem psi_inj : InjOn (psi T Λ τ p) (closure half) := by
  have S := h.slit
  intro q hq q' hq' he
  have hA : A.hydroChart q = A.hydroChart q' := by rw [← h.psi_cover hq, ← h.psi_cover hq', he]
  by_cases ht : A.hydroChart q ∈ A.trace
  · obtain ⟨s, θ, hθ, rfl⟩ := off_bank S hq ht
    obtain ⟨s', θ', hθ', rfl⟩ := off_bank S hq' (hA ▸ ht)
    unfold bk at he ⊢
    rw [h.psi_bank s hθ, h.psi_bank s' hθ'] at he
    have m0 : ∀ s, ∀ θ ∈ Icc (0:ℝ) 1, σ s θ ∈ Icc (0:ℝ) 1 := fun s θ hθ =>
      ⟨(h.clk s).tau.1.trans ((h.clk s).maps hθ).1, ((h.clk s).maps hθ).2⟩
    by_cases hs : s = s'
    · subst hs
      rw [(clk_inj S (h.clk s)).injOn hθ hθ' (lm_inj h.log _ (m0 s _ hθ) (m0 s _ hθ') he)]
    · cases s <;> cases s'
      · exact absurd rfl hs
      · obtain ⟨h1, h2⟩ := h.bank_meet hθ hθ' he
        rw [h1, h2, zero_mul, zero_mul]
      · obtain ⟨h1, h2⟩ := h.bank_meet hθ' hθ he.symm
        rw [h1, h2, zero_mul, zero_mul]
      · exact absurd rfl hs
  · exact (geomStep A z x e p S).2.2 .left .left (off_geom S hq ht) (off_geom S hq' (hA ▸ ht)) hA

end Shs

end IGBlueprint.Lib.N69_2Fin
