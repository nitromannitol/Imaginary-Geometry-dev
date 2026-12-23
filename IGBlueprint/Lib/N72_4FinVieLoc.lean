import IGBlueprint.Lib.N72_4FinViePul
import IGBlueprint.Lib.N56_3FinRide

/-!
# Node 72.4, the wall seen as a chord: small half discs

`flt_hb`: a half disc has its diameter as flat side. `off_rim`: at a contact which is not the first one, a small half disc is mapped off the rim of the pocket.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N72_4Fin.Mg

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N27_4Fin (Scene rim)
open IGBlueprint.Lib.N52_1Fin (Ride)
open QuantumZipper (Hbar)

theorem real_hbc {x r y : ℝ} : (y : ℂ) ∈ hbc x r ↔ |y - x| < r := by
  constructor
  · intro h
    have := h.2
    rwa [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at this
  · intro h
    exact ⟨(Complex.ofReal_im y).ge, by rwa [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]⟩

theorem abs_Ioo {x r y : ℝ} : |y - x| < r ↔ y ∈ Ioo (x-r) (x+r) := by
  rw [abs_lt, mem_Ioo]; constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- A point of a closed half disc is in the half disc or real. -/
theorem hbc_cases {x r : ℝ} {z : ℂ} (h : z ∈ hbc x r) : z ∈ points (hb x r) ∨ ∃ y : ℝ, y ∈ Ioo (x-r) (x+r) ∧ (y : ℂ) = z := by
  rcases eq_or_lt_of_le h.1 with h0 | h0
  · have e : ((z.re : ℝ) : ℂ) = z := Complex.ext rfl (by simpa using h0)
    exact Or.inr ⟨z.re, abs_Ioo.1 (real_hbc.1 (by rw [e]; exact h)), e⟩
  · exact Or.inl (mem_hb.2 ⟨h0, h.2⟩)

theorem hb_hbc_mono {x r r' : ℝ} (h : r ≤ r') : hbc x r ⊆ hbc x r' := fun _ hz => ⟨hz.1, hz.2.trans_le h⟩

theorem hb_pts_mono {x r r' : ℝ} (h : r ≤ r') : points (hb x r) ⊆ points (hb x r') := fun _ hz => mem_hb.2 ⟨(mem_hb.1 hz).1, (mem_hb.1 hz).2.trans_le h⟩

/-- **A half disc has its diameter as flat side.** -/
theorem flt_hb {x r : ℝ} (hr : 0 < r) : Flt (hb x r) (Ioo (x-r) (x+r)) := by
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have him : ∀ z : ℂ, ((x : ℂ) + r * z).im = r * z.im := fun z => by simp
  have hno : ∀ z : ℂ, ‖(x : ℂ) + r * z - x‖ = r * ‖z‖ := fun z => by
    rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
  refine ⟨isOpen_Ioo, ordConnected_Ioo, fun z hz => (mem_hb.1 hz).1, fun y hy => ?_, fun z => x + r * z, by fun_prop, fun z _ w _ e => ?_, by fun_prop, ?_, ?_⟩
  · have h1 : ball (x : ℂ) r ∈ 𝓝 (y : ℂ) := isOpen_ball.mem_nhds (by
      rw [mem_ball, dist_eq_norm]; exact (real_hbc.2 (abs_Ioo.2 hy)).2)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds h1] with w hw hw'
    rcases hbc_cases ⟨hw, by rwa [mem_ball, dist_eq_norm] at hw'⟩ with h | ⟨t, ht, rfl⟩
    · exact Or.inl h
    · exact Or.inr ⟨t, ht, rfl⟩
  · exact mul_left_cancel₀ hr' (add_left_cancel e)
  · ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨h1, h2⟩ := mem_hb.1 hw
      rw [Complex.ofReal_zero, sub_zero] at h2
      refine mem_hb.2 ⟨by rw [him]; exact mul_pos hr h1, by rw [hno]; nlinarith⟩
    · intro hz
      obtain ⟨h1, h2⟩ := mem_hb.1 hz
      have e : (x : ℂ) + r * ((z - x) / r) = z := by field_simp; ring
      refine ⟨(z - x) / r, mem_hb.2 ⟨?_, ?_⟩, e⟩
      · have := him ((z - x) / r); rw [e] at this
        exact pos_of_mul_pos_right (by rw [← this]; exact h1) hr.le
      · have := hno ((z - x) / r); rw [e] at this
        rw [Complex.ofReal_zero, sub_zero]
        by_contra hn
        nlinarith [not_lt.1 hn]
  · ext z
    constructor
    · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      exact ⟨x + r * t, ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩, by push_cast; rfl⟩
    · rintro ⟨t, ht, rfl⟩
      refine ⟨_, ⟨(t - x) / r, ⟨by rw [lt_div_iff₀ hr]; linarith [ht.1], by rw [div_lt_iff₀ hr]; linarith [ht.2]⟩, rfl⟩, ?_⟩
      push_cast; field_simp; ring

variable {k : ℝ} {g : GatePair} {G : HField} {x r : ℝ} {f : Fld (hb x r)} {A : Curve} {t : ℝ} {φ : ℂ → ℂ} {α : ℂ → ℝ} {u v : ℝ} {ρ τ : ℝ → ℝ}
  {Γ Δ : ℝ≥0 → ℂ} {σ₁ σ₂ : ℝ → ℝ≥0} {s₁ t₁ : ℝ} {W : ℂ → ℂ} {αW : ℂ → ℝ} {a : Stage} {ρS : ℝ≥0 → ℝ≥0} {s₀ t₀ : ℝ≥0} {w : Word}

/-- **A small half disc at a later contact is mapped off the rim.** -/
theorem off_rim (M : Match k g G x r f A t φ α u v ρ τ) (R : Ride g.x (g.first k G) Γ σ₁ s₁) (R' : Ride g.y (g.second k G) Δ σ₂ t₁)
    (S : Scene .right Γ Δ g.y W αW s₀ t₀ w a ρS) (hu : u ∈ Ioo 0 s₁) (hv : v ∈ Ioo 0 t₁) (h3 : s₀ < σ₁ u) (h4 : t₀ < σ₂ v) :
    ∃ δ ∈ Ioc 0 r, (∀ y, |y - x| < δ → ρ y ∈ Ioo 0 s₁ ∧ s₀ < σ₁ (ρ y)) ∧ ∀ z ∈ points (hb x δ), φ z ∉ range (rim .right Γ Δ s₀ t₀ g.y) := by
  obtain ⟨b1, b2, b3, b4⟩ := M.bank
  have hr := M.pos
  have hx : x ∈ Ioo (x-r) (x+r) := ⟨by linarith, by linarith⟩
  obtain ⟨δ₀, hδ₀, c1, -, c3⟩ := N56_3Fin.ride_rim (p := (u, v)) R R' S hu hv h3 h4
  -- the bank near the contact
  have hcr : ContinuousAt ρ x := b2.continuousAt (Ioo_mem_nhds hx.1 hx.2)
  obtain ⟨δ₂, hδ₂, h5⟩ := Metric.continuousAt_iff.1 hcr δ₀ hδ₀
  set d := min δ₂ r / 2 with hd
  have hd0 : 0 < d := by have := lt_min hδ₂ hr; positivity
  have hd1 : d < δ₂ := by have := min_le_left δ₂ r; have := lt_min hδ₂ hr; linarith
  have hd2 : d < r := by have := min_le_right δ₂ r; have := lt_min hδ₂ hr; linarith
  have hsub : Icc (x-d) (x+d) ⊆ Ioo (x-r) (x+r) := fun y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hl : x-d ∈ Icc (x-d) (x+d) := ⟨le_rfl, by linarith⟩
  have hr' : x+d ∈ Icc (x-d) (x+d) := ⟨by linarith, le_rfl⟩
  have n1 : ρ (x+d) < u := by rw [← b1]; exact b3 hx (hsub hr') (by linarith)
  have n2 : u < ρ (x-d) := by rw [← b1]; exact b3 (hsub hl) hx (by linarith)
  set δ' := min (min (u - ρ (x+d)) (ρ (x-d) - u)) δ₀ / 2 with hδ'
  have hp : 0 < min (min (u - ρ (x+d)) (ρ (x-d) - u)) δ₀ := lt_min (lt_min (by linarith) (by linarith)) hδ₀
  have hδ'0 : 0 < δ' := by positivity
  have m1 : δ' < u - ρ (x+d) := by have := (min_le_left (min (u - ρ (x+d)) (ρ (x-d) - u)) δ₀).trans (min_le_left _ _); linarith
  have m2 : δ' < ρ (x-d) - u := by have := (min_le_left (min (u - ρ (x+d)) (ρ (x-d) - u)) δ₀).trans (min_le_right _ _); linarith
  have m3 : δ' < δ₀ := by have := min_le_right (min (u - ρ (x+d)) (ρ (x-d) - u)) δ₀; linarith
  obtain ⟨ε, hε, h6⟩ := c3 δ' hδ'0 m3
  have hxb : (x : ℂ) ∈ hbc x r := real_hbc.2 (by rw [sub_self, abs_zero]; exact hr)
  obtain ⟨δ₃, hδ₃, h7⟩ := Metric.continuousWithinAt_iff.1 (M.cont _ hxb) ε hε
  refine ⟨min d δ₃, ⟨lt_min hd0 hδ₃, (min_le_left _ _).trans hd2.le⟩, fun y hy => ?_, fun z hz hzr => ?_⟩
  · refine c1 _ ?_
    have := h5 (x := y) (by rw [Real.dist_eq]; exact (hy.trans_le (min_le_left _ _)).trans hd1)
    rwa [Real.dist_eq, b1] at this
  · obtain ⟨h8, h9⟩ := mem_hb.1 hz
    have hzc : z ∈ hbc x r := ⟨h8.le, h9.trans_le ((min_le_left _ _).trans hd2.le)⟩
    have h10 := h7 hzc (by rw [dist_eq_norm]; exact h9.trans_le (min_le_right _ _))
    rw [M.at_] at h10
    obtain ⟨u', hu', e⟩ := h6 ⟨hzr, h10⟩
    have hu'' := abs_lt.1 (show |u' - u| < δ' from hu')
    obtain ⟨y, hy, ey⟩ := intermediate_value_Icc' (show x-d ≤ x+d by linarith) (b2.mono hsub) (show u' ∈ Icc (ρ (x+d)) (ρ (x-d)) from ⟨by linarith, by linarith⟩)
    have h11 : φ y = φ z := by rw [(b4 y (hsub hy)).2, ey]; exact e
    have h12 := M.inj (real_hbc.2 (abs_Ioo.2 (hsub hy))) hzc h11
    rw [← h12, Complex.ofReal_im] at h8
    exact lt_irrefl _ h8

end IGBlueprint.Lib.N72_4Fin.Mg
