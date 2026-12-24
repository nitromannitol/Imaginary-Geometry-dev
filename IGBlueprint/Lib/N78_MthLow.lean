import IGBlueprint.Lib.N78_MthGen
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Node 78.1, thin seed lines: the supersolution, bounds

`low_F`: `c (sinh h)² ≤ cosh h · (cosh h - cos θ) · F` for `0 < h ≤ 2`. `gen_nonpos`: the generator is `≤ 0` on `G`. `bdd_per`: a continuous
function, periodic in both angles, is bounded over a compact range of `(h, L)`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal Real

namespace IGBlueprint.Lib.N78_Mth

theorem low_F {κ : ℝ} (h0 : 0 < κ) (h4 : κ < 4) : ∃ c : ℝ, 0 < c ∧ ∀ z ∈ Oz, z.2.2.1 ≤ 2 →
    c * Real.sinh z.2.2.1 ^ 2 ≤ Real.cosh z.2.2.1 * pp z * Fk κ z := by
  set m := Real.cosh 2
  set σ := Real.sinh 2
  have hm : 1 < m := Real.one_lt_cosh.2 two_ne_zero
  have hσ : 0 < σ := Real.sinh_pos_iff.2 two_pos
  -- a common reduction
  have base : ∀ z ∈ Oz, z.2.2.1 ≤ 2 → Real.sinh z.2.2.1 ≤ σ ∧ Real.cosh z.2.2.1 ≤ m ∧ Real.sinh z.2.2.1 ^ 2 / (m + 1) ≤ pp z ∧
      Real.sinh z.2.2.1 ^ 2 / (m + 1) ≤ rr z ∧ rr z ≤ 2 * m := by
    intro z hz hh
    have k1 := one_lt_ch hz
    have k2 : Real.cosh z.2.2.1 ≤ m := Real.cosh_le_cosh.2 (by rw [abs_of_pos hz, abs_two]; exact hh)
    have k3 : Real.sinh z.2.2.1 ^ 2 = (Real.cosh z.2.2.1 - 1) * (Real.cosh z.2.2.1 + 1) := by
      have := Real.cosh_sq z.2.2.1; linarith
    have k4 : Real.sinh z.2.2.1 ^ 2 / (m + 1) ≤ Real.cosh z.2.2.1 - 1 := by
      rw [div_le_iff₀ (by linarith), k3]
      exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    refine ⟨Real.sinh_le_sinh.2 hh, k2, k4.trans ?_, k4.trans ?_, ?_⟩
    · have := Real.cos_le_one z.1; unfold pp; linarith
    · have := Real.cos_le_one z.2.1; unfold rr; linarith
    · have := Real.neg_one_le_cos z.2.1; unfold rr; linarith
  have hs : sx κ = (4 - κ) / 2 := rfl
  -- the factor `p`
  have pfac : ∀ z ∈ Oz, z.2.2.1 ≤ 2 → Real.sinh z.2.2.1 ^ (κ / 2) * (m + 1) ^ (-(κ / 4)) ≤ pp z * pp z ^ (-(sx κ / 2)) := by
    intro z hz hh
    have hp := pp_pos hz
    have hS := sh_pos hz
    have e1 : pp z * pp z ^ (-(sx κ / 2)) = pp z ^ (κ / 4) := by
      have := (Real.rpow_add hp 1 (-(sx κ / 2))).symm
      rw [Real.rpow_one] at this
      rw [this]; congr 1; rw [hs]; ring
    have e2 : Real.sinh z.2.2.1 ^ (κ / 2) * (m + 1) ^ (-(κ / 4)) = (Real.sinh z.2.2.1 ^ 2 / (m + 1)) ^ (κ / 4) := by
      rw [Real.div_rpow (by positivity) (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hS.le, Real.rpow_neg (by positivity), div_eq_mul_inv]
      congr 2; push_cast; ring
    rw [e1, e2]
    exact Real.rpow_le_rpow (by positivity) (base z hz hh).2.2.1 (by positivity)
  -- a power of the sine with a nonpositive exponent
  have spow : ∀ β : ℝ, β ≤ 0 → ∀ z ∈ Oz, z.2.2.1 ≤ 2 → σ ^ β * Real.sinh z.2.2.1 ^ 2 ≤ Real.sinh z.2.2.1 ^ (β + 2) := by
    intro β hβ z hz hh
    have hS := sh_pos hz
    rw [Real.rpow_add hS, Real.rpow_two]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hS (base z hz hh).1 hβ) (by positivity)
  -- the assembly
  have fin : ∀ (c w β : ℝ), 0 < c → β ≤ 0 → β + 2 = ax κ + κ / 2 + w →
      (∀ z ∈ Oz, z.2.2.1 ≤ 2 → c * Real.sinh z.2.2.1 ^ w ≤ rr z ^ (-(sx κ * (2 - κ) / 4))) → ∃ c : ℝ, 0 < c ∧ ∀ z ∈ Oz, z.2.2.1 ≤ 2 →
        c * Real.sinh z.2.2.1 ^ 2 ≤ Real.cosh z.2.2.1 * pp z * Fk κ z := by
    intro c w β hc hβ hw hr
    refine ⟨c * (m + 1) ^ (-(κ / 4)) * σ ^ β, by positivity, fun z hz hh => ?_⟩
    have hS := sh_pos hz
    have hp := pp_pos hz
    have hR := rr_pos hz
    have k1 := pfac z hz hh
    have k2 := hr z hz hh
    have k3 := spow β hβ z hz hh
    rw [hw, Real.rpow_add hS, Real.rpow_add hS] at k3
    have k4 : 1 * (Real.sinh z.2.2.1 ^ ax κ * ((Real.sinh z.2.2.1 ^ (κ / 2) * (m + 1) ^ (-(κ / 4))) * (c * Real.sinh z.2.2.1 ^ w))) ≤
        Real.cosh z.2.2.1 * (Real.sinh z.2.2.1 ^ ax κ * ((pp z * pp z ^ (-(sx κ / 2))) * rr z ^ (-(sx κ * (2 - κ) / 4)))) := by
      refine mul_le_mul (one_lt_ch hz).le ?_ (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_left (mul_le_mul k1 k2 (by positivity) (by positivity)) (by positivity)
    calc c * (m + 1) ^ (-(κ / 4)) * σ ^ β * Real.sinh z.2.2.1 ^ 2 = (c * (m + 1) ^ (-(κ / 4))) * (σ ^ β * Real.sinh z.2.2.1 ^ 2) := by ring
      _ ≤ (c * (m + 1) ^ (-(κ / 4))) * (Real.sinh z.2.2.1 ^ ax κ * Real.sinh z.2.2.1 ^ (κ / 2) * Real.sinh z.2.2.1 ^ w) :=
          mul_le_mul_of_nonneg_left k3 (by positivity)
      _ ≤ _ := by unfold Fk; linarith
  have h4' : 0 < 4 - κ := by linarith
  rcases le_total κ 2 with h2 | h2
  · refine fin ((2 * m) ^ (-(sx κ * (2 - κ) / 4))) 0 (ax κ + κ / 2 - 2) (by positivity) ?_ (by ring) fun z hz hh => ?_
    · unfold ax sx
      nlinarith [mul_nonneg h0.le (by linarith : 0 ≤ 2 - κ), mul_nonneg (mul_nonneg h0.le h0.le) h0.le]
    · rw [Real.rpow_zero, mul_one]
      refine Real.rpow_le_rpow_of_nonpos (rr_pos hz) (base z hz hh).2.2.2.2 ?_
      have : 0 ≤ sx κ * (2 - κ) := mul_nonneg (by rw [hs]; linarith) (by linarith)
      linarith
  · have hw0 : 0 ≤ -(sx κ * (2 - κ) / 4) := by
      have : 0 ≤ sx κ * (κ - 2) := mul_nonneg (by rw [hs]; linarith) (by linarith)
      linarith
    refine fin ((m + 1) ^ (-(-(sx κ * (2 - κ) / 4)))) (2 * -(sx κ * (2 - κ) / 4)) (ax κ + κ / 2 + 2 * -(sx κ * (2 - κ) / 4) - 2) (by positivity) ?_ (by ring)
      fun z hz hh => ?_
    · have e : ax κ + κ / 2 + 2 * -(sx κ * (2 - κ) / 4) - 2 = -((4 - κ) ^ 2 * (8 - κ) / 64) := by unfold ax sx; ring
      rw [e]
      have : 0 ≤ (4 - κ) ^ 2 * (8 - κ) / 64 := by
        have : 0 ≤ 8 - κ := by linarith
        positivity
      linarith
    · have hS := sh_pos hz
      have e2 : (m + 1) ^ (-(-(sx κ * (2 - κ) / 4))) * Real.sinh z.2.2.1 ^ (2 * -(sx κ * (2 - κ) / 4)) =
          (Real.sinh z.2.2.1 ^ 2 / (m + 1)) ^ (-(sx κ * (2 - κ) / 4)) := by
        rw [Real.div_rpow (by positivity) (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hS.le, Real.rpow_neg (by positivity) (-(sx κ * (2 - κ) / 4))]
        push_cast
        exact (div_eq_inv_mul _ _).symm
      rw [e2]
      exact Real.rpow_le_rpow (by positivity) (base z hz hh).2.2.2.1 hw0

/-- **The generator is nonpositive on `G`.** -/
theorem gen_nonpos {κ : ℝ} (h0 : 0 < κ) (h4 : κ < 4) : ∃ α : ℝ, 0 < α ∧ ∀ z ∈ Oz, z.2.2.1 ≤ 2 → Real.sin ((z.1 - z.2.1) / 2) ≠ 0 →
    gen (Gk κ α) (nz κ) z (dz κ z (Real.cot ((z.1 - z.2.1) / 2))) ≤ 0 := by
  obtain ⟨c, hc, hlow⟩ := low_F h0 h4
  have hs0 : 0 < sx κ := by unfold sx; linarith
  set e := sx κ * κ * (4 - κ) / 64 with he
  have he0 : 0 < e := by have : 0 < 4 - κ := by linarith
                         positivity
  refine ⟨min (e / 2) (e * c), by positivity, fun z hz hh hsin => ?_⟩
  set α := min (e / 2) (e * c)
  have hα : 0 < α := by positivity
  have hα1 : α ≤ e / 2 := min_le_left _ _
  have hα2 : α ≤ e * c := min_le_right _ _
  have hp := pp_pos hz
  have hr := rr_pos hz
  have hS := sh_pos hz
  have hF := Fk_pos (κ := κ) hz
  have hC := one_lt_ch hz
  have hl := hlow z hz hh
  have hmk := mark_term (C := Real.cosh z.2.2.1) hsin hp.ne' hr.ne'
  rw [show Real.cosh z.2.2.1 - Real.cos z.2.1 = rr z from rfl, show Real.cosh z.2.2.1 - Real.cos z.1 = pp z from rfl] at hmk
  have hcl := closed_form (κ := κ) (C := Real.cosh z.2.2.1) (x := Real.cos z.1) (sn := Real.sin z.1) (S := Real.sinh z.2.2.1) (p := pp z) rfl hp
    (Real.sin_sq z.1) (Real.sinh_sq z.2.2.1) h4.le
  have hsq := Real.sinh_sq z.2.2.1
  set k := Real.cot ((z.1 - z.2.1) / 2)
  unfold gen
  rw [fderiv_Gk hz, DeDe_Gk h0.le hz]
  have hexp := Real.exp_pos (-α * z.2.2.2)
  set S := Real.sinh z.2.2.1
  set C := Real.cosh z.2.2.1
  set F := Fk κ z
  set p := pp z with hpd
  set r := rr z with hrd
  -- the logarithmic derivative
  have hlam : lam κ z (dz κ z k) = -(ax κ * C / p) + sx κ / 2 * ((S ^ 2 - Real.sin z.1 ^ 2) / p ^ 2) + sx κ * (2 - κ) / 4 := by
    have h5 : lam κ z (dz κ z k) = -(ax κ * C / p) + sx κ / 2 * ((S ^ 2 - Real.sin z.1 ^ 2) / p ^ 2) +
        sx κ * (2 - κ) / 4 * ((S ^ 2 - Real.sin z.1 * Real.sin z.2.1) / (p * r) + k * (Real.sin z.2.1 / r - Real.sin z.1 / p)) := by
      simp only [lam, dz]
      rw [← hpd, ← hrd, show Real.sinh z.2.2.1 = S from rfl, show Real.cosh z.2.2.1 = C from rfl]
      have hS' := hS.ne'
      field_simp
      ring
    rw [h5, hmk, ← add_div]
    have h6 : S ^ 2 - Real.sin z.1 * Real.sin z.2.1 + (1 + Real.cos z.1 * Real.cos z.2.1 + Real.sin z.1 * Real.sin z.2.1 -
        C * (Real.cos z.1 + Real.cos z.2.1)) = p * r := by
      rw [hsq, hpd, hrd]; unfold pp rr; ring
    rw [h6, div_self (by positivity), mul_one]
  rw [hlam]
  have h7 : α * (S / p) ^ 2 * (1 + F) ≤ F * (sx κ * κ * (4 - κ) / 32 * C / p) := by
    have h8 : α * S ^ 2 * (1 + F) ≤ 2 * e * (C * p * F) := by
      have k1 : S ^ 2 ≤ 2 * (C * p) := by
        have : C - 1 ≤ p := by have := Real.cos_le_one z.1; rw [hpd]; unfold pp; linarith
        rw [hsq]; nlinarith
      have k2 : α * S ^ 2 * F ≤ e * (C * p * F) := by
        have : α * S ^ 2 ≤ e / 2 * (2 * (C * p)) := mul_le_mul hα1 k1 (by positivity) (by positivity)
        have := mul_le_mul_of_nonneg_right this hF.le
        linarith
      have k3 : α * S ^ 2 ≤ e * (C * p * F) := by
        have : α * S ^ 2 ≤ e * c * S ^ 2 := mul_le_mul_of_nonneg_right hα2 (by positivity)
        have := mul_le_mul_of_nonneg_left hl he0.le
        linarith
      linarith
    have e1 : α * (S / p) ^ 2 * (1 + F) = α * S ^ 2 * (1 + F) / p ^ 2 := by rw [div_pow]; ring
    have e2 : F * (sx κ * κ * (4 - κ) / 32 * C / p) = 2 * e * (C * p * F) / p ^ 2 := by rw [he]; field_simp; ring
    rw [e1, e2]
    exact div_le_div_of_nonneg_right h8 (by positivity)
  have h9 := mul_le_mul_of_nonneg_left hcl hF.le
  have h10 : -α * (dz κ z k).2.2.2 = α * (S / p) ^ 2 := by simp only [dz]; ring
  rw [h10]
  have h11 : α * (S / p) ^ 2 * (1 + F) + F * (-(ax κ * C / p) + sx κ / 2 * ((S ^ 2 - Real.sin z.1 ^ 2) / p ^ 2) + sx κ * (2 - κ) / 4) +
      1 / 2 * (F * (κ * (-(sx κ / 2) * (Real.cos z.1 / p) + sx κ / 2 * (sx κ / 2 + 1) * (Real.sin z.1 ^ 2 / p ^ 2)))) ≤ 0 := by linarith
  have h12 := mul_nonpos_of_nonneg_of_nonpos hexp.le h11
  linarith

/-! ### Bounds by periodicity -/

/-- Periodic in both angles. -/
def Per {F : Type*} (ψ : Sz → F) : Prop := (∀ z, ψ (z + (2 * π, 0, 0, 0)) = ψ z) ∧ ∀ z, ψ (z + (0, 2 * π, 0, 0)) = ψ z

theorem Per.fderiv {g : Sz → ℝ} (h : Per g) : Per (fderiv ℝ g) := by
  refine ⟨fun z => ?_, fun z => ?_⟩
  · rw [← fderiv_comp_add_right, funext h.1]
  · rw [← fderiv_comp_add_right, funext h.2]

theorem Per.De {g : Sz → ℝ} (h : Per g) (e : Sz) : Per (De e g) :=
  ⟨fun z => by unfold N78_Mth.De; rw [h.fderiv.1], fun z => by unfold N78_Mth.De; rw [h.fderiv.2]⟩

theorem per_Gk (κ α : ℝ) : Per (Gk κ α) := by
  constructor <;> intro z <;> simp [Gk, Fk, pp, rr]

/-- The region of the stopped process. -/
def Kz (η l : ℝ) : Set Sz := {z | z.2.2.1 ∈ Icc η 2 ∧ z.2.2.2 ∈ Icc l 0}

theorem Kz_sub {η l : ℝ} (hη : 0 < η) : Kz η l ⊆ Oz := fun _ h => hη.trans_le h.1.1

theorem bdd_per {F : Type*} [NormedAddCommGroup F] {ψ : Sz → F} (h : Per ψ) (hc : ContinuousOn ψ Oz) {η l : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, ∀ z ∈ Kz η l, ‖ψ z‖ ≤ C := by
  have hK : IsCompact (Icc 0 (2 * π) ×ˢ Icc 0 (2 * π) ×ˢ Icc η 2 ×ˢ Icc l 0 : Set Sz) := isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hc.mono fun z hz => hη.trans_le hz.2.2.1.1)
  refine ⟨C, ?_⟩
  rintro ⟨θ, φ, y, L⟩ ⟨h1, h2⟩
  have p1 : Function.Periodic (fun θ : ℝ => ψ (θ, φ, y, L)) (2 * π) := fun θ => by simpa using h.1 (θ, φ, y, L)
  obtain ⟨θ', ht, e1⟩ := p1.exists_mem_Ico₀ Real.two_pi_pos θ
  have p2 : Function.Periodic (fun φ : ℝ => ψ (θ', φ, y, L)) (2 * π) := fun φ => by simpa using h.2 (θ', φ, y, L)
  obtain ⟨φ', hp, e2⟩ := p2.exists_mem_Ico₀ Real.two_pi_pos φ
  rw [e1, e2]
  exact hC _ ⟨Ico_subset_Icc_self ht, Ico_subset_Icc_self hp, h1, h2⟩

/-- All bounds which Itô's formula needs. -/
theorem bounds_Gk (κ α : ℝ) {η l : ℝ} (hη : 0 < η) : ∃ C : ℝ, (∀ z ∈ Kz η l, |Gk κ α z| ≤ C) ∧ (∀ z ∈ Kz η l, ‖fderiv ℝ (Gk κ α) z‖ ≤ C) ∧
    (∀ z ∈ Kz η l, |De (nz κ) (Gk κ α) z| ≤ C) ∧ (∀ z ∈ Kz η l, |De (nz κ) (De (nz κ) (Gk κ α)) z| ≤ C) ∧
    ∀ z ∈ Kz η l, |De (nz κ) (De (nz κ) (De (nz κ) (Gk κ α))) z| ≤ C := by
  have hg := contDiffOn_Gk κ α (n := 3)
  have d1 := De_contDiffOn (n := 2) isOpen_Oz hg (nz κ)
  have d2 := De_contDiffOn (n := 1) isOpen_Oz d1 (nz κ)
  have d3 := De_contDiffOn (n := 0) isOpen_Oz d2 (nz κ)
  have hP := per_Gk κ α
  obtain ⟨c0, h0⟩ := bdd_per hP hg.continuousOn (l := l) hη
  obtain ⟨c1, h1⟩ := bdd_per hP.fderiv (hg.continuousOn_fderiv_of_isOpen isOpen_Oz (by norm_num)) (l := l) hη
  obtain ⟨c2, h2⟩ := bdd_per (hP.De (nz κ)) d1.continuousOn (l := l) hη
  obtain ⟨c3, h3⟩ := bdd_per ((hP.De (nz κ)).De (nz κ)) d2.continuousOn (l := l) hη
  obtain ⟨c4, h4⟩ := bdd_per (((hP.De (nz κ)).De (nz κ)).De (nz κ)) d3.continuousOn (l := l) hη
  refine ⟨max c0 (max c1 (max c2 (max c3 c4))), fun z hz => (h0 z hz).trans ?_, fun z hz => (h1 z hz).trans ?_, fun z hz => (h2 z hz).trans ?_,
    fun z hz => (h3 z hz).trans ?_, fun z hz => (h4 z hz).trans ?_⟩ <;> simp

end IGBlueprint.Lib.N78_Mth
