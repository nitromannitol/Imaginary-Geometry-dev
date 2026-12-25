import MoT.S24N9AC
import MoT.S24N9AA
import MoT.S33P1M
import MoT.Sk24tDef

/-! # Definitions and lemmas for `S24N9A` -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S24N9A

open MoT.Anc MoT.For MoT.S03F1 MoT.Sk24t

variable {γ : ℝ}

/-- The measure on disks with a third point. -/
def I (γ : ℝ) (F : HField × ℝ → ℝ≥0∞) : ℝ≥0∞ := ∫⁻ h, ∫⁻ x, F (h, x) ∂qLen γ h ∂diskField γ 2

/-! ## Reflection and charts -/

theorem flip_flip (h : HField) : flipFld (flipFld h) = h := by
  refine S03S2.fext fun φ => ?_
  obtain ⟨ψ, h1, h2⟩ := S03F3.flip_eval (flipFld h) φ
  obtain ⟨χ, h3, h4⟩ := S03F3.flip_eval h ψ
  have e : χ = φ := by ext z; rw [h3, h1]; simp
  subst e
  exact Eq.trans h2 h4

theorem flip_aff {a : ℝ} (b : ℝ) (ha : 0 < a) (h : HField) :
    flipFld (chg γ hWin (affChart a b) h) = chg γ hWin (affChart a (-b)) (flipFld h) := by
  obtain ⟨P, p1, p2⟩ := aff_eval γ b ha
  obtain ⟨R, r1, r2⟩ := aff_eval γ (-b) ha
  have ha0 : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha.ne'
  refine S03S2.fext fun φ => ?_
  obtain ⟨ψ, h1, h2⟩ := S03F3.flip_eval (chg γ hWin (affChart a b) h) φ
  obtain ⟨χ, h3, h4⟩ := S03F3.flip_eval h (R φ)
  have e : P ψ = χ := by
    ext w
    obtain ⟨z, rfl⟩ : ∃ z, affChart a b z = w := ⟨(w - b) / a, by unfold affChart; field_simp; ring⟩
    have e1 := p2 ψ z
    have e2 := r2 φ (-star z)
    rw [show affChart a (-b) (-star z) = -star (affChart a b z) by simp [affChart]; ring, ← h3, ← h1] at e2
    exact mul_right_cancel₀ (pow_ne_zero 2 ha.ne') (e1.trans e2.symm)
  rw [r1]
  refine (h2.trans (p1 h ψ)).trans ?_
  rw [e]
  refine congrArg₂ (· + ·) (Eq.symm h4) ?_
  rw [← S03F3.integral_flip fun z => Q γ * Real.log a * φ z]
  simp only [h1]

theorem flip_mul {s : ℝ} (hs : 0 < s) (h : HField) : flipFld (chg γ hWin (mulChart (s : ℂ)) h) = chg γ hWin (mulChart (s : ℂ)) (flipFld h) := by
  have := flip_aff (γ := γ) 0 hs h
  rwa [neg_zero, S33P1.aff_zero] at this

theorem conf_aff (b : ℝ) : Conf (affChart 1 b) hWin hWin := (S35S4B.confOnto_aff b one_pos).conf

/-! ## The three operations on functions -/

/-- First and second mark. -/
def opEnds (γ : ℝ) (F : HField × ℝ → ℝ≥0∞) (q : HField × ℝ) : ℝ≥0∞ := F (inv γ q.1, -q.2⁻¹)

/-- First and third mark. -/
def opFirst (γ : ℝ) (F : HField × ℝ → ℝ≥0∞) (q : HField × ℝ) : ℝ≥0∞ := F (chg γ hWin (affChart 1 q.2) q.1, -q.2)

theorem meas_ends {F : HField × ℝ → ℝ≥0∞} (hF : Measurable F) : Measurable (opEnds γ F) :=
  hF.comp ((measurable_inv.comp measurable_fst).prodMk measurable_snd.inv.neg)

theorem meas_first {F : HField × ℝ → ℝ≥0∞} (hF : Measurable F) : Measurable (opFirst γ F) :=
  hF.comp (measurable_mvd.prodMk measurable_snd.neg)

theorem free_ends {F : HField × ℝ → ℝ≥0∞} (hF : ChartFree γ F) : ChartFree γ (opEnds γ F) := fun h t s hs => by
  have hs' := inv_pos.2 hs
  have e : inv γ (chg γ hWin (mulChart (s : ℂ)) h) = chg γ hWin (mulChart ((s⁻¹ : ℝ) : ℂ)) (inv γ h) := by
    unfold inv
    rw [chg_comp γ (conf_mul_half hs) S03F3.conf_inv, chg_comp γ S03F3.conf_inv (conf_mul_half hs')]
    congr 1
    funext z
    have : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.ne'
    show (s : ℂ) * (-1 / z) = -1 / (((s⁻¹ : ℝ) : ℂ) * z)
    push_cast
    rw [div_mul_eq_div_div, div_inv_eq_mul]; ring
  show F (inv γ (chg γ hWin (mulChart (s : ℂ)) h), -(t / s)⁻¹) = F (inv γ h, -t⁻¹)
  rw [e, ← hF (inv γ h) (-t⁻¹) s⁻¹ hs']
  congr 2
  rw [inv_div, div_inv_eq_mul, div_eq_mul_inv]; ring

theorem free_first {F : HField × ℝ → ℝ≥0∞} (hF : ChartFree γ F) : ChartFree γ (opFirst γ F) := fun h t s hs => by
  have e : chg γ hWin (affChart 1 (t / s)) (chg γ hWin (mulChart (s : ℂ)) h) = chg γ hWin (mulChart (s : ℂ)) (chg γ hWin (affChart 1 t) h) := by
    rw [chg_comp γ (conf_mul_half hs) (conf_aff _), chg_comp γ (conf_aff _) (conf_mul_half hs)]
    congr 1
    funext z
    have : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.ne'
    show (s : ℂ) * (((1 : ℝ) : ℂ) * z + ((t / s : ℝ) : ℂ)) = ((1 : ℝ) : ℂ) * ((s : ℂ) * z) + (t : ℂ)
    push_cast; field_simp
  show F (chg γ hWin (affChart 1 (t / s)) (chg γ hWin (mulChart (s : ℂ)) h), -(t / s)) = F (chg γ hWin (affChart 1 t) h, -t)
  rw [e, ← hF _ (-t) s hs, neg_div]

theorem free_flip {F : HField × ℝ → ℝ≥0∞} (hF : ChartFree γ F) : ChartFree γ fun q => F (flipFld q.1, -q.2) := fun h t s hs => by
  show F (flipFld (chg γ hWin (mulChart (s : ℂ)) h), -(t / s)) = F (flipFld h, -t)
  rw [flip_mul hs, ← hF (flipFld h) (-t) s hs, neg_div]

/-! ## First and second mark -/

theorem swap_ends (hγ : γ ∈ Ioo 0 2) {F : HField × ℝ → ℝ≥0∞} (hF : Measurable F) : I γ F = I γ (opEnds γ F) := by
  have hl := (S04C1.symm_bead γ (wedgeDrift γ 2)).1
  have hd : (diskField γ 2).map (inv γ) = diskField γ 2 := hl.2
  have hm := aem_len hγ hF MeasurableSet.univ
  simp only [Measure.restrict_univ] at hm
  unfold I
  conv_lhs => rw [← hd]
  rw [lintegral_map' (by rwa [hd]) measurable_inv.aemeasurable]
  refine lintegral_congr_ae ((ae_good hγ).mono fun h hh => ?_)
  show ∫⁻ x, F (inv γ h, x) ∂qLen γ (inv γ h) = _
  have hi : Measurable fun x : ℝ => -x⁻¹ := measurable_id.inv.neg
  have hG : Measurable fun x : ℝ => F (inv γ h, x) := hF.comp measurable_prodMk_left
  rw [len_inv hγ hh.1, lintegral_map hG hi]
  rfl

/-! ## Second and third mark -/

/-- The composition of the exchanges, in the chart `markChart 0 x`. -/
theorem comp_eq {F : HField × ℝ → ℝ≥0∞} (hF' : ChartFree γ F) (h : HField) {x : ℝ} (hx : x ≠ 0) :
    opEnds γ (opFirst γ (opEnds γ F)) (h, x) = F (chg γ hWin (S33P1.markChart 0 x) h, -x⁻¹) := by
  have hs : 0 < x ^ 2 := by positivity
  have hxc : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hx
  show F (inv γ (chg γ hWin (affChart 1 (-x⁻¹)) (inv γ h)), -(- -x⁻¹)⁻¹) = _
  unfold inv
  have c1 : Conf ((fun z : ℂ => -1 / z) ∘ affChart 1 (-x⁻¹)) hWin hWin := S03F3.conf_inv.comp (conf_aff _)
  rw [chg_comp γ S03F3.conf_inv (conf_aff _), chg_comp γ c1 S03F3.conf_inv, neg_neg, inv_inv, ← hF' _ (-x) (x ^ 2) hs,
    chg_comp γ (c1.comp S03F3.conf_inv) (conf_mul_half hs)]
  congr 2
  · refine S03S2.chg_congr' γ (fun z hz => ?_) h
    have hz' : 0 < z.im := hz
    have hz0 : z ≠ 0 := (S03F3.half_ne hz hz).1
    have h1 : (x : ℂ) * z + 1 ≠ 0 := fun e => by
      have := congrArg Complex.im e
      simp [hx, hz'.ne'] at this
    show -1 / (((1 : ℝ) : ℂ) * (-1 / (((x ^ 2 : ℝ) : ℂ) * z)) + ((-x⁻¹ : ℝ) : ℂ)) = (x : ℂ) - (z + (((x - 0)⁻¹ : ℝ) : ℂ))⁻¹
    rw [sub_zero]
    push_cast
    have e1 : (1 : ℂ) * (-1 / ((x : ℂ) ^ 2 * z)) + -(x : ℂ)⁻¹ = -((x : ℂ) * z + 1) / ((x : ℂ) ^ 2 * z) := by field_simp; ring
    have e2 : z + (x : ℂ)⁻¹ = ((x : ℂ) * z + 1) / x := by field_simp
    rw [e1, e2, inv_div]
    field_simp
    ring
  · field_simp

end MoT.S24N9A
