import IGBlueprint.Lib.N72_7FinFloChr
import IGBlueprint.Lib.N51_1FinTreCod

/-!
# Node 72.7, `OnceStep`: the accesses below a visited point

`edge`: the accesses of a free arc `[e, y)` end at an access of `y`, and below it all values are real and `< y`. `below`: the same at a time `τ` at which the arc may be lost: just before
`τ` the end is the only access of `y` (`uniq`), so an access below that of `y` at the time `τ` was below the end.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N72_7Fin.Flo

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N23_1 (radialCoverInv radialCoverInv_spec radialCoverTip radialCoverTip_exp deck_eq_of_cover_exp_eq)
open IGBlueprint.Lib.N23_1Fin (AllGen ForceEq coverStep coverStep_im continuousOn_backre continuous_coverTip)
open IGBlueprint.Lib.N47_2Fin (IsChar cont_real)
open IGBlueprint.Lib.N64_7Fin (real_ext value_at step_self)
open IGBlueprint.Lib.N72_3Fin.Roo (cv back_order back_real)
open IGBlueprint.Lib.N72_7Fin.Flk (Free under tip_cv)
open IGBlueprint.Lib.RadSew (shiftW)

variable {r : Radial} {s τ : ℝ≥0} {e y φ : ℝ}

/-- **The access of a free point** `φ` of the lap; between the copy of the mark and this access all values are real. -/
theorem acc (h : Rg r) (hφ : φ ∈ Ioo (-1 : ℝ) 0) (hf : Free r s φ) : ∃ x : ℝ, r.W s - 2 * π + r.oneGap s ≤ x ∧ x < r.W s ∧
    radialCoverInv r.W s x = ((r.W 0 + 2 * π * φ : ℝ) : ℂ) ∧ ∀ z, r.W s - 2 * π + r.oneGap s < z → z < x → ∃ b : ℝ, radialCoverInv r.W s z = b := by
  have hp := Real.pi_pos
  obtain ⟨θ, h0, h1, h2⟩ := char_free h.gen hφ hf
  have h3 := (h1 s ⟨s.2, le_rfl⟩).2
  rw [Real.toNNReal_coe] at h3
  have hdk : ∀ z : ℝ, radialCoverInv r.W s ((z - 2 * π : ℝ) : ℂ) = radialCoverInv r.W s z - 2 * π := fun z => by
    have := deck h.gen s z (-1)
    rw [show z - 2 * π = z + 2 * π * ((-1 : ℤ) : ℝ) by push_cast; ring, this]; push_cast; ring
  refine ⟨θ s - 2 * π, ?_, by linarith [h3.2], ?_, fun z hz hzx => ?_⟩
  · by_contra! hlt
    have h4 := h1.force_sep h.force h.gen.cont le_rfl s.2 (by rw [Real.toNNReal_coe]; linarith)
    rw [Real.toNNReal_coe, Real.toNNReal_zero, h.zero, h0] at h4
    nlinarith [hφ.1]
  · rw [hdk, h2 s le_rfl]; push_cast; ring
  · obtain ⟨b, hb⟩ := under h.gen h.force h1 (y := z + 2 * π) (by linarith) (by linarith)
    refine ⟨b - 2 * π, ?_⟩
    have := hdk (z + 2 * π)
    rw [add_sub_cancel_right] at this
    rw [this, hb]; push_cast; rfl

/-- **The end of the accesses of a free arc.** -/
theorem edge (h : Rg r) (he : -1 < e) (hey : e < y) (hy : y ≤ 0) (hf : ∀ φ ∈ Ico e y, Free r s φ) : ∃ L : ℝ, r.W s - 2 * π + r.oneGap s < L ∧ L ≤ r.W s ∧
    radialCoverInv r.W s L = ((r.W 0 + 2 * π * y : ℝ) : ℂ) ∧
    ∀ z, r.W s - 2 * π + r.oneGap s < z → z < L → ∃ φ ∈ Ico e y, ∃ b : ℝ, radialCoverInv r.W s z = b ∧ b ≤ r.W 0 + 2 * π * φ := by
  have hp := Real.pi_pos
  have hA := h.gen
  have hlap : ∀ φ ∈ Ico e y, φ ∈ Ioo (-1 : ℝ) 0 := fun φ hφ => ⟨he.trans_le hφ.1, hφ.2.trans_le hy⟩
  set A : Set ℝ := {x | x < r.W s ∧ ∃ φ ∈ Ico e y, radialCoverInv r.W s x = ((r.W 0 + 2 * π * φ : ℝ) : ℂ)} with hAd
  have hbd : BddAbove A := ⟨r.W s, fun x hx => hx.1.le⟩
  have hin : ∀ φ ∈ Ico e y, ∃ x ∈ A, r.W s - 2 * π + r.oneGap s ≤ x ∧ radialCoverInv r.W s x = ((r.W 0 + 2 * π * φ : ℝ) : ℂ) ∧
      ∀ z, r.W s - 2 * π + r.oneGap s < z → z < x → ∃ b : ℝ, radialCoverInv r.W s z = b := fun φ hφ => by
    obtain ⟨x, h1, h2, h3, h4⟩ := acc h (hlap φ hφ) (hf φ hφ)
    exact ⟨x, ⟨h2, φ, hφ, h3⟩, h1, h3, h4⟩
  obtain ⟨x₀, hx₀, hx₀1, hx₀v, -⟩ := hin e ⟨le_rfl, hey⟩
  have hne : A.Nonempty := ⟨x₀, hx₀⟩
  set L := sSup A with hL
  -- the value at the end
  have hval : ∃ l ∈ Icc e y, radialCoverInv r.W s L = ((r.W 0 + 2 * π * l : ℝ) : ℂ) := by
    have h1 : L ∈ closure A := csSup_mem_closure hne hbd
    have hcl : IsClosed ((fun l : ℝ => ((r.W 0 + 2 * π * l : ℝ) : ℂ)) '' Icc e y) := (isCompact_Icc.image (by fun_prop)).isClosed
    have h2 : radialCoverInv r.W s L ∈ (fun l : ℝ => ((r.W 0 + 2 * π * l : ℝ) : ℂ)) '' Icc e y := by
      rw [← hcl.closure_eq]
      refine map_mem_closure (f := fun x : ℝ => radialCoverInv r.W s x) (line_cont hA s) h1 fun x hx => ?_
      obtain ⟨-, φ, hφ, hv⟩ := hx
      exact ⟨φ, Ico_subset_Icc_self hφ, hv.symm⟩
    obtain ⟨l, hl, hv⟩ := h2
    exact ⟨l, hl, hv.symm⟩
  obtain ⟨l, hl, hv⟩ := hval
  have hly : l = y := by
    by_contra hn
    obtain ⟨φ, h1, h2⟩ := exists_between (lt_of_le_of_ne hl.2 hn)
    obtain ⟨x, hx, -, hxv, -⟩ := hin φ ⟨hl.1.trans h1.le, h2⟩
    have := back_order hA hv hxv (by nlinarith)
    exact absurd (le_csSup hbd hx) (not_le.2 this)
  rw [hly] at hv
  refine ⟨L, hx₀1.trans_lt (back_order hA hx₀v hv (by nlinarith)), csSup_le hne fun x hx => hx.1.le, hv, fun z hz hzL => ?_⟩
  obtain ⟨x', ⟨hx'1, φ, hφ, hx'v⟩, hx'⟩ := exists_lt_of_lt_csSup hne hzL
  obtain ⟨x, hx, -, hxv, hxr⟩ := hin φ hφ
  obtain ⟨φ', h1, h2⟩ := exists_between hφ.2
  obtain ⟨x₂, hx₂, -, hx₂v, hx₂r⟩ := hin φ' ⟨hφ.1.trans h1.le, h2⟩
  have hzx : z < x₂ := hx'.trans (back_order hA hx'v hx₂v (by nlinarith))
  obtain ⟨b, hb⟩ := hx₂r z hz hzx
  refine ⟨φ', ⟨hφ.1.trans h1.le, h2⟩, b, hb, ?_⟩
  by_contra! hlt
  exact absurd (back_order hA hx₂v hb hlt) (not_lt.2 hzx.le)

/-- **Below an access of `y`.** Let `a`, up to the driver, be an access of `y` at the time `τ`, and let the arcs `[e, y)` be free at times `s ↑ τ`. Then all accesses between the mark
and `a` have real values `< y`. -/
theorem below (h : Rg r) (hC : Cut r) (hy : y < 0) (hτ : 0 < τ) {a z : ℝ} (ha2 : a ≤ r.W τ)
    (hav : radialCoverInv r.W τ a = ((r.W 0 + 2 * π * y : ℝ) : ℂ))
    (hfr : ∀ s₀ < τ, ∃ s, s₀ < s ∧ s < τ ∧ ∃ e, -1 < e ∧ e < y ∧ ∀ φ ∈ Ico e y, Free r s φ) (hz1 : r.W τ - 2 * π + r.oneGap τ < z) (hz2 : z < a) :
    ∃ b : ℝ, radialCoverInv r.W τ z = b ∧ b < r.W 0 + 2 * π * y := by
  have hp := Real.pi_pos
  have hA := h.gen
  have hτ' : (0 : ℝ) < τ := NNReal.coe_pos.2 hτ
  have hWc := cont_real hA.cont
  have hXc := cont_real h.force.cont
  let c : ℝ → ℝ := fun u => (coverStep r.W u.toNNReal τ ((z + 2 * π : ℝ) : ℂ)).re
  let b : ℝ → ℝ := fun u => (coverStep r.W u.toNNReal τ (a : ℂ)).re
  have hcc : ContinuousWithinAt c (Iic (τ : ℝ)) τ :=
    (continuousOn_backre hA τ (z + 2 * π) (a := 0) (b := τ) le_rfl τ ⟨hτ'.le, le_rfl⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsLE hτ')
  have hbc : ContinuousWithinAt b (Iic (τ : ℝ)) τ :=
    (continuousOn_backre hA τ a (a := 0) (b := τ) le_rfl τ ⟨hτ'.le, le_rfl⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsLE hτ')
  have ec : c τ = z + 2 * π := by simp only [c]; rw [Real.toNNReal_coe, step_self hA, Complex.ofReal_re]
  have eb : b τ = a := by simp only [b]; rw [Real.toNNReal_coe, step_self hA, Complex.ofReal_re]
  have hg0 := (h.force.mem τ).1
  have hev : ∀ᶠ u in 𝓝[Iic (τ : ℝ)] (τ : ℝ), (coverStep r.W u.toNNReal τ ((z + 2 * π : ℝ) : ℂ)).im = 0 ∧
      r.W u.toNNReal + r.oneGap u.toNNReal < c u ∧ c u < b u + 2 * π := by
    refine (real_ext hA τ (z + 2 * π) ⟨hτ', le_rfl⟩ (by rw [Real.toNNReal_coe, step_self hA, Complex.ofReal_im]) (by
      rw [Real.toNNReal_coe, step_self hA, Complex.ofReal_re]; constructor <;> linarith)).and
      (((hWc.add hXc).continuousWithinAt.eventually_lt hcc ?_).and (hcc.eventually_lt (hbc.add continuousWithinAt_const) ?_))
    · show r.W (τ : ℝ).toNNReal + r.oneGap (τ : ℝ).toNNReal < c τ
      rw [ec, Real.toNNReal_coe]; linarith
    · show c τ < b τ + 2 * π
      rw [ec, eb]; linarith
  obtain ⟨l, hl, hlP⟩ := (mem_nhdsLE_iff_exists_Ioc_subset' hτ').1 hev
  obtain ⟨m, hm1, hm2, e, he, hey, hfm⟩ := hfr l.toNNReal (by rw [← NNReal.coe_lt_coe, Real.coe_toNNReal']; exact max_lt hl hτ')
  have hmτ : m ≤ τ := hm2.le
  obtain ⟨p1, p2, p3⟩ := hlP (show (m : ℝ) ∈ Ioc l (τ : ℝ) from ⟨(Real.le_coe_toNNReal l).trans_lt (NNReal.coe_lt_coe.2 hm1), NNReal.coe_le_coe.2 hmτ⟩)
  have p3 : c m < b m + 2 * π := p3
  simp only [Real.toNNReal_coe] at p1 p2
  obtain ⟨M, -, -, hMv, hMb⟩ := edge h he hey hy.le hfm
  -- the only access of `y` at the time `m`
  have hbv : radialCoverInv r.W m (b m : ℂ) = ((r.W 0 + 2 * π * y : ℝ) : ℂ) := by
    have := (back_real hA hav hmτ).2
    simp only [b, Real.toNNReal_coe]; exact this
  have hroot : cis (r.W 0 + 2 * π * y) ≠ cis (r.W 0) := fun e' => by
    rw [N23_1Fin.cis_eq_exp, N23_1Fin.cis_eq_exp] at e'
    obtain ⟨n, hn⟩ := deck_eq_of_cover_exp_eq e'
    have h1 : r.W 0 + 2 * π * y = r.W 0 + 2 * π * n := by exact_mod_cast hn
    have h2 : y = n := by nlinarith
    have h3 : -1 < y := he.trans hey
    rw [h2] at hy h3
    have h4 : n < 0 := by exact_mod_cast hy
    have h5 : -1 < n := by exact_mod_cast h3
    omega
  have hMe : b m = M := uniq hA hroot (hC _ e y he hey hy (hfm e ⟨le_rfl, hey⟩)) hbv hMv
  -- so the access has the value of a point below `y`
  obtain ⟨φ, hφ, v, hv, hvφ⟩ := hMb (c m - 2 * π) (by linarith) (by rw [← hMe]; linarith)
  refine ⟨v, ?_, hvφ.trans_lt (by nlinarith [hφ.2])⟩
  have h1 : radialCoverInv r.W τ ((z + 2 * π : ℝ) : ℂ) = radialCoverInv r.W m (c m : ℂ) := by
    have := value_at hA (T := τ) (y := z + 2 * π) (a := m) (NNReal.coe_le_coe.2 hmτ) (by rw [Real.toNNReal_coe]; exact p1)
    rw [Real.toNNReal_coe] at this
    simp only [c, Real.toNNReal_coe]; exact this
  have h2 := deck hA τ z 1
  have h3 := deck hA m (c m - 2 * π) 1
  rw [show z + 2 * π * ((1 : ℤ) : ℝ) = z + 2 * π by simp, h1] at h2
  rw [show c m - 2 * π + 2 * π * ((1 : ℤ) : ℝ) = c m by simp, h2, hv] at h3
  exact add_right_cancel h3

/-- The path does not rest. -/
theorem moves (hA : AllGen r.W) {a b : ℝ≥0} (hab : a < b) (y : ℝ) (ha : cv r a = y) : ∃ s ∈ Ioo a b, cv r s ≠ y := by
  by_contra! hno
  obtain ⟨b', h1, h2⟩ := exists_between hab
  have hc : ∀ u, cv r u = y → radialTip r.W u = cis (r.W 0 + 2 * π * y) := fun u hu => by
    rw [← radialCoverTip_exp hA.cont (hA.gen0 u), tip_cv, hu, N23_1Fin.cis_eq_exp]; push_cast; rfl
  have h3 : radialTip r.W '' Icc 0 a = radialTip r.W '' Icc 0 b' := by
    refine subset_antisymm (image_mono (Icc_subset_Icc_right h1.le)) ?_
    rintro _ ⟨u, hu, rfl⟩
    rcases le_or_gt u a with h4 | h4
    · exact ⟨u, ⟨hu.1, h4⟩, rfl⟩
    · exact ⟨a, ⟨bot_le, le_rfl⟩, by rw [hc a ha, hc u (hno u ⟨h4, hu.2.trans_lt h2⟩)]⟩
  exact h1.ne (N51_1Fin.Tre.dom_of_tips hA hA h3).1

end IGBlueprint.Lib.N72_7Fin.Flo
