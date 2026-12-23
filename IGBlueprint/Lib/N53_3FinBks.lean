import IGBlueprint.Lib.N53_3FinRlI
import IGBlueprint.Lib.N53_3FinLoE
import IGBlueprint.Lib.N53_3FinFlB
import IGBlueprint.Lib.N53_3FinWaC
import IGBlueprint.Lib.N53_3FinHei
import IGBlueprint.Lib.N46_3FinRdXRes

/-!
# Node 53.3: the actual heights of the field

`bank_one`: for one cut whose walls and whose flank have their heights, the residual field has the boundary value zero off four points.
**`bankStep : BankStep`.**
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Real

namespace IGBlueprint.Lib.N53_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N53_2Fin (Cell Contacts lo up)
open IGBlueprint.Lib.N46_3Fin.RdX (Lbk Et bank_res)
open IGBlueprint.Lib.N40_4Fin (LineP)
open IGBlueprint.Lib.N46_3Fin (cy)
open IGBlueprint.Lib.N45_1Fin (Chart lift)
open IGBlueprint.Lib.N53_3Fin.Ch (thE lo_shore up_shore)
open IGBlueprint.Lib.N53_3Fin.Fk (fl_left fl_right)

theorem cy_inj : InjOn (fun x : ℝ => cy x) univ := fun x _ y _ h => by
  have h1 : cy (x : ℂ) = cy (y : ℂ) := h
  rw [cy_eq, cy_eq, N26_2.cay, N26_2.cay, div_eq_div_iff (N46_3Fin.RdX.den0 x) (N46_3Fin.RdX.den0 y)] at h1
  have h2 : (2 * Complex.I) * ((x : ℂ) - y) = 0 := by linear_combination h1
  have h3 := (mul_eq_zero.1 h2).resolve_left (mul_ne_zero two_ne_zero Complex.I_ne_zero)
  exact_mod_cast sub_eq_zero.1 h3

/-- Each real point of the half-plane is a point of one turn. -/
theorem cy_turn (x v : ℝ) : ∃ t ∈ Ico v (v + 2 * π), cy x = cis t := by
  have h1 : ‖cy (x : ℂ)‖ = 1 := by
    rw [cy_eq, N26_2.cay, norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.2 (N46_3Fin.RdX.den0 x)), Complex.norm_def, Complex.norm_def]
    congr 1; simp [Complex.normSq_apply]
  obtain ⟨t, ht⟩ : ∃ t : ℝ, cis t = cy x := by
    refine ⟨(cy x).arg, ?_⟩
    have := Complex.norm_mul_exp_arg_mul_I (cy x)
    rwa [h1, Complex.ofReal_one, one_mul] at this
  refine ⟨toIcoMod Real.two_pi_pos v t, toIcoMod_mem_Ico _ _ _, ?_⟩
  rw [← ht, ← self_sub_toIcoDiv_zsmul Real.two_pi_pos v t]
  unfold cis
  rw [Complex.exp_eq_exp_iff_exists_int]
  exact ⟨toIcoDiv Real.two_pi_pos v t, by push_cast [zsmul_eq_mul]; ring⟩

/-- **The heights at one cut.** -/
theorem bank_one {c : ThinCut} {G : HGraph} {o : OuterView} {T : Set ℂ} {l h : ℝ} (hK : narrow c.K) (hp : c.p.sector c.K)
    (hv : N53_1Fin.valid G c) (C : Cell c (dom G c) T l h) (W : Contacts c.p c.d) (ho : valid G o c)
    (b1 : LineP (wallLines c.p c.d).1) (b2 : LineP (wallLines c.p c.d).2) (L1 : ∀ s, Lbk c.p c.h (wallLines c.p c.d).1 s)
    (L2 : ∀ s, Lbk c.p c.h (wallLines c.p c.d).2 s) (hS : Sides c.K (c.l.signedGap c.p c.h) c.cut (driver c)) :
    ∃ S : Set ℝ, S.Finite ∧ ∀ x : ℝ, x ∉ S → ∃ J : Set ℝ, IsOpen J ∧ x ∈ J ∧ boundaryValue (res o c.p (c.p.exteriorSeed c.K) c.h) J 0 := by
  have hc : Chart (dom G c) o.time o.f := ⟨ho.2.2.1, ho.2.2.2.1⟩
  obtain ⟨a, σ₁, τ₁, β, t⟩ := turn_of C hc
  have ew := view_w C ho t
  have ev : o.v + 2 * π = β := view_v C W ho t
  have hwv := ho.2.2.2.2.2.1
  have hd : driver c ∈ Icc (c.newEdge .left) (c.newEdge .right) := C.cut.drv
  have hper : period c.p.q = 2 * π * c.p.σ := rfl
  refine ⟨(fun x : ℝ => cy x) ⁻¹' {cis o.v, cis o.w, cis (a (c.newEdge .left)), cis (a (c.newEdge .right))},
    (Set.toFinite _).preimage (cy_inj.mono (subset_univ _)), fun x hx => ?_⟩
  obtain ⟨t₀, ht, e⟩ := cy_turn x o.v
  have hx' : ¬ (cy x = cis o.v ∨ cy x = cis o.w ∨ cy x = cis (a (c.newEdge .left)) ∨ cy x = cis (a (c.newEdge .right))) := hx
  rw [e] at hx'
  push Not at hx'
  obtain ⟨n1, n2, n3, n4⟩ := hx'
  have m1 : o.v < t₀ := lt_of_le_of_ne ht.1 fun h => n1 (by rw [h])
  have m2 : t₀ ≠ o.w := fun h => n2 (by rw [h])
  have m3 : t₀ ≠ a (c.newEdge .left) := fun h => n3 (by rw [h])
  have m4 : t₀ ≠ a (c.newEdge .right) := fun h => n4 (by rw [h])
  have lowm : t₀ < o.w → ∀ᶠ y : ℝ in 𝓝 t₀, o.mean (c.p.exteriorSeed c.K) (cis y) + (c.p.A + c.p.σ) * y + c.p.σ * (π / 2) + (lam c.p.q - 5 * π / 2 * c.p.σ) = 0 := fun h => by
    filter_upwards [isOpen_Ioo.mem_nhds (⟨m1, h⟩ : t₀ ∈ Ioo o.v o.w)] with y hy
    have := mean_low hK hp hwv hy
    rw [hper] at this; linarith
  have highm : o.w < t₀ → ∀ᶠ y : ℝ in 𝓝 t₀, o.mean (c.p.exteriorSeed c.K) (cis y) + (c.p.A + c.p.σ) * y + c.p.σ * (π / 2) + (-lam c.p.q - 3 * π / 2 * c.p.σ) = 0 := fun h => by
    filter_upwards [isOpen_Ioo.mem_nhds (⟨h, ht.2⟩ : t₀ ∈ Ioo o.w (o.v + fullTurn))] with y hy
    have := mean_high hK hp hwv hy
    rw [hper] at this; linarith
  rcases lt_or_gt_of_ne m2 with h1 | h1
  · refine bank_res hc e ?_ n2 n1 (lowm h1)
    rcases lt_or_gt_of_ne m3 with h2 | h2
    · exact lo_shore C t b1 L1 ⟨by linarith, h2⟩
    · obtain ⟨y, hy, rfl⟩ := intermediate_value_Icc hd.1 (t.bd.cont.mono (Icc_subset_Icc le_rfl hd.2)) ⟨h2.le, by rw [← ew]; exact h1.le⟩
      refine fl_left hK hp hv C t b2 hS ⟨lt_of_le_of_ne hy.1 fun h => m3 (by rw [h]), lt_of_le_of_ne hy.2 fun h => m2 ((congrArg a h).trans ew.symm)⟩
  · refine bank_res hc e ?_ n2 n1 (highm h1)
    rcases lt_or_gt_of_ne m4 with h2 | h2
    · obtain ⟨y, hy, rfl⟩ := intermediate_value_Icc hd.2 (t.bd.cont.mono (Icc_subset_Icc hd.1 le_rfl)) ⟨by rw [← ew]; exact h1.le, h2.le⟩
      refine fl_right hK hp hv C t b2 hS ⟨lt_of_le_of_ne hy.1 fun h => m2 ((congrArg a h).symm.trans ew.symm), lt_of_le_of_ne hy.2 fun h => m4 (by rw [h])⟩
    · exact up_shore C t b2 L2 ⟨h2, by rw [← ev]; exact ht.2⟩

variable {K : ℝ} {G : HGraph} {p : Seed} {z : SeedList}

/-- **`BankStep`.** -/
theorem bankStep : BankStep := by
  intro K G p z E i o ho
  filter_upwards [data_ae E i, ho, ae_restrict_of_ae (N40_4Fin.ae_origin_line E.sector (π / 2)), ae_restrict_of_ae (N40_4Fin.ae_origin_line E.sector (3 * π / 2)),
    ae_restrict_of_ae (Wa.wall_lbk E.sector (π / 2)), ae_restrict_of_ae (Wa.wall_lbk E.sector (3 * π / 2)),
    ae_restrict_of_ae (flank_ae G E.inp.narrow E.sector)] with h h1 h2 h3 h4 h5 h6 h7
  obtain ⟨a1, ⟨T, l, r, C⟩, W, -⟩ := h1
  exact bank_one (c := cutAt K G p z i h) E.inp.narrow E.sector a1 C W h2 (N53_1Fin.ln_line ((h3.2 _).1 ▸ h3.1.addIndex _) 0) (N53_1Fin.ln_line ((h4.2 _).1 ▸ h4.1.addIndex _) 0) (h5 _) (h6 _) (h7 _ _ a1)

end IGBlueprint.Lib.N53_3Fin
