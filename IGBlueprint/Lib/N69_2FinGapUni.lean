import IGBlueprint.Lib.N69_2FinGapFib

/-!
# Node 69.2, `GapStep`: a lift of the chart of the copy is unique

`out_same`: points of the half-plane with the same image under the covering map differ by a translation. **`lift_uni`**: a continuous map of the closed half-plane
with the same image under the covering map as the chart `outF a i Ψ` of the copy, which takes the lap of the old pole, is this chart.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N69_2Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N59_2Fin (ec cv sh)

variable {u : ℂ} {a : Arrival} {i : ℕ} {S : Curve} {l : ℝ} {Ψ F G : SphereMap}

/-- **Points with the same image under the covering map.** -/
theorem out_same (hu : u ∈ H) {v w : ℂ} (hv : v ∈ H) (hw : w ∈ H) (h : coverOut u (pt v) = coverOut u (pt w)) :
    ∃ n : ℤ, v⁻¹ - w⁻¹ = (n : ℂ) * (2 * π) := by
  have nv := N59_2Fin.ne_zero_of_im hv
  have nw := N59_2Fin.ne_zero_of_im hw
  have ev := N59_2Fin.ne_one_of_norm (N59_2Fin.norm_ec_lt hv)
  have ew := N59_2Fin.ne_one_of_norm (N59_2Fin.norm_ec_lt hw)
  rw [N59_2Fin.cover_eq hu nv ev, N59_2Fin.cover_eq hu nw ew] at h
  have h1 : ec v = ec w := N59_2Fin.mob_inj hu ev ew (OnePoint.coe_injective h)
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (show Complex.exp (coverTurn v) = Complex.exp (coverTurn w) from h1)
  refine ⟨-n, ?_⟩
  unfold coverTurn at hn
  rw [div_eq_mul_inv, div_eq_mul_inv] at hn
  have h2 : Complex.I * (v⁻¹ - w⁻¹ + n * (2 * π)) = 0 := by linear_combination -hn
  have h3 := (mul_eq_zero.1 h2).resolve_left Complex.I_ne_zero
  push_cast; linear_combination h3

theorem shift_of (n : ℤ) {v w : ℂ} (hv : v ∈ H) (hw : w ∈ H) (h : v⁻¹ - w⁻¹ = (n : ℂ) * (2 * π)) : pt w = coverShift n (pt v) := by
  have nv := N59_2Fin.ne_zero_of_im hv
  have nw := N59_2Fin.ne_zero_of_im hw
  have hd := N59_2Fin.den_ne n (show 0 < v.im from hv)
  rw [N59_2Fin.shift_H n (show 0 < v.im from hv)]
  congr 1
  show w = v / (1 - 2 * π * n * v)
  rw [eq_div_iff hd]
  field_simp at h
  linear_combination h

/-- **Two lifts of the same map differ by a translation.** -/
theorem lift_shift (hu : u ∈ H) (cF : ContinuousOn F (closure half)) (cG : ContinuousOn G (closure half)) (mF : MapsTo F half half) (mG : MapsTo G half half)
    (h : ∀ z ∈ H, coverOut u (F (pt z)) = coverOut u (G (pt z))) : ∃ n : ℤ, EqOn G (coverShift n ∘ F) (closure half) := by
  have val : ∀ {E : SphereMap}, MapsTo E half half → ContinuousOn E (closure half) → (∀ z ∈ H, value (E (pt z)) ∈ H ∧ pt (value (E (pt z))) = E (pt z)) ∧
      ContinuousOn (fun z : ℂ => (value (E (pt z)))⁻¹) H := fun {E} mE cE => by
    have h1 : ∀ z ∈ H, value (E (pt z)) ∈ H ∧ pt (value (E (pt z))) = E (pt z) := fun z hz => by
      obtain ⟨y, hy, e⟩ := mE (show pt z ∈ half from ⟨z, hz, rfl⟩)
      rw [← e]; exact ⟨hy, rfl⟩
    refine ⟨h1, ContinuousOn.inv₀ ?_ fun z hz => N59_2Fin.ne_zero_of_im (h1 z hz).1⟩
    intro z hz
    have h2 : ContinuousAt value (E (pt z)) := by rw [← (h1 z hz).2]; exact SphereRiemann.continuousAt_value _
    exact ContinuousAt.comp_continuousWithinAt (f := fun z : ℂ => E (pt z)) h2 ((cE.comp OnePoint.continuous_coe.continuousOn fun y hy => subset_closure ⟨y, hy, rfl⟩) z hz)
  obtain ⟨f1, f2⟩ := val mF cF
  obtain ⟨g1, g2⟩ := val mG cG
  let D : ℂ → ℂ := fun z => (value (F (pt z)))⁻¹ - (value (G (pt z)))⁻¹
  have hD : ∀ z ∈ H, ∃ n : ℤ, D z = (n : ℂ) * (2 * π) := fun z hz =>
    out_same hu (f1 z hz).1 (g1 z hz).1 (by rw [(f1 z hz).2, (g1 z hz).2]; exact h z hz)
  have hp : (2 * (π : ℂ)) ≠ 0 := by simp [Real.pi_ne_zero]
  have hN : ContinuousOn (fun z => (D z / (2 * π)).re) H := Complex.continuous_re.comp_continuousOn ((f2.sub g2).div_const _)
  have hNe : ∀ z ∈ H, ∃ n : ℤ, (D z / (2 * π)).re = n ∧ D z = (n : ℂ) * (2 * π) := fun z hz => by
    obtain ⟨n, hn⟩ := hD z hz
    refine ⟨n, ?_, hn⟩
    rw [hn, mul_div_cancel_right₀ _ hp]; simp
  have hI : Complex.I ∈ H := show (0:ℝ) < Complex.I.im by simp
  obtain ⟨n, hn, -⟩ := hNe _ hI
  have hdisc : DiscreteTopology (range ((↑) : ℤ → ℝ)) := Int.isClosedEmbedding_coe_real.isEmbedding.toHomeomorph.symm.isEmbedding.discreteTopology
  have hpre : IsPreconnected H := (convex_halfSpace_im_gt 0).isPreconnected
  refine ⟨n, ?_⟩
  have key : EqOn G (coverShift n ∘ F) half := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨m, hm, hm'⟩ := hNe z hz
    have h1 := hpre.constant_of_mapsTo (T := range ((↑) : ℤ → ℝ)) ⟨hdisc⟩ hN (fun y hy => by obtain ⟨k, hk, -⟩ := hNe y hy; exact ⟨k, hk.symm⟩) hz hI
    have h2 : m = n := by exact_mod_cast hm.symm.trans (h1.trans hn)
    subst h2
    have h3 := shift_of m (f1 z hz).1 (g1 z hz).1 hm'
    rw [(f1 z hz).2, (g1 z hz).2] at h3
    exact h3
  exact key.of_subset_closure cG ((N59_2Fin.continuous_coverShift n).comp_continuousOn cF) subset_closure Subset.rfl

/-- The lap of the old pole in the image of the chart of the copy. -/
def lapP (a : Arrival) (i : ℕ) : ℤ := a.index + shfV a i

theorem outF_eq (x : Sph) : outF a i Ψ x = coverShift (shfV a i) (Ψ (Rm a i x)) := by
  show coverShift _ (Ψ (Rm a i (exchange (exchange x)))) = _
  rw [N3_2.exchange_exchange]

theorem out_int (hu : u ∈ H) (n : ℤ) : coverOut u (lapAt n) = pole := by
  have h := shift_lap n 0
  rw [zero_add, lap_zero] at h
  rw [← h, coverOut_shift, N65_4Fin.out_pole hu]

theorem outF_lap (hS : StemGood u a S l) (hU : Unfold u a S l Ψ) : ∃ x ∈ closure half, outF a i Ψ x = lapAt (lapP a i) := by
  have hg := gap_ne (i := i) hS.slit.mid
  obtain ⟨x, hx⟩ := (Rm_mob hg).bij.2 pole
  refine ⟨x, ?_, ?_⟩
  · by_contra hn
    have h1 : closure half = Rm a i '' closure half := by
      have h2 : (Rm a i) '' closure half ⊆ closure half := image_subset_iff.2 (Rm_mob hg).closed
      refine Subset.antisymm ?_ h2
      have h3 : IsClosed (Rm a i '' closure half) := (isClosed_closure.isCompact.image_of_continuousOn (Rm_mob hg).cont.continuousOn).isClosed
      refine closure_minimal ?_ h3
      exact (Rm_mob hg).half.image_eq.symm.subset.trans (image_mono subset_closure)
    have h2 : pole ∈ Rm a i '' closure half := h1 ▸ frontier_subset_closure N17_2Far.pole_mem_frontier
    obtain ⟨y, hy, e⟩ := h2
    exact hn ((Rm_mob hg).bij.1 (e.trans hx.symm) ▸ hy)
  · rw [outF_eq, hx, hU.pole, shift_lap]; unfold lapP; push_cast; rfl

/-- **The lift of the chart of the copy is unique.** -/
theorem lift_uni (hu : u ∈ H) (hS : StemGood u a S l) (hU : Unfold u a S l Ψ) (cG : ContinuousOn G (closure half)) (mG : MapsTo G half half)
    (h : ∀ z ∈ H, coverOut u (G (pt z)) = a.stem.hydroChart (Rm a i (pt z))) (hp : ∃ x ∈ closure half, G x = lapAt (lapP a i)) :
    EqOn G (outF a i Ψ) (closure half) := by
  have hg := gap_ne (i := i) hS.slit.mid
  have hF := outF_strip hg hU
  have mF : MapsTo (outF a i Ψ) half half := fun x hx => region_sub hU (hF.1.1.1.2.2.1.mapsTo hx)
  have hc : ∀ q ∈ closure half, coverOut u (outF a i Ψ q) = a.stem.hydroChart (Rm a i q) := fun q hq => cht_out hg hU hq
  obtain ⟨n, hn⟩ := lift_shift hu hF.1.1.2 cG mF mG fun z hz => by rw [h z hz, hc _ (subset_closure ⟨z, hz, rfl⟩)]
  obtain ⟨x, hx, e⟩ := hp
  obtain ⟨y, hy, e'⟩ := outF_lap (i := i) hS hU
  have fin : ∀ q ∈ closure half, a.stem.hydroChart q = pole → q = pole := fun q hq hq' => by
    by_contra hne
    have h1 : pt (value q) = q := N4_5.pt_value' hne
    have h2 : 0 ≤ (value q).im := N59_2Fin.closure_half_im (by rw [h1]; exact hq)
    rw [← h1, hS.slit.f_pt h2] at hq'
    exact OnePoint.coe_ne_infty _ hq'
  have at_pole : ∀ q ∈ closure half, ∀ m : ℤ, outF a i Ψ q = lapAt m → Rm a i q = pole := fun q hq m hm =>
    fin _ ((Rm_mob hg).closed hq) (by rw [← hc q hq, hm, out_int hu])
  have h1 := hn hx
  rw [e, Function.comp_apply] at h1
  have h2 : outF a i Ψ x = lapAt ((lapP a i - n : ℤ) : ℝ) := N59_2Fin.shift_inj n (by rw [← h1, shift_lap]; congr 1; push_cast; ring)
  have h3 : x = y := (Rm_mob hg).bij.1 ((at_pole x hx _ h2).trans (at_pole y hy _ e').symm)
  rw [h3, e'] at h2
  have h4 : ((lapP a i : ℤ) : ℝ) = ((lapP a i - n : ℤ) : ℝ) := by rw [← lapOf_lap (lapP a i : ℤ), h2, lapOf_lap]
  have h5 : n = 0 := by
    have : lapP a i = lapP a i - n := by exact_mod_cast h4
    omega
  subst h5
  exact fun q hq => (hn hq).trans (shift_nil _)

end IGBlueprint.Lib.N69_2Fin
