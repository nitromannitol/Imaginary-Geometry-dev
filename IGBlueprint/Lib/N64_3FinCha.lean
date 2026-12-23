import IGBlueprint.Lib.N64_3FinDefs
import IGBlueprint.Lib.N52_1FinLawSide
import IGBlueprint.Lib.N41_1FinDefs
import IGBlueprint.Lib.N34_5FinDskId

/-!
# Node 64.3: the chart of the cell in the outward half-plane (`chartStep`, `shoreStep`)
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N64_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N51_1Fin.Tre (Ck kk KK)
open IGBlueprint.Lib.N51_1Fin.Krn (tt tt_cont tt_arg uns_eq)
open IGBlueprint.Lib.N49_1Fin (argOf_pos)
open IGBlueprint.Lib.N49_1Fin.Cu (isOpen_H)

theorem ne_zero_H {z : ℂ} (hz : z ∈ H) : z ≠ 0 := fun h => by rw [h] at hz; exact lt_irrefl (0:ℝ) hz

theorem neg_inv_mem {u : ℂ} (hu : u ∈ H) : -u⁻¹ ∈ H := by
  show 0 < (-u⁻¹).im
  rw [Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
  exact div_pos hu (Complex.normSq_pos.2 (ne_zero_H hu))

theorem arg_inv_H {z : ℂ} (hz : z ∈ H) : (-z⁻¹).arg = π - z.arg := by
  have h0 : 0 < z.im := hz
  have h1 : (z⁻¹).im < 0 := by
    rw [Complex.inv_im]; exact div_neg_of_neg_of_pos (neg_lt_zero.2 h0) (Complex.normSq_pos.2 (ne_zero_H hz))
  rw [Complex.arg_neg_eq_arg_add_pi_of_im_neg h1, Complex.arg_inv, ite_eq_right]
  · ring
  · intro h
    exact h0.ne' (Complex.arg_eq_pi_iff.1 h).2

theorem arg_cont : ContinuousOn Complex.arg H := fun z hz =>
  (Complex.continuousAt_arg (Or.inr (show (0 : ℝ) < z.im from hz).ne')).continuousWithinAt

theorem argOf_arg {z : ℂ} (hz : z ≠ 0) : ArgOf z.arg z := ⟨hz, by unfold cis; exact (Complex.norm_mul_exp_arg_mul_I z).symm⟩

theorem chartStep : ChartStep := by
  intro d h
  set W := (Fusion.r d).W with hW
  set t := Fusion.time d with ht
  have hc : Fusion.chart d = KK d.u W t := rfl
  have hE := h.extended
  have hm : ∀ z ∈ H, Fusion.chart d (pt z) = pt (kk d.u W t z) := fun z hz => h.K_pt hz
  have ho : ∀ z ∈ H, outChart d (pt z) = pt (-(kk d.u W t z)⁻¹) := fun z hz => by
    show exchange (Fusion.chart d (pt z)) = _
    rw [hm z hz, N33_1Fin.exchange_pt (ne_zero_H (h.k_mem hz))]
  have hl : ∀ z ∈ H, localCoord (outChart d) z = -(kk d.u W t z)⁻¹ := fun z hz => by
    show value (outChart d (pt z)) = _
    rw [ho z hz]; rfl
  have hkd : ∀ z ∈ H, HasDerivAt (kk d.u W t) (deriv (kk d.u W t) z) z := fun z hz =>
    ((h.k_diff z hz).differentiableAt (isOpen_H.mem_nhds hz)).hasDerivAt
  have hod : ∀ z ∈ H, HasDerivAt (localCoord (outChart d)) (deriv (kk d.u W t) z * ((-(kk d.u W t z)⁻¹) * (-(kk d.u W t z)⁻¹))) z := fun z hz => by
    have h1 := ((hkd z hz).inv (ne_zero_H (h.k_mem hz))).neg
    refine (h1.congr_of_eventuallyEq (eventually_of_mem (isOpen_H.mem_nhds hz) hl)).congr_deriv ?_
    field_simp
  have hmaps : outChart d '' half ⊆ half := by
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    rw [ho z hz]; exact ⟨_, neg_inv_mem (h.k_mem hz), rfl⟩
  have hcont : ContinuousOn (outChart d) (closure half) := N17_2Rev.continuous_exchange.comp_continuousOn h.K_cont
  have hinj : InjOn (outChart d) half := fun x hx y hy e => h.K_image.injOn hx hy (N7_1C.exchange_injective e)
  have himg : outChart d '' half = pt '' ((fun z => localCoord (outChart d) z) '' H) := by
    rw [image_image]
    show outChart d '' (pt '' H) = _
    rw [image_image]
    exact image_congr fun z hz => by rw [ho z hz, hl z hz]
  have hH := N1_2.isRegion_half
  have hdiff : DifferentiableOn ℂ (localCoord (outChart d)) H := fun z hz => (hod z hz).differentiableAt.differentiableWithinAt
  have hinj' : InjOn (localCoord (outChart d)) H := fun z hz w hw e => by
    rw [hl z hz, hl w hw] at e
    exact h.k_inj hz hw (inv_injective (neg_injective e))
  refine ⟨h.K_cont, ?_, h.K_centre, hcont, ⟨hH, ⟨?_, hH.2.image _ (hcont.mono subset_closure)⟩, hinj.bijOn_image, hcont.mono subset_closure, ?_⟩,
    hmaps, ⟨?_, ?_⟩, ?_, ?_⟩
  · rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    rw [hm z hz]; exact ⟨_, h.k_mem hz, rfl⟩
  · rw [himg]
    exact OnePoint.isOpenEmbedding_coe.isOpenMap _ (SmallGammaGeodesics.CC.isOpen_image_conf isOpen_H hdiff hinj')
  · rintro z ⟨w, hw, e⟩ -
    obtain rfl : w = z := OnePoint.coe_injective e
    exact (hod w hw).differentiableAt
  · refine (tt_cont h).add (continuousOn_const.mul (arg_cont.comp hdiff.continuousOn fun z hz => ?_))
    rw [hl z hz]; exact neg_inv_mem (h.k_mem hz)
  · intro z hz
    rw [(hod z hz).deriv]
    have h0 : -(kk d.u W t z)⁻¹ ≠ 0 := ne_zero_H (neg_inv_mem (h.k_mem hz))
    have h1 := N49_1Fin.ArgOf.mul' (tt_arg h hz) (N49_1Fin.ArgOf.mul' (argOf_arg h0) (argOf_arg h0))
    rw [← two_mul, ← hl z hz] at h1
    rw [← hl z hz]; exact h1
  · show exchange (Fusion.chart d (pt Complex.I)) = _
    rw [show Fusion.chart d (pt Complex.I) = pt d.u from h.K_centre, N33_1Fin.exchange_pt (ne_zero_H h.u)]
  · set k := dual d.K with hk
    have hchi : chi d.K = -chi k := by
      rcases lt_or_ge 0 d.K with h0 | h0
      · rw [hk, N41_1Fin.chi_dual h0, neg_neg]
      · have h1 : 16 / d.K ≤ 0 := div_nonpos_of_nonneg_of_nonpos (by norm_num) h0
        show 2 / √d.K - √d.K / 2 = -(2 / √(16 / d.K) - √(16 / d.K) / 2)
        rw [Real.sqrt_eq_zero_of_nonpos h0, Real.sqrt_eq_zero_of_nonpos h1]; norm_num
    have hinv : DifferentiableOn ℂ (fun z : ℂ => -z⁻¹) H := (differentiableOn_id.inv fun z hz => ne_zero_H hz).neg
    have hii : InjOn (fun z : ℂ => -z⁻¹) H := fun z _ w _ e => inv_injective (neg_injective e)
    have k1 := N4_6FieldCompose.pullAdd_comp (U := hWin) (V := hWin) (W := hWin) (f := fun z => -z⁻¹) (g := localCoord (outChart d))
      (a := fun z => chi k * (2 * z.arg - π)) (b := fun z => -chi k * outLift d z) hinv hii (fun z hz => neg_inv_mem hz)
      (continuousOn_const.mul ((continuousOn_const.mul arg_cont).sub continuousOn_const)) hdiff hinj'
      (fun z hz => by show _ ∈ H; rw [hl z hz]; exact neg_inv_mem (h.k_mem hz))
      (continuousOn_const.mul ((tt_cont h).add (continuousOn_const.mul (arg_cont.comp hdiff.continuousOn fun z hz => by
        show _ ∈ H; rw [hl z hz]; exact neg_inv_mem (h.k_mem hz))))) (-d.g)
    have k2 : ContinuousOn (fun z => -chi k * tt W t z) H := continuousOn_const.mul (tt_cont h)
    have k3 := N21_2Fin.pullAdd_shift (U := hWin) (V := hWin) (f := kk d.u W t) (g := fun z => -chi k * tt W t z)
      (g' := fun z => -chi k * tt W t z - π * chi k) h.k_diff h.k_inj (fun z hz => h.k_mem hz) k2 0 (π * chi k) (fun _ _ => rfl) (-d.g)
    have h0 : shift (-d.g) 0 = -d.g := N25_2.fld_ext fun φ => by rw [N25_2Pin.shift_apply, zero_mul, add_zero]
    rw [h0, zero_sub] at k3
    have k4 : Fusion.unsigned d = pullAdd hWin (kk d.u W t) (fun z => -chi k * tt W t z) (-d.g) := by
      rw [N34_5FinDsk.pull_neg (U := hWin) (V := hWin) h.k_diff h.k_inj (fun z hz => h.k_mem hz) k2, uns_eq h, hchi]
      congr 1
      exact N14_1.pullAdd_congrOn (fun _ _ => rfl) (fun z _ => by ring) _
    rw [k4, ← k3]
    refine Eq.trans (N14_1.pullAdd_congrOn (fun z hz => ?_) (fun z hz => ?_) _) k1.symm
    · show kk d.u W t z = -(localCoord (outChart d) z)⁻¹
      rw [hl z hz, inv_neg, inv_inv, neg_neg]
    · show -chi k * tt W t z - π * chi k = chi k * (2 * (localCoord (outChart d) z).arg - π) + -chi k * (tt W t z + 2 * (localCoord (outChart d) z).arg)
      ring

/-- **Almost no boundary point goes to the boundary or to the tip.** -/
theorem shoreStep : ShoreStep := by
  intro d B hcell ⟨hm, _, _, h1, _⟩
  have hE : Extended (Fusion.chart d) half (Fusion.cell d) := hm.2.1
  have hsub : ∀ x : ℝ, Fusion.chart d (realPt x) ∉ half → Fusion.chart d (realPt x) ∈ frontier (Fusion.cell d) ∩ frontier half := fun x hx => by
    have hcl : Fusion.chart d (realPt x) ∈ closure (Fusion.cell d) := by
      rw [← hE.1.2.2.1.image_eq]
      have h3 := frontier_subset_closure (N17_2Far.pt_real_mem x)
      exact ((hE.2 _ h3).mono subset_closure).mem_closure_image h3
    rw [N17_2Far.isOpen_half.frontier_eq, hE.1.2.1.1.frontier_eq]
    exact ⟨⟨hcl, fun h => hx (hcell h)⟩, closure_mono hcell hcl, hx⟩
  refine measure_mono_null (t := {x : ℝ | Fusion.chart d (realPt x) ∈ frontier (Fusion.cell d) ∩ frontier half} ∪
    {x : ℝ | Fusion.chart d (realPt x) = (Fusion.past d).finish ∧ (Fusion.past d).finish ∈ half}) (fun x hx => ?_) (measure_union_null h1 ?_)
  · by_cases h2 : Fusion.chart d (realPt x) ∈ half
    · have h3 : Fusion.chart d (realPt x) = (Fusion.past d).finish := by_contra fun h3 => hx ⟨h2, h3⟩
      exact Or.inr ⟨h3, h3 ▸ h2⟩
    · exact Or.inl (hsub x h2)
  · by_cases h2 : (Fusion.past d).finish ∈ half
    · obtain ⟨y, hy, e⟩ := h2
      refine measure_mono_null (fun x hx => hx.1.trans e.symm) (N52_1Fin.point_null hE (S := pt ⁻¹' Fusion.cell d) (z := y) ?_ fun h4 => ?_)
      · intro p hp
        obtain ⟨z, -, rfl⟩ := hcell hp
        exact ⟨z, hp, rfl⟩
      · have h5 : pt y ∉ (Fusion.past d).trace := fun h6 => (connectedComponentIn_subset _ _ h4).2 h6
        exact h5 (e ▸ ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩)
    · simp [h2]

end IGBlueprint.Lib.N64_3Fin
