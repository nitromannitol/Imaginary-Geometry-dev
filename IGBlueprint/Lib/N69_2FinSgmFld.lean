import IGBlueprint.Lib.N69_2FinSgmGeo
import IGBlueprint.Lib.N69_2FinStaChr
import IGBlueprint.Lib.N69_2FinStaFld
import IGBlueprint.Lib.N69_2FinStaSmp
import IGBlueprint.Lib.N69_2FinStaLen
import IGBlueprint.Lib.N69_2FinFld
import IGBlueprint.Lib.N69_1FinCll

/-!
# Node 69.2, `SeamGerm`: the walk of the first copy is the crossing of a lens

**`seam_smp`**: at the seam the outward half-plane of the first copy is a half disc in a lens of the lower wall; the field of the copy is the field of the lens, up to a constant;
so the first sample `c₁` of the left walk runs, in the logarithmic coordinate, along the line of the upper wall.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N69_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N28_4Fin (sd)
open IGBlueprint.Lib.N29_5Fin (lineArc pk lt)
open IGBlueprint.Lib.N29_8Geo (il il_mono il_lt Pair)
open IGBlueprint.Lib.N69_1Fin (ctr sd_A)
open IGBlueprint.Lib.N59_2Fin (hf)
open IGBlueprint.Lib.N62_8Fin (Sample Rigid Reads cap_pts)
open IGBlueprint.Lib.N42_1Fin (turnW)
open InteractingSLE.R16 (IsRealBoundaryConformal)

variable {K : ℝ} {a : Arrival} {Ψ : SphereMap} {u : ℂ} {k : ℤ} {S : Curve} {l : ℝ} {δ : ℝ} {q : ℂ} {s t : ℝ} {C : Set Sample} {e₁ e₂ : PlaneRay}

/-- The field of the first copy on a half disc. -/
theorem fld_first (hz : N62_7Fin.Slit a.stem a.z a.x a.port a.seam) (r c : ℝ) :
    restrictField (hCap r) (shift (ofV a 0) c) =
      shift (coordField (hCap r) (hf a.stem ∘ localCoord (Rm a 0)) (fun z => a.stem.hydroArg (localCoord (Rm a 0) z) + alp a 0 z) (chi a.k) a.h) c := by
  have hg := gap_ne (i := 0) hz.mid
  have hc := Conf_comp (hf_conf hz) (mob_conf (Rm_mob hg))
  rw [N21_2.restrict_shift (N62_8Fin.hCap_sub r), show ofV a 0 = shift (outV a 0) (-(a.θ * chi a.k)) from rfl, out_plain hz hg]
  congr 1
  exact N21_2.restrictField_pullAdd (U := hWin) (V := hWin) (N62_8Fin.hCap_sub r) hc.hol hc.inj hc.maps (continuousOn_const.mul (beta_cont hz hg)) a.h

/-- A smaller half disc. -/
theorem rbc_small {φ : ℂ → ℂ} {x r r' : ℝ} (h : IsRealBoundaryConformal φ x r) (hr : r' ≤ r) : IsRealBoundaryConformal φ x r' := by
  have hs : ball (x : ℂ) r' ⊆ ball (x : ℂ) r := ball_subset_ball hr
  exact ⟨h.1.mono (inter_subset_inter_right _ hs), h.2.1.mono (inter_subset_inter_right _ hs), fun z hz => h.2.2.1 z (hs hz),
    fun z hz => h.2.2.2.1 ⟨hz.1, hs hz.2⟩, h.2.2.2.2.mono (inter_subset_inter_right _ hs)⟩

/-- The two words have the same weights at the source. -/
theorem open_eq (hK : narrow K) (ha : a.k = dual K) (hz : N62_7Fin.Slit a.stem a.z a.x a.port a.seam) (hθ : a.θ = Side.right.θ) (hb : (stp a 0).valid) :
    N62_4.openingWord (turnW (dual K) ((stp a 0).word (dual K) 0 0) Side.left.θ) = N62_4.openingWord (coneWord (sd (dual K)) (π * (sd (dual K)).σ)) := by
  have hk : flowing (dual K) := N19_1Cor.dual_flow hK.1
  have hw := zero_wts (ha.symm ▸ hk) hz hθ hb
  rw [ha] at hw
  have h1 : (sd (dual K)).r = 2 * π * chi (dual K) := N29_11Fin.sd_r hk
  unfold N62_4.openingWord coneWord
  rw [hw .left, hw .right, N5_3Fin.cum_adjacent _ _ _ le_rfl, N5_3Fin.cum_adjacent _ _ _ le_rfl]
  show Word.adjacent _ _ = Word.adjacent (((sd (dual K)).r - π * chi (dual K)) / lam (dual K) - 2) (π * chi (dual K) / lam (dual K) - 2)
  rw [h1]; congr 3; ring

theorem lt_lt {x y : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (hy : y ∈ Ioo (0 : ℝ) 1) (h : x < y) : lt x < lt y := by
  rw [← il_mono.lt_iff_lt, il_lt hx, il_lt hy]; exact h

/-- **The first sample runs along the upper wall.** -/
theorem seam_smp (hK : narrow K) (hu : u ∈ H) (hS : StemGood u a S l) (hU : Unfold u a S l Ψ) (ha : a.k = dual K) (hθ : a.θ = Side.right.θ) (hb : (stp a 0).valid)
    {x : WPField (sd (dual K)).r} (hP : Pair (sd (dual K)) (π / 2) (3 * π / 2) e₁ e₂) (hD : Dsc u k a Ψ e₁.tipLog δ q s t)
    (hlen : ∀ j : Lens, j.based (sd (dual K)) (π / 2) e₁.sequence → j.scaled → (coneWord (sd (dual K)) (π * (sd (dual K)).σ),
      (j.transit (sd (dual K)) (3 * π / 2) e₂.sequence, j.field (sd (dual K)) (3 * π / 2) (sectorField (sd (dual K)) x))) ∈ C) {V : Window} {c : ℝ}
    (hA : AgrW (sd (dual K)).r (ctr u) c V a.h x.rep) (hy : coverOut u (Ψ (realPt a.seam)) ∈ pt '' points V) (hR : Rigid (dual K) C)
    (hC : ∀ p ∈ C, Reads (dual K) p.1 p.2.2) {c₁ : Curve}
    (h₁ : (turnW (dual K) ((stp a 0).word (dual K) 0 0) Side.left.θ, (c₁, shift (ofV a 0) (Side.left.θ * chi (dual K)))) ∈ C) :
    ∃ t₀ ∈ Ioo (0 : ℝ) 1, ∃ τ : ℝ → ℝ, StrictMonoOn τ (Ioc 0 t₀) ∧ ∀ v ∈ Ioc 0 t₀, (∃ z ∈ tipped δ, c₁.run v = pt z) ∧
      lk u k (fst a Ψ (c₁.run v)) = e₂.tipLog (τ v) := by
  obtain ⟨j, hj, hjs, hjm, hje, hjr⟩ := half_lens hP hD.pos hD.cont hD.off hD.right hD.left hD.lim hD.sI hD.sq hD.tI hD.tq hD.next
  have hv : j.valid := hj.1.1
  have hL := (N29_7Fin.exists_cellmap hP.old _ _ hj.1).1
  obtain ⟨P, r, hr, hrδ, hPc, hP0, hPm⟩ := lens_germ hv hL hD.pos hD.cont (fz_diff hS hU hu δ) (fz_inj hS hU hu δ) hjm hjr hD.lim hje
  have hz := hS.slit
  have hg := gap_ne (i := 0) hz.mid
  set F := hf a.stem ∘ localCoord (Rm a 0) with hF
  have hinj := (N29_7Fin.slit_of_partition hP.old _ _ hP.part hj.1).2
  -- a smaller half disc
  have h0 := fst_cover_cont hS hU 0 (show (0 : ℝ) ≤ (0 : ℂ).im by simp)
  change Tendsto _ _ (𝓝 (coverOut u (fst a Ψ (pt 0)))) at h0
  rw [fst_zero hS] at h0
  have hVo : pt '' points V ∈ 𝓝 (coverOut u (Ψ (realPt a.seam))) := (OnePoint.isOpenEmbedding_coe.isOpenMap _ V.isOpen).mem_nhds hy
  obtain ⟨r₁, hr₁, hball⟩ := Metric.mem_nhdsWithin_iff.1 (h0 hVo)
  set ρ := min r r₁ with hρ
  have hρ0 : 0 < ρ := lt_min hr hr₁
  have hPc' : IsRealBoundaryConformal P 0 ρ := rbc_small hPc (min_le_left _ _)
  have hdisk : ∀ z ∈ points (hCap ρ), z ∈ H ∧ ‖z‖ < ρ ∧ z ≠ 0 := fun z hz' => by
    rw [cap_pts] at hz'
    exact ⟨hz'.1, mem_ball_zero_iff.1 hz'.2, fun h => by rw [h] at hz'; exact lt_irrefl (0 : ℝ) hz'.1⟩
  have hFV : MapsTo F (points (hCap ρ)) (points V) := fun z hz' => by
    obtain ⟨g1, g2, -⟩ := hdisk z hz'
    obtain ⟨w, hw, e⟩ := hball ⟨mem_ball_zero_iff.2 (g2.trans_le (min_le_right _ _)), show 0 ≤ z.im from le_of_lt g1⟩
    have e' : pt w = pt (F z) := e.trans (fst_cover_H hS hU g1)
    rw [← OnePoint.coe_injective e']; exact hw
  have hFe : ∀ z ∈ points (hCap ρ), F z = j.project (P z) + ctr u := fun z hz' => by
    obtain ⟨g1, g2, g3⟩ := hdisk z hz'
    have h1 : j.liftMap (P z) = Fz u k a Ψ z := (hPm z (le_of_lt g1) (g2.trans_le (min_le_left _ _)) g3).2
    have h2 := lk_cover (k := k) hu (fst_half hS hU g1)
    rw [fst_cover_H hS hU g1] at h2
    show F z = Complex.exp (j.liftMap (P z)) + ctr u
    rw [h1, add_comm]; exact OnePoint.coe_injective h2
  have hPd : DifferentiableOn ℂ P (points (hCap ρ)) := by rw [cap_ball, inter_comm]; exact hPc'.1
  have hPi : InjOn P (points (hCap ρ)) := by rw [cap_ball, inter_comm]; exact hPc'.2.2.2.2
  have hPH : MapsTo P (points (hCap ρ)) H := by rw [cap_ball, inter_comm]; exact hPc'.2.2.2.1
  have hsubH : points (hCap ρ) ⊆ H := fun z hz' => (hdisk z hz').1
  have hβ := slit_arg hz hg
  obtain ⟨n, hn⟩ := N40_4Fin.sector_shift (sd (dual K)) x
  obtain ⟨α, hα, e, he⟩ := fld_half (q := dual K) hv hinj (sd_A (N19_1Cor.dual_flow hK.1).1) rfl rfl ⟨hβ.1.mono hsubH, fun z hz' => hβ.2 z (hsubH hz')⟩ hPd hPi hPH hFe hFV hA
    (3 * π / 2) (n * (sd (dual K)).r)
  rw [← hn] at he
  have hfield := fld_first hz ρ (Side.left.θ * chi (dual K))
  rw [ha, he, N25_2Pin.shift_shift] at hfield
  obtain ⟨t₀, ht₀, σ, s0, sc, sm, sI, hrun, -⟩ := germ_go hR hC h₁ (hlen j hj hjs) (open_eq hK ha hz hθ hb) hρ0 hPc' hP0 hα hfield
  obtain ⟨T₀, T₁, χ, Tr⟩ := Pair.trip hP hj.1
  have hb2 : (sheets (sd (dual K)) (3 * π / 2) e₂.sequence 0).pos = e₂.tipLog := Tr.pos
  have hσ : ∀ v ∈ Ioc 0 t₀, σ v ∈ Ioo (0 : ℝ) 1 := fun v hv' =>
    ⟨s0 ▸ sm ⟨le_rfl, ht₀.1.le⟩ ⟨hv'.1.le, hv'.2⟩ hv'.1, (sI ⟨hv'.1.le, hv'.2⟩).2⟩
  have hχ : ∀ v ∈ Ioc 0 t₀, χ (σ v) ∈ Ioo (0 : ℝ) 1 := fun v hv' =>
    have h := Tr.chi_mem (hσ v hv')
    ⟨Tr.t0.trans_lt h.1, h.2.trans_le Tr.t1⟩
  refine ⟨t₀, ht₀, fun v => lt (χ (σ v)), fun v hv' w hw h => ?_, fun v hv' => ?_⟩
  · exact lt_lt (hχ v hv') (hχ w hw) (Tr.trav.mono (Ioo_subset_Icc_self (hσ v hv')) (Ioo_subset_Icc_self (hσ w hw)) (sm ⟨hv'.1.le, hv'.2⟩ ⟨hw.1.le, hw.2⟩ h))
  · obtain ⟨z, g1, g2, g3, g4⟩ := hrun v ⟨hv'.1.le, hv'.2⟩
    have h1 : (value ∘ (j.traversal (sheets (sd (dual K)) (3 * π / 2) e₂.sequence 0).packedLine).run) (σ v) = P z := by
      show value ((j.transit (sd (dual K)) (3 * π / 2) e₂.sequence).run (σ v)) = _
      rw [g4]; rfl
    have hz0 : z ≠ 0 := fun h => by
      have h2 := (Tr.trav.mem _ (hσ v hv')).2
      rw [h1, h, hP0] at h2; exact h2 rfl
    have hzr : ‖z‖ < r := g2.trans_le (min_le_left _ _)
    refine ⟨⟨z, ⟨⟨g1, hzr.trans_le hrδ⟩, hz0⟩, g3⟩, ?_⟩
    have h3 := Tr.trav.lift _ (hσ v hv')
    rw [h1, hb2, (hPm z g1 hzr hz0).2] at h3
    rw [g3]; exact h3

end IGBlueprint.Lib.N69_2Fin
