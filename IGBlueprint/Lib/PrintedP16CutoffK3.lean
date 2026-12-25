import IGBlueprint.Lib.PrintedP16CutoffK2
import IGBlueprint.Lib.N74_1CollarBase

/-!
# Components cut off by the path: the good boundary points increase

`restDense`: the rest of the path is the closure of its part in the open disk, since the capacity
grows. `k3` is the piece `K3`. If `psi` extends across the circle at `Z`, its image fills a half
neighbourhood of the boundary value; this half neighbourhood contains no point of the rest of the
path, so by `restDense` the boundary value is off the rest.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.PrintedIV.Cutoff

open IGBlueprint.Lib
open IGBlueprint.Lib.N24_3Fin (hull_trace)
open IGBlueprint.Lib.N74_1Collar (V collar_with_norm)

theorem restDense : RestDense := by
  intro e S t hg ht
  rintro _ ⟨u, hu, rfl⟩
  by_contra hcl
  have hc : ContinuousOn (e.inward t).tip {u : ℝ≥0 | t + u ≤ S} := (hg.2.2.2 t ht.le).2.2.1
  obtain ⟨ε, hε, hP⟩ := Metric.mem_nhdsWithin_iff.1
    (hc u hu (isClosed_closure.isOpen_compl.mem_nhds hcl))
  have hu' : (u : ℝ) ≤ S - t := by
    have : t + (u : ℝ) ≤ S := hu
    linarith
  set v₁ : ℝ := max 0 (u - ε / 2) with hv₁
  set v₂ : ℝ := min (S - t) (u + ε / 2) with hv₂
  have hv : v₁ < v₂ := by
    have := u.2
    refine max_lt (lt_min (by linarith) (by positivity)) (lt_min (by linarith) (by linarith))
  have h0 : 0 ≤ v₁ := le_max_left _ _
  have hS : t + v₂ ≤ S := by linarith [min_le_left (S - t) (u + ε / 2)]
  -- between the two times the tip stays on the circle
  have hcirc : ∀ r ∈ Icc v₁ v₂, e.η (t + r) ∈ e.trace t := fun r hr => by
    have hr0 : 0 ≤ r := h0.trans hr.1
    have hrc : (r.toNNReal : ℝ) = r := Real.coe_toNNReal _ hr0
    have hrS : t + (r.toNNReal : ℝ) ≤ S := by rw [hrc]; linarith [hr.2]
    have hd : r.toNNReal ∈ ball u ε := by
      rw [mem_ball, NNReal.dist_eq, hrc, abs_lt]
      constructor
      · linarith [le_max_right 0 ((u : ℝ) - ε / 2), hr.1]
      · linarith [min_le_right (S - t) ((u : ℝ) + ε / 2), hr.2]
    obtain ⟨h1, -, h3⟩ := tip_facts hg hrS
    have h4 : ‖(e.inward t).tip r.toNNReal‖ = 1 := by
      refine le_antisymm h1 (le_of_not_gt fun h5 => ?_)
      exact hP ⟨hd, hrS⟩ (subset_closure ⟨mem_image_of_mem _ hrS, mem_D.2 h5⟩)
    rw [← hrc, ← h3]
    exact (hull_trace hg ht.le).F_circle h4
  have htr : e.trace (t + v₂) = e.trace (t + v₁) := by
    refine Subset.antisymm ?_ (N21_3.trace_mono e (by linarith))
    rintro x (rfl | ⟨r, hr, rfl⟩)
    · exact mem_insert _ _
    · rcases le_or_gt r (t + v₁) with h | h
      · exact mem_insert_of_mem _ ⟨r, h, rfl⟩
      · have h1 := hcirc (r - t) ⟨by linarith, by linarith [mem_Iic.1 hr]⟩
        rw [add_sub_cancel] at h1
        exact N21_3.trace_mono e (by linarith) h1
  have h1 := N24_3Fin.capOf_trace hg hS
  rw [htr, N24_3Fin.capOf_trace hg (by linarith : t + v₁ ≤ S)] at h1
  linarith

theorem collar_point (u r : ℝ) : V u u r = ball (cis u) r := by simp [V]

/-- Where `psi` extends across the circle, its value is off the rest of the path. -/
theorem AtCut.off_rest {e : PlaneRay} {F : ℂ → ℂ} {S t : ℝ} (h : AtCut e F S) (ht : t < S) {u : ℝ}
    {N : Set ℂ} {G : ℂ → ℂ} (hN : IsOpen N) (hu : cis u ∈ N) (hG : DifferentiableOn ℂ G N)
    (hE : EqOn G (psi e F t) (N ∩ D)) (hG1 : ∀ x ∈ N ∩ circle, G x ∈ circle) :
    G (cis u) ∉ rest e t S := by
  obtain ⟨r, hr, hrN⟩ := Metric.isOpen_iff.1 hN _ hu
  have h2 : 2 * (r / 2) = r := by ring
  obtain ⟨Ψ, hΨd, hΨi, hΨe, hΨn⟩ := collar_with_norm (T := psi e F t) (α := u) (β := u)
    (δ := r / 2) (half_pos hr) ((h.psi_diff ht).mono inter_subset_left)
    (fun x hx => mem_D.2 (h.psi_mem ht hx.1).1.1) ((h.psi_inj ht).mono inter_subset_left)
    (fun x hx => (h.psi_mem ht hx.1).1.2) fun W hW hWV => by
      rw [h2, collar_point] at hWV
      have hWc : W ∈ circle := mem_sphere_zero_iff_norm.2 hW
      exact ⟨G W, mem_sphere_zero_iff_norm.1 (hG1 W ⟨hrN hWV, hWc⟩),
        tendsto_ext hN hG hE (hrN hWV)⟩
  rw [collar_point] at hΨd hΨi hΨe hΨn
  have huB : cis u ∈ ball (cis u) (r / 2) := mem_ball_self (half_pos hr)
  have := neBot_circle (cis_on_circle u)
  have hval : Ψ (cis u) = G (cis u) := tendsto_nhds_unique
    (tendsto_ext isOpen_ball hΨd (fun x hx => hΨe ⟨hx.2, hx.1⟩) huB) (tendsto_ext hN hG hE hu)
  have hO : IsOpen (Ψ '' ball (cis u) (r / 2)) := N24_3Fin.isOpen_image isOpen_ball hΨd hΨi
  intro hmem
  obtain ⟨_, ⟨x, hx, rfl⟩, hxr, hxD⟩ := mem_closure_iff.1 (restDense e S t h.1 ht hmem) _ hO
    ⟨cis u, huB, hval⟩
  have hx1 : ‖x‖ < 1 := by
    have h3 := mem_D.1 hxD
    rcases lt_trichotomy ‖x‖ 1 with h4 | h4 | h4
    · exact h4
    · exact absurd ((hΨn x hx).2.1 h4) h3.ne
    · exact absurd ((hΨn x hx).2.2 h4) h3.not_gt
  have hxD' : x ∈ D := mem_D.2 hx1
  have hΨx : Ψ x = psi e F t x := hΨe ⟨hxD', hx⟩
  obtain ⟨w, hw, hwe⟩ := ((k2 e F S t h ht).2.2.2.1 _ hxD).1 hxr
  obtain ⟨⟨h5, h6⟩, h7⟩ := h.psi_mem ht hxD'
  rw [hΨx, ← N24_3Fin.mapOf_trace h.1 ht.le,
    (hull_trace h.1 ht.le).mapOf_eq h5.le h6, h7] at hwe
  have hwF : w = F x := OnePoint.coe_injective hwe
  obtain ⟨-, V', hV, hF, -⟩ := h
  have hxV : F x ∈ V' := hF.2.2.2 ▸ mem_image_of_mem F hxD'
  obtain ⟨⟨z, -, hVz⟩, -⟩ := hV
  exact (hVz ▸ connectedComponentIn_subset _ _ : V' ⊆ e.outside S) hxV (hwF ▸ hw)

theorem k3 : K3 := by
  intro e F S t t' h htt ht' Z hZ
  obtain ⟨hZc, N, G, hN, hZN, hG, hE, hG1, -⟩ := hZ
  have ht := htt.trans_lt ht'
  obtain ⟨r, hr, hrN⟩ := Metric.isOpen_iff.1 hN _ hZN
  obtain ⟨N', G', hN', hZN', hG', hE', hG1'⟩ := h.extend ht' hZc hr fun W hW => by
    have h1 := mem_sphere_zero_iff_norm.1 (hG1 W ⟨hrN hW.2, hW.1⟩)
    rw [← h.back ht hW.1 h1 (tendsto_ext hN hG hE (hrN hW.2))]
    exact N21_3.trace_mono e htt ((hull_trace h.1 ht.le).F_circle h1)
  refine ⟨hZc, N', G', hN', hZN', hG', hE', hG1', ?_⟩
  obtain ⟨u, rfl⟩ : ∃ u : ℝ, cis u = Z := by
    refine ⟨Z.arg, ?_⟩
    have h1 := Complex.norm_mul_exp_arg_mul_I Z
    rwa [mem_sphere_zero_iff_norm.1 hZc, Complex.ofReal_one, one_mul] at h1
  exact h.off_rest ht' hN' hZN' hG' hE' hG1'

end IGBlueprint.PrintedIV.Cutoff
