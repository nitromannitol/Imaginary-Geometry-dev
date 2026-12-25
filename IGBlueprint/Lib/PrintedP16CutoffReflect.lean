import IGBlueprint.Lib.PrintedP16CutoffStatements
import IGBlueprint.Lib.N4_1BVReflect
import IGBlueprint.Lib.N24_3FinLoss
import IGBlueprint.Lib.N24_3FinTopo

/-!
# Extension of a disk map across the circle, and boundary points of a component

`extend_of_norm`: a holomorphic function without zeros in the disk near a point of the circle, whose
modulus tends to one there, extends across the circle. `boundary_mem`: a disk map onto a component
sends the circle into the boundary set. `norm_psi_tendsto`: the chart map has modulus tending to one
where the boundary value lies on the old path.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.PrintedIV.Cutoff

open IGBlueprint.Lib
open IGBlueprint.Lib.N24_3Fin (hull_trace ray_trace)

theorem norm_cis_one (u : ℝ) : ‖cis u‖ = 1 := N24_3Fin.norm_cis' u

theorem cis_on_circle (u : ℝ) : cis u ∈ circle := mem_sphere_zero_iff_norm.2 (norm_cis_one u)

theorem mem_D {x : ℂ} : x ∈ D ↔ ‖x‖ < 1 := mem_ball_zero_iff

theorem circle_subset_closure : circle ⊆ closure D := fun x hx => by
  rw [N24_3Fin.closure_D]; exact sphere_subset_closedBall hx

theorem neBot_circle {Z : ℂ} (hZ : Z ∈ circle) : (𝓝[D] Z).NeBot :=
  mem_closure_iff_nhdsWithin_neBot.1 (circle_subset_closure hZ)

/-- The exponential chart of the disk near the circle. -/
def expI (w : ℂ) : ℂ := Complex.exp (w * Complex.I)

theorem norm_expI (w : ℂ) : ‖expI w‖ = Real.exp (-w.im) := by
  rw [expI, Complex.norm_exp]; simp

theorem continuous_expI : Continuous expI := by unfold expI; fun_prop

theorem expI_ofReal (u : ℝ) : expI u = cis u := rfl

theorem expI_mem_D {w : ℂ} (hw : 0 < w.im) : expI w ∈ D := by
  rw [mem_D, norm_expI]
  exact (Real.exp_lt_exp.2 (by linarith : -w.im < 0)).trans_eq Real.exp_zero

theorem extend_of_norm {g : ℂ → ℂ} {u r : ℝ} (hr : 0 < r)
    (hg : DifferentiableOn ℂ g (D ∩ ball (cis u) r)) (h0 : ∀ x ∈ D ∩ ball (cis u) r, g x ≠ 0)
    (hlim : ∀ Z ∈ circle ∩ ball (cis u) r, Tendsto (fun x => ‖g x‖) (𝓝[D] Z) (𝓝 1)) :
    ∃ (N : Set ℂ) (G : ℂ → ℂ), IsOpen N ∧ cis u ∈ N ∧ DifferentiableOn ℂ G N ∧
      EqOn G g (N ∩ D) ∧ ∀ x ∈ N ∩ circle, ‖G x‖ = 1 := by
  obtain ⟨d, hd, hdr⟩ := Metric.isOpen_iff.1 (isOpen_ball.preimage continuous_expI) (u : ℂ)
    (show expI u ∈ ball (cis u) r from mem_ball_self hr)
  have hE : DifferentiableOn ℂ expI (ball (u : ℂ) d ∩ QuantumZipper.H) := by
    unfold expI; fun_prop
  obtain ⟨G, hG, hGe, hGn⟩ := N4_1BVReflect.disk_extension_of_norm_limit (g := g ∘ expI) hd
    (hg.comp hE fun w hw => ⟨expI_mem_D hw.2, hdr hw.1⟩)
    (fun w hw => h0 _ ⟨expI_mem_D hw.2, hdr hw.1⟩) fun s hs => by
      refine (hlim (cis s) ⟨cis_on_circle s, hdr hs⟩).comp (tendsto_nhdsWithin_iff.2
        ⟨(continuous_expI.tendsto (s : ℂ)).mono_left nhdsWithin_le_nhds, ?_⟩)
      filter_upwards [self_mem_nhdsWithin] with w hw using expI_mem_D hw
  have hc0 : cis u ≠ 0 := Complex.exp_ne_zero _
  set S : Set ℂ := (fun x => x / cis u) ⁻¹' Complex.slitPlane
  have hSo : IsOpen S := Complex.isOpen_slitPlane.preimage (by fun_prop)
  set M : ℂ → ℂ := fun x => u - Complex.I * Complex.log (x / cis u) with hM
  have hMd : DifferentiableOn ℂ M S := fun x hx =>
    (((differentiableAt_id.div_const (cis u)).clog hx).const_mul Complex.I
      |>.const_sub (u : ℂ)).differentiableWithinAt
  have hEM : ∀ x ∈ S, expI (M x) = x := fun x hx => by
    have hx0 : x / cis u ≠ 0 := Complex.slitPlane_ne_zero hx
    have h1 : M x * Complex.I = u * Complex.I + Complex.log (x / cis u) := by
      rw [hM]; linear_combination (-Complex.log (x / cis u)) * Complex.I_mul_I
    rw [expI, h1, Complex.exp_add, Complex.exp_log hx0]
    exact mul_div_cancel₀ x hc0
  have hMu : M (cis u) = u := by simp [hM, div_self hc0]
  have hMi : ∀ x ∈ S, (M x).im = -Real.log ‖x‖ := fun x hx => by
    have h : ‖expI (M x)‖ = ‖x‖ := by rw [hEM x hx]
    rw [norm_expI] at h
    rw [← h, Real.log_exp, neg_neg]
  have hx0 : ∀ x ∈ S, x ≠ 0 := fun x hx h => by
    refine Complex.slitPlane_ne_zero hx ?_
    show x / cis u = 0
    rw [h, zero_div]
  refine ⟨S ∩ M ⁻¹' ball (u : ℂ) d, G ∘ M, hMd.continuousOn.isOpen_inter_preimage hSo isOpen_ball,
    ⟨?_, ?_⟩, hG.comp (hMd.mono inter_subset_left) fun x hx => hx.2, fun x hx => ?_, fun x hx => ?_⟩
  · show cis u / cis u ∈ Complex.slitPlane
    rw [div_self hc0]; exact Complex.one_mem_slitPlane
  · rw [mem_preimage, hMu]; exact mem_ball_self hd
  · have h1 : 0 < (M x).im := by
      rw [hMi x hx.1.1]
      exact neg_pos.2 (Real.log_neg (norm_pos_iff.2 (hx0 x hx.1.1)) (mem_D.1 hx.2))
    have h2 := hGe ⟨hx.1.2, h1⟩
    show G (M x) = g x
    rw [h2, Function.comp_apply, hEM x hx.1.1]
  · refine hGn _ hx.1.2 ?_
    rw [hMi x hx.1.1, mem_sphere_zero_iff_norm.1 hx.2, Real.log_one, neg_zero]

theorem boundary_mem {K V : Set ℂ} {F : ℂ → ℂ} (hV : IsComp Kᶜ V)
    (hF : DiskMap F V) {Z : ℂ} (hZ : Z ∈ circle) : F Z ∈ K := by
  obtain ⟨hc, hd, hi, him⟩ := hF
  obtain ⟨z, hz, hVz⟩ := hV
  have hzV : z ∈ V := hVz ▸ mem_connectedComponentIn hz
  have hVp : IsPreconnected V := hVz ▸ isPreconnected_connectedComponentIn
  have hVK : V ⊆ Kᶜ := hVz ▸ connectedComponentIn_subset _ _
  have := neBot_circle hZ
  have hcZ : Tendsto F (𝓝[D] Z) (𝓝 (F Z)) :=
    (hc Z (circle_subset_closure hZ)).mono_left (nhdsWithin_mono _ subset_closure)
  by_contra h
  have h1 : F Z ∈ closure V := mem_closure_of_tendsto hcZ <| by
    filter_upwards [self_mem_nhdsWithin] with w hw
    rw [← him]; exact mem_image_of_mem F hw
  have h2 : IsPreconnected (insert (F Z) V) :=
    hVp.subset_closure (subset_insert _ _) (insert_subset h1 subset_closure)
  have h3 : F Z ∈ V := by
    rw [hVz]
    exact h2.subset_connectedComponentIn (mem_insert_of_mem _ hzV) (insert_subset h hVK)
      (mem_insert _ _)
  rw [← him] at h3
  obtain ⟨x, hx, hxZ⟩ := h3
  obtain ⟨r, hxr, hr1⟩ := exists_between (mem_D.1 hx)
  have hsub : ball (0 : ℂ) r ⊆ D := ball_subset_ball hr1.le
  have hO : IsOpen (F '' ball 0 r) :=
    N24_3Fin.isOpen_image isOpen_ball (hd.mono hsub) (hi.mono hsub)
  have h4 : ∀ᶠ w in 𝓝[D] Z, F w ∈ F '' ball 0 r :=
    hcZ (hO.mem_nhds ⟨x, mem_ball_zero_iff.2 hxr, hxZ⟩)
  have h5 : ∀ᶠ w in 𝓝[D] Z, r < ‖w‖ :=
    (continuous_norm.tendsto Z).mono_left nhdsWithin_le_nhds
      (lt_mem_nhds (by rw [mem_sphere_zero_iff_norm.1 hZ]; exact hr1))
  obtain ⟨w, ⟨w', hw', hww⟩, h6, hwD⟩ := (h4.and (h5.and self_mem_nhdsWithin)).exists
  rw [← hi (hsub hw') hwD hww] at h6
  exact lt_asymm h6 (mem_ball_zero_iff.1 hw')

theorem norm_psi_tendsto {e : PlaneRay} {T t : ℝ} (hg : e.geometricTo T) (ht : t ≤ T) {F : ℂ → ℂ}
    (hm : ∀ x ∈ D, F x ∈ e.exterior t) {Z : ℂ} (hc : Tendsto F (𝓝[D] Z) (𝓝 (F Z)))
    (hZ : F Z ∈ e.trace t) : Tendsto (fun x => ‖psi e F t x‖) (𝓝[D] Z) (𝓝 1) := by
  have h := hull_trace hg ht
  obtain ⟨-, hx, hj⟩ := ray_trace hg ht
  have hp : ∀ x, psi e F t x = N24_3Fin.J (e.trace t) (F x) := fun x => by rw [psi, hj]
  have hm' : ∀ x ∈ D, F x ∈ N24_3Fin.ext (e.trace t) := fun x hxD => hx ▸ hm x hxD
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · obtain ⟨ε, hε, hn⟩ := h.J_near ha
    filter_upwards [self_mem_nhdsWithin, hc (ball_mem_nhds _ hε)] with x hxD hxe
    rw [hp]
    exact hn _ (hm' x hxD) ⟨F Z, hZ, hxe⟩
  · filter_upwards [self_mem_nhdsWithin] with x hxD
    rw [hp]
    exact (N24_3Fin.mem_punc.1 (h.J_mem (hm' x hxD))).1.trans ha

end IGBlueprint.PrintedIV.Cutoff
