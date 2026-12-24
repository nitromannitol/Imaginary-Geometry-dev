import IGBlueprint.Lib.N50_2FinCvh
import IGBlueprint.Lib.N56_9FinMap
import IGBlueprint.Lib.N60_2FinCov

/-!
# Node 50.2: the lift of the common disk of a host, in logarithmic coordinates: the common disk

`Gh_ext`: `Gh d` is a chart of the part of the logarithmic plane over the common disk. `lift_host`: the lift of `lift_disc` for `Mh d` and `Gh d`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N50_2Fin

open IGBlueprint IGBlueprint.Lib
open Complex (exp)
open IGBlueprint.Lib.N5_3Fin (ofRound toRound)
open QuantumZipper.CA (cayley cayleyInv)

variable {d : Host} (hc : d.clean) (S : Site d) (R : resolved d)

section
include S R

theorem toV_cont : ContinuousOn (toV d) (closure half) ∧ MapsTo (toV d) (closure half) (closure half) ∧ MapsTo (toV d) half half := by
  have hh := R.2.2.2.2.2.2.2.2.2.1.1
  have h1 : Continuous (translate (driver d : ℂ)) := N34_5Fin.continuous_translate' _
  have h2 : MapsTo (translate (driver d : ℂ)) half half := by
    rintro _ ⟨w, hw, rfl⟩
    refine ⟨w + (driver d : ℂ), ?_, rfl⟩
    show 0 < (w + (driver d : ℂ)).im
    rw [Complex.add_im, Complex.ofReal_im, add_zero]; exact hw
  have h3 : MapsTo (cut d).hydroChart half half := by
    rintro _ ⟨w, hw, rfl⟩
    have h7 := hh.1.2.2.1.mapsTo (show pt w ∈ half from ⟨w, hw, rfl⟩)
    refine ⟨_, N48_2Fin.Fc_mem S.bdd hw, ?_⟩
    refine N14_2Fin.pt_value_eq fun e => ?_
    obtain ⟨x, -, h8⟩ := h7
    exact OnePoint.coe_ne_infty x (h8.trans e)
  have h4 : ContinuousOn (toV d) (closure half) := hh.2.comp h1.continuousOn (h2.closure h1)
  have h5 : MapsTo (toV d) half half := h3.comp h2
  exact ⟨h4, h5.closure_of_continuousOn h4, h5⟩

theorem Gh_eq {z : ℂ} (h : z ∈ closedBall (0:ℂ) 1) : inD d (ofRound z) = pt (exp (Gh d z) + d.u) := by
  have h1 := N48_4Fin.exch_closure ((toV_cont S R).2.1 (N5_3Fin.ofRound_mem (mem_closedBall_zero_iff.1 h)))
  exact chart_cl S.walls.1.1 S.cpt _ h1

theorem Gh_cont : ContinuousOn (Gh d) (closedBall 0 1) := by
  have h1 := (toV_cont S R).1.comp N5_3Fin.continuousOn_ofRound fun z hz => N5_3Fin.ofRound_mem (mem_closedBall_zero_iff.1 hz)
  refine (N48_4Fin.lens_cont S.walls.1.1 S.cpt).comp (N17_2Rev.continuous_exchange.comp_continuousOn h1) fun z hz => ?_
  exact N48_4Fin.exch_closure ((toV_cont S R).2.1 (N5_3Fin.ofRound_mem (mem_closedBall_zero_iff.1 hz)))

theorem Gh_dom {z : ℂ} (h : z ∈ ball (0:ℂ) 1) : Gh d z ∈ points d.V.dom := by
  obtain ⟨w, hw, e⟩ := exch_half ((toV_cont S R).2.2 (N5_3Fin.ofRound_mem_half h))
  show unpack (d.V.chart (exchange (toV d (ofRound z)))) ∈ _
  rw [← e]
  exact N29_8Lens.dom_image S.walls.1.1 ▸ mem_image_of_mem _ hw

theorem Gh_diff : DifferentiableOn ℂ (Gh d) (ball 0 1) := by
  have h1 : ∀ z ∈ ball (0:ℂ) 1, Gh d z = d.V.liftMap (-(N48_2Fin.Fc (cut d) (cayleyInv z + driver d))⁻¹) := fun z hz => by
    have h2 : cayleyInv z ∈ H := QuantumZipper.CA.cayleyInv_mem_H hz
    have h3 : cayleyInv z + driver d ∈ H := by
      show 0 < (cayleyInv z + (driver d : ℂ)).im
      rw [Complex.add_im, Complex.ofReal_im, add_zero]; exact h2
    have e6 : (cut d).hydroChart (pt (cayleyInv z + (driver d : ℂ))) = pt (N48_2Fin.Fc (cut d) (cayleyInv z + (driver d : ℂ))) := by
      refine (N14_2Fin.pt_value_eq fun e => ?_).symm
      have h7 := R.2.2.2.2.2.2.2.2.2.1.1.1.2.2.1.mapsTo (show pt (cayleyInv z + (driver d : ℂ)) ∈ half from ⟨_, h3, rfl⟩)
      rw [e] at h7
      obtain ⟨x, -, h8⟩ := h7
      exact OnePoint.coe_ne_infty x h8
    unfold Gh; rw [N5_3Fin.ofRound_ball hz]
    show unpack (d.V.chart (exchange ((cut d).hydroChart (pt (cayleyInv z + (driver d : ℂ)))))) = _
    rw [e6, N6_3.exchange_pt (N43_5Fin.ne_zero_of_H (N48_2Fin.Fc_mem S.bdd h3))]; rfl
  refine DifferentiableOn.congr (fun z hz => ?_) h1
  have h2 : cayleyInv z ∈ H := QuantumZipper.CA.cayleyInv_mem_H hz
  have h3 : cayleyInv z + driver d ∈ H := by
    show 0 < (cayleyInv z + (driver d : ℂ)).im
    rw [Complex.add_im, Complex.ofReal_im, add_zero]; exact h2
  have hz1 : z ≠ 1 := fun h => by rw [h] at hz; simp at hz
  have h4 := N48_2Fin.Fc_mem S.bdd h3
  have h5 := S.bdd.conf.1.differentiableAt (N29_7Fin.H_open.mem_nhds h3)
  have h6 := (N34_5FinDsk.lift_conf S.walls.1.1).1.differentiableAt (N29_7Fin.H_open.mem_nhds (N48_2Fin.inv_H h4))
  have h7 : DifferentiableAt ℂ (fun z => N48_2Fin.Fc (cut d) (cayleyInv z + driver d)) z :=
    DifferentiableAt.comp (g := N48_2Fin.Fc (cut d)) z h5 ((QuantumZipper.CA.differentiableAt_cayleyInv hz1).add_const _)
  exact (DifferentiableAt.comp (g := d.V.liftMap) z h6 (h7.inv (N43_5Fin.ne_zero_of_H h4)).neg).differentiableWithinAt

theorem exp_dom : InjOn exp (points d.V.dom) := by
  rw [← N29_8Lens.dom_image S.walls.1.1]
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ e
  rw [S.inj hx hy e]

end

include hc S R

/-- The common disk in the coordinates of the two disks. -/
theorem memD {p : ℂ} : pt (p + d.u) ∈ d.D ↔ p ∈ Mh d '' ball 0 1 ∧ p ∈ exp '' points d.V.dom := by
  rw [Mh_img hc S]
  constructor
  · rintro ⟨⟨a, ha, e⟩, b, hb, e'⟩
    rw [OnePoint.coe_injective e] at ha
    rw [OnePoint.coe_injective e', N34_5FinPrj.points_window] at hb
    obtain ⟨x, hx, e2⟩ := hb
    exact ⟨ha, by rw [← add_right_cancel e2]; exact hx⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨_, h1, rfl⟩, _, by rw [N34_5FinPrj.points_window]; exact ⟨p, h2, rfl⟩, rfl⟩

/-- **The chart of the common disk in the logarithmic plane.** -/
theorem Gh_ext : Extended (fun x => pt (Gh d (value x))) disc (pt '' (points d.V.dom ∩ exp ⁻¹' (Mh d '' ball 0 1))) := by
  have hb := R.2.2.2.2.1.1.1.2.2.1
  have hm : ∀ z ∈ ball (0:ℂ) 1, Gh d z ∈ points d.V.dom ∩ exp ⁻¹' (Mh d '' ball 0 1) := fun z hz => by
    refine ⟨Gh_dom S R hz, ?_⟩
    have h1 := hb.mapsTo (N5_3Fin.ofRound_mem_half hz)
    rw [Gh_eq S R (ball_subset_closedBall hz), memD hc S R] at h1
    exact h1.1
  have hs : Gh d '' ball 0 1 = points d.V.dom ∩ exp ⁻¹' (Mh d '' ball 0 1) := by
    refine Subset.antisymm (image_subset_iff.2 hm) fun a ha => ?_
    obtain ⟨x, hx, e⟩ := hb.surjOn ((memD hc S R).2 ⟨ha.2, a, ha.1, rfl⟩)
    have h2 := N5_3Fin.toRound_mem_ball hx
    refine ⟨_, h2, exp_dom S R (Gh_dom S R h2) ha.1 ?_⟩
    have h3 := Gh_eq S R (ball_subset_closedBall h2)
    rw [N5_3Fin.ofRound_toRound (subset_closure hx), e] at h3
    exact (add_right_cancel (OnePoint.coe_injective h3)).symm
  have hi : InjOn (Gh d) (ball 0 1) := fun x hx y hy e => by
    have h1 := hb.injOn (N5_3Fin.ofRound_mem_half hx) (N5_3Fin.ofRound_mem_half hy) (by
      rw [Gh_eq S R (ball_subset_closedBall hx), Gh_eq S R (ball_subset_closedBall hy), e])
    rw [← N5_3Fin.toRound_ofRound x, h1, N5_3Fin.toRound_ofRound]
  have ho : IsOpen (points d.V.dom ∩ exp ⁻¹' (Mh d '' ball 0 1)) := d.V.dom.2.inter ((Mh_open hc S).preimage Complex.continuous_exp)
  have hcl : closure disc = pt '' closedBall (0:ℂ) 1 := by
    rw [N20_0.closure_disc_eq_image, show closure D = closedBall (0:ℂ) 1 from closure_ball _ one_ne_zero]
  have hC : ContinuousOn (fun x => pt (Gh d (value x))) (closure disc) := by
    rw [hcl]
    rintro _ ⟨z, hz, rfl⟩
    refine OnePoint.continuous_coe.continuousAt.comp_continuousWithinAt ?_
    refine ContinuousWithinAt.comp (f := value) (t := closedBall 0 1) (Gh_cont S R z hz)
      (WindSwap.continuousAt_value (OnePoint.coe_ne_infty _)).continuousWithinAt ?_
    rintro _ ⟨w, hw, rfl⟩; exact hw
  refine ⟨⟨N34_5Fin.isRegion_disc', ⟨OnePoint.isOpenEmbedding_coe.isOpenMap _ ho, ?_⟩, ?_, hC.mono subset_closure, fun z hz _ => ?_⟩, hC⟩
  · rw [← hs]
    exact ((((convex_ball (0:ℂ) 1).isConnected ⟨0, mem_ball_self one_pos⟩).image _
      ((Gh_cont S R).mono ball_subset_closedBall))).image _ OnePoint.continuous_coe.continuousOn
  · refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨z, hz, rfl⟩; exact mem_image_of_mem _ (hm z hz)
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ e
      rw [hi hx hy (OnePoint.coe_injective e)]
    · rintro _ ⟨a, ha, rfl⟩
      rw [← hs] at ha
      obtain ⟨z, hz, rfl⟩ := ha
      exact ⟨pt z, ⟨z, hz, rfl⟩, rfl⟩
  · obtain ⟨w, hw, e⟩ := hz
    rw [← OnePoint.coe_injective e]
    exact (Gh_diff S R).differentiableAt (isOpen_ball.mem_nhds hw)

/-- **The lift.** -/
theorem lift_host : ∃ T : ℂ → ℂ, ContinuousOn T (closedBall 0 1) ∧ InjOn T (closedBall 0 1) ∧ DifferentiableOn ℂ T (ball 0 1) ∧
    T (toRound (pt 0)) = 0 ∧ (∀ z ∈ closedBall (0:ℂ) 1, (T z).re ≤ 0 ∧ Mh d (exp (T z)) = exp (Gh d z)) ∧ (∀ z ∈ ball (0:ℂ) 1, (T z).re < 0) ∧
      ∀ z ∈ sphere (0:ℂ) 1, (T z).re < 0 → exp (Gh d z) ∉ exp '' points d.V.dom := by
  have m0 : pt 0 ∈ closure half := StrongMarkov.pt_mem_closure_half' le_rfl
  have he : toRound (pt 0) ∈ closedBall (0:ℂ) 1 := mem_closedBall_zero_iff.2 (N5_3Fin.norm_toRound m0)
  have hf : Full (points d.V.dom) := by
    -- the lower disk is the image of a disk in the logarithmic plane
    have hv := S.walls.1.1
    set m : ℂ → ℂ := fun z => unpack (d.V.chart (ofRound z)) with hm
    have h1 : ContinuousOn m (closedBall 0 1) :=
      (N48_4Fin.lens_cont hv S.cpt).comp N5_3Fin.continuousOn_ofRound fun z hz => N5_3Fin.ofRound_mem (mem_closedBall_zero_iff.1 hz)
    have h2 : InjOn m (closedBall 0 1) := fun x hx y hy e => by
      have hx' := N5_3Fin.ofRound_mem (mem_closedBall_zero_iff.1 hx)
      have hy' := N5_3Fin.ofRound_mem (mem_closedBall_zero_iff.1 hy)
      have h3 : d.V.chart (ofRound x) = d.V.chart (ofRound y) := by
        rw [← (N48_4Fin.lens_point hv S.cpt hx').1, ← (N48_4Fin.lens_point hv S.cpt hy').1]; exact congrArg packed e
      rw [← N5_3Fin.toRound_ofRound x, hv.2.2.2.1.injOn hx' hy' h3, N5_3Fin.toRound_ofRound]
    have h4 : m '' ball 0 1 = points d.V.dom := by
      rw [← N29_8Lens.dom_image hv]
      ext w; constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨_, QuantumZipper.CA.cayleyInv_mem_H hz, by show _ = unpack (d.V.chart (ofRound z)); rw [N5_3Fin.ofRound_ball hz]; rfl⟩
      · rintro ⟨y, hy, rfl⟩
        have h5 : pt y ∈ half := ⟨y, hy, rfl⟩
        exact ⟨_, N5_3Fin.toRound_mem_ball h5, by
          show unpack (d.V.chart (ofRound (toRound (pt y)))) = _; rw [N5_3Fin.ofRound_toRound (subset_closure h5)]; rfl⟩
    rw [← h4]
    exact full_of_esc (esc_of_ray (ray_disc h1 h2 (h4 ▸ d.V.dom.2)))
  refine lift_disc hf d.V.dom.2 (exp_dom S R) (Mh_cont hc S) (Mh_inj hc S) (Mh_diff hc S) (Mh_zero hc S) (Mh_open hc S) (Gh_ext hc S R)
    (fun z _ => rfl) he ?_
  have h1 := Gh_eq S R he
  rw [N5_3Fin.ofRound_toRound m0, R.2.2.2.2.1.2.1] at h1
  have h2 := Mh_eq hc S (w := 1) (by simp)
  have h3 : diskToHalf d.q (pt (trn d * 1)) = pt 0 := by
    rw [← N56_9Fin.coverIn_pole S.q_mem, ← N60_2Fin.up_zero]
    show _ = diskToHalf d.q (coverDisk d.q _)
    rw [N60_2Fin.cover_up, Complex.exp_zero]; rfl
  rw [h3] at h2
  exact add_right_cancel (OnePoint.coe_injective (h1.symm.trans h2))

end IGBlueprint.Lib.N50_2Fin
