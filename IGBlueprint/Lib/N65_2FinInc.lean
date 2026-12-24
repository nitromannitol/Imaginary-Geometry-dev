import IGBlueprint.Lib.N65_2FinDefs
import IGBlueprint.Lib.N57_2FinIs
import IGBlueprint.Lib.N51_1FinTreCha
import IGBlueprint.Lib.N63_7FinDst
import IGBlueprint.Lib.N64_1FinCov

/-!
# Node 65.2: the inclusion of the intrinsic cover (`InclStep`)

`Ph W T` (57.2) is the inverse radial chart at the fusion time, lifted to the cover. `square`: it lies over the marked chart of the past. So it has the
properties of `embeds`. Another map with these properties lies over the same map; its logarithmic coordinate differs by a constant multiple of `2π`,
which is `0` since the images of `pole` agree.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N65_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N23_1 (radialCoverTip radialCoverInv radialCoverInv_spec radialCoverTip_zero)
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N49_3Fin (Run)
open IGBlueprint.Lib.N57_2Fin (wp ph Ph Ph_mem Ph_half Ph_ne Ph_zero Ph_cont wc_im pt_half real_of half_wc half_ne wp_half wc_wp wp_inj wp_ne wp_wc wp_closure wp_cont wp_up wp_zero cover_wp ph_im ph_cont Ph_conf)
open IGBlueprint.Lib.N59_2Fin (wc continuousAt_wc)

/-! ### Half-plane and circle at `I` -/

theorem I_mem : Complex.I ∈ H := by show (0:ℝ) < Complex.I.im; simp

theorem I_inv : -(Complex.I)⁻¹ = Complex.I := by rw [Complex.inv_I, neg_neg]

/-- The cover of the half-plane with the seed `I`, in the disc. -/
theorem round_out {w : ℂ} (hw : 0 ≤ w.im) :
    coverOut Complex.I (wp w) ∈ closure half ∧ roundIn Complex.I (coverOut Complex.I (wp w)) = pt (Complex.exp (Complex.I * w)) := by
  have hn := N64_1Fin.norm_exp_im hw
  set E := Complex.exp (Complex.I * w) with hE
  obtain ⟨q, hq, e⟩ : ∃ q ∈ closure half, roundIn Complex.I q = pt E := by
    have h1 := N47_2Fin.mem_cdisc.2 hn
    exact ⟨diskToHalf Complex.I (pt E), N47_2Fin.dth_mem I_mem hn, N47_2Fin.roundIn_dth I_mem h1⟩
  suffices h : coverOut Complex.I (wp w) = q by rw [h]; exact ⟨hq, e⟩
  have hex : N59_2Fin.ex (wp w) = E := by rw [wp_up, N62_7Fin.ex_up]
  induction q using OnePoint.rec with
  | infty =>
    rw [show (OnePoint.infty : Sph) = pole from rfl, N47_2Fin.roundIn_pole I_mem] at e
    rw [N59_2Fin.coverOut_of_eq I_mem (wp_ne w) (hex.trans (OnePoint.coe_injective e).symm)]; rfl
  | coe v =>
    have hv : 0 ≤ v.im := N9_4Fin.mem_shut.1 hq
    have h2 : pt (N33_1Fin.hd Complex.I v) = pt E := (N47_2Fin.roundIn_pt I_mem hv).symm.trans e
    have h3 := N62_7Fin.cover_up I_mem (T := Complex.I * w) (w := v) hv (OnePoint.coe_injective h2).symm
    rw [I_inv, ← wp_up] at h3
    exact h3

theorem out_zero : coverOut Complex.I (pt 0) = pt Complex.I := by
  have h := N62_7Fin.cover_zero I_mem
  rwa [I_inv] at h

theorem out_half {x : Sph} (hx : x ∈ closure half) : coverOut Complex.I x ∈ closure half := by
  by_cases h0 : x = pt 0
  · rw [h0, out_zero]; exact subset_closure ⟨_, I_mem, rfl⟩
  · rw [← wp_wc h0]; exact (round_out (wc_im h0 hx)).1

/-- The parameter on the boundary, read from the right. -/
theorem right_lap (s : Side) (w : ℝ) : s.toRight (lapAt w) = wp ((s.sign * (2 * π * w) : ℝ) : ℂ) := by
  cases s with
  | right =>
    show exchange (pt ((fullTurn * w : ℝ) : ℂ)) = exchange (pt _)
    congr 2; show ((2 * π * w : ℝ) : ℂ) = ((1 * (2 * π * w) : ℝ) : ℂ); rw [one_mul]
  | left =>
    show mirror (exchange (realPt (fullTurn * w))) = exchange (pt _)
    rw [← N6_5Fin.mirror_exchange, N43_3Fin.mirror_realPt]
    show exchange (pt ((-(fullTurn * w) : ℝ) : ℂ)) = _
    congr 2; show ((-(2 * π * w) : ℝ) : ℂ) = ((-1 * (2 * π * w) : ℝ) : ℂ); rw [neg_one_mul]

/-- An injective chart takes the boundary to the boundary. -/
theorem front_image {f : SphereMap} {V : Region} (h : Extended f half V) (hi : InjOn f (closure half)) :
    f '' closure half = closure V ∧ f '' (closure half \ half) = frontier V ∧ closure half \ half = frontier half := by
  have him := h.1.2.2.1.image_eq
  have hK : IsClosed (f '' closure half) := (isClosed_closure.isCompact.image_of_continuousOn h.2).isClosed
  have h1 : f '' closure half = closure V :=
    Subset.antisymm (image_subset_iff.2 (h.1.2.2.1.mapsTo.closure_of_continuousOn h.2)) (closure_minimal (him ▸ image_mono subset_closure) hK)
  refine ⟨h1, ?_, (N17_2Far.isOpen_half.frontier_eq).symm⟩
  rw [h.1.2.1.1.frontier_eq, ← h1, ← him, hi.image_sdiff_subset subset_closure]

section Good

variable {d : Fusion} (h : Good d)
include h

theorem Good.start' : radialCoverTip (Fusion.r d).W 0 = (Fusion.r d).W 0 := radialCoverTip_zero h.run.gen.cont (h.run.gen.gen0 0)

theorem Good.ph_zero : ph (Fusion.r d).W (Fusion.time d) 0 = radialCoverTip (Fusion.r d).W (Fusion.time d) - radialCoverTip (Fusion.r d).W 0 := by
  rw [h.start']; unfold ph radialCoverTip; rw [zero_add]

theorem Good.ph_shift (w : ℂ) (n : ℤ) : ph (Fusion.r d).W (Fusion.time d) (w + 2 * π * n) = ph (Fusion.r d).W (Fusion.time d) w + 2 * π * n := by
  unfold ph
  rw [show w + 2 * π * n + (Fusion.r d).W (Fusion.time d) = w + (Fusion.r d).W (Fusion.time d) + 2 * π * n by ring,
    (radialCoverInv_spec h.run.gen.cont (h.run.gen.gen0 _)).2.2.2.2.2.2]
  ring

/-- **The lifted chart lies over the marked chart.** -/
theorem Good.square {w : ℂ} (hw : 0 ≤ w.im) :
    coverIn d.u (wp (ph (Fusion.r d).W (Fusion.time d) w)) = Fusion.chart d (coverOut Complex.I (wp w)) := by
  set W := (Fusion.r d).W
  set T := Fusion.time d
  have h1 : coverIn d.u (wp (ph W T w)) = diskToHalf d.u (pt (radialInv W T (Complex.exp (Complex.I * (w + W T))))) := by
    show diskToHalf d.u (coverDisk d.u (wp (ph W T w))) = _
    rw [cover_wp, ← (radialCoverInv_spec h.run.gen.cont (h.run.gen.gen0 T)).2.2.2.2.2.1 _ (by simpa using hw), ← h.start, ← N64_1Fin.cis_I,
      ← Complex.exp_add]
    congr 3; unfold ph; ring
  have h2 : Fusion.chart d (coverOut Complex.I (wp w)) = N51_1Fin.Tre.KK d.u W T (coverOut Complex.I (wp w)) := rfl
  rw [h1, h2]
  show _ = diskToHalf d.u (atInfinity (radialInv W T) (atInfinity (fun z => cis (W T) * z) (roundIn Complex.I (coverOut Complex.I (wp w)))))
  rw [(round_out hw).2]
  show _ = diskToHalf d.u (pt (radialInv W T (cis (W T) * Complex.exp (Complex.I * w))))
  rw [← N64_1Fin.cis_I, ← Complex.exp_add]
  congr 3; ring_nf

theorem Good.over {x : Sph} (hx : x ∈ closure half) : coverIn d.u (Ph (Fusion.r d).W (Fusion.time d) x) = Fusion.chart d (coverOut Complex.I x) := by
  by_cases h0 : x = pt 0
  · subst h0
    rw [Ph_zero, out_zero, h.marked.2.2.2.1]
    show diskToHalf d.u (coverDisk d.u (pt 0)) = _
    rw [show coverDisk d.u (pt 0) = pt 0 from ite_eq_left rfl]; simp [diskToHalf, pt]
  · unfold Ph; rw [ite_eq_right h0, h.square (wc_im h0 hx), wp_wc h0]

end Good

end IGBlueprint.Lib.N65_2Fin
