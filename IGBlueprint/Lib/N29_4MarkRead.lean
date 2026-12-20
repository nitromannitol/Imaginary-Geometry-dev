import IGBlueprint.Lib.N29_4Driven
import InteractingSLE.Spec.Sec2.T24BrImage
import InteractingSLE.Foundations.Loewner.Reflect
import InteractingSLE.Spec.Supplement.Aux10FullLocal
import InteractingSLE.Spec.RealContact.TermK2Ends
import IGBlueprint.Lib.N29_3L

set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Metric
open scoped NNReal

namespace IGBlueprint.Lib.N29_4
open IGBlueprint InteractingSLE QuantumZipper
open InteractingSLE.MartChar.RealFlow
open InteractingSLE.Sec2.T24Bridge

/-- A real point on either side beyond the actual trace extent is exactly
a surviving positive real point for the corresponding signed driver. -/
theorem alive_iff_extent {a : HalfPath} (ha : a.valid) {t : ℝ≥0} (ht : 0 < t)
    {W : ℝ → ℝ} (hW : Continuous W) (hW0 : W 0 = 0)
    (hK : fwdHull W (a.cap t) = fillH (a.track t)) (side : Side) {r : ℝ} (hr : 0 < r) :
    Alive (fun u => side.sign*W u) r (a.cap t) ↔ a.extent side t < r := by
  let σ := side.sign
  have hσ : σ = 1 ∨ σ = -1 := by cases side <;> simp [σ,Side.sign]
  have hσσ : σ*σ = 1 := N29_3M.sign_mul_self hσ
  have hWs : Continuous (fun u => σ*W u) := continuous_const.mul hW
  have hWs0 : σ*W 0 = 0 := by rw [hW0,mul_zero]
  have heq (v : ℝ) (hv : 0 < v) :
      Alive (fun u => σ*W u) v (a.cap t) ↔ ∃ u, IsForwardSol W ((σ*v : ℝ):ℂ) (a.cap t) u := by
    rw [←exists_isForwardSol_iff_alive hWs hWs0 hv]
    rcases hσ with h|h
    · simp [h]
    · simpa [h,LP.reflectC,show (-W) = (fun u => -W u) from rfl] using (LP.exists_isForwardSol_neg_iff (W := W) (z := ((-v : ℝ):ℂ)) (T := (a.cap t : ℝ)))
  constructor
  · intro h
    by_contra! hle
    have hv : 0 < a.extent side t := hr.trans_le hle
    have hAlive := h.of_le hWs hle (a.cap t).coe_nonneg
    have hsol := (heq _ hv).1 hAlive
    have hnot := RealContact.Term.notMem_closure_fwdHull_of_alive hW (a.cap t).coe_nonneg hsol
    apply hnot
    rw [hK]
    exact N29_3L.mem_closure_fillH ha.1 ha.2.1 ha.2.2.2.2 hσ ht
  · intro h
    have hfree := N29_3M.free_of_extent ha.1 ha.2.1 hσ t (σ*r) (by
      rw [←mul_assoc,hσσ,one_mul]; exact h)
    obtain ⟨δ,hδ,hd⟩ := hfree
    have hnot : ((σ*r : ℝ):ℂ) ∉ closure (fwdHull W (a.cap t)) := by
      rw [hK]
      intro hm
      obtain ⟨v,hv,hdv⟩ := Metric.mem_closure_iff.1 hm δ hδ
      exact Set.disjoint_left.1 hd (by rwa [mem_ball,dist_comm]) hv
    have hne : σ*r ≠ 0 := mul_ne_zero (by rcases hσ with h|h <;> rw [h] <;> norm_num) hr.ne'
    exact (heq r hr).2 (Aux10.exists_isForwardSol_of_notMem_closure hW hW0 (a.cap t).coe_nonneg hne hnot)

/-- On a free real point the chosen actual boundary image is the real
Loewner flow image of the corresponding side. -/
theorem survivingImage_eq_signed_gImg {a : HalfPath} (ha : a.valid) {t : ℝ≥0} (ht : 0 < t)
    {W : ℝ → ℝ} (hW : Continuous W) (hW0 : W 0 = 0)
    (hK : fwdHull W (a.cap t) = fillH (a.track t)) (side : Side) {r : ℝ} (hr : a.extent side t < r) :
    side.sign*a.survivingImage t (side.sign*r) =
      gImg (fun u => side.sign*W u) r (a.cap t) := by
  let σ := side.sign
  have hσ : σ = 1 ∨ σ = -1 := by cases side <;> simp [σ,Side.sign]
  have hσσ := N29_3M.sign_mul_self hσ
  have hr0 : 0 < r := (N29_3M.extent_nonneg ha.1 ha.2.1 hσ t).trans_lt hr
  have hAlive := (alive_iff_extent ha ht hW hW0 hK side hr0).2 hr
  have hWs : Continuous (fun u => σ*W u) := continuous_const.mul hW
  have hWs0 : σ*W 0 = 0 := by rw [hW0,mul_zero]
  have hsol : ∃ u, IsForwardSol W ((σ*r : ℝ):ℂ) (a.cap t) u := by
    have h := (exists_isForwardSol_iff_alive hWs hWs0 hr0).2 hAlive
    rcases hσ with hs|hs
    · simpa [hs] using h
    · have he := LP.exists_isForwardSol_neg_iff (W := W) (z := ((-r:ℝ):ℂ)) (T := (a.cap t : ℝ))
      rw [show (-W) = (fun u => -W u) from rfl] at he
      simpa [hs] using he.1 (by simpa [hs,LP.reflectC] using h)
  obtain ⟨u,hu⟩ := hsol
  have hgc : ContinuousAt (fun z => fwdMap W (a.cap t) z+(W (a.cap t) : ℂ)) ((σ*r : ℝ):ℂ) :=
    (RealContact.Term.continuousAt_fwdMap_of_alive hW (a.cap t).coe_nonneg hu).add continuousAt_const
  have hmap : EqOn (a.g t) (fun z => fwdMap W (a.cap t) z+(W (a.cap t) : ℂ)) (a.exterior t) := by
    have hh := isMapOut_fwdMap hW hW0 (a.cap t).coe_nonneg
    rw [hK] at hh
    rw [exterior_eq_fill ha]
    exact IsMapOut.eqOn (prefix_hull ha t) (actual_mapOut ha t) hh
  obtain ⟨δ,hδ,hd⟩ := N29_3M.free_of_extent ha.1 ha.2.1 hσ t (σ*r) (by
    rw [←mul_assoc,hσσ,one_mul]; exact hr)
  have he : a.survivingImage t (σ*r) = (fwdMap W (a.cap t) ((σ*r : ℝ):ℂ)).re+W (a.cap t) := by
    unfold HalfPath.survivingImage
    rw [exterior_eq_fill ha]
    change (limUnder (𝓝[QuantumZipper.H \ fillH (a.track t)] ((σ*r : ℝ):ℂ)) (a.g t)).re = _
    rw [N29_3M.limUnder_exterior_eq (prefix_hull ha t) (actual_mapOut ha t)
      (fun _ _ => rfl) hδ hd]
    have hb := N29_3R.tendsto_bv (prefix_hull ha t) (actual_mapOut ha t) hδ hd
    have hmem : H \ fillH (a.track t) ∈ 𝓝[H] ((σ*r : ℝ):ℂ) := by
      refine Filter.mem_of_superset (inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hδ)) self_mem_nhdsWithin) ?_
      exact fun z hz => ⟨hz.2,fun h => Set.disjoint_left.1 hd hz.1 h⟩
    have hlim : Tendsto (a.g t) (𝓝[H] ((σ*r : ℝ):ℂ))
        (𝓝 (fwdMap W (a.cap t) ((σ*r : ℝ):ℂ)+(W (a.cap t) : ℂ))) := by
      refine (hgc.continuousWithinAt.tendsto).congr' ?_
      filter_upwards [hmem] with z hz
      exact (hmap (by rwa [exterior_eq_fill ha])).symm
    letI := N29_3R.neBot (σ*r)
    rw [tendsto_nhds_unique hb hlim,add_re,ofReal_re]
  rw [he]
  unfold gImg
  have h := re_fwdMap_eq_cflow hWs (a.cap t).coe_nonneg hAlive
  rcases hσ with hs|hs
  · simpa [σ,hs,add_comm] using congrArg (fun v => v+W (a.cap t)) h
  · have href := QuantumZipper.F1.fwdMap_reflect_ofReal W (a.cap t).coe_nonneg (-r)
    have hh := congrArg re href
    simp only [neg_re,neg_neg,Pi.neg_apply,Complex.ofReal_neg] at hh
    simp [σ,hs] at h ⊢
    change (fwdMap (fun u => -W u) (a.cap t) (r : ℂ)).re = -(fwdMap W (a.cap t) (-(r:ℂ))).re at hh
    linarith

/-- Original-clock geometric marks read as the force images of a
continuous finite-window capacity driver. -/
theorem actual_mark_eq_signed_rightImg {a : HalfPath} (ha : a.valid) {t : ℝ≥0} (ht : 0 < t)
    {W : ℝ → ℝ} (hW : Continuous W) (hW0 : W 0 = 0)
    (hK : fwdHull W (a.cap t) = fillH (a.track t)) (side : Side) {x : ℝ}
    (hx : 0 ≤ side.sign*x) :
    side.sign*a.mark side x t = rightImg (fun u => side.sign*W u) (side.sign*x) (a.cap t) := by
  let σ := side.sign
  let B := a.extent side t
  let Ws := fun u => σ*W u
  have hσ : σ = 1 ∨ σ = -1 := by cases side <;> simp [σ,Side.sign]
  have hσσ := N29_3M.sign_mul_self hσ
  have hWs : Continuous Ws := continuous_const.mul hW
  have hB : 0 ≤ B := N29_3M.extent_nonneg ha.1 ha.2.1 hσ t
  have hx' : |x| = σ*x := by
    rcases hσ with hs|hs
    · rw [hs,one_mul]; exact abs_of_nonneg (by simpa [σ,hs] using hx)
    · rw [hs,neg_one_mul]; exact abs_of_nonpos (by have h := hx; change 0 ≤ σ*x at h; rw [hs] at h; linarith)
  by_cases hxb : |x| ≤ B
  · have hfree := N29_3M.free_of_extent ha.1 ha.2.1 hσ t
    have he : a.edge side t = σ*sInf (N29_3M.F (a.g t) σ '' Ioi B) := by
      have htend := (N29_3M.tendsto_edge (prefix_hull ha t) (actual_mapOut ha t) hσ hfree).2.2
      unfold HalfPath.edge
      refine (htend.congr' ?_).limUnder_eq
      filter_upwards [self_mem_nhdsWithin] with r hr
      obtain ⟨δ,hδ,hd⟩ := hfree (σ*r) (by rw [←mul_assoc,hσσ,one_mul]; exact hr)
      unfold HalfPath.survivingImage
      rw [exterior_eq_fill ha]
      change (N29_3R.bv (a.g t) (σ*r)).re = (limUnder (𝓝[QuantumZipper.H \ fillH (a.track t)] ((σ*r : ℝ):ℂ)) (a.g t)).re
      rw [N29_3M.limUnder_exterior_eq (prefix_hull ha t) (actual_mapOut ha t) (fun _ _ => rfl) hδ hd]
    have hset : imgSet Ws (σ*x) (a.cap t) = N29_3M.F (a.g t) σ '' Ioi B := by
      ext y
      constructor
      · rintro ⟨r,hr,hAlive,rfl⟩
        have hr0 : 0 < r := hx.trans_lt hr
        have hrB := (alive_iff_extent ha ht hW hW0 hK side hr0).1 hAlive
        refine ⟨r,hrB,?_⟩
        obtain ⟨δ,hδ,hd⟩ := hfree (σ*r) (by rw [←mul_assoc,hσσ,one_mul]; exact hrB)
        have h := survivingImage_eq_signed_gImg ha ht hW hW0 hK side hrB
        unfold HalfPath.survivingImage at h
        rw [exterior_eq_fill ha] at h
        change σ*(limUnder (𝓝[QuantumZipper.H \ fillH (a.track t)] ((σ*r : ℝ):ℂ)) (a.g t)).re = _ at h
        rw [N29_3M.limUnder_exterior_eq (prefix_hull ha t) (actual_mapOut ha t) (fun _ _ => rfl) hδ hd] at h
        exact h
      · rintro ⟨r,hr,rfl⟩
        have hrB : B < r := hr
        have hr0 : 0 < r := hB.trans_lt hrB
        refine ⟨r,(by rw [hx'] at hxb; exact hxb.trans_lt hrB),
          (alive_iff_extent ha ht hW hW0 hK side hr0).2 hrB,?_⟩
        obtain ⟨δ,hδ,hd⟩ := hfree (σ*r) (by rw [←mul_assoc,hσσ,one_mul]; exact hrB)
        have h := survivingImage_eq_signed_gImg ha ht hW hW0 hK side hrB
        unfold HalfPath.survivingImage at h
        rw [exterior_eq_fill ha] at h
        change σ*(limUnder (𝓝[QuantumZipper.H \ fillH (a.track t)] ((σ*r : ℝ):ℂ)) (a.g t)).re = _ at h
        rw [N29_3M.limUnder_exterior_eq (prefix_hull ha t) (actual_mapOut ha t) (fun _ _ => rfl) hδ hd] at h
        exact h.symm
    unfold HalfPath.mark rightImg
    rw [if_pos hxb,he,hset,←mul_assoc,hσσ,one_mul]
  · have hr : B < σ*x := by rw [←hx']; exact lt_of_not_ge hxb
    have hr0 : 0 < σ*x := hB.trans_lt hr
    have h := survivingImage_eq_signed_gImg ha ht hW hW0 hK side hr
    change σ*a.survivingImage t (σ*(σ*x)) = gImg Ws (σ*x) (a.cap t) at h
    rw [←mul_assoc,hσσ,one_mul] at h
    unfold HalfPath.mark
    rw [if_neg hxb,h,rightImg_eq_gImg hWs (a.cap t).coe_nonneg ((alive_iff_extent ha ht hW hW0 hK side hr0).2 hr)]

end IGBlueprint.Lib.N29_4
