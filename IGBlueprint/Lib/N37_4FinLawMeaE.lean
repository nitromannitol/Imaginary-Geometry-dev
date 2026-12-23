import IGBlueprint.Lib.N37_4FinLawMeaC
import IGBlueprint.Lib.N37_4FinLawMeaD
import IGBlueprint.Lib.N37_4FinLawInhD
import IGBlueprint.Lib.N43_3FinRstFrm

/-!
# Node 37.4, bank heights: the transition from a view to the exterior chart

`exists_edge`: a view of a face in the exterior of the ray at a time factors through the exterior chart, by a map of the half plane which is
real on each interval that the view sends to the ray. `edge_val`: the boundary values. `arm_set`, `bank_set`: the points of the banks.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped NNReal Real

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N25_6Fin
open QuantumZipper (H)
open IGBlueprint.Lib.N29_7Fin (Psi Psi_diff inv_exp vis_of_pos exp_mem_cl exp_mem_D gen_disk tendsto_cexp)

variable {e : PlaneRay} {q : ℝ} {C : Window} {v : SlitView} {J : Set ℝ} {U : Window} {a : Ray}

/-- The chart of a view at a boundary point. -/
theorem view_lim (hv : v.valid C) {x : ℝ} (hx : x ∈ v.I) : Tendsto (fun z : ℂ => v.f (pt z)) (𝓝[H] (x : ℂ)) (𝓝 (v.f (realPt x))) := by
  have h1 : Tendsto v.f (𝓝[half ∪ realPt '' v.I] realPt x) (𝓝 (v.f (realPt x))) := hv.2.2.2.2.2.1 _ (Or.inr ⟨x, hx, rfl⟩)
  refine h1.comp (tendsto_nhdsWithin_iff.2 ⟨(OnePoint.continuous_coe.tendsto (x : ℂ)).mono_left nhdsWithin_le_nhds, ?_⟩)
  filter_upwards [self_mem_nhdsWithin] with z hz using Or.inl ⟨z, hz, rfl⟩

/-- **The transition map.** -/
theorem exists_edge (hg : e.generated) (hv : v.valid C) (hC : points C ⊆ e.exterior q) (hJ : IsOpen J) (hJo : OrdConnected J) (hJI : J ⊆ v.I)
    (hb : ∀ x ∈ J, ∃ w ∈ e.trace q, v.f (realPt x) = pt w) :
    ∃ ψ : ℂ → ℂ, Edge ψ J ∧ ∀ z ∈ H, localCoord v.f z = cexp (Psi e q (ψ z)) := by
  have hr := gen_disk hg q
  have hF := view_conf hv
  have hext : ∀ z ∈ H, localCoord v.f z ∈ e.exterior q := fun z hz => hC (hv.1 (hF.2.mapsTo hz))
  set k : ℂ → ℂ := fun z => e.jCoord q (localCoord v.f z) with hk
  have hkm : ∀ z ∈ H, ‖k z‖ < 1 ∧ k z ≠ 0 := fun z hz => by
    have h1 := N21_3.jCoord_mem hr (hext z hz)
    exact ⟨by simpa [D] using h1.1, h1.2⟩
  have hkd : DifferentiableOn ℂ k H := (N21_3.differentiableOn_jCoord hr).comp hF.1 hext
  have hki : ∀ z ∈ H, e.inv q (pt (k z)) = pt (localCoord v.f z) := fun z hz => by
    rw [N21_3.chart_spec hr (N21_3.jCoord_mem hr (hext z hz)), N21_3.chart_jCoord hr (hext z hz)]
  obtain ⟨ℓ, hℓ, hℓe⟩ := N29_5Fin.exists_log_convex (convex_halfSpace_im_gt 0) QuantumZipper.isOpen_H ⟨I, by show 0 < I.im; simp⟩
    hkd.continuousOn (fun z hz => (hkm z hz).2)
  have hℓd := N43_3Fin.Rst.log_holo hℓ hkd hℓe
  set ψ : ℂ → ℂ := fun z => -I * ℓ z with hψ
  have hψe : ∀ z ∈ H, cexp (I * ψ z) = k z := fun z hz => by
    rw [← hℓe z hz]; congr 1
    show I * (-I * ℓ z) = ℓ z
    linear_combination (-ℓ z) * Complex.I_sq
  have hnorm : ∀ z ∈ H, ‖k z‖ = Real.exp (-(ψ z).im) := fun z hz => by
    rw [← hψe z hz, Complex.norm_exp]; congr 1; simp
  have hmaps : MapsTo ψ H H := fun z hz => by
    have h1 := (hkm z hz).1
    rw [hnorm z hz, Real.exp_lt_one_iff] at h1
    show 0 < (ψ z).im
    linarith
  have hval : ∀ z ∈ H, localCoord v.f z = cexp (Psi e q (ψ z)) := fun z hz => by
    have h1 := inv_exp hg (vis_of_pos hg q (hmaps hz))
    rw [hψe z hz, hki z hz] at h1
    exact OnePoint.coe_injective h1
  refine ⟨ψ, ⟨hJ, hJo, hℓd.const_mul _, fun z hz w hw h => hF.2.injOn hz hw (by rw [hval z hz, hval w hw, h]), hmaps, fun x hx => ?_⟩, hval⟩
  -- the imaginary part at the boundary
  rw [Metric.tendsto_nhds]
  intro ε hε
  set B : Set ℂ := closedBall 0 (Real.exp (-ε)) with hB
  have hBD : B ⊆ D := fun u hu => by
    have h1 := mem_closedBall_zero_iff.1 hu
    simpa [D] using h1.trans_lt (Real.exp_lt_one_iff.2 (by linarith))
  have hK : IsCompact (e.inv q '' (pt '' B)) :=
    ((isCompact_closedBall _ _).image OnePoint.continuous_coe).image_of_continuousOn (hr.1.2.mono ((image_mono hBD).trans subset_closure))
  obtain ⟨w, hw, hwx⟩ := hb x hx
  have hnot : v.f (realPt x) ∉ e.inv q '' (pt '' B) := by
    rintro ⟨_, hy, he⟩
    have h1 := hr.1.1.2.2.1.mapsTo (image_mono hBD hy)
    rw [he, hwx] at h1
    exact connectedComponentIn_subset _ _ h1 (mem_image_of_mem pt hw)
  filter_upwards [self_mem_nhdsWithin, (view_lim hv (hJI hx)).eventually (hK.isClosed.isOpen_compl.mem_nhds hnot)] with z hz hzK
  have hz2 : 0 < (ψ z).im := hmaps hz
  rw [Real.dist_eq, sub_zero, abs_of_pos hz2]
  by_contra! h
  refine hzK ⟨pt (k z), ⟨k z, mem_closedBall_zero_iff.2 ?_, rfl⟩, ?_⟩
  · rw [hnorm z hz]; exact Real.exp_le_exp.2 (by linarith)
  · rw [hki z hz, view_pt hv hz]

/-- **The boundary values of the transition map.** -/
theorem edge_val (hg : e.generated) (hv : v.valid C) {ψ : ℂ → ℂ} (hψ : ∀ z ∈ H, localCoord v.f z = cexp (Psi e q (ψ z)))
    (hm : MapsTo ψ H H) {x y : ℝ} (hx : x ∈ v.I) (hy : Tendsto ψ (𝓝[H] (x : ℂ)) (𝓝[H] (y : ℂ))) : e.inv q (cpt y) = v.f (realPt x) := by
  have h2 : ContinuousOn (fun q' : ℂ => e.inv q (pt q')) (closure D) :=
    (gen_disk hg q).1.2.comp OnePoint.continuous_coe.continuousOn fun q hq =>
      image_closure_subset_closure_image OnePoint.continuous_coe (mem_image_of_mem _ hq)
  have h3 : Tendsto (fun z : ℂ => e.inv q (pt (cexp (I * ψ z)))) (𝓝[H] (x : ℂ)) (𝓝 (e.inv q (pt (cexp (I * y))))) :=
    ((h2 _ (exp_mem_cl (by simp))).tendsto.comp ((tendsto_cexp (y := (y : ℂ))).mono_left (nhdsWithin_mono _ H_im))).comp hy
  rw [cexp_cpt] at h3
  have := Lfa.neBot_real x
  refine tendsto_nhds_unique (h3.congr' ?_) (view_lim hv hx)
  filter_upwards [self_mem_nhdsWithin] with z hz
  rw [inv_exp hg (vis_of_pos hg q (hm hz)), ← hψ z hz, view_pt hv hz]

/-! ### The points of the banks -/

/-- **The points of a part of a ray.** -/
theorem arm_set (r : Rays U a) {o : Option ℝ} {s : ℝ} (hs : s ∈ Alive U a) (ho : ∀ u, o = some u → u < s) :
    (Ray.betweenCuts U a o s).trace = insert (pt (startAt U a o)) {z | ∃ u ≤ s, (∀ w, o = some w → w < u) ∧ z = pt (posAt U a u)} := by
  rcases o with _ | w
  · rw [cut_none r.fine hs (head_cont r.fine hs), N5_2.trace_ofFun (head_cont r.fine hs)]
    ext z
    constructor
    · rintro ⟨t, ht, rfl⟩
      rcases ht.1.eq_or_lt with h | h
      · left; rw [← h, head_start]; rfl
      · right
        exact ⟨s + Real.log t, by linarith [Real.log_nonpos h.le ht.2], fun w hw => by simp at hw, ite_eq_right (not_le.2 h)⟩
    · rintro (rfl | ⟨u, hu, -, rfl⟩)
      · exact ⟨0, ⟨le_rfl, zero_le_one⟩, head_start⟩
      · exact ⟨Real.exp (u - s), ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (by linarith)⟩, head_exp⟩
  · have hw : w < s := ho w rfl
    have hl : 0 < s - w := sub_pos.2 hw
    rw [cut_some r.fine hs hw.le, N5_2.trace_ofFun (mid_cont r.fine hs hw.le)]
    ext z
    constructor
    · rintro ⟨t, ht, rfl⟩
      rcases ht.1.eq_or_lt with h | h
      · left; rw [← h, mid_start]; rfl
      · right
        refine ⟨w + (s - w) * t, by nlinarith [ht.2], fun w' hw' => ?_, rfl⟩
        obtain rfl := Option.some.inj hw'
        linarith [mul_pos hl h]
    · rintro (rfl | ⟨u, hu, h, rfl⟩)
      · exact ⟨0, ⟨le_rfl, zero_le_one⟩, mid_start⟩
      · have h1 := h w rfl
        refine ⟨(u - w) / (s - w), ⟨div_nonneg (by linarith) hl.le, (div_le_one hl).2 (by linarith)⟩, ?_⟩
        show pt (posAt U a (w + (s - w) * ((u - w) / (s - w)))) = _
        rw [mul_div_cancel₀ _ hl.ne', add_sub_cancel]

/-- The points of a bank of a view. -/
theorem bank_set (hv : v.valid C) {x : ℝ} (hx : x ∈ v.I) : (v.bank x).trace = (fun t : ℝ => v.f (realPt (t * x))) '' Icc 0 1 := by
  have hm : ∀ t ∈ Icc (0 : ℝ) 1, t * x ∈ v.I := fun t ht => by
    refine hv.2.2.1.uIcc_subset hv.2.2.2.1 hx ?_
    rcases le_total 0 x with h | h
    · rw [uIcc_of_le h]; exact ⟨mul_nonneg ht.1 h, by nlinarith [ht.2]⟩
    · rw [uIcc_of_ge h]; exact ⟨by nlinarith [ht.2], by nlinarith [ht.1]⟩
  refine N5_2.trace_ofFun (hv.2.2.2.2.2.1.comp (Continuous.continuousOn ?_) fun t ht => Or.inr ⟨t * x, hm t ht, rfl⟩)
  exact OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp (by fun_prop))

end IGBlueprint.Lib.N37_4Fin
