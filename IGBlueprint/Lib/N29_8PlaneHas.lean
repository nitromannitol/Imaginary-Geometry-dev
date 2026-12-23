import IGBlueprint.Lib.N29_8PlaneHasChart

/-!
# Node 29.8, from the plane to the fibres: every scaled lens has a code

`trip_ends`: the traversal goes from `0` to `∞`. `path_ok`: the traversal of the second ray with its clock satisfies
`PathOK`. `hasCode`: every scaled lens of a clean first ray has a code in the relation.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory TopologicalSpace Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N29_8Plane
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N29_5Fin
  IGBlueprint.Lib.N29_7Fin IGBlueprint.Lib.N29_8Geo

variable {e : PlaneRay} {l : Lens} {b : Passage} {t₀ t₁ : ℝ} {χ : ℝ → ℝ} {c : Curve}

/-- **The traversal goes from `0` to `∞`** and is finite in between. -/
theorem trip_ends (h : Trip e l b t₀ t₁ χ (value ∘ c.run)) :
    c.run 0 = pt 0 ∧ c.run 1 = pole ∧ ∀ u ∈ Ioo (0 : ℝ) 1, pt (value (c.run u)) = c.run u := by
  have hcont : ContinuousOn c.run (Icc (0 : ℝ) 1) := N1_2.continuousOn_run _
  have hin : ∀ u ∈ Ioo (0 : ℝ) 1, pt (value (c.run u)) = c.run u := by
    intro u hu
    have h1 : c.run u ≠ pole := fun h2 => (h.trav.mem u hu).2 (by
      show value (c.run u) = 0
      rw [h2]; rfl)
    obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.1 h1
    rw [← hw]; rfl
  refine ⟨?_, ?_, hin⟩
  · have h1 : Tendsto c.run (𝓝[>] 0) (𝓝 (c.run 0)) := by
      refine (hcont 0 m0).mono_left ?_
      rw [← nhdsWithin_Ioo_eq_nhdsGT (zero_lt_one (α := ℝ))]
      exact nhdsWithin_mono _ Ioo_subset_Icc_self
    have h2 : Tendsto (value ∘ c.run) (𝓝[>] 0) (𝓝 0) := by
      rw [← h.trav.start]
      refine (h.trav.path 0 ⟨le_rfl, one_pos⟩).mono_left ?_
      rw [← nhdsWithin_Ioo_eq_nhdsGT (zero_lt_one (α := ℝ))]
      exact nhdsWithin_mono _ Ioo_subset_Ico_self
    refine tendsto_nhds_unique h1 (((OnePoint.continuous_coe.tendsto _).comp h2).congr' ?_)
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one (α := ℝ))] with u hu using hin u hu
  · have h1 : Tendsto c.run (𝓝[<] 1) (𝓝 (c.run 1)) := by
      refine (hcont 1 m1).mono_left ?_
      rw [← nhdsWithin_Ioo_eq_nhdsLT (zero_lt_one (α := ℝ))]
      exact nhdsWithin_mono _ Ioo_subset_Icc_self
    refine tendsto_nhds_unique h1 ((N1_1.tendsto_pole_of_norm h.trav.far).congr' ?_)
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one (α := ℝ))] with u hu using hin u hu

/-- **The traversal is in the open half-plane at a dense set of times.** -/
theorem trip_dense (h : Trip e l b t₀ t₁ χ (value ∘ c.run))
    (hd : ∀ s t : ℝ, s < t → Icc s t ⊆ timesIn l e → ∃ r ∈ Ioo s t, posIn l e r ∈ H) {B : Set unitInterval}
    (hB : IsOpen B) (hBn : B.Nonempty) : ∃ u ∈ B, c.rep u ∈ half := by
  obtain ⟨O, hO, rfl⟩ := isOpen_induced_iff.1 hB
  obtain ⟨x, hx⟩ := hBn
  have hx1 : (x : ℝ) ∈ closure (Ioo (0 : ℝ) 1) := by rw [closure_Ioo zero_ne_one]; exact x.2
  obtain ⟨y, hyO, hy⟩ := _root_.mem_closure_iff.1 hx1 O hO hx
  obtain ⟨u, v, hyu, huv⟩ := mem_nhds_iff_exists_Ioo_subset.1 ((hO.inter isOpen_Ioo).mem_nhds ⟨hyO, hy⟩)
  obtain ⟨u', hu1, hu2⟩ := exists_between hyu.1
  obtain ⟨v', hv1, hv2⟩ := exists_between hyu.2
  have hu := (huv ⟨hu1, hu2.trans hyu.2⟩).2
  have hv := (huv ⟨hyu.1.trans hv1, hv2⟩).2
  obtain ⟨r, hr, hrH⟩ := hd _ _ ((h.time_lt hu hv).2 (hu2.trans hv1)) fun r hr => h.mem_iff.2
    ⟨(h.mem_iff.1 (h.time_mem hu)).1.trans_le (il_mono.monotone hr.1),
      (il_mono.monotone hr.2).trans_lt (h.mem_iff.1 (h.time_mem hv)).2⟩
  have hrt : r ∈ timesIn l e := h.mem_iff.2
    ⟨(h.mem_iff.1 (h.time_mem hu)).1.trans_le (il_mono.monotone hr.1.le),
      (il_mono.monotone hr.2.le).trans_lt (h.mem_iff.1 (h.time_mem hv)).2⟩
  obtain ⟨w, hw, rfl⟩ := h.ex_time hrt
  have h1 := (h.time_lt hu hw).1 hr.1
  have h2 := (h.time_lt hw hv).1 hr.2
  rw [h.pos_eq hw] at hrH
  refine ⟨⟨w, Ioo_subset_Icc_self hw⟩, (huv ⟨hu1.trans h1, h2.trans hv2⟩).1, ?_⟩
  rw [← N1_2.run_eq_rep]
  exact ⟨_, hrH, (trip_ends h).2.2 w hw⟩

/-- The clock of the traversal. -/
def lensX (h : ContinuousOn χ (Icc 0 1)) : C(unitInterval, ℝ) :=
  ⟨fun u => χ u, continuousOn_iff_continuous_domRestrict.1 h⟩

/-- **The traversal with its clock is a path of the relation.** -/
theorem path_ok (h : Trip e l b t₀ t₁ χ (value ∘ c.run))
    (hd : ∀ s t : ℝ, s < t → Icc s t ⊆ timesIn l e → ∃ r ∈ Ioo s t, posIn l e r ∈ H) (hL : LiftOK l) :
    PathOK e.tipLog (lensF hL) c.rep (lensX h.trav.cont) := by
  obtain ⟨h0, h1, hin⟩ := trip_ends h
  have hr : ∀ u : unitInterval, c.rep u = c.run u := fun u => (N1_2.run_eq_rep c u).symm
  have hopen : IsOpen half := OnePoint.isOpen_image_coe.2 isOpen_Hp
  have z0 : c.rep 0 = pt 0 := (hr 0).trans h0
  have z1 : c.rep 1 = pole := (hr 1).trans h1
  have hmid : ∀ u : unitInterval, c.rep u ∈ half → (u : ℝ) ∈ Ioo (0 : ℝ) 1 := by
    rintro u ⟨z, hz, he⟩
    refine ⟨lt_of_le_of_ne u.2.1 fun h2 => ?_, lt_of_le_of_ne u.2.2 fun h2 => ?_⟩
    · rw [show u = 0 from Subtype.ext h2.symm, z0] at he
      exact (H_sub hz).2 (OnePoint.coe_injective he)
    · rw [show u = 1 from Subtype.ext h2, z1] at he
      exact OnePoint.coe_ne_infty z he
  refine ⟨z0, z1, fun q hq => ?_, fun B hB => ?_, fun i hi => ?_, fun t z hz => ?_⟩
  · exact h.trav.mono.monotoneOn q.1.2 q.2.2 hq
  · have hBo := isOpen_of_mem_countableBasis hB
    obtain ⟨u, hu, hu'⟩ := trip_dense h hd hBo (nonempty_of_mem_countableBasis hB)
    obtain ⟨i, hi⟩ := (denseRange_denseSeq unitInterval).exists_mem_open
      (hBo.inter (hopen.preimage c.rep.continuous)) ⟨u, hu, hu'⟩
    exact ⟨i, hi⟩
  · have hu := hmid _ hi
    refine ⟨h.sub (h.chi_mem hu), ?_⟩
    rw [lensF_ext hL (value_mem hi).1, hr]
    exact (h.trav.lift _ hu).trans (congrFun h.pos _)
  · have h2 : t ∈ timesIn l e := ⟨z, H_sub z.2, hz⟩
    have h3 := h.mem_iff.1 h2
    rw [← h.trav.zero, ← h.trav.one] at h3
    exact h3

/-- **Every scaled lens has a code.** -/
theorem hasCode : HasCode := by
  intro p θ φ a b l n j k hc hP hl hs hk
  obtain ⟨t₀, t₁, χ, hT⟩ := hP.trip hl
  have hd := hP.dense hl hT
  have hL := hT.ok
  exact ⟨((lensF hL, lensA (lens_arg hc hl).1), (⟨_, hc.fine.cont⟩, ⟨_, hP.new.cont⟩),
    (l.traversal (sheets p φ (rayDecode b).sequence 0).packedLine).rep, lensX hT.trav.cont),
    line_ok hc.fine, line_ok hP.new, chart_ok hc hl hs hk hL, arg_ok hc hl hk hL (lens_arg hc hl).1, path_ok hT hd hL⟩

end IGBlueprint.Lib.N29_8Plane
