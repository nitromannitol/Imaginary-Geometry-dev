import IGBlueprint.Lib.N37_4FinTipFub
import IGBlueprint.Lib.N37_4FinTipSpl
import IGBlueprint.Lib.N37_4FinHtsGeo
import IGBlueprint.Lib.N4_1GapFlat

/-!
# Node 37.4: the view at a free tip as a view at the tip of a stage of the ray

`atRay_of`: a view at the free tip of the part is a view `AtRay` of each stage which is not yet stopped at the time of the tip.
`exists_room`: the closed middle cap of a nest of the view and the ray up to the tip lie in a stage of the exhaustion.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N25_6Fin IGBlueprint.Lib.N62_7Fin
open IGBlueprint.Lib.N28_2Fin (Fine low_alive)

variable {e : PlaneRay} {T : ℝ} {v : SlitView} {C U : Window} {q : Ray} {n : ℕ} {S : PrefixStop}

theorem pos_stage (h : Fine U q) (hn : T ≤ Ray.endTime U q n) {u : ℝ} (hu : u ≤ T) : posAt U q u = (q n).η u := (h.walks.read (hu.trans hn)).2

/-- The points of the real interval are drawn before the tip. -/
theorem tip_bank (hv : v.atTip (Rm C (Bt U C q T)) (Bt U C q T)) {x : ℝ} (hx : x ∈ v.I) (hx0 : x ≠ 0) :
    ∃ t ∈ Ico (0 : ℝ) 1, v.f (realPt x) = (Bt U C q T).run t := by
  obtain ⟨t, ht, he⟩ := hv.2.2 x hx hx0
  refine ⟨t, ht, ?_⟩
  have hm : ∀ t ∈ Icc (0 : ℝ) 1, t * x ∈ v.I := fun t ht => by
    refine hv.1.2.2.1.uIcc_subset hv.1.2.2.2.1 hx ?_
    rcases le_total 0 x with h | h
    · rw [uIcc_of_le h]; exact ⟨mul_nonneg ht.1 h, by nlinarith [ht.2]⟩
    · rw [uIcc_of_ge h]; exact ⟨by nlinarith [ht.2], by nlinarith [ht.1]⟩
  have hbc : ContinuousOn (fun t : ℝ => v.f (realPt (t * x))) (Icc 0 1) := by
    refine hv.1.2.2.2.2.2.1.comp (Continuous.continuousOn ?_) fun t ht => Or.inr ⟨t * x, hm t ht, rfl⟩
    exact OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp (by fun_prop))
  have hbf : (v.bank x).finish = v.f (realPt x) := by
    have := finish_ofFun hbc
    simp only [one_mul] at this
    exact this
  rw [← hbf, he, N1_1J.part_finish]

/-- **The view at a free tip in a stage.** -/
theorem atRay_of (p : Seed) (h : TGd U q) (hb : Vb U q) (hm : ∃ e, Mate U q T e) (h0C : (0 : ℂ) ∉ points C) (hT : T ∈ Ray.inFace U q C)
    (hf : atFreeTip C (Bt U C q T)) (hn : T < Ray.endTime U q n) (hv : v.atTip (Rm C (Bt U C q T)) (Bt U C q T)) :
    AtRay v (Rm C (Bt U C q T)) (q n) T (Ray.endTime U q n) := by
  have hfi := h.fine
  have hpos : ∀ u ≤ T, posAt U q u = (q n).η u := fun u hu => pos_stage hfi hn.le hu
  have hfr : ∀ u < T, (q n).η u ≠ (q n).η T := fun u hu he => free_fresh hfi hT hf u hu (by rw [hpos u hu.le, hpos T le_rfl, he])
  have ho := entry_lt hfi hT
  have hfin : (Bt U C q T).finish = pt (posAt U q T) := cut_finish hfi hT.1 fun s hs => (ho s hs).le
  have hB := (hb n T hn.le).2 ⟨by rw [← hpos T le_rfl]; exact hfi.ne_zero hT.1, by rintro ⟨u, hu, he⟩; exact hfr u hu he⟩
  obtain ⟨e, m⟩ := hm
  have hη : ∀ u ≤ T, e.η u = (q n).η u := fun u hu => by rw [← m.eta hfi hu, hpos u hu]
  have htr : e.trace T = (q n).trace T := by
    show insert 0 (e.η '' Iic T) = insert 0 ((q n).η '' Iic T)
    rw [image_congr (f := e.η) (g := (q n).η) (s := Iic T) hη]
  have htip : v.f (pt 0) = pt ((q n).η T) := by rw [hv.2.1, hfin, hpos T le_rfl]
  refine ⟨hn, hfi.walks.geo n, hfi.ord n, (h.good n).2.2, hB.1, hfr, hv.1, fun z hz => ?_, htip, ?_, fun x hx he => ?_⟩
  · have h1 := view_ext p m.ln (fun u hu => by rw [hη u hu.le, hη T le_rfl]; exact hfr u hu) hv.1
      (by rw [hη T le_rfl, ← htip]; rfl) (room_off hfi m hT h0C hv.1)
    have h2 : localCoord v.f z ∈ points v.W := by
      rw [← (view_conf hv.1).2.image_eq]; exact ⟨z, hz, rfl⟩
    have h3 := h1 h2
    rw [ext_of_trace htr] at h3
    exact h3
  · obtain ⟨δ, hδ, h1⟩ := Metric.isOpen_iff.1 hv.1.2.1 0 hv.1.2.2.2.1
    refine ⟨δ, hδ, fun x hx => ?_⟩
    have hxI : x ∈ v.I := h1 (by rw [Metric.mem_ball, Real.dist_eq, sub_zero]; exact hx)
    by_cases hx0 : x = 0
    · subst hx0
      exact ⟨_, Or.inr ⟨T, mem_Iic.2 le_rfl, rfl⟩, htip⟩
    · obtain ⟨t, ht, he⟩ := tip_bank hv hxI hx0
      have h2 : (Bt U C q T).run t ∈ (Bt U C q T).trace := ⟨t, ⟨ht.1, ht.2.le⟩, rfl⟩
      rcases cut_trace hfi hT.1 (fun s hs => (ho s hs).le) h2 with h3 | ⟨u, hu, h3⟩
      · exact ⟨0, Or.inl rfl, by rw [he, h3]⟩
      · exact ⟨(q n).η u, Or.inr ⟨u, hu, rfl⟩, he.trans (h3.symm.trans (congrArg pt (hpos u hu)))⟩
  · by_contra hx0
    obtain ⟨t, ht, h1⟩ := tip_bank hv hx hx0
    have h2 : t ∈ (Bt U C q T).times (Bt U C q T).finish := ⟨⟨ht.1, ht.2.le⟩, by rw [← h1, he, hv.2.1]⟩
    rw [hf.2.2.1, mem_singleton_iff] at h2
    exact ht.2.ne h2

/-- The value of the view at an interior point. -/
theorem view_at (hv : v.valid C) {z : ℂ} (hz : z ∈ H) : v.f (pt z) = pt (localCoord v.f z) ∧ localCoord v.f z ∈ points v.W := by
  obtain ⟨y, hy, he⟩ := hv.2.2.2.2.1.2.2.1.mapsTo ⟨z, hz, rfl⟩
  have h1 : localCoord v.f z = y := by
    show value (v.f (pt z)) = y
    rw [← he]; rfl
  rw [h1]; exact ⟨he.symm, hy⟩

/-- **The room of the nest.** -/
theorem exists_room (h : Fine U q) (hCU : C ≤ U) (h0U : (0 : ℂ) ∈ points U) (hT : T ∈ Ray.inFace U q C)
    (hv : v.atTip (Rm C (Bt U C q T)) (Bt U C q T)) {N : Nest} (hN : N.valid) (hNI : N.outer.flat ⊆ v.I) :
    ∃ n, T < Ray.endTime U q n ∧ (q n).trace T ⊆ points (exhauster U n) ∧ MapsTo (localCoord v.f) (points N.middle.inside) (points (exhauster U n)) := by
  have ho := entry_lt h hT
  have hfin : (Bt U C q T).finish = pt (posAt U q T) := cut_finish h hT.1 fun s hs => (ho s hs).le
  obtain ⟨T', hT', hlt⟩ := exists_above (N28_2Fin.isOpen_alive h.walks) hT.1
  obtain ⟨n₀, hn₀⟩ := hT'
  have hpos : ∀ u ≤ T, posAt U q u ∈ points U := fun u hu => h.walks.pos_mem (low_alive hT.1 hu)
  have hc : ContinuousOn v.f (pt '' closure (points N.middle.inside)) ∧ MapsTo v.f (pt '' closure (points N.middle.inside)) (onSphere U) := by
    have key : ∀ y ∈ closure (points N.middle.inside), pt y ∈ half ∪ realPt '' v.I ∧ v.f (pt y) ∈ onSphere U := fun y hy => by
      rcases N4_1Gap.mem_closure_middle hN hy with h1 | ⟨x, hx, rfl⟩
      · have hyH : y ∈ H := N4_1.inside_le_hWin hN.2.2.1 h1
        refine ⟨Or.inl ⟨y, hyH, rfl⟩, ?_⟩
        obtain ⟨h2, h3⟩ := view_at hv.1 hyH
        rw [h2]; exact ⟨_, hCU ((rm_le C _) (hv.1.1 h3)), rfl⟩
      · have hxI : x ∈ v.I := hNI (N37_3.flat_of_contact hN hy)
        refine ⟨Or.inr ⟨x, hxI, rfl⟩, ?_⟩
        by_cases hx0 : x = 0
        · subst hx0
          have h2 : v.f (pt ((0 : ℝ) : ℂ)) = pt (posAt U q T) := by rw [← hfin, ← hv.2.1, Complex.ofReal_zero]
          rw [h2]; exact ⟨_, hpos T le_rfl, rfl⟩
        · obtain ⟨t, ht, he⟩ := tip_bank hv hxI hx0
          have h2 : (Bt U C q T).run t ∈ (Bt U C q T).trace := ⟨t, ⟨ht.1, ht.2.le⟩, rfl⟩
          have he : v.f (pt (x : ℂ)) = (Bt U C q T).run t := he
          rw [he]
          rcases cut_trace h hT.1 (fun s hs => (ho s hs).le) h2 with h3 | ⟨u, hu, h3⟩
          · rw [h3]; exact ⟨0, h0U, rfl⟩
          · rw [← h3]; exact ⟨_, hpos u hu, rfl⟩
    exact ⟨hv.1.2.2.2.2.2.1.mono (by rintro _ ⟨y, hy, rfl⟩; exact (key y hy).1), by rintro _ ⟨y, hy, rfl⟩; exact (key y hy).2⟩
  have hK2 : IsCompact (v.f '' (pt '' closure (points N.middle.inside))) :=
    ((N4_1.isCompact_closure_cap hN.2.1).image OnePoint.continuous_coe).image_of_continuousOn hc.1
  have hTn : T ≤ Ray.endTime U q n₀ := hlt.le.trans hn₀
  have hK1 : IsCompact ((q n₀).trace T) := (N24_3Fin.hull_trace (h.walks.geo n₀) hTn).comp
  have hK1U : (q n₀).trace T ⊆ points U := by
    rintro z (rfl | ⟨u, hu, rfl⟩)
    · exact h0U
    · rw [← pos_stage h hTn hu]; exact hpos u hu
  have hop : ∀ n, IsOpen (onSphere (exhauster U n)) := fun n => OnePoint.isOpenEmbedding_coe.isOpenMap _ (exhauster U n).isOpen
  have hmono : Monotone fun n => points (exhauster U n) := monotone_nat_of_le_succ fun n => subset_closure.trans (h.walks.nestedCl n)
  obtain ⟨n₁, hn₁⟩ := (hK2.union (hK1.image OnePoint.continuous_coe)).elim_directed_cover (fun n => onSphere (exhauster U n)) hop (by
    have h1 : onSphere U ⊆ ⋃ n, onSphere (exhauster U n) := by
      rintro _ ⟨z, hz, rfl⟩
      rw [← h.cover] at hz
      obtain ⟨n, hn⟩ := mem_iUnion.1 hz
      exact mem_iUnion.2 ⟨n, z, hn, rfl⟩
    refine union_subset (hc.2.image_subset.trans h1) ((image_mono hK1U).trans h1)) (directed_of_isDirected_le fun i j hij => image_mono (hmono hij))
  have hs : onSphere (exhauster U n₁) ⊆ onSphere (exhauster U (max n₀ n₁)) := image_mono (hmono (le_max_right _ _))
  have hTm : T < Ray.endTime U q (max n₀ n₁) := (hlt.trans_le hn₀).trans_le (N30_1Fin.endTime_mono h.walks (le_max_left _ _))
  refine ⟨max n₀ n₁, hTm, ?_, fun z hz => ?_⟩
  · rintro z hz
    have h1 : z ∈ (q n₀).trace T := by
      rcases hz with rfl | ⟨u, hu, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨u, hu, by rw [← pos_stage h hTn hu, ← pos_stage h hTm.le hu]⟩
    obtain ⟨w, hw, he⟩ := hs (hn₁ (Or.inr ⟨z, h1, rfl⟩))
    rwa [← OnePoint.coe_injective he]
  · have hzH : z ∈ H := N4_1.inside_le_hWin hN.2.1 hz
    obtain ⟨w, hw, he⟩ := hs (hn₁ (Or.inl ⟨_, ⟨z, subset_closure hz, rfl⟩, rfl⟩))
    rw [(view_at hv.1 hzH).1] at he
    rwa [← OnePoint.coe_injective he]

end IGBlueprint.Lib.N37_4Fin
