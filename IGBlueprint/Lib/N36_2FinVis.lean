import IGBlueprint.Lib.N36_2FinVisDet
import IGBlueprint.Lib.N36_2FinVisMis

/-!
# Node 36.2, step `VisitStep`: each fixed point is visited once

`once_trv`: almost surely the contour in the disk at a mark visits the fixed point `v` of the half-plane once. If the contour visits the
image `x` of `v` twice, then a ray from a mark close to `x` hits `x` (`twice_ray`), and this has probability zero (`miss_at`).
`visitStep`: the field in the disk has the law of the graph.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real Classical ENNReal

namespace IGBlueprint.Lib.N36_2Fin

open IGBlueprint IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N32_1Fin
open IGBlueprint.Lib.N43_1Fin (RatIx ratW ratW_basis Pair)
open IGBlueprint.Lib.N32_3Fin (ctr seeds seeds_countable)
open IGBlueprint.Lib.N34_5Fin hiding off fld
open IGBlueprint.Lib.N34_5FinPrj

variable {k : ℝ} {u : ℂ} {q : ℕ → ℂ} {L R : ℕ → PlaneField → Ray} {F : WPField (sd k).r → PlaneRay}

theorem forks_ae (hk : flowing k) (hF : PlaneVersion (sd k) F) (θ : ℝ) :
    ∀ᵐ h ∂plaw (sd k), ∀ v ∈ seeds 0, N31_7Fin.Fork (pth (rays F θ h) v) (pth (rays F θ h)) :=
  (ae_ball_iff (seeds_countable 0)).2 fun v _ => N31_7Fin.forkStep hk hF θ v

theorem read_ae (hk : flowing k) (hF : PlaneVersion (sd k) F) (θ : ℝ) (q : ℕ → ℂ) :
    ∀ᵐ h ∂plaw (sd k), ∀ (i : RatIx (univ : Set ℂ)) m, q m ∈ points (ratW _ i).1 →
      cod k θ (q m) (ratW _ i) (restrictField (ratW _ i).2 h) = stp (rays F θ h (q m)) (ratW _ i).1 (q m) := by
  refine ae_all_iff.2 fun i => ae_all_iff.2 fun m => ?_
  by_cases hm : q m ∈ points (ratW _ i).1
  · exact (ae_codeO (θ := θ) hk hF ((ratW_basis (univ : Set ℂ)).pair i) hm).mono fun h hh _ => hh
  · exact ae_of_all _ fun h h' => absurd h' hm

theorem miss_ae (B : Base k u q L R) (hf : ∀ᵐ h ∂plaw (sd k), ∃ e, Fine k u q (L · h) (R · h) (ctr k h) e) (j : ℕ) (θ : ℝ) {v : ℂ}
    (hv : v ∈ H) : ∀ᵐ h ∂lawAt k u q j, ∀ (i : RatIx (univ : Set ℂ)) m, q m ∈ points (ratW _ i).1 →
      closure (points (ratW _ i).2) ⊆ points (dsk k u q L R j h) → (len k u q L R j h).chartAt (q j) (pt v) ≠ pt (q m) →
      (len k u q L R j h).chartAt (q j) (pt v) ∉ (cod k θ (q m) (ratW _ i) (restrictField (ratW _ i).2 h)).trace := by
  refine ae_all_iff.2 fun i => ae_all_iff.2 fun m => ?_
  by_cases hm : q m ∈ points (ratW _ i).1
  · exact (miss_at B hf j m ((ratW_basis (univ : Set ℂ)).pair i) hm θ hv).mono fun h hh _ => hh
  · exact ae_of_all _ fun h h' => absurd h' hm

/-- **The contour in the disk visits `v` once.** -/
theorem once_trv (B : Base k u q L R) (hF : PlaneVersion (sd k) F)
    (hf : ∀ᵐ h ∂plaw (sd k), ∃ e, Fine k u q (L · h) (R · h) (ctr k h) e) (j : ℕ) {v : ℂ} (hv : v ∈ H) :
    ∀ᵐ h ∂lawAt k u q j, Once (Fie.tr' k u q L R j h) v := by
  have hk := B.flow
  have hl := law_ac (k := k) (u := u) (q := q) j
  filter_upwards [hl.ae_le B.geo, mem_act_ae B j, dsk_ae B hf j, hl.ae_le (N32_3Fin.good_ctr hk hF 0), hl.ae_le (forks_ae hk hF (π / 2)),
    hl.ae_le (forks_ae hk hF (-π / 2)), hl.ae_le (read_ae hk hF (π / 2) q), hl.ae_le (read_ae hk hF (-π / 2) q),
    miss_ae B hf j (π / 2) hv, miss_ae B hf j (-π / 2) hv] with h G ha d gd f1 f2 r1 r2 m1 m2
  obtain ⟨W, Fu⟩ := gd
  obtain ⟨x, hx⟩ := point_chart d.valid (q j) hv
  have hfit := Fie.fit_len B.sites G ha
  refine once_of G hfit.1 hv hx ?_
  by_cases hq : x ∈ range q
  · obtain ⟨m, rfl⟩ := hq
    exact fun t₁ t₂ h1 h2 => ((eta_iff G m t₁).1 h1).trans ((eta_iff G m t₂).1 h2).symm
  have hxD : x ∈ points (dsk k u q L R j h) := by
    have h1 : pt x ∈ pt '' points ((len k u q L R j h).window (q j)) := by
      rw [← img_window d.valid, ← hx]; exact mem_image_of_mem _ (mem_image_of_mem pt hv)
    obtain ⟨y, hy, e⟩ := h1
    rwa [← OnePoint.coe_injective e]
  have hne : ∀ m, (len k u q L R j h).chartAt (q j) (pt v) ≠ pt (q m) := fun m e =>
    hq ⟨m, OnePoint.coe_injective (e.symm.trans hx)⟩
  refine fun t₁ t₂ h1 h2 => twice_hit B.sites W Fu f1 f2 (dsk k u q L R j h).isOpen hxD hq (fun i m hs hm => ?_) (fun i m hs hm => ?_) h1 h2
  · rw [← r1 i m hm, ← hx]; exact m1 i m hm hs (hne m)
  · rw [← r2 i m hm, ← hx]; exact m2 i m hm hs (hne m)

/-- **From the disk at a mark to the graph.** -/
theorem once_graph (B : Base k u q L R) (hF : PlaneVersion (sd k) F)
    (hf : ∀ᵐ h ∂plaw (sd k), ∃ e, Fine k u q (L · h) (R · h) (ctr k h) e) (j : ℕ) (h0 : lawAt k u q j ≠ 0) {G : HGraph}
    (hT : ∀ᵐ h ∂lawAt k u q j, Fie.tr' k u q L R j h = G (-Fie.rw' k u q L R j h)) {v : ℂ} (hv : v ∈ H) :
    ∀ᵐ g ∂J (dual k), Once (G g) v := by
  have := N34_5FinDsk.fin_lawAt B j
  have := N34_5FinDsk.prob_plain k
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have hC := given_less (Fie.cell B j) (g := fun _ => ()) measurable_const
  have hn : Measurable fun T : HField => -T := N34_5FinDsk.meas_neg
  have e1 : (lawAt k u q j).map (Fie.rw' k u q L R j) = lawAt k u q j univ • (plainHeights (dual k)).law := by
    have h1 := congrArg (Measure.map Prod.snd) (law_const hC)
    rw [AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable (hC.1.prodMk hC.2.1), Measure.map_snd_prod,
      Measure.map_apply_of_aemeasurable hC.1 MeasurableSet.univ] at h1
    exact h1
  obtain ⟨r, hr, hre⟩ := hC.2.1
  have e2 : (lawAt k u q j).map (fun h => -r h) = lawAt k u q j univ • J (dual k) := by
    rw [← Fie.law_neg, ← Measure.map_smul _ hn.aemeasurable, ← e1, Measure.map_congr hre, Measure.map_map hn hr]; rfl
  have h1 : ∀ᵐ h ∂lawAt k u q j, Once (G (-r h)) v := by
    filter_upwards [once_trv B hF hf j hv, hT, hre] with h a1 a2 a3
    rw [← a3, ← a2]; exact a1
  have h2 := N22_1Fin.ae_map_of_ae' (hn.comp hr) (std_at j) ⟨HField, inferInstance, inferInstance, id, id, measurable_id, measurable_id,
    ae_of_all _ fun _ => rfl⟩ (p := fun g => Once (G g) v) h1
  rw [show (lawAt k u q j).map ((fun T : HField => -T) ∘ r) = _ from e2] at h2
  have h3 : lawAt k u q j univ ≠ 0 := fun h => h0 (Measure.measure_univ_eq_zero.1 h)
  exact (Measure.ae_ennreal_smul_measure_iff h3).1 h2

/-- **Step `VisitStep`: each fixed point is visited once.** -/
theorem visitStep : VisitStep := by
  intro _ h3 h4 K hK G hG hL v hv
  have hk := flw hK
  obtain ⟨F, hF⟩ := exists_version hk
  have d0 : (0 : ℂ) ∈ dyadicSeeds ⊤ := N32_2Fin.zero_mem_dy
  have d1 : (1 : ℂ) ∈ dyadicSeeds ⊤ := ⟨trivial, 0, 1, 0, by simp⟩
  obtain ⟨q, hq, -⟩ := exists_sites (fun _ => 0) 0
  -- one mark before a target with positive probability is enough
  have key : ∀ u ∈ dyadicSeeds ⊤, ∀ j, lawAt (dual K) u q j ≠ 0 → ∀ᵐ g ∂J K, Once (G g) v := by
    intro u hu j h0
    have hq' : Sites q u := ⟨hq.dense, hq.dy, hq.dy hu⟩
    obtain ⟨L, R, B, -, -⟩ := exists_base IGBlueprint.Lib.N32_3Fin.n32_3 h3 h4 hk hF hq'
    have hf : ∀ᵐ h ∂plaw (sd (dual K)), ∃ e, Fine (dual K) u q (L · h) (R · h) (ctr (dual K) h) e :=
      B.geo.mono fun _ hg => chainStep_of_grow growStep _ _ _ _ _ _ hk hq' hg
    have h5 : ∀ᵐ h ∂lawAt (dual K) u q j, Fie.tr' (dual K) u q L R j h = G (-Fie.rw' (dual K) u q L R j h) := by
      have o1 : ∀ᵐ h ∂lawAt (dual K) u q j, Geo (dual K) q (L · h) (R · h) (ctr (dual K) h) := (law_ac j).ae_le B.geo
      have o2 : ∀ᵐ h ∂lawAt (dual K) u q j, ∀ l, Fit (dual K) (L j h) (R j h) l →
          trv (dual K) (q j) l h = G (fld (dual K) (q j) (L j) l h) := (law_ac j).ae_le (hL (q j) (L j) (R j) ⟨(B.left j).2, (B.right j).2⟩)
      filter_upwards [o1, o2, mem_act_ae B j] with h g1 g2 g3
      exact g2 _ (Fie.fit_len hq' g1 g3)
    have h6 := once_graph B hF hf j h0 h5 hv
    rwa [dd hK] at h6
  obtain ⟨i₀, hi₀⟩ := hq.dy d0
  obtain ⟨i₁, hi₁⟩ := hq.dy d1
  by_cases c0 : lawAt (dual K) 1 q i₀ = 0
  · by_cases c1 : lawAt (dual K) 0 q i₁ = 0
    · exfalso
      have e0 : ∀ᵐ h ∂plaw (sd (dual K)), h ∉ act (dual K) 1 q i₀ := measure_eq_zero_iff_ae_notMem.1 (Measure.restrict_eq_zero.1 c0)
      have e1 : ∀ᵐ h ∂plaw (sd (dual K)), h ∉ act (dual K) 0 q i₁ := measure_eq_zero_iff_ae_notMem.1 (Measure.restrict_eq_zero.1 c1)
      have hP := isProb_plaw (good hk)
      obtain ⟨h, h5, h6, -, h7⟩ := (e0.and (e1.and (N32_3Fin.good_ctr hk hF 0))).exists
      have h8 : (ctr (dual K) h).through 0 = (ctr (dual K) h).through 1 := by
        unfold act tm at h5 h6
        rw [hi₀] at h5
        rw [hi₁] at h6
        exact le_antisymm (not_lt.1 h6) (not_lt.1 h5)
      have h9 := h7.thru.val 0 (mem_insert _ _)
      rw [h8, h7.thru.val 1 (Or.inr d1)] at h9
      exact one_ne_zero h9
    · exact key 0 d0 i₁ c1
  · exact key 1 d1 i₀ c0

end IGBlueprint.Lib.N36_2Fin
