import IGBlueprint.Lib.N6_5FinFam
import IGBlueprint.Lib.N6_5FinKern
import IGBlueprint.Lib.N6_5FinRev
import IGBlueprint.S03Data

/-!
# Node 6.5: the pieces of the reversed resampling law

`flip_laws`: beside a fixed holder `c` the reversal of the resampling law and the resampling law
beside the reversed holder are both determined by the independent branches in the pockets of the
reversed holder, with the laws `reverseLaw (chordal k (u i))` and `chordal k (u i).check`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N6_5Fin

open IGBlueprint IGBlueprint.Lib.N5_3Fin
open N9_8 (ispec)

variable {k b : ℝ} {c : Curve} {σ : Side} {v : Word}

theorem sample_holder (hk : ordinary k) (hc : Good c) (hv : v.legal) (hb : -2 < b)
    (ht : Thin σ ∅ c) : HolderLaw k v σ b c (sample k v b σ c) := by
  rw [sample_eq hc]
  exact resample_holder hk hc hv hb Set.finite_empty ht

/-- The glueing of pieces which lie on a curve through all contacts is this curve. -/
theorem glue_of (hc : Good c) {y : Curve} (hy : Good y)
    (hcon : ∀ t ∈ contacts σ c, c.run t ∈ y.trace) {Y : Disks σ c → Curve}
    (hY : ∀ i, Piece c i (Y i)) (hsub : ∀ i, (Y i).trace ⊆ y.trace) : glue hc Y = y := by
  rw [glue_eq hc hY]
  obtain ⟨h0, h1, -⟩ := pasted_chord hc hY
  have hsub : (pastedPath hc hY).trace ⊆ y.trace := by
    rw [pasted_trace]
    rintro _ ⟨x, hx, rfl⟩
    by_cases hn : x ∈ contacts σ c
    · rw [paste_contact hc hn]; exact hcon x hn
    obtain ⟨p, hp, hs, hu⟩ := interval_exists hc hx hn
    refine hsub (diskOf hp hs) ?_
    rw [in_pasted hc hY hp hs]
    exact mem_image_of_mem _ (Ioo_subset_Icc_self hu)
  have e0 : (pastedPath hc hY).start = y.start := h0.trans hy.2.1.symm
  have e1 : (pastedPath hc hY).finish = y.finish := h1.trans hy.2.2.1.symm
  have f0 : y.firstTime {y.start} = 0 := N14_1.firstTime_start rfl
  have f1 : y.firstTime {y.finish} = 1 := N14_1.firstTime_finish hy.1 rfl
  have hb := N3_2.between_simple hy.1 (pasted_simple hc hY) hsub (by
    rw [e0, e1]
    exact ⟨N9_8.run_mem_trace y 0, N9_8.run_mem_trace y 1, by rw [f0, f1]; exact zero_le_one⟩)
  rw [← hb, e0, e1]
  exact N14_1.between_chord hy.1 rfl rfl

/-- The contacts of the reversed holder lie on the reversed pasted curve. -/
theorem flip_contact (hc : Good c) {y : Curve} (hy : Pasted c y σ) {t : ℝ}
    (ht : t ∈ contacts σ.opp (changeEnds c)) : (changeEnds c).run t ∈ (changeEnds y).trace := by
  have hc' := good_changeEnds hc
  have hy' := good_changeEnds (good_pasted hy)
  rcases shore_cases ht.2 with e | ⟨x, hx, e⟩
  · rw [e, ← hy'.2.2.1]; exact N9_8.run_mem_trace _ 1
  · by_cases h0 : x = 0
    · rw [e, h0, show realPt 0 = pt 0 by simp [realPt], ← hy'.2.1]
      exact N9_8.run_mem_trace _ 0
    · have h1 : realPt x ∈ (changeEnds c).trace := e ▸ N9_8.run_mem_trace _ t
      have h2 := (mem_changeEnds h0).1 h1
      rw [e, mem_changeEnds h0]
      refine hy.2.2.1 _ ⟨h2, N9_8.mem_physicalRay.2 ?_⟩
      have h3 : 0 < σ.opp.sign * x := lt_of_le_of_ne hx fun he => by
        rcases mul_eq_zero.1 he.symm with h | h
        · cases σ <;> simp [Side.sign, Side.opp] at h
        · exact h0 h
      have h4 := sym_exchange.sign x h0 _ h3
      rwa [N6_6.opp_sign, neg_neg] at h4

/-- **The reversed pasted curve is the glueing of its branches.** -/
theorem flip_glue (hc : Good c) {y : Curve} (hy : Pasted c y σ)
    {x : Disks σ.opp (changeEnds c) → ℝ} {p q : Disks σ.opp (changeEnds c) → Pocket}
    (hF : ∀ i, Mate c (x i) (p i) (q i) ∧ (p i).side = σ ∧ (q i).side = σ.opp ∧ (q i).dom = i.val) :
    glue (good_changeEnds hc)
      (fun i => ((q i).branch (changeEnds y)).map (q i).chart) = changeEnds y := by
  have hg : ∀ i, Good ((q i).branch (changeEnds y)) := fun i => by
    obtain ⟨h1, h2, h3, h4⟩ := hF i
    rw [h1.branch hc hy h2]
    exact good_changeEnds (branch_good hy h1.fst.1 h2)
  refine glue_of (good_changeEnds hc) (good_changeEnds (good_pasted hy))
    (fun t ht => flip_contact hc hy ht) (fun i => ?_) fun i => ?_
  · obtain ⟨h1, h2, h3, h4⟩ := hF i
    have := piece_of_good (good_changeEnds hc) h1.snd.1 h3 (hg i)
    rwa [show diskOf h1.snd.1 h3 = i from Subtype.ext h4] at this
  · obtain ⟨h1, h2, h3, h4⟩ := hF i
    rw [N19_2.trace_map_eq (hg i).2.2.2 h1.snd.1.2.2.2.2.1.1.1.2]
    exact (N6_6Compose.map_branch h1.snd.1 (N6_6Pocket.simple_changeEnds hy.2.1)
      (N6_6Exchange.follows_flip hc.1 hy h1.fst h1.snd h1.at_mark h2).1).image_subset

theorem opp_family {c' : Curve} {ι : Type} {q : ι → Pocket} (P : Measure Curve)
    [IsProbabilityMeasure P] (hm : ∀ i, AEMeasurable (fun y => (q i).branch (changeEnds y)) P)
    [Countable ι] (hi : iIndepFun (fun i y => (q i).branch (changeEnds y)) P)
    (_ : ∀ i, (q i).ofChord c') :
    (∀ i, AEMeasurable (q i).branch (P.map changeEnds)) ∧
      iIndepFun (fun i => (q i).branch) (P.map changeEnds) ∧
      ∀ i, (P.map changeEnds).map (q i).branch = P.map fun y => (q i).branch (changeEnds y) := by
  have me := N17_2Rev.measurable_changeEnds
  have := (Measure.isProbabilityMeasure_map_iff (μ := P) me.aemeasurable).2 inferInstance
  have h1 : ∀ i, AEMeasurable (q i).branch (P.map changeEnds) := fun i => by
    have h2 : AEMeasurable (fun y => (q i).branch (changeEnds y))
        ((P.map changeEnds).map changeEnds) := by
      rw [map_invol me changeEnds_invol]; exact hm i
    have h3 := h2.comp_measurable me
    have e : (fun y => (q i).branch (changeEnds y)) ∘ changeEnds = (q i).branch := by
      funext y; show (q i).branch (changeEnds (changeEnds y)) = _; rw [changeEnds_invol]
    rwa [e] at h3
  have h2 : ∀ i, (P.map changeEnds).map (q i).branch = P.map fun y => (q i).branch (changeEnds y) :=
    fun i => AEMeasurable.map_map_of_aemeasurable (h1 i) me.aemeasurable
  refine ⟨h1, ?_, h2⟩
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map₀' h1,
    AEMeasurable.map_map_of_aemeasurable (aemeasurable_pi_iff.2 h1) me.aemeasurable]
  simp only [h2]
  exact (iIndepFun_iff_map_fun_eq_infinitePi_map₀' hm).1 hi

variable {x : Disks σ.opp (changeEnds c) → ℝ} {p q : Disks σ.opp (changeEnds c) → Pocket}
  {u : Disks σ.opp (changeEnds c) → Word}

/-- The laws and the independence of the branches. -/
theorem flip_basic (hk : ordinary k) (hc : Good c) (hv : v.legal) (hb : -2 < b)
    (ht : Thin σ ∅ c) (ht' : Thin σ.opp ∅ (changeEnds c))
    (hF : ∀ i, Mate c (x i) (p i) (q i) ∧ (p i).side = σ ∧ (q i).side = σ.opp ∧ (q i).dom = i.val)
    (hu : ∀ i, (u i).legal ∧ (p i).readsWord v (u i) b) :
    IsProbabilityMeasure ((sample k v b σ c).map changeEnds) ∧
    IsProbabilityMeasure (sample k v.check b σ.opp (changeEnds c)) ∧
    (∀ᵐ y ∂sample k v.check b σ.opp (changeEnds c), Pasted (changeEnds c) y σ.opp) ∧
    (∀ᵐ y ∂sample k v b σ c, Pasted c y σ) ∧
    (∀ i, AEMeasurable (q i).branch ((sample k v b σ c).map changeEnds)) ∧
    (∀ i, AEMeasurable (q i).branch (sample k v.check b σ.opp (changeEnds c))) ∧
    iIndepFun (fun i => (q i).branch) ((sample k v b σ c).map changeEnds) ∧
    iIndepFun (fun i => (q i).branch) (sample k v.check b σ.opp (changeEnds c)) ∧
    (∀ i, ((sample k v b σ c).map changeEnds).map (q i).branch = reverseLaw (chordal k (u i))) ∧
    ∀ i, (sample k v.check b σ.opp (changeEnds c)).map (q i).branch = chordal k (u i).check := by
  have hc' := good_changeEnds hc
  have := countable_disks (σ := σ.opp) hc'
  have me := N17_2Rev.measurable_changeEnds
  have hv' := N7_1K.legal_check hv
  obtain ⟨hP1, hP2, hP3, hP4⟩ := sample_holder hk hc hv hb ht
  obtain ⟨hQ1, hQ2, hQ3, hQ4⟩ := sample_holder hk hc' hv' hb ht'
  set P := sample k v b σ c with hPd
  set Q := sample k v.check b σ.opp (changeEnds c) with hQd
  -- the laws under `Q`
  have lQ : ∀ i, HasLawOn Q (q i).branch (chordal k (u i).check) := by
    intro i
    obtain ⟨h1, h2, h3, h4⟩ := hF i
    obtain ⟨w', hw', hl⟩ := hQ3 (q i) h1.snd.1 h3
    rwa [reads_chordal hk.1 hw' (h1.reads (hu i).2)] at hl
  -- the laws under `P`
  have eP : ∀ i, (fun y => changeEnds ((p i).branch y)) =ᵐ[P]
      fun y => (q i).branch (changeEnds y) := by
    intro i
    obtain ⟨h1, h2, h3, h4⟩ := hF i
    filter_upwards [hP2] with y hy
    exact (h1.branch hc hy h2).symm
  have lP : ∀ i, HasLawOn P (p i).branch (chordal k (u i)) := by
    intro i
    obtain ⟨h1, h2, h3, h4⟩ := hF i
    obtain ⟨w', hw', hl⟩ := hP3 (p i) h1.fst.1 h2
    rwa [reads_chordal hk.1 hw' (hu i).2] at hl
  have hp_inj : Function.Injective fun i => (p i).dom := fun i j h =>
    Subtype.ext (by
      rw [← (hF i).2.2.2, ← (hF j).2.2.2]
      exact mates_dom (hF i).1 (hF j).1 h)
  have hq_inj : Function.Injective fun i => (q i).dom := fun i j h =>
    Subtype.ext (by rw [← (hF i).2.2.2, ← (hF j).2.2.2]; exact h)
  have iP0 : iIndepFun (fun i => (p i).branch) P :=
    indep_family hP4 (fun i => ⟨(hF i).1.fst.1, (hF i).2.1⟩) hp_inj
  have iP1 : iIndepFun (fun i y => (q i).branch (changeEnds y)) P :=
    (iP0.comp (fun _ => changeEnds) fun _ => me).congr eP
  have mP1 : ∀ i, AEMeasurable (fun y => (q i).branch (changeEnds y)) P := fun i =>
    (me.comp_aemeasurable (lP i).1).congr (eP i)
  obtain ⟨k1, k2, k3⟩ := opp_family P mP1 iP1 fun i => (hF i).1.snd.1
  have lP' : ∀ i, (P.map changeEnds).map (q i).branch = reverseLaw (chordal k (u i)) := by
    intro i
    rw [k3 i, ← Measure.map_congr (eP i), reverseLaw, ← (lP i).2,
      AEMeasurable.map_map_of_aemeasurable me.aemeasurable (lP i).1]
    rfl
  have iQ : iIndepFun (fun i => (q i).branch) Q :=
    indep_family hQ4 (fun i => ⟨(hF i).1.snd.1, (hF i).2.2.1⟩) hq_inj
  exact ⟨(Measure.isProbabilityMeasure_map_iff me.aemeasurable).2 hP1, hQ1, hQ2, hP2, k1,
    fun i => (lQ i).1, k2, iQ, lP', fun i => (lQ i).2⟩

theorem flip_laws (hk : ordinary k) (hc : Good c) (hv : v.legal) (hb : -2 < b)
    (ht : Thin σ ∅ c) (ht' : Thin σ.opp ∅ (changeEnds c))
    (hF : ∀ i, Mate c (x i) (p i) (q i) ∧ (p i).side = σ ∧ (q i).side = σ.opp ∧ (q i).dom = i.val)
    (hu : ∀ i, (u i).legal ∧ (p i).readsWord v (u i) b)
    (hac : ∀ i, reverseLaw (chordal k (u i)) ≪ chordal k (u i).check) :
    IsProbabilityMeasure ((sample k v b σ c).map changeEnds) ∧
    IsProbabilityMeasure (sample k v.check b σ.opp (changeEnds c)) ∧
    (∀ᵐ y ∂sample k v.check b σ.opp (changeEnds c), Pasted (changeEnds c) y σ.opp) ∧
    ∃ G : (Disks σ.opp (changeEnds c) → Curve) → Curve, Measurable G ∧
      (∀ i, AEMeasurable (q i).branch ((sample k v b σ c).map changeEnds)) ∧
      (∀ i, AEMeasurable (q i).branch (sample k v.check b σ.opp (changeEnds c))) ∧
      iIndepFun (fun i => (q i).branch) ((sample k v b σ c).map changeEnds) ∧
      iIndepFun (fun i => (q i).branch) (sample k v.check b σ.opp (changeEnds c)) ∧
      (∀ᵐ y ∂(sample k v b σ c).map changeEnds, G (fun i => (q i).branch y) = y) ∧
      (∀ᵐ y ∂sample k v.check b σ.opp (changeEnds c), G (fun i => (q i).branch y) = y) ∧
      (∀ i, ((sample k v b σ c).map changeEnds).map (q i).branch = reverseLaw (chordal k (u i))) ∧
      ∀ i, (sample k v.check b σ.opp (changeEnds c)).map (q i).branch = chordal k (u i).check := by
  have hc' := good_changeEnds hc
  have := countable_disks (σ := σ.opp) hc'
  have me := N17_2Rev.measurable_changeEnds
  have hP1 := (sample_holder hk hc hv hb ht).1
  obtain ⟨iP, hQ1, hQ2, hP2, k1, mQ, k2, iQ, lP', lQ⟩ := flip_basic hk hc hv hb ht ht' hF hu
  set P := sample k v b σ c with hPd
  set Q := sample k v.check b σ.opp (changeEnds c) with hQd
  -- the recovering map
  have hm : ∀ i, AEMeasurable (fun y : Curve => y.map (q i).chart) (chordal k (u i).check) :=
    fun i => ae_chart hk.1 (hF i).1.snd.1 (N7_1K.legal_check (hu i).1).1
  let G : (Disks σ.opp (changeEnds c) → Curve) → Curve := fun Z => glue hc' fun i => (hm i).mk _ (Z i)
  have hG : Measurable G := (measurable_glue hc').comp
    (measurable_pi_iff.2 fun i => (hm i).measurable_mk.comp (measurable_pi_apply i))
  have rec_of : ∀ y, Pasted (changeEnds c) y σ.opp →
      (∀ i, ((q i).branch y).map (q i).chart = (hm i).mk _ ((q i).branch y)) →
        G (fun i => (q i).branch y) = y := by
    intro y hy h
    show glue hc' (fun i => (hm i).mk _ ((q i).branch y)) = y
    have e : (fun i => (hm i).mk _ ((q i).branch y)) = arms (changeEnds c) σ.opp y := by
      funext i
      obtain ⟨h1, h2, h3, h4⟩ := hF i
      rw [← h i, arms_any hc' hy h1.snd.1 h3]
      exact congrArg _ (Subtype.ext h4)
    rw [e]
    exact glue_arms hc' hy
  have mk0 : ∀ i, ∀ᵐ z ∂chordal k (u i).check, z.map (q i).chart = (hm i).mk _ z := fun i =>
    (hm i).ae_eq_mk
  have gQ : ∀ᵐ y ∂Q, G (fun i => (q i).branch y) = y := by
    have h1 : ∀ᵐ y ∂Q, ∀ i, ((q i).branch y).map (q i).chart = (hm i).mk _ ((q i).branch y) :=
      ae_all_iff.2 fun i => ae_of_ae_map (mQ i) (by rw [lQ i]; exact mk0 i)
    filter_upwards [hQ2, h1] with y h2 h3 using rec_of y h2 h3
  have gP : ∀ᵐ y ∂P.map changeEnds, G (fun i => (q i).branch y) = y := by
    have h1 : ∀ᵐ y ∂P.map changeEnds, ∀ i,
        ((q i).branch y).map (q i).chart = (hm i).mk _ ((q i).branch y) :=
      ae_all_iff.2 fun i => ae_of_ae_map (k1 i) (by
        rw [lP' i]
        have e : ∀ᵐ z ∂reverseLaw (chordal k (u i)), z.map (q i).chart = (hm i).mk _ z :=
          (hac i).ae_le (mk0 i)
        exact e)
    refine AeFactor.ae_map_of_ae me ?_
    filter_upwards [hP2, ae_of_ae_map me.aemeasurable h1] with y h2 h3
    have h4 := flip_glue hc h2 hF
    simp only [h3] at h4
    exact h4
  exact ⟨iP, hQ1, hQ2, G, hG, k1, mQ, k2, iQ, gP, gQ, lP', lQ⟩

end IGBlueprint.Lib.N6_5Fin
