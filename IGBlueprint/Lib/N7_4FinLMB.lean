import IGBlueprint.Lib.N7_4FinLMA

/-!
# Node 7.4: the two orders give the same cut lines for a constant word

`ext_flat`: for a constant word every kernel of the form `ExtF` gives the joint law of the two lines.
`laws_eq`: for a constant word `lawA` and `lawB` agree at small radii.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N7_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N17_2Chart (aff)
open IGBlueprint.Lib.N7_3Fin (Fit Facts sign_opp realPt_zero realPt_inj realPt_mem)
open IGBlueprint.Lib.N8_3Fin (cut farSet measurable_cut)
open IGBlueprint.Lib.N10_6Fin (ES)
open IGBlueprint.Lib.N10_7Fin (exitS)

variable {k : ℝ} {s : Side} {w : Word}

/-! ### The thresholds -/

/-- The first line of the constant word misses the ray `s`. -/
theorem flat_avoid (hk : 0 < k) (h : St k s w 0) {r : ℝ} (hr : 0 ≤ r) : avoid k ≤ (flat k w).cum s r := by
  obtain ⟨X, hX, hm⟩ := exists_small w
  have h1 := N8_1Fin.cum_of_ready h.out s
  rw [oword_small hk h.rdy.1 hm s s le_rfl hX, N7_3Fin.sign_sq, one_mul] at h1
  rw [flat_cum hk w s hr]
  unfold avoid
  linarith

/-- The second line of the constant word misses the opposite ray. -/
theorem oflat_avoid (hk : 0 < k) (h : St k s w 0) {r : ℝ} (hr : 0 ≤ r) :
    avoid k ≤ (oword k s (flat k w) 0).cum s.opp r := by
  have h1 := N8_1Fin.cum_of_ready h.rdy s.opp
  rw [oword_flat hk w s s.opp hr, sign_opp, neg_mul, N7_3Fin.sign_sq]
  unfold avoid
  linarith

/-- Almost every stage of a legal word above the threshold leaves a small ball, before it meets the ray. -/
theorem ae_cl (hk : ordinary k) {v : Word} (hv : v.legal) {d : Side} (h : ∀ r, 0 ≤ r → avoid k ≤ v.cum d r)
    {R : ℝ} (hR : 0 < R) (hm : ∀ x ∈ v.marks, x ≠ 0 → R < |x|) :
    ∀ᵐ a ∂stageLaw k v, Cl (farSet R) d a := by
  have h1 : ∀ᵐ a ∂stageLaw k v, a.path ∈ Gd d :=
    ae_of_ae_map (f := Stage.path) (PathMeasurable.aemeasurable_path hk.1 hv.1) ((ae_gd hk hv h).mono fun c h => h.2.2)
  filter_upwards [ae_leaves hk (N5_2.ready_of_legal hv) hm, h1] with a h2 h3
  refine ⟨h2, h3.2.2.mono_left ?_⟩
  show (a.segment (exT R a)).trace ⊆ _
  rw [(seg_facts hR h2).1]
  unfold cut
  rw [N6_3Fin.trace_through]
  exact image_mono (Icc_subset_Icc le_rfl (N2_9.firstTime_le_one _ _))

/-! ### The kernel -/

/-- A stage that ends at the pole: its region is the pocket of its path. -/
theorem rch_top {v : Word} {a : Stage} {Y : Curve} (hF : Fit s v a) (ha : a.path = Y) (hY : Y.finish = pole) :
    rch s a = (pk s.opp Y).chart ∧ hout k s v a = fun y => (pk s.opp Y).pocketHeights v k y + -hh k s := by
  have hl : a.life = ⊤ := by
    by_contra hne
    have h5 := N7_3Fin.finish_eq hF.gen
    rw [ite_eq_right hne, ha, hY] at h5
    exact OnePoint.coe_ne_infty _ h5.symm
  constructor
  · unfold rch
    rw [ite_eq_left hl, ha]
  · unfold hout rht
    rw [ite_eq_left hl, ha]

/-- The joint law of the two lines of a constant word has mass one. -/
theorem flat_jw_one (hk : ordinary k) {v : Word} (hv : v.legal) (h : ∀ r, 0 ≤ r → avoid k ≤ v.cum s r) :
    Jw k s v 0 univ = 1 := by
  have : IsProbabilityMeasure (v.field k) := N7_1F.isProb_word k v
  have hm := meas_two (s := s) hk.1 hv.1 0
  have : IsProbabilityMeasure ((v.field k).map fun h => (graphPath k v h, lin2 k s v 0 h)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  unfold Jw
  rw [Measure.restrict_eq_self_of_ae_mem, measure_univ]
  refine (ae_map_iff hm.aemeasurable (measurable_fst (measurableSet_gd s))).2 ?_
  exact (ae_chordal hk.1 hv.1).1 ((ae_gd hk hv h).mono fun c h => h.2.2)

/-- **For a constant word every kernel gives the joint law.** -/
theorem ext_flat (hk : ordinary k) {v : Word} (hv : v.legal) (hr : Raywise v) (ho : (oword k s v 0).legal)
    (h1 : ∀ r, 0 ≤ r → avoid k ≤ v.cum s r) (h2 : ∀ r, 0 ≤ r → avoid k ≤ (oword k s v 0).cum s.opp r)
    {J₂ : Curve → Measure Curve} (hJ : ExtF k s v 0 J₂) {Ψ : Curve × Curve → ℝ≥0∞} (hΨ : Measurable Ψ) :
    ∫⁻ z, Ψ z ∂Jw k s v 0 = ∫⁻ Y, ∫⁻ c, Ψ (c, Y) ∂J₂ Y ∂chordal k (oword k s v 0) := by
  obtain ⟨-, -, K₂, hKm, hK1, hK, hKa⟩ := pair_const_jw (s := s) hk hv hr ho
  simp only [aff_zero', N1_1.map_id] at hK
  have hor := N5_2.ready_of_legal ho
  have hpo : IsProbabilityMeasure (chordal k (oword k s v 0)) :=
    StageLaw.isProbabilityMeasure_chordal hk.1 ho.1
  have hpp : IsProbabilityMeasure (paired k (oword k s v 0)) := N4_5K.isProb_paired hk hor
  have hone : ∀ᵐ Y ∂chordal k (oword k s v 0), K₂ Y univ = 1 := by
    have e1 := hK (fun _ => 1) aemeasurable_const
    simp only [lintegral_one] at e1
    rw [flat_jw_one hk hv h1] at e1
    refine ae_eq_of_ae_le_of_lintegral_le (g := fun _ => (1 : ℝ≥0∞)) (Eventually.of_forall hK1) ?_
      aemeasurable_const ?_
    · rw [← e1]; exact ENNReal.one_ne_top
    · rw [lintegral_one, measure_univ, ← e1]
  rw [hK Ψ hΨ.aemeasurable]
  refine lintegral_congr_ae ?_
  filter_upwards [hone, hKa, hJ.2.2, ae_region hk hor s, ae_gd hk ho h2] with Y e1 hY
    ⟨b, hb, hbR, hbF, _, b1⟩ ⟨a', ha', haR', haF', _, hfit⟩ ⟨_, hL, hg⟩
  have e2 : K₂ Y = J₂ Y := by
    rcases hY with h0 | ⟨a, o, ha, -, hF, -, ho2, -, ho3⟩
    · rw [h0] at e1; exact absurd e1 (by simp)
    · obtain rfl : a' = b := facts_eq haF' hbF haR' (ha'.trans hb.symm)
      have hF' : Fit s (oword k s v 0) a' :=
        hfit (by rw [ha']; exact hg.2.1) (by rw [ha']; exact hg.2.2)
      obtain ⟨o', -, ho2', -, ho3'⟩ := b1 hF'
      obtain ⟨c1, c2⟩ := rch_top (k := k) hF ha hg.1
      obtain ⟨c3, c4⟩ := rch_top (k := k) hF' ha' hg.1
      rw [c1] at ho2
      rw [c3] at ho2'
      have hE := (side1_pk hL hg).emb
      obtain rfl : o = o' := realPt_inj (hE.inj (realPt_mem _) (realPt_mem _) (ho2.trans ho2'.symm))
      rw [ho3, ho3', c1, c2, c3, c4]
  rw [e2]

/-! ### The two orders -/

/-- Two functions with sum at most one. -/
theorem lawA_add (hk : 0 < k) (hw : w.ordered) (R : ℝ) {G G' : Curve × Curve → ℝ≥0∞} (h : ∀ z, G z + G' z ≤ 1) :
    lawA k s w R G + lawA k s w R G' ≤ 1 := by
  have : IsProbabilityMeasure (stageLaw k w) := StageLaw.isProbabilityMeasure_stageLaw hk hw
  unfold lawA
  refine (le_lintegral_add _ _).trans ((lintegral_mono fun a => ?_).trans (lintegral_one.trans measure_univ).le)
  have : IsProbabilityMeasure (chordal k (sw k s (hh k s) w a (exT R a))) :=
    StageLaw.isProbabilityMeasure_chordal hk (wdOf_ordered k _ _)
  exact (le_lintegral_add _ _).trans ((lintegral_mono fun Y => h _).trans (lintegral_one.trans measure_univ).le)

theorem lawB_add (hk : 0 < k) (R : ℝ) {G G' : Curve × Curve → ℝ≥0∞} (h : ∀ z, G z + G' z ≤ 1) :
    lawB k s w R G + lawB k s w R G' ≤ 1 := by
  have : IsProbabilityMeasure (stageLaw k (oword k s w 0)) :=
    StageLaw.isProbabilityMeasure_stageLaw hk (N5_2.word_ordered _ _ _ _)
  unfold lawB
  refine (le_lintegral_add _ _).trans ((lintegral_mono fun a => ?_).trans (lintegral_one.trans measure_univ).le)
  have : IsProbabilityMeasure (chordal k (sw k s.opp (-hh k s) (oword k s w 0) a (exT R a))) :=
    StageLaw.isProbabilityMeasure_chordal hk (wdOf_ordered k _ _)
  exact (le_lintegral_add _ _).trans ((lintegral_mono fun Y => h _).trans (lintegral_one.trans measure_univ).le)

/-- **For the constant word the two orders give the same cut lines.** -/
theorem laws_eq (hk : ordinary k) (h41 : N5_2Fin.Local41 k) (hy : YCut k) (hm : MCut k) (h : St k s w 0) :
    ∃ X : ℝ, 0 < X ∧ ∀ R, 0 < R → R < X → ∀ G : Curve × Curve → ℝ≥0∞, Measurable G → (∀ z, G z ≤ 1) →
      lawA k s (flat k w) R G = lawB k s (flat k w) R G := by
  have h0 := flat_st hk.1 h
  have hv := flat_legal hk.1 h.rdy
  have hr := flat_raywise hk.1 w
  have ho := oword_flat_legal hk.1 h.rdy h.out
  have a1 : ∀ r, 0 ≤ r → avoid k ≤ (flat k w).cum s r := fun r => flat_avoid hk.1 h
  have a2 : ∀ r, 0 ≤ r → avoid k ≤ (oword k s (flat k w) 0).cum s.opp r := fun r => oflat_avoid hk.1 h
  obtain ⟨X, hX, hX'⟩ := exists_small (flat k w)
  obtain ⟨X₁, hX₁, hX₁'⟩ := exists_small (oword k s (flat k w) 0)
  refine ⟨min X X₁, lt_min hX hX₁, fun R hR hRX G hG hG1 => ?_⟩
  have c1 := ae_cl hk hv a1 hR fun x hx hx0 => (hRX.trans_le (min_le_left _ _)).trans_le (hX' x hx hx0)
  have c2 := ae_cl hk ho a2 hR fun x hx hx0 => (hRX.trans_le (min_le_right _ _)).trans_le (hX₁' x hx hx0)
  have hP := pair_const_jw (s := s) hk hv hr ho
  have hfin : IsFiniteMeasure (Jw k s (flat k w) 0) := hP.fin
  obtain ⟨J₂, hJ₂⟩ := ext_kernelF hk (by simp) h0
  have hC := measurable_cut R
  have hcc : Measurable fun z : Curve × Curve => (cut R z.1, cut R z.2) :=
    (hC.comp measurable_fst).prodMk (hC.comp measurable_snd)
  have hG' : Measurable fun z => 1 - G z := measurable_const.sub hG
  have hGG : ∀ z, G z + (1 - G z) = 1 := fun z => add_tsub_cancel_of_le (hG1 z)
  have key : ∀ {H : Curve × Curve → ℝ≥0∞}, Measurable H →
      ∫⁻ z, H (cut R z.1, cut R z.2) ∂Jw k s (flat k w) 0 ≤ lawA k s (flat k w) R H ∧
      ∫⁻ z, H (cut R z.1, cut R z.2) ∂Jw k s (flat k w) 0 ≤ lawB k s (flat k w) R H := fun {H} hH =>
    ⟨line_A hk h41 hm h0 hR c1 hP.fst hH, by
      rw [ext_flat hk hv hr ho a1 a2 hJ₂ (Ψ := fun z => H (cut R z.1, cut R z.2)) (hH.comp hcc)]
      exact line_B hk h41 hy h0 hR c2 hJ₂ hH⟩
  obtain ⟨p1, p2⟩ := key hG
  obtain ⟨q1, q2⟩ := key hG'
  have hsum : ∫⁻ z, G (cut R z.1, cut R z.2) ∂Jw k s (flat k w) 0 +
      ∫⁻ z, (1 - G (cut R z.1, cut R z.2)) ∂Jw k s (flat k w) 0 = 1 := by
    rw [← lintegral_add_left (f := fun z : Curve × Curve => G (cut R z.1, cut R z.2)) (hG.comp hcc)]
    simp only [hGG, lintegral_one]
    exact flat_jw_one hk hv a1
  have hq : ∫⁻ z, (1 - G (cut R z.1, cut R z.2)) ∂Jw k s (flat k w) 0 ≠ ⊤ := fun e => by
    rw [e, add_top] at hsum
    exact ENNReal.top_ne_one hsum
  have back : ∀ {x y : ℝ≥0∞}, x + y ≤ 1 → ∫⁻ z, (1 - G (cut R z.1, cut R z.2)) ∂Jw k s (flat k w) 0 ≤ y →
      x ≤ ∫⁻ z, G (cut R z.1, cut R z.2) ∂Jw k s (flat k w) 0 := fun {x y} h1 h2 =>
    ENNReal.le_of_add_le_add_right hq (((add_le_add le_rfl h2).trans h1).trans hsum.ge)
  have e1 := le_antisymm (back (lawA_add hk.1 hv.1 R fun z => (hGG z).le) q1) p1
  have e2 := le_antisymm (back (lawB_add hk.1 R fun z => (hGG z).le) q2) p2
  exact e1.trans e2.symm

end IGBlueprint.Lib.N7_4Fin
