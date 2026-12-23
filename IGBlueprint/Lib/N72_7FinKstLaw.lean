import IGBlueprint.Lib.N72_7FinFst
import IGBlueprint.Lib.N72_7FinFkrDefs
import IGBlueprint.Lib.N72_3FinRooGrm

/-!
# Node 72.7, `StartP`: the pair with its mark at the driver, near its start

`U1 c`: the word with the start `0` and one mark at the gap `0`. `word_U1`: the opened word has this mark at `0` on the right, so it is `Wc`. `lc_U1`: the local field is read like the
one of a word with a distant mark (`start_field` of `StartStep` can be used). `gw_ae`: almost every pair has partners `k`, `g` with the word `Wc`. `exists_set1`: a measurable set of
local fields whose members all come from such a pair, and a measurable function which reads the driver up to the exit.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_7Fin.Kst

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N24_1Fin IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N5_2Fin IGBlueprint.Lib.N6_3Nest
open IGBlueprint.Lib.CurveBorel IGBlueprint.Lib.PathMeasurable
open IGBlueprint.Lib.N72_5Fin (sE sym_sE sE_real ee nn rn rn_mem transfer ae_image)
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N72_0Fin.Loj (op op_im Fit lc graph_with surv_disk meas_loc measurable_rs)
open IGBlueprint.Lib.N72_7Fin.Fst
open IGBlueprint.Lib.N72_7Fin.Fkr (Wc cp)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

variable {x R q b C c : ℝ} {β : ℂ → ℝ} {𝒢 : Set HField}

/-! ### The word -/

/-- The start `0`, one mark at the gap `0`. -/
abbrev U1 (c : ℝ) : CircleWord := .one 0 0 c

theorem U1_ix (i : (U1 c).Idx) : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _

theorem U1_offset (i : (U1 c).Idx) : (U1 c).offset i = 0 := by
  rw [U1_ix i]
  show 2 * π * ((0 : ℤ) : ℝ) = 0
  simp

theorem U1_gap (i : (U1 c).Idx) : (U1 c).gap i = 0 := by
  rw [U1_ix i]
  show 0 + 2 * π * ((0 : ℤ) : ℝ) - 0 = 0
  simp

theorem U1_v (i : (U1 c).Idx) : (U1 c).v i = 0 := by rw [U1_ix i]; rfl

theorem U1_total : (U1 c).total = c := Fin.sum_univ_one _

theorem U1_legal (hc : -2 < c) : (U1 c).legal := by
  have h := N35_2Fin.one_legal (w := 0) (x := 0) ⟨le_rfl, Real.two_pi_pos.le⟩ hc
  rwa [add_zero] at h

theorem U1_marks (i : (U1 c).Idx) : cis ((U1 c).v i) ≠ (op (U1 c) x R).poleImage := by
  rw [U1_v]; exact cis_ne_pole (o := op (U1 c) x R) (z0 _ _ _)

theorem U1_loc (i : (U1 c).Idx) : (op (U1 c) x R).location i = 0 := by
  have hz := z0 (U1 c) x R
  unfold Opening.location
  rw [show (op (U1 c) x R).a.v i = 0 from U1_v i, show cis 0 = (op (U1 c) x R).f 0 from (f_zero hz).symm, inv_f hz (by simp)]
  rfl

/-- **The opened word.** -/
theorem word_U1 : (op (U1 c) x R).word = ⟨[], [(0, c)]⟩ := by
  have hp := (pivot_spec (op (U1 c) x R) (z0 _ _ _)).1.1
  have h1 : ∀ i : (U1 c).Idx, (op (U1 c) x R).a.gap i = 0 := U1_gap
  refine congrArg₂ Word.mk ?_ ?_
  · refine (congrArg _ (List.filter_eq_nil_iff.2 fun i _ => ?_)).trans List.map_nil
    rw [h1 i, decide_eq_true_iff]; exact not_lt.2 hp.le
  · refine (congrArg _ (List.filter_eq_self.2 fun i _ => ?_)).trans ?_
    · rw [h1 i, decide_eq_true_iff]; exact hp
    · exact congrArg (fun t : ℝ => [(t, c)]) (U1_loc (x := x) (R := R) (c := c) (0 : Fin 1))

theorem U1_valid (hc : -2 < c) (hR : 0 < R) (hR1 : 8 * R < 1) : (op (U1 c) x R).valid := by
  have e : |(op (U1 c) x R).x| = 7 * R / 4 := abs_of_pos (show 0 < 7 * R / 4 by positivity)
  refine ⟨U1_legal hc, hR, by rw [op_im]; exact hR1, U1_marks, ?_, fun h => ?_⟩
  · rw [e]; constructor <;> show _ < _ <;> simp only [op] <;> linarith
  · rw [word_U1] at h
    have h0 : (op (U1 c) x R).x = 0 := by
      rcases h with h | ⟨i, _⟩ | ⟨i, h⟩
      · exact h
      · exact i.elim0
      · rw [← h, show i = (0 : Fin 1) from Subsingleton.elim (α := Fin 1) _ _]; rfl
    rw [h0, abs_zero] at e; linarith

/-- **The local field is read like that of a word with a distant mark.** -/
theorem lc_U1 {V : CircleWord} (h : Fit V x R) (ht : V.total = c) (ho : ∀ i, V.offset i = 0) (hc : -2 < c) (b C : ℝ) : lc V x R q b C = lc (U1 c) x R q b C := by
  have hv' := U1_valid (x := x) hc h.pos h.small
  have ht' : V.total = (U1 c).total := ht.trans U1_total.symm
  have ew : (op V x R).a.w = (op (U1 c) x R).a.w := h.zero
  have ep : (op V x R).poleImage = (op (U1 c) x R).poleImage := by unfold Opening.poleImage; rw [ew]; rfl
  have ef : (op V x R).f = (op (U1 c) x R).f := by funext z; unfold Opening.f; rw [ep]; rfl
  have ev : (op V x R).pivot = (op (U1 c) x R).pivot := by unfold Opening.pivot; rw [ew, ep]
  have es : (op V x R).a.strength q = (op (U1 c) x R).a.strength q := by
    unfold CircleWord.strength; rw [show (op V x R).a.total = (op (U1 c) x R).a.total from ht']
  have el : (op V x R).lift = (op (U1 c) x R).lift := by unfold Opening.lift; rw [ew, ef]; rfl
  have ed : (op V x R).dlift = (op (U1 c) x R).dlift := by unfold Opening.dlift; rw [ew, ef]; rfl
  have ec : (op V x R).calibration q b C = (op (U1 c) x R).calibration q b C := by
    rw [calibration_eq h.valid, calibration_eq hv']
    unfold calC th0
    have e1 : ∑ i, (op V x R).a.ρ i = ∑ i, (op (U1 c) x R).a.ρ i := ht'
    have e2 : ∑ i, (op V x R).a.ρ i * (op V x R).a.offset i = 0 := Finset.sum_eq_zero fun i _ => by rw [show (op V x R).a.offset i = 0 from ho i, mul_zero]
    have e3 : ∑ i, (op (U1 c) x R).a.ρ i * (op (U1 c) x R).a.offset i = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [show (op (U1 c) x R).a.offset i = 0 from U1_offset i, mul_zero]
    rw [ew, ev, es, e1, e2, e3]
    rfl
  funext φ
  unfold lc Opening.localField Opening.correction
  rw [ef, el, ed, ec, es]
  rfl

/-! ### The word `Wc` -/

theorem Wc_eq (K : ℝ) : Wc K = ⟨[], [(0, crit K)]⟩ := rfl

theorem crit_low (hK : 4 < q) : -2 < crit q := by unfold crit; linarith

theorem Wc_legal (hK : 4 < q) : (Wc q).legal := ExtMillerWu.legal_right (crit_low hK)

theorem Wc_marks {y : ℝ} : y ∈ (Wc q).marks ↔ y = 0 := by
  constructor
  · rintro (h | ⟨i, _⟩ | ⟨i, h⟩)
    · exact h
    · exact i.elim0
    · rw [← h, show i = (0 : Fin 1) from Subsingleton.elim (α := Fin 1) _ _]; rfl
  · exact Or.inl

/-- The heights see only the sign. -/
theorem Wc_heights (k : ℝ) {s t : ℝ} (h : s < 0 ↔ t < 0) : (Wc q).heights k s = (Wc q).heights k t := by
  have e : ∀ i, (Wc q).xR i = 0 := fun i => by rw [show i = (0 : Fin 1) from Subsingleton.elim (α := Fin 1) _ _]; rfl
  unfold Word.heights InteractingSLE.forceBoundaryData
  by_cases h1 : s < 0
  · rw [ite_eq_left h1, ite_eq_left (h.1 h1), Finset.sum_eq_zero fun i _ => i.elim0, Finset.sum_eq_zero fun i _ => i.elim0]
  · have h2 : ¬t < 0 := fun h2 => h1 (h.2 h2)
    rw [ite_eq_right h1, ite_eq_right h2]
    simp only [e, not_lt.1 h1, not_lt.1 h2]

/-- **A pair which starts as a sample of `Wc`.** -/
structure Gw (𝒢 : Set HField) (q x R : ℝ) (β : ℂ → ℝ) (l : Fld (hCap (2 * R))) (r : Radial) (k g : HField) : Prop where
  reg : Reg (op U0 x R) r
  all : AllGen r.W
  mem : g ∈ 𝒢
  res : restrictField (hCap (2 * R)) k = l
  cut : (op U0 x R).cut r = (cp q k).through (semiCap R).edge.trace
  fld : (lau (Wc q) (fun ζ => R * ζ) (fun _ => 0)).localField (nn 0) q k = (lau (Wc q) sE β).localField (nn 0) q g
  pre : ∀ T ∈ unitInterval, (∀ t ∈ Icc 0 T, ∃ z ∈ ball (0 : ℂ) (1 / 2), (cp q k).run t = pt (R * z)) → (((cp q k).part 0 T).map (Gc R)).Prefix (cp q g)
  fin : (cp q g).finish = pole
  up : (cp q g).trace ⊆ closure half
  ray : RayStart (cp q g)

/-- Almost every field has a partner. -/
theorem part_ae (hq : 4 < q) (hR : 0 < R) (lb : Lift (ball 0 1) sE β) (lb0 : ∀ t : ℝ, |t| < 1 → β t = 0) (h𝒢 : ∀ᵐ g ∂(Wc q).field q, g ∈ 𝒢) :
    ∀ᵐ k ∂(Wc q).field q, ∃ g, (g ∈ 𝒢 ∧ (cp q g).finish = pole ∧ (cp q g).trace ⊆ closure half ∧ RayStart (cp q g)) ∧
      (lau (Wc q) (fun ζ => (R : ℂ) * ζ) (fun _ => 0)).localField (nn 0) q k = (lau (Wc q) sE β).localField (nn 0) q g ∧
      ∀ T ∈ unitInterval, (∀ t ∈ Icc 0 T, ∃ z ∈ ball (0 : ℂ) (rn 0), (cp q k).run t = pt (R * z)) → (((cp q k).part 0 T).map (Gc R)).Prefix (cp q g) := by
  have hq0 : 0 < q := by linarith
  have hb := N5_2.ready_of_legal (Wc_legal hq)
  have h0 := (rn_mem 0).1
  have h1 := (rn_mem 0).2
  have h3 : (rn 0 + 2) / 3 < 1 := by linarith
  have hm : (lau (Wc q) (fun ζ => (R : ℂ) * ζ) (fun _ => 0)).matchesOn (nn 0) q (lau (Wc q) sE β) := by
    refine lau_matches h3 (lift_scl hR) (fun _ _ => rfl) lb lb0 q fun t _ => ?_
    have e1 : ((R : ℂ) * t).re = R * t := by rw [← Complex.ofReal_mul, Complex.ofReal_re]
    rw [e1, sE_real]
    refine ⟨?_, fun _ => Wc_heights q ?_⟩
    · rw [Wc_marks, Wc_marks, ee_sign.1, mul_eq_zero, or_iff_right hR.ne']
    · simp only [ee_sign.2, mul_neg_iff, hR, hR.not_gt, true_and, false_and, or_false]
  have hray : ∀ᵐ g ∂(Wc q).field q, RayStart (cp q g) := by
    have h := N15_1.rayStart_gt4 q hq (Wc q) hb fun s => by
      rw [Wc_eq, N72_3Fin.Roo.cum_one _ _ le_rfl]
      cases s
      · show (0 : ℝ) ∈ _; unfold avoid; constructor <;> linarith
      · show crit q ∈ _; unfold crit avoid; constructor <;> linarith
    rw [← N15_6.paired_fst hq0 hb.1] at h
    exact ae_graph hq0 hb.1 (ae_of_ae_map measurable_fst.aemeasurable h)
  refine transfer hq0 hb hb (sym_scl hR) sym_sE h0 (by linarith : rn 0 < (2 * rn 0 + 1) / 3) (by linarith : (2 * rn 0 + 1) / 3 < (rn 0 + 2) / 3) h3 (lift_scl hR) lb hm ?_
    fun z _ => Gc_eq hR z
  filter_upwards [h𝒢, hray, N49_3Fin.graph_side hq0 (Wc_legal hq)] with g a1 a2 a3
  exact ⟨a1, a3.2.1, a3.2.2, a2⟩

/-! ### The pair -/

theorem reg_U1 (hq : 0 < q) (hc : -2 < c) (b C : ℝ) : ∀ᵐ y ∂diskK q b C (U1 c), y.1 ∈ N21_3.Cset ∧ Reg (op U0 x R) y.1 ∧ AllGen y.1.W := by
  have hl := U1_legal hc
  obtain ⟨ε, hε, he⟩ := N35_2Fin.exists_cls hl
  have h1 : (diskK q b C (U1 c)).map Prod.fst = radial q (b / √q) (U1 c) := ((N35_2Fin.diskK_spec q b C hq).2 _ hl.1).1.1
  have h2 := N24_2Fin.ae_rg (μ := b / √q) hq hε he
  have h3 := N23_1Fin.ae_allGen (q := q) (ρ := c) (μ := b / √q) (w := 0) (x := 0) hq hc ⟨le_rfl, Real.two_pi_pos.le⟩
  unfold OneRadial at h3
  rw [add_zero] at h3
  rw [← h1] at h2 h3
  filter_upwards [ae_of_ae_map measurable_fst.aemeasurable h2, ae_of_ae_map measurable_fst.aemeasurable h3] with y hy hy'
  have h4 : Reg (op (U1 c) x R) y.1 := hy.reg rfl
  exact ⟨hy.gp.cset, ⟨h4.valid, h4.life, h4.cont, h4.zero⟩, hy'⟩

/-- One function reads the opened path. -/
theorem open_U1 (hq : 4 < q) (hR : 0 < R) : ∃ G : Fld (hCap (2 * R)) → Curve, atOpening (semiNest R) q (Wc q) G := by
  have hq0 : 0 < q := by linarith
  have hN := semiNest_valid hR
  have hb := N5_2.ready_of_legal (Wc_legal hq)
  obtain ⟨G, hG, h1, -⟩ := (IGBlueprint.Lib.N4_1Final.n4_1 q hq0).1 _ _ _ hN (N37_3.idLaunch_valid hN hb) (N37_3.idLaunch_valid hN hb) (N37_3.idLaunch_matches _ q _) |>.2
  have hE := ((IGBlueprint.Lib.N4_1Final.n4_1 q hq0).1 _ _ _ hN (N37_3.idLaunch_valid hN hb) (N37_3.idLaunch_valid hN hb) (N37_3.idLaunch_matches _ q _)).1
  have h2 := (N4_1.agreement_transfer hG hE (N4_1.experiment_aemeasurable hN (N37_3.idLaunch_valid hN hb) hq0)
    (N4_1.experiment_aemeasurable hN (N37_3.idLaunch_valid hN hb) hq0) h1).1
  refine ⟨G, hG, ?_⟩
  filter_upwards [h2, N37_3.ae_paired_geom hq0 hb.1] with y hy hg
  rw [← N37_3.localField_id hN q (Wc q), hy]
  exact N37_3.segment_id hN (Wc q) hg.1 hg.2

/-- **Almost every pair has partners.** -/
theorem gw_ae (hq : 4 < q) (hR : 0 < R) (hR1 : 8 * R < 1) (lb : Lift (ball 0 1) sE β) (lb0 : ∀ t : ℝ, |t| < 1 → β t = 0)
    (h𝒢 : ∀ᵐ g ∂(Wc q).field q, g ∈ 𝒢) : ∃ G : Fld (hCap (2 * R)) → Curve, ∀ᵐ y ∂diskK q b C (U1 (crit q)),
      G (lc (U1 (crit q)) x R q b C y.2) = (op U0 x R).cut y.1 ∧ ∃ k g, Gw 𝒢 q x R β (lc (U1 (crit q)) x R q b C y.2) y.1 k g := by
  have hq0 : 0 < q := by linarith
  have hb := N5_2.ready_of_legal (Wc_legal hq)
  set U := U1 (crit q) with hU
  have hv : (op U x R).valid := U1_valid (crit_low hq) hR hR1
  have hw : (op U x R).word = Wc q := word_U1
  obtain ⟨G, hG⟩ := open_U1 hq hR
  have hg : ∀ᵐ y ∂diskK q b C U, G (lc U x R q b C y.2) = (op U x R).cut y.1 := graph_with hq0 hv b C (by rw [hw]; exact hG)
  have hl : Measurable (lc U x R q b C) := meas_loc hv b C
  have hac : (diskK q b C U).map (fun y => lc U x R q b C y.2) ≪ ((Wc q).field q).map (restrictField (hCap (2 * R))) := by
    have hE : Equivalent ((diskK q b C U).map fun y => ((op U x R).cut y.1, lc U x R q b C y.2)) ((op U x R).reference q) := ((n24_1_of.2 q b C (op U x R) hq0 hv).1.2).1
    have e1 : ((diskK q b C U).map fun y => ((op U x R).cut y.1, lc U x R q b C y.2)) =
        (diskK q b C U).map fun y => (G (lc U x R q b C y.2), lc U x R q b C y.2) :=
      Measure.map_congr (hg.mono fun y hy => Prod.ext hy.symm rfl)
    have e2 : ((diskK q b C U).map fun y => ((op U x R).cut y.1, lc U x R q b C y.2)).map Prod.snd = (diskK q b C U).map fun y => lc U x R q b C y.2 := by
      have hm : Measurable fun y : DiskPair => (G (lc U x R q b C y.2), lc U x R q b C y.2) := (hG.1.comp (hl.comp measurable_snd)).prodMk (hl.comp measurable_snd)
      rw [e1, Measure.map_map measurable_snd hm]
      rfl
    have e3 : ((op U x R).reference q).map Prod.snd = ((Wc q).field q).map (restrictField (hCap (2 * R))) := by
      have hTm : Measurable fun y : Curve × HField => (y.1.through (outerCircle R), restrictField (hCap (2 * R)) y.2) :=
        ((N37_3.measurable_through (N24_1Fin.isClosed_outer R)).comp measurable_fst).prodMk ((measurable_rs R).comp measurable_snd)
      show ((paired q (op U x R).word).map fun y => (y.1.through (outerCircle R), restrictField (hCap (2 * R)) y.2)).map Prod.snd = _
      rw [hw, Measure.map_map measurable_snd hTm, ← N37_3.paired_snd hq0 hb.1, Measure.map_map (measurable_rs R) measurable_snd]
      rfl
    rw [← e2, ← e3]
    exact hE.1.map measurable_snd
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have : StandardBorelSpace (Fld (hCap (2 * R))) := LQGMetric.standardBorelSpace_distOn _
  have : IsProbabilityMeasure ((Wc q).field q) := N7_1F.isProb_word q _
  have hk := (part_ae hq hR lb lb0 h𝒢).and (ae_graph hq0 hb.1 hG.2)
  refine ⟨G, ?_⟩
  filter_upwards [ae_image (measurable_rs R) (hl.comp measurable_snd) hac hk, hg, reg_U1 (x := x) (R := R) hq0 (crit_low hq) b C] with y ⟨k, ⟨⟨g, ⟨a1, a2, a3, a4⟩, a5, a6⟩, a7⟩, a8⟩ hy hr
  have h0 : (op U x R).cut y.1 = (op U0 x R).cut y.1 := N72_0Fin.Loj.cut_same rfl _
  refine ⟨hy.trans h0, k, g, hr.2.1, hr.2.2, a1, a8, ?_, a5, fun T hT h => a6 T hT (by rw [rn0]; exact h), a2, a3, a4⟩
  rw [← h0, ← hy]
  exact (congrArg G a8).symm.trans a7

/-- **One measurable set of local fields, and the reading of the driver up to the exit.** -/
theorem exists_set1 (hq : 4 < q) (hR : 0 < R) (hR1 : 8 * R < 1) (lb : Lift (ball 0 1) sE β) (lb0 : ∀ t : ℝ, |t| < 1 → β t = 0)
    (h𝒢 : ∀ᵐ g ∂(Wc q).field q, g ∈ 𝒢) : ∃ (𝒮 : Set (Fld (hCap (2 * R)))) (f : Fld (hCap (2 * R)) → (ℚ≥0 → ℝ × ℝ)), MeasurableSet 𝒮 ∧ Measurable f ∧
      (∀ᵐ y ∂diskK q b C (U1 (crit q)), lc (U1 (crit q)) x R q b C y.2 ∈ 𝒮 ∧ f (lc (U1 (crit q)) x R q b C y.2) = Fx x R y.1) ∧
      ∀ l ∈ 𝒮, ∃ r k g, Gw 𝒢 q x R β l r k g ∧ f l = Fx x R r := by
  have hq0 : 0 < q := by linarith
  set U := U1 (crit q) with hU
  have hv : (op U x R).valid := U1_valid (crit_low hq) hR hR1
  have : StandardBorelSpace (Fld (hCap (2 * R))) := LQGMetric.standardBorelSpace_distOn _
  have hp : IsProbabilityMeasure (diskK q b C U) := (surv_disk hq0 hv b C).prob
  have hl : Measurable fun y : DiskPair => lc U x R q b C y.2 := (meas_loc hv b C).comp measurable_snd
  obtain ⟨G, hG⟩ := gw_ae (x := x) (b := b) (C := C) hq hR hR1 lb lb0 h𝒢
  have hs := N24_2Fin.stdAe_pair ((reg_U1 (x := x) (R := R) hq0 (crit_low hq) b C).mono fun y hy => hy.1)
  obtain ⟨f, hf, h1⟩ := N26_1Fin.inj_factor hs (F := fun y => lc U x R q b C y.2) hl.aemeasurable
    (G := fun y => Fx x R y.1) ((meas_Fx _ _).comp measurable_fst).aemeasurable (c := id) (d := id) measurable_id measurable_id
    (ae_of_all _ fun _ => rfl) (E := {y | Reg (op U0 x R) y.1 ∧ G (lc U x R q b C y.2) = (op U0 x R).cut y.1})
    (by filter_upwards [reg_U1 (x := x) (R := R) hq0 (crit_low hq) b C, hG] with y a1 a2 using ⟨a1.2.1, a2.1⟩) (by
      rintro z ⟨h1, h2⟩ y ⟨h3, h4⟩ hzy
      exact Fx_eq hR hR1 h1 h3 (by rw [← h2, ← h4]; exact congrArg G hzy))
  have h2 : ∀ᵐ l ∂(diskK q b C U).map (fun y => lc U x R q b C y.2), ∃ r k g, Gw 𝒢 q x R β l r k g ∧ f l = Fx x R r := by
    refine ae_map_of_ae' hl hs ⟨_, inferInstance, inferInstance, id, id, measurable_id, measurable_id, ae_of_all _ fun _ => rfl⟩ ?_
    filter_upwards [hG, h1] with y ⟨_, k, g, a⟩ b
    exact ⟨y.1, k, g, a, b.symm⟩
  obtain ⟨S, hS, hSm, hSP⟩ := h2.exists_measurable_mem
  exact ⟨S, f, hSm, hf, by filter_upwards [ae_of_ae_map hl.aemeasurable hS, h1] with y a b using ⟨a, b.symm⟩, hSP⟩

end IGBlueprint.Lib.N72_7Fin.Kst
