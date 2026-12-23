import IGBlueprint.Lib.N72_7FinFstRdr
import IGBlueprint.Lib.N72_5FinPic
import IGBlueprint.Lib.N65_3FinSct
import IGBlueprint.Lib.N15_1Gt4

/-!
# Node 72.7, `StartStep`: the bare sample, and the measurable set

`Gd`: what is known of a radial path `r`, a local field `l`, and bare fields `k`, `g`: `l` is the restriction of `k`, the opened path of `r` is the first part of the path of `k`, and
`g` has the same local field in another chart. `gd_ae`: almost every pair has this for some `k`, `g`. `exists_set`: ONE measurable set of local fields, full for all words without marks
near the start, whose members all come from a `Gd`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_7Fin.Fst

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N24_1Fin IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N5_2Fin IGBlueprint.Lib.N6_3Nest
open IGBlueprint.Lib.N72_5Fin (sE sym_sE sE_real ee nn rn rn_mem r2_lt transfer ae_image)
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N72_0Fin.Loj (op Fit lc one_open loc_ac graph_with loc_law reg_ae surv_disk meas_loc measurable_rs clear_bare off_bare)

variable {U V : CircleWord} {x R q b C C₀ : ℝ} {β : ℂ → ℝ} {𝒢 : Set HField}

/-- **A pair which starts as a bare sample.** -/
structure Gd (𝒢 : Set HField) (q x R : ℝ) (β : ℂ → ℝ) (l : Fld (hCap (2 * R))) (r : Radial) (k g : HField) : Prop where
  reg : Reg (op U0 x R) r
  all : AllGen r.W
  mem : g ∈ 𝒢
  res : restrictField (hCap (2 * R)) k = l
  cut : (op U0 x R).cut r = (graphPath q .bare k).through (semiCap R).edge.trace
  fld : (lau .bare (fun ζ => R * ζ) (fun _ => 0)).localField (nn 0) q k = (lau .bare sE β).localField (nn 0) q g
  pre : ∀ T ∈ unitInterval, (∀ t ∈ Icc 0 T, ∃ z ∈ ball (0 : ℂ) (1 / 2), (graphPath q .bare k).run t = pt (R * z)) →
    (((graphPath q .bare k).part 0 T).map (Gc R)).Prefix (graphPath q .bare g)
  fin : (graphPath q .bare g).finish = pole
  up : (graphPath q .bare g).trace ⊆ closure half
  ray : RayStart (graphPath q .bare g)

theorem rn0 : rn 0 = 1 / 2 := by unfold rn; norm_num

theorem sym_scl (hR : 0 < R) : Sym 1 fun ζ => (R : ℂ) * ζ where
  pos := one_pos
  diff := by fun_prop
  inj := fun a _ b _ e => mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hR.ne') e
  real t _ := by simp
  up z _ hz := by rw [Complex.im_ofReal_mul]; exact mul_pos hR hz
  zero := mul_zero _

theorem lift_scl (hR : 0 < R) : Lift (ball 0 1) (fun ζ => (R : ℂ) * ζ) fun _ => 0 := by
  refine ⟨continuousOn_const, fun z _ => ?_⟩
  have h : deriv (fun ζ => (R : ℂ) * ζ) z = R := by
    have h := ((hasDerivAt_id z).const_mul (R : ℂ)).deriv
    rw [mul_one] at h; exact h
  rw [h]
  exact ⟨Complex.ofReal_ne_zero.2 hR.ne', by rw [Complex.norm_real, Real.norm_of_nonneg hR.le]; simp [cis]⟩

theorem ee_sign {t : ℝ} : (ee t = 0 ↔ t = 0) ∧ (ee t < 0 ↔ t < 0) := by
  have h : 0 < 1 + t ^ 2 := by positivity
  have e : ee t = t / (1 + t ^ 2) := rfl
  rw [e]
  exact ⟨by rw [div_eq_zero_iff]; exact ⟨fun h' => h'.resolve_right h.ne', Or.inl⟩, by rw [div_neg_iff]; constructor
                                                                                       · rintro (⟨-, h2⟩ | ⟨h1, -⟩)
                                                                                         · linarith
                                                                                         · exact h1
                                                                                       · exact fun h1 => Or.inr ⟨h1, h⟩⟩

theorem bare_marks {y : ℝ} : y ∈ Word.bare.marks ↔ y = 0 :=
  ⟨by rintro (h | ⟨i, _⟩ | ⟨i, _⟩); exacts [h, i.elim0, i.elim0], Or.inl⟩

/-- Almost every bare field has a partner. -/
theorem bare_ae (hq : 4 < q) (hR : 0 < R) (lb : Lift (ball 0 1) sE β) (lb0 : ∀ t : ℝ, |t| < 1 → β t = 0) (h𝒢 : ∀ᵐ g ∂(Word.bare).field q, g ∈ 𝒢) :
    ∀ᵐ k ∂(Word.bare).field q, ∃ g, (g ∈ 𝒢 ∧ (graphPath q .bare g).finish = pole ∧ (graphPath q .bare g).trace ⊆ closure half ∧ RayStart (graphPath q .bare g)) ∧
      (lau .bare (fun ζ => (R : ℂ) * ζ) (fun _ => 0)).localField (nn 0) q k = (lau .bare sE β).localField (nn 0) q g ∧
      ∀ T ∈ unitInterval, (∀ t ∈ Icc 0 T, ∃ z ∈ ball (0 : ℂ) (rn 0), (graphPath q .bare k).run t = pt (R * z)) →
        (((graphPath q .bare k).part 0 T).map (Gc R)).Prefix (graphPath q .bare g) := by
  have hq0 : 0 < q := by linarith
  have hb := N1_3.bare_ready
  have h0 := (rn_mem 0).1
  have h1 := (rn_mem 0).2
  have h3 : (rn 0 + 2) / 3 < 1 := by linarith
  have hm : (lau .bare (fun ζ => (R : ℂ) * ζ) (fun _ => 0)).matchesOn (nn 0) q (lau .bare sE β) := by
    refine lau_matches h3 (lift_scl hR) (fun _ _ => rfl) lb lb0 q fun t _ => ?_
    have e1 : ((R : ℂ) * t).re = R * t := by rw [← Complex.ofReal_mul, Complex.ofReal_re]
    rw [e1, sE_real]
    refine ⟨?_, fun _ => ?_⟩
    · rw [bare_marks, bare_marks, ee_sign.1, mul_eq_zero, or_iff_right hR.ne']
    · rw [N65_3Fin.bare_heights, N65_3Fin.bare_heights]
      simp only [ee_sign.2, mul_neg_iff, hR, hR.not_gt, true_and, false_and, or_false]
  have hray : ∀ᵐ g ∂(Word.bare).field q, RayStart (graphPath q .bare g) := by
    have h := N15_1.rayStart_gt4 q hq .bare hb fun s => by rw [N36_2Fin.bare_cum]; unfold avoid; constructor <;> linarith
    rw [← N15_6.paired_fst hq0 hb.1] at h
    exact ae_graph hq0 hb.1 (ae_of_ae_map measurable_fst.aemeasurable h)
  refine transfer hq0 hb hb (sym_scl hR) sym_sE h0 (by linarith : rn 0 < (2 * rn 0 + 1) / 3) (by linarith : (2 * rn 0 + 1) / 3 < (rn 0 + 2) / 3) h3 (lift_scl hR) lb hm ?_
    fun z _ => Gc_eq hR z
  filter_upwards [h𝒢, hray, N49_3Fin.graph_side hq0 N36_2Fin.bare_legal] with g a1 a2 a3
  exact ⟨a1, a3.2.1, a3.2.2, a2⟩

/-- **Almost every pair has a partner.** -/
theorem gd_ae (hq : 4 < q) (hV : Fit V x R) (hA : ∀ᵐ y ∂diskK q b C V, AllGen y.1.W) (lb : Lift (ball 0 1) sE β) (lb0 : ∀ t : ℝ, |t| < 1 → β t = 0)
    (h𝒢 : ∀ᵐ g ∂(Word.bare).field q, g ∈ 𝒢) : ∀ᵐ y ∂diskK q b C V, ∃ k g, Gd 𝒢 q x R β (lc V x R q b C y.2) y.1 k g := by
  have hq0 : 0 < q := by linarith
  have hb := N1_3.bare_ready
  have hv := hV.valid
  obtain ⟨G, hGm, hG⟩ := one_open hq0 hV.pos
  have hg := graph_with hq0 hv b C (hG _ (fit_ready hq0 hV) hV.clear hV.off)
  have hl : Measurable (lc V x R q b C) := meas_loc hv b C
  -- the law of the local field
  have hac : (diskK q b C V).map (fun y => lc V x R q b C y.2) ≪ ((Word.bare).field q).map (restrictField (hCap (2 * R))) := by
    refine Measure.AbsolutelyContinuous.trans ?_ (loc_ac hq0 hV.pos (fit_ready hq0 hV) hb hV.clear (clear_bare R) hV.off off_bare)
    have hE : Equivalent ((diskK q b C V).map fun y => ((op V x R).cut y.1, lc V x R q b C y.2)) ((op V x R).reference q) := ((n24_1_of.2 q b C (op V x R) hq0 hv).1.2).1
    have e1 : ((diskK q b C V).map fun y => ((op V x R).cut y.1, lc V x R q b C y.2)) =
        (diskK q b C V).map fun y => (G (lc V x R q b C y.2), lc V x R q b C y.2) :=
      Measure.map_congr (hg.mono fun y hy => Prod.ext hy.symm rfl)
    have e2 : ((diskK q b C V).map fun y => ((op V x R).cut y.1, lc V x R q b C y.2)).map Prod.snd = (diskK q b C V).map fun y => lc V x R q b C y.2 := by
      have hm : Measurable fun y : DiskPair => (G (lc V x R q b C y.2), lc V x R q b C y.2) := (hGm.comp (hl.comp measurable_snd)).prodMk (hl.comp measurable_snd)
      rw [e1, Measure.map_map measurable_snd hm]
      rfl
    have e3 : ((op V x R).reference q).map Prod.snd = ((op V x R).word.field q).map (restrictField (hCap (2 * R))) := by
      have hTm : Measurable fun y : Curve × HField => (y.1.through (outerCircle R), restrictField (hCap (2 * R)) y.2) :=
        ((N37_3.measurable_through (N24_1Fin.isClosed_outer R)).comp measurable_fst).prodMk ((measurable_rs R).comp measurable_snd)
      show ((paired q (op V x R).word).map fun y => (y.1.through (outerCircle R), restrictField (hCap (2 * R)) y.2)).map Prod.snd = _
      rw [Measure.map_map measurable_snd hTm, ← N37_3.paired_snd hq0 (fit_ready hq0 hV).1, Measure.map_map (measurable_rs R) measurable_snd]
      rfl
    rw [← e2, ← e3]
    exact hE.1.map measurable_snd
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have : StandardBorelSpace (Fld (hCap (2 * R))) := LQGMetric.standardBorelSpace_distOn _
  have : IsProbabilityMeasure ((Word.bare).field q) := N7_1F.isProb_word q .bare
  have hk := (bare_ae hq hV.pos lb lb0 h𝒢).and (ae_graph hq0 hb.1 (hG .bare hb (clear_bare R) off_bare).2)
  filter_upwards [ae_image (measurable_rs R) (hl.comp measurable_snd) hac hk, hg, reg_ae hq0 hV b C, hA] with y ⟨k, ⟨⟨g, ⟨a1, a2, a3, a4⟩, a5, a6⟩, a7⟩, a8⟩ hy hr hAy
  refine ⟨k, g, reg0 hV hr.2, hAy, a1, a8, ?_, a5, fun T hT h => a6 T hT (by rw [rn0]; exact h), a2, a3, a4⟩
  rw [← cut0 hV, ← hy]
  exact (congrArg G a8).symm.trans a7

/-- **One measurable set of local fields.** -/
theorem exists_set (hq : 4 < q) (hV : Fit V x R) (hA : ∀ᵐ y ∂diskK q b C₀ V, AllGen y.1.W) (lb : Lift (ball 0 1) sE β) (lb0 : ∀ t : ℝ, |t| < 1 → β t = 0)
    (h𝒢 : ∀ᵐ g ∂(Word.bare).field q, g ∈ 𝒢) : ∃ (𝒮 : Set (Fld (hCap (2 * R)))) (f : Fld (hCap (2 * R)) → (ℚ≥0 → ℝ × ℝ)), MeasurableSet 𝒮 ∧ Measurable f ∧
      (∀ (U : CircleWord) (C : ℝ), Fit U x R → ∀ᵐ y ∂diskK q b C U, lc U x R q b C y.2 ∈ 𝒮 ∧ f (lc U x R q b C y.2) = Fx x R y.1) ∧
      ∀ l ∈ 𝒮, ∃ r k g, Gd 𝒢 q x R β l r k g ∧ f l = Fx x R r := by
  have hq0 : 0 < q := by linarith
  obtain ⟨f, hf, h1⟩ := read_ex hV hq0 b C₀
  have : StandardBorelSpace (Fld (hCap (2 * R))) := LQGMetric.standardBorelSpace_distOn _
  have hp : IsProbabilityMeasure (diskK q b C₀ V) := (surv_disk hq0 hV.valid b C₀).prob
  have hlV : Measurable fun y : DiskPair => lc V x R q b C₀ y.2 := (meas_loc hV.valid b C₀).comp measurable_snd
  have h2 : ∀ᵐ l ∂(diskK q b C₀ V).map (fun y => lc V x R q b C₀ y.2), ∃ r k g, Gd 𝒢 q x R β l r k g ∧ f l = Fx x R r := by
    refine ae_map_of_ae' hlV (N24_2Fin.stdAe_pair ((reg_ae hq0 hV b C₀).mono fun y hy => hy.1))
      ⟨_, inferInstance, inferInstance, id, id, measurable_id, measurable_id, ae_of_all _ fun _ => rfl⟩ ?_
    filter_upwards [gd_ae hq hV hA lb lb0 h𝒢, h1 V C₀ hV] with y ⟨k, g, a⟩ b
    exact ⟨y.1, k, g, a, b⟩
  obtain ⟨S, hS, hSm, hSP⟩ := h2.exists_measurable_mem
  refine ⟨S, f, hSm, hf, fun U C hU => ?_, hSP⟩
  have hlU : Measurable fun y : DiskPair => lc U x R q b C y.2 := (meas_loc hU.valid b C).comp measurable_snd
  filter_upwards [ae_of_ae_map hlU.aemeasurable ((loc_law hq0 hU hV b C C₀).ae_le hS), h1 U C hU] with y a b using ⟨a, b⟩

end IGBlueprint.Lib.N72_7Fin.Fst
