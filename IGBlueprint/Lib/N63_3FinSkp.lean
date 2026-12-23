import IGBlueprint.Lib.N63_4FinEst
import IGBlueprint.Lib.N63_3FinWgt
import IGBlueprint.Lib.N63_3FinCnd
import IGBlueprint.Lib.N64_4FinCrv
import IGBlueprint.Lib.N47_2FinLawMix
import IGBlueprint.Lib.N62_7FinAll

/-!
# Node 63.3: the points which the copies do not visit

`skp_ae`: at almost every regular landing no copy visits the far corner, the point which goes to infinity, the seam, or the image of the old vertex.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N63_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_7Fin (Slit width_pos nearEnd)
open IGBlueprint.Lib.N59_2Fin (hf)
open IGBlueprint (jointGraph)
open IGBlueprint.Lib.N63_6Fin (lyr chd Facts)

/-! ### The chart of a copy at the real points -/

section Det

variable {a : Arrival} {j : ℕ}

theorem nmap_pole (S : Slit a.stem a.z a.x a.port a.seam) (j : ℕ) : nmap a j pole = if j < a.turns then realPt a.x else pole := by
  show a.stem.hydroChart (translate (a.port a.chosen : ℂ) ((if j < a.turns then targetMap (-(a.chosen.sign*a.width)) else id) pole)) = _
  split_ifs with hj
  · rw [N62_7Fin.target_pole, N7_3Fin.translate_realPt]
    refine (S.corner _).2 ?_
    have e1 : a.width = a.port .right - a.port .left := rfl
    cases a.chosen
    · right; rw [e1]; simp only [Side.sign]; ring
    · left; rw [e1]; simp only [Side.sign]; ring
  · exact S.f_pole

/-- A genuine value other than the landing point is taken at a real point. -/
theorem real_of (S : Slit a.stem a.z a.x a.port a.seam) {q : Sph} (hq : q ∈ closure half) {p : ℝ} (h : nmap a j q = realPt p) (hp : p ≠ a.x) :
    ∃ y, q = realPt y ∧ Oki a j y ∧ y ≠ 0 ∧ vv a j y ∉ Icc (a.port .left) (a.port .right) := by
  induction q using OnePoint.rec with
  | infty =>
    exfalso
    have h1 : nmap a j pole = realPt p := h
    rw [nmap_pole S] at h1
    split_ifs at h1
    · exact hp (Complex.ofReal_injective (OnePoint.coe_injective h1)).symm
    · exact OnePoint.infty_ne_coe _ h1
  | coe v =>
    rcases (N8_4Fin.half_pt.1 hq).eq_or_lt with h8 | h8
    · have e1 : pt v = realPt v.re := congrArg pt (Complex.ext (by simp) (by simp [← h8]))
      have h1 : nmap a j (realPt v.re) = realPt p := e1 ▸ h
      have h2 : Oki a j v.re := fun hj he => by
        have h3 : nmap a j (realPt v.re) = pole := by
          show a.stem.hydroChart (translate (a.port a.chosen : ℂ) ((if j < a.turns then targetMap (-(a.chosen.sign*a.width)) else id) (realPt v.re))) = _
          rw [ite_eq_left hj]
          have h4 : targetMap (-(a.chosen.sign*a.width)) (realPt v.re) = pole := by
            refine ite_eq_left ?_
            have h5 : v.re = a.chosen.sign*a.width := by rw [← he, ← mul_assoc, sgn_mul, one_mul]
            show ((v.re : ℝ) : ℂ) = -((-(a.chosen.sign*a.width) : ℝ) : ℂ)
            rw [← h5]; push_cast; ring
          rw [h4]; exact S.f_pole
        rw [h3] at h1; exact OnePoint.infty_ne_coe _ h1
      have h3 := h1
      rw [nmap_vv h2] at h3
      have h4 : vv a j v.re ∉ Icc (a.port .left) (a.port .right) := fun h5 => by
        have h6 := S.inner_mem h5
        rw [h3] at h6
        have h7 := S.trace_real (w := (p : ℂ)) h6 (by simp)
        exact hp (by exact_mod_cast h7)
      refine ⟨v.re, e1, h2, fun h5 => h4 ?_, h4⟩
      have h6 : vv a j v.re = a.port a.chosen := by unfold vv; rw [h5]; simp
      rw [h6]
      have h7 := S.mid
      cases a.chosen
      · exact ⟨le_rfl, (h7.1.trans h7.2).le⟩
      · exact ⟨(h7.1.trans h7.2).le, le_rfl⟩
    · exfalso
      obtain ⟨h9, h10⟩ := nmap_pt S j (show v ∈ H from h8)
      have h11 := h9.symm.trans h
      rw [OnePoint.coe_injective h11] at h10
      exact absurd (show 0 < ((p : ℂ)).im from h10) (by simp)

theorem vv_inj (S : Slit a.stem a.z a.x a.port a.seam) {x y : ℝ} (hx : Oki a j x) (hy : Oki a j y) (h : vv a j x = vv a j y) : x = y := by
  have hw := width_pos S
  unfold vv at h
  have h := add_left_cancel h
  split_ifs at h with hj
  · rw [div_eq_div_iff (sub_ne_zero.2 (Ne.symm (hx hj))) (sub_ne_zero.2 (Ne.symm (hy hj)))] at h
    have h1 : a.width * a.width * (x - y) = 0 := by linear_combination h
    rcases mul_eq_zero.1 h1 with h2 | h2
    · exact absurd h2 (mul_pos hw hw).ne'
    · linarith
  · exact h

/-- **The old vertex has at most one image in a copy**, and it is not the start. -/
theorem old_uni (S : Slit a.stem a.z a.x a.port a.seam) (hx0 : a.x ≠ 0) (j : ℕ) :
    ∃ x₀ : ℝ, x₀ ≠ 0 ∧ ∀ q ∈ closure half, nmap a j q = realPt 0 → q = realPt x₀ := by
  by_cases h : ∃ q ∈ closure half, nmap a j q = realPt 0
  · obtain ⟨q, hq, h1⟩ := h
    obtain ⟨y, rfl, y1, y2, y3⟩ := real_of S hq h1 hx0.symm
    refine ⟨y, y2, fun q hq h2 => ?_⟩
    obtain ⟨y', rfl, y1', -, y3'⟩ := real_of S hq h2 hx0.symm
    rw [nmap_vv y1, S.f_real] at h1
    rw [nmap_vv y1', S.f_real] at h2
    rw [vv_inj S y1' y1 (S.re_inj y3' y3 (by rw [OnePoint.coe_injective h1, OnePoint.coe_injective h2]))]
  · exact ⟨1, one_ne_zero, fun q hq h1 => absurd ⟨q, hq, h1⟩ h⟩

theorem mem_side (c : Curve) (t : Side) (y : ℝ) : realPt y ∈ (c.map t.toRight).trace ↔ realPt (t.sign*y) ∈ c.trace := by
  constructor
  · rintro ⟨r, hr, e⟩
    rw [N64_4Fin.run_toRight] at e
    exact ⟨r, hr, by rw [← N1_1.toRight_invol t (c.run r), e, N64_4Fin.toRight_real]⟩
  · rintro ⟨r, hr, e⟩
    refine ⟨r, hr, ?_⟩
    rw [N64_4Fin.run_toRight, e, N64_4Fin.toRight_real, ← mul_assoc, sgn_mul, one_mul]

end Det

/-! ### Almost every landing -/

variable {K : ℝ} {u : ℂ} {s : Side}

theorem graph_ae {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.legal) {P : Set Curve} (hP : MeasurableSet P) (h : ∀ᵐ c ∂chordal k w, c ∈ P) :
    ∀ᵐ g ∂w.field k, jointGraph ((k, w), g) ∈ P := by
  have h1 := (N47_2Fin.Wal.jointGraph_spec.2 k w hk hw.1).2
  rw [← N6_3.paired_fst hk hw.1] at h
  have h2 := ae_of_ae_map measurable_fst.aemeasurable h
  rw [← N37_3.paired_snd hk hw.1]
  refine (ae_map_iff measurable_snd.aemeasurable (hP.preimage (N47_2FinLaw.meas_joint w))).2 ?_
  filter_upwards [h1, h2] with q h3 h4
  exact h3 ▸ h4

/-- A real point which depends on the record is not visited. -/
theorem skp_gen (hK : narrow K) (hu : u ∈ H) (hSl : ∀ᵐ g ∂Lw K u s, let a := Au K u s g; Slit a.stem a.z a.x a.port a.seam) (j : ℕ) {f : Arrival → ℝ}
    (hm : AEMeasurable (fun g => f (Au K u s g)) (Lw K u s)) (h0 : ∀ a : Arrival, Slit a.stem a.z a.x a.port a.seam → f a ≠ 0)
    (hs : ∀ a a' : Arrival, SameRecord.sameSetting a a' → f a = f a') :
    ∀ᵐ g ∂Lw K u s, j ≤ (Au K u s g).turns → realPt (f (Au K u s g)) ∉ (yrun (Au K u s g) j).trace := by
  have hk : flowing (dual K) := N56_9Fin.flowing_dual hK.1
  have hreal : Measurable realPt := (OnePoint.continuous_coe.comp Complex.continuous_ofReal).measurable
  have hE : NullMeasurableSet {g | realPt (f (Au K u s g)) ∈ (yrun (Au K u s g) j).trace} (Lw K u s) :=
    ((hreal.comp_aemeasurable hm).prodMk (yrun_aem hK hu s hSl j)).nullMeasurableSet_preimage N43_4Fin.measurableSet_mem_trace
  refine cop_ae hK hu j (E := {g | realPt (f (Au K u s g)) ∉ (yrun (Au K u s g) j).trace})
    (Q := fun a y => realPt (a.chosen.sign * f a) ∉ (jointGraph ((dual K, a.word j), y)).trace) hE.compl ?_ ?_
  · intro g a S hl
    refine graph_ae hk.1 hl (P := {c | realPt (a.chosen.sign * f a) ∉ c.trace}) ?_ ?_
    · exact (N43_4Fin.measurableSet_mem_trace.preimage (measurable_const.prodMk measurable_id)).compl
    · exact N14_2.ordinary_polar ⟨hk.1, hk.2.le⟩ hl (mul_ne_zero (sign_ne _) (h0 a S))
  · intro g g' a a' hsm S hQ
    show realPt (f a') ∉ (yrun a' j).trace
    unfold yrun
    split_ifs with hj
    · intro h1
      refine hQ ?_
      have h2 : realPt (a'.chosen.sign * f a') ∈ (jointGraph ((dual K, a'.word j), lyr a' j)).trace := (mem_side _ _ _).1 h1
      rwa [SameRecord.chosen_eq hsm, hs a' a hsm, SameRecord.word_eq hsm j] at h2
    · rw [N40_4Fin.const_trace]; exact fun h => OnePoint.coe_ne_infty _ h

/-- The old vertex is not on a copy. -/
theorem skp_old (hK : narrow K) (hu : u ∈ H) (hSl : ∀ᵐ g ∂Lw K u s, let a := Au K u s g; Slit a.stem a.z a.x a.port a.seam)
    (hYt : ∀ j, ∀ᵐ g ∂Lw K u s, (yrun (Au K u s g) j).trace ⊆ closure half) (j : ℕ) :
    ∀ᵐ g ∂Lw K u s, j ≤ (Au K u s g).turns → (Au K u s g).x ≠ 0 → realPt 0 ∉ nmap (Au K u s g) j '' (nrun (Au K u s g) j).trace := by
  have hk : flowing (dual K) := N56_9Fin.flowing_dual hK.1
  obtain ⟨hrec, -⟩ := lw_meas hK hu s
  have hY := yrun_aem hK hu s hSl j
  have hC : ∀ᵐ g ∂Lw K u s, ContinuousOn (nmap (Au K u s g) j) (closure half) := hSl.mono fun g hS => nmap_cont hS j
  have hM : AEMeasurable (fun g => (yrun (Au K u s g) j).map (nmap (Au K u s g) j)) (Lw K u s) :=
    N42_1Fin.aemeasurable_mapCurve hC (fun p hp => nmap_meas (h := centeredOut (dual K)) hrec hSl j hp) hY (hYt j)
  have hE1 : NullMeasurableSet {g | (Au K u s g).stem.finish = realPt 0} (Lw K u s) :=
    ((IGBlueprint.Lib.N1_1.measurable_finish.comp measurable_fst).comp_aemeasurable hrec).nullMeasurableSet_preimage (measurableSet_singleton _)
  have hE2 : NullMeasurableSet {g | realPt 0 ∈ ((yrun (Au K u s g) j).map (nmap (Au K u s g) j)).trace} (Lw K u s) :=
    (aemeasurable_const.prodMk hM).nullMeasurableSet_preimage N43_4Fin.measurableSet_mem_trace
  have key := cop_ae hK hu j (hE1.union hE2.compl)
    (Q := fun a y => a.x ≠ 0 → ((jointGraph ((dual K, a.word j), y)).map a.chosen.toRight).trace ⊆ closure half ∧
      ∀ q ∈ ((jointGraph ((dual K, a.word j), y)).map a.chosen.toRight).trace, nmap a j q ≠ realPt 0) ?_ ?_
  · filter_upwards [key, hSl, hYt j] with g h1 S h2 hj hx
    rcases h1 hj with h3 | h3
    · exact absurd (Complex.ofReal_injective (OnePoint.coe_injective (S.finish.symm.trans h3))) hx
    · have h4 : realPt 0 ∉ ((yrun (Au K u s g) j).map (nmap (Au K u s g) j)).trace := h3
      rw [N4_1.trace_map_compact isClosed_closure.isCompact h2 (nmap_cont S j)] at h4
      unfold yrun at h4
      rwa [ite_eq_left hj] at h4
  · intro g a S hl
    by_cases hx : a.x = 0
    · exact ae_of_all _ fun y h => absurd hx h
    obtain ⟨x₀, hx₀, hu⟩ := old_uni S hx j
    have h1 := graph_ae hk.1 hl (P := {c | realPt (a.chosen.sign * x₀) ∉ c.trace})
      (N43_4Fin.measurableSet_mem_trace.preimage (measurable_const.prodMk measurable_id)).compl
      (N14_2.ordinary_polar ⟨hk.1, hk.2.le⟩ hl (mul_ne_zero (sign_ne _) hx₀))
    filter_upwards [h1, N47_2FinLaw.graph_half hk.1 hl] with y h2 h3 _
    have h4 : ((jointGraph ((dual K, a.word j), y)).map a.chosen.toRight).trace ⊆ closure half := by
      rintro _ ⟨r, hr, rfl⟩
      rw [N64_4Fin.run_toRight]; exact N63_6Fin.toRight_cl _ (h3 ⟨r, hr, rfl⟩)
    refine ⟨h4, fun q hq he => ?_⟩
    rw [hu q (h4 hq) he] at hq
    exact h2 ((mem_side _ _ _).1 hq)
  · intro g g' a a' hsm S hQ
    by_cases hx : a'.x = 0
    · left; show a'.stem.finish = realPt 0; rw [S.finish, hx]
    right
    show ¬ realPt 0 ∈ ((yrun a' j).map (nmap a' j)).trace
    by_cases hj : j ≤ a'.turns
    · have e0 : yrun a' j = (jointGraph ((dual K, a.word j), lyr a' j)).map a.chosen.toRight := by
        unfold yrun; rw [ite_eq_left hj, ← SameRecord.chosen_eq hsm, ← SameRecord.word_eq hsm j]; rfl
      have e1 : a.x = a'.x := by unfold Arrival.x; rw [SameRecord.stem_eq hsm]
      obtain ⟨h1, h2⟩ := hQ (by rw [e1]; exact hx)
      rw [← e0] at h1 h2
      rw [N4_1.trace_map_compact isClosed_closure.isCompact h1 (nmap_cont S j)]
      rintro ⟨q, hq, he⟩
      exact h2 q hq (by rw [← nmap_same hsm j]; exact he)
    · unfold yrun
      rw [ite_eq_right hj, map_const, N40_4Fin.const_trace, nmap_pole S, ite_eq_right fun h => hj h.le]
      exact fun h => OnePoint.coe_ne_infty _ h

/-- The points which the copies do not visit. -/
structure Skp (a : Arrival) : Prop where
  xz : a.x ≠ 0
  far : ∀ j ≤ a.turns, ∀ e : Side, realPt (e.sign*a.width) ∉ (nrun a j).trace
  seam : ∀ j ≤ a.turns, ∀ x, Oki a j x → vv a j x = a.seam → realPt x ∉ (nrun a j).trace
  old : ∀ j ≤ a.turns, realPt 0 ∉ nmap a j '' (nrun a j).trace

/-- The seam is not on a copy. -/
theorem skp_seam {a : Arrival} {j : ℕ} (h : realPt (nearEnd a) ∉ (N62_7Fin.inSlit N43_3Fin.flip jointGraph a j).trace) (S : Slit a.stem a.z a.x a.port a.seam)
    {x : ℝ} (hx : Oki a j x) (he : vv a j x = a.seam) : realPt x ∉ (nrun a j).trace := fun h1 => by
  have hs := sgn_mul a.chosen
  have h2 : realPt (a.chosen.sign*x) ∈ (chd a j).trace := (mem_side _ _ _).1 h1
  apply h
  unfold vv at he
  unfold N62_7Fin.inSlit nearEnd
  split_ifs at he ⊢ with hj
  · have h3 : targetMap (-a.width) (realPt (a.chosen.sign*x)) = realPt (a.chosen.sign*(a.seam - a.port a.chosen)) := by
      have h4 : ((a.chosen.sign*x : ℝ) : ℂ) ≠ (a.width : ℂ) := fun h => hx hj (by exact_mod_cast h)
      show targetMap (-a.width) (pt ((a.chosen.sign*x : ℝ) : ℂ)) = _
      rw [N63_6Fin.target_tm h4, ← he]
      refine congrArg pt ?_
      unfold N63_6Fin.tm
      push_cast; ring
    rw [← h3, N4_1.trace_map_compact (N4_1.isCompact_trace _) subset_rfl
      (N33_1Fin.continuous_targetMap (neg_ne_zero.2 (width_pos S).ne')).continuousOn]
    exact ⟨_, h2, rfl⟩
  · rw [← he, add_sub_cancel_left]; exact h2

/-- **The points which the copies do not visit**, at almost every regular landing. -/
theorem skp_ae (hK : narrow K) (hu : u ∈ H) (s : Side) : ∀ᵐ g ∂Word.bare.field K, (Au K u s g).regularHit → Skp (Au K u s g) := by
  have hk : flowing (dual K) := N56_9Fin.flowing_dual hK.1
  obtain ⟨S, hS, -, -⟩ := N62_8Fin.rigidStep hk
  have h0 : ∀ᵐ g ∂Lw K u s, let a := Au K u s g; Facts a ∧ ∀ j ≤ a.turns, ∃ X, Str (dual K) S (nwrd a j) (nlyr a j) (nrun a j) X :=
    (ae_restrict_iff'₀ (reg_null hK hu s)).2 (str_ae hK hu hS s)
  have hSl : ∀ᵐ g ∂Lw K u s, let a := Au K u s g; Slit a.stem a.z a.x a.port a.seam := h0.mono fun g h => h.1.slit
  obtain ⟨hrec, -⟩ := lw_meas hK hu s
  have hW : AEMeasurable (fun g => (Au K u s g).width) (Lw K u s) := (N62_5Fin.place_meas (h := centeredOut (dual K)) hrec hSl).1
  have h1 := ae_all_iff.2 fun j => ae_all_iff.2 fun e : Side => skp_gen hK hu hSl j (f := fun a => e.sign*a.width) (aemeasurable_const.mul hW)
    (fun a S => mul_ne_zero (sign_ne e) (width_pos S).ne') (fun a a' h => by show e.sign*a.width = _; rw [SameRecord.width_eq h])
  have h2 := ae_all_iff.2 fun j => skp_old hK hu hSl (fun j => h0.mono fun g h => yrun_sub h.2) j
  filter_upwards [ae_imp_of_ae_restrict h0, ae_imp_of_ae_restrict h1, ae_imp_of_ae_restrict h2,
    N62_7Fin.n62_7 K .bare u (s.θ+π) hK (N36_2Fin.bare_branching hK.1) hu (ang_mem s)] with g a0 a1 a2 a3 hr
  have hx : (Au K u s g).x ≠ 0 := fun h => hr.2 (by
    show _ ∈ (Word.bare.outerSteps K).changes
    rw [out_chg, h]; simp)
  refine ⟨hx, fun j hj e h => ?_, fun j hj x h4 h5 => skp_seam ((a3 hr).2.2 (IGBlueprint.Lib.N63_4Fin.bare_returnRange hK) j hj).2.1 (a0 hr).1.slit h4 h5,
    fun j hj => a2 hr j hj hx⟩
  have h4 := a1 hr j e hj
  unfold yrun at h4
  rw [ite_eq_left hj] at h4
  exact h4 h

end IGBlueprint.Lib.N63_3Fin
