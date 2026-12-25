import IGBlueprint.Lib.N73_1FinSym
import IGBlueprint.Lib.N76_1FinTransport
import IGBlueprint.Lib.N8_2FinGerm2
import LQGMetric.Papers.CONF.S3D127A1
import QuantumZipper.Proofs.Zipper.FieldLawler3Refl
import MoT.S11ZAA
import MoT.S03A2MA
import MoT.S11ZGA

/-!
# 11.Za, part B: the length on `(-r,r) ∖ 0`

Existence for `r` is existence for all rational `q < r` (`ex_iff`); so the length is Borel in `(r, h)` together (`measurable_len`). The size
next to the root is a good size (`good_size`). The length on radius `δ` is read from the field on radius `δ` (`len_near`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S11ZA

open Anc MoT.S03A2

/-- The two sides of the root up to distance `r`. -/
def edgeR (r : ℝ) : Set ℝ := {x : ℝ | x ≠ 0 ∧ (x : ℂ) ∈ Metric.ball (0 : ℂ) r}

theorem mem_edgeR {r x : ℝ} : x ∈ edgeR r ↔ x ≠ 0 ∧ |x| < r := by
  simp [edgeR]

theorem edgeR_open (r : ℝ) : IsOpen (edgeR r) :=
  isOpen_compl_singleton.inter (Metric.isOpen_ball.preimage Complex.continuous_ofReal)

theorem edgeR_mono {q r : ℝ} (h : q ≤ r) : edgeR q ⊆ edgeR r := fun _ hx =>
  mem_edgeR.2 ⟨(mem_edgeR.1 hx).1, (mem_edgeR.1 hx).2.trans_le h⟩

theorem flatR (r : ℝ) : FlatEdge hWin (edgeR r) :=
  ⟨edgeR_open r, fun _ _ => ⟨1, one_pos, by ext z; exact and_comm⟩⟩

theorem flat_near {q δ : ℝ} (h : q ≤ δ) : FlatEdge (ballWin hWin δ) (edgeR q) := by
  refine ⟨edgeR_open q, fun x hx => ⟨δ - |x|, by linarith [(mem_edgeR.1 hx).2], ?_⟩⟩
  have e : points (ballWin hWin δ) = Metric.ball 0 δ ∩ points hWin :=
    (Metric.isOpen_ball.inter hWin.isOpen).interior_eq
  rw [e]
  ext z
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h2, h1.2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨⟨?_, h2⟩, h1⟩
    rw [mem_ball_iff_norm] at h1
    rw [mem_ball_zero_iff]
    have := norm_add_le (z - x) (x : ℂ)
    rw [sub_add_cancel, Complex.norm_real, Real.norm_eq_abs] at this
    linarith

variable {γ : ℝ}

/-- The length on radius `r` exists as a limit. -/
def Ex (γ r : ℝ) (h : HField) : Prop := ∃ ν, Vg (edgeR r) (edgeSeq γ h) ν

theorem Ex.spec {r : ℝ} {h : HField} (H : Ex γ r h) : Vg (edgeR r) (edgeSeq γ h) (edgeLen γ (edgeR r) h) :=
  edgeLen_spec H.choose_spec

theorem len_not {r : ℝ} {h : HField} (H : ¬Ex γ r h) : edgeLen γ (edgeR r) h = 0 := dite_eq_right H

theorem Ex.mono {q r : ℝ} (hqr : q ≤ r) {h : HField} (H : Ex γ r h) :
    Ex γ q h ∧ edgeLen γ (edgeR q) h = (edgeLen γ (edgeR r) h).restrict (edgeR q) := by
  have h1 := H.spec.restrict (edgeR_open q) (edgeR_mono hqr)
  exact ⟨⟨_, h1⟩, (Ex.spec ⟨_, h1⟩).unique (edgeR_open q) h1⟩

theorem ex_iff {r : ℝ} {h : HField} : Ex γ r h ↔ ∀ q : ℚ, (q : ℝ) < r → Ex γ q h := by
  refine ⟨fun H q hq => (H.mono hq.le).1, fun H => ?_⟩
  have h1 : ∀ i : ℕ, Ex γ (r - 1 / ((i : ℝ) + 1)) h := fun i => by
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show r - 1 / ((i : ℝ) + 1) < r by
      have : 0 < 1 / ((i : ℝ) + 1) := by positivity
      linarith)
    exact ((H q hq2).mono hq1.le).1
  refine ⟨_, Vg.glue (fun i => edgeR_open _) (fun i => edgeR_mono ?_) (fun x hx => ?_)
    ((edge_rep γ h _).locFin (edgeS_fits γ (flatR r))) fun i => (h1 i).spec⟩
  · have : 0 < 1 / ((i : ℝ) + 1) := by positivity
    linarith
  · obtain ⟨hx0, hxr⟩ := mem_edgeR.1 hx
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hxr)
    exact mem_iUnion.2 ⟨n, mem_edgeR.2 ⟨hx0, by linarith⟩⟩

theorem measurable_ex (q : ℝ) : MeasurableSet {h : HField | Ex γ q h} := by
  convert (S03A2M.edge_borel γ (flatR q)).2 using 1
  ext h
  exact ⟨fun H => H.spec, fun H => ⟨_, H⟩⟩

theorem measurable_ex2 : MeasurableSet {p : ℝ × HField | Ex γ p.1 p.2} := by
  have e : {p : ℝ × HField | Ex γ p.1 p.2} = ⋂ q : ℚ, {p : ℝ × HField | p.1 ≤ (q : ℝ)} ∪ {p | Ex γ q p.2} := by
    ext p
    simp only [mem_iInter, mem_union, mem_ofPred_eq]
    exact ex_iff.trans (forall_congr' fun q => by rw [← not_lt, imp_iff_not_or])
  rw [e]
  exact MeasurableSet.iInter fun q => (measurableSet_le measurable_fst measurable_const).union (measurable_snd (measurable_ex _))

theorem len_sup {r : ℝ} {h : HField} (H : Ex γ r h) (B : Set ℝ) (hB : MeasurableSet B) :
    edgeLen γ (edgeR r) h B = ⨆ q : ℚ, if (q : ℝ) < r then edgeLen γ (edgeR q) h B else 0 := by
  refine le_antisymm ?_ (iSup_le fun q => ?_)
  · have hU : ⋃ q : {q : ℚ // (q : ℝ) < r}, edgeR q = edgeR r := by
      refine subset_antisymm (iUnion_subset fun q => edgeR_mono q.2.le) fun x hx => ?_
      obtain ⟨hx0, hxr⟩ := mem_edgeR.1 hx
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hxr
      exact mem_iUnion.2 ⟨⟨q, hq2⟩, mem_edgeR.2 ⟨hx0, hq1⟩⟩
    have hr : (edgeLen γ (edgeR r) h).restrict (edgeR r) = edgeLen γ (edgeR r) h :=
      Measure.restrict_eq_self_of_ae_mem (by rw [ae_iff]; exact H.spec.1)
    have hd : Directed (· ⊆ ·) fun q : {q : ℚ // (q : ℝ) < r} => edgeR q := fun a b =>
      (le_total a b).elim (fun h => ⟨b, edgeR_mono (by exact_mod_cast h), subset_rfl⟩)
        fun h => ⟨a, subset_rfl, edgeR_mono (by exact_mod_cast h)⟩
    have h1 := Measure.restrict_iUnion_apply_eq_iSup (μ := edgeLen γ (edgeR r) h) hd hB
    rw [hU, hr] at h1
    rw [h1]
    refine iSup_le fun q => ?_
    refine le_trans (le_of_eq ?_) (le_iSup _ q.1)
    rw [ite_eq_left q.2, (H.mono q.2.le).2]
  · split_ifs with hq
    · rw [(H.mono hq.le).2]; exact Measure.restrict_apply_le _ _
    · exact zero_le

/-- **The length is Borel in the radius and the field together.** -/
theorem measurable_len {B : Set ℝ} (hB : MeasurableSet B) : Measurable fun p : ℝ × HField => edgeLen γ (edgeR p.1) p.2 B := by
  have e : (fun p : ℝ × HField => edgeLen γ (edgeR p.1) p.2 B) = fun p => if Ex γ p.1 p.2 then
      ⨆ q : ℚ, if (q : ℝ) < p.1 then edgeLen γ (edgeR q) p.2 B else 0 else 0 := by
    funext p
    split_ifs with H
    · exact len_sup H B hB
    · rw [len_not H]; rfl
  rw [e]
  refine Measurable.ite measurable_ex2 (Measurable.iSup fun q => ?_) measurable_const
  exact Measurable.ite (measurableSet_lt measurable_const measurable_fst)
    ((Measure.measurable_coe hB).comp ((S03A2M.edge_borel γ (flatR q)).1.comp measurable_snd)) measurable_const

theorem len_compact (r : ℝ) (h : HField) {K : Set ℝ} (hK : IsCompact K) (hKr : K ⊆ edgeR r) : edgeLen γ (edgeR r) h K < ⊤ := by
  by_cases H : Ex γ r h
  · exact H.spec.2.1 K hK hKr
  · rw [len_not H]; exact ENNReal.zero_lt_top

/-! ## The size next to the root -/

/-- The part of the bank `s` up to distance `a`. -/
def bk (s : Side) (a : ℝ) : Set ℝ := {x | 0 < s.sign * x ∧ s.sign * x ≤ a}

theorem size_eq (s : Side) (r : ℝ) (h : HField) (a : ℝ) :
    (Gauge.len s).size γ (Metric.ball 0 r) h a = edgeLen γ (edgeR r) h (bk s a) := by
  rw [edgeLen_half]; rfl

theorem measurable_bk (s : Side) (a : ℝ) : MeasurableSet (bk s a) :=
  (measurableSet_lt measurable_const (measurable_const_mul _)).inter (measurableSet_le (measurable_const_mul _) measurable_const)

theorem abs_sign (s : Side) (x : ℝ) : |s.sign * x| = |x| := by
  cases s <;> simp [Side.sign]

theorem good_size (s : Side) (r : ℝ) (h : HField) : Good ((Gauge.len s).size γ (Metric.ball 0 r) h) r := by
  set μ := edgeLen γ (edgeR r) h with hμ
  have hs : (Gauge.len s).size γ (Metric.ball 0 r) h = fun a => μ (bk s a) := funext fun a => size_eq s r h a
  rw [hs]
  have hmono : ∀ {a b : ℝ}, a ≤ b → bk s a ⊆ bk s b := fun hab x hx => ⟨hx.1, hx.2.trans hab⟩
  refine ⟨fun a b hab => measure_mono (hmono hab), fun a h0 hr => ?_, fun a h0 hr hf m hm => ?_⟩
  · refine le_antisymm (le_iInf fun q => ?_) ?_
    · split_ifs with hq
      · exact measure_mono (hmono hq.1.le)
      · exact le_top
    · by_cases ha : μ (bk s a) = ⊤
      · rw [ha]; exact le_top
      have hfin : ∀ q : ℚ, a < q → (q : ℝ) < r → μ (bk s q) ≠ ⊤ := fun q hq hqr => by
        have hc : IsCompact {x : ℝ | s.sign * x ∈ Icc a q} := by
          refine Metric.isCompact_of_isClosed_isBounded (isClosed_Icc.preimage (continuous_const_mul _)) ?_
          refine (Metric.isBounded_closedBall (x := (0 : ℝ)) (r := q)).subset fun x hx => ?_
          rw [mem_closedBall_zero_iff, Real.norm_eq_abs, ← abs_sign s, abs_of_pos (h0.trans_le hx.1)]
          exact hx.2
        have h2 := len_compact (γ := γ) r h hc fun x hx => mem_edgeR.2 ⟨fun h => by
          rw [h] at hx; have := hx.1; simp at this; linarith, by
          rw [← abs_sign s, abs_of_pos (h0.trans_le hx.1)]; exact hx.2.trans_lt hqr⟩
        refine ((measure_mono fun x hx => ?_).trans_lt ((measure_union_le (bk s a) {x : ℝ | s.sign * x ∈ Icc a q}).trans_lt
          (ENNReal.add_lt_top.2 ⟨lt_top_iff_ne_top.2 ha, h2⟩))).ne
        exact (le_total (s.sign * x) a).imp (fun h => ⟨hx.1, h⟩) fun h => ⟨h, hx.2⟩
      have hI : bk s a = ⋂ q : {q : ℚ // a < q ∧ (q : ℝ) < r}, bk s q := by
        refine subset_antisymm (subset_iInter fun q => hmono q.2.1.le) fun x hx => ?_
        obtain ⟨q, hq⟩ := exists_rat_btwn hr
        refine ⟨(mem_iInter.1 hx ⟨q, hq⟩).1, le_of_not_gt fun hc => ?_⟩
        obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn (lt_min hc hr)
        exact absurd (mem_iInter.1 hx ⟨p, hp1, hp2.trans_le (min_le_right _ _)⟩).2 (not_le.2 (hp2.trans_le (min_le_left _ _)))
      obtain ⟨q₀, hq₀⟩ := exists_rat_btwn hr
      have hd : Directed (· ⊇ ·) fun q : {q : ℚ // a < q ∧ (q : ℝ) < r} => bk s q := fun x y =>
        (le_total x y).elim (fun h => ⟨x, subset_rfl, hmono (by exact_mod_cast h)⟩)
          fun h => ⟨y, hmono (by exact_mod_cast h), subset_rfl⟩
      show _ ≤ μ (bk s a)
      rw [hI, Directed.measure_iInter (s := fun q : {q : ℚ // a < q ∧ (q : ℝ) < r} => bk s q)
        (fun q => (measurable_bk s q).nullMeasurableSet) hd ⟨⟨q₀, hq₀⟩, hfin q₀ hq₀.1 hq₀.2⟩]
      refine le_iInf fun q => (iInf_le _ q.1).trans ?_
      rw [ite_eq_left q.2]
  · have h1 : Tendsto (fun n : ℕ => μ (bk s (a / ((n : ℝ) + 1)))) atTop (𝓝 (μ (⋂ n : ℕ, bk s (a / ((n : ℝ) + 1))))) := by
      refine tendsto_measure_iInter_atTop (fun n => (measurable_bk s _).nullMeasurableSet) (fun n k hnk => hmono ?_) ⟨0, ?_⟩
      · gcongr
      · simpa using hf.ne
    have h2 : ⋂ n : ℕ, bk s (a / ((n : ℝ) + 1)) = ∅ := by
      refine eq_empty_of_forall_notMem fun x hx => ?_
      have hx' := fun n => mem_iInter.1 hx n
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (div_pos (hx' 0).1 h0)
      have h3 := (hx' n).2
      rw [lt_div_iff₀ h0] at hn
      have : a / ((n : ℝ) + 1) = 1 / ((n : ℝ) + 1) * a := by ring
      linarith
    rw [h2, measure_empty] at h1
    obtain ⟨n, hn⟩ := (h1.eventually (gt_mem_nhds hm)).exists
    exact ⟨_, by positivity, hn⟩

/-! ## The length is read near the root -/

theorem len_near {q δ : ℝ} (hq : q ≤ δ) (h : HField) : edgeLen γ (edgeR q) h = edgeLen γ (edgeR q) (near δ h) := by
  have hw := Rep.window (S11ZG.ballWin_le hWin δ) (edgeS_fits γ (flat_near hq))
    subset_rfl (edge_rep γ h (edgeR q)) (edge_rep γ (near δ h) (edgeR q))
  by_cases H : ∃ ν, Vg (edgeR q) (edgeSeq γ h) ν
  · have h1 := (edgeLen_spec H.choose_spec).congr hw
    exact h1.unique (edgeR_open q) (edgeLen_spec h1)
  · have H' : ¬∃ ν, Vg (edgeR q) (edgeSeq γ (near δ h)) ν := fun ⟨ν, hν⟩ =>
      H ⟨ν, hν.congr fun K h1 h2 => (hw K h1 h2).mono fun _ h => h.symm⟩
    rw [len_not H]
    have e : edgeLen γ (edgeR q) (near δ h) = 0 := by unfold edgeLen; exact dite_eq_right H'
    exact e.symm

end MoT.S11ZA
