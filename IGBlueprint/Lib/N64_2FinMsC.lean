import IGBlueprint.Lib.N64_2FinMsB

/-!
# Node 64.2, the step `MeasStep`: a random path with a random word and a random target

`Flat a`: the marks of `a` lie on the first turn, as for the word of a target. Then the gaps depend on `a` only by the number of marks (`gap_flat`,
`run_flat`). `Rr`: a random regular path with a random flat word and a random target. `Rr.time`, `Rr.side`, `Rr.arc`, `Rr.path`: the time of the
fusion, its side, the past and the whole path in the half-plane are measurable.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N64_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N49_3Fin (Run)
open IGBlueprint.Lib.N51_1Fin.Tre (Rd)
open IGBlueprint.Lib.N47_2Fin (pathF arcF)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

/-- All marks lie on the first turn. -/
def Flat (a : CircleWord) : Prop := ∀ i : a.Idx, a.turns i = 0

/-- The model with `n` marks. -/
def aN (n : ℕ) : CircleWord := ⟨0, List.replicate n (0, 0, 0)⟩

theorem len_aN (n : ℕ) : (aN n).data.length = n := List.length_replicate

theorem flat_aN (n : ℕ) : Flat (aN n) := fun i => by
  have h : ∀ m ∈ (aN n).data, m.2.2 = 0 := fun m hm => by rw [List.eq_of_mem_replicate hm]
  exact h _ (List.get_mem _ i)

theorem flat_circ (w : Word) (K : ℝ) (u : ℂ) : Flat (w.circular K u) := fun i => by
  have h : ∀ m ∈ (w.circular K u).data, m.2.2 = 0 := by
    intro m hm
    rw [N35_3.circ_data] at hm
    simp only [List.mem_append, List.mem_map, List.mem_singleton] at hm
    rcases hm with (⟨p, -, rfl⟩ | rfl) | ⟨p, -, rfl⟩ <;> rfl
  exact h _ (List.get_mem _ i)

variable {a a' : CircleWord} {r : Radial}

theorem gap_flat (h : Flat a) (i : a.Idx) : r.gap a i = mg i.val r := funext fun t => by
  show r.V i.val t + 2 * π * (a.turns i : ℝ) - r.W t = _
  rw [h i, Int.cast_zero, mul_zero, add_zero]; rfl

theorem all_flat (h : Flat a) {p : ℝ → Prop} (t : ℝ≥0) : (∀ i : a.Idx, p (r.gap a i t)) ↔ ∀ k < a.data.length, p (mg k r t) :=
  ⟨fun H k hk => by have := H ⟨k, hk⟩; rwa [gap_flat h] at this, fun H i => by rw [gap_flat h]; exact H _ i.2⟩

theorem full_flat (h : Flat a) (h' : Flat a') (e : a.data.length = a'.data.length) (t : ℝ≥0) : r.fullFusion a t ↔ r.fullFusion a' t := by
  unfold Radial.fullFusion
  rw [all_flat (p := fun x => x = 0) h, all_flat (p := fun x => x = 0) h', e]

theorem fused_flat (h : Flat a) (h' : Flat a') (e : a.data.length = a'.data.length) (t : ℝ≥0) : r.allFused a t ↔ r.allFused a' t := by
  unfold Radial.allFused
  rw [full_flat h h' e, all_flat (p := fun x => x = fullTurn) h, all_flat (p := fun x => x = fullTurn) h', e]

theorem time_flat (h : Flat a) (h' : Flat a') (e : a.data.length = a'.data.length) : r.firstFull a = r.firstFull a' := by
  unfold Radial.firstFull
  simp only [fused_flat h h' e]

theorem side_flat (h : Flat a) (h' : Flat a') (e : a.data.length = a'.data.length) : r.fusionSide a = r.fusionSide a' := by
  unfold Radial.fusionSide
  rw [time_flat h h' e]
  exact ite_congr (propext (full_flat h h' e _)) (fun _ => rfl) fun _ => rfl

theorem run_flat (h : Flat a) (h' : Flat a') (e : a.data.length = a'.data.length) (H : Run a r) : Run a' r := by
  obtain ⟨i, j, -, -, hm, hg⟩ := H.marks
  have o : ∀ k : a'.Idx, a'.offset k = 0 := fun k => by show 2 * π * (a'.turns k : ℝ) = 0; rw [h' k, Int.cast_zero, mul_zero]
  have tr : ∀ k : a'.Idx, r.gap a' k = r.gap a (Fin.cast e.symm k) := fun k => by rw [gap_flat h', gap_flat h]; rfl
  refine ⟨H.whole, H.gen, ⟨Fin.cast e i, Fin.cast e j, o _, o _, hm, fun t k => ?_⟩, fun k => ?_, ?_⟩
  · rw [tr, tr, tr]; exact hg t _
  · rw [tr]; exact H.cont _
  · obtain ⟨t, ht⟩ := H.fused
    exact ⟨t, (full_flat h h' e t).1 ht⟩

/-! ### The random path -/

theorem meas_dh2 : Measurable fun p : ℂ × ℂ => diskToHalf p.1 (pt p.2) := by
  have e : (fun p : ℂ × ℂ => diskToHalf p.1 (pt p.2)) = fun p => if p.2 = 1 then pole else pt ((p.1 - p.2 * star p.1) / (1 - p.2)) := rfl
  rw [e]
  refine Measurable.ite (measurable_snd (measurableSet_singleton 1)) measurable_const (PathMeasurable.measurable_pt.comp ?_)
  have h1 : Measurable fun p : ℂ × ℂ => star p.1 := Complex.continuous_conj.measurable.comp measurable_fst
  exact (measurable_fst.sub (measurable_snd.mul h1)).div (measurable_const.sub measurable_snd)

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {R : Ω → Radial} {A : Ω → CircleWord} {q : Ω → ℂ}

/-- A random regular path with a random word and a random target. -/
structure Rr (P : Measure Ω) (R : Ω → Radial) (A : Ω → CircleWord) (q : Ω → ℂ) : Prop where
  mR : AEMeasurable R P
  mA : AEMeasurable A P
  mq : AEMeasurable q P
  hq : ∀ᵐ x ∂P, q x ∈ H
  flat : ∀ x, Flat (A x)
  run : ∀ᵐ x ∂P, Run (A x) (R x)

/-- The words with `n` marks. -/
def lenS (A : Ω → CircleWord) (n : ℕ) : Set Ω := {x | (A x).data.length = n}

theorem null_len (hA : AEMeasurable A P) (n : ℕ) : NullMeasurableSet (lenS A n) P := by
  have h : Measurable fun a : CircleWord => a.data.length := N42_1Fin.measurable_length.comp (measurable_snd.comp meas_circ_pair)
  exact (h.comp_aemeasurable hA).nullMeasurableSet_preimage (measurableSet_singleton n)

/-- It is enough to look at the words with a fixed number of marks. -/
theorem glue {β : Type} [MeasurableSpace β] {F : Ω → β} (h : ∀ n, AEMeasurable F (P.restrict (lenS A n))) : AEMeasurable F P := by
  have h1 := AEMeasurable.iUnion h
  rwa [show (⋃ n, lenS A n) = univ from eq_univ_of_forall fun x => mem_iUnion.2 ⟨_, rfl⟩, Measure.restrict_univ] at h1

/-- On the words with `n` marks. -/
theorem Rr.piece (h : Rr P R A q) (n : ℕ) :
    Rd (P.restrict (lenS A n)) R (fun x => (R x).firstFull (aN n)) (aN n) ∧ ∀ᵐ x ∂P.restrict (lenS A n), (A x).data.length = (aN n).data.length := by
  have hl : ∀ᵐ x ∂P.restrict (lenS A n), (A x).data.length = (aN n).data.length := by
    have := ae_restrict_mem₀ (null_len h.mA n)
    filter_upwards [this] with x hx
    rw [len_aN]; exact hx
  have hR : AEMeasurable R (P.restrict (lenS A n)) := h.mR.restrict
  have hrun : ∀ᵐ x ∂P.restrict (lenS A n), Run (aN n) (R x) := by
    filter_upwards [hl, ae_restrict_of_ae h.run] with x h1 h2
    exact run_flat (h.flat x) (flat_aN n) h1 h2
  refine ⟨⟨hR, ?_, hrun⟩, hl⟩
  -- the law of the path
  have hm : NullMeasurable (fun x => (R x).firstFull (aN n)) (P.restrict (lenS A n)) := by
    have hrE : ∀ᵐ x ∂P.restrict (lenS A n), (∀ k, Continuous ((R x).gap (aN n) k)) ∧ ∃ t, (R x).allFused (aN n) t :=
      hrun.mono fun x hx => ⟨hx.cont, hx.fused.imp fun t ht => Or.inl ht⟩
    refine (?_ : AEMeasurable _ _).nullMeasurable
    -- the first zero, from the events of a visit
    refine NullMeasurable.aemeasurable ?_
    refine measurable_of_Iic (δ := NullMeasurableSpace Ω (P.restrict (lenS A n))) fun t => ?_
    obtain ⟨B, hB, e⟩ := N35_2Fin.exists_visitEv (N51_1Fin.obs_ffz (aN n)) 0 0 t
    have hV : MeasurableSet (N35_2Fin.visitEv (N51_1Fin.ffz (aN n)) 0 0 t) := by rw [e]; exact N20_1Z.measurable_past t hB
    refine (hR.nullMeasurableSet_preimage hV).congr ?_
    filter_upwards [hrE] with x hx
    have hc : Continuous (N51_1Fin.ffz (aN n) (R x)) := (continuous_finsetSum _ fun i _ => (hx.1 i).abs).mul
      (continuous_finsetSum _ fun i _ => ((hx.1 i).sub continuous_const).abs)
    refine propext ?_
    show R x ∈ N35_2Fin.visitEv _ 0 0 t ↔ (R x).firstFull (aN n) ≤ t
    rw [N35_2Fin.mem_visitEv hc zero_le]
    have hz : {t | N51_1Fin.ffz (aN n) (R x) t = 0} = {t | (R x).allFused (aN n) t} := Set.ext fun t => N51_1Fin.ffz_zero
    have hmin : (R x).firstFull (aN n) ∈ {t | N51_1Fin.ffz (aN n) (R x) t = 0} := by
      unfold Radial.firstFull
      rw [← hz]
      exact (isClosed_singleton.preimage hc).csInf_mem (hx.2.imp fun t ht => N51_1Fin.ffz_zero.2 ht) (OrderBot.bddBelow _)
    exact ⟨fun ⟨u, hu, h0⟩ => (csInf_le (OrderBot.bddBelow _) (show u ∈ {t | (R x).allFused (aN n) t} from N51_1Fin.ffz_zero.1 h0)).trans hu.2,
      fun h0 => ⟨_, ⟨zero_le, h0⟩, hmin⟩⟩
  exact hm.aemeasurable

/-- The time of the fusion. -/
theorem Rr.time (h : Rr P R A q) : AEMeasurable (fun x => (R x).firstFull (A x)) P := by
  refine glue (A := A) fun n => ?_
  obtain ⟨h1, h2⟩ := h.piece n
  exact h1.mT.congr (h2.mono fun x hx => (time_flat (h.flat x) (flat_aN n) hx).symm)

/-- The side of the fusion. -/
theorem Rr.side (h : Rr P R A q) : AEMeasurable (fun x => (R x).fusionSide (A x)) P := by
  refine glue (A := A) fun n => ?_
  obtain ⟨h1, h2⟩ := h.piece n
  exact h1.side.congr (h2.mono fun x hx => (side_flat (h.flat x) (flat_aN n) hx).symm)

/-- The tip at a random time, in the half-plane. -/
theorem Rr.tip (h : Rr P R A q) {t : Ω → ℝ≥0} (ht : AEMeasurable t P) : AEMeasurable (fun x => diskToHalf (q x) (pt ((R x).tip (t x)))) P :=
  meas_dh2.comp_aemeasurable (h.mq.prodMk (N28_2P3.aemeas_tip h.mR ht (by
    filter_upwards [h.run] with x hx
    exact ⟨hx.gen.cont, hx.whole.tip_cont.continuousOn, fun v _ => hx.gen.gen0 v⟩)))

/-- **The past of the fusion.** -/
theorem Rr.arc (h : Rr P R A q) : AEMeasurable (fun x => ((R x).arc ((R x).firstFull (A x))).map (diskToHalf (q x))) P := by
  have h1 : AEMeasurable (fun x => Curve.ofFun fun t => diskToHalf (q x) (arcF (R x) ((R x).firstFull (A x)) t)) P := by
    refine N28_2P3.aemeas_curve (E := fun (t : ℝ) (x : Ω) => diskToHalf (q x) (arcF (R x) ((R x).firstFull (A x)) t)) (fun u => ?_) ?_
    · exact h.tip (h.time.coe_nnreal_real.mul_const _).real_toNNReal
    · filter_upwards [h.run, h.hq] with x hx hq
      exact (N49_3Fin.cut_cont hx.whole hq _).comp_continuous continuous_subtype_val fun u => u.2
  refine h1.congr ?_
  filter_upwards [h.run, h.hq] with x hx hq
  exact (N49_3Fin.cut_eq hx.whole hq _).symm

/-- **The whole path.** -/
theorem Rr.path (h : Rr P R A q) : AEMeasurable (fun x => (R x).path.map (diskToHalf (q x))) P := by
  have hc : ∀ᵐ x ∂P, ContinuousOn (diskToHalf (q x) ∘ pathF (R x)) unitInterval := by
    filter_upwards [h.run, h.hq] with x hx hq
    exact (N59_2Fin.continuous_diskToHalf (q x) hq).comp_continuousOn hx.whole.cont_path
  have h1 : AEMeasurable (fun x => Curve.ofFun fun t => diskToHalf (q x) (pathF (R x) t)) P := by
    refine N28_2P3.aemeas_curve (E := fun (t : ℝ) (x : Ω) => diskToHalf (q x) (pathF (R x) t)) (fun u => ?_) ?_
    · unfold pathF
      by_cases hu : (u : ℝ) < 1
      · simp only [hu, ite_true]; exact h.tip aemeasurable_const
      · simp only [hu, ite_false]; exact meas_dh2.comp_aemeasurable (h.mq.prodMk aemeasurable_const)
    · filter_upwards [hc] with x hx
      exact hx.comp_continuous continuous_subtype_val fun u => u.2
  refine h1.congr ?_
  filter_upwards [h.run, h.hq] with x hx hq
  exact (N5_2.map_ofFun hx.whole.cont_path (N59_2Fin.continuous_diskToHalf (q x) hq)).symm

end IGBlueprint.Lib.N64_2Fin
