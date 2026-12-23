import IGBlueprint.Lib.N79_1FedPsdCpl
import IGBlueprint.Lib.N79_1FedPsdDet
import IGBlueprint.Lib.N79_1FedPsdLnk
import IGBlueprint.Lib.N79_1FedSrpAsm

/-!
# `PathSide` of node 79.1 from six parts

`stays_ae`: at a repeated contact the line of the edge does not end, and the path stays on it. `pathSide_of_walls` and `stayHold_of_walls` follow; the second
needs none of the other parts of `StayRepeatHold`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1FedPsd

open IGBlueprint IGBlueprint.QLines IGBlueprint.AnnularCut IGBlueprint.Lib.N79_1Fed
open IGBlueprint.Lib.N79_1RulBas (lowAngle)
open IGBlueprint.Lib.N79_1Edge (rot)
open IGBlueprint IGBlueprint.QLines
open IGBlueprint.Lib.N79_1PosSta (edgeWord)
open IGBlueprint.Lib.N79_1Edge (rot rot_simple)
open IGBlueprint.Lib.N79_1Pos (subarc_eq)
open IGBlueprint.Lib.N79_1Clo (lineIn InHalf ae_lineIn edgeLine_rot)
open IGBlueprint.Lib.N24_2Fin (pc pd measurable_pc measurable_pd pd_pc)

attribute [local instance] N22_1Fin.fldStd
attribute [-instance] curveTopology

/-- The path stays on the line of the edge after the repeated contact, and the line does not end there. -/
def Stays (p : PairParameters) (I : AnnularCut) (h : Fld I.window) (A : Curve) (c ε y : ℚ) (t τ : ℝ) : Prop :=
  τ < 1 ∧ ∃ w, t < w ∧ w < 1 ∧ ∀ v ∈ Icc t w, A.run v ∈ (I.edgeLine p false c ε y h).trace

section
variable {p : PairParameters} {I : AnnularCut} {x : ℝ} {L : CircleWord → Measure DiskPair} {c ε : ℚ}

/-- **For one choice of the rational data the path does not leave the line `L`.** -/
theorem not_bad_ae (g1 : PathDoor) (g2 : RawDoor) (g4 : DoorList) (g6 : BadEvent) {V : (c ε : ℚ) → Fld (halfDisc c ε) → ℝ} (hV : Reader V)
    (hp : p.good) (hI : I.marked) (hs : I.separated) (ht : TipRead I) (hx : x ∈ Ioo 0 I.modulus)
    (hL : IGBlueprint.Lib.N21_1Parts.DiskKernelsBody p.q 0 (refC p) L) (h0 : 0 < ε) (hε : 2 * (ε : ℝ) < min π I.modulus) (hm : (ε : ℝ) < mid I x)
    {P : Measure (Cod × HField)} [IsFiniteMeasure P] (hP : Coupled p I L c ε P) {i : Idx} (hi : i.Ok p I c ε) : ∀ᵐ ω ∂P, ω ∉ Bad p I x c ε i := by
  have s2 : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  obtain ⟨hp1, -⟩ := kernel_snd hp hI hs ht hL
  have hb := (N79_1PosSta.edgeSteps_spec p I (c : ℝ) ε).1
  have := HalfDiscLine.prob_steps hb
  have hf : IsFiniteMeasure ((L (refWord p I)).map pc) := inferInstance
  obtain ⟨D, hD⟩ := exists_list g4 (i.o : ℝ) i.ρ
  have hX : MeasurableSet {z : (ℕ → ℝ) × (ℕ → ℝ) | z.1 = z.2} := measurableSet_eq_fun measurable_fst measurable_snd
  have k1 : ∀ n, Wallwise P (fun ω => code (pastWall I x (pd ω.1).1 i.s i.k i.o i.ρ)) fun κ ω => PathGood p I x V c ε i.s i.k i.o i.ρ (D κ n) ω.1 :=
    fun n => (g1 p I hp hI hs ht x hx L hL V hV c ε h0 hε hm i.s i.k i.o i.ρ hi.pos hi.ball fun κ => D κ n).pull measurable_fst
      (by rw [hP.fst])
  have k2 : ∀ n, Wallwise P (fun ω => code (wallOf (i.wal p I c ε ω.2) i.o i.ρ)) fun κ ω =>
      RawGood p.q V (I.edgeSteps p c ε) (-(i.y : ℝ)) 0 (lowAngle p false i.m) i.o i.ρ (D κ n) ω.2 :=
    fun n => (g2 p.q hp.1 V hV _ hb (-(i.y : ℝ)) 0 _ hi.turn.symm hi.ready hi.ready' i.o i.ρ hi.pos fun κ => D κ n).pull measurable_snd hP.snd
  have k1' : Wallwise P (fun ω => code (pastWall I x (pd ω.1).1 i.s i.k i.o i.ρ)) fun κ ω => ∀ n, PathGood p I x V c ε i.s i.k i.o i.ρ (D κ n) ω.1 := by
    refine ⟨(k1 0).1, ?_⟩
    filter_upwards [ae_all_iff.2 fun n => (k1 n).2] with κ h
    exact ae_all_iff.2 h
  have k2' : Wallwise P (fun ω => code (wallOf (i.wal p I c ε ω.2) i.o i.ρ)) fun κ ω =>
      ∀ n, RawGood p.q V (I.edgeSteps p c ε) (-(i.y : ℝ)) 0 (lowAngle p false i.m) i.o i.ρ (D κ n) ω.2 := by
    refine ⟨(k2 0).1, ?_⟩
    filter_upwards [ae_all_iff.2 fun n => (k2 n).2] with κ h
    exact ae_all_iff.2 h
  -- the wall is linked
  have hl : ∀ᵐ ω ∂P, Linked (wallOf (i.wal p I c ε ω.2) i.o i.ρ) i.o i.ρ := by
    filter_upwards [ae_of_ae_map measurable_snd.aemeasurable (hP.snd.ae_le (N79_1Clo.line_geom hp.1 hb hi.ready'))] with ω h
    exact wall_linked h.2.1 _ (by exact_mod_cast hi.pos)
  set N : Set (Cod × HField) := (Bad p I x c ε i)ᶜ ∪ {ω | ¬ (restrictField (halfDisc c ε) ω.2 = readHalf p I c ε (pd ω.1).2 ∧
    Linked (wallOf (i.wal p I c ε ω.2) i.o i.ρ) i.o i.ρ)} with hN
  have hN0 : NullMeasurableSet N P := (g6 p I hp hI hs ht x hx L hL c ε P hP i hi).compl.union (NullMeasurableSet.of_null (ae_iff.1 (hP.same.and hl)))
  have key := both_walls k1' k2' hX hN0 fun κ ω _ e2 h1 h2 => by
    by_cases hsm : restrictField (halfDisc c ε) ω.2 = readHalf p I c ε (pd ω.1).2 ∧ Linked (wallOf (i.wal p I c ε ω.2) i.o i.ρ) i.o i.ρ
    · exact Or.inl (not_bad hi hD hsm.1 hsm.2 e2 h1 h2)
    · exact Or.inr hsm
  filter_upwards [key, hP.same.and hl] with ω h1 h2 h3
  obtain ⟨A, d, t, τ, M, hn⟩ := h3
  rcases h1 (congrArg code M.wall) with h4 | h4
  · exact h4 ⟨A, d, t, τ, M, hn⟩
  · exact h4 h2

/-- **At a repeated contact the path stays on the line of the edge.** -/
theorem stays_ae (g1 : PathDoor) (g2 : RawDoor) (g3 : RootDoor) (g4 : DoorList) (g5 : ValueRead) (g6 : BadEvent)
    (hp : p.good) (hI : I.marked) (hs : I.separated) (ht : TipRead I) (hx : x ∈ Ioo 0 I.modulus)
    (hL : IGBlueprint.Lib.N21_1Parts.DiskKernelsBody p.q 0 (refC p) L) :
    ∀ᵐ w ∂L (refWord p I), ∀ c ε : ℚ, ∀ A : Curve, RefLine I x w.1 A → ∀ h : Fld I.window,
      restrictField (collar I (mid I x)) h = toCollar p I (mid I x) w.2 → ∀ (y : ℚ) (a t τ : ℝ), AtRepeat p I x h A c ε y a t τ →
        Stays p I h A c ε y t τ := by
  obtain ⟨V, hV⟩ := g5
  refine ae_all_iff.2 fun c => ae_all_iff.2 fun ε => ?_
  by_cases hO : 0 < ε ∧ 2 * (ε : ℝ) < min π I.modulus ∧ (ε : ℝ) < mid I x
  swap
  · exact .of_forall fun w A _ h _ y a t τ hR => absurd ⟨hR.ok.pos, hR.ok.small, hR.ok.lt⟩ hO
  obtain ⟨P, hPf, hP⟩ := coupled (c := c) hp hI hs ht hL hO.1 hO.2.1
  refine of_code (Q := fun w => ∀ A : Curve, RefLine I x w.1 A → ∀ h : Fld I.window,
      restrictField (collar I (mid I x)) h = toCollar p I (mid I x) w.2 → ∀ (y : ℚ) (a t τ : ℝ), AtRepeat p I x h A c ε y a t τ →
        Stays p I h A c ε y t τ) hp hI hs ht hL hP ?_
  have h1 : ∀ᵐ ω ∂P, ∀ i : Idx, i.Ok p I c ε → ω ∉ Bad p I x c ε i := by
    refine ae_all_iff.2 fun i => ?_
    by_cases hi : i.Ok p I c ε
    · exact (not_bad_ae g1 g2 g4 g6 hV hp hI hs ht hx hL hO.1 hO.2.1 hO.2.2 hP hi).mono fun ω h _ => h
    · exact .of_forall fun ω h => absurd h hi
  filter_upwards [h1, g3 p I hp hI hs ht x hx L hL c ε P hP] with ω k1 k2 A hA h hh y a t τ hR
  obtain ⟨hτ, i, hi, d, τ', M, O, hO', hsub⟩ := k2 A hA h hh y a t τ hR
  refine ⟨hτ, ?_⟩
  obtain ⟨w, hw, hw1, hon⟩ : ∃ w, t < w ∧ w < 1 ∧ ∀ v ∈ Icc t w, A.run v ∈ rot '' (i.lin p I c ε ω.2).trace := by
    by_contra hn
    exact k1 i hi ⟨A, d, t, τ', M, hn⟩
  obtain ⟨δ, hδ, hnear⟩ := Metric.eventually_nhds_iff.1 ((N17_2Window.continuous_run A).continuousAt.eventually_mem hO')
  refine ⟨min w (t + δ/2), lt_min hw (by linarith), (min_le_left _ _).trans_lt hw1, fun v hv => ?_⟩
  have h3 := hv.2.trans (min_le_right w (t + δ/2))
  exact hsub ⟨hon v ⟨hv.1, hv.2.trans (min_le_left _ _)⟩, hnear (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hv.1])⟩

/-- The path on the line gives the line on the path. -/
theorem line_on {A E : Curve} (hA : A.Simple) (hE : E.Simple) {a t τ : ℝ} (ha : 0 < a) (hat : a < t) (ht : t < 1) (hsub : (A.part a t).subarc E)
    (hτ0 : τ ∈ Ioc (0:ℝ) 1) (e : E.run τ = A.run t) (hτ : τ < 1) (h : ∃ w, t < w ∧ w < 1 ∧ ∀ v ∈ Icc t w, A.run v ∈ E.trace) :
    (∃ q, 0 ≤ q ∧ q < τ ∧ E.part q τ = A.part a t) ∧ ∃ δ > 0, ∀ σ ∈ Ioo τ (τ + δ), E.run σ ∈ A.trace := by
  obtain ⟨w, hw, hw1, hon⟩ := h
  obtain ⟨q, τ', hq, hqτ, hτ', e1⟩ := subarc_eq hA ha.le hat ht.le hsub
  have e2 : E.run τ' = A.run t := by
    have h5 := congrArg Curve.finish e1
    rwa [N31_6.finish_part, N31_6.finish_part] at h5
  obtain rfl : τ' = τ := hE ⟨(hq.trans_lt hqτ).le, hτ'⟩ ⟨hτ0.1.le, hτ0.2⟩ (e2.trans e.symm)
  refine ⟨⟨q, hq, hqτ, e1⟩, ?_⟩
  obtain ⟨b, hb, hb1, hs⟩ := goes_of_in hE hA hq hqτ hτ ha.le hat ht e1.symm ⟨w - t, by linarith, fun v hv => hon v ⟨hv.1.le, by linarith [hv.2]⟩⟩
  obtain ⟨u, v, hu, huv, hv, e3⟩ := subarc_eq hE hq (hqτ.trans hb) hb1.le hs
  refine ⟨b - τ', by linarith, fun σ hσ => ?_⟩
  have h6 : A.run '' Icc u v = E.run '' Icc q b := by
    rw [← N15_1.trace_part A hu huv.le hv, ← N15_1.trace_part E hq (hqτ.trans hb).le hb1.le, e3]
  obtain ⟨r, hr, e4⟩ : E.run σ ∈ A.run '' Icc u v := h6 ▸ ⟨σ, ⟨(hqτ.trans hσ.1).le, by linarith [hσ.2]⟩, rfl⟩
  exact ⟨r, ⟨hu.trans hr.1, hr.2.trans hv⟩, e4⟩

/-- The lines of the edge are lines in their half discs. -/
theorem edge_simple (hp : p.good) (hI : I.marked) (hs : I.separated) (ht : TipRead I) (hx : x ∈ Ioo 0 I.modulus)
    (hL : IGBlueprint.Lib.N21_1Parts.DiskKernelsBody p.q 0 (refC p) L) : ∀ᵐ w ∂L (refWord p I), ∀ c ε y : ℚ, OkT p I (mid I x) c ε y →
      ∀ h : Fld I.window, restrictField (collar I (mid I x)) h = toCollar p I (mid I x) w.2 → (I.edgeLine p false c ε y h).Simple := by
  simp only [ae_all_iff]
  intro c ε y hO
  have hW : (edgeWord p I false c ε y).ready := hO.ready
  filter_upwards [edge_transfer_ref hp hI hs ht hx hL hO.pos hO.small hO.lt (P := fun k => InHalf c ε y (lineIn p I false c ε y k))
    (ae_lineIn hp hO.near hW)] with w k h hh
  exact (edge_closed (k h hh)).1

end

/-- **`PathSide` from the six parts.** -/
theorem pathSide_of_walls (g1 : PathDoor) (g2 : RawDoor) (g3 : RootDoor) (g4 : DoorList) (g5 : ValueRead) (g6 : BadEvent) : PathSide := by
  intro p I hp hI hs ht x hx L hL
  filter_upwards [stays_ae g1 g2 g3 g4 g5 g6 hp hI hs ht hx hL, edge_simple hp hI hs ht hx hL] with w k1 k2 A hA h hh c ε y a t τ hR _
  obtain ⟨hτ, hw⟩ := k1 c ε A hA h hh y a t τ hR
  obtain ⟨-, δ, hδ, h1⟩ := line_on hA.1 (k2 c ε y hR.ok h hh) hR.pos hR.lt hR.lt1 hR.sub hR.time hR.at_time hτ hw
  refine ⟨1, one_pos, δ, hδ, fun σ hσ _ hl => ?_⟩
  obtain ⟨v, -, hj⟩ := hl
  refine hj.source_mem.2 ?_
  obtain ⟨u, hu, e⟩ := h1 σ hσ
  refine ⟨u, hu, ?_⟩
  rw [← e]; exact line_pt hA hu

/-- **`StayRepeatHold` from the six parts.** -/
theorem stayHold_of_walls (g1 : PathDoor) (g2 : RawDoor) (g3 : RootDoor) (g4 : DoorList) (g5 : ValueRead) (g6 : BadEvent) : StayRepeatHold := by
  intro p I hp hI hs ht x hx L hL
  filter_upwards [stays_ae g1 g2 g3 g4 g5 g6 hp hI hs ht hx hL, edge_simple hp hI hs ht hx hL]
    with w k1 k2 A hA h hh c ε y hO a t ha hat ht1 hb hf hpast hd hsub
  have hE := k2 c ε y hO h hh
  obtain ⟨q, τ, hq, hqτ, hτ, e⟩ := subarc_eq hA.1 ha.le hat ht1.le hsub
  have hEt : (I.edgeLine p false c ε y h).run τ = A.run t := by
    have h5 := congrArg Curve.finish e
    rwa [N31_6.finish_part, N31_6.finish_part] at h5
  have hR : AtRepeat p I x h A c ε y a t τ := ⟨hO, ha, hat, ht1, hb, hf, hpast, hd, hsub, ⟨hq.trans_lt hqτ, hτ⟩, hEt⟩
  obtain ⟨hτ1, hw⟩ := k1 c ε A hA h hh y a t τ hR
  obtain ⟨-, h1⟩ := line_on hA.1 hE ha hat ht1 hsub hR.time hEt hτ1 hw
  exact goes_of_in hA.1 hE ha.le hat ht1 hq hqτ hτ1 e h1

end IGBlueprint.Lib.N79_1FedPsd
