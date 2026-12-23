import IGBlueprint.Lib.N10_9MsFinB

/-!
# Node 11.4, the upward stroke

`StrokesUp`, word for word as in the sub-root of 11.4. The walk along `u` is followed through its
connectors up to the first cursor that is finished or at which a stochastic piece can be launched. This
cursor does not depend on the field. If it is finished the arc is deterministic. Otherwise the fresh
field there gives the first stage, and the later cursors only extend the arc (nodes 7.3).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N11_4Strokes

open IGBlueprint
open IGBlueprint.Lib.N7_3Fin

attribute [local instance] PathMeasurable.sph_borel
attribute [-instance] IGBlueprint.curveTopology

/-- The walk along `u` advanced through its connectors, up to the first piece that is stochastic. -/
def connected (k : ℝ) (s : Side) (u : Wall) : Cursor :=
  (fun c : Cursor => if c.done = true ∨ c.w.ready then c else c.connect k s)^[u.steps.length + 1]
    (Cursor.beginPass k s u 0)

/-- The law of the arc of one walk. -/
def upLaw (k : ℝ) (s : Side) (u : Wall) : Measure Curve := (directWalkLaw k s u).map Prod.fst

def StrokesUp : Prop :=
  ∀ (k : ℝ), ordinary k → ∀ (s : Side) (u : Wall), u.valid →
    let c₀ := connected k s u
    (c₀.done = true → upLaw k s u = Measure.dirac c₀.past) ∧
    (c₀.done = false → c₀.w.ready ∧ ∃ J : Measure (Stage × Curve),
      J.map Prod.fst = stageLaw k c₀.w ∧ J.map Prod.snd = upLaw k s u ∧
      ∀ᵐ z ∂J, (c₀.past.join (z.1.path.map c₀.chart)).Prefix z.2)

/-! ### The prefix relation is Borel -/

theorem measurableSet_prefix : MeasurableSet {z : Curve × Curve | z.1.Prefix z.2} := by
  have : SecondCountableTopology Curve := UniformSpace.secondCountable_of_separable Curve
  have e : {z : Curve × Curve | z.1.Prefix z.2} = ⋂ n : ℕ, ⋃ q : {q : ℚ // (q : ℝ) ∈ unitInterval},
      {z : Curve × Curve | dist (z.2.part 0 (q.1 : ℝ)) z.1 < 1 / ((n : ℝ) + 1)} := by
    ext ⟨X, Y⟩
    simp only [mem_setOf_eq, mem_iInter, mem_iUnion]
    constructor
    · rintro ⟨t, ht, he⟩ n
      let q : ℕ → ℚ := fun j => (⌊t * ((j : ℝ) + 1)⌋₊ : ℚ) / ((j : ℚ) + 1)
      have hq : ∀ j, (q j : ℝ) = (⌊t * ((j : ℝ) + 1)⌋₊ : ℝ) / ((j : ℝ) + 1) := fun j => by
        simp only [q]
        push_cast
        rfl
      have hpos : ∀ j : ℕ, (0 : ℝ) < (j : ℝ) + 1 := fun j => by positivity
      have hup : ∀ j, (q j : ℝ) ≤ t := fun j => by
        rw [hq, div_le_iff₀ (hpos j)]
        exact Nat.floor_le (mul_nonneg ht.1 (hpos j).le)
      have hlo : ∀ j : ℕ, t - 1 / ((j : ℝ) + 1) ≤ (q j : ℝ) := fun j => by
        rw [hq, le_div_iff₀ (hpos j), sub_mul, one_div_mul_cancel (hpos j).ne']
        have := Nat.lt_floor_add_one (t * ((j : ℝ) + 1))
        linarith
      have hmem : ∀ j, (q j : ℝ) ∈ unitInterval := fun j =>
        ⟨by rw [hq]; positivity, (hup j).trans ht.2⟩
      have hlim : Tendsto (fun j => (q j : ℝ)) atTop (𝓝 t) := by
        have h0 : Tendsto (fun j : ℕ => t - 1 / ((j : ℝ) + 1)) atTop (𝓝 t) := by
          simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_sub t
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le h0 tendsto_const_nhds hlo hup
      have h1 := dist_part Y (a := fun _ => 0) (a₀ := 0) tendsto_const_nhds hlim
      have hn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      obtain ⟨j, hj⟩ := (h1.eventually (gt_mem_nhds hn)).exists
      refine ⟨⟨q j, hmem j⟩, ?_⟩
      rw [he, dist_comm] at hj
      exact hj
    · intro h
      choose q hq using h
      obtain ⟨t, ht, φ, hφ, hlim⟩ := isCompact_Icc.tendsto_subseq (x := fun n => ((q n).1 : ℝ))
        (s := unitInterval) fun n => (q n).2
      refine ⟨t, ht, ?_⟩
      have h1 := dist_part Y (a := fun _ => 0) (a₀ := 0) tendsto_const_nhds hlim
      have h2 : Tendsto (fun n => 1 / ((φ n : ℝ) + 1)) atTop (𝓝 0) :=
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop
      have h3 := h1.add h2
      rw [add_zero] at h3
      refine dist_le_zero.1 (ge_of_tendsto' h3 fun n => ?_)
      exact (dist_triangle _ (Y.part 0 ((q (φ n)).1 : ℝ)) _).trans (add_le_add le_rfl (hq (φ n)).le)
  rw [e]
  refine MeasurableSet.iInter fun n => MeasurableSet.iUnion fun q => ?_
  have hm : Measurable fun z : Curve × Curve => z.2.part 0 (q.1 : ℝ) :=
    CurveMeas.measurable_part.comp (measurable_snd.prodMk (measurable_const.prodMk measurable_const))
  exact measurableSet_lt (hm.dist measurable_fst) measurable_const

theorem prefix_refl (X : Curve) : X.Prefix X :=
  ⟨1, ⟨zero_le_one, le_rfl⟩, StrongMarkov.part_zero_one' X⟩

/-! ### The connectors -/

/-- One connector, if there is one to cross. -/
def adv (k : ℝ) (s : Side) (c : Cursor) : Cursor :=
  if c.done = true ∨ c.w.ready then c else c.connect k s

/-- Finished, or a stochastic piece can be launched. -/
def Halt (c : Cursor) : Prop := c.done = true ∨ c.w.ready

/-- Two cursors that differ at most in their fields. -/
def Same (c d : Cursor) : Prop := c.chart = d.chart ∧ c.w = d.w ∧ c.past = d.past ∧ c.done = d.done

theorem Same.halt {c d : Cursor} (h : Same c d) : Halt c ↔ Halt d := by
  unfold Halt
  rw [h.2.1, h.2.2.2]

theorem same_adv {k : ℝ} {s : Side} {c d : Cursor} (h : Same c d) : Same (adv k s c) (adv k s d) := by
  by_cases hc : Halt d
  · have hc' : Halt c := h.halt.2 hc
    unfold Halt at hc hc'
    unfold adv
    rw [if_pos hc, if_pos hc']
    exact h
  · have hc' : ¬ Halt c := fun x => hc (h.halt.1 x)
    unfold Halt at hc hc'
    unfold adv
    rw [if_neg hc, if_neg hc']
    obtain ⟨h1, h2, h3, h4⟩ := h
    unfold Cursor.connect
    rw [h2]
    by_cases hE : d.w.sites s ∩ s.ray = ∅
    · simp only [if_pos hE]
      exact ⟨h1, h2, by simp only [Cursor.complete, h1, h3], rfl⟩
    · simp only [if_neg hE]
      exact ⟨by simp only [h1], rfl, by simp only [h1, h3], rfl⟩

theorem same_iter {k : ℝ} {s : Side} {c d : Cursor} (h : Same c d) (n : ℕ) :
    Same ((adv k s)^[n] c) ((adv k s)^[n] d) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact same_adv ih

theorem cursor_adv {k : ℝ} {s : Side} {u : Wall} {h : HField} :
    ∀ n, (∀ j < n, ¬ Halt ((adv k s)^[j] (Cursor.beginPass k s u h))) →
      (upPass k s u h).cursor n = (adv k s)^[n] (Cursor.beginPass k s u h) := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro hn
    have h1 := hn n (Nat.lt_succ_self n)
    rw [cursor_succ, ih fun j hj => hn j (Nat.lt_succ_of_lt hj), Function.iterate_succ_apply']
    show Cursor.step _ k s = adv k s _
    generalize (adv k s)^[n] (Cursor.beginPass k s u h) = c at h1 ⊢
    unfold Halt at h1
    have h2 : adv k s c = c.connect k s := if_neg h1
    rw [not_or] at h1
    rw [h2]
    unfold Cursor.step
    rw [if_neg h1.1, if_neg h1.2]

theorem cont_iter (k : ℝ) (s : Side) (u : Wall) (h : HField) (n : ℕ) :
    Continuous ((adv k s)^[n] (Cursor.beginPass k s u h)).chart := by
  induction n with
  | zero => exact continuous_id
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    generalize (adv k s)^[n] (Cursor.beginPass k s u h) = c at ih
    unfold adv
    split_ifs
    · exact ih
    · unfold Cursor.connect
      by_cases hE : c.w.sites s ∩ s.ray = ∅
      · simp only [if_pos hE]
        exact ih
      · simp only [if_neg hE]
        exact ih.comp (N5_2.continuous_translate _)

theorem ahead_card (k : ℝ) (s : Side) {u : Wall} (hu : u.valid) :
    (ahead (passWord k s u) s).card ≤ u.steps.length := by
  have h1 : (passWord k s u).atSide s = (u.change fun x => -2 + x).marks s := by cases s <;> rfl
  have h2 : ahead (passWord k s u) s ⊆ (u.steps.map fun x => s.sign * x.1).toFinset := by
    intro m hm
    rw [ahead, Finset.mem_filter, spots, h1, List.mem_toFinset, List.mem_map] at hm
    obtain ⟨⟨a, ha, rfl⟩, hpos⟩ := hm
    rw [change_steps hu] at ha
    unfold Wall.marks at ha
    rcases List.mem_cons.1 ha with rfl | ha
    · simp at hpos
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
      exact List.mem_toFinset.2 (List.mem_map.2 ⟨x, hx, rfl⟩)
  exact (Finset.card_le_card h2).trans ((List.toFinset_card_le _).trans_eq (List.length_map _))

/-! ### The upward stroke -/

theorem strokes_up : StrokesUp := by
  intro k hk s u hu
  have hP : IsProbabilityMeasure ((passWord k s u).field k) := N7_1F.isProb_word k _
  have hb := N7_3Fin.base k hk s u hu
  have hmeas := (N8_1Fin.dbl_of hb).meas
  have hreg : ∀ᵐ h ∂(passWord k s u).field k, Regular (upPass k s u h) :=
    ae_regular' hk (Eventually.of_forall fun _ => hu) (first (s := s) hk hu)
  set N := u.steps.length + 1 with hN
  -- the connectors end
  have hex : ∃ n, n ≤ N ∧ Halt ((adv k s)^[n] (Cursor.beginPass k s u 0)) := by
    by_contra hcon
    obtain ⟨h₁, hR⟩ := hreg.exists
    have hno : ∀ j ≤ N, ¬ Halt ((adv k s)^[j] (Cursor.beginPass k s u h₁)) := fun j hj hh =>
      hcon ⟨j, hj, (same_iter (c := Cursor.beginPass k s u h₁) (d := Cursor.beginPass k s u 0)
        ⟨rfl, rfl, rfl, rfl⟩ j).halt.1 hh⟩
    have hc := cursor_adv (k := k) (s := s) (u := u) (h := h₁) N fun j hj => hno j hj.le
    have hnd : ((upPass k s u h₁).cursor N).done = false := by
      rw [hc, ← Bool.not_eq_true]
      exact fun x => hno N le_rfl (Or.inl x)
    have h1 : N + (ahead ((upPass k s u h₁).cursor N).w s).card ≤ (ahead (passWord k s u) s).card :=
      (st_all (p := upPass k s u h₁) hk hu hR N hnd).2
    have h2 := ahead_card k s hu
    omega
  have hex' : ∃ n, Halt ((adv k s)^[n] (Cursor.beginPass k s u 0)) :=
    let ⟨n, _, h⟩ := hex
    ⟨n, h⟩
  set m := Nat.find hex' with hm
  have hmH : Halt ((adv k s)^[m] (Cursor.beginPass k s u 0)) := Nat.find_spec hex'
  have hmN : m ≤ N := by
    obtain ⟨n, hn, h⟩ := hex
    exact (Nat.find_min' hex' h).trans hn
  have hcon : connected k s u = (adv k s)^[m] (Cursor.beginPass k s u 0) := by
    show (adv k s)^[N] (Cursor.beginPass k s u 0) = _
    conv_lhs => rw [← Nat.sub_add_cancel hmN, Function.iterate_add_apply]
    refine Function.iterate_fixed ?_ _
    unfold Halt at hmH
    show (if _ then _ else _) = _
    rw [if_pos hmH]
  have hcur : ∀ h, Same ((upPass k s u h).cursor m) (connected k s u) := fun h => by
    have hs := fun j => same_iter (k := k) (s := s) (c := Cursor.beginPass k s u h)
      (d := Cursor.beginPass k s u 0) ⟨rfl, rfl, rfl, rfl⟩ j
    rw [cursor_adv m fun j hj x => Nat.find_min hex' hj ((hs j).halt.1 x), hcon]
    exact hs m
  have hH : Halt (connected k s u) := by rw [hcon]; exact hmH
  have hcont : Continuous (connected k s u).chart := by rw [hcon]; exact cont_iter k s u 0 m
  show (_ → _) ∧ (_ → _)
  generalize hc₀ : connected k s u = c₀ at hcur hH hcont ⊢
  have hup : upLaw k s u = ((passWord k s u).field k).map (fun h => (upPass k s u h).arc) := by
    unfold upLaw directWalkLaw
    rw [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hmeas]
    rfl
  constructor
  · intro hd
    have harc : (fun h => (upPass k s u h).arc) = fun _ => c₀.past := by
      funext h
      have h1 : ((upPass k s u h).cursor m).done = true := (hcur h).2.2.2.trans hd
      have h2 : (upPass k s u h).length ≤ m := Nat.sInf_le h1
      have h3 : ((upPass k s u h).cursor (upPass k s u h).length).done = true :=
        Nat.sInf_mem (s := {n | ((upPass k s u h).cursor n).done = true}) ⟨m, h1⟩
      show ((upPass k s u h).cursor (upPass k s u h).length).past = _
      rw [← cursor_done h3 m h2]
      exact (hcur h).2.2.1
    rw [hup, harc, Measure.map_const, measure_univ, one_smul]
  · intro hd
    have hr : c₀.w.ready := by
      rcases hH with x | x
      · exact absurd (hd.symm.trans x) Bool.noConfusion
      · exact x
    refine ⟨hr, ?_⟩
    have hmd : ∀ h, ((upPass k s u h).cursor m).done = false := fun h => (hcur h).2.2.2.trans hd
    have hfr := hb.up.1 m
    have hset : {ω : HField | ((upPass k s u ω).cursor m).done = false} = univ :=
      eq_univ_of_forall hmd
    rw [hset, Measure.restrict_univ] at hfr
    obtain ⟨-, hHm, -, -, hrect⟩ := hfr
    have hlaw : ((passWord k s u).field k).map (fun h => ((upPass k s u h).cursor m).h) =
        c₀.w.field k := by
      ext B hB
      rw [Measure.map_apply_of_aemeasurable hHm hB]
      have h1 := hrect univ B MeasurableSet.univ hB
      simp only [mem_univ, true_and, preimage_univ, Measure.restrict_univ] at h1
      refine h1.trans ?_
      rw [lintegral_congr (g := fun _ => c₀.w.field k B) fun ω => ?_, lintegral_const, measure_univ,
        mul_one]
      show (((upPass k s u ω).cursor m).w.field k) B = _
      rw [(hcur ω).2.1]
    set a : HField → Stage := fun h => sampleStage (k, c₀.w, ((upPass k s u h).cursor m).h) with ha
    have hsm : Measurable fun y : HField => sampleStage (k, c₀.w, y) :=
      N42_1Fin.sampler.1.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
    have hslaw : (c₀.w.field k).map (fun y => sampleStage (k, c₀.w, y)) = stageLaw k c₀.w := by
      have h1 : (coupled k c₀.w).map Prod.fst = stageLaw k c₀.w := N15_6.coupled_fst hk.1 hr.1
      have h2 : (coupled k c₀.w).map Prod.snd = c₀.w.field k := N37_3.coupled_snd hk.1 hr.1
      rw [← h2, Measure.map_map hsm measurable_snd, ← h1]
      exact Measure.map_congr (N42_1Fin.sampler.2 k hk c₀.w hr)
    have ham : AEMeasurable a ((passWord k s u).field k) := hsm.comp_aemeasurable hHm
    have hmapa : ((passWord k s u).field k).map a = stageLaw k c₀.w := by
      have h1 := AEMeasurable.map_map_of_aemeasurable (μ := (passWord k s u).field k)
        hsm.aemeasurable hHm
      rw [hlaw, hslaw] at h1
      exact h1.symm
    have harcm : AEMeasurable (fun h => (upPass k s u h).arc) ((passWord k s u).field k) := hmeas.fst
    have hg : AEMeasurable (fun h => (a h, (upPass k s u h).arc)) ((passWord k s u).field k) :=
      ham.prodMk harcm
    refine ⟨((passWord k s u).field k).map (fun h => (a h, (upPass k s u h).arc)), ?_, ?_, ?_⟩
    · rw [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hg]
      exact hmapa
    · rw [AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hg, hup]
      rfl
    have hae : ∀ᵐ h ∂(passWord k s u).field k,
        (c₀.past.join ((a h).path.map c₀.chart)).Prefix (upPass k s u h).arc := by
      filter_upwards [hreg] with h hR
      have hc := hcur h
      have hpast : ((upPass k s u h).cursor (m + 1)).past = c₀.past.join ((a h).path.map c₀.chart) := by
        rw [cursor_succ]
        show (Cursor.step _ k s).past = _
        rw [N9_3Fin.step_past (hmd h)]
        unfold N9_3Fin.pieceOf
        rw [if_pos (show ((upPass k s u h).cursor m).w.ready by rw [hc.2.1]; exact hr), hc.1, hc.2.1,
          hc.2.2.1]
      have hchain : ∀ n, m + 1 ≤ n → (c₀.past.join ((a h).path.map c₀.chart)).Prefix
          ((upPass k s u h).cursor n).past := by
        intro n hn
        induction n, hn using Nat.le_induction with
        | base => rw [hpast]; exact prefix_refl _
        | succ n _ ih =>
          by_cases hdn : ((upPass k s u h).cursor n).done = true
          · rw [cursor_done hdn (n + 1) (Nat.le_succ n)]
            exact ih
          · exact StrongMarkov.prefix_trans ih
              (N10_9Fin.grow (p := upPass k s u h) hk hu hR (Bool.not_eq_true _ ▸ hdn)).1
      obtain ⟨j, hj0, hj1⟩ := exists_end (p := upPass k s u h) hk hu hR
      have hlen := length_eq hj0 hj1
      show (c₀.past.join ((a h).path.map c₀.chart)).Prefix
        ((upPass k s u h).cursor (upPass k s u h).length).past
      rw [hlen, ← cursor_done hj1 (max (j + 1) (m + 1)) (le_max_left _ _)]
      exact hchain _ (le_max_right _ _)
    -- transport to the joint law
    have hG := PathMeasurable.aemeasurable_path (k := k) (w := c₀.w) hk.1 hr.1
    have hGm := hG.measurable_mk
    set G := hG.mk Stage.path with hGdef
    have e1 : ∀ᵐ z ∂((passWord k s u).field k).map (fun h => (a h, (upPass k s u h).arc)),
        z.1.path = G z.1 := by
      refine ae_of_ae_map (p := fun x : Stage => x.path = G x) measurable_fst.aemeasurable ?_
      rw [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hg,
        show Prod.fst ∘ (fun h => (a h, (upPass k s u h).arc)) = a from rfl, hmapa]
      exact hG.ae_eq_mk
    have hS : MeasurableSet {z : Stage × Curve |
        (c₀.past.join ((G z.1).map c₀.chart)).Prefix z.2} := by
      have hf : Measurable fun z : Stage × Curve =>
          (c₀.past.join ((G z.1).map c₀.chart), z.2) :=
        (CurveMeas.measurable_join.comp (measurable_const.prodMk
          ((N17_2Chart.continuous_mapCurve hcont).measurable.comp (hGm.comp measurable_fst)))).prodMk
          measurable_snd
      exact hf measurableSet_prefix
    have e2 : ∀ᵐ z ∂((passWord k s u).field k).map (fun h => (a h, (upPass k s u h).arc)),
        (c₀.past.join ((G z.1).map c₀.chart)).Prefix z.2 := by
      refine (ae_map_iff hg hS).2 ?_
      have e3 : ∀ᵐ h ∂(passWord k s u).field k, (a h).path = G (a h) :=
        ae_of_ae_map (p := fun x : Stage => x.path = G x) ham (by rw [hmapa]; exact hG.ae_eq_mk)
      filter_upwards [hae, e3] with h h1 h2
      show (c₀.past.join ((G (a h)).map c₀.chart)).Prefix (upPass k s u h).arc
      rw [← h2]
      exact h1
    filter_upwards [e1, e2] with z h1 h2
    rw [h1]
    exact h2

end IGBlueprint.Lib.N11_4Strokes
