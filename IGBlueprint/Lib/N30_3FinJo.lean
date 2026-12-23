import IGBlueprint.Lib.N30_3FinDefs
import IGBlueprint.Lib.N30_2FinG
import IGBlueprint.Lib.N25_1FinRec

/-!
# Node 30.3: contact in the limit is read from the records (`JoinedKnown`)

The pieces with a given label, over all requests of all records, have the same closure as the set read
from the entries of the records with this label (`entry_closure`). Two closed sets meet inside the open
set `U` if and only if for some rational closed disc `B ⊆ U` and every `k` some rational disc of radius
`1/(k+1)` which meets `B` meets both sets (`contact_iff`); to meet an open set is a countable condition
on the records. Labels and activity of the requests of `r` are read from the first entries of the
record of `r' 0`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Classical

namespace IGBlueprint.Lib.N30_3FinJo

open IGBlueprint IGBlueprint.Lib.N30_3Fin IGBlueprint.Lib.N30_2Cpl IGBlueprint.Lib.N30_2Meas IGBlueprint.Lib.N30_2Rec

/-! ### Contact of two closures inside an open set -/

/-- The rational point with the coordinates `c`. -/
def rp (c : ℚ × ℚ) : ℂ := ⟨(c.1 : ℝ), (c.2 : ℝ)⟩

theorem exists_rp (x : ℂ) {ε : ℝ} (hε : 0 < ε) : ∃ c, dist x (rp c) < ε := by
  obtain ⟨a, ha⟩ := exists_rat_near x.re (half_pos hε)
  obtain ⟨b, hb⟩ := exists_rat_near x.im (half_pos hε)
  refine ⟨(a, b), ?_⟩
  rw [dist_eq_norm]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
  simp only [rp, Complex.sub_re, Complex.sub_im]
  linarith

/-- `B` is a rational closed disc. -/
def rd (q : (ℚ × ℚ) × ℚ) : Set ℂ := closedBall (rp q.1) (q.2 : ℝ)

theorem exists_rd {U : Set ℂ} (hU : IsOpen U) {x : ℂ} (hx : x ∈ U) : ∃ q, x ∈ rd q ∧ rd q ⊆ U := by
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hU x hx
  obtain ⟨t, ht0, ht⟩ := exists_rat_btwn (half_pos hε)
  have ht0' : (0 : ℝ) < t := ht0
  obtain ⟨c, hc⟩ := exists_rp x ht0'
  refine ⟨(c, t), hc.le, fun y hy => hεU ?_⟩
  have hy' : dist y (rp c) ≤ t := hy
  calc dist y x ≤ dist y (rp c) + dist x (rp c) := dist_triangle_right _ _ _
    _ < ε := by linarith

/-- **Contact by rational discs.** -/
theorem contact_iff {U : Set ℂ} (hU : IsOpen U) (A B : Set ℂ) :
    ((U ∩ closure A) ∩ closure B).Nonempty ↔ ∃ q : (ℚ × ℚ) × ℚ, rd q ⊆ U ∧ ∀ k : ℕ, ∃ c : ℚ × ℚ,
      (ball (rp c) (1 / ((k : ℝ) + 1)) ∩ rd q).Nonempty ∧
      (ball (rp c) (1 / ((k : ℝ) + 1)) ∩ A).Nonempty ∧ (ball (rp c) (1 / ((k : ℝ) + 1)) ∩ B).Nonempty := by
  constructor
  · rintro ⟨x, ⟨hxU, hxA⟩, hxB⟩
    obtain ⟨q, hxq, hq⟩ := exists_rd hU hxU
    refine ⟨q, hq, fun k => ?_⟩
    obtain ⟨c, hc⟩ := exists_rp x (Nat.one_div_pos_of_nat (α := ℝ) (n := k))
    exact ⟨c, ⟨x, hc, hxq⟩, mem_closure_iff.1 hxA _ isOpen_ball hc, mem_closure_iff.1 hxB _ isOpen_ball hc⟩
  · rintro ⟨q, hq, h⟩
    choose c h₁ h₂ h₃ using h
    choose y hy using h₁
    choose a ha using h₂
    choose b hb using h₃
    obtain ⟨x, hx, φ, hφ, hlim⟩ := (isCompact_closedBall (rp q.1) (q.2 : ℝ)).tendsto_subseq fun k => (hy k).2
    have hr : Tendsto (fun k : ℕ => 2 * (1 / ((k : ℝ) + 1))) atTop (𝓝 0) := by
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2 : ℝ)
    have key : ∀ {S : Set ℂ} {w : ℕ → ℂ},
        (∀ k, w k ∈ ball (rp (c k)) (1 / ((k : ℝ) + 1)) ∩ S) → x ∈ closure S := by
      intro S w hw
      refine mem_closure_of_tendsto (f := fun k => w (φ k)) (b := atTop) ?_ (Eventually.of_forall fun k => (hw _).2)
      refine tendsto_of_tendsto_of_dist hlim ?_
      refine squeeze_zero (fun _ => dist_nonneg) (fun k => ?_) (hr.comp hφ.tendsto_atTop)
      have h1 := mem_ball.1 (hy (φ k)).1
      have h2 := mem_ball.1 (hw (φ k)).1
      calc dist (y (φ k)) (w (φ k)) ≤ dist (y (φ k)) (rp (c (φ k))) + dist (w (φ k)) (rp (c (φ k))) :=
            dist_triangle_right _ _ _
        _ ≤ _ := by simp only [Function.comp_apply]; linarith
    exact ⟨x, ⟨hq hx, key ha⟩, key hb⟩

/-! ### Reading from the records -/

variable {n m : ℕ}

abbrev Entry (n : ℕ) := Fin n × RayCut × Bool × Ray

/-- The entry is active and has the label `a`. -/
def Act (a : Fin n) (e : Entry n) : Prop := e.1 = a ∧ e.2.1 ≠ RayCut.seed

theorem measurableSet_act (a : Fin n) : MeasurableSet {e : Entry n | Act a e} := by
  have h1 : MeasurableSet {e : Entry n | e.1 = a} := measurable_fst (measurableSet_singleton a)
  have h2 : MeasurableSet {e : Entry n | e.2.1 = RayCut.seed} :=
    (measurable_fst.comp measurable_snd) measurableSet_seed
  exact h1.inter h2.compl

/-- All that is seen from the seed `a`, read from the records. -/
def lab (z : Fin n → ℂ) (a : Fin n) (w : ℕ → Reports n) : Set ℂ :=
  ⋃ t, ⋃ e ∈ w t, ⋃ (_ : Act a e), seenR z e

theorem measurableSet_getElem (l : ℕ) {B : Set (Entry n)} (hB : MeasurableSet B) :
    MeasurableSet {rep : Reports n | ∃ e, rep[l]? = some e ∧ e ∈ B} := by
  have h : {rep : Reports n | ∃ e, rep[l]? = some e ∧ e ∈ B} =
      (fun rep : Reports n => rep[l]?) ⁻¹' (some '' B) := by
    ext rep
    simp only [mem_ofPred_eq, mem_preimage, mem_image]
    exact ⟨fun ⟨e, h, he⟩ => ⟨e, he, h.symm⟩, fun ⟨e, he, h⟩ => ⟨e, h.symm, he⟩⟩
  rw [h]
  exact (measurable_getElem?' l) (MeasurableSpace.measurableSet_generateFrom
    (mem_insert_of_mem _ ⟨_, hB, rfl⟩))

theorem measurable_at (t : ℕ) : Measurable fun w : ℕ → Reports n => w t := measurable_pi_apply t

theorem measurableSet_lab (z : Fin n → ℂ) (a : Fin n) {O : Set ℂ} (hO : MeasurableSet O) :
    MeasurableSet {w : ℕ → Reports n | (O ∩ lab z a w).Nonempty} := by
  have h : {w : ℕ → Reports n | (O ∩ lab z a w).Nonempty} = ⋃ t : ℕ, ⋃ l : ℕ, (fun w => w t) ⁻¹'
      {rep : Reports n | ∃ e, rep[l]? = some e ∧ e ∈ {e | Act a e} ∩ {e | Meets z O e}} := by
    ext w
    simp only [mem_ofPred_eq, mem_iUnion, mem_preimage, mem_inter_iff]
    constructor
    · rintro ⟨y, hyO, hy⟩
      simp only [lab, mem_iUnion] at hy
      obtain ⟨t, e, he, hact, hye⟩ := hy
      obtain ⟨l, hl, rfl⟩ := List.getElem_of_mem he
      exact ⟨t, l, _, List.getElem?_eq_getElem hl, hact, (meets_iff z O _).1 ⟨y, hyO, hye⟩⟩
    · rintro ⟨t, l, e, he, hact, hm⟩
      obtain ⟨y, hyO, hy⟩ := (meets_iff z O e).2 hm
      refine ⟨y, hyO, ?_⟩
      simp only [lab, mem_iUnion]
      exact ⟨t, e, List.mem_of_getElem? he, hact, hy⟩
  rw [h]
  exact .iUnion fun t => .iUnion fun l => (measurable_at t)
    (measurableSet_getElem l ((measurableSet_act a).inter (measurableSet_meets z hO)))

/-- The records show contact of what is seen from the seeds `a` and `b`. -/
def Touch (U : Set ℂ) (z : Fin n → ℂ) (a b : Fin n) : Set (ℕ → Reports n) :=
  {w | ((U ∩ closure (lab z a w)) ∩ closure (lab z b w)).Nonempty}

theorem measurableSet_touch {U : Set ℂ} (hU : IsOpen U) (z : Fin n → ℂ) (a b : Fin n) :
    MeasurableSet (Touch U z a b) := by
  have h : Touch U z a b = ⋃ q : (ℚ × ℚ) × ℚ, ⋃ (_ : rd q ⊆ U), ⋂ k : ℕ, ⋃ c : ℚ × ℚ,
      ⋃ (_ : (ball (rp c) (1 / ((k : ℝ) + 1)) ∩ rd q).Nonempty),
        {w | (ball (rp c) (1 / ((k : ℝ) + 1)) ∩ lab z a w).Nonempty} ∩
          {w | (ball (rp c) (1 / ((k : ℝ) + 1)) ∩ lab z b w).Nonempty} := by
    ext w
    simp only [Touch, mem_ofPred_eq, contact_iff hU, mem_iUnion, mem_iInter, mem_inter_iff, exists_prop]
  rw [h]
  exact .iUnion fun q => .iUnion fun _ => .iInter fun k => .iUnion fun c => .iUnion fun _ =>
    (measurableSet_lab z a isOpen_ball.measurableSet).inter (measurableSet_lab z b isOpen_ball.measurableSet)

/-- The entry of a request in a record. -/
theorem record_getElem? {U : Window} {z : Fin n → ℂ} {γ : Fin n → Ray} (s : Schedule n m) (l : Fin m) :
    ∃ (b : Bool) (v : Ray), (Schedule.record U z γ s .geometric)[(l : ℕ)]? =
      some ((s l).label, (s l).atCut, b, v) := by
  have key : ∀ F : Request n → Entry n, ((List.ofFn s).map F)[(l : ℕ)]? = some (F (s l)) := by
    intro F
    rw [List.getElem?_map, List.getElem?_eq_getElem (by simp : (l : ℕ) < (List.ofFn s).length)]
    simp
  exact ⟨_, _, key _⟩

/-- **The records have the closure of the pieces with this label.** -/
theorem closure_lab {U : Window} {z : Fin n → ℂ} {γ : Fin n → Ray} {N : ℕ → ℕ}
    (s : ∀ t, Schedule n (N t)) (hfull : ∀ t, Schedule.noFull (s t))
    (hval : ∀ t i, (s t i).atCut.valid (around U (z (s t i).label)) (γ (s t i).label))
    (hN : ∀ l, N30_2Cpl.Nest (around U (z l)) (γ l)) (a : Fin n) :
    closure (lab z a fun t => Schedule.record U z γ (s t) .geometric) =
      closure (⋃ t, ⋃ l, ⋃ (_ : (s t l).label = a ∧ (s t l).atCut ≠ .seed), (s t l).seen U z γ) := by
  apply subset_antisymm
  · refine closure_minimal ?_ isClosed_closure
    intro y hy
    simp only [lab, mem_iUnion] at hy
    obtain ⟨t, e, he, hact, hye⟩ := hy
    simp only [Schedule.record, Request.report, List.mem_map, List.mem_ofFn] at he
    obtain ⟨_, ⟨l, rfl⟩, rfl⟩ := he
    refine closure_mono ?_ ((entry_closure (s t l) _ _ (hfull t l) (hval t l) (hN _)).1 hye)
    exact fun v hv => mem_iUnion.2 ⟨t, mem_iUnion.2 ⟨l, mem_iUnion.2 ⟨hact, hv⟩⟩⟩
  · refine closure_minimal ?_ isClosed_closure
    intro y hy
    simp only [mem_iUnion] at hy
    obtain ⟨t, l, hact, hye⟩ := hy
    refine closure_mono ?_ ((entry_closure (s t l) (if (s t l).shows .geometric then
      Request.origin U z γ (List.ofFn (s t)) else (s t l).index U z γ) ((s t l).shows .geometric)
      (hfull t l) (hval t l) (hN _)).2 hye)
    intro v hv
    simp only [lab, mem_iUnion]
    refine ⟨t, _, ?_, ?_, hv⟩
    · simp only [Schedule.record, Request.report]
      exact List.mem_map.2 ⟨s t l, List.mem_ofFn.2 ⟨l, rfl⟩, rfl⟩
    · exact hact

/-- The condition on the records. -/
def Known2 (U : Set ℂ) (z : Fin n → ℂ) (i j : ℕ) : Set (ℕ → Reports n) :=
  ⋃ a : Fin n, ⋃ b : Fin n, ((fun w => w 0) ⁻¹' {rep | ∃ e, rep[i]? = some e ∧ e ∈ {e | Act a e}}) ∩
    ((fun w => w 0) ⁻¹' {rep | ∃ e, rep[j]? = some e ∧ e ∈ {e | Act b e}}) ∩ Touch U z a b

theorem measurableSet_known2 {U : Set ℂ} (hU : IsOpen U) (z : Fin n → ℂ) (i j : ℕ) :
    MeasurableSet (Known2 U z i j) :=
  .iUnion fun a => .iUnion fun b => (((measurable_at 0) (measurableSet_getElem i (measurableSet_act a))).inter
    ((measurable_at 0) (measurableSet_getElem j (measurableSet_act b)))).inter (measurableSet_touch hU z a b)

theorem joined_known : JoinedKnown := by
  intro n m Ω _ d P r N r' hs hr' hpre i j
  refine ⟨Known2 (points d.b.U) d.z i j, measurableSet_known2 d.b.U.isOpen d.z i j, ?_⟩
  have hval : ∀ᵐ x ∂P, ∀ t l, ((r' t).s x l).atCut.valid (around d.b.U (d.z ((r' t).s x l).label))
      ((r' t).γ x ((r' t).s x l).label) :=
    ae_all_iff.2 fun t => ae_all_iff.2 fun l => ((hr' t).2.2.1.2 l).1
  have hfull : ∀ᵐ x ∂P, ∀ t, Schedule.noFull ((r' t).s x) := ae_all_iff.2 fun t => (hr' t).2.2.2
  filter_upwards [hval, hfull, (N30_2FinG.ae_rays hs).2, hpre] with x hv hf hrg hp
  have hγ : ∀ t, (r' t).γ = r.γ := fun t => (hr' t).2.1
  simp only [hγ] at hv
  -- the first record shows the requests of `r`
  have hent : ∀ (l : Fin m) (a : Fin n), (∃ e, ((r' 0).Z x)[(l : ℕ)]? = some e ∧ e ∈ {e : Entry n | Act a e}) ↔
      (r.s x l).label = a ∧ r.active x l := by
    intro l a
    have hlen : m ≤ N 0 := by simpa using hp.length_le
    have hsl : (r' 0).s x ⟨l, l.2.trans_le hlen⟩ = r.s x l := by
      have h1 := hp.getElem (i := l) (by simp)
      simpa using h1.symm
    obtain ⟨b, v, h⟩ := record_getElem? (U := d.b.U) (z := d.z) (γ := (r' 0).γ x) ((r' 0).s x)
      ⟨l, l.2.trans_le hlen⟩
    rw [hsl] at h
    have h' : ((r' 0).Z x)[(l : ℕ)]? = some ((r.s x l).label, (r.s x l).atCut, b, v) := h
    rw [h']
    constructor
    · rintro ⟨e, he, hact⟩
      rw [Option.some.injEq] at he
      subst he
      exact hact
    · exact fun hact => ⟨_, rfl, hact⟩
  have hcl : ∀ l : Fin m, r.active x l →
      closure (lab d.z (r.s x l).label fun t => (r' t).Z x) = closure (⋃ t, plt r (r' t) x l) := by
    intro l hl
    have h := closure_lab (U := d.b.U) (z := d.z) (γ := r.γ x) (fun t => (r' t).s x) hf hv
      (fun l => (hrg l).nest) (r.s x l).label
    have e1 : (fun t => (r' t).Z x) = fun t => Schedule.record d.b.U d.z (r.γ x) ((r' t).s x) .geometric := by
      funext t
      show Schedule.record d.b.U d.z ((r' t).γ x) _ _ = _
      rw [hγ t]
    rw [e1, h]
    congr 1
    refine iUnion_congr fun t => ?_
    unfold plt
    rw [ite_eq_left hl]
    refine iUnion_congr fun q => ?_
    ext y
    simp only [mem_iUnion, SurveyRun.pieces, SurveyRun.active, exists_prop, hγ t]
    by_cases hq : ((r' t).s x q).atCut = .seed
    · simp [hq]
    · simp [hq]
  simp only [Known2, mem_iUnion, mem_inter_iff, mem_preimage, mem_ofPred_eq (p := fun rep : Reports n => _)]
  constructor
  · rintro ⟨a, b, ⟨ha, hb⟩, ht⟩
    obtain ⟨rfl, hi⟩ := (hent i a).1 ha
    obtain ⟨rfl, hj⟩ := (hent j b).1 hb
    refine ⟨hi, hj, ?_⟩
    rw [← hcl i hi, ← hcl j hj]
    exact ht
  · rintro ⟨hi, hj, ht⟩
    refine ⟨_, _, ⟨(hent i _).2 ⟨rfl, hi⟩, (hent j _).2 ⟨rfl, hj⟩⟩, ?_⟩
    rw [← hcl i hi, ← hcl j hj] at ht
    exact ht

end IGBlueprint.Lib.N30_3FinJo
