import IGBlueprint.Lib.PrintedP8dZeroLevel
import IGBlueprint.Lib.N1_1Mirror
import IGBlueprint.Lib.N14_1Side
import IGBlueprint.Lib.N21_3Stop
import IGBlueprint.Lib.N22_1GroundedHarmonic
import IGBlueprint.Lib.N25_1FinCut
import IGBlueprint.Lib.N26_1Capacity
import IGBlueprint.Lib.N26_1FinPlate
import IGBlueprint.Lib.N29_7BankRead
import IGBlueprint.Lib.N30_1RayPrefix
import IGBlueprint.Lib.N79_1TwoGraphs
import IGBlueprint.Lib.N10_7Launch

/-!
# IG IV, Theorem 1.7: the levels of the stopped line from `0` glued

The level which carries the stopped line is read from the set of its points: it is the first window of the
exhaustion whose closure holds them, and the next one.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedIV.P8d

open IGBlueprint IGBlueprint.Lib

/-! ### The set of points of a record, and the first level which holds it -/

/-- The points of the recorded front. -/
def pts (w : Curve × ℂ) : Set ℂ := w.1.finiteTrace

/-- The first level whose closure holds the points, plus one. -/
def levelOf (V : Window) (w : Curve × ℂ) : ℕ := sInf {j | pts w ⊆ closure (points (exhauster V j))} + 1

/-- The rest of the domain. -/
def restOf (V : Window) (w : Curve × ℂ) : Window := win (points V \ pts w)

theorem isOpen_rest (V : Window) (w : Curve × ℂ) : IsOpen (points V \ pts w) :=
  V.isOpen.sdiff (Lib.N14_1.isClosed_finiteTrace _)

theorem points_restOf (V : Window) (w : Curve × ℂ) : points (restOf V w) = points V \ pts w :=
  (isOpen_rest V w).interior_eq

theorem measurableSet_pts_subset {C : Set ℂ} (hC : IsClosed C) : MeasurableSet {w : Curve × ℂ | pts w ⊆ C} := by
  have hC' : IsClosed (pt '' C ∪ {pole}) := by
    refine isOpen_compl_iff.1 ?_
    have h : (pt '' C ∪ {pole})ᶜ = (OnePoint.some : ℂ → Sph) '' Cᶜ := by
      ext q
      induction q using OnePoint.rec with
      | infty => simp [pole, pt]
      | coe z => simp [pole, pt]
    rw [h]
    exact OnePoint.isOpenEmbedding_coe.isOpenMap _ hC.isOpen_compl
  have h : {w : Curve × ℂ | pts w ⊆ C} = Prod.fst ⁻¹' {A : Curve | A.trace ⊆ pt '' C ∪ {pole}} := by
    ext w
    constructor
    · intro h q hq
      induction q using OnePoint.rec with
      | infty => exact Or.inr rfl
      | coe z => exact Or.inl ⟨z, h hq, rfl⟩
    · intro h z hz
      rcases h hz with ⟨y, hy, hyz⟩ | h1
      · have : y = z := OnePoint.coe_injective hyz
        exact this ▸ hy
      · exact absurd h1 (OnePoint.coe_ne_infty z)
  rw [h]
  exact measurable_fst (Lib.N79_1Graphs.measurableSet_trace_subset hC')

theorem measurable_levelOf (V : Window) : Measurable (levelOf V) := by
  have hp (j : ℕ) : MeasurableSet {w : Curve × ℂ | pts w ⊆ closure (points (exhauster V j))} :=
    measurableSet_pts_subset isClosed_closure
  refine (measurable_of_countable Nat.succ).comp (measurable_to_countable' fun n => ?_)
  have h : (fun w => sInf {j | pts w ⊆ closure (points (exhauster V j))}) ⁻¹' {n}
      = ({w | pts w ⊆ closure (points (exhauster V n))}
          ∩ ⋂ i, ⋂ (_ : i < n), {w | pts w ⊆ closure (points (exhauster V i))}ᶜ)
        ∪ (if n = 0 then ⋂ i, {w | pts w ⊆ closure (points (exhauster V i))}ᶜ else ∅) := by
    ext w
    set S : Set ℕ := {j | pts w ⊆ closure (points (exhauster V j))} with hS
    have hmem (i : ℕ) : pts w ⊆ closure (points (exhauster V i)) ↔ i ∈ S := Iff.rfl
    simp only [mem_preimage, mem_singleton_iff, mem_union, mem_inter_iff, mem_iInter, mem_compl_iff,
      mem_ofPred_eq, hmem]
    change sInf S = n ↔ _
    by_cases hne : S.Nonempty
    · have h2 : w ∉ (if n = 0 then ⋂ i, {w : Curve × ℂ | pts w ⊆ closure (points (exhauster V i))}ᶜ else ∅) := by
        split_ifs
        · rw [mem_iInter]
          push_neg
          obtain ⟨j, hj⟩ := hne
          exact ⟨j, fun h => h hj⟩
        · exact notMem_empty _
      constructor
      · rintro rfl
        exact Or.inl ⟨Nat.sInf_mem hne, fun i hi => Nat.notMem_of_lt_sInf hi⟩
      · rintro (⟨h1, h3⟩ | h3)
        · exact le_antisymm (Nat.sInf_le h1) (le_of_not_gt fun hlt => h3 _ hlt (Nat.sInf_mem hne))
        · exact absurd h3 h2
    · have hS0 : S = ∅ := not_nonempty_iff_eq_empty.1 hne
      have h0 : sInf S = 0 := by rw [hS0, Nat.sInf_empty]
      rw [h0]
      constructor
      · rintro rfl
        right
        rw [if_pos rfl, mem_iInter]
        intro i hi
        exact hne ⟨i, hi⟩
      · rintro (⟨h1, -⟩ | h3)
        · exact absurd ⟨n, h1⟩ hne
        · split_ifs at h3 with h4
          · exact h4.symm
          · exact absurd h3 (notMem_empty _)
  rw [h]
  refine ((hp n).inter (MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => (hp i).compl)).union ?_
  split_ifs
  · exact MeasurableSet.iInter fun i => (hp i).compl
  · exact MeasurableSet.empty

theorem measurable_restOf (V : Window) : Measurable (restOf V) := by
  have h : restOf V = fun w => win ((points V)ᶜ ∪ pts w)ᶜ := by
    funext w
    unfold restOf
    rw [compl_union, compl_compl, diff_eq]
  rw [h]
  refine Lib.N29_7.Bank.measurable_window_compl fun U hU => ?_
  by_cases hUV : (U ∩ (points V)ᶜ).Nonempty
  · have : {w : Curve × ℂ | (U ∩ ((points V)ᶜ ∪ pts w)).Nonempty} = univ := by
      refine eq_univ_of_forall fun w => ?_
      exact hUV.mono (inter_subset_inter_right _ subset_union_left)
    rw [this]; exact MeasurableSet.univ
  · have hO : IsOpen (pt '' U) := OnePoint.isOpenEmbedding_coe.isOpenMap _ hU
    have : {w : Curve × ℂ | (U ∩ ((points V)ᶜ ∪ pts w)).Nonempty}
        = Prod.fst ⁻¹' {c : Curve | (c.trace ∩ pt '' U).Nonempty} := by
      ext w
      constructor
      · rintro ⟨z, hzU, hz⟩
        rcases hz with hz | hz
        · exact absurd ⟨z, hzU, hz⟩ hUV
        · exact ⟨pt z, hz, z, hzU, rfl⟩
      · rintro ⟨q, hq, z, hzU, rfl⟩
        exact ⟨z, hzU, Or.inr hq⟩
    rw [this]
    exact measurable_fst (t := {c : Curve | (c.trace ∩ pt '' U).Nonempty})
      (by simpa only [not_disjoint_iff_nonempty_inter] using Lib.N10_7.measurableSet_trace_meets hO)

/-! ### The past of the line up to a time -/

theorem translate_zero_id : translate (0 : ℂ) = id := by
  funext q
  induction q using OnePoint.rec with
  | infty => rfl
  | coe z => show OnePoint.some (z + 0) = OnePoint.some z; rw [add_zero]

theorem finiteTrace_prefix {e : PlaneRay} {T : ℝ} (hgeo : e.geometricTo T) :
    (e.prefixTo T).finiteTrace = e.trace T := by
  have h := Lib.N30_1RayPrefix.finiteTrace_prefixTo_map hgeo 0
  rw [translate_zero_id, Lib.N1_1.map_id] at h
  rw [h]
  show insert (0 : ℂ) _ = insert (0 : ℂ) _
  congr 1
  exact image_congr fun t _ => add_zero _

section
variable {p : Seed} {V : Window} {γ : Ray}

theorem pts_past {k : ℕ} (hw : Lib.N25_6Fin.Walks V γ) (hr : ExitReg p (exhauster V k) (γ k))
    {t : ℝ} (ht : t ≤ Ray.endTime V γ k) : pts (pastAt V γ t) = (γ k).trace t := by
  unfold pts
  rw [(past_read hw hr ht).2]
  exact finiteTrace_prefix (hr.geo ht)

/-- The points lie in the closure of a window only before the exit of the next one. -/
theorem lt_endTime (hw : Lib.N25_6Fin.Walks V γ) (hr : ∀ k, ExitReg p (exhauster V k) (γ k))
    {t : ℝ} (ht : Ray.live V γ t) {j : ℕ} (hj : pts (pastAt V γ t) ⊆ closure (points (exhauster V j))) :
    t < Ray.endTime V γ (j + 1) := by
  by_contra hlt
  rw [not_lt] at hlt
  obtain ⟨k0, hk0⟩ := ht
  set k := max k0 (j + 1) with hk
  have htk : t ≤ Ray.endTime V γ k := hk0.trans (hw.past (le_max_left _ _)).1
  have hmem : (γ k).η (Ray.endTime V γ (j + 1)) ∈ pts (pastAt V γ t) := by
    rw [pts_past hw (hr k) htk]
    exact mem_insert_of_mem _ ⟨_, hlt, rfl⟩
  have h1 := hw.nestedCl j (hj hmem)
  rw [← (hw.past (le_max_right k0 (j + 1))).2 (mem_Iic.2 le_rfl)] at h1
  exact (hw.cons (j + 1)).1.1 h1

end

/-! ### The glued splitting -/

section
variable {p : Seed} {V : Window} {m : ℂ → ℝ} {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {γ : Ω → Ray} {h : Ω → Fld V} {τ : Ω → ℝ}

/-- The record of the stopped line. -/
def recordOf (V : Window) (γ : Ω → Ray) (τ : Ω → ℝ) (x : Ω) : Curve × ℂ := pastAt V (γ x) (τ x)

theorem glue (d : LineData p V m P γ h τ) (hh : AEMeasurable h P) :
    AEMeasurable (recordOf V γ τ) P ∧
    (∀ᵐ x ∂P, IsCompact (pts (recordOf V γ τ x)) ∧ IsConnected (pts (recordOf V γ τ x)) ∧
      (pts (recordOf V γ τ x)).Nontrivial ∧ 0 ∈ pts (recordOf V γ τ x) ∧ pts (recordOf V γ τ x) ⊆ points V) ∧
    ∃ M : Curve × ℂ → Fld V, Measurable M ∧
      (∀ᵐ x ∂P, HarmonicDist (M (recordOf V γ τ x)) (points V \ pts (recordOf V γ τ x))) ∧
      GreenGiven P (readSigma P (recordOf V γ τ)) h (fun x => M (recordOf V γ τ x))
        (fun x => points V \ pts (recordOf V γ τ x)) ∧
      ∀ᵐ x ∂P, τ x < Ray.endTime V (γ x) (levelOf V (recordOf V γ τ x)) ∧
        (γ x (levelOf V (recordOf V γ τ x))).grounded p m (τ x) (M (recordOf V γ τ x)) ∧
        pts (recordOf V γ τ x) = (γ x (levelOf V (recordOf V γ τ x))).trace (τ x) := by
  set H := recordOf V γ τ with hH
  have L (n : ℕ) : LevelSplit p V m P γ h τ n := Classical.choice (levelSplit d n)
  have h0V : (0 : ℂ) ∈ points V := d.proper.2.2.1
  have hG : Greenian V := d.proper.1
  have hE := Lib.N25_6Fin.exhausts_spec frozen22 d.good d.proper
  -- what holds at every level
  have hall : ∀ᵐ x ∂P, Lib.N25_6Fin.Walks V (γ x) ∧ Ray.live V (γ x) (τ x) ∧ ∀ n,
      ExitReg p (exhauster V n) (γ x n) ∧
      (L n).time (γ x n) = min (τ x) (Ray.endTime V (γ x) n) ∧
      (L n).recover ((γ x n).prefixTo ((L n).time (γ x n)))
        = ((L n).time (γ x n), (γ x n).noLift ((L n).time (γ x n))) ∧
      (L n).mean (γ x n, h x) = (L n).factor (stateOf (L n).time (γ x n, h x)) ∧
      (γ x n).grounded p m ((L n).time (γ x n)) ((L n).mean (γ x n, h x)) := by
    have h1 : ∀ n, ∀ᵐ x ∂P, ExitReg p (exhauster V n) (γ x n) ∧
        (L n).mean (γ x n, h x) = (L n).factor (stateOf (L n).time (γ x n, h x)) ∧
        (γ x n).grounded p m ((L n).time (γ x n)) ((L n).mean (γ x n, h x)) := by
      intro n
      have h2 := ((L n).reg.and ((L n).mean_eq.and (L n).grounded))
      rw [← (L n).law.2] at h2
      exact ae_of_ae_map (L n).law.1 h2
    filter_upwards [d.walks, d.live, ae_all_iff.2 h1, ae_all_iff.2 fun n => (L n).time_eq,
      ae_all_iff.2 fun n => (L n).recover_eq] with x hw hl h2 h3 h4
    exact ⟨hw, hl, fun n => ⟨(h2 n).1, h3 n, h4 n, (h2 n).2.1, (h2 n).2.2⟩⟩
  -- the state of a level is read from the record
  set R : ℕ → Curve × ℂ → ℝ × PlaneRay := fun n => ExitReg.state (L n).recover with hR
  have hseen : ∀ᵐ x ∂P, ∀ n, ExitReg.seen (stateOf (L n).time (γ x n, h x))
        = pastAt V (γ x) (min (τ x) (Ray.endTime V (γ x) n)) ∧
      R n (pastAt V (γ x) (min (τ x) (Ray.endTime V (γ x) n))) = stateOf (L n).time (γ x n, h x) := by
    filter_upwards [hall] with x ⟨hw, hl, hx⟩ n
    obtain ⟨hr, ht, hrec, -, -⟩ := hx n
    set t := min (τ x) (Ray.endTime V (γ x) n) with htdef
    have htE : t ≤ Ray.endTime V (γ x) n := min_le_right _ _
    have hη : (γ x n).η t = (γ x (n + 1)).η t := (hw.past n.le_succ).2 htE
    have hne : (γ x (n + 1)).η t ≠ 0 := hη ▸ hr.ne t htE
    have hc1 : ContinuousAt (γ x (n + 1)).tipLog t :=
      Lib.N25_6Fin.continuousAt_tipLog (hw.continuous_U _) (hw.continuous_η _)
        (htE.trans_lt (hw.strict n)) (hw.geo _) hne
    have hc : ContinuousWithinAt (γ x n).tipLog (Iic t) t :=
      hc1.continuousWithinAt.congr (fun s hs => hw.tipLog_succ (le_trans hs htE)) (hw.tipLog_succ htE)
    have hpast := (past_read hw hr htE).2
    have hst : stateOf (L n).time (γ x n, h x) = (t, (γ x n).absolute t) := by
      unfold stateOf; rw [ht]
    refine ⟨?_, ?_⟩
    · rw [hst, hr.seen_state htE hc, hpast]
    · rw [hst, hpast]
      refine hr.state_seen htE hc ?_
      rw [ht] at hrec
      exact hrec
  -- the measurable record
  have hHae : AEMeasurable H P := by
    have hex : ∀ x, ∃ n : ℕ, Ray.live V (γ x) (τ x) → τ x ≤ Ray.endTime V (γ x) n := by
      intro x
      by_cases hl : Ray.live V (γ x) (τ x)
      · obtain ⟨n, hn⟩ := hl
        exact ⟨n, fun _ => hn⟩
      · exact ⟨0, fun h => absurd h hl⟩
    have hsa (n : ℕ) : AEMeasurable (fun x => ExitReg.seen (stateOf (L n).time (γ x n, h x))) P := by
      have h1 := (L n).state_aem
      rw [← (L n).law.2] at h1
      exact ExitReg.measurable_seen.comp_aemeasurable (h1.comp_aemeasurable (L n).law.1)
    set F : ℕ → Ω → Curve × ℂ := fun n => (hsa n).mk _ with hF
    have hτm : AEMeasurable τ P := d.stop.1
    have hXm (n : ℕ) : AEMeasurable (fun x => Ray.endTime V (γ x) n) P := by
      have h1 : AEMeasurable (fun x => (L n).time (γ x n)) P :=
        (L n).measurable_time.comp_aemeasurable (L n).law.1.fst
      have h2 := Lib.N22_1Fin.aemeasurable_exitTime (P := P.map fun x => γ x n) (V := exhauster V n)
      have h3 : ∀ᵐ e ∂P.map (fun x => γ x n), e ∈ Lib.N22_1Fin.Good := by
        refine (ae_map_iff (L n).law.1.fst Lib.N22_1Fin.measurableSet_good).2 ?_
        filter_upwards [hall] with x hx
        exact (hx.2.2 n).1.adm.good
      exact (Lib.N22_1Fin.aemeasurable_exitTime h3 (exhauster V n)).comp_aemeasurable (L n).law.1.fst
    set X : ℕ → Ω → ℝ := fun n => (hXm n).mk _ with hX
    set T : Ω → ℝ := hτm.mk _ with hT
    have hTm : Measurable T := hτm.measurable_mk
    set N : Ω → ℕ := fun x => sInf {n | T x ≤ X n x} with hN
    have hNm : Measurable N := by
      have hex' : ∀ x, ∃ n, T x ≤ X n x ∨ ∀ k, ¬ T x ≤ X k x := by
        intro x
        by_cases h1 : ∃ k, T x ≤ X k x
        · obtain ⟨k, hk⟩ := h1
          exact ⟨k, Or.inl hk⟩
        · exact ⟨0, Or.inr fun k hk => h1 ⟨k, hk⟩⟩
      have hfm : Measurable fun x => Nat.find (hex' x) := by
        refine measurable_find hex' fun n => ?_
        have h1 : MeasurableSet {x | T x ≤ X n x} := measurableSet_le hTm (hXm n).measurable_mk
        have h2 : MeasurableSet {x | ∀ k, ¬ T x ≤ X k x} := by
          have : {x | ∀ k, ¬ T x ≤ X k x} = ⋂ k, {x | T x ≤ X k x}ᶜ := by
            ext x; simp [not_le]
          rw [this]
          exact MeasurableSet.iInter fun k => (measurableSet_le hTm (hXm k).measurable_mk).compl
        exact h1.union h2
      have : N = fun x => if ∃ k, T x ≤ X k x then Nat.find (hex' x) else 0 := by
        funext x
        simp only [hN]
        split_ifs with h1
        · have h2 : Nat.find (hex' x) = sInf {n | T x ≤ X n x} := by
            rw [Nat.sInf_def (s := {n | T x ≤ X n x}) h1]
            refine Nat.find_congr' fun {n} => ?_
            exact or_iff_left fun h3 => let ⟨k, hk⟩ := h1; h3 k hk
          exact h2.symm
        · have h2 : {n | T x ≤ X n x} = ∅ := eq_empty_of_forall_notMem fun k hk => h1 ⟨k, hk⟩
          rw [h2, Nat.sInf_empty]
      rw [this]
      refine Measurable.ite ?_ hfm measurable_const
      have h3 : {x | ∃ k, T x ≤ X k x} = ⋃ k, {x | T x ≤ X k x} := by
        ext x; simp
      rw [h3]
      exact MeasurableSet.iUnion fun k => measurableSet_le hTm (hXm k).measurable_mk
    have hFm : Measurable fun x => F (N x) x :=
      measurable_glue F (fun n => (hsa n).measurable_mk) N hNm
    refine ⟨_, hFm, ?_⟩
    filter_upwards [hall, hseen, ae_all_iff.2 fun n => (hsa n).ae_eq_mk, ae_all_iff.2 fun n => (hXm n).ae_eq_mk,
      hτm.ae_eq_mk] with x ⟨hw, hl, hx⟩ hs hFx hXx hTx
    have hNx : N x = sInf {n | τ x ≤ Ray.endTime V (γ x) n} := by
      simp only [hN]
      congr 1
      ext n
      rw [mem_ofPred_eq, mem_ofPred_eq]
      have h1 : T x = τ x := hTx.symm
      have h2 : X n x = Ray.endTime V (γ x) n := (hXx n).symm
      rw [h1, h2]
    have hle : τ x ≤ Ray.endTime V (γ x) (N x) := by
      rw [hNx]; exact Nat.sInf_mem (s := {n | τ x ≤ Ray.endTime V (γ x) n}) hl
    show H x = F (N x) x
    simp only [hF]
    rw [← hFx (N x), (hs (N x)).1, min_eq_left hle]
    rfl
  -- the first level which holds the points
  have hsub : ∀ᵐ x ∂P, ∀ t, Ray.live V (γ x) t → {j | pts (pastAt V (γ x) t) ⊆ closure (points (exhauster V j))}.Nonempty ∧
      IsCompact (pts (pastAt V (γ x) t)) ∧ pts (pastAt V (γ x) t) ⊆ points V := by
    filter_upwards [hall] with x ⟨hw, _, hx⟩ t ⟨k, hk⟩
    have hr := (hx k).1
    have htr : pts (pastAt V (γ x) t) = (γ x k).trace t := pts_past hw hr hk
    have hc : IsCompact (pts (pastAt V (γ x) t)) := by
      rw [htr]; exact Lib.N25_1Fin.isCompact_trace' hr.adm.continuous_η hr.adm.tendsto t
    have hin : pts (pastAt V (γ x) t) ⊆ points V := by
      rw [htr]
      rintro z (rfl | ⟨s, hs, rfl⟩)
      · exact h0V
      · exact hw.inside k s (le_trans hs hk)
    refine ⟨?_, hc, hin⟩
    have hmono : Monotone fun j => points (exhauster V j) := monotone_nat_of_le_succ fun j => hw.nested j
    obtain ⟨j, hj⟩ := hc.elim_directed_cover (fun j => points (exhauster V j))
      (fun j => (exhauster V j).isOpen) (hin.trans_eq hE.2.symm) hmono.directed_le
    exact ⟨j, hj.trans subset_closure⟩
  have hlevel : ∀ᵐ x ∂P, ∀ t, Ray.live V (γ x) t → t < Ray.endTime V (γ x) (levelOf V (pastAt V (γ x) t)) := by
    filter_upwards [hall, hsub] with x ⟨hw, _, hx⟩ hs t ht
    exact lt_endTime hw (fun k => (hx k).1) ht (Nat.sInf_mem (hs t ht).1)
  have hfacts : ∀ᵐ x ∂P, IsCompact (pts (H x)) ∧ IsConnected (pts (H x)) ∧ (pts (H x)).Nontrivial ∧
      0 ∈ pts (H x) ∧ pts (H x) ⊆ points V := by
    filter_upwards [hall, hsub] with x ⟨hw, hl, hx⟩ hs
    obtain ⟨-, hc, hin⟩ := hs (τ x) hl
    obtain ⟨k, hk⟩ := hl
    have hr := (hx k).1
    have htr : pts (H x) = (γ x k).trace (τ x) := pts_past hw hr hk
    have h0 : (0 : ℂ) ∈ pts (H x) := by rw [htr]; exact mem_insert _ _
    have htip : (γ x k).η (τ x) ∈ pts (H x) := by
      rw [htr]; exact mem_insert_of_mem _ ⟨τ x, mem_Iic.2 le_rfl, rfl⟩
    refine ⟨hc, ?_, ⟨0, h0, _, htip, (hr.ne _ hk).symm⟩, h0, hin⟩
    rw [htr]
    have hpre : IsPreconnected ((γ x k).η '' Iic (τ x)) :=
      isPreconnected_Iic.image _ hr.adm.continuous_η.continuousOn
    refine ⟨⟨0, mem_insert _ _⟩, hpre.subset_closure (subset_insert _ _) (insert_subset ?_ subset_closure)⟩
    refine mem_closure_of_tendsto hr.adm.tendsto ?_
    filter_upwards [Iic_mem_atBot (τ x)] with s hs
    exact ⟨s, hs, rfl⟩
  -- the glued mean
  set N : Curve × ℂ → ℕ := levelOf V with hN
  set M : Curve × ℂ → Fld V := fun w => (L (N w)).factor (R (N w) w) with hM
  have hMm : Measurable M :=
    measurable_glue (fun n w => (L n).factor (R n w))
      (fun n => (L n).measurable_factor.comp (ExitReg.measurable_state (L n).measurable_recover))
      N (measurable_levelOf V)
  -- at the level of the record
  have hat : ∀ᵐ x ∂P, τ x < Ray.endTime V (γ x) (N (H x)) ∧
      M (H x) = (L (N (H x))).mean (γ x (N (H x)), h x) ∧
      (γ x (N (H x))).grounded p m (τ x) (M (H x)) ∧ pts (H x) = (γ x (N (H x))).trace (τ x) := by
    filter_upwards [hall, hlevel, hseen] with x ⟨hw, hl, hx⟩ hlv hs
    have hlt : τ x < Ray.endTime V (γ x) (N (H x)) := hlv (τ x) hl
    obtain ⟨hr, ht, -, hme, hgr⟩ := hx (N (H x))
    have htime : (L (N (H x))).time (γ x (N (H x))) = τ x := by rw [ht, min_eq_left hlt.le]
    have hRx : R (N (H x)) (H x) = stateOf (L (N (H x))).time (γ x (N (H x)), h x) := by
      have h1 := (hs (N (H x))).2
      rw [min_eq_left hlt.le] at h1
      exact h1
    have hMx : M (H x) = (L (N (H x))).mean (γ x (N (H x)), h x) := by
      simp only [hM]
      rw [hRx, hme]
    rw [htime] at hgr
    exact ⟨hlt, hMx, hMx ▸ hgr, pts_past hw hr hlt.le⟩
  refine ⟨hHae, hfacts, M, hMm, ?_, ⟨?_, ?_, ?_⟩, hat.mono fun x h => ⟨h.1, h.2.2.1, h.2.2.2⟩⟩
  · filter_upwards [hat, hfacts, hall] with x ⟨hlt, _, hgr, htr⟩ hf ⟨_, _, hx⟩
    have hr := (hx (N (H x))).1
    have hKc : IsCompact ((γ x (N (H x))).trace (τ x)) := htr ▸ hf.1
    have hKU : (γ x (N (H x))).trace (τ x) ⊆ points V := htr ▸ hf.2.2.2.2
    have hD : points (restOf V (H x)) = points V \ (γ x (N (H x))).trace (τ x) := by
      rw [points_restOf, htr]
    have hDU : restOf V (H x) ≤ V := fun z hz => by
      have h1 : z ∈ points (restOf V (H x)) := hz
      rw [points_restOf] at h1
      exact h1.1
    obtain ⟨g, hg, hrep⟩ := Lib.N22_1.grounded_represents_harmonic p (τ x) hG.2 hDU hD d.proper.2.2.2.2 hKc hKU hgr
    rw [points_restOf] at hg hrep
    exact ⟨g, hg, hrep⟩
  · exact (hMm.comp_aemeasurable hHae)
  · intro B hB
    have h1 : AEMeasurable (fun x => M (H x)) P := hMm.comp_aemeasurable hHae
    have h2 : @MeasurableSet Ω (observed H) ((fun x => M (H x)) ⁻¹' B) :=
      MeasurableSpace.measurableSet_comap.2 ⟨M ⁻¹' B, hMm hB, rfl⟩
    -- a measurable version of the event
    obtain ⟨H', hH'm, hH'⟩ := hHae
    refine ⟨H' ⁻¹' (M ⁻¹' B), MeasurableSpace.measurableSet_generateFrom ⟨hH'm (hMm hB), ?_⟩, ?_⟩
    · refine ⟨H ⁻¹' (M ⁻¹' B), MeasurableSpace.measurableSet_comap.2 ⟨_, hMm hB, rfl⟩, ?_⟩
      filter_upwards [hH'] with x hx
      change M (H' x) ∈ B ↔ M (H x) ∈ B
      rw [hx]
    · filter_upwards [hH'] with x hx
      change M (H x) ∈ B ↔ M (H' x) ∈ B
      rw [hx]
  · intro φ
    have hHae' := hHae
    obtain ⟨H', hH'm, hH'⟩ := hHae'
    have hGle : (readSigma P H) ≤ mΩ := MeasurableSpace.generateFrom_le fun A hA => hA.1
    have hcisc : Continuous cis := by unfold cis; fun_prop
    set F : Ω → ℂ := fun x => cis (h x φ) with hFdef
    set f : Curve × ℂ → ℂ := fun w => charGaussian (M w φ) (greenCov (points V \ pts w) φ φ) with hf
    have hfm : Measurable f := by
      have h1 : Measurable fun w => M w φ := (LQGMetric.measurable_distOn_apply φ).comp hMm
      have h2 : Measurable fun w : Curve × ℂ => greenCov (points V \ pts w) φ φ :=
        (Lib.N26_1.measurable_greenCov_self_curve hG φ).comp measurable_fst
      simp only [hf]
      unfold charGaussian
      exact Complex.measurable_exp.comp (((Complex.measurable_ofReal.comp h1).const_mul _).sub
        ((Complex.measurable_ofReal.comp h2).div_const _))
    have hFint : Integrable F P :=
      (integrable_const (1 : ℝ)).mono'
        (hcisc.measurable.comp_aemeasurable
          ((LQGMetric.measurable_distOn_apply φ).comp_aemeasurable hh)).aestronglyMeasurable
        (ae_of_all _ fun _ => (norm_cis _).le)
    have hG' : @Measurable Ω (Curve × ℂ) (readSigma P H) _ H' := fun C hC => by
      refine MeasurableSpace.measurableSet_generateFrom ⟨hH'm hC, H ⁻¹' C,
        MeasurableSpace.measurableSet_comap.2 ⟨C, hC, rfl⟩, ?_⟩
      filter_upwards [hH'] with x hx
      change H' x ∈ C ↔ H x ∈ C
      rw [hx]
    have hfae : (fun x => f (H x)) =ᵐ[P] fun x => f (H' x) := hH'.mono fun x hx => congrArg f hx
    have hfint : Integrable (fun x => f (H x)) P := by
      refine (integrable_const (1 : ℝ)).mono' (hfm.comp_aemeasurable hHae).aestronglyMeasurable
        (ae_of_all _ fun x => ?_)
      simp only [hf]
      unfold charGaussian
      rw [Complex.norm_exp]
      refine Real.exp_le_one_iff.2 ?_
      have h0 : 0 ≤ greenCov (points V \ pts (H x)) φ φ := by
        have h1 := Lib.N26_1Fin.greenCov_nonneg (A := restOf V (H x)) hG.2 (fun z hz => by
          have h2 : z ∈ points (restOf V (H x)) := hz
          rw [points_restOf] at h2
          exact h2.1) φ
        rwa [points_restOf] at h1
      simp only [Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.ofReal_re, Complex.I_im,
        Complex.ofReal_im, Complex.div_ofNat_re]
      linarith
    have key : (fun x => f (H' x)) =ᵐ[P] condExp (readSigma P H) P F := by
      refine ae_eq_condExp_of_forall_setIntegral_eq hGle hFint (fun s _ _ => (hfint.congr hfae).integrableOn)
        (fun s hs _ => ?_) ?_
      swap
      · have hsm' : StronglyMeasurable[(readSigma P H)] (fun x => f (H' x)) :=
          hfm.stronglyMeasurable.comp_measurable hG'
        exact hsm'.aestronglyMeasurable
      -- the event is an event of the record
      have hsK : Known P (observed H) s := Lib.N21_3.known_of_readSigma P H hs
      obtain ⟨B0, hB0, hsB⟩ := hsK
      obtain ⟨B, hB, rfl⟩ := MeasurableSpace.measurableSet_comap.1 hB0
      have hsm : MeasurableSet s := hGle _ hs
      -- split by the level of the record
      set E : ℕ → Set Ω := fun n => {x | H' x ∈ B ∧ N (H' x) = n} with hEdef
      have hEm (n : ℕ) : MeasurableSet (E n) :=
        (hH'm hB).inter (hH'm (measurable_levelOf V (measurableSet_singleton n)))
      have hEu : s =ᵐ[P] ⋃ n, E n := by
        refine eventuallyEq_set.2 ?_
        filter_upwards [hsB, hH'] with x h1 h2
        rw [h1, mem_iUnion, mem_preimage, h2]
        simp [hEdef]
      have hEd : Pairwise (Function.onFun Disjoint E) := by
        intro i j hij
        exact disjoint_left.2 fun x hi hj => hij (hi.2.symm.trans hj.2)
      have hlevelEq : ∀ n, ∫ x in E n, f (H' x) ∂P = ∫ x in E n, F x ∂P := by
        intro n
        set J := exitJoint p m (exhauster V n) V with hJ
        have hlaw : HasLawOn P (fun x => (γ x n, h x)) J := (L n).law
        obtain ⟨S', hS'm, hS'⟩ := (L n).state_aem
        set D : Set (ExitPair V) := {y | ExitReg.seen (S' y) ∈ B ∧ N (ExitReg.seen (S' y)) = n} with hD
        have hDm : MeasurableSet D :=
          ((ExitReg.measurable_seen.comp hS'm) hB).inter
            ((ExitReg.measurable_seen.comp hS'm) (measurable_levelOf V (measurableSet_singleton n)))
        have hDG : @MeasurableSet _ (readSigma J (stateOf (L n).time)) D := by
          refine MeasurableSpace.measurableSet_generateFrom ⟨hDm, ?_⟩
          refine ⟨stateOf (L n).time ⁻¹' {s | ExitReg.seen s ∈ B ∧ N (ExitReg.seen s) = n},
            MeasurableSpace.measurableSet_comap.2 ⟨_, (ExitReg.measurable_seen hB).inter
              (ExitReg.measurable_seen (measurable_levelOf V (measurableSet_singleton n))), rfl⟩, ?_⟩
          filter_upwards [hS'] with y hy
          change (ExitReg.seen (S' y) ∈ B ∧ _) ↔ (ExitReg.seen (stateOf (L n).time y) ∈ B ∧ _)
          rw [hy]
        have hJp : IsProbabilityMeasure J := by
          rw [← hlaw.2]; exact (Measure.isProbabilityMeasure_map_iff hlaw.1).2 inferInstance
        have hJle : readSigma J (stateOf (L n).time) ≤ (inferInstance : MeasurableSpace (ExitPair V)) :=
          MeasurableSpace.generateFrom_le fun A hA => hA.1
        have hSP : ∀ᵐ x ∂P, stateOf (L n).time (γ x n, h x) = S' (γ x n, h x) := by
          have h1 : stateOf (L n).time =ᵐ[J] S' := hS'
          rw [← hlaw.2] at h1
          exact ae_of_ae_map hlaw.1 h1
        -- the level event of the line is the event of the exit ray
        have hED : E n =ᵐ[P] (fun x => (γ x n, h x)) ⁻¹' D := by
          refine eventuallyEq_set.2 ?_
          filter_upwards [hH', hat, hseen, hSP, hlevel, hall] with x h1 h2 h3 h4 h5 ⟨hw, hl, hx⟩
          have hsn := (h3 n).1
          rw [h4] at hsn
          change (H' x ∈ B ∧ N (H' x) = n) ↔ (ExitReg.seen (S' (γ x n, h x)) ∈ B ∧ N (ExitReg.seen (S' (γ x n, h x))) = n)
          rw [hsn, ← h1]
          constructor
          · rintro ⟨hB', hn⟩
            have hlt : τ x < Ray.endTime V (γ x) n := hn ▸ h2.1
            rw [min_eq_left hlt.le]
            exact ⟨hB', hn⟩
          · rintro ⟨hB', hn⟩
            have hlive : Ray.live V (γ x) (min (τ x) (Ray.endTime V (γ x) n)) := ⟨n, min_le_right _ _⟩
            have hlt := h5 _ hlive
            change _ < Ray.endTime V (γ x) (N _) at hlt
            rw [hn] at hlt
            have hτlt : τ x < Ray.endTime V (γ x) n := by
              rcases min_lt_iff.1 hlt with h6 | h6
              · exact h6
              · exact absurd h6 (lt_irrefl _)
            rw [min_eq_left hτlt.le] at hB' hn
            exact ⟨hB', hn⟩
        -- on that event the two functions agree
        have hfg : ∀ᵐ x ∂P, x ∈ E n →
            f (H x) = charGaussian ((L n).mean (γ x n, h x) φ)
              (greenCov (points V \ (γ x n).trace ((L n).time (γ x n))) φ φ) := by
          filter_upwards [hH', hat, hall] with x h1 h2 ⟨hw, hl, hx⟩ hxE
          have hn : N (H x) = n := by rw [h1]; exact hxE.2
          obtain ⟨hlt, hMx, _, htr⟩ := h2
          rw [hn] at hlt hMx htr
          have htime : (L n).time (γ x n) = τ x := by
            rw [(hx n).2.1, min_eq_left hlt.le]
          simp only [hf]
          rw [hMx, htr, htime]
        have hmapint (g : ExitPair V → ℂ) (hg : AEStronglyMeasurable g J) :
            ∫ x in (fun x => (γ x n, h x)) ⁻¹' D, g (γ x n, h x) ∂P = ∫ y in D, g y ∂J := by
          rw [← hlaw.2] at hg ⊢
          exact (setIntegral_map hDm hg hlaw.1).symm
        set c := condExp (readSigma J (stateOf (L n).time)) J (fun y => cis (y.2 φ)) with hc
        have hcg : c =ᵐ[J] fun y => charGaussian ((L n).mean y φ)
            (greenCov (points V \ y.1.trace ((L n).time y.1)) φ φ) := (L n).green.2.2 φ
        have hFJ : Integrable (fun y : ExitPair V => cis (y.2 φ)) J :=
          (integrable_const (1 : ℝ)).mono'
            (hcisc.measurable.comp ((LQGMetric.measurable_distOn_apply φ).comp measurable_snd)).aestronglyMeasurable
            (ae_of_all _ fun _ => (norm_cis _).le)
        have hcm : AEStronglyMeasurable c J := integrable_condExp.aestronglyMeasurable
        have hcP : ∀ᵐ x ∂P, c (γ x n, h x) = charGaussian ((L n).mean (γ x n, h x) φ)
            (greenCov (points V \ (γ x n).trace ((L n).time (γ x n))) φ φ) := by
          have h1 := hcg
          rw [← hlaw.2] at h1
          exact ae_of_ae_map hlaw.1 h1
        have hfc : ∀ᵐ x ∂P, x ∈ E n → f (H' x) = c (γ x n, h x) := by
          filter_upwards [hfg, hcP, hfae] with x h1 h2 h3 hxE
          rw [← h3, h1 hxE, h2]
        calc ∫ x in E n, f (H' x) ∂P = ∫ x in E n, c (γ x n, h x) ∂P :=
              setIntegral_congr_ae (hEm n) hfc
          _ = ∫ x in (fun x => (γ x n, h x)) ⁻¹' D, c (γ x n, h x) ∂P := setIntegral_congr_set hED
          _ = ∫ y in D, c y ∂J := hmapint c hcm
          _ = ∫ y in D, cis (y.2 φ) ∂J := setIntegral_condExp hJle hFJ hDG
          _ = ∫ x in (fun x => (γ x n, h x)) ⁻¹' D, F x ∂P := (hmapint _ hFJ.aestronglyMeasurable).symm
          _ = ∫ x in E n, F x ∂P := (setIntegral_congr_set hED).symm
      rw [setIntegral_congr_set hEu, setIntegral_congr_set hEu,
        integral_iUnion hEm hEd (hfint.congr hfae).integrableOn, integral_iUnion hEm hEd hFint.integrableOn]
      exact tsum_congr hlevelEq
    refine key.symm.trans (hfae.symm.trans ?_)
    exact EventuallyEq.rfl

end

end IGBlueprint.PrintedIV.P8d
