import IGBlueprint.Lib.N7_3FinRec
import IGBlueprint.Lib.N7_3FinRuns

/-!
# Node 7.3: the pass with random data

`pass_noise`: the conditional law of the noise given the whole record of the pass. `pass_fresh`: the
pass is fresh.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N7_3Fin

open IGBlueprint
open N17_2Chart (aff)
open IGBlueprint.Lib.N3_2 (fillChart wallChart)
open IGBlueprint.Lib.N8_1Fin (bk st fill_bk bk_fill bk_congr Rec Reg)

/-- The pairs of observation and stage at which the pass ends. -/
def stops (𝒴 : Type) (s : Side) (n : ℕ) : Set (Obs 𝒴 × Stage) := {q | (q.1.2 n, q.2) ∈ lst s}

variable {Ω 𝒴 : Type} [MeasurableSpace Ω] [MeasurableSpace 𝒴]

theorem measurableSet_stops {s : Side} (n : ℕ) : MeasurableSet (stops 𝒴 s n) :=
  measurable_ats n (measurableSet_lst s)

/-- The whole record of a pass that ends after the cursor `n`. -/
def ehs (𝒴 : Type) (s : Side) (n : ℕ) (q : Obs 𝒴 × Stage) : ℕ → Rec := fun i =>
  if i ≤ n then recS false (q.1.2 i) else
    recS true (narc s (q.1.2 n, q.2), (q.1.2 n).2.1, (q.1.2 n).2.2)

theorem measurable_ehs {s : Side} (n : ℕ) : Measurable (ehs 𝒴 s n) := by
  refine Measurable.of_eval fun i => ?_
  unfold ehs
  by_cases hi : i ≤ n
  · simp only [hi, ite_true]
    exact (measurable_recS false).comp ((measurable_at i).comp measurable_fst)
  · simp only [hi, ite_false]
    refine (measurable_recS true).comp (((measurable_narc s).comp (measurable_ats n)).prodMk ?_)
    exact (measurable_snd.comp (measurable_at n)).comp measurable_fst

/-- The observations of a completed pass. -/
abbrev Fin' (𝒴 : Type) := (𝒴 × (ℕ → Rec)) × Wall

/-- The law of the noise given the observations of the pass. -/
def kapE (𝒴 : Type) [MeasurableSpace 𝒴] (k : ℝ) (s : Side) : Kernel (Fin' 𝒴) HField :=
  (WK k).comap (fun z => passWord k s z.2) ((measurable_passWord k s).comp measurable_snd)

instance (k : ℝ) (s : Side) : IsMarkovKernel (kapE 𝒴 k s) := by unfold kapE; infer_instance

/-- The final observations, from the last state and stage. -/
def fob (𝒴 : Type) (s : Side) (n : ℕ) (q : Obs 𝒴 × Stage) : Fin' 𝒴 :=
  ((q.1.1.1, ehs 𝒴 s n q), rem s (q.1.1.2, Rch s (q.1.2 n, q.2)))

theorem measurable_fob {s : Side} (n : ℕ) : Measurable (fob 𝒴 s n) := by
  refine ((measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk (measurable_ehs n)).prodMk ?_
  exact (measurable_rem s).comp ((measurable_snd.comp (measurable_fst.comp measurable_fst)).prodMk
    ((measurable_Rch s).comp (measurable_ats n)))

variable {P : Measure Ω} {k : ℝ} {s : Side} {Y : Ω → 𝒴} {U : Ω → Wall} {H : Ω → HField}

/-- **The end of a regular pass, read from the last state and stage.** -/
theorem out_at (hk : ordinary k) {ω : Ω} {n : ℕ} (hU : (U ω).valid) (hR : Regular (pas k s U H ω))
    (hS : ∀ i, (cur k s U H i ω).done = false → St k s (U ω) (H ω) (cur k s U H i ω))
    (hF : (cur k s U H n ω).w.ready →
      ((cur k s U H n ω).w, lau k s U H n ω) ∈ fitSet s)
    (h0 : (cur k s U H n ω).done = false) (h1 : (cur k s U H (n + 1) ω).done = true) :
    ((Y ω, (pas k s U H ω).endHistory), (pas k s U H ω).remaining) =
        fob 𝒴 s n (obs k s Y U H n ω, lau k s U H n ω) ∧
      (pas k s U H ω).noise =
        nse k s ((st (cur k s U H n ω), lau k s U H n ω), (cur k s U H n ω).h) := by
  set p := pas k s U H ω with hp
  set c := cur k s U H n ω with hc
  set a := lau k s U H n ω with ha
  have hSc : St k s (U ω) (H ω) c := hS n h0
  obtain ⟨g1, g2, α, β, hα, g3, g4, -⟩ := end_at (p := p) hk hU hR h0 h1
  have hlast : isLast k s c := last_of_done (p := p) hk hU hR h0 h1
  have hl : (st c, a) ∈ lst s := isLast_iff.1 hlast
  have hpce : pce s (st c, a) = lastCurve k s c := by
    unfold pce lastCurve
    rw [show (st c).2.1 = c.w from rfl]
    by_cases hr : c.w.ready
    · rw [ite_eq_left hr, ite_eq_left hr, pth_eq (hF hr).1]
      exact congrArg Stage.path (ite_eq_left hr)
    · rw [ite_eq_right hr, ite_eq_right hr]
      refine ite_eq_left ?_
      unfold isLast at hlast
      rwa [ite_eq_right hr] at hlast
  have htch : tch s c.w a = lastChart k s c := by
    unfold tch lastChart lastPocket
    by_cases hr : c.w.ready
    · rw [ite_eq_left hr, ite_eq_left hr, show a = sampleStage (k, c.w, c.h) from ite_eq_left hr]
    · rw [ite_eq_right hr, ite_eq_right hr]
  have htfd : tfd k s c.w a c.h = lastField k s c := by
    unfold tfd lastField lastPocket
    by_cases hr : c.w.ready
    · rw [ite_eq_left hr, ite_eq_left hr, show a = sampleStage (k, c.w, c.h) from ite_eq_left hr]
    · rw [ite_eq_right hr, ite_eq_right hr]
  have hsub : (pce s (st c, a)).trace ⊆ closure half := (tail_piece hk hSc hF hl).1.walk.sub
  have harc : narc s (st c, a) = p.arc := by
    rw [narc_eq hSc.trav.emb.cont hsub, hpce, g2]
    rfl
  obtain ⟨-, j1, j2, j3, -, -, j4, -⟩ := g1
  obtain ⟨j5, j6⟩ := side1_incident (s := s) (A := p.arc) ⟨j1.1, j1.2.2, j3⟩ j2 j1.2.1
  change N9_8.ispec p.arc s.opp.sign p.retained at j5
  change Side1 s p.arc p.retained at j6
  have hRc : bk p.retained.chart = Rch s (st c, a) := by
    unfold Rch
    rw [harc, ← bk_congr (N3_2.wallChart_spec j5), bk_fill]
  constructor
  · refine Prod.ext (Prod.ext rfl (funext fun i => ?_)) ?_
    · show (p.cursor i).record = if i ≤ n then recS false ((obs k s Y U H n ω).2 i) else
        recS true (narc s ((obs k s Y U H n ω).2 n, a), ((obs k s Y U H n ω).2 n).2.1,
          ((obs k s Y U H n ω).2 n).2.2)
      by_cases hi : i ≤ n
      · have h2 : (cur k s U H i ω).done = false := alive_le hi h0
        rw [ite_eq_left hi]
        show _ = recS false (st (cur k s U H (min i n) ω))
        rw [min_eq_left hi]
        exact (record_eq (hS i h2).trav.emb.cont).trans (by rw [h2])
      · rw [ite_eq_right hi, obs_self, cursor_done (p := p) h1 i (Nat.succ_le_of_lt (not_le.1 hi)),
          done_of_last (p := p) h0 hlast]
        refine (record_eq (c := (p.cursor n).complete _) hSc.trav.emb.cont).trans ?_
        rw [← hc, narc_eq hSc.trav.emb.cont hsub, hpce]
        rfl
    · show p.remaining = rem s (U ω, Rch s ((obs k s Y U H n ω).2 n, a))
      rw [obs_self, ← hc, ← hRc]
      exact rem_eq j4 j6.emb
  · rw [nse_eq hk hSc hF hl hRc hα (by rw [htch]; exact g3), htfd]
    exact g4

variable [IsFiniteMeasure P]

/-- **The noise given the record of the pass.** -/
theorem pass_noise (hk : ordinary k) (hU : ∀ᵐ ω ∂P, (U ω).valid)
    (hC : CL P (fun ω => (Y ω, U ω)) H (kap0 𝒴 k s)) :
    CL P (fun ω => ((Y ω, (pas k s U H ω).endHistory), (pas k s U H ω).remaining))
      (fun ω => (pas k s U H ω).noise) (kapE 𝒴 k s) := by
  have I := fun n => ind_all hk hU hC n
  have hreg := ae_regular' hk hU hC
  have hinv := ae_all_iff.2 fun i => (I i).inv
  let D : ℕ → Set Ω := fun n => alive k s U H n \ alive k s U H (n + 1)
  have hDm : ∀ n, NullMeasurableSet (D n) P := fun n => (I n).nul.diff (I (n + 1)).nul
  have hdis : ∀ m n, m < n → Disjoint (D m) (D n) := fun m n hmn =>
    disjoint_left.2 fun ω h1 h2 => h1.2 (alive_le (Nat.succ_le_of_lt hmn) h2.1)
  refine cl_of_parts hDm (fun m n hmn => ?_) ?_ fun n => ?_
  · rcases lt_or_gt_of_ne hmn with h | h
    · exact hdis m n h
    · exact (hdis n m h).symm
  · filter_upwards [hU, hreg] with ω h1 h2
    obtain ⟨n, h3, h4⟩ := exists_end (p := pas k s U H ω) hk h1 h2
    exact ⟨n, h3, fun h5 : ((pas k s U H ω).cursor (n + 1)).done = false => by
      rw [h4] at h5; exact Bool.noConfusion h5⟩
  -- one part
  let Λ : Kernel (Obs 𝒴 × Stage) HField := (WK k).comap
    (fun q => lwd k s q.1.1.2 (q.1.2 n, q.2)) ((measurable_lwd k s).comp
      ((measurable_snd.comp (measurable_fst.comp measurable_fst)).prodMk (measurable_ats n)))
  have hΛ : IsMarkovKernel Λ := by infer_instance
  have hT : Measurable fun q : Obs 𝒴 × (Stage × HField) => nse k s ((q.1.2 n, q.2.1), q.2.2) :=
    (measurable_nse k s).comp ((((measurable_at n).comp measurable_fst).prodMk
      (measurable_fst.comp measurable_snd)).prodMk (measurable_snd.comp measurable_snd))
  have h1 := (I n).law.step (measurable_smo (k := k) n) hT (Λ := Λ) (measurableSet_stops (s := s) n) ?_
  · have h2 := h1.coarsen (measurable_fob (𝒴 := 𝒴) (s := s) n) (K' := kapE 𝒴 k s)
      (Eventually.of_forall fun ω => rfl)
    simp only [smo_eq] at h2
    have hFG := (I n).law.mF.prodMk (I n).law.mG
    have hB : NullMeasurableSet {ω | (obs k s Y U H n ω, lau k s U H n ω) ∈ stops 𝒴 s n}
        (P.restrict (alive k s U H n)) := by
      have h3 : AEMeasurable (fun ω => (obs k s Y U H n ω, lau k s U H n ω))
          (P.restrict (alive k s U H n)) :=
        (I n).law.mF.prodMk (((measurable_smo (k := k) n).comp_aemeasurable hFG).congr
          (Eventually.of_forall fun ω => smo_eq n ω))
      exact h3.nullMeasurableSet_preimage (measurableSet_stops n)
    have hset : (D n : Set Ω) =ᵐ[P] ({ω | (obs k s Y U H n ω, lau k s U H n ω) ∈ stops 𝒴 s n} ∩
        alive k s U H n : Set Ω) := by
      filter_upwards [(I n).next hk] with ω h3
      refine propext ⟨fun h4 => ⟨?_, h4.1⟩, fun h4 => ⟨h4.2, fun h5 => (h3 h4.2).1.1 h5 ?_⟩⟩
      · by_contra h5
        refine h4.2 ((h3 h4.1).1.2 fun h6 => h5 ?_)
        show ((obs k s Y U H n ω).2 n, _) ∈ lst s
        rw [obs_self]
        exact h6
      · have h6 : ((obs k s Y U H n ω).2 n, lau k s U H n ω) ∈ lst s := h4.1
        rwa [obs_self] at h6
    rw [Measure.restrict_restrict₀ hB, ← Measure.restrict_congr_set hset] at h2
    have hae : ∀ᵐ ω ∂P.restrict (D n),
        ((Y ω, (pas k s U H ω).endHistory), (pas k s U H ω).remaining) =
          fob 𝒴 s n (obs k s Y U H n ω, lau k s U H n ω) ∧
        (pas k s U H ω).noise =
          nse k s ((st (cur k s U H n ω), lau k s U H n ω), (cur k s U H n ω).h) := by
      refine (ae_restrict_iff'₀ (hDm n)).2 ?_
      filter_upwards [hU, hreg, hinv, (I n).fit hk] with ω h3 h4 h5 h6 h7
      refine out_at hk h3 h4 h5 (h6 h7.1) h7.1 ?_
      rw [← Bool.not_eq_false]
      exact h7.2
    refine h2.congr (hae.mono fun ω h => h.1.symm) (hae.mono fun ω h => ?_)
    show nse k s (((obs k s Y U H n ω).2 n, lau k s U H n ω), (cur k s U H n ω).h) =
      (pas k s U H ω).noise
    rw [h.2, obs_self]
  · refine (ae_restrict_iff'₀ (I n).nul).2 ((I n).inv.mono fun ω hS ha => ?_)
    have hS := hS ha
    have h2 := fib_last hk hS
    have h3 := h2.coarsen (g := fun q : Cst × Stage => (obs k s Y U H n ω, q.2)) (K' := Λ)
      (measurable_const.prodMk measurable_snd) ?_
    · have e : (obs k s Y U H n ω).2 n = st (cur k s U H n ω) := obs_self n ω
      have e1 : kap 𝒴 k n (obs k s Y U H n ω) = (cur k s U H n ω).w.field k := by
        show WK k ((obs k s Y U H n ω).2 n).2.1 = _
        rw [e]
        exact WK_eq hk hS.ord
      have e2 : (fun g => (smo 𝒴 k n (obs k s Y U H n ω, g), g)) =
          fun g => (smp k ((cur k s U H n ω).w, g), g) := by
        funext g
        unfold smo
        rw [obs_self]
        rfl
      have e3 : {p : Stage × HField | (obs k s Y U H n ω, p.1) ∈ stops 𝒴 s n} =
          {p | (st (cur k s U H n ω), p.1) ∈ lst s} := by
        ext p
        show ((obs k s Y U H n ω).2 n, p.1) ∈ lst s ↔ _
        rw [obs_self]
        rfl
      have e4 : (fun p : Stage × HField => nse k s (((obs k s Y U H n ω).2 n, p.1), p.2)) =
          fun p => nse k s ((st (cur k s U H n ω), p.1), p.2) := by rw [obs_self]
      rw [e1, e2, e3]
      show CL _ _ (fun p : Stage × HField => nse k s (((obs k s Y U H n ω).2 n, p.1), p.2)) _
      rw [e4]
      exact h3
    · refine Eventually.of_forall fun q => ?_
      show WK k (lwd k s (U ω) (st (cur k s U H n ω), q.1)) =
        WK k (lwd k s (U ω) ((obs k s Y U H n ω).2 n, q.1))
      rw [obs_self]

/-- **A pass with random data is fresh.** -/
theorem pass_fresh (hk : ordinary k) (hU : ∀ᵐ ω ∂P, (U ω).valid)
    (hC : CL P (fun ω => (Y ω, U ω)) H (kap0 𝒴 k s)) : Pass.fresh P k Y (pas k s U H) := by
  refine ⟨fresh_cursors hk hU hC, ?_⟩
  have h1 := pass_noise hk hU hC
  let g : Fin' 𝒴 → 𝒴 × (ℕ → Rec) × Side × Wall := fun z => (z.1.1, z.1.2, s, z.2)
  have hg : Measurable g := (measurable_fst.comp measurable_fst).prodMk
    ((measurable_snd.comp measurable_fst).prodMk (measurable_const.prodMk measurable_snd))
  have hw : Measurable fun z : 𝒴 × (ℕ → Rec) × Side × Wall => passWord k z.2.2.1 z.2.2.2 := by
    have hc : Countable Side := ⟨⟨fun s => match s with | .left => 0 | .right => 1, fun a b h => by
      cases a <;> cases b <;> first | rfl | exact absurd h (by decide)⟩⟩
    have h2 : Measurable fun z : Side × Wall => passWord k z.1 z.2 :=
      measurable_from_prod_countable_right fun s => measurable_passWord k s
    exact h2.comp (measurable_snd.comp measurable_snd)
  have h2 := h1.coarsen (K' := (WK k).comap _ hw) hg (Eventually.of_forall fun ω => rfl)
  refine given_congr h2.given ?_
  have hO : MeasurableSet {z : 𝒴 × (ℕ → Rec) × Side × Wall | (passWord k z.2.2.1 z.2.2.2).ordered} :=
    N42_1Fin.measurableSet_ordered hw
  refine ((ae_map_iff h2.mF hO).2 ?_).mono fun z hz => WK_eq hk hz
  filter_upwards [hU, ae_regular' hk hU hC] with ω h3 h4
  obtain ⟨n, h5, h6⟩ := exists_end (p := pas k s U H ω) hk h3 h4
  obtain ⟨g1, -⟩ := end_at (p := pas k s U H ω) hk h3 h4 h5 h6
  exact passWord_ordered g1.2.2.2.2.2.2.1.1

end IGBlueprint.Lib.N7_3Fin
