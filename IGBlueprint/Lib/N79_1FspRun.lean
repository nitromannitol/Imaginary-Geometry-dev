import IGBlueprint.Lib.N79_1FspMea
import IGBlueprint.Lib.N79_1FspRec
import IGBlueprint.Lib.N30_2FinCode
import IGBlueprint.Lib.N25_1RecordMeas
import IGBlueprint.Lib.N25_1FinReplay

/-!
# Node 79.1, `PlaneStep`: the survey run of the two lines

`rq c`: the first ray up to the time 1, then the second one up to `c`. `adapted_rq`: the run is adapted to the geometry when the events `c ≤ s` are known from the reports at `s`.
`legal_run`: for the clock of the second line this holds, since the two lines determine the clock.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1Fsp

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N79_1Fog IGBlueprint.Lib.N79_1Fob IGBlueprint.Lib.N79_1Fsv
open IGBlueprint.Lib.N22_1Fin (SamePast)
open IGBlueprint.Lib.N30_2Meas (idxv Reg)
open IGBlueprint.Lib.N30_2Fin (GoodRec)

variable {p : PairParameters} {v : ℝ}

/-- The two requests. -/
def rq (c : ℝ) : Schedule 2 2 := ![⟨0, .cut 1, true⟩, ⟨1, .cut c, true⟩]

/-- The run of the two lines. -/
def run (p : PairParameters) (γ : Smp p → Fin 2 → Ray) (c : Smp p → ℝ) : SurveyRun (srv p) 2 (Smp p) := ⟨fun k => k.rep, γ, fun k => rq (c k)⟩

theorem list_rq (c : ℝ) : List.ofFn (rq c) = [⟨0, .cut 1, true⟩, ⟨1, .cut c, true⟩] := rfl

/-- The report of a stopped ray without its integer. -/
def geoRay (g : Fin 2 → Ray) (l : Fin 2) (T : ℝ) : Ray := Ray.addIndex ((RayCut.cut T).sample (g l)) (-idxv ((g l 0).U T))

theorem index_eq {g : Fin 2 → Ray} (h : ∀ l, Reg ⊤ (g l)) (l : Fin 2) (T : ℝ) (b : Bool) :
    (⟨l, .cut T, b⟩ : Request 2).index (srv p).b.U (srv p).z g = idxv ((g l 0).U T) := by
  show (RayCut.cut T).index (around (srv p).b.U ((srv p).z l)) (g l) = _
  rw [around_top]
  exact N37_2Fin.idx_cut (h l) T

/-- **The report without integers.** -/
theorem geo_rq {g : Fin 2 → Ray} (h : ∀ l, Reg ⊤ (g l)) (c : ℝ) :
    Schedule.record (srv p).b.U (srv p).z g (rq c) .geometric = [(0, .cut 1, false, geoRay g 0 1), (1, .cut c, false, geoRay g 1 c)] := by
  show Request.report _ _ _ _ _ = _
  rw [N37_2Fin.report_geo, list_rq]
  simp only [List.map_cons, List.map_nil, index_eq h, reduceCtorEq, ite_false]
  rfl

/-- **The report with integers.** -/
theorem all_rq {g : Fin 2 → Ray} (h : ∀ l, Reg ⊤ (g l)) (c : ℝ) :
    Schedule.record (srv p).b.U (srv p).z g (rq c) .all =
      [(0, .cut 1, true, Ray.addIndex ((RayCut.cut 1).sample (g 0)) (-idxv ((g 0 0).U 1))), (1, .cut c, true, Ray.addIndex ((RayCut.cut c).sample (g 1)) (-idxv ((g 0 0).U 1)))] := by
  have ho : Request.origin (srv p).b.U (srv p).z g (List.ofFn (rq c)) = idxv ((g 0 0).U 1) := by
    rw [← index_eq (p := p) h 0 1 true]
    unfold Request.origin
    rw [ite_eq_left (show (srv p).b.U = ⊤ from rfl), list_rq, List.find?_cons_of_pos (by simp)]
  show Request.report _ _ _ _ _ = _
  unfold Request.report
  simp only [ho]
  rfl

theorem good_ray {g : Ray} (h : ∀ m, g m ∈ N22_1Fin.Good) (T : ℝ) (a : ℤ) (m : ℕ) : Ray.addIndex ((RayCut.cut T).sample g) a m ∈ N22_1Fin.Good :=
  N30_2Fin.good_addIndex (N22_1Fin.good_absolute (h m) T) a

theorem rec_two {a b : Fin 2 × RayCut × Bool × Ray} (ha : ∀ m, a.2.2.2 m ∈ N22_1Fin.Good) (hb : ∀ m, b.2.2.2 m ∈ N22_1Fin.Good) : [a, b] ∈ GoodRec 2 2 :=
  ⟨![a, b], rfl, fun i m => by fin_cases i; exacts [ha m, hb m]⟩

variable {γ : Smp p → Fin 2 → Ray} {c : Smp p → ℝ} {P : Measure (Smp p)}

theorem aem_rq (hc : AEMeasurable c P) : AEMeasurable (fun k => rq (c k)) P := by
  refine aemeasurable_pi_iff.2 fun j => ?_
  fin_cases j
  · exact aemeasurable_const
  · exact (N30_3FinAdv.measurable_mk true).comp_aemeasurable ((aemeasurable_const (b := (1 : Fin 2))).prodMk (N25_1Fin.measurable_cutOf.comp_aemeasurable hc))

/-- The run is adapted to the geometry. -/
theorem adapted_rq (hγ : AEMeasurable γ P) (hg : ∀ᵐ k ∂P, ∀ l m, γ k l m ∈ N20_0.planeCont) (hl : ∀ᵐ k ∂P, ∀ l t, Ray.live ⊤ (γ k l) t) (hc : AEMeasurable c P)
    (hk : ∀ s, Known P (observed fun k => Schedule.record (srv p).b.U (srv p).z (γ k) (rq s) .geometric) {k | c k ≤ s}) :
    Schedule.adapted (srv p).b.U (srv p).z P γ (fun k => rq (c k)) .geometric := by
  refine ⟨aem_rq hc, fun j => ?_⟩
  fin_cases j
  · refine ⟨hl.mono fun k h => ?_, ⟨aemeasurable_const, fun _ => (0, false), measurable_const, ae_of_all _ fun k => ?_⟩,
      ⟨?_, fun _ => true, measurable_const, ae_of_all _ fun k => rfl⟩, fun t => ?_⟩
    · show Ray.live (around (srv p).b.U ((srv p).z 0)) (γ k 0) 1
      rw [around_top]; exact h 0 1
    · show ((0 : Fin 2), false) = (0, decide (RayCut.cut 1 = .seed))
      simp
    · exact N25_1.aemeasurable_schedule_record (l := 1) (s := fun _ => fun _ => (⟨0, .cut 1, true⟩ : Request 2)) hγ aemeasurable_const hg .geometric
    · by_cases h : (1 : ℝ) ≤ t
      · exact ⟨univ, @MeasurableSet.univ _ (_), ae_of_all _ fun k => iff_of_true h trivial⟩
      · exact ⟨∅, @MeasurableSet.empty _ (_), ae_of_all _ fun k => iff_of_false h fun h => h⟩
  · refine ⟨hl.mono fun k h => ?_, ⟨?_, fun _ => (1, false), measurable_const, ae_of_all _ fun k => ?_⟩,
      ⟨?_, fun _ => true, measurable_const, ae_of_all _ fun k => rfl⟩, fun t => hk t⟩
    · show Ray.live (around (srv p).b.U ((srv p).z 1)) (γ k 1) (c k)
      rw [around_top]; exact h 1 _
    · exact N25_1.aemeasurable_schedule_record (l := 1) (s := fun _ => fun _ => (⟨0, .cut 1, true⟩ : Request 2)) hγ aemeasurable_const hg .geometric
    · show ((1 : Fin 2), false) = (1, decide (RayCut.cut (c k) = .seed))
      simp
    · exact N25_1.aemeasurable_schedule_record (l := 2) (s := fun k => rq (c k)) hγ (aem_rq hc) hg .geometric

/-- **What is used of almost every sample.** -/
structure Ok (p : PairParameters) (v : ℝ) (Y : Smp p → Radial) (γ : Smp p → Fin 2 → Ray) (k : Smp p) : Prop where
  lifts : ∃ i j, Lifts p k i j
  pt : ∀ i j, Lifts p k i j → Pt p γ k i j
  car : Carries p v k (Y k)
  loc : Loc v k (Y k) (clk p v Y k)
  reg : ∀ l, Reg ⊤ (γ k l)

theorem ae_ok (hp : p.good) {Y : Smp p → Radial} (hY : ∀ᵐ k ∂wpField (ps p).r, Carries p v k (Y k)) (hH : ∀ᵐ k ∂wpField (ps p).r, ∀ t : ℝ≥0, 0 < t → Hull p v Y k t)
    (hγ : Rays p γ) : ∀ᵐ k ∂wpField (ps p).r, Ok p v Y γ k := by
  filter_upwards [hY, hH, ae_pt hp hγ, ae_ln hp, N37_2Fin.ae_regular hγ.smp] with k a b c d e
  exact ⟨c.1, c.2, a, ⟨Gd.clock (Y := Y) ⟨a, d⟩, N79_1For.chart_inj (N29_7Fin.gen_disk d.1.gen 1), a.marked.1.1, b⟩, fun l => around_top (p := p) l ▸ e l⟩

variable {Y : Smp p → Radial} {k k' : Smp p}

theorem Ok.good (h : Ok p v Y γ k) (l : Fin 2) (m : ℕ) : γ k l m ∈ N22_1Fin.Good := by
  obtain ⟨i, j, hij⟩ := h.lifts
  exact (((h.pt i j hij).rg l).adm m).good

theorem Ok.live (h : Ok p v Y γ k) (l : Fin 2) (t : ℝ) : Ray.live ⊤ (γ k l) t := by
  obtain ⟨i, j, hij⟩ := h.lifts
  have hP := h.pt i j hij
  fin_cases l
  · show Ray.live ⊤ (γ k 0) t
    rw [hP.g1]; exact N29_1.live_sequence hP.l1.tip i t
  · show Ray.live ⊤ (γ k 1) t
    rw [hP.g2]; exact N29_1.live_sequence hP.l2.tip j t

/-- The two samples have the same stub, and the same second line up to `s` with a turn. -/
structure Eqv (k k' : Smp p) (s : ℝ) : Prop where
  stub : SamePast (one p k) (one p k') 1
  line : ∃ n : ℤ, SamePast ((two p k).addIndex n) (two p k') s

/-- **The reports determine the two lines.** -/
theorem eqv_of_rays (h : Ok p v Y γ k) (h' : Ok p v Y γ k') {a b a' b' : ℤ} {s : ℝ}
    (h0 : Ray.addIndex ((RayCut.cut 1).sample (γ k 0)) a = Ray.addIndex ((RayCut.cut 1).sample (γ k' 0)) a')
    (h1 : Ray.addIndex ((RayCut.cut s).sample (γ k 1)) b = Ray.addIndex ((RayCut.cut s).sample (γ k' 1)) b') : Eqv k k' s := by
  obtain ⟨i, j, hij⟩ := h.lifts
  obtain ⟨i', j', hij'⟩ := h'.lifts
  have P := h.pt i j hij
  have P' := h'.pt i' j' hij'
  rw [P.g1, P'.g1] at h0
  rw [P.g2, P'.g2] at h1
  refine ⟨norm_same zero_le_one P.l1.norm P'.l1.norm (read_past P.l1.tip P'.l1.tip h0), (j + b) - (j' + b'), ?_⟩
  have h2 := read_past P.l2.tip P'.l2.tip h1
  refine ⟨fun u hu => ?_, h2.X, h2.η⟩
  have h3 : (two p k).U u + ((j + b : ℤ) : ℝ) * fullTurn = (two p k').U u + ((j' + b' : ℤ) : ℝ) * fullTurn := h2.U hu
  show (two p k).U u + ((j + b - (j' + b') : ℤ) : ℝ) * fullTurn = (two p k').U u
  push_cast at h3 ⊢
  linarith

theorem Eqv.same {s : ℝ} (h : Eqv k k' s) : Same v k k' s := by
  have hT : (one p k).trace 1 = (one p k').trace 1 := by
    unfold PlaneRay.trace
    rw [h.stub.η.image_eq]
  obtain ⟨n, hn⟩ := h.line
  have h1 : (1 : ℝ) ∈ Iic (1 : ℝ) := mem_Iic.2 le_rfl
  refine ⟨funext fun u => ?_, hT, fun u hu => hn.η hu⟩
  have hr : rot p v k = rot p v k' := by
    show -fracTurn ((one p k).U 1) - (one p k).X 1 - v = -fracTurn ((one p k').U 1) - (one p k').X 1 - v
    rw [h.stub.U h1, h.stub.X h1]
  show localCoord (exteriorInverse ((one p k).trace 1) 1) (cis (rot p v k) * u) = localCoord (exteriorInverse ((one p k').trace 1) 1) (cis (rot p v k') * u)
  rw [hr, hT]

theorem Eqv.gap {s : ℝ} (h : Eqv k k' s) : gap p k = gap p k' := h.stub.X (mem_Iic.2 le_rfl)

theorem Eqv.clock (h : Ok p v Y γ k) (h' : Ok p v Y γ k') {t : ℝ≥0} (ht : 0 < t) (hE : Eqv k k' (clk p v Y k t)) : clk p v Y k' t = clk p v Y k t :=
  clock_eq h.loc h'.loc ht hE.same

theorem Eqv.mono {s s' : ℝ} (h : Eqv k k' s) (hs : s' ≤ s) : Eqv k k' s' := ⟨h.stub, h.line.imp fun _ hn => hn.mono hs⟩

/-- **The run is legal.** -/
theorem legal_run (hp : p.good) (hYm : Measurable Y) (hY : ∀ᵐ k ∂wpField (ps p).r, Carries p v k (Y k))
    (hH : ∀ᵐ k ∂wpField (ps p).r, ∀ t : ℝ≥0, 0 < t → Hull p v Y k t) (hγ : Rays p γ) {t : ℝ≥0} (ht : 0 < t) :
    (run p γ fun k => clk p v Y k t).geometric (wpField (ps p).r) := by
  have i0 := N79_1For.prob hp
  have hO := ae_ok hp hY hH hγ
  have hc := aem_clk hp hYm hY ht
  have hg : ∀ᵐ k ∂wpField (ps p).r, ∀ l m, γ k l m ∈ N20_0.planeCont := hO.mono fun k h l m => ⟨⟨(h.good l m).1, (h.good l m).2.1⟩, (h.good l m).2.2⟩
  refine adapted_rq hγ.meas.aemeasurable hg (hO.mono fun k h => h.live) hc fun s => ?_
  obtain ⟨S, _, _, f, g, hf, hgm, hfg⟩ := N30_2Fin.std_rec (n := 2) (m := 2)
  refine known_det (std_wp hp) (N25_1.aemeasurable_schedule_record hγ.meas.aemeasurable aemeasurable_const hg .geometric) hf hO (hc.nullMeasurableSet_preimage measurableSet_Iic) ?_
  intro k h k' h' he hs
  have hs : clk p v Y k t ≤ s := hs
  have m1 : ∀ {x}, Ok p v Y γ x → Schedule.record (srv p).b.U (srv p).z (γ x) (rq s) .geometric ∈ GoodRec 2 2 := fun {x} hx => by
    rw [geo_rq hx.reg]
    exact rec_two (good_ray (hx.good 0) _ _) (good_ray (hx.good 1) _ _)
  have h2 := (hfg _ (m1 h)).symm.trans ((congrArg g he).trans (hfg _ (m1 h')))
  rw [geo_rq h.reg, geo_rq h'.reg] at h2
  simp only [List.cons.injEq, Prod.mk.injEq, true_and, and_true] at h2
  have hE := (eqv_of_rays h h' h2.1 h2.2).mono hs
  show clk p v Y k' t ≤ s
  rw [Eqv.clock h h' ht hE]; exact hs

end IGBlueprint.Lib.N79_1Fsp
