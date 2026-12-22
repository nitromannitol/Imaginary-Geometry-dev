import IGBlueprint.Lib.N27_3K1One
import IGBlueprint.Lib.N25_1FinDisc
import IGBlueprint.S25Germ

/-!
# Node 27.3, piece K1: two stopped rays as a schedule

`two_rays`: the schedule which cuts each of two rays at its stopping time is adapted, and the sealed node 25.1
gives the field a Green conditional law off both pasts.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N27_3K1

open IGBlueprint IGBlueprint.Lib.N27_3Fin LQGMetric
open IGBlueprint.Lib.N22_1Fin (Good Adm)
open IGBlueprint.Lib.N25_1Fin (Rg measurable_take)
open IGBlueprint.Lib.N30_2Rec (Entry entry measurable_entry measurable_ofFn entry_ofFn)

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

/-- The past up to a random time is measurable. -/
theorem aemeas_absolute {e : Ω → PlaneRay} {t : Ω → ℝ} (he : AEMeasurable e P) (hg : ∀ᵐ x ∂P, e x ∈ Good)
    (ht : AEMeasurable t P) : AEMeasurable (fun x => (e x).absolute (t x)) P := by
  refine (N27_3K2.meas_absR.comp_aemeasurable (ht.prodMk he)).congr ?_
  filter_upwards [hg] with x hx
  exact N27_3K2.absR_eq (r := (t x, e x)) hx

theorem report_cut {n : ℕ} {U : Window} (hU : U ≠ ⊤) (z : Fin n → ℂ) (g : Fin n → Ray) (l : RequestList n)
    (hl : ∀ r ∈ l, r.atCut ≠ .seed) :
    Request.report U z g l .all = l.map fun r => (r.label, r.atCut, true, r.atCut.sample (g r.label)) := by
  unfold Request.report
  refine List.map_congr_left fun r hr => ?_
  have h0 : Request.origin U z g l = 0 := by unfold Request.origin; rw [ite_eq_right hU]
  have h1 : r.shows .all = true := rfl
  have h2 : ∀ γ : Ray, Ray.addIndex γ (-0) = γ := fun γ => funext fun i => by
    show (γ i).addIndex (-0) = γ i
    rw [neg_zero]; exact N25_1Fin.addIndex_zero' _
  simp only [h0, h1, ite_true, ite_eq_right (hl r hr), h2]

/-- The requests which cut the rays at given times. -/
def cuts (t : Fin 2 → ℝ) : Schedule 2 2 := fun j => ⟨j, .cut (t j), true⟩

/-- The entry of one cut ray. -/
def ent (t : Fin 2 → ℝ) (g : Fin 2 → Ray) (j : Fin 2) : Entry 2 :=
  (j, .cut (t j), true, fun m => (g j m).absolute (t j))

theorem cuts_report {U : Window} (hU : U ≠ ⊤) (z : Fin 2 → ℂ) (g : Fin 2 → Ray) (t : Fin 2 → ℝ) (j : ℕ) :
    Request.report U z g ((List.ofFn (cuts t)).take j) .all = (List.ofFn (ent t g)).take j := by
  rw [report_cut hU, List.map_take, List.map_ofFn]
  · rfl
  · intro r hr
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 (List.mem_of_mem_take hr)
    exact fun h => nomatch h

theorem cuts_report_app {U : Window} (hU : U ≠ ⊤) (z : Fin 2 → ℂ) (g : Fin 2 → Ray) (t : Fin 2 → ℝ) (j : Fin 2)
    (r : ℝ) : Request.report U z g ((List.ofFn (cuts t)).take j ++ [⟨j, .cut r, true⟩]) .all =
      (List.ofFn (ent t g)).take j ++ [(j, .cut r, true, fun m => (g j m).absolute r)] := by
  rw [report_cut hU, List.map_append, List.map_take, List.map_ofFn]
  · rfl
  · intro q hq
    rcases List.mem_append.1 hq with hr | hr
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 (List.mem_of_mem_take hr)
      exact fun h => nomatch h
    · rw [List.mem_singleton.1 hr]
      exact fun h => nomatch h

theorem cuts_record {U : Window} (hU : U ≠ ⊤) (z : Fin 2 → ℂ) (g : Fin 2 → Ray) (t : Fin 2 → ℝ) :
    Schedule.record U z g (cuts t) .all = List.ofFn (ent t g) := by
  have h := cuts_report hU z g t 2
  rwa [List.take_of_length_le (by simp), List.take_of_length_le (by simp)] at h

section

variable {U : Window} {m : ℂ → ℝ} {z : Fin 2 → ℂ} {θ : Fin 2 → ℝ} {h : Ω → Fld U} {γ : Ω → Fin 2 → Ray}
  {k : ℝ} {n : ℕ} {T : Fin 2 → PlaneRay → ℝ}

/-- The hypotheses on two stopped rays. -/
structure Two (P : Measure Ω) (k : ℝ) (U : Window) (m : ℂ → ℝ) (z : Fin 2 → ℂ) (θ : Fin 2 → ℝ) (h : Ω → Fld U)
    (γ : Ω → Fin 2 → Ray) (n : ℕ) (T : Fin 2 → PlaneRay → ℝ) : Prop where
  data : Dom U m
  fam : OrdinaryFamily (.proper U m) k P z θ h γ
  stop : ∀ i, exitStop (exhauster (around U (z i)) n)
    (P.map fun x => (γ x i n, moveField (around U (z i)) (z i) (θ i * chi k) (h x))) (T i)

namespace Two

variable (S : Two P k U m z θ h γ n T)
include S

theorem prob : IsProbabilityMeasure P := S.fam.2.2.1

theorem meas_h : AEMeasurable h P := S.fam.2.2.2.1.1

theorem meas_ray (i : Fin 2) (j : ℕ) : AEMeasurable (fun x => γ x i j) P :=
  (measurable_pi_apply j).comp_aemeasurable (S.fam.2.2.2.2.1 i).2.1

theorem meas_pair (i : Fin 2) :
    AEMeasurable (fun x => (γ x i n, moveField (around U (z i)) (z i) (θ i * chi k) (h x))) P :=
  (S.meas_ray i n).prodMk ((N28_2Fin.measurable_moveField N28_2Fin.around_maps).comp_aemeasurable S.meas_h)

theorem map_ray (i : Fin 2) : (P.map fun x => (γ x i n, moveField (around U (z i)) (z i) (θ i * chi k) (h x))).map
    Prod.fst = P.map fun x => γ x i n := by
  rw [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable (S.meas_pair i)]; rfl

theorem meas_time (i : Fin 2) : AEMeasurable (fun x => T i (γ x i n)) P := by
  have h1 := (S.stop i).1.1
  rw [S.map_ray] at h1
  exact h1.comp_aemeasurable (S.meas_ray i n)

theorem rays : ∀ᵐ x ∂P, ∀ i, Rg (.flow k 0 0) (around U (z i)) (γ x i) :=
  have := S.prob
  ae_all_iff.2 fun i => N25_1Fin.rg_proper (laws_around S.fam.1 S.data (S.fam.2.2.2.2.1 i).1 _)
    (sample_law S.data.2.2.1 (S.fam.2.2.2.2.1 i))

theorem times : ∀ᵐ x ∂P, ∀ i, T i (γ x i n) ≤ Ray.endTime (around U (z i)) (γ x i) n :=
  ae_all_iff.2 fun i => ae_of_ae_map (S.meas_pair i) (S.stop i).2

theorem meas_ent (j : Fin 2) : AEMeasurable (fun x => ent (fun i => T i (γ x i n)) (γ x) j) P := by
  refine aemeasurable_const.prodMk ((N25_1Fin.measurable_cutOf.comp_aemeasurable (S.meas_time j)).prodMk
    (aemeasurable_const.prodMk (aemeasurable_pi_iff.2 fun i => ?_)))
  exact aemeas_absolute (S.meas_ray j i) (S.rays.mono fun x hx => ((hx j).adm i).good) (S.meas_time j)

theorem meas_list : AEMeasurable (fun x => List.ofFn (ent (fun i => T i (γ x i n)) (γ x))) P := by
  have h1 : AEMeasurable (fun x => ent (fun i => T i (γ x i n)) (γ x)) P := aemeasurable_pi_iff.2 S.meas_ent
  have h2 : Measurable fun f : Fin 2 → Entry 2 => List.ofFn f := measurable_ofFn fun i => measurable_pi_apply i
  exact h2.comp_aemeasurable h1

theorem meas_now (j : Fin 2) : AEMeasurable (fun x =>
    (List.ofFn (ent (fun i => T i (γ x i n)) (γ x))).take j ++ [ent (fun i => T i (γ x i n)) (γ x) j]) P := by
  have h2 : Measurable fun q : List (Entry 2) × Entry 2 => q.1 ++ [q.2] :=
    N25_1Fin.measurable_append measurable_fst measurable_snd
  have h3 : AEMeasurable (fun x => (List.ofFn (ent (fun i => T i (γ x i n)) (γ x))).take j) P :=
    (measurable_take (α := Entry 2) j).comp_aemeasurable S.meas_list
  exact h2.comp_aemeasurable (h3.prodMk (S.meas_ent j))

theorem time_known (j : Fin 2) (t : ℝ) : ∃ C : Set (List (Entry 2)), MeasurableSet C ∧ ∀ᵐ x ∂P,
    T j (γ x j n) ≤ t ↔ (List.ofFn (ent (fun i => T i (γ x i n)) (γ x))).take j ++
      [(j, .cut t, true, fun m => (γ x j m).absolute t)] ∈ C := by
  have h0 := (S.stop j).1.2 t
  rw [S.map_ray] at h0
  obtain ⟨C, hC, h1⟩ := N22_1Fin.known_iff.1 h0
  have h3 : Measurable fun L : List (Entry 2) => (entry L j).2.2.2 n :=
    (measurable_pi_apply n).comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp
      (measurable_entry _))))
  refine ⟨_, h3 hC, ?_⟩
  filter_upwards [ae_of_ae_map (S.meas_ray j n) h1] with x hx
  have h4 : entry ((List.ofFn (ent (fun i => T i (γ x i n)) (γ x))).take j ++
      [((j, .cut t, true, fun m => (γ x j m).absolute t) : Entry 2)]) j =
      (j, .cut t, true, fun m => (γ x j m).absolute t) := by
    have h5 : ((List.ofFn (ent (fun i => T i (γ x i n)) (γ x))).take j).length = j := by
      rw [List.length_take, List.length_ofFn]; omega
    unfold entry
    rw [List.getElem?_append_right h5.le, h5, Nat.sub_self]; rfl
  rw [mem_preimage, h4]
  exact hx

theorem meas_cuts : AEMeasurable (fun x => cuts fun i => T i (γ x i n)) P := by
  refine aemeasurable_pi_iff.2 fun j => ?_
  obtain ⟨t, ht, h1⟩ := S.meas_time j
  refine ⟨fun x => ⟨j, .cut (t x), true⟩, ?_, h1.mono fun x hx => ?_⟩
  · refine measurable_comap_iff.2 ?_
    exact measurable_const.prodMk ((N25_1Fin.measurable_cutOf.comp ht).prodMk measurable_const)
  · have hx' : T j (γ x j n) = t x := hx
    show Request.mk j (.cut (T j (γ x j n))) true = Request.mk j (.cut (t x)) true
    rw [hx']

theorem adapted : Schedule.adapted U z P γ (fun x => cuts fun i => T i (γ x i n)) .all := by
  have hU := S.data.2.2.1
  refine ⟨S.meas_cuts, fun j => ?_⟩
  have h1 : (fun x => Request.report U z (γ x) ((List.ofFn (cuts fun i => T i (γ x i n))).take j ++
      [⟨j, .cut (T j (γ x j n)), true⟩]) .all) = fun x =>
      (List.ofFn (ent (fun i => T i (γ x i n)) (γ x))).take j ++ [ent (fun i => T i (γ x i n)) (γ x) j] :=
    funext fun x => cuts_report_app hU z (γ x) _ j _
  have h2 : (fun x => Request.report U z (γ x) ((List.ofFn (cuts fun i => T i (γ x i n))).take j) .all) =
      fun x => (List.ofFn (ent (fun i => T i (γ x i n)) (γ x))).take j :=
    funext fun x => cuts_report hU z (γ x) _ j
  have h3 : AEMeasurable (fun x => (List.ofFn (ent (fun i => T i (γ x i n)) (γ x))).take j) P :=
    (measurable_take (α := Entry 2) j).comp_aemeasurable S.meas_list
  have a1 : ∀ᵐ x ∂P, (RayCut.cut (T j (γ x j n))).valid (around U (z j)) (γ x j) :=
    S.times.mono fun x hx => ⟨n, hx j⟩
  have a2 : Recovers P (fun x => Request.report U z (γ x) ((List.ofFn (cuts fun i => T i (γ x i n))).take j) .all)
      (fun x => (j, decide (RayCut.cut (T j (γ x j n)) = .seed))) := by
    rw [h2]
    exact ⟨h3, fun _ => (j, false), measurable_const, ae_of_all _ fun x => by simp⟩
  have a3 : Recovers P (fun x => Request.report U z (γ x) ((List.ofFn (cuts fun i => T i (γ x i n))).take j ++
      [⟨j, .cut (T j (γ x j n)), true⟩]) .all) (fun _ => true) := by
    rw [h1]
    exact ⟨S.meas_now j, fun _ => true, measurable_const, ae_of_all _ fun x => rfl⟩
  have a4 : ∀ t : ℝ, Known P (observed fun x => Request.report U z (γ x)
      ((List.ofFn (cuts fun i => T i (γ x i n))).take j ++ [⟨j, .cut t, true⟩]) .all)
      {x | T j (γ x j n) ≤ t} := fun t => by
    obtain ⟨C, hC, h4⟩ := S.time_known j t
    refine N22_1Fin.known_iff.2 ⟨C, hC, h4.mono fun x hx => ?_⟩
    rw [cuts_report_app hU]
    exact hx
  exact ⟨a1, a2, a3, a4⟩

/-- The record of one ray, read in the list. -/
def rd (n : ℕ) (i : Fin 2) (L : List (Entry 2)) : Rcd :=
  (N30_2Meas.tcv (entry L i).2.1, (entry L i).2.2.2 n)

omit S in
theorem meas_rd (n : ℕ) (i : Fin 2) : Measurable (rd n i) := by
  have h1 : Measurable fun L : List (Entry 2) => entry L i := measurable_entry _
  exact (N30_2Meas.measurable_tcv.comp (measurable_fst.comp (measurable_snd.comp h1))).prodMk
    ((measurable_pi_apply n).comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp h1))))

omit S in
theorem rd_ent (i : Fin 2) (g : Fin 2 → Ray) :
    rd n i (List.ofFn (ent (fun i => T i (g i n)) g)) = rcdAt (T i) (g i n) := by
  unfold rd
  rw [entry_ofFn]; exact rfl

omit S in
theorem seen_cut {k : ℝ} {g : Ray} {w : ℂ} (hr : Rg (.flow k 0 0) (around U w) g) {τ : PlaneRay → ℝ}
    (ht : τ (g n) ≤ Ray.endTime (around U w) g n) :
    (RayCut.cut (τ (g n))).pointsSeen U w g = hul w (rcdAt τ (g n)) := by
  show (Ray.front U w g (τ (g n))).finiteTrace = _
  rw [N30_2Cpl.front_finiteTrace (hr.adm _).continuous_η (hr.adm _).tendsto, hul_rcd]
  congr 1
  have h1 : τ (g n) ≤ Ray.endTime (around U w) g (sInf {j | τ (g n) ≤ Ray.endTime (around U w) g j}) :=
    N25_1Fin.Rg.clock_le ⟨n, ht⟩
  have h2 : sInf {j | τ (g n) ≤ Ray.endTime (around U w) g j} ≤ n := Nat.sInf_le ht
  have h3 := hr.level_absolute h2 h1
  refine (rcd_trace (g (N30_2Cpl.clockLevel (around U w) g (τ (g n)))) (τ (g n))).symm.trans ?_
  rw [show (g (N30_2Cpl.clockLevel (around U w) g (τ (g n)))).absolute (τ (g n)) = _ from h3, rcd_trace]

theorem pasts : ∀ᵐ x ∂P, ∀ i, Past U (z i) n (T i) (γ x i n) :=
  have := S.prob
  ae_all_iff.2 fun i => (one_ray S.fam.1 S.data (S.fam.2.2.2.2.1 i) n (S.stop i)).2.1

theorem outside_eq : ∀ᵐ x ∂P, Schedule.outside U z (γ x) (cuts fun i => T i (γ x i n)) =
    rest U z fun i => rcdAt (T i) (γ x i n) := by
  filter_upwards [S.rays, S.times, S.pasts] with x h1 h2 h3
  have e1 : (⋃ i, (cuts (fun i => T i (γ x i n)) i).seen U z (γ x)) =
      hul (z 0) (rcdAt (T 0) (γ x 0 n)) ∪ hul (z 1) (rcdAt (T 1) (γ x 1 n)) := by
    have : ∀ i, (cuts (fun i => T i (γ x i n)) i).seen U z (γ x) = hul (z i) (rcdAt (T i) (γ x i n)) :=
      fun i => seen_cut (h1 i) (h2 i)
    simp only [this]
    ext w; simp [mem_iUnion, Fin.exists_fin_two]
  refine SetLike.coe_injective ?_
  show points (Schedule.outside U z (γ x) _) = points (win _)
  rw [N25_1Fin.points_outside, e1, ((h3 0).hul_closed.union (h3 1).hul_closed).closure_eq]
  exact ((U.isOpen.sdiff ((h3 0).hul_closed.union (h3 1).hul_closed)).interior_eq).symm

/-- **The field given two stopped rays.** -/
theorem split : ∃ M : Ω → Fld U, SplitMean (.proper U m) P
    (readSigma P fun x => (List.ofFn (ent (fun i => T i (γ x i n)) (γ x)), M x)) h
    (fun x => rest U z fun i => rcdAt (T i) (γ x i n)) M := by
  obtain ⟨-, -, ⟨M, -, hM⟩, -⟩ := IGBlueprint.n25_1 (.proper U m) k P 2 2 z θ h γ _ S.fam S.adapted .all
  have e1 : {x | Schedule.positive (cuts fun i => T i (γ x i n))} = univ :=
    eq_univ_of_forall fun x => ⟨0, fun h => nomatch h⟩
  rw [e1, Measure.restrict_univ] at hM
  have e2 : (fun x => (Schedule.record (Background.proper U m).U z (γ x) (cuts fun i => T i (γ x i n)) .all,
      (Background.proper U m).gauge.pin (M x))) =
      fun x => (List.ofFn (ent (fun i => T i (γ x i n)) (γ x)), M x) :=
    funext fun x => Prod.ext (cuts_record S.data.2.2.1 z (γ x) _) rfl
  rw [e2] at hM
  refine ⟨M, ?_, hM.2.1, hM.2.2.1, ?_, hM.2.2.2.2.1, hM.2.2.2.2.2.1, fun φ => ?_⟩
  · refine ⟨hM.1.1.congr S.outside_eq, fun B hB => ?_⟩
    obtain ⟨C, hC, h1⟩ := hM.1.2 B hB
    refine ⟨C, hC, ?_⟩
    filter_upwards [h1, S.outside_eq] with x h2 h3
    rw [← h2, mem_preimage, mem_preimage, ← h3]; rfl
  · filter_upwards [hM.2.2.2.1, S.outside_eq] with x h2 h3
    rw [← h3]; exact h2
  · refine (hM.2.2.2.2.2.2 φ).trans ?_
    filter_upwards [S.outside_eq] with x h3
    show charGaussian _ (greenCov (points (Schedule.outside U z (γ x) _)) φ φ) = _
    rw [h3]; rfl

end Two

end

end IGBlueprint.Lib.N27_3K1
