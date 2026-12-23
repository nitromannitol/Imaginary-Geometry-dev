import IGBlueprint.Lib.N72_5FinRst
import IGBlueprint.Lib.N72_5FinDefs
import IGBlueprint.Lib.N72_2FinChG

/-!
# Node 72.5, the facts of a chord

`Chd S v g d`: at the candidate `d` the comparison of 42.2 holds, its field passes the tests, and the two walks from the tip are the ends of the two long
programs. `chord_ae`: almost surely the tips of such candidates are dense on the chord.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_5Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin
open IGBlueprint.Lib.N47_2Fin (slitField profile_valid moved_valid dual_flowing plan_angles plan_valid forever_valid abs_θ)
open IGBlueprint.Lib.N72_2Fin.Ch (profile_permits slit_ae word_facts branch_eq)

/-- The boundary data of the program of a candidate. -/
def bs (d : Candidate) (K : ℝ) (v : Word) : Steps := (d.profile K v).moved d.x

/-- The long program of a side. -/
def lp (d : Candidate) (s : Side) : BoundaryPlan := d.plan ++ [foreverTurn s.θ s]

/-- The curve of the long program. -/
def lc (d : Candidate) (K : ℝ) (v : Word) (g : HField) (s : Side) : Curve :=
  (Outward.result (dual K) (bs d K v) (lp d s) (slitField d K g)).state.past

/-- The facts of a candidate. -/
structure Chd (K : ℝ) (S : WalkTests) (v : Word) (g : HField) (d : Candidate) : Prop where
  e : d.e = pole
  val : d.valid K v
  av : d.available K v g
  cmp : N47_2Fin.comparison d K v Complex.I g
  tst : ∀ s, slitField d K g ∈ S (bs d K v) (lp d s)
  res : ∀ s, lc d K v g s = (d.slit K v g).state.past.join ((d.walks K v g s).map (d.slit K v g).state.chart)
  st : N42_1Fin.St (dual K) (bs d K v) d.plan (d.slit K v g)
  beg : ∀ s, (lc d K v g s).start = pt 0
  fin : ∀ s, (lc d K v g s).finish = pole
  sub : ∀ s, (lc d K v g s).trace ⊆ closure half
  smp : ∀ s, (lc d K v g s).Simple
  dn : (d.slit K v g).state.done = false
  slt : N47_2Fin.Slit (d.slit K v g) (d.walks K v g)

variable {K : ℝ} {v : Word} {d : Candidate} {S : WalkTests}

theorem lp_angles (hd : d.valid K v) (s : Side) : ∀ i ∈ lp d s, |i.θ| ≤ π / 2 := fun i hi =>
  (List.mem_append.1 hi).elim (plan_angles hd i) fun h => by rw [List.mem_singleton.1 h]; exact abs_θ s

theorem lp_valid (hd : d.valid K v) (s : Side) : (lp d s).valid :=
  plan_valid (by simp [lp]) (fun i hi => (List.mem_append.1 hi).elim (hd.2.2.1.1.2.1 i) fun h => by
    rw [List.mem_singleton.1 h]; exact forever_valid _ _) (lp_angles hd s)

theorem bs_valid (d : Candidate) (K : ℝ) (v : Word) : (bs d K v).valid := moved_valid (profile_valid d K v) d.x

theorem lp_permits (hK : 4 < K) (hv : N72_2Fin.Ch.Leg d v) (hd : d.valid K v) (s : Side) : (bs d K v).permits (dual K) (lp d s) :=
  profile_permits hK hv hd (lp_angles hd s)

/-- The long program is the program of the candidate and its restart. -/
def Rsp (d : Candidate) (K : ℝ) (v : Word) (s : Side) (h : HField) : Prop :=
  let C := Outward.result (dual K) (bs d K v) d.plan h
  C.state.done = false → (Outward.result (dual K) (bs d K v) (lp d s) h).state.past =
    C.state.past.join ((Outward.result (dual K) (C.stepMean (dual K)) [foreverTurn s.θ s] C.state.h).state.past.map C.state.chart)

/-- A candidate satisfies the facts. -/
theorem chd_ae (h42 : N72_2Fin.Open42_2L) (hK : 4 < K) (hv : N72_2Fin.Ch.Leg d v) (hd : d.valid K v) (hS : Full (dual K) S) :
    ∀ᵐ g ∂v.field K, d.available K v g → Chd K S v g d := by
  have hk := dual_flowing hK
  have h1 : ∀ s, ∀ᵐ h ∂(bs d K v).law, h ∈ S (bs d K v) (lp d s) := fun s => hS _ _ (bs_valid d K v) (lp_valid hd s) (lp_permits hK hv hd s)
  have h2 := fun s => restart_ae hk (bs_valid d K v) hd.2.2.1.1 (lp_valid hd s) (lp_permits hK hv hd s)
  have h3 := fun s => ae_path hk (bs_valid d K v) (lp_valid hd s) (lp_permits hK hv hd s)
  have key : ∀ᵐ h ∂(bs d K v).law, ∀ s, h ∈ S (bs d K v) (lp d s) ∧ Path (dual K) (bs d K v) (lp d s) h ∧
      Rsp d K v s h :=
    ae_all_iff.2 fun s => (h1 s).and ((h3 s).and (h2 s))
  have h4 := ae_path hk (bs_valid d K v) hd.2.2.1.1 (profile_permits hK hv hd (plan_angles hd))
  filter_upwards [word_facts h42 hK hv N72_2Fin.I_mem hd, slit_ae hK hv hd key, slit_ae hK hv hd h4, N72_2Fin.Ch.slitStep K v d hK hv hd] with g a1 a2 a3 a4 ha
  have hst : N42_1Fin.St (dual K) (bs d K v) d.plan (d.slit K v g) := by
    show N42_1Fin.St _ _ _ (Outward.result (dual K) (bs d K v) d.plan (slitField d K g))
    rw [result_eq hk hd.2.2.1.1.2.2 a3]; exact a3.st _
  have hl : (d.slit K v g).state.done = false := by
    by_contra hn
    rw [Bool.not_eq_false] at hn
    have h2 : (d.slit K v g).state.past.finish ∈ half := ha.1
    rw [hst.dead hn] at h2
    obtain ⟨z, -, h2⟩ := h2
    exact OnePoint.coe_ne_infty z h2
  have hw := fun s => works_of hk (bs_valid d K v) (lp_valid hd s) (a2 s).2.1
  have hf : ∀ s, (lc d K v g s).finish = pole := fun s => (hw s).2.2.2.2.2.1 ⟨foreverTurn s.θ s, by simp [lp], fun _ _ => rfl, fun _ _ => rfl⟩
  exact ⟨hv.2, hd, ha, (a1 ha).1, fun s => (a2 s).1, fun s => (a2 s).2.2 hl, hst, fun s => (hw s).2.1, hf, fun s => (hw s).2.2.1, fun s =>
    (hw s).2.2.2.1 ⟨_, ⟨0, ⟨le_rfl, zero_le_one⟩, (hw s).2.1⟩, _, ⟨1, ⟨zero_le_one, le_rfl⟩, hf s⟩, (OnePoint.infty_ne_coe _).symm⟩, hl, a4 ha⟩

/-- The frame of a candidate for the pole. -/
def fr (x : ℝ) : SphereMap := exchange ∘ translate (x : ℂ)

theorem turn_fr (x : ℝ) : N47_2Fin.Turn (fr x) := N47_2Fin.turn_exchange.comp (N47_2Fin.turn_translate x)

/-- The place of the tip on the chord. -/
def tp (d : Candidate) (K : ℝ) (v : Word) (g : HField) : Sph := fr d.x (d.slit K v g).state.past.finish

theorem Chd.tp_mem {g : HField} (h : Chd K S v g d) : tp d K v g ∈ half := (turn_fr d.x).maps h.slt.tip

theorem Chd.tip_eq {g : HField} (h : Chd K S v g d) : d.tip K v Complex.I g = N72_2Fin.round (tp d K v g) := by
  rw [N72_2Fin.round_eq (subset_closure h.tp_mem)]
  show roundIn Complex.I ((if d.e = pole then id else _) _) = _
  rw [ite_eq_left h.e]; rfl

/-- The curve of the candidate in the disc. -/
theorem Chd.bd_eq {g : HField} (h : Chd K S v g d) (hY : (graphPath K v g).trace ⊆ closure half) :
    N47_2Fin.boundary d K v Complex.I g = (graphPath K v g).map N72_2Fin.round := by
  show (N47_2Fin.targetBranch K v d.e g).map (roundIn Complex.I) = _
  rw [branch_eq h.e]; exact N72_2Fin.map_round hY

theorem Chd.tp_on {g : HField} (h : Chd K S v g d) (hY : (graphPath K v g).trace ⊆ closure half) : tp d K v g ∈ (graphPath K v g).trace := by
  have h1 := h.cmp.1.2.2.1
  have h2 : ((d.slit K v g).state.past.map (d.place Complex.I)).finish = d.tip K v Complex.I g :=
    (N7_4Fin.map_facts' ((N47_2Fin.placeStep d Complex.I N72_2Fin.I_mem (N72_2Fin.Ch.pole_front h.e) (by rw [h.e]; exact OnePoint.infty_ne_coe _)).1.mono h.st.tame.sub)).2.1
  rw [h2, h.tip_eq] at h1
  rw [h.bd_eq hY, N72_2Fin.traceH] at h1
  obtain ⟨y, hy, he⟩ := h1
  rwa [← N72_2Fin.round.injective he]

/-- **Candidates with these facts are dense on the chord.** -/
theorem chord_ae (h42 : N72_2Fin.Open42_2L) (hK : 4 < K) (hv : v.legal) (hS : Full (dual K) S) :
    ∀ᵐ g ∂v.field K, (graphPath K v g).start = pt 0 ∧ (graphPath K v g).trace ⊆ closure half ∧ ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 →
      ∃ d, Chd K S v g d ∧ (graphPath K v g).firstTime {tp d K v g} ∈ Ioo a b := by
  have hK0 : 0 < K := by linarith
  obtain ⟨B, hBc, hB, hBd⟩ := N72_2Fin.Ch.tipStep h42 K v Complex.I pole hK hv N72_2Fin.I_mem rfl (OnePoint.infty_ne_coe _)
  have e1 : ∀ᵐ g ∂v.field K, ∀ d ∈ B, d.available K v g → Chd K S v g d :=
    (ae_ball_iff hBc).2 fun d hd => chd_ae h42 hK ⟨hv, (hB d hd).1⟩ (hB d hd).2 hS
  filter_upwards [N49_3Fin.graph_side hK0 hv, hBd, e1] with g ⟨g2, _, g3⟩ g4 g5
  refine ⟨g2, g3, fun a b ha hab hb => ?_⟩
  obtain ⟨α, hα⟩ := N72_2Fin.seenH N72_2Fin.round (graphPath K v g)
  have haI : a ∈ unitInterval := ⟨ha, hab.le.trans hb⟩
  have hbI : b ∈ unitInterval := ⟨ha.trans hab.le, hb⟩
  obtain ⟨d, hd, hav, hft⟩ := g4 (α a) (α b) (hα.mem haI).1 (hα.mono haI hbI hab) (hα.mem hbI).2
  have hc := g5 d hd hav
  rw [branch_eq rfl, N72_2Fin.map_round g3, hc.tip_eq] at hft
  have ht := hc.tp_on g3
  rw [hα.first ht] at hft
  have hτ := N4_1.firstTime_mem (graphPath K v g) {tp d K v g}
  exact ⟨d, hc, (hα.mono.lt_iff_lt haI hτ).1 hft.1, (hα.mono.lt_iff_lt hτ hbI).1 hft.2⟩

end IGBlueprint.Lib.N72_5Fin
