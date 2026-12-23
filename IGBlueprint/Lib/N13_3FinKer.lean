import IGBlueprint.Lib.N13_3FinBase
import IGBlueprint.Lib.N13_3FinGeo
import IGBlueprint.Lib.N9_4FinBal

/-!
# Node 13.3: the kernels

The reference law of a path given its end segments, without and with shields, the law of the shields of a path, and
the two densities, as functions of the path and the shields, defined everywhere and measurable.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical ProbabilityTheory

namespace IGBlueprint.Lib.N13_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N7_3Fin IGBlueprint.Lib.N9_4Fin IGBlueprint.Lib.N13_1Fin

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

variable {k n : ℝ} {p : Profile}

/-- The channel of the shields. -/
abbrev ch (s : Shields) : Channel := some s

/-- The middle paths. -/
def Md : Set Curve := {x | Middle x}

theorem good_none : whole.good := fun _ h => by cases h
theorem good_gp {w : Curve × Shields} (h : w ∈ GP) : (ch w.2).good := fun _ ht => by cases ht; exact gp_usable h

theorem adm_none {x : Curve} (hx : Middle x) (hn : 0 < n) : whole.admitted (takeStubs n x) n x :=
  ⟨good_none, stubs_inside hx hx.2.2 hn, hx, hx.2.2, rfl⟩

theorem adm_gp {w : Curve × Shields} (h : w ∈ GP) (hn : 0 < n) : (ch w.2).admitted (takeStubs n w.1) n w.1 :=
  ⟨good_gp h, stubs_inside (gp_middle h) (gp_sub h) hn, gp_middle h, gp_sub h, rfl⟩

/-- Converging shields. -/
theorem appr {z : ℕ → Curve × Shields} {w : Curve × Shields} (h : Tendsto z atTop (𝓝 w)) :
    (ch w.2).approaches fun i => ch (z i).2 :=
  ⟨fun i => (z i).2, .of_forall fun _ => rfl,
    (CurveMeas.directedLimit_iff _ _).2 (((continuous_fst.comp continuous_snd).tendsto _).comp h),
    (CurveMeas.directedLimit_iff _ _).2 (((continuous_snd.comp continuous_snd).tendsto _).comp h)⟩

/-- Paths with their end segments. -/
def D1 (n : ℝ) : Set (StubPair × Curve) := {z | Middle z.2 ∧ takeStubs n z.2 = z.1}
def D2 (n : ℝ) : Set (StubPair × (Curve × Shields)) := {z | z.2 ∈ GP ∧ takeStubs n z.2.1 = z.1}

theorem measurableSet_d1 : MeasurableSet (D1 n) :=
  (measurable_snd measurableSet_middle).inter
    (measurableSet_eq_fun ((measurable_stubs n).comp measurable_snd) measurable_fst)

theorem measurableSet_d2 : MeasurableSet (D2 n) :=
  (measurable_snd measurableSet_gp).inter
    (measurableSet_eq_fun ((measurable_stubs n).comp (measurable_fst.comp measurable_snd)) measurable_fst)

theorem exists_kb (hk : ordinary k) (hp : p.valid) (hw : p.one = none) (hn : 0 < n) : ∃ κ : Kernel Curve Curve,
    ∀ x, κ x = if x ∈ Md then whole.base k (takeStubs n x) else Measure.dirac x := by
  have h := meas_ind (measurableSet_d1 (n := n)) (κ := fun z => whole.base k z.1)
    (fun z hz => by
      have h1 := (adm_none hz.1 hn).2.1
      rw [hz.2] at h1
      exact (part_two good_none hp hw hk h1).2.1)
    (fun x a hx ha hl g hg => by
      have e : ∀ {z : StubPair × Curve}, z ∈ D1 n → z.1.inside whole.region n := fun {z} hz => by
        rw [← hz.2]; exact (adm_none hz.1 hn).2.1
      exact base_lim hk good_none (fun _ => good_none) (approaches_self whole) (fun i => (hx i).1) ha.1
        (fun i => (hx i).1.2.2) ha.1.2.2 ((continuous_snd.tendsto _).comp hl) (fun i => e (hx i)) (e ha)
        ((continuous_fst.tendsto _).comp hl) hg)
    measurable_snd
  have h2 := h.comp ((measurable_stubs n).prodMk measurable_id)
  refine ⟨⟨_, h2⟩, fun x => ?_⟩
  show (if (takeStubs n x, x) ∈ D1 n then _ else _) = _
  by_cases hx : x ∈ Md
  · rw [ite_eq_left hx, ite_eq_left ⟨hx, rfl⟩]
  · rw [ite_eq_right hx, ite_eq_right fun h => hx h.1]; rfl

theorem exists_kg (hk : ordinary k) (hp : p.valid) (hw : p.one = none) (hn : 0 < n) :
    ∃ κ : Kernel (Curve × Shields) Curve,
      ∀ w, κ w = if w ∈ GP then (ch w.2).base k (takeStubs n w.1) else Measure.dirac w.1 := by
  have e : ∀ {z : StubPair × (Curve × Shields)}, z ∈ D2 n → z.1.inside (ch z.2.2).region n := fun {z} hz => by
    rw [← hz.2]; exact (adm_gp hz.1 hn).2.1
  have h := meas_ind (measurableSet_d2 (n := n)) (κ := fun z => (ch z.2.2).base k z.1)
    (fun z hz => (part_two (good_gp hz.1) hp hw hk (e hz)).2.1)
    (fun x a hx ha hl g hg => base_lim hk (good_gp ha.1) (fun i => good_gp (hx i).1)
        (appr ((continuous_snd.tendsto _).comp hl)) (fun i => gp_middle (hx i).1) (gp_middle ha.1)
        (fun i => gp_sub (hx i).1) (gp_sub ha.1) (((continuous_fst.comp continuous_snd).tendsto _).comp hl)
        (fun i => e (hx i)) (e ha) ((continuous_fst.tendsto _).comp hl) hg)
    (measurable_fst.comp measurable_snd)
  have h2 := h.comp (((measurable_stubs n).comp measurable_fst).prodMk measurable_id)
  refine ⟨⟨_, h2⟩, fun x => ?_⟩
  show (if (takeStubs n x.1, x) ∈ D2 n then _ else _) = _
  by_cases hx : x ∈ GP
  · rw [ite_eq_left hx, ite_eq_left ⟨hx, rfl⟩]; rfl
  · rw [ite_eq_right hx, ite_eq_right fun h => hx h.1]; rfl

/-- The density without shields. -/
def fa (k n : ℝ) (p : Profile) (x : Curve) : ℝ := if x ∈ Md then whole.density p k (takeStubs n x) x else 1
/-- The density with shields. -/
def fb (k n : ℝ) (p : Profile) (w : Curve × Shields) : ℝ :=
  if w ∈ GP then (ch w.2).density p k (takeStubs n w.1) w.1 else 1

theorem fa_pos (hp : p.valid) (hw : p.one = none) (hn : 0 < n) (x : Curve) : 0 < fa k n p x := by
  unfold fa; split_ifs with h
  · exact dens_pos hp hw k (adm_none h hn)
  · exact one_pos

theorem fb_pos (hp : p.valid) (hw : p.one = none) (hn : 0 < n) (w : Curve × Shields) : 0 < fb k n p w := by
  unfold fb; split_ifs with h
  · exact dens_pos hp hw k (adm_gp h hn)
  · exact one_pos

theorem measurable_fa (hp : p.valid) (hw : p.one = none) (hn : 0 < n) : Measurable (fa k n p) := by
  have h := meas_real (measurableSet_d1 (n := n)) (f := fun z => whole.density p k z.1 z.2)
    (fun x a hx ha hl => by
      have e : ∀ {z : StubPair × Curve}, z ∈ D1 n → whole.admitted z.1 n z.2 := fun {z} hz => by
        have := adm_none hz.1 hn; rwa [hz.2] at this
      exact (dens_lim hp hw k (e ha) (U := fun _ => whole) (fun i => e (hx i)) (approaches_self whole)
        (((continuous_fst.comp continuous_fst).tendsto _).comp hl)
        (((continuous_snd.comp continuous_fst).tendsto _).comp hl) ((continuous_snd.tendsto _).comp hl)).2) 1
  convert h.comp ((measurable_stubs n).prodMk measurable_id) using 1
  funext x
  symm
  show (if (takeStubs n x, x) ∈ D1 n then _ else _) = fa k n p x
  unfold fa
  by_cases hx : x ∈ Md
  · rw [ite_eq_left hx, ite_eq_left ⟨hx, rfl⟩]; rfl
  · rw [ite_eq_right hx, ite_eq_right fun h => hx h.1]

theorem measurable_fb (hp : p.valid) (hw : p.one = none) (hn : 0 < n) : Measurable (fb k n p) := by
  have h := meas_real (measurableSet_d2 (n := n)) (f := fun z => (ch z.2.2).density p k z.1 z.2.1)
    (fun x a hx ha hl => by
      have e : ∀ {z : StubPair × (Curve × Shields)}, z ∈ D2 n → (ch z.2.2).admitted z.1 n z.2.1 := fun {z} hz => by
        have := adm_gp hz.1 hn; rwa [hz.2] at this
      exact (dens_lim hp hw k (e ha) (U := fun i => ch (x i).2.2) (fun i => e (hx i))
        (appr ((continuous_snd.tendsto _).comp hl))
        (((continuous_fst.comp continuous_fst).tendsto _).comp hl)
        (((continuous_snd.comp continuous_fst).tendsto _).comp hl)
        (((continuous_fst.comp continuous_snd).tendsto _).comp hl)).2) 1
  convert h.comp (((measurable_stubs n).comp measurable_fst).prodMk measurable_id) using 1
  funext x
  symm
  show (if (takeStubs n x.1, x) ∈ D2 n then _ else _) = fb k n p x
  unfold fb
  by_cases hx : x ∈ GP
  · rw [ite_eq_left hx, ite_eq_left ⟨hx, rfl⟩]; rfl
  · rw [ite_eq_right hx, ite_eq_right fun h => hx h.1]

/-- **The law of the shield is weakly continuous.** -/
theorem shl_lim (hk : ordinary k) (hp : p.valid) (s : Side) {x : ℕ → Curve} {a : Curve} (hx : ∀ i, Middle (x i))
    (ha : Middle a) (hl : Tendsto x atTop (𝓝 a)) {g : Curve → ℝ} (hg : LipT g) :
    Tendsto (fun i => ∫ c, g c ∂shieldLaw k s (p.wall s) (x i)) atTop (𝓝 (∫ c, g c ∂shieldLaw k s (p.wall s) a)) := by
  obtain ⟨⟨K, hK⟩, C, hC⟩ := hg
  have e : ∀ M, ∫ c, g c ∂shieldLaw k s (p.wall s) M = ∫ W, g (shield W) ∂bufferedWalks k s (p.wall s) M :=
    fun M => integral_map N8_1Fin.measurable_shield.aemeasurable hK.continuous.measurable.aestronglyMeasurable
  simp only [e]
  have p1 := fun i => ((fam hk).safe s (p.wall s) (x i) (hp.1 _) (hx i)).1
  have p2 := ((fam hk).safe s (p.wall s) a (hp.1 _) ha).1
  have hc : Continuous fun W : WalkPair => g (shield W) :=
    hK.continuous.comp (N8_1Fin.continuous_shield.comp continuous_snd)
  exact weak_good (G := univ) (fun g hg => buf_lim ((fam hk).base s) hk (hp.1 _) hl hx ha hg)
    (fun _ => .of_forall fun _ => mem_univ _) (.of_forall fun _ => mem_univ _) hc.continuousOn (C := C) fun W _ => hC _

/-- The law of the shield on one side as a kernel. -/
theorem exists_kl (hk : ordinary k) (hp : p.valid) (s : Side) : ∃ κ : Kernel Curve Curve,
    ∀ x, κ x = if x ∈ Md then shieldLaw k s (p.wall s) x else Measure.dirac x :=
  ⟨⟨_, meas_ind (J := Md) measurableSet_middle (κ := shieldLaw k s (p.wall s))
    (fun _ hx => (shl_facts hk (hp.1 s) s hx).1)
    (fun _ _ hx ha hl _ hg => shl_lim hk hp s hx ha hl hg) measurable_id⟩, fun _ => rfl⟩

end IGBlueprint.Lib.N13_3Fin
