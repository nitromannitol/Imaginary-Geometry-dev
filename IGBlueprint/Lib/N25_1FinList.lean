import IGBlueprint.Lib.N25_1FinReplay

/-!
# Node 25.1: replaying a schedule inside a window

The induction over the requests of a schedule (`replay`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace
open scoped Real ENNReal Classical

namespace IGBlueprint.Lib.N25_1Fin

open N22_1Fin N30_2Rec N30_2Meas

variable {X : Type} [MeasurableSpace X] {p : Seed} {U O : Window} {n l : ℕ} {z : Fin n → ℂ}
  {g : X → Fin n → Ray} {s : X → Schedule n l} {W : Fin n → ℕ → Window}

/-- The hypotheses of the replay. -/
structure Rules (p : Seed) (U O : Window) (z : Fin n → ℂ) (g : X → Fin n → Ray)
    (s : X → Schedule n l) (W : Fin n → ℕ → Window) : Prop where
  rg : ∀ x i, Rg p (around U (z i)) (g x i)
  wins : ∀ i, z i ∈ points O → Wins O (z i) (W i)
  inside : ∀ i, z i ∈ points O → ∀ k, insideCompactly (W i k) (around U (z i))
  meas : ∀ i, z i ∈ points O → ∀ k, Measurable fun x => Ray.stop (around U (z i)) (W i k) (g x i)
  valid : ∀ x j, (s x j).atCut.valid (around U (z (s x j).label)) (g x (s x j).label)
  label : ∀ j : Fin l, ∃ f : Reports n → Fin n × Bool, Measurable f ∧ ∀ x,
    f (Request.report U z (g x) ((List.ofFn (s x)).take j) .all) =
      ((s x j).label, decide ((s x j).atCut = .seed))
  time : ∀ (j : Fin l) (q : ℚ), ∃ B : Set (Reports n), MeasurableSet B ∧ ∀ x,
    (s x j).atCut.byTime (around U (z (s x j).label)) (g x (s x j).label) q ↔
      Request.report U z (g x) ((List.ofFn (s x)).take j ++ [⟨(s x j).label, .cut q, true⟩]) .all ∈ B

/-- The start belongs to every observed set. -/
theorem start_mem_seen {g : Ray} {z : ℂ} (hr : Rg p (around U z) g) (c : RayCut) :
    z ∈ c.pointsSeen U z g := by
  have h0 : ∀ e : PlaneRay, ∀ t, z ∈ (· + z) '' e.trace t := fun e t =>
    ⟨0, mem_insert _ _, zero_add z⟩
  rcases c with _ | t | _
  · exact mem_singleton z
  · show z ∈ (Ray.front U z g t).finiteTrace
    rw [N30_2Cpl.front_finiteTrace (hr.adm _).continuous_η (hr.adm _).tendsto]
    exact h0 _ _
  · refine mem_iUnion.2 ⟨0, ?_⟩
    rw [hr.geometry_trace]; exact h0 _ _

theorem take_succ_ofFn (s : Schedule n l) (j : Fin l) :
    (List.ofFn s).take (j + 1) = (List.ofFn s).take j ++ [s j] := by
  rw [List.take_add_one]
  congr 1
  rw [List.getElem?_ofFn]
  simp [j.2]

/-- The event that the first `j` observed sets lie in the window. -/
def inn (U O : Window) (z : Fin n → ℂ) (g : X → Fin n → Ray) (s : X → Schedule n l) (j : ℕ) : Set X :=
  {x | ∀ i : Fin l, (i : ℕ) < j → (s x i).seen U z (g x) ⊆ points O}

omit [MeasurableSpace X] in
theorem inn_succ (j : Fin l) : inn U O z g s (j + 1) =
    {x | x ∈ inn U O z g s j ∧ (s x j).seen U z (g x) ⊆ points O} := by
  ext x
  constructor
  · intro h
    exact ⟨fun i hi => h i (hi.trans j.val.lt_succ_self), h j j.val.lt_succ_self⟩
  · rintro ⟨h1, h2⟩ i hi
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | h
    · exact h1 i h
    · rw [Fin.ext h]; exact h2

/-- One step, on an event where the label and the seed flag are fixed. -/
theorem replay_step (R : Rules p U O z g s W) (j : Fin l) {D : Set X} (hD : MeasurableSet D)
    (hq : On D fun x => state U z (g x) ((List.ofFn (s x)).take j)) (i : Fin n) (b : Bool)
    (hi : ∀ x ∈ D, (s x j).label = i) (hb : ∀ x ∈ D, decide ((s x j).atCut = .seed) = b) :
    MeasurableSet {x | x ∈ D ∧ (s x j).seen U z (g x) ⊆ points O} ∧
      On {x | x ∈ D ∧ (s x j).seen U z (g x) ⊆ points O} fun x =>
        state U z (g x) ((List.ofFn (s x)).take (j + 1)) := by
  -- the start has to lie in the window
  by_cases hzi : z i ∈ points O
  swap
  · have : {x | x ∈ D ∧ (s x j).seen U z (g x) ⊆ points O} = ∅ := by
      refine eq_empty_of_forall_notMem fun x hx => hzi ?_
      have h1 := start_mem_seen (R.rg x (s x j).label) (s x j).atCut
      have h2 := hx.2 h1
      rwa [hi x hx.1] at h2
    rw [this]
    exact ⟨MeasurableSet.empty, On.of_sets fun B _ => by simp⟩
  have hred : ∀ {A : Set X}, A ⊆ D → On A (fun x => en U z (g x) (s x j)) →
      On A fun x => state U z (g x) ((List.ofFn (s x)).take (j + 1)) := fun hA h =>
    (((hq.mono hA).prodMk h).comp (measurable_upd U)).congr fun x _ => by
      rw [take_succ_ofFn, state_append]
  cases b with
  | true =>
    have hs : ∀ x ∈ D, (s x j).atCut = .seed := fun x hx => of_decide_eq_true (hb x hx)
    have : {x | x ∈ D ∧ (s x j).seen U z (g x) ⊆ points O} = D := by
      ext x
      refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
      unfold Request.seen
      rw [hs x h, hi x h]
      exact singleton_subset_iff.2 hzi
    rw [this]
    refine ⟨hD, hred subset_rfl ?_⟩
    refine (On.of (measurable_const (a := ((i, .seed, default, 0) : En n)))).congr fun x hx => ?_
    unfold en
    rw [hs x hx, hi x hx]
    simp
  | false =>
    have hs : ∀ x ∈ D, (s x j).atCut ≠ .seed := fun x hx => of_decide_eq_false (hb x hx)
    have hr := fun x => R.rg x i
    have hT := measurable_T hr (R.wins i hzi) (R.inside i hzi) (R.meas i hzi)
    have key := step_cut hr (R.wins i hzi) (R.inside i hzi) (R.meas i hzi) hD
      (c := fun x => (s x j).atCut) hs (fun x hx => by
        have := R.valid x j
        rwa [hi x hx] at this) fun q k => by
      obtain ⟨B, hB, hBx⟩ := R.time j q
      let D' : Set X := {x | x ∈ D ∧
        (q : ℝ) ≤ (Ray.stop (around U (z i)) (W i k) (g x i)).exitTime (W i k)}
      have hD' : MeasurableSet D' := hD.inter (measurableSet_le measurable_const (hT k))
      have h1 := on_cut (D := D') hr (R.wins i hzi) (R.inside i hzi) (R.meas i hzi) k
        (On.of (measurable_const (a := (q : ℝ)))) fun x hx => hx.2
      have h2 : On D' fun x => en U z (g x) ⟨i, .cut q, true⟩ := by
        refine (On.of (measurable_const (a := (i, RayCut.cut q)))).prodMk h1 |>.comp
          (k := fun a : (Fin n × RayCut) × Ray × ℤ => (a.1.1, a.1.2, a.2)) ?_ |>.congr fun x _ => ?_
        · exact (measurable_fst.comp measurable_fst).prodMk
            ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
        · unfold en; simp [Request.index]
      have h3 := (((hq.mono fun x hx => hx.1).prodMk h2).comp (measurable_upd U)).comp
        measurable_fst
      convert h3.inter hD' hB using 1
      ext x
      constructor
      · rintro ⟨hx, hxT, hby⟩
        refine ⟨⟨hx, hxT⟩, ?_⟩
        have h4 := hBx x
        rw [hi x hx, report_append] at h4
        exact h4.1 hby
      · rintro ⟨⟨hx, hxT⟩, hxB⟩
        have h4 := hBx x
        rw [hi x hx, report_append] at h4
        exact ⟨hx, hxT, h4.2 hxB⟩
    have hset : {x | x ∈ D ∧ (s x j).seen U z (g x) ⊆ points O} =
        {x | x ∈ D ∧ (s x j).atCut.pointsSeen U (z i) (g x i) ⊆ points O} := by
      ext x
      refine and_congr_right fun hx => ?_
      unfold Request.seen
      rw [hi x hx]
    rw [hset]
    refine ⟨key.1, hred (fun x hx => hx.1) ?_⟩
    refine ((On.of (measurable_const (a := i))).prodMk key.2).congr fun x hx => ?_
    unfold en Request.index
    rw [ite_eq_right (hs x hx.1), ite_eq_right (hs x hx.1), hi x hx.1]

/-- **The replay.** -/
theorem replay (R : Rules p U O z g s W) : ∀ j ≤ l, MeasurableSet (inn U O z g s j) ∧
    On (inn U O z g s j) fun x => state U z (g x) ((List.ofFn (s x)).take j) := by
  intro j
  induction j with
  | zero =>
    intro _
    have : inn U O z g s 0 = univ := eq_univ_of_forall fun x i hi => absurd hi (Nat.not_lt_zero _)
    rw [this]
    refine ⟨MeasurableSet.univ, (On.of (measurable_const
      (a := (([], 0, true) : St n)))).congr fun x _ => ?_⟩
    unfold state Request.report Request.origin
    simp
  | succ j ih =>
    intro hj
    obtain ⟨h1, h2⟩ := ih (Nat.le_of_succ_le hj)
    let J : Fin l := ⟨j, hj⟩
    obtain ⟨f, hf, hfx⟩ := R.label J
    let D : Fin n × Bool → Set X := fun a => {x | x ∈ inn U O z g s j ∧
      f (state U z (g x) ((List.ofFn (s x)).take j)).1 ∈ ({a} : Set (Fin n × Bool))}
    have hDm : ∀ a, MeasurableSet (D a) := fun a =>
      ((h2.comp measurable_fst).comp hf).inter h1 (measurableSet_singleton a)
    have hDx : ∀ a, ∀ x ∈ D a, ((s x J).label, decide ((s x J).atCut = .seed)) = a := fun a x hx =>
      (hfx x).symm.trans hx.2
    have hstep := fun a : Fin n × Bool => replay_step R J (hDm a) (h2.mono fun x hx => hx.1) a.1 a.2
      (fun x hx => congrArg Prod.fst (hDx a x hx)) (fun x hx => congrArg Prod.snd (hDx a x hx))
    have hU : inn U O z g s (j + 1) =
        ⋃ a, {x | x ∈ D a ∧ (s x J).seen U z (g x) ⊆ points O} := by
      rw [show inn U O z g s (j + 1) = _ from inn_succ J]
      ext x
      simp only [mem_iUnion]
      constructor
      · rintro ⟨hx, hs⟩
        exact ⟨_, ⟨hx, rfl⟩, hs⟩
      · rintro ⟨a, hx, hs⟩
        exact ⟨hx.1, hs⟩
    rw [hU]
    exact ⟨MeasurableSet.iUnion fun a => (hstep a).1,
      On.iUnion (fun a => (hstep a).1) fun a => (hstep a).2⟩

end IGBlueprint.Lib.N25_1Fin
