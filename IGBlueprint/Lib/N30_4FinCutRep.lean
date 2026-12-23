import IGBlueprint.Lib.N25_1FinList
import IGBlueprint.Lib.N22_1FinCap

/-!
# Node 30.4, `CutRead`: replaying a schedule with one ray read up to a time

`replayC`: the rays of all labels but `i₀` are read inside `O`; the ray of the label `i₀` is read up to the time `q`. Then
the state of the requests is measurable on the event that the pieces of the other labels lie in `O` and the cuts of the
label `i₀` come before `q`. Complete rays are allowed: before `q` they are told apart from cuts by the life of the ray.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace
open scoped Real ENNReal Classical

namespace IGBlueprint.Lib.N30_4FinCut
open IGBlueprint IGBlueprint.Lib N22_1Fin N25_1Fin N30_2Rec N30_2Meas

section One

variable {X : Type} [MeasurableSpace X] {p : Seed} {V : Window} {g : X → Ray} {q : ℝ}

/-- Exits of successive windows are strictly ordered. -/
theorem endTime_lt {γ : Ray} (h : Rg p V γ) (m : ℕ) : Ray.endTime V γ m < Ray.endTime V γ (m + 1) := by
  have e : ∀ m, Ray.stop V (exhauster V m) γ = γ m := fun m => by
    rw [h.stop_eq (h.ex.1 m).1.1 (h.ex.1 m).1.2.2 (n := m) subset_rfl]
    exact (h.cons m).1.2.2
  have h1 := h.lt_exit (h.ex.1 m).1.1 (h.ex.1 (m + 1)).1.2.2 (h.ex.1 m).2.2
  rw [e, e] at h1
  exact h1

/-- The own ray at times before `q`. -/
theorem on_own (hr : ∀ x, Rg p V (g x)) (hm : ∀ m, Measurable fun x => (g x m).absolute q) {D : Set X} {τ : X → ℝ}
    (hτ : On D τ) (hle : ∀ x ∈ D, τ x ≤ q) :
    On D fun x => ((RayCut.cut (τ x)).sample (g x), (RayCut.cut (τ x)).index V (g x)) := by
  have h1 : ∀ m, On D fun x => (g x m).absolute (τ x) := fun m =>
    (On.absolute (On.of (hm m)) (fun x _ => good_absolute ((hr x).adm m).good q) hτ).congr fun x hx =>
      (absolute_absolute (g x m) (hle x hx)).symm
  refine On.prodMk (on_pi h1) ?_
  refine (((h1 0).prodMk hτ).comp (measurable_idxv.comp measurable_evalU)).congr fun x _ => ?_
  have hg' := good_absolute ((hr x).adm 0).good (τ x)
  show (g x 0).index (min (τ x) ((g x 0).exitTime (exhauster V 0))) = _
  rw [index_baseTime ((hr x).cons 0).1.2.2, index_eq_idxv]
  show _ = idxv (evalU ((g x 0).absolute (τ x), τ x))
  unfold evalU
  rw [ite_eq_left (show Cont ((g x 0).absolute (τ x)) from ⟨hg'.1, hg'.2.1⟩)]
  show _ = idxv ((g x 0).U (min (τ x) (τ x)))
  rw [min_self]

/-- The life of the own ray beyond a time before `q` is read from the ray up to `q`. -/
theorem meas_alive (hr : ∀ x, Rg p V (g x)) (hm : ∀ m, Measurable fun x => (g x m).absolute q) {t : ℝ} (ht : t ≤ q) :
    MeasurableSet {x | ∃ m, t < Ray.endTime V (g x) m} := by
  have : {x | ∃ m, t < Ray.endTime V (g x) m} =
      ⋃ m, {x | ((g x m).absolute q).η t ∈ points (exhauster V m)} := by
    ext x
    simp only [mem_ofPred_eq, mem_iUnion]
    refine exists_congr fun m => ?_
    have h1 : ((g x m).absolute q).η t = (g x m).η t := by
      show (g x m).η (min q t) = _
      rw [min_eq_right ht]
    rw [h1, ← not_iff_not, not_lt]
    exact ((hr x).adm m).exit_le_iff t
  rw [this]
  exact MeasurableSet.iUnion fun m => ((N22_1Fin.measurable_rayη t).comp (hm m)) (exhauster V m).isOpen.measurableSet

/-- **One request of the own ray that is not a seed.** -/
theorem step_own (hr : ∀ x, Rg p V (g x)) (hm : ∀ m, Measurable fun x => (g x m).absolute q)
    {D : Set X} {c : X → RayCut} (hc : ∀ x ∈ D, c x ≠ .seed) (hv : ∀ x ∈ D, (c x).valid V (g x))
    (hq : ∀ s : ℚ, (s : ℝ) < q → MeasurableSet {x | x ∈ D ∧ (c x).byTime V (g x) s}) :
    MeasurableSet {x | x ∈ D ∧ ∃ t < q, c x = .cut t} ∧ On {x | x ∈ D ∧ ∃ t < q, c x = .cut t} fun x =>
      (c x, (c x).sample (g x), (c x).index V (g x)) := by
  let H : ℚ → Set X := fun s => {x | (x ∈ D ∧ (c x).byTime V (g x) s) ∧ ∃ m, (s : ℝ) < Ray.endTime V (g x) m}
  have hH : ∀ s : ℚ, (s : ℝ) < q → MeasurableSet (H s) := fun s hs => (hq s hs).inter (meas_alive hr hm hs.le)
  have h1 : ∀ s x, x ∈ H s → ∃ t ≤ (s : ℝ), c x = .cut t := by
    rintro s x ⟨⟨hxD, hb⟩, m, hsm⟩
    rcases h : c x with _ | t | _
    · exact absurd h (hc x hxD)
    · rw [h] at hb; exact ⟨t, hb, rfl⟩
    · rw [h] at hb; exact absurd ⟨m, hsm.le⟩ hb
  have h2 : ∀ x t a, x ∈ D → c x = .cut t → t < a → ∃ s : ℚ, (s : ℝ) < a ∧ x ∈ H s := by
    intro x t a hx h hta
    have h3 := hv x hx
    rw [h] at h3
    obtain ⟨m, hm'⟩ := h3
    obtain ⟨s, h4, h5⟩ := exists_rat_btwn (lt_min hta (hm'.trans_lt (endTime_lt (hr x) m)))
    exact ⟨s, h5.trans_le (min_le_left _ _), ⟨hx, by rw [h]; exact h4.le⟩, m + 1, h5.trans_le (min_le_right _ _)⟩
  let E : Set X := {x | x ∈ D ∧ ∃ t < q, c x = .cut t}
  have key : ∀ a : ℝ, {x | x ∈ E ∧ tcv (c x) < a} = ⋃ s : {s : ℚ // (s : ℝ) < min a q}, H s.1 := by
    intro a
    ext x
    constructor
    · rintro ⟨⟨hx, t, htq, h⟩, ha⟩
      rw [h] at ha
      obtain ⟨s, h3, h4⟩ := h2 x t (min a q) hx h (lt_min ha htq)
      exact mem_iUnion.2 ⟨⟨s, h3⟩, h4⟩
    · intro hx
      obtain ⟨⟨s, hs⟩, hx⟩ := mem_iUnion.1 hx
      obtain ⟨t, hts, h⟩ := h1 s x hx
      have h3 := hts.trans_lt hs
      refine ⟨⟨hx.1.1, t, h3.trans_le (min_le_right _ _), h⟩, ?_⟩
      rw [h]; exact h3.trans_le (min_le_left _ _)
  have hkm : ∀ a : ℝ, MeasurableSet {x | x ∈ E ∧ tcv (c x) < a} := fun a => by
    rw [key]
    exact MeasurableSet.iUnion fun s => hH s.1 (s.2.trans_le (min_le_right _ _))
  have hE : MeasurableSet E := by
    convert hkm q using 1
    ext x
    refine ⟨fun h => ⟨h, ?_⟩, fun h => h.1⟩
    obtain ⟨-, t, ht, h⟩ := h
    rw [h]; exact ht
  have hτ : On E fun x => tcv (c x) := On.of_lt hkm
  refine ⟨hE, ?_⟩
  refine ((hτ.comp measurable_cutOf).prodMk (on_own hr hm hτ fun x hx => ?_)).congr fun x hx => ?_
  · obtain ⟨-, t, ht, h⟩ := hx
    rw [h]; exact ht.le
  · obtain ⟨-, t, ht, h⟩ := hx
    rw [h]; rfl

end One

variable {X : Type} [MeasurableSpace X] {p : Seed} {U O : Window} {n l : ℕ} {z : Fin n → ℂ}
  {g : X → Fin n → Ray} {s : X → Schedule n l} {W : Fin n → ℕ → Window} {i₀ : Fin n} {q : ℝ}

/-- The hypotheses of the replay. -/
structure RulesC (p : Seed) (U O : Window) (z : Fin n → ℂ) (g : X → Fin n → Ray)
    (s : X → Schedule n l) (W : Fin n → ℕ → Window) (i₀ : Fin n) (q : ℝ) : Prop where
  rg : ∀ x i, Rg p (around U (z i)) (g x i)
  own : ∀ m, Measurable fun x => (g x i₀ m).absolute q
  wins : ∀ i ≠ i₀, z i ∈ points O → Wins O (z i) (W i)
  inside : ∀ i ≠ i₀, z i ∈ points O → ∀ k, insideCompactly (W i k) (around U (z i))
  meas : ∀ i ≠ i₀, z i ∈ points O → ∀ k, Measurable fun x => Ray.stop (around U (z i)) (W i k) (g x i)
  valid : ∀ x j, (s x j).atCut.valid (around U (z (s x j).label)) (g x (s x j).label)
  label : ∀ j : Fin l, ∃ f : Reports n → Fin n × Bool, Measurable f ∧ ∀ x,
    f (Request.report U z (g x) ((List.ofFn (s x)).take j) .all) =
      ((s x j).label, decide ((s x j).atCut = .seed))
  time : ∀ (j : Fin l) (q : ℚ), ∃ B : Set (Reports n), MeasurableSet B ∧ ∀ x,
    (s x j).atCut.byTime (around U (z (s x j).label)) (g x (s x j).label) q ↔
      Request.report U z (g x) ((List.ofFn (s x)).take j ++ [⟨(s x j).label, .cut q, true⟩]) .all ∈ B

/-- The pieces of the other labels lie in the window, the cuts of the own label come before the time. -/
def okC (U O : Window) (z : Fin n → ℂ) (i₀ : Fin n) (q : ℝ) (γ : Fin n → Ray) (r : Request n) : Prop :=
  (r.label ≠ i₀ → r.seen U z γ ⊆ points O) ∧ (r.label = i₀ → r.atCut = .seed ∨ ∃ t < q, r.atCut = .cut t)

/-- The event that the first `j` requests are of this kind. -/
def innC (U O : Window) (z : Fin n → ℂ) (g : X → Fin n → Ray) (s : X → Schedule n l) (i₀ : Fin n) (q : ℝ) (j : ℕ) :
    Set X :=
  {x | ∀ a : Fin l, (a : ℕ) < j → okC U O z i₀ q (g x) (s x a)}

omit [MeasurableSpace X] in
theorem innC_succ (j : Fin l) : innC U O z g s i₀ q (j + 1) =
    {x | x ∈ innC U O z g s i₀ q j ∧ okC U O z i₀ q (g x) (s x j)} := by
  ext x
  constructor
  · intro h
    exact ⟨fun i hi => h i (hi.trans j.val.lt_succ_self), h j j.val.lt_succ_self⟩
  · rintro ⟨h1, h2⟩ i hi
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | h
    · exact h1 i h
    · rw [Fin.ext h]; exact h2

/-- Whether the cut comes before a time, once the ray is read up to this time. -/
theorem meas_byTime {j : Fin l} {D D' : Set X} (hD' : MeasurableSet D') (hDD : D' ⊆ D)
    (hq : On D fun x => state U z (g x) ((List.ofFn (s x)).take j)) {i : Fin n} (hi : ∀ x ∈ D, (s x j).label = i)
    {a : ℚ} {B : Set (Reports n)} (hB : MeasurableSet B) (hBx : ∀ x,
      (s x j).atCut.byTime (around U (z (s x j).label)) (g x (s x j).label) a ↔
        Request.report U z (g x) ((List.ofFn (s x)).take j ++ [⟨(s x j).label, .cut a, true⟩]) .all ∈ B)
    (h1 : On D' fun x => ((RayCut.cut (a : ℝ)).sample (g x i), (RayCut.cut (a : ℝ)).index (around U (z i)) (g x i))) :
    MeasurableSet {x | x ∈ D' ∧ (s x j).atCut.byTime (around U (z i)) (g x i) a} := by
  have h2 : On D' fun x => en U z (g x) ⟨i, .cut a, true⟩ := by
    refine (On.of (measurable_const (a := (i, RayCut.cut (a : ℝ))))).prodMk h1 |>.comp
      (k := fun a : (Fin n × RayCut) × Ray × ℤ => (a.1.1, a.1.2, a.2)) ?_ |>.congr fun x _ => ?_
    · exact (measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
    · unfold en; simp [Request.index]
  have h3 := (((hq.mono hDD).prodMk h2).comp (measurable_upd U)).comp measurable_fst
  convert h3.inter hD' hB using 1
  ext x
  refine and_congr_right fun hx => ?_
  have h4 := hBx x
  rw [hi x (hDD hx), report_append] at h4
  exact h4

/-- One step, on an event where the label and the seed flag are fixed. -/
theorem stepC (R : RulesC p U O z g s W i₀ q) (j : Fin l) {D : Set X} (hD : MeasurableSet D)
    (hq : On D fun x => state U z (g x) ((List.ofFn (s x)).take j)) (i : Fin n) (b : Bool)
    (hi : ∀ x ∈ D, (s x j).label = i) (hb : ∀ x ∈ D, decide ((s x j).atCut = .seed) = b) :
    MeasurableSet {x | x ∈ D ∧ okC U O z i₀ q (g x) (s x j)} ∧
      On {x | x ∈ D ∧ okC U O z i₀ q (g x) (s x j)} fun x =>
        state U z (g x) ((List.ofFn (s x)).take (j + 1)) := by
  have hred : ∀ {A : Set X}, A ⊆ D → On A (fun x => en U z (g x) (s x j)) →
      On A fun x => state U z (g x) ((List.ofFn (s x)).take (j + 1)) := fun hA h =>
    (((hq.mono hA).prodMk h).comp (measurable_upd U)).congr fun x _ => by
      rw [take_succ_ofFn, state_append]
  -- the start of another label has to lie in the window
  by_cases hzi : i ≠ i₀ ∧ z i ∉ points O
  · have : {x | x ∈ D ∧ okC U O z i₀ q (g x) (s x j)} = ∅ := by
      refine eq_empty_of_forall_notMem fun x hx => hzi.2 ?_
      have h1 := start_mem_seen (R.rg x (s x j).label) (s x j).atCut
      have h2 := hx.2.1 (by rw [hi x hx.1]; exact hzi.1) h1
      rwa [hi x hx.1] at h2
    rw [this]
    exact ⟨MeasurableSet.empty, On.of_sets fun B _ => by simp⟩
  cases b with
  | true =>
    have hs : ∀ x ∈ D, (s x j).atCut = .seed := fun x hx => of_decide_eq_true (hb x hx)
    have : {x | x ∈ D ∧ okC U O z i₀ q (g x) (s x j)} = D := by
      ext x
      refine ⟨fun h => h.1, fun h => ⟨h, fun hne => ?_, fun _ => Or.inl (hs x h)⟩⟩
      unfold Request.seen
      rw [hi x h] at hne ⊢
      rw [hs x h]
      exact singleton_subset_iff.2 (not_not.1 fun h' => hzi ⟨hne, h'⟩)
    rw [this]
    refine ⟨hD, hred subset_rfl ?_⟩
    refine (On.of (measurable_const (a := ((i, .seed, default, 0) : En n)))).congr fun x hx => ?_
    unfold en
    rw [hs x hx, hi x hx]
    simp
  | false =>
    have hs : ∀ x ∈ D, (s x j).atCut ≠ .seed := fun x hx => of_decide_eq_false (hb x hx)
    have hr := fun x => R.rg x i
    have hv : ∀ x ∈ D, (s x j).atCut.valid (around U (z i)) (g x i) := fun x hx => by
      have := R.valid x j
      rwa [hi x hx] at this
    have hfin : ∀ {A : Set X}, A ⊆ D → On A (fun x => ((s x j).atCut, (s x j).atCut.sample (g x i),
        (s x j).atCut.index (around U (z i)) (g x i))) → On A fun x => en U z (g x) (s x j) := fun hA h => by
      refine ((On.of (measurable_const (a := i))).prodMk h).congr fun x hx => ?_
      unfold en Request.index
      rw [ite_eq_right (hs x (hA hx)), ite_eq_right (hs x (hA hx)), hi x (hA hx)]
    by_cases hii : i = i₀
    · -- the own label
      subst hii
      have key := step_own hr R.own (c := fun x => (s x j).atCut) hs hv fun a ha => by
        obtain ⟨B, hB, hBx⟩ := R.time j a
        exact meas_byTime hD subset_rfl hq hi hB hBx
          (on_own hr R.own (On.of (measurable_const (a := (a : ℝ)))) fun _ _ => ha.le)
      have hset : {x | x ∈ D ∧ okC U O z i q (g x) (s x j)} = {x | x ∈ D ∧ ∃ t < q, (s x j).atCut = .cut t} := by
        ext x
        refine and_congr_right fun hx => ⟨fun h => ?_, fun h => ⟨fun h' => absurd (hi x hx) h', fun _ => Or.inr h⟩⟩
        exact (h.2 (hi x hx)).resolve_left (hs x hx)
      rw [hset]
      exact ⟨key.1, hred (fun x hx => hx.1) (hfin (fun x hx => hx.1) key.2)⟩
    · -- another label
      have hzO : z i ∈ points O := not_not.1 fun h' => hzi ⟨hii, h'⟩
      have hT := measurable_T hr (R.wins i hii hzO) (R.inside i hii hzO) (R.meas i hii hzO)
      have key := step_cut hr (R.wins i hii hzO) (R.inside i hii hzO) (R.meas i hii hzO) hD
        (c := fun x => (s x j).atCut) hs hv fun a k => by
        obtain ⟨B, hB, hBx⟩ := R.time j a
        let D' : Set X := {x | x ∈ D ∧ (a : ℝ) ≤ (Ray.stop (around U (z i)) (W i k) (g x i)).exitTime (W i k)}
        have hD' : MeasurableSet D' := hD.inter (measurableSet_le measurable_const (hT k))
        have h1 := on_cut (D := D') hr (R.wins i hii hzO) (R.inside i hii hzO) (R.meas i hii hzO) k
          (On.of (measurable_const (a := (a : ℝ)))) fun x hx => hx.2
        convert meas_byTime hD' (fun x hx => hx.1) hq hi hB hBx h1 using 1
        ext x
        exact and_assoc.symm
      have hset : {x | x ∈ D ∧ okC U O z i₀ q (g x) (s x j)} =
          {x | x ∈ D ∧ (s x j).atCut.pointsSeen U (z i) (g x i) ⊆ points O} := by
        ext x
        refine and_congr_right fun hx => ?_
        unfold okC Request.seen
        rw [hi x hx]
        exact ⟨fun h => h.1 hii, fun h => ⟨fun _ => h, fun h' => absurd h' hii⟩⟩
      rw [hset]
      exact ⟨key.1, hred (fun x hx => hx.1) (hfin (fun x hx => hx.1) key.2)⟩

/-- **The replay.** -/
theorem replayC (R : RulesC p U O z g s W i₀ q) : ∀ j ≤ l, MeasurableSet (innC U O z g s i₀ q j) ∧
    On (innC U O z g s i₀ q j) fun x => state U z (g x) ((List.ofFn (s x)).take j) := by
  intro j
  induction j with
  | zero =>
    intro _
    have : innC U O z g s i₀ q 0 = univ := eq_univ_of_forall fun x i hi => absurd hi (Nat.not_lt_zero _)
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
    let D : Fin n × Bool → Set X := fun a => {x | x ∈ innC U O z g s i₀ q j ∧
      f (state U z (g x) ((List.ofFn (s x)).take j)).1 ∈ ({a} : Set (Fin n × Bool))}
    have hDm : ∀ a, MeasurableSet (D a) := fun a =>
      ((h2.comp measurable_fst).comp hf).inter h1 (measurableSet_singleton a)
    have hDx : ∀ a, ∀ x ∈ D a, ((s x J).label, decide ((s x J).atCut = .seed)) = a := fun a x hx =>
      (hfx x).symm.trans hx.2
    have hstep := fun a : Fin n × Bool => stepC R J (hDm a) (h2.mono fun x hx => hx.1) a.1 a.2
      (fun x hx => congrArg Prod.fst (hDx a x hx)) (fun x hx => congrArg Prod.snd (hDx a x hx))
    have hU : innC U O z g s i₀ q (j + 1) = ⋃ a, {x | x ∈ D a ∧ okC U O z i₀ q (g x) (s x J)} := by
      rw [show innC U O z g s i₀ q (j + 1) = _ from innC_succ J]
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

end IGBlueprint.Lib.N30_4FinCut
