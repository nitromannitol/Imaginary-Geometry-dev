import IGBlueprint.Lib.N8_4RawRoot
import IGBlueprint.Lib.N8_4SideRel
import IGBlueprint.Lib.N8_1_WalkLine

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N8_4
open IGBlueprint IGBlueprint.Lib N7_3Base N7_3Geometry N8_2PassPrem N8_1StageAlign
open InteractingSLE LQGMetric N42_1RecordOperations N8_2CodeCont N42_1RootCode

/-! ### Lists of force points followed index by index -/

/-- One force point followed along a sequence. -/
def Tracks (t : (ℝ × ℝ) × (ℕ → ℝ × ℝ)) : Prop :=
  Tendsto (fun n => (t.2 n).1) atTop (𝓝 t.1.1) ∧
    ∀ᶠ n in atTop, (t.2 n).2 = t.1.2 ∧ ((t.2 n).1 = 0 ↔ t.1.1 = 0)

/-- The lists `L n` follow `l`, entry by entry. -/
def MarksFollow (l : Marks) (L : ℕ → Marks) : Prop :=
  ∃ T : List ((ℝ × ℝ) × (ℕ → ℝ × ℝ)), (∀ t ∈ T, Tracks t) ∧ l = T.map Prod.fst ∧
    ∀ᶠ n in atTop, L n = T.map fun t => t.2 n

theorem MarksFollow.congr {l : Marks} {L L' : ℕ → Marks} (h : MarksFollow l L) (e : ∀ᶠ n in atTop, L' n = L n) :
    MarksFollow l L' := by
  obtain ⟨T, h1, h2, h3⟩ := h
  refine ⟨T, h1, h2, ?_⟩
  filter_upwards [e, h3] with n hn hn'
  rw [hn, hn']

theorem MarksFollow.nil : MarksFollow [] (fun _ => []) :=
  ⟨[], by simp, rfl, Eventually.of_forall fun _ => rfl⟩

theorem MarksFollow.cons {a : ℝ × ℝ} {b : ℕ → ℝ × ℝ} {l : Marks} {L : ℕ → Marks}
    (ha : Tracks (a, b)) (h : MarksFollow l L) : MarksFollow (a :: l) (fun n => b n :: L n) := by
  obtain ⟨T, h1, h2, h3⟩ := h
  refine ⟨(a, b) :: T, ?_, by rw [h2, List.map_cons], ?_⟩
  · intro t ht
    rcases List.mem_cons.1 ht with rfl | ht
    · exact ha
    · exact h1 t ht
  · filter_upwards [h3] with n hn
    rw [hn, List.map_cons]

theorem MarksFollow.append {l l' : Marks} {L L' : ℕ → Marks} (h : MarksFollow l L) (h' : MarksFollow l' L') :
    MarksFollow (l ++ l') (fun n => L n ++ L' n) := by
  obtain ⟨T, h1, h2, h3⟩ := h
  obtain ⟨T', h1', h2', h3'⟩ := h'
  refine ⟨T ++ T', ?_, by rw [h2, h2', List.map_append], ?_⟩
  · intro t ht
    rcases List.mem_append.1 ht with ht | ht
    · exact h1 t ht
    · exact h1' t ht
  · filter_upwards [h3, h3'] with n hn hn'
    rw [hn, hn', List.map_append]

theorem MarksFollow.reverse {l : Marks} {L : ℕ → Marks} (h : MarksFollow l L) :
    MarksFollow l.reverse (fun n => (L n).reverse) := by
  obtain ⟨T, h1, h2, h3⟩ := h
  refine ⟨T.reverse, fun t ht => h1 t (List.mem_reverse.1 ht), by rw [h2, List.map_reverse], ?_⟩
  filter_upwards [h3] with n hn
  rw [hn, List.map_reverse]

/-- Moving the origin: allowed when no listed point lands on the new origin. -/
theorem MarksFollow.shift {l : Marks} {L : ℕ → Marks} (h : MarksFollow l L) {x : ℝ} {X : ℕ → ℝ}
    (hX : Tendsto X atTop (𝓝 x)) (hne : ∀ p ∈ l, p.1 - x ≠ 0) :
    MarksFollow (l.map fun p => (p.1 - x, p.2)) (fun n => (L n).map fun p => (p.1 - X n, p.2)) := by
  obtain ⟨T, h1, h2, h3⟩ := h
  refine ⟨T.map fun t => ((t.1.1 - x, t.1.2), fun n => ((t.2 n).1 - X n, (t.2 n).2)), ?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
    have hux : u.1.1 - x ≠ 0 := hne _ (by rw [h2]; exact List.mem_map_of_mem hu)
    have hl : Tendsto (fun n => (u.2 n).1 - X n) atTop (𝓝 (u.1.1 - x)) := (h1 u hu).1.sub hX
    refine ⟨hl, ?_⟩
    filter_upwards [(h1 u hu).2, hl.eventually_ne hux] with n hn hn'
    exact ⟨hn.1, iff_of_false hn' hux⟩
  · rw [h2, List.map_map, List.map_map]
    rfl
  · filter_upwards [h3] with n hn
    rw [hn, List.map_map, List.map_map]
    rfl

theorem MarksFollow.eventually_all {l : Marks} {L : ℕ → Marks} (T : List ((ℝ × ℝ) × (ℕ → ℝ × ℝ)))
    (h1 : ∀ t ∈ T, Tracks t) :
    ∀ᶠ n in atTop, ∀ t ∈ T, (t.2 n).2 = t.1.2 ∧ ((t.2 n).1 = 0 ↔ t.1.1 = 0) := by
  have := (eventually_all_finset T.toFinset).2 fun t ht => (h1 t (List.mem_toFinset.1 ht)).2
  exact this.mono fun n hn t ht => hn t (List.mem_toFinset.2 ht)

theorem MarksFollow.filter_ne {l : Marks} {L : ℕ → Marks} (h : MarksFollow l L) :
    MarksFollow (l.filter fun p => decide (p.1 ≠ 0))
      (fun n => (L n).filter fun p => decide (p.1 ≠ 0)) := by
  obtain ⟨T, h1, h2, h3⟩ := h
  refine ⟨T.filter fun t => decide (t.1.1 ≠ 0),
    fun t ht => h1 t (List.mem_filter.1 ht).1, ?_, ?_⟩
  · rw [h2, List.filter_map]
    rfl
  · filter_upwards [h3, MarksFollow.eventually_all (l := l) (L := L) T h1] with n hn hz
    rw [hn, List.filter_map]
    refine congrArg _ (List.filter_congr fun t ht => ?_)
    simp only [Function.comp_apply, ne_eq, (hz t ht).2]

theorem MarksFollow.sum_zero {l : Marks} {L : ℕ → Marks} (h : MarksFollow l L) :
    ∀ᶠ n in atTop, ((L n).map fun m => if m.1 = 0 then m.2 else 0).sum =
      (l.map fun m => if m.1 = 0 then m.2 else 0).sum := by
  obtain ⟨T, h1, h2, h3⟩ := h
  filter_upwards [h3, MarksFollow.eventually_all (l := l) (L := L) T h1] with n hn hz
  rw [hn, h2, List.map_map, List.map_map]
  refine congrArg _ (List.map_congr_left fun t ht => ?_)
  simp only [Function.comp_apply, (hz t ht).1, (hz t ht).2]

/-- What `MarksFollow` says about weights, zero positions and limits. -/
theorem MarksFollow.moving {l : Marks} {L : ℕ → Marks} (h : MarksFollow l L) :
    (∀ᶠ n in atTop, (L n).map Prod.snd = l.map Prod.snd ∧
      ∀ i, (l.getD i (0, 0)).1 = 0 ↔ ((L n).getD i (0, 0)).1 = 0) ∧
    ∀ i, Tendsto (fun n => ((L n).getD i (0, 0)).1) atTop (𝓝 (l.getD i (0, 0)).1) := by
  obtain ⟨T, h1, h2, h3⟩ := h
  have hget : ∀ (f : (ℝ × ℝ) × (ℕ → ℝ × ℝ) → ℝ × ℝ) (i : ℕ) (hi : i < T.length),
      (T.map f).getD i (0, 0) = f T[i] := fun f i hi => by
    rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map]
  have hout : ∀ (f : (ℝ × ℝ) × (ℕ → ℝ × ℝ) → ℝ × ℝ) (i : ℕ), T.length ≤ i →
      (T.map f).getD i (0, 0) = (0, 0) := fun f i hi =>
    List.getD_eq_default _ _ (by simpa using hi)
  constructor
  · filter_upwards [h3, MarksFollow.eventually_all (l := l) (L := L) T h1] with n hn hz
    refine ⟨?_, fun i => ?_⟩
    · rw [hn, h2, List.map_map, List.map_map]
      exact List.map_congr_left fun t ht => (hz t ht).1
    · rw [hn, h2]
      rcases lt_or_ge i T.length with hi | hi
      · rw [hget _ i hi, hget _ i hi]
        exact (hz _ (List.getElem_mem hi)).2.symm
      · rw [hout _ i hi, hout _ i hi]
  · intro i
    have e : (fun n => ((L n).getD i (0, 0)).1) =ᶠ[atTop]
        fun n => ((T.map fun t => t.2 n).getD i (0, 0)).1 := h3.mono fun n hn => by
      change ((L n).getD i (0, 0)).1 = _
      rw [hn]
    refine Tendsto.congr' e.symm ?_
    rw [h2]
    rcases lt_or_ge i T.length with hi | hi
    · simp only [hget _ i hi]
      exact (h1 _ (List.getElem_mem hi)).1
    · simp only [hout _ i hi]
      exact tendsto_const_nhds

/-- A fixed list of weights with converging positions and the same zeros is followed. -/
theorem follows_of_getD {l : Marks} {L : ℕ → Marks}
    (hw : ∀ n, (L n).map Prod.snd = l.map Prod.snd)
    (hz : ∀ n i, (l.getD i (0, 0)).1 = 0 ↔ ((L n).getD i (0, 0)).1 = 0)
    (ht : ∀ i, Tendsto (fun n => ((L n).getD i (0, 0)).1) atTop (𝓝 (l.getD i (0, 0)).1)) :
    MarksFollow l L := by
  have hlen : ∀ n, (L n).length = l.length := fun n => by simpa using congrArg List.length (hw n)
  refine ⟨List.ofFn fun i : Fin l.length => (l.get i, fun n => (L n).getD i (0, 0)), ?_, ?_,
    Eventually.of_forall fun n => ?_⟩
  · intro t hmem
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hmem
    have hg : l.getD i (0, 0) = l.get i := by
      rw [List.getD_eq_getElem _ _ i.2]
      rfl
    refine ⟨by simpa only [hg] using ht i, Eventually.of_forall fun n => ⟨?_, ?_⟩⟩
    · have hi : (i : ℕ) < (L n).length := by rw [hlen]; exact i.2
      have := congrArg (fun u : List ℝ => u.getD i 0) (hw n)
      simp only [List.getD_eq_getElem _ _ (show (i : ℕ) < ((L n).map Prod.snd).length by
          simpa using hi), List.getD_eq_getElem _ _ (show (i : ℕ) < (l.map Prod.snd).length by
          simp), List.getElem_map] at this
      change ((L n).getD i (0, 0)).2 = (l.get i).2
      rw [List.getD_eq_getElem _ _ hi]
      exact this
    · have := (hz n i).symm
      rwa [hg] at this
  · rw [List.map_ofFn]
    exact (List.ofFn_get l).symm
  · rw [List.map_ofFn]
    refine List.ext_getElem (by rw [List.length_ofFn, hlen]) fun i hi hi' => ?_
    rw [List.getElem_ofFn]
    exact (List.getD_eq_getElem (L n) (0, 0) hi).symm

/-! ### The word with one side replaced -/

/-- The side `s` of `v` with the other side of `w`. -/
def sideJoin (s : Side) (v w : Word) : Word :=
  match s with
  | .left => ⟨v.left, w.right⟩
  | .right => ⟨w.left, v.right⟩

theorem sideJoin_side (s : Side) (v w : Word) : (sideJoin s v w).atSide s = v.atSide s := by
  cases s <;> rfl

theorem sideJoin_opp (s : Side) (v w : Word) : (sideJoin s v w).atSide s.opp = w.atSide s.opp := by
  cases s <;> rfl

theorem sideJoin_self (s : Side) (w : Word) : sideJoin s w w = w := by
  cases s <;> rfl

theorem sideJoin_sites (s : Side) (v w : Word) : (sideJoin s v w).sites s = v.sites s := by
  unfold Word.sites
  rw [sideJoin_side]

theorem sideJoin_ordered (s : Side) {v w : Word} (hv : v.ordered) (hw : w.ordered) :
    (sideJoin s v w).ordered := by
  cases s
  · exact ⟨hv.1, hv.2.1, hw.2.2.1, hw.2.2.2⟩
  · exact ⟨hw.1, hw.2.1, hv.2.2.1, hv.2.2.2⟩

theorem sideJoin_ok {k : ℝ} {s : Side} {v w : Word} (hv : PassWordOK k s v)
    (hw : PassWordOK k s w) : PassWordOK k s (sideJoin s v w) := by
  refine ⟨sideJoin_ordered s hv.1 hw.1, fun r hr => ?_⟩
  have e : (sideJoin s v w).cum s.opp r = w.cum s.opp r := by
    unfold Word.cum
    rw [sideJoin_opp]
  rw [e]
  exact hw.2 r hr

theorem sideJoin_moving {s : Side} {w : Word} {v : ℕ → Word} (h : SideMoving s w v) :
    PassMoving w (fun n => sideJoin s (v n) w) := by
  have key : ∀ (n : ℕ) (d : Side), (sideJoin s (v n) w).atSide d =
      if d = s then (v n).atSide d else w.atSide d := by
    intro n d
    cases s <;> cases d <;> rfl
  have hpos : ∀ (n : ℕ) (d : Side) (i : ℕ), N8_2PassPrem.pos (sideJoin s (v n) w) d i =
      if d = s then N8_2PassPrem.pos (v n) d i else N8_2PassPrem.pos w d i := by
    intro n d i
    unfold N8_2PassPrem.pos
    rw [key]
    split <;> rfl
  refine ⟨fun n d => ?_, fun n d i => ?_, fun d i => ?_, fun d i j h0 he n => ?_⟩
  · rw [key]
    split
    · exact h.1 n d
    · rfl
  · rw [hpos]
    split
    · exact h.2.1 n d i
    · exact Iff.rfl
  · simp only [hpos]
    split
    · exact h.2.2.1 d i
    · exact tendsto_const_nhds
  · rw [hpos, hpos]
    split
    · next hd =>
      subst hd
      exact h.2.2.2 i j h0 he n
    · exact he

/-! ### The side ahead of the root word -/

theorem root_eq_wordAux {v : Word} (hv : v.ordered) (k x : ℝ) :
    root k v x = wordAux k (v.heights k) x 0
      (PiecewiseConstantBoundaryData.jumpSet (v.heights k) v.breaks) := by
  have hmk : N7_1H.marksF v = v.breaks := by
    simp [N7_1H.marksF, Word.breaks, List.map_append, List.toFinset_append]
  rw [root_eq_steps hv]
  unfold N7_1H.stepsOf
  rw [word_eq_wordAux, hmk]

theorem ahead_congr (e : ∀ n : ℕ, Fin n → Fin n) {T T' : Finset ℝ} (h : T = T') (x : ℝ)
    {a b : ℝ} (hab : a = b) {F G : ℝ → ℝ} (hF : ∀ y ∈ T, F y = G y) :
    (List.ofFn fun i : Fin (T.card + 1) =>
      ((Fin.cons 0 fun i => T.orderEmbOfFin rfl (e _ i) - x : Fin (T.card + 1) → ℝ) i,
       (Fin.cons a fun i => F (T.orderEmbOfFin rfl (e _ i)) : Fin (T.card + 1) → ℝ) i)) =
    List.ofFn fun i : Fin (T'.card + 1) =>
      ((Fin.cons 0 fun i => T'.orderEmbOfFin rfl (e _ i) - x : Fin (T'.card + 1) → ℝ) i,
       (Fin.cons b fun i => G (T'.orderEmbOfFin rfl (e _ i)) : Fin (T'.card + 1) → ℝ) i) := by
  subst h
  subst hab
  refine congrArg List.ofFn (funext fun i => ?_)
  induction i using Fin.cases with
  | zero => rfl
  | succ i => simp only [Fin.cons_succ, hF _ (Finset.orderEmbOfFin_mem T rfl _)]

theorem root_ahead_congr {v v' : Word} (hv : v.ordered) (hv' : v'.ordered) (k : ℝ) (s : Side)
    (hs : v'.atSide s = v.atSide s) {x : ℝ} (hx : 0 < s.sign * x) :
    (root k v' x).atSide s = (root k v x).atSide s := by
  have hopen : IsOpen {y : ℝ | 0 < s.sign * y} :=
    isOpen_lt continuous_const (continuous_const.mul continuous_id)
  have hH : ∀ y, 0 < s.sign * y → v'.heights k y = v.heights k y := by
    intro y hy
    rw [N7_1H.heights_eq, N7_1H.heights_eq]
    cases s
    · have h : y < 0 := by simp only [Side.sign] at hy; linarith
      rw [if_pos h, if_pos h, show v'.left = v.left from hs]
    · have h : ¬y < 0 := by simp only [Side.sign] at hy; linarith
      rw [if_neg h, if_neg h, show v'.right = v.right from hs]
  have hev : ∀ y, 0 < s.sign * y → v'.heights k =ᶠ[𝓝 y] v.heights k := fun y hy =>
    eventually_of_mem (hopen.mem_nhds hy) hH
  have hL : ∀ y, 0 < s.sign * y → PiecewiseConstantBoundaryData.leftLim (v'.heights k) y =
      PiecewiseConstantBoundaryData.leftLim (v.heights k) y := by
    intro y hy
    unfold PiecewiseConstantBoundaryData.leftLim limUnder
    rw [Filter.map_congr ((hev y hy).filter_mono nhdsWithin_le_nhds)]
  have hR : ∀ y, 0 < s.sign * y → PiecewiseConstantBoundaryData.rightLim (v'.heights k) y =
      PiecewiseConstantBoundaryData.rightLim (v.heights k) y := by
    intro y hy
    unfold PiecewiseConstantBoundaryData.rightLim limUnder
    rw [Filter.map_congr ((hev y hy).filter_mono nhdsWithin_le_nhds)]
  have hmem : ∀ (u u' : Word), u'.atSide s = u.atSide s → ∀ y, 0 < s.sign * y →
      PiecewiseConstantBoundaryData.rightLim (u.heights k) y -
        PiecewiseConstantBoundaryData.leftLim (u.heights k) y ≠ 0 → y ∈ u'.breaks := by
    intro u u' e y hy hne
    rw [jump_side u k s hy] at hne
    by_contra hc
    refine hne ?_
    rw [sum_ite_zero (u.atSide s) (fun m => m.1 = y) (fun m hm h => hc (by
      have hm' : m.1 ∈ u'.breaks := mem_breaks (d := s) (by rw [e]; exact hm)
      rwa [h] at hm')), mul_zero]
  set J := PiecewiseConstantBoundaryData.jumpSet (v.heights k) v.breaks with hJ
  set J' := PiecewiseConstantBoundaryData.jumpSet (v'.heights k) v'.breaks with hJ'
  have hset : ∀ y, 0 < s.sign * y → (y ∈ J' ↔ y ∈ J) := by
    intro y hy
    rw [hJ, hJ']
    unfold PiecewiseConstantBoundaryData.jumpSet
    rw [Finset.mem_filter, Finset.mem_filter, hL y hy, hR y hy]
    constructor
    · rintro ⟨-, hne⟩
      exact ⟨hmem v' v hs.symm y hy (by
        rw [hR y hy, hL y hy]; exact sub_ne_zero.2 (Ne.symm hne)), hne⟩
    · rintro ⟨-, hne⟩
      exact ⟨hmem v v' hs y hy (sub_ne_zero.2 (Ne.symm hne)), hne⟩
  have hne : ∀ y, s.sign * x < s.sign * y → 0 < s.sign * y := fun y hy => lt_trans hx hy
  rw [root_eq_wordAux hv, root_eq_wordAux hv', ← hJ, ← hJ']
  cases s
  · have hT : J'.filter (· < x) = J.filter (· < x) := by
      ext y
      rw [Finset.mem_filter, Finset.mem_filter]
      exact and_congr_left fun h => hset y (hne y (by simp only [Side.sign]; linarith))
    let A := fun v : Word => -(PiecewiseConstantBoundaryData.leftLim (v.heights k) x +
        0 * QuantumZipper.chiC k) / sleLambda k - 1
    let F := fun (v : Word) (y : ℝ) => (PiecewiseConstantBoundaryData.rightLim (v.heights k) y -
        PiecewiseConstantBoundaryData.leftLim (v.heights k) y) / sleLambda k
    refine ahead_congr (fun _ i => Fin.rev i) hT x (a := A v') (b := A v) (F := F v') (G := F v)
      ?_ fun y hy => ?_
    · show A v' = A v
      simp only [A]
      rw [hL x hx]
    · have h0 : 0 < Side.left.sign * y :=
        hne y (by have := (Finset.mem_filter.1 hy).2; simp only [Side.sign]; linarith)
      show F v' y = F v y
      simp only [F]
      rw [hL y h0, hR y h0]
  · have hT : J'.filter (x < ·) = J.filter (x < ·) := by
      ext y
      rw [Finset.mem_filter, Finset.mem_filter]
      exact and_congr_left fun h => hset y (hne y (by simp only [Side.sign]; linarith))
    let A := fun v : Word => (PiecewiseConstantBoundaryData.rightLim (v.heights k) x +
        0 * QuantumZipper.chiC k) / sleLambda k - 1
    let F := fun (v : Word) (y : ℝ) => (PiecewiseConstantBoundaryData.rightLim (v.heights k) y -
        PiecewiseConstantBoundaryData.leftLim (v.heights k) y) / sleLambda k
    refine ahead_congr (fun _ i => i) hT x (a := A v') (b := A v) (F := F v') (G := F v)
      ?_ fun y hy => ?_
    · show A v' = A v
      simp only [A]
      rw [hR x hx]
    · have h0 : 0 < Side.right.sign * y :=
        hne y (by have := (Finset.mem_filter.1 hy).2; simp only [Side.sign]; linarith)
      show F v' y = F v y
      simp only [F]
      rw [hL y h0, hR y h0]

end IGBlueprint.Lib.N8_4
