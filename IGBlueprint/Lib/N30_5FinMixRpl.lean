import IGBlueprint.Lib.N30_5FinMixTms
import IGBlueprint.Lib.N30_5FinMixScRead
import IGBlueprint.Lib.N30_5FinMixRep

/-!
# Node 30.5, `RelMixed`: the replay with resampled complete rays

`GD`: the codes for which the times pass their tests and the two requests are in one component of the replay run.
`replay_fun`: if the complete rays are replaced by a function of their parts up to the exits number `K`, the relative integer
is read from the record of the replay run on this set.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N30_5FinMix

open IGBlueprint IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N25_1Fin IGBlueprint.Lib.N30_2Rec IGBlueprint.Lib.N30_2Meas
  IGBlueprint.Lib.N30_3FinAdv IGBlueprint.Lib.N30_4Fin IGBlueprint.Lib.N30_4FinJoi IGBlueprint.Lib.N30_5FinFam
  IGBlueprint.Lib.N30_3FinTd IGBlueprint.Lib.N30_3Fin

variable {n m : ℕ} {d : Survey n}

/-! ### Entries of lists -/

theorem entry_lt [NeZero n] {l : Reports n} {e : Entry n} {a b : ℕ} (h : b < a) (ha : a ≤ l.length) :
    entry (l.take a ++ [e]) b = entry l b := by
  unfold entry
  rw [List.getElem?_append_left (by simp; omega), List.getElem?_take_of_lt h]

theorem entry_last [NeZero n] {l : Reports n} {e : Entry n} {a : ℕ} (ha : a ≤ l.length) :
    entry (l.take a ++ [e]) a = e := by
  unfold entry
  have h : (l.take a).length = a := by simp [ha]
  rw [List.getElem?_append_right h.le, h]; simp

theorem entry_left [NeZero n] {a b : ℕ} (f : Fin a → Entry n) (g : Fin b → Entry n) (i : Fin a) :
    entry (List.ofFn f ++ List.ofFn g) i = f i := by
  unfold entry
  rw [List.getElem?_append_left (by simp)]; simp

theorem entry_right [NeZero n] {a b : ℕ} (f : Fin a → Entry n) (g : Fin b → Entry n) (i : Fin b) :
    entry (List.ofFn f ++ List.ofFn g) (a + i) = g i := by
  unfold entry
  rw [List.getElem?_append_right (by simp)]; simp

/-! ### Codes of the entries of finite requests -/

/-- The code of an entry with a finite time. -/
def wC (e : Entry n) : ℝ × (ℕ → RayPath) := (tcv e.2.1, fun a => rayCode (e.2.2.2 a))

/-- The entry with the given code. -/
def wD (l : Fin n) (w : ℝ × (ℕ → RayPath)) : Entry n := (l, .cut w.1, false, fun a => rayDecode (w.2 a))

theorem measurable_wC : Measurable (wC (n := n)) :=
  (measurable_tcv.comp (measurable_fst.comp measurable_snd)).prodMk (measurable_pi_iff.2 fun a =>
    measurable_rayCode.comp ((measurable_pi_apply a).comp (measurable_snd.comp (measurable_snd.comp measurable_snd))))

theorem measurable_wD (l : Fin n) : Measurable (wD l) :=
  measurable_const.prodMk ((measurable_cutOf.comp measurable_fst).prodMk (measurable_const.prodMk
    (measurable_pi_iff.2 fun a => measurable_rayDecode.comp ((measurable_pi_apply a).comp measurable_snd))))

theorem wD_wC {g : Fin n → Ray} (hg : ∀ i, Rg d.p (around d.b.U (d.z i)) (g i)) (l : Fin n) (t : ℝ) (b : Bool) :
    wD l (wC (rep1 d.b.U d.z g .geometric 0 ⟨l, .cut t, b⟩)) = rep1 d.b.U d.z g .geometric 0 ⟨l, .cut t, b⟩ := by
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (funext fun a => ?_)))
  exact rayDecode_rayCode (good_addIndex (good_absolute ((hg l).adm a).good t) _)

variable (lab : Fin m → Fin n) (kd : Fin m → Fin 3)

/-- The record of the replay run, from the first part and the entries of the finite requests. -/
def rRec (d : Survey n) (K : ℕ) (a : Cod n) (e : Fin m → Entry n) : Reports n :=
  zA d (Lf lab kd) K a ++ List.ofFn fun i => qE lab kd (e i) i

theorem measurable_rRec [NeZero n] {β : Type} [MeasurableSpace β] {K : ℕ} {a : β → Cod n} {e : β → Fin m → Entry n}
    (ha : Measurable a) (he : ∀ i, Measurable fun b => e b i) : Measurable fun b => rRec lab kd d K (a b) (e b) := by
  unfold rRec zA
  simp only [← List.ofFn_fin_append]
  refine measurable_ofFn fun i => ?_
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · simp only [Fin.append_left]
    exact measurable_const.prodMk ((measurable_cutOf.comp ((measurable_exC _ _).comp ((measurable_cod _ _).comp ha))).prodMk
      (measurable_const.prodMk (measurable_pi_iff.2 fun a => measurable_rayDecode.comp ((measurable_cod _ a).comp ha))))
  · simp only [Fin.append_right]
    exact (measurable_qE i).comp (he i)

/-- The codes for which the times pass their tests and the record of the replay run is in `S`. -/
def GD (d : Survey n) (k K : ℕ) (D : Fin m → ℚ → Set (Reports n)) (T : Fin m → Cod n × Cod n → ℝ) (S : Set (Reports n)) :
    Set (Cod n × Cod n × Cod n) :=
  {q | (∀ j, kd j = 1 → T j q.2 < exC d (lab j) k (q.2.1 (lab j) k) ∧ ∀ u : ℚ, q.2 ∈ SjD lab kd d k D T j u ↔ T j q.2 ≤ u) ∧
    rRec lab kd d K q.1 (fun i => cE d q.2.1 (lab i) (T i q.2)) ∈ S}

/-- The coded record. -/
def rhoD (d : Survey n) (T : Fin m → Cod n × Cod n → ℝ) (q : Cod n × Cod n × Cod n) :
    Cod n × (Fin m → ℝ × (ℕ → RayPath)) :=
  (q.1, fun i => if kd i = 1 then wC (cE d q.2.1 (lab i) (T i q.2)) else default)

/-- The difference of the indices. -/
def delD (d : Survey n) (T : Fin m → Cod n × Cod n → ℝ) (i j : Fin m) (q : Cod n × Cod n × Cod n) : ℤ :=
  iX lab kd d i (q.2.1, T i q.2) - iX lab kd d j (q.2.1, T j q.2)

section Meas

variable {lab kd} {T : Fin m → Cod n × Cod n → ℝ} (hT : ∀ i, Measurable (T i))
include hT

theorem measurable_ent (i : Fin m) : Measurable fun q : Cod n × Cod n × Cod n => cE d q.2.1 (lab i) (T i q.2) :=
  (measurable_cE (lab i)).comp ((measurable_fst.comp measurable_snd).prodMk ((hT i).comp measurable_snd))

theorem measurable_rhoD : Measurable (rhoD lab kd d T) := by
  refine measurable_fst.prodMk (measurable_pi_iff.2 fun i => ?_)
  split_ifs
  exacts [measurable_wC.comp (measurable_ent hT i), measurable_const]

theorem measurable_delD (i j : Fin m) : Measurable (delD lab kd d T i j) := by
  have h : ∀ i, Measurable fun q : Cod n × Cod n × Cod n => iX lab kd d i (q.2.1, T i q.2) := fun i =>
    (measurable_iX i).comp ((measurable_fst.comp measurable_snd).prodMk ((hT i).comp measurable_snd))
  exact (h i).sub (h j)

theorem measurableSet_GD [NeZero n] {k K : ℕ} {D : Fin m → ℚ → Set (Reports n)} (hD : ∀ j q, MeasurableSet (D j q))
    {S : Set (Reports n)} (hS : MeasurableSet S) : MeasurableSet (GD lab kd d k K D T S) := by
  refine MeasurableSet.inter ?_ (measurable_rRec lab kd measurable_fst (measurable_ent hT) hS)
  have h1 : ∀ j, Measurable fun q : Cod n × Cod n × Cod n => T j q.2 := fun j => (hT j).comp measurable_snd
  refine measurableSet_setOfPred.2 (Measurable.forall fun j => ?_)
  by_cases hj : kd j = 1
  · simp only [hj, true_implies]
    refine Measurable.and (measurableSet_setOfPred.1 (measurableSet_lt (h1 j) ((measurable_exC _ _).comp ((measurable_cod _ _).comp
      (measurable_fst.comp measurable_snd))))) (Measurable.forall fun u => ?_)
    exact Measurable.iff (measurableSet_setOfPred.1 (measurable_snd (measurableSet_SjD hD hT j u)))
      (measurableSet_setOfPred.1 (measurableSet_le (h1 j) measurable_const))
  · simp only [hj, false_implies]; exact measurable_const

end Meas

end IGBlueprint.Lib.N30_5FinMix
