import IGBlueprint.Lib.N40_2RepWord
import IGBlueprint.Lib.N42_1FinMList
import IGBlueprint.Lib.N22_1FinRay
import IGBlueprint.Lib.N20_0ExteriorTip

/-!
# Node 40.2, repaired form: the state of a held ray and its measurable moves

A state `(U,X,s,l,a)`: the driver and the gap of the ray, both stopped at the time `s` of the last change, the list `l`
of earlier instructions and the circle word `a` after the change. `ext`: the coordinates of the ray which continues a
state by a radial path; `nxt`: the state after the next change. Both are measurable. `stop_read`: a plane stop is read
from the coordinates of a continuous ray.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N40_2Rep
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N40_2Cor IGBlueprint.Lib.N42_1Fin
open IGBlueprint.Lib.N20_0 (exteriorTipM measurable_exteriorTipM)
open IGBlueprint.Lib.N21_2Fin (radC measurable_radC measurable_radC_W measurable_radC_V measurable_radW measurable_radV)
open IGBlueprint.Lib.N30_2Rec (obs measurable_obs)

variable {Ω : Type} [MeasurableSpace Ω]

/-- The coordinates of a ray. -/
abbrev Crd := (ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℂ)

def crd (e : PlaneRay) : Crd := (e.U, e.X, e.η)

/-- The state after a change of the angle. -/
abbrev St := (ℝ → ℝ) × (ℝ → ℝ) × ℝ × Instructions × CircleWord

/-- The ray with the drivers of the state. -/
def rayOf (y : St) : PlaneRay := ⟨y.1, y.2.1, exteriorTipM y.1⟩

/-- **A plane stop is read from the coordinates of a continuous ray.** -/
theorem stop_read {T : PlaneStop} (hT : Measurable (Function.uncurry T)) :
    ∃ (h : Instructions × Crd → ℝ) (E : Set (Instructions × Crd)), Measurable h ∧ MeasurableSet E ∧
      ∀ l e, e ∈ N22_1Fin.Good → ∀ s, T l e = some s ↔ (l, crd e) ∈ E ∧ h (l, crd e) = s := by
  classical
  have hno : MeasurableSet ({none} : Set (Option ℝ)) :=
    MeasurableSpace.measurableSet_generateFrom (mem_insert _ _)
  have hD : Measurable fun o : Option ℝ => (o.getD 0, o.isSome) := by
    refine Measurable.prodMk (fun s hs => ?_) (measurable_to_bool ?_)
    · have h1 : MeasurableSet (some '' s : Set (Option ℝ)) :=
        MeasurableSpace.measurableSet_generateFrom (mem_insert_of_mem _ ⟨s, hs, rfl⟩)
      have e : (fun o : Option ℝ => o.getD 0) ⁻¹' s = some '' s ∪ ({none} ∩ {_o | (0:ℝ) ∈ s}) := by
        ext o; cases o <;> simp
      rw [e]
      exact h1.union (hno.inter (MeasurableSet.const _))
    · have e : (fun o : Option ℝ => o.isSome) ⁻¹' {true} = {none}ᶜ := by
        ext o; cases o <;> simp
      rw [e]; exact hno.compl
  let F : Instructions × PlaneRay → Instructions × ((ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℂ) × Bool × Bool) :=
    fun x => (x.1, obs x.2)
  have hF : (inferInstance : MeasurableSpace (Instructions × PlaneRay)) = MeasurableSpace.comap F inferInstance := by
    show MeasurableSpace.comap Prod.fst _ ⊔ MeasurableSpace.comap Prod.snd (MeasurableSpace.comap _ _) =
      MeasurableSpace.comap F (MeasurableSpace.comap Prod.fst _ ⊔ MeasurableSpace.comap Prod.snd _)
    rw [MeasurableSpace.comap_sup, MeasurableSpace.comap_comp, MeasurableSpace.comap_comp, MeasurableSpace.comap_comp]
    rfl
  have hm : Measurable[MeasurableSpace.comap F inferInstance]
      ((fun o : Option ℝ => (o.getD 0, o.isSome)) ∘ Function.uncurry T) := by
    rw [← hF]; exact hD.comp hT
  obtain ⟨g, hg, he⟩ := hm.exists_eq_measurable_comp
  let R : Instructions × Crd → Instructions × ((ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℂ) × Bool × Bool) :=
    fun x => (x.1, x.2.1, x.2.2.1, x.2.2.2, true, true)
  have hR : Measurable R := measurable_fst.prodMk (measurable_snd.fst.prodMk (measurable_snd.snd.fst.prodMk
    (measurable_snd.snd.snd.prodMk measurable_const)))
  refine ⟨fun x => (g (R x)).1, (fun x => (g (R x)).2) ⁻¹' {true}, (hg.comp hR).fst,
    (hg.comp hR).snd (measurableSet_singleton _), fun l e hgood s => ?_⟩
  have h1 : F (l, e) = R (l, crd e) := by
    show (l, obs e) = (l, e.U, e.X, e.η, true, true)
    unfold obs
    rw [decide_eq_true (show Continuous e.U ∧ Continuous e.η from ⟨hgood.1, hgood.2.1⟩), decide_eq_true hgood.2.2]
  have h2 : ((T l e).getD 0, (T l e).isSome) = g (R (l, crd e)) := by
    rw [← h1]; exact congrFun he (l, e)
  show _ ↔ (g (R (l, crd e))).2 = true ∧ (g (R (l, crd e))).1 = s
  rw [← h2]
  cases T l e <;> simp

/-! ### The coordinates of the continued ray -/

/-- The driver after the state `y` along `d`. -/
def extU (y : St) (d : Radial) (t : ℝ) : ℝ := if t < y.2.2.1 then y.1 t else -d.W (t - y.2.2.1).toNNReal
/-- The gap after the state `y` along `d`; the place `j` is the source. -/
def extX (j : ℕ) (y : St) (d : Radial) (t : ℝ) : ℝ :=
  if t < y.2.2.1 then y.2.1 t else d.W (t - y.2.2.1).toNNReal - d.V j (t - y.2.2.1).toNNReal

/-- The coordinates of the continued ray. -/
def extC (j : ℕ) (y : St) (d : Radial) : Crd := (extU y d, extX j y d, exteriorTipM (extU y d))

/-- The coordinates stopped at the time `v` after the state. -/
def froU (y : St) (d : Radial) (v : ℝ≥0) (t : ℝ) : ℝ :=
  if t < y.2.2.1 then y.1 t else -d.W (min (t - y.2.2.1).toNNReal v)
def froX (j : ℕ) (y : St) (d : Radial) (v : ℝ≥0) (t : ℝ) : ℝ :=
  if t < y.2.2.1 then y.2.1 t else
    d.W (min (t - y.2.2.1).toNNReal v) - d.V j (min (t - y.2.2.1).toNNReal v)

theorem measurable_eval_real {α : Type} [MeasurableSpace α] {f : α → ℝ → ℝ} (hf : Measurable f) (t : ℝ) :
    Measurable fun x => f x t := (measurable_pi_apply t).comp hf

variable {y : Ω → St} {d : Ω → Radial} {v : Ω → ℝ≥0} (j : ℕ)

theorem measurable_atRW (hd : Measurable d) (hv : Measurable v) : Measurable fun ω => (radC (d ω)).W (v ω) :=
  measurable_radC_W.comp (hv.prodMk hd)

theorem measurable_atRV (hd : Measurable d) (hv : Measurable v) (i : ℕ) :
    Measurable fun ω => (radC (d ω)).V i (v ω) := (measurable_radC_V i).comp (hv.prodMk hd)

theorem measurable_clock (hy : Measurable y) (t : ℝ) : Measurable fun ω => (t - (y ω).2.2.1).toNNReal :=
  (measurable_const.sub hy.snd.snd.fst).real_toNNReal

theorem measurable_extU (hy : Measurable y) (hd : Measurable d) : Measurable fun ω => extU (y ω) (radC (d ω)) :=
  Measurable.of_eval fun t => Measurable.ite (measurableSet_lt measurable_const hy.snd.snd.fst)
    (measurable_eval_real hy.fst t) (measurable_atRW hd (measurable_clock hy t)).neg

theorem measurable_extX (hy : Measurable y) (hd : Measurable d) : Measurable fun ω => extX j (y ω) (radC (d ω)) :=
  Measurable.of_eval fun t => Measurable.ite (measurableSet_lt measurable_const hy.snd.snd.fst)
    (measurable_eval_real hy.snd.fst t)
    ((measurable_atRW hd (measurable_clock hy t)).sub (measurable_atRV hd (measurable_clock hy t) j))

theorem measurable_tipOf {f : Ω → ℝ → ℝ} (hf : Measurable f) : Measurable fun ω => exteriorTipM (f ω) :=
  Measurable.of_eval fun t => (measurable_exteriorTipM t).comp hf

theorem measurable_extC (hy : Measurable y) (hd : Measurable d) : Measurable fun ω => extC j (y ω) (radC (d ω)) :=
  (measurable_extU hy hd).prodMk ((measurable_extX j hy hd).prodMk (measurable_tipOf (measurable_extU hy hd)))

theorem measurable_froU (hy : Measurable y) (hd : Measurable d) (hv : Measurable v) :
    Measurable fun ω => froU (y ω) (radC (d ω)) (v ω) :=
  Measurable.of_eval fun t => Measurable.ite (measurableSet_lt measurable_const hy.snd.snd.fst)
    (measurable_eval_real hy.fst t) (measurable_atRW hd ((measurable_clock hy t).min hv)).neg

theorem measurable_froX (hy : Measurable y) (hd : Measurable d) (hv : Measurable v) :
    Measurable fun ω => froX j (y ω) (radC (d ω)) (v ω) :=
  Measurable.of_eval fun t => Measurable.ite (measurableSet_lt measurable_const hy.snd.snd.fst)
    (measurable_eval_real hy.snd.fst t)
    ((measurable_atRW hd ((measurable_clock hy t).min hv)).sub
      (measurable_atRV hd ((measurable_clock hy t).min hv) j))

/-! ### Words -/

theorem measurable_wdS (S : List (ℝ × ℤ)) {w : Ω → ℝ} {u : Ω → ℕ → ℝ} (hw : Measurable w)
    (hu : ∀ i, Measurable fun ω => u ω i) : Measurable fun ω => wd S (w ω) (u ω) := by
  have h1 : Measurable fun ω => (w ω, List.ofFn fun i : Fin S.length => (u ω i, S.get i)) := by
    refine hw.prodMk (IGBlueprint.Lib.N30_2Rec.measurable_list_of fun k => ?_)
    by_cases h : k < S.length
    · have e : (fun ω => (List.ofFn fun i : Fin S.length => (u ω i, S.get i))[k]?) =
          fun ω => some (u ω k, S.get ⟨k, h⟩) := by
        funext ω; rw [List.getElem?_ofFn]; simp [h]
      rw [e]
      exact measurable_some₁ ((hu k).prodMk measurable_const)
    · have e : (fun ω => (List.ofFn fun i : Fin S.length => (u ω i, S.get i))[k]?) = fun _ => none := by
        funext ω; rw [List.getElem?_ofFn]; simp [h]
      rw [e]; exact measurable_const
  exact measurable_comap_iff.2 h1

theorem measurable_turnW {a : Ω → CircleWord} (ha : Measurable a) (δ : ℝ) : Measurable fun ω => (a ω).turn δ := by
  have h0 := IGBlueprint.Lib.RMk.measurable_word.comp ha
  refine measurable_comap_iff.2 (h0.fst.prodMk ?_)
  exact measurable_append (measurable_cons (h0.fst.prodMk measurable_const) h0.snd)
    (measurable_cons ((h0.fst.add_const _).prodMk measurable_const) measurable_const)

/-- The state after the next change. -/
def nxt (S : List (ℝ × ℤ)) (j : ℕ) (δ θ : ℝ) (y : St) (d : Radial) (v : ℝ≥0) : St :=
  (froU y d v, froX j y d v, y.2.2.1 + v, y.2.2.2.1 ++ [(θ, y.2.2.1 + v)],
    (wd S (d.W v) fun i => d.V i v).turn δ)

theorem measurable_nxt (S : List (ℝ × ℤ)) (δ θ : ℝ) (hy : Measurable y) (hd : Measurable d) (hv : Measurable v) :
    Measurable fun ω => nxt S j δ θ (y ω) (radC (d ω)) (v ω) := by
  have hs : Measurable fun ω => (y ω).2.2.1 + ((v ω : ℝ≥0) : ℝ) := hy.snd.snd.fst.add hv.coe_nnreal_real
  refine (measurable_froU hy hd hv).prodMk ((measurable_froX j hy hd hv).prodMk (hs.prodMk
    (Measurable.prodMk ?_ ?_)))
  · exact measurable_append hy.snd.snd.snd.fst (measurable_cons (measurable_const.prodMk hs) measurable_const)
  · exact measurable_turnW (measurable_wdS S (measurable_atRW hd hv) fun i => measurable_atRV hd hv i) δ

end IGBlueprint.Lib.N40_2Rep
