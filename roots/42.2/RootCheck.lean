/-
Root file, not part of the library: it derives node 42.2 from the pieces below; the open ones carry `sorry`.

Open: `kernel422`, `active422`, `move422`, `caps422`, `first422`, `carry422` (refereed TRUE).
`junction422`, `avoid422`, `signed422`, `permits422` (refereed TRUE) are proved: `N42_2_Junction`, `N42_2_Avoid`, `N42_2_SignedField`, `N42_2_Permits`.
`avoid422` has the additional hypothesis `b.valid`.
A piece named here as proved may still carry `sorry` below; use the theorem of the module.
Compiled with the modules of `main` (commit e8d2a1a5).
-/
import IGBlueprint.S42FirstData
import IGBlueprint.S42First
import IGBlueprint.S35Targets
import IGBlueprint.Lib.N5_3UniformGraph

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N42_2

def Guard422 (K : ℝ) (v : Word) (p : Curve) :=
  p.trace ⊆ closure half ∧ p.finish = pole ∧
    (∀ t ∈ Ico (0 : ℝ) 1, p.run t ≠ pole) ∧
    ∀ (s : Side) (r : ℝ), 0 < r → (∀ d ≥ r, avoid K ≤ v.cum s d) →
      ∀ t ∈ Ico (0 : ℝ) 1, ∀ y ∈ s.ray, r ≤ |y| → p.run t ≠ realPt y

def Junction422 (K : ℝ) :=
  ∀ v : Word, v.legal → ∀ᵐ p ∂paired K v, Guard422 K v p.1

theorem junction422 (K : ℝ) (hK : 4 < K) : Junction422 K := by
  sorry

def Fits422 (K : ℝ) (v : Word) (b : Steps) :=
  v.legal ∧ b.valid ∧ ∀ y ∉ b.changes, y ∉ (v.outerSteps K).changes →
    b.value y = (v.outerSteps K).value y

def Base422 (K : ℝ) (w : Word) (e : Sph) :=
  if e = pole then w else w.retarget K (value e).re

def M422 (K : ℝ) (w : Word) (e : Sph) (x : ℝ) :=
  ((Base422 K w e).outerSteps K).moved x

def F422 (e : Sph) (x : ℝ) (f : SphereMap) :=
  f ∘ (if e = pole then id else targetMap (value e).re) ∘ exchange ∘ translate x

def H422 (K : ℝ) (e : Sph) (x : ℝ) (h : HField) :=
  moveField hWin x 0
    (centeredOut (dual K) (if e = pole then h else targetField K (value e).re h))

def Q422 (K : ℝ) (w : Word) (e : Sph) (f : SphereMap) (h : HField) :=
  (targetBranch K w e h).map f

def old422 (K : ℝ) (v : Word) (h : HField) :=
  (graphPath K v (signedIn (dual K) h)).map exchange

theorem move422 (K : ℝ) (w : Word) (U : Region) (a y e : Sph) (f : SphereMap)
    (x : ℝ) (hK : 4 < K) (hw : w.legal)
    (hf : StripChart f U a y) (he : e ∈ frontier half) (hne : e ≠ pt 0)
    (hr : e ≠ pole ∨ x ≠ 0 → w.branching K) (hj : Junction422 K)
    (hc : ((Base422 K w e).outerSteps K).connectorTo (dual K) x) :
    ∃ v : Word, Fits422 K v (M422 K w e x) ∧
      ContinuousOn (F422 e x f) (closure half) ∧ InjOn (F422 e x f) (closure half) ∧
      HasLawOn (w.field K) (H422 K e x) (M422 K w e x).law ∧
      ∀ᵐ h ∂w.field K, ((old422 K v (H422 K e x h)).map (F422 e x f)).Prefix
        (Q422 K w e f h) := by
  sorry

def test422 (θ : ℝ) : BoundaryTurn :=
  ⟨θ,.left,fun _ _ => ⊤,fun _ _ => ⊤⟩

def both422 (u : BoundaryPlan) : BoundaryPlan :=
  u ++ [test422 (-(π/2)), test422 (π/2)]

theorem permits422 (K : ℝ) (v : Word) (b : Steps) (u : BoundaryPlan)
    (hK : 4 < K) (hm : Fits422 K v b) (hu : u.strict) :
    flowing (dual K) ∧ b.permits (dual K) u ∧
    (both422 u).valid ∧ b.permits (dual K) (both422 u) := by
  sorry

def C422 (K : ℝ) (b : Steps) (u : BoundaryPlan) :=
  Outward.result (dual K) b u

def E422 (K : ℝ) (b : Steps) (u : BoundaryPlan) :=
  {h | (C422 K b u h).insideTip}

def P422 (K : ℝ) (b : Steps) (u : BoundaryPlan) :=
  b.law.restrict (E422 K b u)

def banks422 (K : ℝ) (c : Outward) :=
  (c.tipWord K).legal ∧
    ∀ s : Side, ∃ r : ℝ, 0 < r ∧
      (∀ d ∈ Ioo (0 : ℝ) r,
        c.state.chart (exchange (realPt (s.sign*d))) ∉ c.state.past.trace) ∧
      (∀ d ≥ r, avoid K ≤ (c.tipWord K).cum s d)

def Active422 (K : ℝ) (b : Steps) (u : BoundaryPlan) :=
  NullMeasurableSet (E422 K b u) b.law ∧
    ∀ᵐ h ∂P422 K b u,
      let c := C422 K b u h
      c.state.done = false ∧ c.state.w.ordered ∧
      c.state.past.trace ⊆ closure half ∧ N42_1LiveChart.LiveChart c.state.toCursor ∧
      banks422 K c

theorem active422 (K : ℝ) (v : Word) (b : Steps) (u : BoundaryPlan)
    (hK : 4 < K) (hm : Fits422 K v b) (hu : u.strict) (hk : flowing (dual K))
    (hp : b.permits (dual K) u)
    (ha : (both422 u).valid) (hb : b.permits (dual K) (both422 u)) :
    Active422 K b u := by
  sorry

def Kernel422 (K : ℝ) (b : Steps) (u : BoundaryPlan) :=
  let R := C422 K b u
  Given (P422 K b u) (fun h => ((R h).info,(R h).tipWord K))
    (fun h => ((R h).tipChord K,(R h).tipField K)) (fun z => paired K z.2)

theorem signed422 (K : ℝ) (hK : 4 < K) (w : Word) (θ : ℝ) (hw : w.ordered)
    (hv : (((w.wallData (dual K)).withHeight (-θ*chi (dual K))).innerWord K).legal)
    (hg : ∀ v : Word, v.ordered → FieldGraph K v (fun h => jointGraph ((K,v),h))) :
    let k := dual K
    let v := ((w.wallData k).withHeight (-θ*chi k)).innerWord K
    let Y := fun h => signedIn k (shift h (-θ*chi k))
    HasLawOn (w.field k) (fun h => (jointGraph ((K,v),Y h),Y h)) (paired K v) := by
  sorry

def Signed422 (K : ℝ) :=
  ∀ w : Word, ∀ θ : ℝ, w.ordered →
    let k := dual K
    let v := ((w.wallData k).withHeight (-θ*chi k)).innerWord K
    let Y := fun h => signedIn k (shift h (-θ*chi k))
    v.legal → HasLawOn (w.field k) (fun h => (jointGraph ((K,v),Y h),Y h)) (paired K v)

theorem kernel422 (K : ℝ) (b : Steps) (u : BoundaryPlan) (hK : 4 < K)
    (hb : b.valid) (hu : u.strict) (hp : b.permits (dual K) u)
    (ha : Active422 K b u) (hs : Signed422 K) (hg : Measurable jointGraph)
    (hl : Outward.cutLaw (dual K) b (C422 K b u)) : Kernel422 K b u := by
  sorry

def D422 (K : ℝ) (c : Outward) :=
  (c.tipChord K).map (c.state.chart ∘ exchange)

def Clean422 (K : ℝ) (c : Outward) :=
  (c.tipChord K).finish = pole ∧ ContinuousOn (c.state.chart ∘ exchange) (c.tipChord K).trace ∧
    (D422 K c).finish = c.state.past.finish ∧
    (D422 K c).trace ⊆ closure half ∧
    ∀ t ∈ Ico (0 : ℝ) 1, Disjoint ((D422 K c).part 0 t).trace c.state.past.trace

theorem avoid422 (K : ℝ) (b : Steps) (u : BoundaryPlan) (hK : 4 < K) (hb : b.valid)
    (ha : Active422 K b u) (hl : Kernel422 K b u) (hj : Junction422 K) :
    ∀ᵐ h ∂P422 K b u, Clean422 K (C422 K b u h) := by
  sorry

def Compare422 (K : ℝ) (v : Word) (b : Steps) (u : BoundaryPlan) :=
  ∀ᵐ h ∂P422 K b u,
    ∀ t ∈ Ico (0 : ℝ) 1,
      ((D422 K (C422 K b u h)).part 0 t).Prefix (old422 K v h)

theorem caps422 (K : ℝ) (v : Word) (b : Steps) (u : BoundaryPlan)
    (hK : 4 < K) (hm : Fits422 K v b) (hu : u.strict) (hp : b.permits (dual K) u)
    (ha : Active422 K b u) (hl : Kernel422 K b u)
    (hd : ∀ᵐ h ∂P422 K b u, Clean422 K (C422 K b u h)) :
    Compare422 K v b u := by
  sorry

theorem first422 (K : ℝ) (c : Outward) (p q : Curve) (F : SphereMap)
    (hf : ContinuousOn F (closure half)) (hi : InjOn F (closure half))
    (hc : c.state.past.trace ⊆ closure half) (hv : (c.tipWord K).legal)
    (hd : Clean422 K c) (ht : p.trace ⊆ closure half)
    (hp : ∀ t ∈ Ico (0 : ℝ) 1, ((D422 K c).part 0 t).Prefix p)
    (hq : (p.map F).Prefix q) : c.firstAt K F q := by
  sorry

theorem carry422 (K : ℝ) (v : Word) (b : Steps) (u : BoundaryPlan) (μ : Measure HField)
    (H₀ : HField → HField) (hK : 4 < K) (hm : Fits422 K v b)
    (hh : HasLawOn μ H₀ b.law) (ha : Active422 K b u) (hl : Kernel422 K b u)
    (hd : ∀ᵐ h ∂P422 K b u, Clean422 K (C422 K b u h))
    (hp : Compare422 K v b u) :
    let R := fun h => C422 K b u (H₀ h)
    let P := μ.restrict {h | (R h).insideTip}
    (∀ᵐ h ∂P,
      let p := old422 K v (H₀ h)
      let c := R h
      p.trace ⊆ closure half ∧ c.state.past.trace ⊆ closure half ∧
      (c.tipWord K).legal ∧ Clean422 K c ∧
      ∀ t ∈ Ico (0 : ℝ) 1, ((D422 K c).part 0 t).Prefix p) ∧
    Given P (fun h => ((R h).info,(R h).tipWord K))
      (fun h => ((R h).tipChord K,(R h).tipField K)) (fun z => paired K z.2) := by
  sorry

theorem root_42_2 : type_of% @IGBlueprint.n42_2 := by
  intro K w U a y e f x u hK hw hf he hne hr hu
  refine fun hc => ?_
  have hj := junction422 K hK
  obtain ⟨v,hm,hF,hi,hh,hq⟩ :=
    move422 K w U a y e f x hK hw hf he hne hr hj hc
  let b := M422 K w e x
  obtain ⟨hk,hp,ha,hb⟩ := permits422 K v b u hK hm hu
  have hd := active422 K v b u hK hm hu hk hp ha hb
  have hg : Measurable jointGraph ∧ ∀ k w, 0 < k → w.ordered →
      FieldGraph k w (fun H => jointGraph ((k,w),H)) :=
    Classical.epsilon_spec N5_3.exists_uniform_pathGraph
  have hs : Signed422 K := by
    intro w' θ hw'
    exact fun hv => signed422 K hK w' θ hw' hv (fun j => hg.2 K j (by linarith))
  have hcut := (n42_1 (dual K) b u hk hm.2.1 hu.1 hp).2.2.1
  have hl := kernel422 K b u hK hm.2.1 hu hp hd hs hg.1 hcut
  have hclean := avoid422 K b u hK hm.2.1 hd hl hj
  have hcomp := caps422 K v b u hK hm hu hp hd hl hclean
  obtain ⟨ht,hgiven⟩ := carry422 K v b u (w.field K) (H422 K e x) hK hm hh hd hl hclean hcomp
  refine ⟨hp, ?_, hgiven⟩
  filter_upwards [ht, ae_restrict_of_ae hq] with h h1 h2
  exact first422 K _ _ _ _ hF hi h1.2.1 h1.2.2.1 h1.2.2.2.1 h1.1 h1.2.2.2.2 h2

end IGBlueprint.Lib.N42_2

open Lean Elab Command in
/-- `#leftovers T`: every declaration under `T` that contains `sorry` itself, and every non-standard axiom. -/
elab "#leftovers " n:ident : command => do
  let env ← getEnv
  let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo n
  let mut seen : NameSet := ({} : NameSet).insert c
  let mut st : Array Name := #[c]
  let mut out : Array Name := #[]
  let mut blind : Array Name := #[]
  while !st.isEmpty do
    let m := st.back!
    st := st.pop
    let some ci := env.find? m | continue
    if let .axiomInfo _ := ci then
      unless [``propext, ``Classical.choice, ``Quot.sound, ``sorryAx].contains m do out := out.push m
    if let .thmInfo t := ci then
      if t.value.hasSyntheticSorry then blind := blind.push m
    let used := ci.getUsedConstantsAsSet
    if used.contains ``sorryAx then out := out.push m
    for u in used do
      unless seen.contains u do
        seen := seen.insert u
        st := st.push u
  logInfo m!"LEFTOVERS {c}: {out.size} open, {seen.size} constants seen\n{"\n".intercalate (out.toList.map toString)}\nERRORS {blind.toList}"

#leftovers IGBlueprint.Lib.N42_2.root_42_2
