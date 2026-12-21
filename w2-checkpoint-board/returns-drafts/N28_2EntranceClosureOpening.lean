import IGBlueprint.Lib.N28_2ConditionalOpeningEarly
import IGBlueprint.Lib.N28_2InitialClosureOpening
import IGBlueprint.Lib.N28_2EntranceRegularFibers
import IGBlueprint.Lib.N28_3EntranceBank

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory Complex
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N28_2
open N28_3 N29_1

/-- At any actual record stop, the genuine conditional entrance
law supplies the entire normalized unit-radius collision mesh
on its charged endpoint. The Borel record test explicitly reads
the cut-order endpoint before choosing the side and anchor. -/
theorem ae_entrance_closure_opening {p : Seed} (hp : p.good) (hk : flowing p.q)
    (hρ : p.ρ<avoid p.q) {τ : PlaneRay→ℝ} (hτ : RecordStop p.rayLaw PlaneRay.past τ)
    (e : Side) (k : ℕ) :
    ∀ᵐ ω∂entrance p,
      let a := ω.1
      let s := τ a
      a.X s=(if e=Side.left then 0 else fullTurn) →
      let b : ℝ := if e=Side.left then 7/4 else -(7/4)
      let o := PlaneTurn.before (a.w s) (a.v s) p.ρ ((((k:ℝ)+9):ℂ)*Complex.I) 1 b
      ‖o.inv ((a.inward s).tip (o.time (a.inward s)))‖=1 ∧
      ∀ ε : ℝ,0<ε→∃ t∈Ioo (0:ℝ) (min 1 ε),(o.cut (a.inward s)).run t∈e.physicalRay := by
  let P := entrance p
  let R := fun ω : PlanePair p=>ω.1.record p.ρ (τ ω.1)
  let Y := fun ω : PlanePair p=>(ω.1.inward (τ ω.1),ω.1.rechart p (τ ω.1) ω.2)
  let D : Set ExteriorRecord := {x|RMk.headV x.2.2+fullTurn-x.2.2.w=
    if e=Side.left then fullTurn else 0}
  let b : ℝ := if e=Side.left then 7/4 else -(7/4)
  let z : ℂ := (((k:ℝ)+9):ℂ)*Complex.I
  have hz : 8<z.im := by simp [z,Complex.mul_im];positivity
  have hD : MeasurableSet D := measurableSet_eq_fun
    (((RMk.measurable_headV.add_const fullTurn).sub RMk.measurable_cw).comp measurable_snd.snd)
    measurable_const
  haveI : IsProbabilityMeasure P := N24_5.isProb_entrance hp
  obtain ⟨Q,hQ,hgraph⟩ := n24_1.1 p hp τ hτ
  have hReg := entrance_regular_fibers hp hτ hQ
  have hword : ∀ᵐ a∂P.map R,a.2.2∈reciprocalRecordSet p.ρ := by
    have hm : MeasurableSet {a : ExteriorRecord|a.2.2∈reciprocalRecordSet p.ρ} :=
      (measurableSet_reciprocalRecordSet p.ρ).preimage measurable_snd.snd
    apply (ae_map_iff hQ.1 hm).2
    filter_upwards [(N24_5.isEntrance hp).2.2.1] with ω hω
    exact initial_mem_reciprocalRecordSet (fun t=>(hω.2 t).1) p.ρ (τ ω.1)
  have hG : ∀ᵐ a∂P.map R,a∈D →
      let o := PlaneTurn.before a.2.2.w (RMk.headV a.2.2) p.ρ z 1 b
      o.valid ∧ o.unforced ∧ o.interval=N29_2.unmarkedAnchorInterval 1 b ∧
      o.word=Word.one e 0 p.ρ ∧ o.planeGraph p (Q a) ∧
      ∀ᵐ y∂Q a,y.1.valid ∧ y.1.life=⊤ ∧ Continuous y.1.W ∧ y.1.tip 0=cis a.2.2.w := by
    filter_upwards [hword,hReg,hgraph] with a ha hr hg hd
    obtain ⟨hO,ho,hu,hi,hw⟩ := initial_closure_opening hp ha hd hz
    exact ⟨ho,hu,hi,hw,hg _ hO ho hu,hr⟩
  have hActual : ∀ᵐ ω∂P,(Y ω).1.valid ∧ (Y ω).1.life=⊤ ∧ Continuous (Y ω).1.W ∧
      (Y ω).1.tip 0=cis (R ω).2.2.w := by
    filter_upwards [ae_of_ae_map measurable_fst.aemeasurable ((N24_5.map_fst_entrance hp).symm ▸
      (N24_5.planeLaw_rayLaw hp).2.1)] with ω hw
    exact (inward_record_regular hw.1 hw.2.1 (τ ω.1)).2
  have h := ae_conditional_opening_early hp hk hρ hQ
    (fun a=>a.2.2.w) (fun a=>RMk.headV a.2.2) (fun _=>z) b
    (RMk.measurable_cw.comp measurable_snd.snd) measurable_const
    (fun _=>hz) e hD hActual hG
  filter_upwards [h] with ω hω hSide
  have hd : R ω∈D := by
    change (ω.1.v (τ ω.1))+fullTurn-ω.1.w (τ ω.1)=_
    dsimp [PlaneRay.v]
    rw [hSide]
    cases e <;> simp
  exact hω hd

/-- Simultaneously all countable high-target openings on the
charged endpoint hold at each actual closure record stop. -/
theorem ae_entrance_closure_mesh {p : Seed} (hp : p.good) (hk : flowing p.q)
    (hρ : p.ρ<avoid p.q) {τ : PlaneRay→ℝ} (hτ : RecordStop p.rayLaw PlaneRay.past τ) :
    ∀ᵐ ω∂entrance p,
      let a := ω.1
      let s := τ a
      a.X s=0∨a.X s=fullTurn →
      ∀ k : ℕ,
        let e := if a.X s=0 then Side.left else Side.right
        let b : ℝ := if a.X s=0 then 7/4 else -(7/4)
        let o := PlaneTurn.before (a.w s) (a.v s) p.ρ ((((k:ℝ)+9):ℂ)*Complex.I) 1 b
        ‖o.inv ((a.inward s).tip (o.time (a.inward s)))‖=1 ∧
        ∀ ε : ℝ,0<ε→∃ t∈Ioo (0:ℝ) (min 1 ε),(o.cut (a.inward s)).run t∈e.physicalRay := by
  have hL := ae_all_iff.2 (fun k=>ae_entrance_closure_opening hp hk hρ hτ Side.left k)
  have hR := ae_all_iff.2 (fun k=>ae_entrance_closure_opening hp hk hρ hτ Side.right k)
  filter_upwards [hL,hR] with ω hl hr hSide k
  rcases hSide with he|he
  · simpa [he] using hl k (by simpa using he)
  · have hn : ω.1.X (τ ω.1)≠0 := by rw [he];unfold fullTurn;positivity
    simpa [hn] using hr k (by simpa using he)

end IGBlueprint.Lib.N28_2
