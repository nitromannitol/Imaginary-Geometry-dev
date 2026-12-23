import IGBlueprint.Lib.N53_1FinRSmp
import IGBlueprint.Lib.N53_1FinAsm
import IGBlueprint.Lib.N51_2FinLvm
import IGBlueprint.Lib.N4_6Component
import IGBlueprint.Lib.N47_2FinStb
import IGBlueprint.Lib.N2_3Obs

/-!
# Node 53.1: `ReadStep`

`meas_shadow`: that the shadow of a mark misses a compact set is an event. `readZero`: the component of zero in the interior of the complement of
the two shadows, a Borel function of the marked pair. `readZero_eq`: for two arms which run to infinity this is the component of zero.
`readStep`: the step.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N53_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N46_2Fin (pairSigma)

/-! ### Events of a mark -/

theorem meas_opt {α : Type} [MeasurableSpace α] {A : Set α} (hA : MeasurableSet A) : MeasurableSet {o : Option α | ∀ c, o = some c → c ∈ A} := by
  have e : {o : Option α | ∀ c, o = some c → c ∈ A} = {none} ∪ some '' A := by
    ext o; cases o <;> simp
  rw [e]
  exact (MeasurableSpace.measurableSet_generateFrom (mem_insert _ _)).union
    (MeasurableSpace.measurableSet_generateFrom (mem_insert_of_mem _ ⟨_, hA, rfl⟩))

/-- **That the shadow misses a closed set is an event.** -/
theorem meas_shadow {F : Set ℂ} (hF : IsClosed F) : MeasurableSet {m : RegularMark | Disjoint F (shadow m)} := by
  have e : {m : RegularMark | Disjoint F (shadow m)} = ⋂ q : ℚ, ⋂ n : ℕ, (fun m : RegularMark => m.1 q) ⁻¹'
      {o | ∀ c, o = some c → c ∈ {c : Curve | Disjoint c.trace (pt '' (Complex.exp ⁻¹' F ∩ closedBall 0 n))}} := by
    ext m
    simp only [mem_iInter, mem_preimage, mem_ofPred_eq]
    constructor
    · intro h q n c hc
      refine disjoint_left.2 ?_
      rintro _ hx ⟨x, ⟨h1, -⟩, rfl⟩
      exact disjoint_left.1 h h1 ⟨q, c, hc, x, hx, rfl⟩
    · intro h
      refine disjoint_left.2 ?_
      rintro _ hw ⟨q, c, hc, x, hx, rfl⟩
      obtain ⟨n, hn⟩ := exists_nat_ge ‖x‖
      exact disjoint_left.1 (h q n c hc) hx ⟨x, ⟨hw, by rwa [mem_closedBall_zero_iff]⟩, rfl⟩
  rw [e]
  refine MeasurableSet.iInter fun q => MeasurableSet.iInter fun n => ((measurable_pi_apply q).comp measurable_fst) (meas_opt ?_)
  refine N51_2Fin.measurable_disj (IsCompact.isClosed (IsCompact.image ?_ OnePoint.continuous_coe))
  exact (isCompact_closedBall _ _).inter_left (hF.preimage Complex.continuous_exp)

/-! ### Measurable windows -/

/-- A family of windows is measurable if the inclusions of compact sets are events. -/
theorem meas_window {Ω : Type} [MeasurableSpace Ω] {V : Ω → Window} (h : ∀ C : Set ℂ, IsCompact C → MeasurableSet {x | C ⊆ points (V x)}) :
    Measurable V := by
  refine measurable_generateFrom ?_
  rintro _ ⟨U, hU, rfl⟩
  have e : V ⁻¹' {W : Window | (U \ points W).Nonempty} = (⋂ j ∈ {j | N2_3.dCBall j ⊆ U}, {x | N2_3.dCBall j ⊆ points (V x)})ᶜ := by
    ext x
    simp only [mem_preimage, mem_compl_iff, mem_iInter, mem_ofPred_eq]
    rw [← not_iff_not, not_not, not_nonempty_iff_eq_empty, sdiff_eq_empty]
    refine ⟨fun h1 j hj => hj.trans h1, fun h1 z hz => ?_⟩
    obtain ⟨ε, hε, hs⟩ := Metric.isOpen_iff.1 hU z hz
    obtain ⟨j, hzj, hj⟩ := N2_3.exists_dBall (z := z) hε
    exact h1 j (hj.trans hs) (ball_subset_closedBall hzj)
  rw [e]
  exact (MeasurableSet.biInter (to_countable _) fun j _ => h _ (isCompact_closedBall _ _)).compl

/-! ### The reading -/

/-- The open set off the two shadows. -/
def offShadow (y : RegularPair) : Set ℂ := interior (shadow y.1 ∪ shadow y.2)ᶜ

theorem meas_off {C : Set ℂ} (hC : IsCompact C) : MeasurableSet {y : RegularPair | C ⊆ offShadow y} := by
  have e : {y : RegularPair | C ⊆ offShadow y} = ⋃ m : ℕ,
      (Prod.fst ⁻¹' {a : RegularMark | Disjoint (cthickening (1 / ((m : ℝ) + 1)) C) (shadow a)} ∩
        Prod.snd ⁻¹' {a : RegularMark | Disjoint (cthickening (1 / ((m : ℝ) + 1)) C) (shadow a)}) := by
    ext y
    simp only [mem_iUnion, mem_inter_iff, mem_preimage, mem_ofPred_eq]
    constructor
    · intro h
      obtain ⟨δ, hδ, h1⟩ := hC.exists_cthickening_subset_open isOpen_interior h
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
      have h2 := disjoint_left.2 fun x hx => interior_subset (h1 (cthickening_mono hm.le C hx))
      exact ⟨m, disjoint_union_right.1 h2⟩
    · rintro ⟨m, h1, h2⟩
      have h3 : thickening (1 / ((m : ℝ) + 1)) C ⊆ (shadow y.1 ∪ shadow y.2)ᶜ := fun x hx =>
        disjoint_left.1 (disjoint_union_right.2 ⟨h1, h2⟩) (thickening_subset_cthickening _ _ hx)
      exact (self_subset_thickening (by positivity) C).trans (interior_maximal h3 isOpen_thickening)
  rw [e]
  exact MeasurableSet.iUnion fun m => (measurable_fst (meas_shadow isClosed_cthickening)).inter (measurable_snd (meas_shadow isClosed_cthickening))

/-- **The component of zero off the two shadows.** -/
def readZero (y : RegularPair) : Window := ⟨connectedComponentIn (offShadow y) 0, isOpen_interior.connectedComponentIn⟩

theorem measurable_readZero : Measurable readZero :=
  meas_window fun _ hC => N4_6Component.measurable_compact_component (fun _ => isOpen_interior) (fun _ h => meas_off h) 0 hC

/-- The points of the plane on the two arms. -/
theorem armSet_plane {c : ThinCut} {u w : ℂ} (h1 : Arm c.arms.1 u) (h2 : Arm c.arms.2 w) (i1 : c.arms.1.toInfinity) (i2 : c.arms.2.toInfinity) :
    armSet c = insert pole (pt '' (range c.arms.1.pos ∪ range c.arms.2.pos)) := by
  unfold armSet
  rw [h1.trace i1, h2.trace i2, image_union, insert_union_distrib]

/-- **For two arms which run to infinity the reading is right.** -/
theorem readZero_eq {c : ThinCut} {u w : ℂ} (h1 : Arm c.arms.1 u) (h2 : Arm c.arms.2 w) (i1 : c.arms.1.toInfinity) (i2 : c.arms.2.toInfinity) :
    readZero (regularPair c.p c.h c.u) = win (pt ⁻¹' zeroComponent (armSet c)) := by
  set A : Set ℂ := range c.arms.1.pos ∪ range c.arms.2.pos with hA
  have e := armSet_plane h1 h2 i1 i2
  have hs : shadow (regularPair c.p c.h c.u).1 ∪ shadow (regularPair c.p c.h c.u).2 = A :=
    congrArg₂ _ (h1.shadow_eq c.p c.h) (h2.shadow_eq c.p c.h)
  have hcl : IsClosed (armSet c) := (N9_8.isClosed_trace _).union (N9_8.isClosed_trace _)
  have hp : pt ⁻¹' armSet c = A := by
    rw [e]; ext x
    refine ⟨?_, fun h => .inr ⟨x, h, rfl⟩⟩
    rintro (h | ⟨y, hy, h⟩)
    · exact absurd h (OnePoint.coe_ne_infty x)
    · exact OnePoint.coe_injective h ▸ hy
  have hAc : IsClosed A := hp ▸ hcl.preimage OnePoint.continuous_coe
  have hc : (armSet c)ᶜ = pt '' Aᶜ := by
    ext x
    induction x using OnePoint.rec with
    | infty => exact ⟨fun h => absurd (e ▸ mem_insert _ _) h, fun ⟨y, _, h⟩ => absurd h (OnePoint.coe_ne_infty y)⟩
    | coe x =>
      show x ∉ pt ⁻¹' armSet c ↔ _
      rw [hp]; exact (N47_2Fin.pt_mem_image (A := Aᶜ) (z := x)).symm
  refine TopologicalSpace.Opens.ext ?_
  show connectedComponentIn (offShadow _) 0 = interior (pt ⁻¹' zeroComponent (armSet c))
  unfold offShadow zeroComponent
  rw [hs, hAc.isOpen_compl.interior_eq, hc, ← HydroTrack.pt_image_connectedComponentIn,
    show pt ⁻¹' (pt '' connectedComponentIn Aᶜ 0) = _ from preimage_image_eq _ OnePoint.coe_injective, hAc.isOpen_compl.connectedComponentIn.interior_eq]

/-- **`ReadStep`.** -/
theorem readStep : ReadStep := by
  intro K p v _ hp _
  refine ⟨readZero, measurable_readZero, ?_⟩
  filter_upwards [arms_ae hp v] with h h1 n j
  exact fun i1 i2 => readZero_eq (c := ⟨K, p, shift h.rep (n * p.r), deck j v.log⟩) (h1 n j).1 (h1 n j).2 i1 i2

end IGBlueprint.Lib.N53_1Fin
