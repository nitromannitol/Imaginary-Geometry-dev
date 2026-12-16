import IGBlueprint.Lib.N17_2Mix
import IGBlueprint.Lib.N17_2Step
import IGBlueprint.Lib.N17_2Comp

/-!
# Node 17.2: the coupling of the layout observation

Step (f) of the chamber induction, measure-theoretic part.

* `mapK f`: the reading `c ↦ c.map f` on curves in `closure half` (identity elsewhere); it is
  measurable when `f` is continuous on `closure half` (`measurable_mapK`), and it computes
  `inChart f` on laws carried by `closure half` (`inChart_eq`).
* `lift`: a coupling of two laws read through a measurable map lifts to the laws.
* The observation `obs` of a curve on `Idx = ℕ ⊕ ℕ ⊕ (ℕ × ℕ)`: the pieces read in `f` at the
  active indices (a fixed curve `c₀` elsewhere), and the active and order bits encoded by two
  curves `c₀`, `c₁`. `Rel ε m` is `E32 ε m` on the pieces and the diagonal on the bits.
* `layout_couple`: for one layout, independent pieces with coupled marginals give a coupling of
  the padded observation.
* `ae_bits`: the kernel at `L` sees the bits of `L`.
* `obs_couple`: mixing over the common layout law gives a coupling of the observations of the two
  laws.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace IGBlueprint.Lib.N17_2Layout

open IGBlueprint IGBlueprint.Lib.CoupledOn IGBlueprint.Lib.N17_2Mix IGBlueprint.Lib.N17_2Chart
  IGBlueprint.Lib.N17_2Raw

/-! ### Measurable reading in a chart -/

/-- `c.map f` for curves in `closure half`, and `c` otherwise. -/
def mapK (f : SphereMap) (c : Curve) : Curve := by
  classical
  exact if c.trace ⊆ closure half then c.map f else c

theorem mapK_of {f : SphereMap} {c : Curve} (hc : c.trace ⊆ closure half) :
    mapK f c = c.map f := by
  unfold mapK
  exact if_pos hc

theorem mapK_not {f : SphereMap} {c : Curve} (hc : ¬c.trace ⊆ closure half) : mapK f c = c := by
  unfold mapK
  exact if_neg hc

theorem measurable_mapK {f : SphereMap} (hf : ContinuousOn f (closure half)) :
    Measurable (mapK f) := by
  classical
  have e : mapK f = {c : Curve | c.trace ⊆ closure half}.piecewise (fun c => c.map f) id := by
    funext c
    by_cases hc : c.trace ⊆ closure half
    · rw [mapK_of hc]
      exact (if_pos hc).symm
    · rw [mapK_not hc]
      exact (if_neg hc).symm
  rw [e]
  exact ContinuousOn.measurable_piecewise (continuousOn_map isClosed_closure.isCompact hf)
    continuous_id.continuousOn (isClosed_traceIn (K := closure half) isClosed_closure).measurableSet

theorem inChart_eq {f : SphereMap} {μ : Measure Curve} (hμ : ∀ᵐ c ∂μ, c.trace ⊆ closure half) :
    inChart f μ = μ.map (mapK f) := by
  unfold inChart
  refine Measure.map_congr ?_
  filter_upwards [hμ] with c hc
  exact (mapK_of hc).symm

/-- The preimage relation of a measurable reading. -/
def pre (g : Curve → Curve) (E : Set (Curve × Curve)) : Set (Curve × Curve) :=
  {p | (g p.1, g p.2) ∈ E}

theorem measurableSet_pre {g : Curve → Curve} (hg : Measurable g) {E : Set (Curve × Curve)}
    (hE : MeasurableSet E) : MeasurableSet (pre g E) :=
  ((hg.comp measurable_fst).prodMk (hg.comp measurable_snd)) hE

/-- A coupling of the laws read through `g` lifts to the laws. -/
theorem lift {E : Set (Curve × Curve)} (hE : MeasurableSet E) {g : Curve → Curve}
    (hg : Measurable g) {μ ν : Measure Curve} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : CoupledOn E (μ.map g) (ν.map g)) : CoupledOn (pre g E) μ ν :=
  N17_2Root.coupledOn_glue μ ν g g hg hg (measurableSet_pre hg hE) MeasurableSet.univ
    MeasurableSet.univ (by rw [compl_univ, measure_empty]) (by rw [compl_univ, measure_empty])
    (fun _ _ _ _ h => h) h

/-! ### The observation -/

/-- Pieces, active bits and order bits. -/
abbrev Idx := ℕ ⊕ ℕ ⊕ (ℕ × ℕ)

/-- A bit encoded by one of two curves. -/
def enc (c₀ c₁ : Curve) (b : Bool) : Curve := if b = true then c₁ else c₀

/-- The padded observation of a layout `(a, e)` and pieces `y`. -/
def pad (f : SphereMap) (c₀ c₁ : Curve) (a : ℕ → Bool) (e : ℕ → ℕ → Bool) (y : ℕ → Curve) :
    Idx → Curve
  | .inl i => if a i = true then mapK f (y i) else c₀
  | .inr (.inl i) => enc c₀ c₁ (a i)
  | .inr (.inr p) => enc c₀ c₁ (e p.1 p.2)

/-- The relation: `E32 ε m` on the pieces, the diagonal on the bits. -/
def Rel (ε : ℝ) (m : ℕ) : Idx → Set (Curve × Curve)
  | .inl _ => E32 ε m
  | .inr _ => {p | p.1 = p.2}

theorem isClosed_Rel (ε : ℝ) (m : ℕ) (k : Idx) : IsClosed (Rel ε m k) := by
  rcases k with i | k
  · exact isClosed_E32 ε m
  · exact isClosed_eq continuous_fst continuous_snd

theorem measurableSet_piRel (ε : ℝ) (m : ℕ) : MeasurableSet (piRel (Rel ε m)) := by
  have e : piRel (Rel ε m) =
      ⋂ k, (fun p : (Idx → Curve) × (Idx → Curve) => (p.1 k, p.2 k)) ⁻¹' Rel ε m k := by
    ext p
    simp [piRel]
  rw [e]
  exact MeasurableSet.iInter fun k =>
    (((measurable_pi_apply k).comp measurable_fst).prodMk
      ((measurable_pi_apply k).comp measurable_snd)) (isClosed_Rel ε m k).measurableSet

theorem fd_self_le (c : Curve) {ε : ℝ} (hε : 0 ≤ ε) : c.fd c ≤ ε := by
  rw [← CurveBorel.dist_eq_fd, dist_self]
  exact hε

/-- **One layout.** Independent pieces with coupled marginals at the active indices. -/
theorem layout_couple {f : SphereMap} (hf : ContinuousOn f (closure half)) (c₀ c₁ : Curve)
    {ε : ℝ} (hε : 0 ≤ ε) {m : ℕ} (a : ℕ → Bool) (e : ℕ → ℕ → Bool) {κ₁ κ₂ : Measure Curve}
    [IsProbabilityMeasure κ₁] [IsProbabilityMeasure κ₂] {y₁ y₂ : ℕ → Curve → Curve}
    (hy₁ : ∀ i, Measurable (y₁ i)) (hy₂ : ∀ i, Measurable (y₂ i))
    (hi₁ : iIndepFun (fun i : {i | a i = true} => y₁ i.val) κ₁)
    (hi₂ : iIndepFun (fun i : {i | a i = true} => y₂ i.val) κ₂)
    (hc : ∀ i, a i = true →
      CoupledOn (pre (mapK f) (E32 ε m)) (κ₁.map (y₁ i)) (κ₂.map (y₂ i))) :
    CoupledOn (piRel (Rel ε m)) (κ₁.map fun c => pad f c₀ c₁ a e fun i => y₁ i c)
      (κ₂.map fun c => pad f c₀ c₁ a e fun i => y₂ i c) := by
  let S : Set ℕ := {i | a i = true}
  have hE' : MeasurableSet (pre (mapK f) (E32 ε m)) :=
    measurableSet_pre (measurable_mapK hf) (isClosed_E32 ε m).measurableSet
  have h1 := coupledOn_of_indep (S := S) (fun i _ => (hy₁ i).aemeasurable)
    (fun i _ => (hy₂ i).aemeasurable) hi₁ hi₂ hE' (fun i hi => hc i hi)
  let ext : (S → Curve) → ℕ → Curve := fun w i => if h : a i = true then w ⟨i, h⟩ else c₀
  let g : (S → Curve) → Idx → Curve := fun w => pad f c₀ c₁ a e (ext w)
  have hg : Measurable g := by
    refine measurable_pi_iff.2 fun k => ?_
    rcases k with i | i | p
    · by_cases h : a i = true
      · have e1 : (fun w => g w (.inl i)) = fun w => mapK f (w ⟨i, h⟩) := by
          funext w
          simp [g, pad, ext, h]
        rw [e1]
        exact (measurable_mapK hf).comp (measurable_pi_apply _)
      · have e1 : (fun w => g w (.inl i)) = fun _ => c₀ := by
          funext w
          simp [g, pad, h]
        rw [e1]
        exact measurable_const
    · exact measurable_const
    · exact measurable_const
  have key : ∀ (y : ℕ → Curve → Curve) (hy : ∀ i, Measurable (y i)) (κ : Measure Curve),
      (κ.map fun c => pad f c₀ c₁ a e fun i => y i c) = (κ.map fun c (i : S) => y i.val c).map g := by
    intro y hy κ
    rw [Measure.map_map hg (measurable_pi_iff.2 fun i => hy i.val)]
    congr 1
    funext c k
    rcases k with i | i | p
    · by_cases h : a i = true
      · simp [g, pad, ext, h]
      · simp [g, pad, h]
    · rfl
    · rfl
  rw [key y₁ hy₁, key y₂ hy₂]
  refine coupledOn_map hg (measurableSet_piRel ε m) (fun p hp k => ?_) h1
  rcases k with i | i | q
  · by_cases h : a i = true
    · have := hp ⟨i, h⟩
      simpa [g, pad, ext, h, Rel, pre] using this
    · have e1 : ∀ w, g w (.inl i) = c₀ := fun w => by simp [g, pad, h]
      show (g p.1 (.inl i), g p.2 (.inl i)) ∈ E32 ε m
      rw [e1, e1]
      exact Or.inr (fd_self_le c₀ hε)
  · show g p.1 (.inr (.inl i)) = g p.2 (.inr (.inl i))
    rfl
  · show g p.1 (.inr (.inr q)) = g p.2 (.inr (.inr q))
    rfl

/-! ### The kernel sees the bits -/

theorem ae_bits {Λ κ : Type} [MeasurableSpace Λ] [Countable κ] {P : Measure Curve}
    [IsFiniteMeasure P] {F : Curve → Λ} {K : Λ → Measure Curve} (hF : Measurable F)
    (hK : Measurable K) (h : Given P F id K) (b : Λ → κ → Bool)
    (hb : ∀ k, Measurable fun L => b L k) :
    ∀ᵐ x ∂P.map F, ∀ᵐ c ∂K x, b (F c) = b x := by
  have h2 : ∀ᵐ x ∂P.map F, ∀ k (y : Bool),
      K x (F ⁻¹' ((fun L => b L k) ⁻¹' {y})) = ((fun L => b L k) ⁻¹' {y}).indicator 1 x := by
    rw [ae_all_iff]
    intro k
    rw [ae_all_iff]
    exact fun y => ae_given_preimage hF hK h ((hb k) (measurableSet_singleton y))
  filter_upwards [h2, h.2.2.2.1] with x hx hpx
  have h3 : ∀ k, ∀ᵐ c ∂K x, b (F c) k = b x k := fun k => by
    have e := hx k (b x k)
    rw [indicator_of_mem (show x ∈ (fun L => b L k) ⁻¹' {b x k} from rfl), Pi.one_apply] at e
    have hS : MeasurableSet (F ⁻¹' ((fun L => b L k) ⁻¹' {b x k})) :=
      hF ((hb k) (measurableSet_singleton _))
    rw [ae_iff]
    exact (prob_compl_eq_zero_iff hS).2 e
  filter_upwards [ae_all_iff.2 h3] with c hc
  exact funext hc

/-- A property of almost every curve holds for almost every curve of almost every kernel. -/
theorem ae_kernel {Λ : Type} [MeasurableSpace Λ] {P : Measure Curve} {F : Curve → Λ}
    {K : Λ → Measure Curve} (hF : Measurable F) (hK : Measurable K) (h : Given P F id K)
    {p : Curve → Prop} (hp : ∀ᵐ c ∂P, p c) : ∀ᵐ x ∂P.map F, ∀ᵐ c ∂K x, p c := by
  obtain ⟨N, hpN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hp)
  have hKN : Measurable fun x => K x N := (Measure.measurable_coe hNm).comp hK
  have e := h.2.2.2.2 univ N MeasurableSet.univ hNm
  have hs : {ω | F ω ∈ univ ∧ id ω ∈ N} = N := by
    ext ω
    simp
  rw [hs, hN0, preimage_univ, Measure.restrict_univ, ← lintegral_map hKN hF] at e
  have e2 := (lintegral_eq_zero_iff hKN).1 e.symm
  filter_upwards [e2] with x hx
  exact ae_iff.2 (measure_mono_null hpN hx)

/-! ### Mixing over the layout law -/

theorem map_bind' {Λ : Type} [MeasurableSpace Λ] {m : Measure Λ} {K : Λ → Measure Curve}
    (hK : Measurable K) {Z : Curve → Idx → Curve} (hZ : Measurable Z) :
    (m.bind K).map Z = m.bind fun L => (K L).map Z := by
  have hK' : Measurable fun L => (K L).map Z := (Measure.measurable_map Z hZ).comp hK
  ext B hB
  rw [Measure.map_apply hZ hB, Measure.bind_apply (hZ hB) hK.aemeasurable,
    Measure.bind_apply hB hK'.aemeasurable]
  refine lintegral_congr fun L => ?_
  rw [Measure.map_apply hZ hB]

/-- The observation of a curve with layout `D c` and pieces `y i c`. -/
def obs (f : SphereMap) (c₀ c₁ : Curve) {Λ : Type} (act : Λ → ℕ → Bool)
    (ear : Λ → ℕ → ℕ → Bool) (D : Curve → Λ) (y : ℕ → Curve → Curve) (c : Curve) : Idx → Curve :=
  pad f c₀ c₁ (act (D c)) (ear (D c)) fun i => y i c

theorem measurable_obs {f : SphereMap} (hf : ContinuousOn f (closure half)) (c₀ c₁ : Curve)
    {Λ : Type} [MeasurableSpace Λ] {act : Λ → ℕ → Bool} {ear : Λ → ℕ → ℕ → Bool}
    (hact : ∀ i, Measurable fun L => act L i) (hear : ∀ i j, Measurable fun L => ear L i j)
    {D : Curve → Λ} (hD : Measurable D) {y : ℕ → Curve → Curve} (hy : ∀ i, Measurable (y i)) :
    Measurable (obs f c₀ c₁ act ear D y) := by
  refine measurable_pi_iff.2 fun k => ?_
  rcases k with i | i | p
  · show Measurable fun c => if act (D c) i = true then mapK f (y i c) else c₀
    exact Measurable.ite (((hact i).comp hD) (measurableSet_singleton true))
      ((measurable_mapK hf).comp (hy i)) measurable_const
  · show Measurable fun c => if act (D c) i = true then c₁ else c₀
    exact Measurable.ite (((hact i).comp hD) (measurableSet_singleton true)) measurable_const
      measurable_const
  · show Measurable fun c => if ear (D c) p.1 p.2 = true then c₁ else c₀
    exact Measurable.ite (((hear p.1 p.2).comp hD) (measurableSet_singleton true))
      measurable_const measurable_const

/-- **Mixture.** Two laws with a common layout law, and kernels whose pieces are independent with
coupled marginals at almost every layout, have coupled observations. -/
theorem obs_couple {f : SphereMap} (hf : ContinuousOn f (closure half)) (c₀ c₁ : Curve) {ε : ℝ}
    (hε : 0 ≤ ε) {m : ℕ} {Λ : Type} [MeasurableSpace Λ] {act : Λ → ℕ → Bool}
    {ear : Λ → ℕ → ℕ → Bool} (hact : ∀ i, Measurable fun L => act L i)
    (hear : ∀ i j, Measurable fun L => ear L i j) {μ₁ μ₂ : Measure Curve}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] {D₁ D₂ : Curve → Λ}
    (hD₁ : Measurable D₁) (hD₂ : Measurable D₂) (hν : μ₁.map D₁ = μ₂.map D₂)
    {K₁ K₂ : Λ → Measure Curve} (hK₁ : Measurable K₁) (hK₂ : Measurable K₂)
    (hG₁ : Given μ₁ D₁ id K₁) (hG₂ : Given μ₂ D₂ id K₂) {y₁ y₂ : ℕ → Curve → Curve}
    (hy₁ : ∀ i, Measurable (y₁ i)) (hy₂ : ∀ i, Measurable (y₂ i))
    (hloc : ∀ᵐ L ∂μ₁.map D₁, iIndepFun (fun i : {i | act L i = true} => y₁ i.val) (K₁ L) ∧
      iIndepFun (fun i : {i | act L i = true} => y₂ i.val) (K₂ L) ∧
      ∀ i, act L i = true →
        CoupledOn (pre (mapK f) (E32 ε m)) ((K₁ L).map (y₁ i)) ((K₂ L).map (y₂ i))) :
    CoupledOn (piRel (Rel ε m)) (μ₁.map (obs f c₀ c₁ act ear D₁ y₁))
      (μ₂.map (obs f c₀ c₁ act ear D₂ y₂)) := by
  have hZ₁ := measurable_obs hf c₀ c₁ hact hear hD₁ hy₁
  have hZ₂ := measurable_obs hf c₀ c₁ hact hear hD₂ hy₂
  have e₁ : μ₁.map (obs f c₀ c₁ act ear D₁ y₁) =
      (μ₁.map D₁).bind fun L => (K₁ L).map (obs f c₀ c₁ act ear D₁ y₁) := by
    conv_lhs => rw [eq_bind_of_given hD₁ hK₁ hG₁]
    exact map_bind' hK₁ hZ₁
  have e₂ : μ₂.map (obs f c₀ c₁ act ear D₂ y₂) =
      (μ₁.map D₁).bind fun L => (K₂ L).map (obs f c₀ c₁ act ear D₂ y₂) := by
    conv_lhs => rw [eq_bind_of_given hD₂ hK₂ hG₂]
    rw [hν]
    exact map_bind' hK₂ hZ₂
  rw [e₁, e₂]
  have hp₂ : ∀ᵐ L ∂μ₁.map D₁, IsProbabilityMeasure (K₂ L) := hν ▸ hG₂.2.2.2.1
  let ear' : Λ → ℕ × ℕ → Bool := fun L p => ear L p.1 p.2
  have hear' : ∀ p, Measurable fun L => ear' L p := fun p => hear p.1 p.2
  have ba₁ := ae_bits hD₁ hK₁ hG₁ act hact
  have be₁ := ae_bits hD₁ hK₁ hG₁ ear' hear'
  have ba₂ : ∀ᵐ L ∂μ₁.map D₁, ∀ᵐ c ∂K₂ L, act (D₂ c) = act L := hν ▸ ae_bits hD₂ hK₂ hG₂ act hact
  have be₂ : ∀ᵐ L ∂μ₁.map D₁, ∀ᵐ c ∂K₂ L, ear' (D₂ c) = ear' L :=
    hν ▸ ae_bits hD₂ hK₂ hG₂ ear' hear'
  refine coupledOn_bind_pi (isClosed_Rel ε m) _ _ _ ((Measure.measurable_map _ hZ₁).comp hK₁)
    ((Measure.measurable_map _ hZ₂).comp hK₂) ?_ ?_
  · filter_upwards [hG₁.2.2.2.1, hp₂] with L h1 h2
    exact ⟨inferInstance, inferInstance⟩
  · filter_upwards [hloc, ba₁, be₁, ba₂, be₂, hG₁.2.2.2.1, hp₂] with L hL ha₁ he₁ ha₂ he₂ h1 h2
    have conv : ∀ (D : Curve → Λ) (y : ℕ → Curve → Curve) (κ : Measure Curve),
        (∀ᵐ c ∂κ, act (D c) = act L) → (∀ᵐ c ∂κ, ear' (D c) = ear' L) →
        κ.map (obs f c₀ c₁ act ear D y) = κ.map fun c => pad f c₀ c₁ (act L) (ear L) fun i => y i c := by
      intro D y κ ha he
      refine Measure.map_congr ?_
      filter_upwards [ha, he] with c hca hce
      have hce' : ear (D c) = ear L := funext fun i => funext fun j => congrFun hce (i, j)
      show pad f c₀ c₁ (act (D c)) (ear (D c)) (fun i => y i c) = _
      rw [hca, hce']
    rw [conv D₁ y₁ (K₁ L) ha₁ he₁, conv D₂ y₂ (K₂ L) ha₂ he₂]
    exact layout_couple hf c₀ c₁ hε (act L) (ear L) hy₁ hy₂ hL.1 hL.2.1 hL.2.2

end IGBlueprint.Lib.N17_2Layout
