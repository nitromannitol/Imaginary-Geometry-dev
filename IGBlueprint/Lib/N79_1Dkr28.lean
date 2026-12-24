import IGBlueprint.Lib.N79_1DkrBas
import IGBlueprint.Lib.GaMeasurable79
import IGBlueprint.Lib.N79_1CrossMeas
import IGBlueprint.Lib.N79_1CrossSets
import IGBlueprint.Lib.N79_1DiskMap
import IGBlueprint.Lib.N79_1RingCode
import IGBlueprint.Lib.N79_1RingMarked
import IGBlueprint.Lib.N80_4MapAnalytic
import IGBlueprint.Lib.N81_2FinGmkA
import IGBlueprint.Lib.N79_1Dkr03
import IGBlueprint.Lib.N79_1Dkr12
import IGBlueprint.Lib.N79_1Dkr22
import IGBlueprint.Lib.N79_1Dkr23
import IGBlueprint.Lib.N79_1Dkr24

/-! Taken over from the other group: `roots/79.1/Line1CutRef.lean`, branch `team/x2`, commit d5767ffc, text and names unchanged, from lines 33422 to 33856. What stands in our tree is imported and not repeated; `set_option maxHeartbeats` is left out. One change: `logPoint_measurable` uses `N79_1RingMarked.exists_code_map` of our tree. -/

/-! ### from Line1.lean -/
section

section Part_P36_cutWordMeas

section File_N79_1RingMarked

/-! A disc chart of the region cut off by two curves, together with a normalized map of the ring onto the region
left by a third curve, gives a point of the Borel graph of the codes, and its right edge is read from that code. -/
namespace IGBlueprint.Lib.N79_1RingMarked
open MeasureTheory Set Metric Filter TopologicalSpace IGBlueprint IGBlueprint.Lib.N79_1Cross
  IGBlueprint.Lib.N79_1Disk IGBlueprint.Lib.N79_1Ring IGBlueprint.Lib.N79_1RingCode IGBlueprint.Lib.N79_1Edge
open scoped Topology Real
attribute [local instance] sph_borel IGBlueprint.Lib.CurveBorel.sphMetric
  IGBlueprint.Lib.CurveBorel.sph_secondCountable

/-- A normalized disk chart of the region left by two curves is a point of the good codes. -/
theorem exists_disk_code {X : Type*} [MeasurableSpace X] (a b : X → Curve) (x : X) (D : SphereMap)
    (hp : pole ∈ cut a b x) (hD0 : D (pt 0) = pt 0) (hD : Extended D disc (region a b x))
    (hre : 0 < (deriv (localCoord D) 0).re) (him0 : (deriv (localCoord D) 0).im = 0) :
    ∃ f : Maps, DiskGood a b x f ∧ ∀ w : N79_1Disk.Ball, f w = D (pt (w : ℂ)) := by
  have hDisc : disc = pt '' ball (0 : ℂ) 1 := by
    unfold disc
    congr 1
  have hpr : pole ∉ region a b x := fun h => (connectedComponentIn_subset _ _ h) hp
  have hfinite : ∀ q ∈ region a b x, pt (value q) = q := by
    intro q hq
    induction q using OnePoint.rec with
    | infty => exact (hpr hq).elim
    | coe w => rfl
  obtain ⟨⟨-, hRreg, hbij, hDc, hDd⟩, hDcl⟩ := hD
  -- the chart in the finite coordinate
  set g : ℂ → ℂ := localCoord D with hg
  set R : Set ℂ := pt ⁻¹' region a b x with hR
  have hmemD : ∀ z ∈ ball (0 : ℂ) 1, pt z ∈ disc := fun z hz => hDisc ▸ mem_image_of_mem pt hz
  have hDR : ∀ z ∈ ball (0 : ℂ) 1, D (pt z) ∈ region a b x := fun z hz => hbij.mapsTo (hmemD z hz)
  have hptg : ∀ z ∈ ball (0 : ℂ) 1, pt (g z) = D (pt z) := fun z hz => hfinite _ (hDR z hz)
  have hgd : DifferentiableOn ℂ g (ball 0 1) := fun z hz =>
    (hDd z (hmemD z hz) fun h => hpr (h ▸ hDR z hz)).differentiableWithinAt
  have hgi : InjOn g (ball 0 1) := by
    intro z hz w hw h
    have : D (pt z) = D (pt w) := by rw [← hptg z hz, ← hptg w hw, h]
    exact OnePoint.coe_injective (hbij.injOn (hmemD z hz) (hmemD w hw) this)
  have hgim : g '' ball 0 1 = R := by
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      show pt (g z) ∈ region a b x
      rw [hptg z hz]
      exact hDR z hz
    · intro hw
      obtain ⟨q, hq, hqw⟩ := hbij.surjOn hw
      rw [hDisc] at hq
      obtain ⟨z, hz, rfl⟩ := hq
      refine ⟨z, hz, ?_⟩
      show value (D (pt z)) = w
      rw [hqw]
      rfl
  -- the closed disc map
  have hclos : ∀ w : Ball, pt (w : ℂ) ∈ closure disc := by
    intro w
    have : (w : ℂ) ∈ closure (ball (0 : ℂ) 1) := by
      rw [closure_ball _ one_ne_zero]
      exact w.2
    rw [hDisc]
    exact image_closure_subset_closure_image continuous_pt (mem_image_of_mem pt this)
  set f : Maps := ⟨fun w => D (pt (w : ℂ)),
    hDcl.comp_continuous (continuous_pt.comp continuous_subtype_val) hclos⟩ with hf
  have hfv : ∀ w : Ball, f w = D (pt (w : ℂ)) := fun _ => rfl
  have hfc' : ∀ z : ℂ, ‖z‖ ≤ 1 → f (clamp z) = D (pt z) := fun z hz => by
    rw [hfv, clamp_of_mem (mem_closedBall_zero_iff.2 hz)]
  have hfval : ∀ z ∈ ball (0 : ℂ) 1, fval f z = g z := by
    intro z hz
    unfold fval
    rw [hfc' z (mem_ball_zero_iff.1 hz).le]
    rfl
  have hedge : ∀ z : Ball, ‖(z : ℂ)‖ = 1 → f z ∉ region a b x := by
    intro z hz hzr
    have hzR : value (f z) ∈ R := by
      show pt (value (f z)) ∈ region a b x
      rw [hfinite _ hzr]
      exact hzr
    rw [← hgim] at hzR
    obtain ⟨w, hw, hwz⟩ := hzR
    have hfw : f z = D (pt w) := by rw [← hfinite _ hzr, ← hwz, hptg w hw]
    -- points near `z` are sent near `f z`, so by points near `w`
    obtain ⟨d, hd, hdb⟩ : ∃ d > 0, ball w d ⊆ ball (0 : ℂ) 1 ∧ (z : ℂ) ∉ closedBall w d := by
      have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.1 hw
      refine ⟨(1 - ‖w‖) / 2, by linarith, fun v hv => ?_, fun h => ?_⟩
      · rw [mem_ball, dist_eq_norm] at hv
        rw [mem_ball_zero_iff]
        have := norm_le_norm_add_norm_sub' v w
        linarith
      · rw [mem_closedBall, dist_eq_norm] at h
        have := norm_le_norm_add_norm_sub' (z : ℂ) w
        linarith
    have ho : IsOpen (g '' ball w d) := isOpen_image_of_injOn isOpen_ball hgd hgi isOpen_ball hdb.1
    have hopen : IsOpen (pt '' (g '' ball w d)) := OnePoint.isOpenEmbedding_coe.isOpenMap _ ho
    have hmemz : f z ∈ pt '' (g '' ball w d) := by
      refine ⟨g w, mem_image_of_mem g (mem_ball_self hd), ?_⟩
      rw [hptg w hw, hfw]
    have hev : ∀ᶠ v : Ball in 𝓝 z, f v ∈ pt '' (g '' ball w d) ∧ (v : ℂ) ∉ closedBall w d :=
      (f.continuous.continuousAt.eventually (hopen.mem_nhds hmemz)).and
        (continuous_subtype_val.continuousAt.eventually (isClosed_closedBall.isOpen_compl.mem_nhds hdb.2))
    obtain ⟨e, he, heb⟩ := Metric.eventually_nhds_iff.1 hev
    set t := min (e / 2) (1 / 2) with ht
    have ht0 : 0 < t := lt_min (half_pos he) (by norm_num)
    have ht1 : t ≤ e / 2 := min_le_left _ _
    have ht2 : t ≤ 1 / 2 := min_le_right _ _
    set v : ℂ := ((1 - t : ℝ) : ℂ) * z with hv
    have hvn : ‖v‖ = 1 - t := by
      rw [hv, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), hz, mul_one]
    have hvb : v ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, hvn]
      linarith
    have hvd : dist (⟨v, ball_subset_closedBall hvb⟩ : Ball) z < e := by
      rw [Subtype.dist_eq, dist_eq_norm]
      have : v - z = -((t : ℂ) * z) := by rw [hv]; push_cast; ring
      rw [this, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0.le, hz, mul_one]
      linarith
    obtain ⟨⟨q, ⟨u, hu, huq⟩, hqv⟩, hvw⟩ := heb hvd
    have h1 : D (pt u) = D (pt v) := by
      rw [← hptg u (hdb.1 hu), huq, hqv]
      rfl
    have h2 : u = v := OnePoint.coe_injective (hbij.injOn (hmemD u (hdb.1 hu)) (hmemD v hvb) h1)
    exact hvw (ball_subset_closedBall (h2 ▸ hu))
  have hdisk : DiskGood a b x f := by
    refine ⟨?_, ?_, hedge, ?_, ?_, ?_⟩
    · rw [hfc' 0 (by simp), hD0]
    · intro z hz
      exact connectedComponentIn_subset _ _ (hDR z (mem_ball_zero_iff.2 hz))
    · intro z w hz hw h
      have := hbij.injOn (hmemD z (mem_ball_zero_iff.2 hz)) (hmemD w (mem_ball_zero_iff.2 hw)) h
      exact Subtype.ext (OnePoint.coe_injective this)
    · intro i hi n
      obtain ⟨l, hl⟩ := exists_poly_approx hgd (isCompact_closedBall (centre i) (i.2 : ℝ)) hi
        (ε := 1 / (n + 1)) (by positivity)
      refine ⟨l, fun z _ => ?_⟩
      rw [hfval _ (hi z.2)]
      exact hl _ z.2
    · refine ⟨deriv g 0, ?_, hre, him0⟩
      have h00 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
      have hg0 : g 0 = 0 := by
        show value (D (pt 0)) = 0
        rw [hD0]
        rfl
      have hDa : HasDerivAt g (deriv g 0) 0 := (hgd.differentiableAt (isOpen_ball.mem_nhds h00)).hasDerivAt
      have h2 : ∀ n : ℕ, ((n : ℂ) + 2) ≠ 0 := fun n => by
        have : ((n + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
        exact_mod_cast this
      have hmem : ∀ n : ℕ, (1 / ((n : ℂ) + 2)) ∈ ball (0 : ℂ) 1 := by
        intro n
        rw [mem_ball_zero_iff, norm_div, norm_one]
        have : ‖(n : ℂ) + 2‖ = (n : ℝ) + 2 := by
          have h : (n : ℂ) + 2 = ((n + 2 : ℕ) : ℂ) := by push_cast; ring
          rw [h, Complex.norm_natCast]
          push_cast
          ring
        rw [this, div_lt_one (by positivity)]
        have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        linarith
      have ht : Tendsto (fun n : ℕ => 1 / ((n : ℂ) + 2)) atTop (𝓝[≠] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => one_div_ne_zero (h2 n)⟩
        refine ((tendsto_add_atTop_iff_nat 1).2 tendsto_one_div_add_atTop_nhds_zero_nat).congr fun n => ?_
        push_cast
        ring_nf
      refine (hDa.tendsto_slope.comp ht).congr fun n => ?_
      have := h2 n
      rw [hfval _ (hmem n)]
      simp only [Function.comp, slope_def_field, hg0, sub_zero]
      field_simp
  exact ⟨f, hdisk, hfv⟩

end IGBlueprint.Lib.N79_1RingMarked

end File_N79_1RingMarked

/-! ## The logarithm of a marked cut is measurable in the pair (cut, point) -/
section File_LogPointMeas

namespace IGBlueprint.CutPoint
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Metric Filter TopologicalSpace IGBlueprint IGBlueprint.Lib
  IGBlueprint.Lib.N79_1Cross IGBlueprint.Lib.N79_1Disk IGBlueprint.Lib.N79_1RingCode
open scoped NNReal ENNReal Real Classical Topology
attribute [local instance] sph_borel IGBlueprint.Lib.CurveBorel.sphMetric IGBlueprint.Lib.CurveBorel.sph_secondCountable

/-! ## The records are standard Borel (copy of `neon4/lean/IGBlueprint/Lib/N79_1Standard.lean`) -/
theorem standard_of_equiv {α β : Type*} [mα : MeasurableSpace α] [MeasurableSpace β] [StandardBorelSpace β]
    (e : α ≃ᵐ β) : StandardBorelSpace α := by
  obtain ⟨tβ, hbβ, hpβ⟩ := StandardBorelSpace.polish (α := β)
  letI t : TopologicalSpace α := TopologicalSpace.induced e inferInstance
  have h : α ≃ₜ β :=
    { e.toEquiv with
      continuous_toFun := continuous_induced_dom
      continuous_invFun := by
        refine continuous_induced_rng.2 ?_
        have : (e ∘ e.toEquiv.invFun) = id := funext e.toEquiv.right_inv
        rw [this]
        exact continuous_id }
  have : PolishSpace α := h.isClosedEmbedding.polishSpace
  have : BorelSpace α := by
    refine ⟨?_⟩
    exact e.measurableEmbedding.comap_eq.symm.trans
      ((congrArg (MeasurableSpace.comap e) hbβ.measurable_eq).trans borel_comap.symm)
  infer_instance

theorem standard_of_observed {Ω X : Type} [MeasurableSpace X] [StandardBorelSpace X] (F : Ω → X) (G : X → Ω)
    (hG : ∀ ω, G (F ω) = ω) (hF : ∀ x, F (G x) = x) : @StandardBorelSpace Ω (observed F) := by
  letI : MeasurableSpace Ω := observed F
  refine standard_of_equiv
    { toFun := F, invFun := G, left_inv := hG, right_inv := hF,
      measurable_toFun := comap_measurable F, measurable_invFun := ?_ }
  refine measurable_comap_iff.2 ?_
  have : F ∘ G = id := funext hF
  show Measurable (F ∘ G)
  rw [this]
  exact measurable_id

theorem option_standard {α : Type} [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α] :
    StandardBorelSpace (Option α) := by
  classical
  obtain ⟨a₀⟩ := ‹Nonempty α›
  let s : Set (Bool × α) := {x | x.1 = true ∨ x.2 = a₀}
  have hs : MeasurableSet s :=
    (measurable_fst (measurableSet_singleton true)).union (measurable_snd (measurableSet_singleton a₀))
  have := hs.standardBorel
  let f : Option α → s := fun o => o.elim ⟨(false, a₀), Or.inr rfl⟩ fun a => ⟨(true, a), Or.inl rfl⟩
  let g : s → Option α := fun x => if x.1.1 then some x.1.2 else none
  have hsome : Measurable (some : α → Option α) := by
    refine measurable_generateFrom fun B hB => ?_
    rcases hB with rfl | ⟨A, hA, rfl⟩
    · have : (some : α → Option α) ⁻¹' {none} = ∅ := by ext; simp
      rw [this]; exact MeasurableSet.empty
    · rwa [(Option.some_injective α).preimage_image]
  have hk : Measurable (fun o : Option α => (f o).1) := by
    intro B hB
    have e : (fun o => (f o).1) ⁻¹' B =
        some '' ((fun a => ((true, a) : Bool × α)) ⁻¹' B) ∪ ({none} ∩ {_o | (false, a₀) ∈ B}) := by
      ext (_ | a) <;> simp [f]
    rw [e]
    refine (MeasurableSpace.measurableSet_generateFrom
      (Or.inr ⟨_, measurable_prodMk_left hB, rfl⟩)).union ?_
    by_cases h : (false, a₀) ∈ B
    · simp only [h, setOf_true, inter_univ]
      exact MeasurableSpace.measurableSet_generateFrom (Or.inl rfl)
    · simp only [h, setOf_false, inter_empty]; exact MeasurableSet.empty
  have hf : Measurable f := hk.subtype_mk
  refine standard_of_equiv
    { toFun := f, invFun := g, left_inv := ?_, right_inv := ?_, measurable_toFun := hf, measurable_invFun := ?_ }
  · rintro (_ | a) <;> simp [f, g]
  · rintro ⟨⟨b, a⟩, h⟩
    cases b
    · have : a = a₀ := h.resolve_left (by simp)
      subst this
      simp [f, g]
    · simp [f, g]
  · exact Measurable.ite ((measurable_fst.comp measurable_subtype_coe) (measurableSet_singleton true))
      (hsome.comp (measurable_snd.comp measurable_subtype_coe)) measurable_const

theorem list_standard {α : Type} [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α] :
    StandardBorelSpace (List α) := by
  classical
  have : StandardBorelSpace (Option α) := option_standard
  let E : List α → (ℕ → Option α) := fun l i => l[i]?
  let s : Set (ℕ → Option α) := {f | ∃ n, ∀ i, f i = none ↔ n ≤ i}
  have hs : MeasurableSet s := by
    have : s = ⋃ n, ⋂ i, {f : ℕ → Option α | f i = none ↔ n ≤ i} := by
      ext f; simp [s]
    rw [this]
    refine MeasurableSet.iUnion fun n => MeasurableSet.iInter fun i => ?_
    have hnone : MeasurableSet ({none} : Set (Option α)) :=
      MeasurableSpace.measurableSet_generateFrom (Or.inl rfl)
    have h0 : MeasurableSet {f : ℕ → Option α | f i = none} := by
      show MeasurableSet ((fun f : ℕ → Option α => f i) ⁻¹' {none})
      exact measurable_pi_apply i hnone
    by_cases h : n ≤ i
    · simpa only [h, iff_true] using h0
    · simp only [h, iff_false]; exact h0.compl
  have := hs.standardBorel
  have hmem : ∀ l, E l ∈ s := fun l => ⟨l.length, fun i => List.getElem?_eq_none_iff⟩
  choose len hlen using fun f : s => f.2
  have hsome : ∀ (f : s) (i : Fin (len f)), (f.1 i).isSome := fun f i => by
    rw [Option.isSome_iff_ne_none, Ne, hlen f]
    exact not_le.2 i.2
  let D : s → List α := fun f => List.ofFn fun i : Fin (len f) => (f.1 i).get (hsome f i)
  have hED : ∀ f : s, E (D f) = f.1 := by
    intro f
    funext i
    simp only [E, D, List.getElem?_ofFn]
    split_ifs with h
    · simp
    · exact ((hlen f i).2 (not_lt.1 h)).symm
  have hinj : Function.Injective E := fun a b h => List.ext_getElem? fun i => congrFun h i
  refine standard_of_equiv
    { toFun := fun l => ⟨E l, hmem l⟩, invFun := D, left_inv := fun l => hinj (hED _),
      right_inv := fun f => Subtype.ext (hED f),
      measurable_toFun := (comap_measurable E).subtype_mk, measurable_invFun := ?_ }
  refine measurable_comap_iff.2 ?_
  have : E ∘ D = Subtype.val := funext hED
  show Measurable (E ∘ D)
  rw [this]
  exact measurable_subtype_coe

set_option synthInstance.maxSize 1000 in
theorem outer_standard : StandardBorelSpace OuterObservation := by
  have : StandardBorelSpace Marks := list_standard (α := ℝ × ℝ)
  exact standard_of_observed
    (fun M : OuterObservation => (M.paths, M.receiverEnds, M.jumps, M.offsets, M.seeds, M.spots))
    (fun x => ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2⟩) (fun _ => rfl) (fun _ => rfl)

set_option synthInstance.maxSize 1000 in
theorem cut_standard : StandardBorelSpace AnnularCut := by
  have : StandardBorelSpace OuterObservation := outer_standard
  exact standard_of_observed
    (fun I : AnnularCut => (I.outer, I.stub, I.time, I.modulus, I.driver, I.force))
    (fun x => ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2⟩) (fun _ => rfl) (fun _ => rfl)

theorem measurable_value : Measurable (value : Sph → ℂ) := by
  refine measurable_of_continuousOn_compl_singleton (OnePoint.infty : Sph) ?_
  intro p hp
  induction p using OnePoint.rec with
  | infty => exact (hp rfl).elim
  | coe z => exact (OnePoint.continuousAt_coe.2 (show ContinuousAt (fun z : ℂ => z) z from
      continuousAt_id)).continuousWithinAt

/-- The value of the disk map at the coded point depends measurably on the parameter and the point. -/
theorem exists_point_code {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] {a b c : X → Curve} {s : X → ℝ}
    (ha : Measurable a) (hb : Measurable b) (hc : Measurable c) (hs : Measurable s) :
    ∃ θ : X × ℂ → ℂ, Measurable θ ∧ ∀ x (f : Maps) (κ : Code), (x, f, κ) ∈ Graph a b c s →
      ∀ w, θ (x, w) = value (f (ret (sfun κ (s x) w))) := by
  have := maps_standard
  have := code_standard
  have hG := measurableSet_graph ha hb hc hs
  have : StandardBorelSpace (Graph a b c s) := hG.standardBorel
  have hinj : Function.Injective fun q : Graph a b c s => q.1.1 := by
    rintro ⟨⟨x, f, κ⟩, h⟩ ⟨⟨x', f', κ'⟩, h'⟩ he
    have hx : x = x' := he
    subst hx
    have hf := diskGood_unique h.1 h.2.1 h'.2.1
    subst hf
    have hk := annGood_unique h.2.2 h'.2.2
    subst hk
    rfl
  have hemb : MeasurableEmbedding fun q : Graph a b c s => q.1.1 :=
    (measurable_fst.comp measurable_subtype_coe).measurableEmbedding hinj
  have hprod := hemb.prodMap (MeasurableEmbedding.id : MeasurableEmbedding (id : ℂ → ℂ))
  have hE : Measurable fun q : Graph a b c s × ℂ =>
      value (q.1.1.2.1 (ret (sfun q.1.1.2.2 (s q.1.1.1) q.2))) := by
    have hsx : Measurable fun q : Graph a b c s × ℂ => s q.1.1.1 :=
      hs.comp (measurable_fst.comp (measurable_subtype_coe.comp measurable_fst))
    have hκ : Measurable fun q : Graph a b c s × ℂ => q.1.1.2.2 :=
      measurable_snd.comp (measurable_snd.comp (measurable_subtype_coe.comp measurable_fst))
    have hf : Measurable fun q : Graph a b c s × ℂ => q.1.1.2.1 :=
      measurable_fst.comp (measurable_snd.comp (measurable_subtype_coe.comp measurable_fst))
    have hsfun : Measurable fun q : Graph a b c s × ℂ => sfun q.1.1.2.2 (s q.1.1.1) q.2 := by
      have hev : Measurable fun p : Code × Dom => p.1 p.2 := continuous_eval.measurable
      have hproj : Measurable proj := by
        classical
        have h := Measurable.dite (s := Ioo (0 : ℝ) 1) (f := fun u : Ioo (0 : ℝ) 1 => u)
          (g := fun _ : ((Ioo (0 : ℝ) 1)ᶜ : Set ℝ) => (⟨1 / 2, by norm_num, by norm_num⟩ : Ioo (0 : ℝ) 1))
          measurable_id measurable_const measurableSet_Ioo
        unfold proj
        convert h
      exact hev.comp (hκ.prodMk ((hproj.comp (measurable_const.sub
        ((Complex.measurable_re.comp measurable_snd).div hsx))).prodMk
        (Circle.exp.continuous.measurable.comp (Complex.measurable_im.comp measurable_snd))))
    have hev : Measurable fun p : Maps × N79_1Disk.Ball => p.1 p.2 := continuous_eval.measurable
    exact measurable_value.comp (hev.comp (hf.prodMk (continuous_ret.measurable.comp hsfun)))
  refine ⟨Function.extend (Prod.map (fun q : Graph a b c s => q.1.1) id)
    (fun q => value (q.1.1.2.1 (ret (sfun q.1.1.2.2 (s q.1.1.1) q.2)))) (fun _ => 0),
    hprod.measurable_extend hE measurable_const, fun x f κ h w => ?_⟩
  exact hprod.injective.extend_apply _ _ (⟨(x, f, κ), h⟩, w)

/-- The tip line starts at the seed, so the seed is in the hull of the stub. -/
theorem zero_mem_fill (I : AnnularCut) (hI : I.marked) : pt 0 ∈ I.fill := by
  obtain ⟨e, hgen, hstub, -⟩ := hI.2.2.2.2.2.2.2.1
  have hg := hgen I.time
  set f : ℝ → Sph := fun t => if t ≤ 0 then pt 0 else pt (e.η (I.time + Real.log t)) with hf
  have hcont : ContinuousOn f unitInterval := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with h0 | h0
    · subst h0
      have hf0 : f 0 = pt 0 := by simp [hf]
      rw [ContinuousWithinAt, hf0]
      have h1 : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 (pt 0)) := by
        have h2 : Tendsto (fun t : ℝ => I.time + Real.log t) (𝓝[>] (0 : ℝ)) atBot :=
          tendsto_atBot_add_const_left _ _ Real.tendsto_log_nhdsGT_zero
        have h3 : Tendsto (fun t : ℝ => pt (e.η (I.time + Real.log t))) (𝓝[>] (0 : ℝ)) (𝓝 (pt 0)) :=
          (OnePoint.continuous_coe.tendsto 0).comp (hg.1.comp h2)
        refine h3.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s hs
        simp [hf, not_le.2 (show (0 : ℝ) < s from hs)]
      have h4 : unitInterval ⊆ insert (0 : ℝ) (Ioi 0) := fun s hs => by
        rcases eq_or_lt_of_le hs.1 with h | h
        · exact Or.inl h.symm
        · exact Or.inr h
      refine Tendsto.mono_left ?_ (nhdsWithin_mono _ h4)
      rw [nhdsWithin_insert]
      refine Tendsto.sup ?_ h1
      rw [← hf0]
      exact tendsto_pure_nhds f 0
    · have hlog : ContinuousWithinAt (fun s : ℝ => I.time + Real.log s) (Ioc 0 1) t :=
        (continuousAt_const.add (Real.continuousAt_log h0.ne')).continuousWithinAt
      have hmaps : MapsTo (fun s : ℝ => I.time + Real.log s) (Ioc 0 1) (Iic I.time) :=
        fun s hs => by
          have := Real.log_nonpos hs.1.le hs.2
          show I.time + Real.log s ≤ I.time
          linarith
      have h1 : ContinuousWithinAt (fun s : ℝ => pt (e.η (I.time + Real.log s))) (Ioc 0 1) t :=
        OnePoint.continuous_coe.continuousAt.comp_continuousWithinAt
          (ContinuousWithinAt.comp (hg.2.2.1 _ (hmaps ⟨h0, ht.2⟩)) hlog hmaps)
      have h2 : ContinuousWithinAt f (Ioc 0 1) t :=
        h1.congr (fun s hs => by simp [hf, not_le.2 hs.1]) (by simp [hf, not_le.2 h0])
      refine h2.mono_of_mem_nhdsWithin ?_
      refine mem_nhdsWithin.2 ⟨Ioi 0, isOpen_Ioi, h0, fun s hs => ⟨hs.1, hs.2.2⟩⟩
  have h0 : pt 0 ∈ I.stub.trace := by
    have h : I.stub = Curve.ofFun f := hstub
    rw [h, IGBlueprint.Lib.N30_2Trace.trace_ofFun hcont]
    exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [hf]⟩
  intro hc
  exact (connectedComponentIn_subset _ _ hc) h0

/-- The logarithm of a marked cut is read from a measurable function of the pair (cut, point). -/
theorem logPoint_measurable : ∃ Λ : AnnularCut × ℂ → ℂ, Measurable Λ ∧
    ∀ J : AnnularCut, J.marked → ∀ w ∈ J.openStrip, value (J.logPoint w) = Λ (J, w) := by
  have := cut_standard
  have h1 : Measurable (fun I : AnnularCut => (I.outer, I.stub, I.time, I.modulus, I.driver, I.force)) :=
    comap_measurable _
  have h2 : Measurable (fun M : OuterObservation =>
      (M.paths, M.receiverEnds, M.jumps, M.offsets, M.seeds, M.spots)) := comap_measurable _
  have hp : Measurable (fun I : AnnularCut => I.outer.paths) := h2.fst.comp h1.fst
  obtain ⟨θ, hθ, h⟩ := exists_point_code (X := AnnularCut) (a := fun I => I.outer.paths.1)
    (b := fun I => I.outer.paths.2) (c := fun I => I.stub) (s := fun I => I.modulus) hp.fst hp.snd h1.snd.fst
    h1.snd.snd.snd.fst
  refine ⟨θ, hθ, fun J hJ w hw => ?_⟩
  obtain ⟨hgood, hfill, hfc, hs, hm, -, -, -, hfits⟩ := id hJ
  obtain ⟨hg1, -, h0, hD, hre, him, -⟩ := hgood
  have hpole : pole ∈ N79_1Disk.cut (fun I : AnnularCut => I.outer.paths.1) (fun I => I.outer.paths.2) J :=
    Or.inl ⟨1, ⟨zero_le_one, le_rfl⟩, hg1⟩
  obtain ⟨f, κ, hG, -, hval⟩ := IGBlueprint.Lib.N79_1RingMarked.exists_code_map (fun I : AnnularCut => I.outer.paths.1)
    (fun I => I.outer.paths.2) (fun I => I.stub) (fun I => I.modulus) J J.outer.diskChart J.map hpole h0 hD
    hre him hs (zero_mem_fill J hJ) hfill hfc hm hfits.1 hfits.2.2
  rw [h J f κ hG w]
  exact congrArg value (hval.1 w hw).2

end IGBlueprint.CutPoint

end File_LogPointMeas

end Part_P36_cutWordMeas

end
