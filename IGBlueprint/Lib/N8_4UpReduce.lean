import IGBlueprint.Lib.N8_4Defs
import IGBlueprint.Lib.N8_2ArcLaw
import IGBlueprint.Lib.N42_1ListCode
import LQGMetric.Papers.DFGPS.L2_17Core3B
import LQGMetric.Field.StandardBorelRange
/-! 8.4, `upMatch`: it is enough that the law of the observation of the up pass with a small bottom
insertion converges weakly to the law of the observation of the old pass. The coupling is then made
by Skorokhod's representation and by drawing each arc from its conditional law. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical unitInterval BoundedContinuousFunction
open IGBlueprint.Lib.N8_2Arc
open IGBlueprint.Lib.N42_1ChartRead (K)
namespace IGBlueprint.Lib.N8_4

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
local instance : CompactSpace K := isCompact_iff_compactSpace.1 isClosed_closure.isCompact

local instance : PolishSpace C(K,Sph) := by
  have h1 : SecondCountableTopology C(K,Sph) := inferInstance
  have h2 : TopologicalSpace.IsCompletelyMetrizableSpace C(K,Sph) :=
    MetricSpace.toIsCompletelyMetrizableSpace
  exact inferInstance

/-- Chart, number of old steps, the old steps, the bottom value and the new first position. -/
abbrev Code := C(K,Sph) × ℕ × (ℕ → ℝ × ℝ) × ℝ × ℝ

def codeOld (y : View) : Code :=
  (y.1, y.2.steps.length, fun j => y.2.steps.getD j (0,0), y.2.bottom, 0)

def codeNew (v : View) : Code :=
  (v.1, v.2.steps.length - 1, fun j => v.2.steps.getD (j+1) (0,0),
    (v.2.steps.getD 0 (0,0)).2, (v.2.steps.getD 0 (0,0)).1)

def GoodView (y : View) : Prop :=
  y.2.valid ∧ y.2.bottom < 0 ∧ (∀ r, 0 ≤ r → y.2.val r ≤ 0) ∧ (∀ j, y.2.diff j ≠ 0)

def NewShape (D : Finset ℝ) (v : View) : Prop :=
  v.2.valid ∧ v.2.bottom = 0 ∧ v.2.steps ≠ [] ∧ ∀ x ∈ v.2.steps, x.2 ∈ D

/-- What remains to be proved for `upMatch`. -/
def ObsLimit (k : ℝ) : Prop :=
  ∀ (w : Wall) (a : ℕ → ℝ), w.valid → w.bottom < 0 →
    (∀ n, 0 < a n ∧ ∀ i, a n < w.pos i) → Tendsto a atTop (𝓝 0) →
    (∀ᵐ c ∂passLaw k .left w, GoodView (obs w c)) ∧
    (∃ D : Finset ℝ, ∀ n, ∀ᵐ c ∂passLaw k .left (w.changeBottom (a n)),
      NewShape D (obs (w.changeBottom (a n)) c)) ∧
    ∀ g : Code →ᵇ ℝ,
      Tendsto (fun n => ∫ c, g (codeNew (obs (w.changeBottom (a n)) c))
          ∂passLaw k .left (w.changeBottom (a n))) atTop
        (𝓝 (∫ c, g (codeOld (obs w c)) ∂passLaw k .left w))

theorem measurable_wall_bottom : Measurable fun w : Wall => w.bottom :=
  (comap_measurable (fun w : Wall => (w.bottom,w.steps))).fst

theorem measurable_wall_steps : Measurable fun w : Wall => w.steps :=
  (comap_measurable (fun w : Wall => (w.bottom,w.steps))).snd

theorem measurable_stepsAt (j : ℕ) : Measurable fun v : View => v.2.steps.getD j (0,0) :=
  (N42_1ListCode.measurable_getD (0,0) j).comp (measurable_wall_steps.comp measurable_snd)

theorem measurable_stepsLength : Measurable fun v : View => v.2.steps.length :=
  N42_1ListCode.measurable_length.comp (measurable_wall_steps.comp measurable_snd)

theorem measurable_codeOld : Measurable codeOld :=
  measurable_fst.prodMk (measurable_stepsLength.prodMk
    ((measurable_pi_iff.2 fun j => measurable_stepsAt j).prodMk
      ((measurable_wall_bottom.comp measurable_snd).prodMk measurable_const)))

theorem measurable_codeNew : Measurable codeNew :=
  measurable_fst.prodMk ((measurable_stepsLength.sub_const 1).prodMk
    ((measurable_pi_iff.2 fun j => measurable_stepsAt (j+1)).prodMk
      ((measurable_stepsAt 0).snd.prodMk (measurable_stepsAt 0).fst)))

/-! ### The deterministic step -/

theorem wall_valid_iff (u : Wall) :
    u.valid ↔ (u.steps.map Prod.fst).Pairwise (· < ·) ∧ ∀ x ∈ u.steps, 0 < x.1 := by
  constructor
  · rintro ⟨hm, hp⟩
    refine ⟨?_, fun x hx => ?_⟩
    · rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      rw [List.length_map] at hi hj
      have := hm (a := (⟨i,hi⟩ : Fin u.steps.length)) (b := ⟨j,hj⟩) hij
      simpa [Wall.pos] using this
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
      simpa [Wall.pos] using hp ⟨i,hi⟩
  · rintro ⟨hm, hp⟩
    refine ⟨fun i j hij => ?_, fun i => ?_⟩
    · have h := (List.pairwise_iff_getElem.1 hm) i.1 j.1
        (by rw [List.length_map]; exact i.2) (by rw [List.length_map]; exact j.2) hij
      simpa [Wall.pos] using h
    · simpa [Wall.pos] using hp _ (List.getElem_mem i.2)

theorem eventually_eq_of_finset {D : Finset ℝ} {x : ℕ → ℝ} {l : ℝ} (h : Tendsto x atTop (𝓝 l))
    (hx : ∀ᶠ n in atTop, x n ∈ D) : ∀ᶠ n in atTop, x n = l := by
  have ho : IsOpen (((D.erase l : Finset ℝ) : Set ℝ)ᶜ) := (D.erase l).finite_toSet.isClosed.isOpen_compl
  filter_upwards [h.eventually_mem (ho.mem_nhds (by simp)), hx] with n h1 h2
  by_contra hne
  exact h1 (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hne, h2⟩))

theorem opens_of_tendsto {D : Finset ℝ} {y : View} {v : ℕ → View} (hy : GoodView y)
    (hv : ∀ n, NewShape D (v n))
    (ht : Tendsto (fun n => codeNew (v n)) atTop (𝓝 (codeOld y))) : OpensAtBottom y v := by
  obtain ⟨hyv, hyb, hyval, hyd⟩ := hy
  set m := y.2.steps.length with hm
  have hchart : Tendsto (fun n => (v n).1) atTop (𝓝 y.1) := ht.fst_nhds
  have hlen : ∀ᶠ n in atTop, (v n).2.steps.length - 1 = m := by
    have h := ht.snd_nhds.fst_nhds
    rw [nhds_discrete, tendsto_pure] at h
    exact h
  have hst : ∀ j, Tendsto (fun n => (v n).2.steps.getD (j+1) (0,0)) atTop
      (𝓝 (y.2.steps.getD j (0,0))) := fun j => by
    have h := ht.snd_nhds.snd_nhds.fst_nhds
    exact (tendsto_pi_nhds.1 h) j
  have hbot : Tendsto (fun n => ((v n).2.steps.getD 0 (0,0)).2) atTop (𝓝 y.2.bottom) :=
    ht.snd_nhds.snd_nhds.snd_nhds.fst_nhds
  have he : Tendsto (fun n => ((v n).2.steps.getD 0 (0,0)).1) atTop (𝓝 0) :=
    ht.snd_nhds.snd_nhds.snd_nhds.snd_nhds
  have hmem : ∀ n i, i < (v n).2.steps.length → ((v n).2.steps.getD i (0,0)).2 ∈ D := by
    intro n i hi
    rw [List.getD_eq_getElem _ _ hi]
    exact (hv n).2.2.2 _ (List.getElem_mem hi)
  have hb : ∀ᶠ n in atTop, ((v n).2.steps.getD 0 (0,0)).2 = y.2.bottom :=
    eventually_eq_of_finset hbot (Eventually.of_forall fun n =>
      hmem n 0 (List.length_pos_of_ne_nil (hv n).2.2.1))
  have hinc : ∀ᶠ n in atTop, ∀ j ∈ Finset.range m,
      ((v n).2.steps.getD (j+1) (0,0)).2 = (y.2.steps.getD j (0,0)).2 := by
    rw [eventually_all_finset]
    intro j hj
    refine eventually_eq_of_finset (D := D) (hst j).snd_nhds ?_
    filter_upwards [hlen] with n hn
    exact hmem n (j+1) (by have := Finset.mem_range.1 hj; omega)
  let P : ℕ → Prop := fun n => (v n).2.steps.length = m+1 ∧
    ((v n).2.steps.getD 0 (0,0)).2 = y.2.bottom ∧
    ∀ j < m, ((v n).2.steps.getD (j+1) (0,0)).2 = (y.2.steps.getD j (0,0)).2
  have hP : ∀ᶠ n in atTop, P n := by
    filter_upwards [hlen, hb, hinc] with n h1 h2 h3
    have := List.length_pos_of_ne_nil (hv n).2.2.1
    exact ⟨by omega, h2, fun j hj => h3 j (Finset.mem_range.2 hj)⟩
  let e0 : ℝ := min 1 ((y.2.steps.head?.map Prod.fst).getD 1) / 2
  let wn : ℕ → Wall := fun n => if P n then ⟨y.2.bottom, (v n).2.steps.tail⟩ else y.2
  let an : ℕ → ℝ := fun n => if P n then ((v n).2.steps.getD 0 (0,0)).1 else e0
  have hsplit : ∀ n, P n → ∃ h t, (v n).2.steps = h :: t ∧ t.length = m := by
    intro n hn
    cases hl : (v n).2.steps with
    | nil => exact absurd hl (hv n).2.2.1
    | cons h t =>
      refine ⟨h, t, rfl, ?_⟩
      have := hn.1
      rw [hl] at this
      simpa using this
  have hgood : ∀ n, P n → (wn n).valid ∧ (wn n).bottom = y.2.bottom ∧
      (wn n).steps.map Prod.snd = y.2.steps.map Prod.snd ∧
      0 < an n ∧ (∀ i, an n < (wn n).pos i) ∧
      (v n).2 = ⟨0, (an n, y.2.bottom) :: (wn n).steps⟩ := by
    intro n hn
    obtain ⟨h, t, hl, htl⟩ := hsplit n hn
    have hw : wn n = ⟨y.2.bottom, t⟩ := by simp only [wn, if_pos hn, hl, List.tail_cons]
    have ha : an n = h.1 := by simp only [an, if_pos hn, hl, List.getD_cons_zero]
    have hval := (wall_valid_iff _).1 (hv n).1
    rw [hl, List.map_cons, List.pairwise_cons] at hval
    obtain ⟨⟨hh, htp⟩, hpos⟩ := hval
    have hh2 : h.2 = y.2.bottom := by
      have := hn.2.1
      rwa [hl, List.getD_cons_zero] at this
    refine ⟨?_, by rw [hw], ?_, ?_, ?_, ?_⟩
    · rw [hw, wall_valid_iff]
      exact ⟨htp, fun x hx => hpos x (List.mem_cons_of_mem _ hx)⟩
    · rw [hw]
      refine List.ext_getElem (by simp [htl, hm]) fun i hi hi' => ?_
      rw [List.length_map] at hi hi'
      have := hn.2.2 i (by omega)
      rw [hl, List.getD_cons_succ, List.getD_eq_getElem _ _ hi,
        List.getD_eq_getElem _ _ hi'] at this
      simpa using this
    · rw [ha]
      exact hpos h List.mem_cons_self
    · intro i
      rw [ha]
      have hi : i.1 < t.length := by
        have key : ∀ (u : Wall) (i : u.Idx), u = ⟨y.2.bottom, t⟩ → i.1 < t.length := by
          intro u i hu
          subst hu
          exact i.2
        exact key _ i hw
      have hpi : (wn n).pos i = (t[i.1]'hi).1 := by
        have key : ∀ (u : Wall) (i : u.Idx) (hu : u = ⟨y.2.bottom, t⟩) (hi : i.1 < t.length),
            u.pos i = (t[i.1]'hi).1 := by
          intro u i hu hi
          subst hu
          rfl
        exact key _ i hw hi
      rw [hpi]
      exact hh _ (List.mem_map_of_mem (List.getElem_mem hi))
    · have h1 : (v n).2 = ⟨(v n).2.bottom, (v n).2.steps⟩ := rfl
      rw [h1, (hv n).2.1, hl, ha, hw, ← hh2]
  have hyl := (wall_valid_iff _).1 hyv
  have he0 : 0 < e0 ∧ ∀ i, e0 < y.2.pos i := by
    cases hl : y.2.steps with
    | nil =>
      refine ⟨by simp only [e0, hl]; norm_num, fun i => ?_⟩
      have := i.2
      simp [hl] at this
    | cons h t =>
      have hh : 0 < h.1 := hyl.2 h (by rw [hl]; exact List.mem_cons_self)
      have hee : e0 = min 1 h.1 / 2 := by simp [e0, hl]
      have h1 : 0 < min 1 h.1 := lt_min one_pos hh
      refine ⟨by rw [hee]; positivity, fun i => ?_⟩
      have h0 : 0 < y.2.steps.length := by rw [hl]; simp
      have hle : y.2.pos ⟨0,h0⟩ ≤ y.2.pos i :=
        hyv.1.monotone (show (⟨0,h0⟩ : Fin y.2.steps.length) ≤ i from Nat.zero_le _)
      have h00 : y.2.pos ⟨0,h0⟩ = h.1 := by
        show (y.2.steps.get ⟨0,h0⟩).1 = h.1
        simp [hl]
      have : min 1 h.1 ≤ h.1 := min_le_right _ _
      rw [hee]
      linarith
  have hall : ∀ n, (wn n).valid ∧ (wn n).bottom = y.2.bottom ∧
      (wn n).steps.map Prod.snd = y.2.steps.map Prod.snd ∧
      0 < an n ∧ ∀ i, an n < (wn n).pos i := by
    intro n
    by_cases hn : P n
    · obtain ⟨h1, h2, h3, h4, h5, -⟩ := hgood n hn
      exact ⟨h1, h2, h3, h4, h5⟩
    · have hw : wn n = y.2 := if_neg hn
      have ha : an n = e0 := if_neg hn
      rw [ha, hw]
      exact ⟨hyv, rfl, rfl, he0.1, he0.2⟩
  refine ⟨hyv, hyb, hyval, hyd, hchart, an, wn, ⟨hyv, fun n => ⟨(hall n).1, (hall n).2.1,
    (hall n).2.2.1⟩, fun i => ?_⟩, ?_, fun n => ⟨(hall n).2.2.2.1, (hall n).2.2.2.2⟩, ?_⟩
  · refine (hst i).fst_nhds.congr' ?_
    filter_upwards [hP] with n hn
    obtain ⟨h, t, hl, -⟩ := hsplit n hn
    have hw : wn n = ⟨y.2.bottom, t⟩ := by simp only [wn, if_pos hn, hl, List.tail_cons]
    rw [hw, hl, List.getD_cons_succ]
  · refine he.congr' ?_
    filter_upwards [hP] with n hn
    exact (if_pos hn).symm
  · filter_upwards [hP] with n hn
    exact (hgood n hn).2.2.2.2.2

/-! ### The coupling -/

section Couple
variable {C S : Type} [MeasurableSpace C] [StandardBorelSpace C] [Nonempty C]

/-- Draw a point from its conditional law given `f`. -/
theorem realise [MeasurableSpace S] [MeasurableEq S] (μ : Measure C) [IsProbabilityMeasure μ]
    (f : C → S) (hf : Measurable f) :
    ∃ g : S → I → C, Measurable (Function.uncurry g) ∧
      ((μ.map f).prod (volume : Measure I)).map (Function.uncurry g) = μ ∧
      ∀ᵐ p ∂(μ.map f).prod (volume : Measure I), f (g p.1 p.2) = p.1 := by
  haveI : IsProbabilityMeasure (μ.map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 inferInstance
  obtain ⟨g, hg, hgk⟩ := Kernel.exists_measurable_map_eq_unitInterval (condDistrib id f μ)
  have hsec : ∀ s, Measurable (g s) := fun s => hg.comp measurable_prodMk_left
  have hpair : Measurable fun p : S × I => (p.1, g p.1 p.2) := measurable_fst.prodMk hg
  have hjoint : ((μ.map f).prod (volume : Measure I)).map (fun p => (p.1, g p.1 p.2))
      = μ.map (fun c => (f c, c)) := by
    have h := compProd_map_condDistrib (μ := μ) (X := f) (Y := id) hf.aemeasurable
      measurable_id.aemeasurable
    simp only [id_eq] at h
    rw [← h]
    ext A hA
    rw [Measure.map_apply hpair hA, Measure.prod_apply (hpair hA), Measure.compProd_apply hA]
    refine lintegral_congr fun s => ?_
    rw [← hgk s, Measure.map_apply (hsec s) (measurable_prodMk_left hA)]
    rfl
  have hfc : Measurable fun c => (f c, c) := hf.prodMk measurable_id
  refine ⟨g, hg, ?_, ?_⟩
  · have h := congrArg (Measure.map Prod.snd) hjoint
    rw [Measure.map_map measurable_snd hpair, Measure.map_map measurable_snd hfc] at h
    exact h.trans Measure.map_id
  · have hset : MeasurableSet {q : S × C | f q.2 = q.1} :=
      measurableSet_eq_fun (hf.comp measurable_snd) measurable_fst
    have h : ∀ᵐ q ∂μ.map (fun c => (f c, c)), f q.2 = q.1 :=
      (ae_map_iff hfc.aemeasurable hset).2 (Eventually.of_forall fun _ => rfl)
    rw [← hjoint] at h
    exact ae_of_ae_map hpair.aemeasurable h

/-- Weak convergence of the laws of `fs n` gives a coupling with exact laws on the source along
which the values converge almost surely. -/
theorem couple [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
    (μ : Measure C) [IsProbabilityMeasure μ] (μs : ℕ → Measure C)
    [∀ n, IsProbabilityMeasure (μs n)] (f : C → S) (hf : Measurable f) (fs : ℕ → C → S)
    (hfs : ∀ n, Measurable (fs n))
    (h : ∀ g : S →ᵇ ℝ, Tendsto (fun n => ∫ c, g (fs n c) ∂μs n) atTop (𝓝 (∫ c, g (f c) ∂μ))) :
    ∃ P : Measure (C × (ℕ → C)), IsProbabilityMeasure P ∧ P.map Prod.fst = μ ∧
      (∀ n, P.map (fun z => z.2 n) = μs n) ∧
      ∀ᵐ z ∂P, Tendsto (fun n => fs n (z.2 n)) atTop (𝓝 (f z.1)) := by
  have hp : IsProbabilityMeasure (μ.map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 inferInstance
  have hps : ∀ n, IsProbabilityMeasure ((μs n).map (fs n)) := fun n =>
    (Measure.isProbabilityMeasure_map_iff (hfs n).aemeasurable).2 inferInstance
  have hlim : Tendsto (β := ProbabilityMeasure S) (fun n => ⟨(μs n).map (fs n), hps n⟩) atTop
      (𝓝 ⟨μ.map f, hp⟩) := by
    refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 fun g => ?_
    have e1 : ∀ (ν : Measure C) (φ : C → S), Measurable φ → ∫ x, g x ∂ν.map φ = ∫ c, g (φ c) ∂ν :=
      fun ν φ hφ => integral_map hφ.aemeasurable g.continuous.aestronglyMeasurable
    simp only [ProbabilityMeasure.coe_mk]
    rw [e1 μ f hf]
    exact (h g).congr fun n => (e1 (μs n) (fs n) (hfs n)).symm
  obtain ⟨Ω, _, _, Pr, hPr, Y, Ylim, hY, hYl, hYm, hYlm, hconv⟩ :=
    LQGMetric.DFGPS.L217.exists_skorokhod_representation_sb hlim
  simp only [ProbabilityMeasure.coe_mk] at hYm hYlm
  obtain ⟨g, hg, hgl, hga⟩ := realise μ f hf
  choose gs hgs hgsl hgsa using fun n => realise (μs n) (fs n) (hfs n)
  let U : Measure (I × (ℕ → I)) :=
    (volume : Measure I).prod (Measure.infinitePi fun _ : ℕ => (volume : Measure I))
  let Q : Measure (Ω × (I × (ℕ → I))) := Pr.prod U
  let Z : Ω × (I × (ℕ → I)) → C × (ℕ → C) := fun q =>
    (g (Ylim q.1) q.2.1, fun n => gs n (Y n q.1) (q.2.2 n))
  have m1 : Measurable fun q : Ω × (I × (ℕ → I)) => (q.1, q.2.1) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have m2 : ∀ n, Measurable fun q : Ω × (I × (ℕ → I)) => (q.1, q.2.2 n) := fun n =>
    measurable_fst.prodMk ((measurable_pi_apply n).comp (measurable_snd.comp measurable_snd))
  have q1 : Q.map (fun q => (q.1, q.2.1)) = Pr.prod (volume : Measure I) :=
    ((MeasurePreserving.id Pr).prod (measurePreserving_fst (μ := (volume : Measure I))
      (ν := Measure.infinitePi fun _ : ℕ => (volume : Measure I)))).map_eq
  have q2 : ∀ n, Q.map (fun q => (q.1, q.2.2 n)) = Pr.prod (volume : Measure I) := fun n =>
    ((MeasurePreserving.id Pr).prod ((measurePreserving_eval_infinitePi
      (fun _ : ℕ => (volume : Measure I)) n).comp (measurePreserving_snd
        (μ := (volume : Measure I))
        (ν := Measure.infinitePi fun _ : ℕ => (volume : Measure I))))).map_eq
  have push : ∀ (φ : Ω → S), Measurable φ → ∀ ψ : Ω × (I × (ℕ → I)) → Ω × I, Measurable ψ →
      Q.map ψ = Pr.prod (volume : Measure I) →
      Q.map (fun q => (φ (ψ q).1, (ψ q).2)) = (Pr.map φ).prod (volume : Measure I) := by
    intro φ hφ ψ hψ hψm
    have h1 := Measure.map_prod_map Pr (volume : Measure I) hφ measurable_id
    rw [Measure.map_id] at h1
    rw [h1, ← hψm, Measure.map_map (hφ.prodMap measurable_id) hψ]
    rfl
  have c1 := push Ylim hYl _ m1 q1
  have c2 := fun n => push (Y n) (hY n) _ (m2 n) (q2 n)
  rw [hYlm] at c1
  have hc2 : ∀ n, Q.map (fun q => (Y n q.1, q.2.2 n))
      = ((μs n).map (fs n)).prod (volume : Measure I) := fun n => by
    rw [← hYm n]
    exact c2 n
  have a1 : Measurable fun q : Ω × (I × (ℕ → I)) => (Ylim q.1, q.2.1) :=
    (hYl.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)
  have a2 : ∀ n, Measurable fun q : Ω × (I × (ℕ → I)) => (Y n q.1, q.2.2 n) := fun n =>
    ((hY n).comp measurable_fst).prodMk
      ((measurable_pi_apply n).comp (measurable_snd.comp measurable_snd))
  have z1 : Measurable fun q => (Z q).1 := hg.comp a1
  have z2 : ∀ n, Measurable fun q => (Z q).2 n := fun n => (hgs n).comp (a2 n)
  have hZ : Measurable Z := z1.prodMk (measurable_pi_iff.2 z2)
  refine ⟨Q.map Z, (Measure.isProbabilityMeasure_map_iff hZ.aemeasurable).2 inferInstance, ?_, ?_, ?_⟩
  · rw [Measure.map_map measurable_fst hZ]
    have : (Prod.fst ∘ Z) = Function.uncurry g ∘ fun q => (Ylim q.1, q.2.1) := rfl
    rw [this, ← Measure.map_map hg a1, c1]
    exact hgl
  · intro n
    have mz : Measurable fun z : C × (ℕ → C) => z.2 n := (measurable_pi_apply n).comp measurable_snd
    rw [Measure.map_map mz hZ]
    have : ((fun z : C × (ℕ → C) => z.2 n) ∘ Z)
        = Function.uncurry (gs n) ∘ fun q => (Y n q.1, q.2.2 n) := rfl
    rw [this, ← Measure.map_map (hgs n) (a2 n), hc2 n]
    exact hgsl n
  · have hm : ∀ n, Measurable fun z : C × (ℕ → C) => fs n (z.2 n) := fun n =>
      (hfs n).comp ((measurable_pi_apply n).comp measurable_snd)
    refine (ae_map_iff hZ.aemeasurable
      (measurableSet_tendsto_fun hm (hf.comp measurable_fst))).2 ?_
    have b1 : ∀ᵐ q ∂Q, f (g (Ylim q.1) q.2.1) = Ylim q.1 := by
      rw [← c1] at hga
      exact ae_of_ae_map a1.aemeasurable hga
    have b2 : ∀ᵐ q ∂Q, ∀ n, fs n (gs n (Y n q.1) (q.2.2 n)) = Y n q.1 := by
      rw [ae_all_iff]
      intro n
      have := hgsa n
      rw [← hc2 n] at this
      exact ae_of_ae_map (a2 n).aemeasurable this
    filter_upwards [b1, b2] with q h1 h2
    change Tendsto (fun n => fs n (gs n (Y n q.1) (q.2.2 n))) atTop (𝓝 (f (g (Ylim q.1) q.2.1)))
    rw [h1]
    exact (hconv q.1).congr fun n => (h2 n).symm

end Couple

/-- **Reduction of `upMatch`** to weak convergence of the observation laws. -/
theorem upMatch_of_obsLimit {k : ℝ} (hk : ordinary k) (h : ObsLimit k) : UpMatch k := by
  intro w a hw hb ha ha0 φ hφ
  have ha' : Tendsto (a ∘ φ) atTop (𝓝 0) := ha0.comp hφ.tendsto_atTop
  obtain ⟨hgood, ⟨D, hD⟩, hint⟩ := h w (a ∘ φ) hw hb (fun n => ha (φ n)) ha'
  haveI := isProbabilityMeasure_passLaw hk .left w
  haveI : ∀ n, IsProbabilityMeasure (passLaw k .left (w.changeBottom (a (φ n)))) := fun n =>
    isProbabilityMeasure_passLaw hk .left _
  haveI : StandardBorelSpace C(K,Sph) := inferInstance
  obtain ⟨P, hP, h1, h2, h3⟩ := couple (passLaw k .left w)
    (fun n => passLaw k .left (w.changeBottom (a (φ n))))
    (fun c => codeOld (obs w c)) (measurable_codeOld.comp (measurable_obs w))
    (fun n c => codeNew (obs (w.changeBottom (a (φ n))) c))
    (fun n => measurable_codeNew.comp (measurable_obs _)) hint
  refine ⟨id, P, strictMono_id, hP, h1, h2, ?_⟩
  have g1 : ∀ᵐ z ∂P, GoodView (obs w z.1) := by
    rw [← h1] at hgood
    exact ae_of_ae_map measurable_fst.aemeasurable hgood
  have g2 : ∀ᵐ z ∂P, ∀ n, NewShape D (obs (w.changeBottom (a (φ n))) (z.2 n)) := by
    rw [ae_all_iff]
    intro n
    have hn : ∀ᵐ c ∂passLaw k .left (w.changeBottom (a (φ n))),
        NewShape D (obs (w.changeBottom (a (φ n))) c) := hD n
    rw [← h2 n] at hn
    exact ae_of_ae_map ((measurable_pi_apply n).comp measurable_snd).aemeasurable hn
  filter_upwards [g1, g2, h3] with z z1 z2 z3
  exact opens_of_tendsto z1 z2 z3

end IGBlueprint.Lib.N8_4
