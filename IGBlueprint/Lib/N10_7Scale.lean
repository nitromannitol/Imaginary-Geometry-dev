import IGBlueprint.Lib.N10_7Small
import IGBlueprint.Lib.N10_7Couple
import IGBlueprint.Lib.HydroBdry
import IGBlueprint.Lib.N61_1F

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

/-! # The scale of the far leg (node 10.7): dilated words, charts and couplings. -/

namespace IGBlueprint.Lib.N10_7

open IGBlueprint IGBlueprint.Lib

/-! ## The scale is measurable -/

theorem measurable_wdil107 (a : ℝ) : Measurable (N61_1.wdil a) := by
  have hobs : Measurable fun w : Word => (w.left, w.right) := comap_measurable _
  have hmap : Measurable fun l : Marks => l.map fun p : ℝ × ℝ => (a * p.1, p.2) := by
    have h0 : Measurable fun l : Marks => fun i : ℕ => l[i]? := comap_measurable _
    refine measurable_comap_iff.2 ?_
    change Measurable fun l : Marks => fun i : ℕ => (l.map fun p : ℝ × ℝ => (a * p.1, p.2))[i]?
    refine Measurable.of_eval fun i => ?_
    have e : (fun l : Marks => (l.map fun p : ℝ × ℝ => (a * p.1, p.2))[i]?) =
        fun l : Marks => Option.map (fun p : ℝ × ℝ => (a * p.1, p.2)) l[i]? :=
      funext fun l => List.getElem?_map ..
    rw [e]
    have hm : Measurable (Option.map fun p : ℝ × ℝ => (a * p.1, p.2)) := by
      have hf : Measurable fun p : ℝ × ℝ => (a * p.1, p.2) :=
        (measurable_const.mul measurable_fst).prodMk measurable_snd
      refine measurable_generateFrom fun B hB => ?_
      rcases mem_insert_iff.1 hB with rfl | ⟨A, hA, rfl⟩
      · refine MeasurableSpace.measurableSet_generateFrom (mem_insert_iff.2 (Or.inl ?_))
        ext o; cases o <;> simp
      · refine MeasurableSpace.measurableSet_generateFrom (mem_insert_iff.2 (Or.inr ⟨_, hf hA, ?_⟩))
        ext o; cases o <;> simp
    exact hm.comp ((measurable_pi_apply i).comp h0)
  refine measurable_comap_iff.2 ?_
  change Measurable fun w : Word =>
    (w.left.map fun p : ℝ × ℝ => (a * p.1, p.2), w.right.map fun p : ℝ × ℝ => (a * p.1, p.2))
  exact (hmap.comp hobs.fst).prodMk (hmap.comp hobs.snd)

theorem measurable_idx107 (n : ℕ) (W : ℝ) (w0 : Word) : Measurable (idx107 n W w0) := by
  set A : ℕ → Set Word := fun N => {w | (N61_1.wdil ((N : ℝ)+1) w).ready ∧
    FarExt n W w0 (N61_1.wdil ((N : ℝ)+1) w)} with hA
  have hAm : ∀ N, MeasurableSet (A N) := fun N =>
    measurable_wdil107 _ (measurableSet_far107 n W w0)
  have hex : ∀ w, ∃ N, w ∈ A N ∨ ∀ M, w ∉ A M := by
    intro w
    by_cases h : ∃ M, w ∈ A M
    · exact ⟨h.choose, Or.inl h.choose_spec⟩
    · exact ⟨0, Or.inr (not_exists.1 h)⟩
  have hm : ∀ N, MeasurableSet {w | w ∈ A N ∨ ∀ M, w ∉ A M} := fun N => by
    have : {w | w ∈ A N ∨ ∀ M, w ∉ A M} = A N ∪ ⋂ M, (A M)ᶜ := by
      ext w; simp
    rw [this]
    exact (hAm N).union (MeasurableSet.iInter fun M => (hAm M).compl)
  have he0 : idx107 n W w0 = fun w => Nat.find (hex w) := by
    funext w
    show sInf {N | w ∈ A N} = Nat.find (hex w)
    symm
    by_cases h : ∃ M, w ∈ A M
    · have h1 : w ∈ A (Nat.find (hex w)) :=
        (Nat.find_spec (hex w)).resolve_right fun hn => hn _ h.choose_spec
      exact le_antisymm
        (Nat.find_le (Or.inl (Nat.sInf_mem (s := {N | w ∈ A N}) h)))
        (Nat.sInf_le h1)
    · have he : {N | w ∈ A N} = ∅ := by
        ext N; simpa using not_exists.1 h N
      rw [he, Nat.sInf_empty]
      exact (Nat.find_eq_zero (hex w)).2 (Or.inr (not_exists.1 h))
  rw [he0]
  exact measurable_find hex hm

theorem wdil_base107 (t : ℝ) (k : ℝ) (s : Side) (e : End) (u : Wall) :
    N61_1.wdil t (base107 k s e u) = base107 k s e u := by
  simp [base107, N61_1.wdil, Word.two]

/-! ## Charts in the coordinate `z / a` -/

theorem dilation_pt107 (r : ℝ) (z : ℂ) : dilation r (pt z) = pt ((r : ℂ) * z) := rfl

theorem mapsTo_closure107 {a : ℝ} (ha : 0 < a) :
    MapsTo (dilation a) (closure half) (closure half) :=
  (PocketExist.mapsTo_dil ha).closure (N17_2Rev.continuous_dilation ha)

def dilHomeo107 {a : ℝ} (ha : 0 < a) : Sph ≃ₜ Sph where
  toFun := dilation a
  invFun := dilation a⁻¹
  left_inv x := congrFun (N61_1.dil_inv_comp ha.ne') x
  right_inv x := by
    have h := congrFun (N61_1.dil_inv_comp (inv_ne_zero ha.ne')) x
    rwa [inv_inv] at h
  continuous_toFun := N17_2Rev.continuous_dilation ha
  continuous_invFun := N17_2Rev.continuous_dilation (inv_pos.2 ha)

/-- A chart read in the coordinate `z / a` still gives a chord chart of `f`, with the same ends. -/
theorem chart_of_dil107 {a d : ℝ} {e : End} {f : SphereMap} (ha : 0 < a)
    (h : Chart107 (f ∘ dilation a⁻¹) e d) :
    (∃ U ⊆ half, ChordChart f U (f (pt 0)) (f pole)) ∧
      f (pt 0) ∈ e.near (d/2) ∧ f pole ∉ e.near (d/2) := by
  have h0 : (f ∘ dilation a⁻¹) (pt 0) = f (pt 0) := by
    simp only [Function.comp_apply, dilation_pt107, mul_zero]
  have hp : (f ∘ dilation a⁻¹) pole = f pole := rfl
  obtain ⟨⟨U, hU, hext, -, -⟩, h1, h2, -⟩ := h
  rw [h0] at h1
  rw [hp] at h2
  refine ⟨⟨U, hU, ?_, rfl, rfl⟩, h1, h2⟩
  have hbij : BijOn (dilation a) half half :=
    ⟨PocketExist.mapsTo_dil ha, (dilHomeo107 ha).injective.injOn, fun y hy =>
      ⟨dilation a⁻¹ y, PocketExist.mapsTo_dil (inv_pos.2 ha) hy,
        (dilHomeo107 ha).apply_symm_apply y⟩⟩
  have hcomp : (f ∘ dilation a⁻¹) ∘ (dilHomeo107 ha) = f := by
    funext x
    exact congrArg f (congrFun (N61_1.dil_inv_comp ha.ne') x)
  rw [← hcomp]
  refine HydroBdry.extended_comp hext hbij.image_eq HydroBdry.isRegion_half' fun z _ => ?_
  refine ⟨(a : ℂ) * z, rfl, ?_⟩
  show DifferentiableAt ℂ (value ∘ dilation a ∘ pt) z
  have : (value ∘ dilation a ∘ pt) = fun y : ℂ => (a : ℂ) * y := by
    funext y
    simp only [Function.comp_apply, dilation_pt107]
    rfl
  rw [this]
  exact (differentiableAt_const _).mul differentiableAt_id

theorem image_ray107 {a : ℝ} (ha : 0 < a) (f : SphereMap) (s : Side) :
    (f ∘ dilation a⁻¹) '' closure s.physicalRay = f '' closure s.physicalRay := by
  have hb : 0 < a⁻¹ := inv_pos.2 ha
  have h1 : dilation a⁻¹ '' s.physicalRay = s.physicalRay := by
    have hsub : ∀ t : ℝ, 0 < t → MapsTo (dilation t) s.physicalRay s.physicalRay := by
      rintro t ht _ ⟨x, hx, rfl⟩
      refine ⟨t * x, ?_, (N61_1.dilation_realPt t x).symm⟩
      show 0 < s.sign * (t * x)
      rw [mul_left_comm]
      exact mul_pos ht hx
    refine Subset.antisymm (hsub _ hb).image_subset fun x hx => ⟨dilation a x, hsub a ha hx, ?_⟩
    exact congrFun (N61_1.dil_inv_comp ha.ne') x
  have h2 : dilation a⁻¹ '' closure s.physicalRay = closure s.physicalRay := by
    have h3 := (dilHomeo107 hb).image_closure s.physicalRay
    change dilation a⁻¹ '' closure s.physicalRay = closure (dilation a⁻¹ '' s.physicalRay) at h3
    rw [h3, h1]
  rw [image_comp, h2]

/-! ## Curves in the coordinate `z / a` -/

theorem trace_dil107 {a : ℝ} (ha : 0 < a) {c : Curve}
    (hc : (c.map (dilation a)).trace ⊆ closure half) : c.trace ⊆ closure half := by
  rw [N7_1C.trace_map c (N17_2Rev.continuous_dilation ha)] at hc
  intro x hx
  have := mapsTo_closure107 (inv_pos.2 ha) (hc (mem_image_of_mem _ hx))
  rwa [show dilation a⁻¹ (dilation a x) = x from
    congrFun (N61_1.dil_inv_comp ha.ne') x] at this

theorem map_dil107 {a : ℝ} (ha : 0 < a) {c : Curve} (hc : c.trace ⊆ closure half)
    {f : SphereMap} (hf : ContinuousOn (f ∘ dilation a⁻¹) (closure half)) :
    (c.map (dilation a)).map (f ∘ dilation a⁻¹) = c.map f := by
  have hK : IsCompact (closure half : Set Sph) := isClosed_closure.isCompact
  rw [N17_2Chart.map_map hK hK hc (N17_2Rev.continuous_dilation ha).continuousOn
    (mapsTo_closure107 ha) hf]
  congr 1
  funext x
  exact congrArg f (congrFun (N61_1.dil_inv_comp ha.ne') x)

/-! ## A coupling with a scale read from the past -/

theorem given_post107 {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure Ω} {F : Ω → X} {G : Ω → Y} {K : X → Measure Y} (h : Given μ F G K)
    (N : X → ℕ) (hN : Measurable N) (T : ℕ → Y → Y) (hT : ∀ n, Measurable (T n)) :
    Given μ F (fun ω => T (N (F ω)) (G ω)) (fun x => (K x).map (T (N x))) := by
  obtain ⟨hF, hG, hK, hKp, hrect⟩ := h
  have hTu : Measurable fun q : ℕ × Y => T q.1 q.2 :=
    measurable_from_prod_countable_right hT
  refine ⟨hF, hTu.comp_aemeasurable ((hN.comp_aemeasurable hF).prodMk hG), ?_, ?_, ?_⟩
  · set K' := hK.mk K with hK'
    have hK'm : Measurable K' := hK.measurable_mk
    refine ⟨fun x => (K' x).map (T (N x)), ?_, ?_⟩
    · refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
      have hu : Measurable fun q : ℕ × X => K' q.2 (T q.1 ⁻¹' B) :=
        measurable_from_prod_countable_right fun n =>
          (Measure.measurable_coe (hT n hB)).comp hK'm
      have : (fun x => (K' x).map (T (N x)) B) = fun x => K' x (T (N x) ⁻¹' B) :=
        funext fun x => Measure.map_apply (hT _) hB
      rw [this]
      exact hu.comp (hN.prodMk measurable_id)
    · filter_upwards [hK.ae_eq_mk] with x hx
      rw [hx]
  · filter_upwards [hKp] with x hx
    exact (Measure.isProbabilityMeasure_map_iff (hT _).aemeasurable).2 hx
  · intro A B hA hB
    set A' : ℕ → Set X := fun n => A ∩ N ⁻¹' {n} with hA'
    have hA'm : ∀ n, MeasurableSet (A' n) := fun n => hA.inter (hN (measurableSet_singleton n))
    have hdisj : Pairwise (Function.onFun Disjoint fun n => F ⁻¹' A' n) := by
      intro m n hmn
      refine Set.disjoint_left.2 fun ω h1 h2 => hmn ?_
      exact h1.2.symm.trans h2.2
    have hnm : ∀ n, NullMeasurableSet (F ⁻¹' A' n) μ := fun n =>
      hF.nullMeasurableSet_preimage (hA'm n)
    have hU : F ⁻¹' A = ⋃ n, F ⁻¹' A' n := by
      ext ω; simp [hA']
    have hset : {ω | F ω ∈ A ∧ T (N (F ω)) (G ω) ∈ B} =
        ⋃ n, {ω | F ω ∈ A' n ∧ G ω ∈ T n ⁻¹' B} := by
      ext ω
      simp only [mem_iUnion, hA', mem_setOf_eq, mem_inter_iff, mem_preimage, mem_singleton_iff]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨_, ⟨h1, rfl⟩, h2⟩
      · rintro ⟨n, ⟨h1, rfl⟩, h2⟩; exact ⟨h1, h2⟩
    rw [hset, hU, measure_iUnion₀, lintegral_iUnion₀ hnm
      (fun m n hmn => (hdisj hmn).aedisjoint)]
    · refine tsum_congr fun n => ?_
      rw [hrect _ _ (hA'm n) (hT n hB)]
      refine lintegral_congr_ae ((ae_restrict_iff'₀ (hnm n)).2 (ae_of_all _ fun ω hω => ?_))
      have hn : N (F ω) = n := hω.2
      show K (F ω) (T n ⁻¹' B) = (K (F ω)).map (T (N (F ω))) B
      rw [hn, Measure.map_apply (hT n) hB]
    · intro m n hmn
      exact ((hdisj hmn).mono (fun ω h => h.1) (fun ω h => h.1)).aedisjoint
    · intro n
      exact (hF.nullMeasurableSet_preimage (hA'm n)).inter
        (hG.nullMeasurableSet_preimage (hT n hB))

/-- `couple107` for the path read at the scale `N`, with the reference path returned
to the original scale.  `F n` is the change of scale and `F' n` its inverse. -/
theorem coupleScaled107 {H P : Type} [MeasurableSpace H] [MeasurableSpace P]
    (μ : Measure H) [IsFiniteMeasure μ] (pj : H → P) (a : H → Curve)
    (κ : P → Measure Curve) (ν : Measure Curve) [IsProbabilityMeasure ν]
    (ha : Given μ pj a κ) (N : P → ℕ) (hN : Measurable N) (F F' : ℕ → Curve → Curve)
    (hF : ∀ n, Measurable (F n)) (hF' : ∀ n, Measurable (F' n))
    (hinv : ∀ n c, F n (F' n c) = c) (hν : ∀ n, ν.map (F' n) = ν)
    (S : Curve → Curve) (hS : Measurable S)
    (G : Set P) (hG : MeasurableSet G) (ε : ℝ≥0∞)
    (h : ∀ p ∈ G, ∀ A : Set Curve, MeasurableSet A →
      (κ p).map (F (N p)) (S ⁻¹' A) ≤ ν (S ⁻¹' A) + ε) :
    ∃ J : Measure (H × Curve), J.map Prod.fst = μ ∧
      Given J (fun q => pj q.1) Prod.snd (fun _ => ν) ∧
      J {q | pj q.1 ∈ G ∧
        S (F (N (pj q.1)) (a q.1)) ≠ S (F (N (pj q.1)) q.2)} ≤ ε * μ univ := by
  obtain ⟨J0, hfst, hJ0, hdiff⟩ := couple107 μ pj (fun x => F (N (pj x)) (a x))
    (fun p => (κ p).map (F (N p))) ν (given_post107 ha N hN F hF) S hS G hG ε h
  have hFu : Measurable fun q : ℕ × Curve => F q.1 q.2 := measurable_from_prod_countable_right hF
  have hF'u : Measurable fun q : ℕ × Curve => F' q.1 q.2 :=
    measurable_from_prod_countable_right hF'
  have hNpj : AEMeasurable (fun q : H × Curve => N (pj q.1)) J0 := hN.comp_aemeasurable hJ0.1
  set Φ : H × Curve → H × Curve := fun q => (q.1, F' (N (pj q.1)) q.2) with hΦ
  have hΦm : AEMeasurable Φ J0 :=
    measurable_fst.aemeasurable.prodMk
      (hF'u.comp_aemeasurable (hNpj.prodMk measurable_snd.aemeasurable))
  have hfstJ : (J0.map Φ).map Prod.fst = μ := by
    rw [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hΦm]
    exact hfst
  have hpj : AEMeasurable pj μ := ha.1
  have hpjJ : AEMeasurable (fun q : H × Curve => pj q.1) (J0.map Φ) :=
    (show AEMeasurable pj ((J0.map Φ).map Prod.fst) by rw [hfstJ]; exact hpj).comp_measurable
      measurable_fst
  have haJ : AEMeasurable (fun q : H × Curve => a q.1) (J0.map Φ) :=
    (show AEMeasurable a ((J0.map Φ).map Prod.fst) by rw [hfstJ]; exact ha.2.1).comp_measurable
      measurable_fst
  refine ⟨J0.map Φ, hfstJ, ?_, ?_⟩
  · have h1 := given_post107 hJ0 N hN F' hF'
    refine ⟨hpjJ, measurable_snd.aemeasurable, aemeasurable_const,
      ae_of_all _ fun _ => inferInstance, fun A B hA hB => ?_⟩
    have h2 := h1.2.2.2.2 A B hA hB
    simp only [hν] at h2
    have hpre : ∀ X : Measure (H × Curve), X.map Prod.fst = μ →
        AEMeasurable (fun q : H × Curve => pj q.1) X →
        X ((fun q : H × Curve => pj q.1) ⁻¹' A) = μ (pj ⁻¹' A) := by
      intro X hX _
      rw [← hX, Measure.map_apply₀ measurable_fst.aemeasurable
        (by rw [hX]; exact hpj.nullMeasurableSet_preimage hA)]
      rfl
    have hm : NullMeasurableSet {q : H × Curve | pj q.1 ∈ A ∧ q.2 ∈ B} (J0.map Φ) :=
      (hpjJ.nullMeasurableSet_preimage hA).inter (measurable_snd hB).nullMeasurableSet
    rw [Measure.map_apply₀ hΦm hm, setLIntegral_const, hpre _ hfstJ hpjJ,
      ← hpre _ hfst hJ0.1, ← setLIntegral_const]
    exact h2
  · have hm : NullMeasurableSet {q : H × Curve | pj q.1 ∈ G ∧
        S (F (N (pj q.1)) (a q.1)) ≠ S (F (N (pj q.1)) q.2)} (J0.map Φ) := by
      have hn : AEMeasurable (fun q : H × Curve => N (pj q.1)) (J0.map Φ) :=
        hN.comp_aemeasurable hpjJ
      have h1 := hS.comp_aemeasurable (hFu.comp_aemeasurable (hn.prodMk haJ))
      have h2 := hS.comp_aemeasurable
        (hFu.comp_aemeasurable (hn.prodMk measurable_snd.aemeasurable))
      have hX : MeasurableSet {x : P × Curve × Curve | x.1 ∈ G ∧ x.2.1 ≠ x.2.2} :=
        (measurable_fst hG).inter (measurableSet_eq_fun (measurable_fst.comp measurable_snd)
          (measurable_snd.comp measurable_snd)).compl
      exact (hpjJ.prodMk (h1.prodMk h2)).nullMeasurableSet_preimage hX
    rw [Measure.map_apply₀ hΦm hm]
    refine le_trans (le_of_eq (congrArg J0 ?_)) hdiff
    ext q
    simp only [hΦ, mem_preimage, mem_setOf_eq, hinv]

end IGBlueprint.Lib.N10_7

namespace IGBlueprint.Lib.N10_7

open IGBlueprint IGBlueprint.Lib

theorem clean_wdil107 (a : ℝ) (t : Side) (w0 w : Word) (h0 : N61_1.wdil a w0 = w0)
    (h : Clean107 t w0 w) : Clean107 t w0 (N61_1.wdil a w) := by
  rw [← h0]
  cases t <;> exact congrArg (List.map fun m : ℝ × ℝ => (a * m.1, m.2)) h

theorem wdil_wdil107 {a : ℝ} (ha : a ≠ 0) (w : Word) :
    N61_1.wdil a⁻¹ (N61_1.wdil a w) = w := by
  cases w
  simp [N61_1.wdil, Function.comp_def, ha]

end IGBlueprint.Lib.N10_7
