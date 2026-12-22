import IGBlueprint.Lib.N15_8FinCouple

/-!
# Node 15.8: the law of the strip arms is invariant under the reflection

`Fam`: three independent paths with their two readings and two half-plane pairs. `two_funs`: the readings
as measurable functions of the paths. `strip_reflect`: the equality of the two laws, by `contract`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N15_8Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N3_2
open IGBlueprint.Lib.N5_3Fin (Good)

local notation "I" => unitInterval

variable {k : ℝ}

/-- A Borel version of the pair from the first seed. -/
def rootPair (q : Curve × Curve × Curve) : Arms :=
  ((pread (q.1, N15_5Fin.join .left (q.2.1, q.2.2.map turn))).rev, back (q.1, q.2.1))

theorem measurable_rootPair : Measurable rootPair := by
  have h1 : Measurable fun q : Curve × Curve × Curve => q.2.1 := measurable_fst.comp measurable_snd
  have h2 : Measurable fun q : Curve × Curve × Curve => q.2.2 := measurable_snd.comp measurable_snd
  exact (measurable_rev.comp (measurable_pread.comp (measurable_fst.prodMk
    ((N15_5Fin.measurable_join .left).comp (h1.prodMk
      ((N61_1.measurable_cmap cont_turn).comp h2)))))).prodMk (measurable_back.comp (measurable_fst.prodMk h1))

/-- A Borel version of the reflected pair from the second seed. -/
def tipPair (q : Curve × Curve × Curve) : Arms := exchangeArms (glueArms (q.1, back q.2))

theorem measurable_tipPair : Measurable tipPair :=
  N15_5Fin.measurable_exchangeArms.comp (measurable_glueArms.comp
    (measurable_fst.prodMk (measurable_back.comp measurable_snd)))

theorem rootPair_eq {y c v : Curve} {p q : Pocket} (h1 : Inn y p) (h2 : Inn c q)
    (hv : v.trace ⊆ closure half) : rootPair (y, c, v) = firstPair y c v (back (y, c)) := by
  have ht : (v.map turn).trace ⊆ closure half := by
    rw [N6_3Fin.map_trace_of cont_turn]
    rintro _ ⟨q, hq, rfl⟩
    exact turn_closure (hv hq)
  have e1 : N15_5Fin.join .left (c, v.map turn) = v.map (inn c) := by
    rw [N15_5Fin.join, ite_eq_left (show (v.map turn).trace ⊆ closure half from ht)]
    exact cmap_comp hv cont_turn.continuousOn (fun _ hz => turn_closure hz) (fill_cont _)
  have e2 : (v.map (inn c)).trace ⊆ closure half := by
    rw [N6_4Fin.trace_map_on isClosed_closure.isCompact hv h2.cont]
    rintro _ ⟨z, hz, rfl⟩
    exact h2.maps (hv hz)
  refine Prod.ext ?_ rfl
  show (pread (y, N15_5Fin.join .left (c, v.map turn))).rev = (v.map ((up ∘ inn y) ∘ inn c)).rev
  rw [e1, pread_eq h1 e2, cmap_comp hv h2.cont (fun _ hz => h2.maps hz) h1.pcont]

theorem tipPair_eq {y c v : Curve} (h : N15_5Fin.Open .left y) (hb : (back (c, v)).trace ⊆ closure half) :
    tipPair (y, c, v) = lastPair y (back (c, v)) := by
  show exchangeArms ((inread (y, back (c, v))).rev, y) = _
  rw [inread_open h hb]
  rfl

/-- What is known of three paths with their readings. -/
structure Fam (g₁ g₂ : Curve × Curve → Arms) (q : Curve × Curve × Curve) : Prop where
  first : Cfg (rootPair q) (g₁ (q.1, q.2.1)) (tipPair q) (reflectArms (g₂ q.2))
  second : Cfg (tipPair q) (reflectArms (g₂ q.2)) (rootPair q) (g₁ (q.1, q.2.1))

theorem regroup {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    (A : Measure X) (M : Measure Y) (B : Measure Z) [IsProbabilityMeasure A] [IsProbabilityMeasure M]
    [IsProbabilityMeasure B] :
    ((A.prod M).prod B).map (fun w => ((w.1.1, w.2), w.1.2)) = (A.prod B).prod M := by
  have e : (fun w : (X × Y) × Z => ((w.1.1, w.2), w.1.2)) =
      MeasurableEquiv.prodAssoc.symm ∘ Prod.map id Prod.swap ∘ MeasurableEquiv.prodAssoc := rfl
  have h1 : (A.prod (B.prod M)).map MeasurableEquiv.prodAssoc.symm = (A.prod B).prod M := by
    rw [← Measure.prodAssoc_prod, Measure.map_map MeasurableEquiv.prodAssoc.symm.measurable
      MeasurableEquiv.prodAssoc.measurable]
    simp
  rw [e, ← Measure.map_map MeasurableEquiv.prodAssoc.symm.measurable
    ((measurable_id.prodMap measurable_swap).comp MeasurableEquiv.prodAssoc.measurable),
    ← Measure.map_map (measurable_id.prodMap measurable_swap) MeasurableEquiv.prodAssoc.measurable,
    Measure.prodAssoc_prod, ← Measure.map_prod_map _ _ measurable_id measurable_swap, Measure.map_id,
    Measure.prod_swap, h1]

section Main

variable {K : ℝ} (hK : narrow K)

/-- The three laws of the paths. -/
abbrev lawY (k : ℝ) := adjLaw k (k/2 - 2) (-k/2)
abbrev lawC (k : ℝ) := chordal k (near k (k - 4))
abbrev lawV (k : ℝ) := adjLaw k (k - 4) (-k/2)

theorem adj_probs (hk : 0 < k) : IsProbabilityMeasure (lawY k) ∧ IsProbabilityMeasure (lawC k) ∧
    IsProbabilityMeasure (lawV k) :=
  ⟨StageLaw.isProbabilityMeasure_chordal hk (ordered_adj _ _),
    StageLaw.isProbabilityMeasure_chordal hk (three_ordered _ _ _),
    StageLaw.isProbabilityMeasure_chordal hk (ordered_adj _ _)⟩

include hK in
/-- The two readings on the three paths. -/
theorem two_funs : ∃ g₁ g₂ : Curve × Curve → Arms, Measurable g₁ ∧ Measurable g₂ ∧
    ((lawY (dual K)).prod (lawC (dual K))).map (fun z => (back z, g₁ z)) =
      (lawY (dual K)).prod (stripArms (dual K)) ∧
    ((lawC (dual K)).prod (lawV (dual K))).map (fun z => (back z, g₂ z)) =
      (lawV (dual K)).prod (stripArms (dual K)) ∧
    (∀ᵐ z ∂(lawY (dual K)).prod (lawC (dual K)), Fact (back z) (g₁ z) z.1 z.2) ∧
    ∀ᵐ z ∂(lawC (dual K)).prod (lawV (dual K)), Fact (back z) (g₂ z) z.1 z.2 := by
  have hk := (dual_range hK).1.1
  obtain ⟨g₁, m1, a1, b1⟩ := gl_fun (par_near hK)
  obtain ⟨g₂, m2, a2, b2⟩ := gl_fun (par_far hK)
  rw [near_law hk, mid_law] at a1 b1
  rw [far_law hk] at a2 b2
  exact ⟨g₁, g₂, m1, m2, a1, a2, b1, b2⟩

/-- **The law of the pair from the first seed and the first strip pair.** -/
theorem root_law (hk : flowing k) {g₁ : Curve × Curve → Arms} (hg : Measurable g₁)
    (ha : ((lawY k).prod (lawC k)).map (fun z => (back z, g₁ z)) = (lawY k).prod (stripArms k))
    [IsProbabilityMeasure (stripArms k)]
    (hF : ∀ᵐ z ∂(lawY k).prod (lawC k), Fact (back z) (g₁ z) z.1 z.2)
    (hc : ∀ᵐ c ∂lawC k, ∀ t ∈ Ico (-1 : ℝ) 0, realPt t ∉ c.trace) :
    ((lawY k).prod ((lawC k).prod (lawV k))).map (fun q => (rootPair q, g₁ (q.1, q.2.1))) =
      (pairLaw k).prod (stripArms k) := by
  obtain ⟨p1, p2, p3⟩ := adj_probs hk.1
  set A := lawY k
  set C := lawC k
  set B := lawV k
  set μ := stripArms k
  have m0 : Measurable fun q : Curve × Curve × Curve => (rootPair q, g₁ (q.1, q.2.1)) :=
    measurable_rootPair.prodMk (hg.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))
  -- the pair of a first line and an independent path in its left domain
  have m1 : Measurable fun z : (Curve × Curve) × Curve => (glueArms (back z.1, z.2), g₁ z.1) :=
    (measurable_glueArms.comp ((measurable_back.comp measurable_fst).prodMk measurable_snd)).prodMk
      (hg.comp measurable_fst)
  have mb : Measurable fun z : Curve × Curve => (back z, g₁ z) := measurable_back.prodMk hg
  have e1 : (A.prod (C.prod B)) = ((A.prod C).prod B).map MeasurableEquiv.prodAssoc :=
    (Measure.prodAssoc_prod).symm
  have hxo : ∀ᵐ z ∂A.prod C, N15_5Fin.Open .left (back z) := by
    have h1 : ∀ᵐ w ∂A.prod μ, N15_5Fin.Open .left w.1 :=
      Measure.quasiMeasurePreserving_fst.ae (open_line hk)
    rw [← ha] at h1
    exact ae_of_ae_map mb.aemeasurable h1
  rw [e1, Measure.map_map m0 MeasurableEquiv.prodAssoc.measurable]
  have e2 : ((A.prod C).prod B).map ((fun q : Curve × Curve × Curve => (rootPair q, g₁ (q.1, q.2.1))) ∘
      MeasurableEquiv.prodAssoc) =
      ((A.prod C).prod B).map fun z => (glueArms (back z.1, z.2), g₁ z.1) := by
    refine prod_section (m0.comp MeasurableEquiv.prodAssoc.measurable) m1 ?_
    filter_upwards [hF, hxo, Measure.quasiMeasurePreserving_fst.ae (open_line hk),
      Measure.quasiMeasurePreserving_snd.ae hc] with z h1 h2 h3 h4
    obtain ⟨d, hd, hE⟩ := root_charts h1 h4 h3 h2
    have hIc : Inn z.2 (incident z.2 (-1)) := exists_inn h1.gv (h4 (-1) ⟨le_rfl, by norm_num⟩)
    have hcd : Continuous (dilation d) := N17_2Rev.continuous_dilation hd
    have hms : Measurable fun v => (glueArms (back z, v), g₁ z) :=
      (measurable_glueArms.comp measurable_prodMk_left).prodMk measurable_const
    have hdil : B.map (fun v => v.map (dilation d)) = B := by
      have h5 := N61_1.chordal_wdil' (q := k) hk.1 (ordered_adj (k - 4) (-k/2)) hd
      rw [show N61_1.wdil d (Word.adjacent (k - 4) (-k/2)) = Word.adjacent (k - 4) (-k/2) by
        simp [N61_1.wdil, Word.adjacent]] at h5
      exact h5.symm
    show B.map (fun v => (rootPair (z.1, z.2, v), g₁ (z.1, z.2))) =
      B.map fun v => (glueArms (back z, v), g₁ z)
    conv_rhs => rw [← hdil, Measure.map_map hms (N61_1.measurable_cmap hcd)]
    refine Measure.map_congr ?_
    filter_upwards [N3_2.ae_trace hk.1 (ordered_adj (k - 4) (-k/2))] with v hv
    have hv' : (v.map (dilation d)).trace ⊆ closure half := by
      rw [N6_3Fin.map_trace_of hcd]
      rintro _ ⟨w, hw, rfl⟩
      exact N15_6P.dil_closure hd (hv hw)
    have hPc : ContinuousOn (incomingChart (back z)) (closure half) :=
      (left_incident h2).cont.comp N17_2Rev.continuous_exchange.continuousOn
        fun _ hw => N3_2.mapsTo_exchange hw
    show (rootPair (z.1, z.2, v), g₁ z) = (((inread (back z, v.map (dilation d))).rev, back z), g₁ z)
    rw [rootPair_eq h1.inn hIc hv, inread_open h2 hv', cmap_comp hv hcd.continuousOn
      (N15_6P.dil_closure hd) hPc]
    unfold firstPair
    rw [N17_2Chart.map_congr hv hE]
  rw [e2]
  -- the product law
  have e3 : (fun z : (Curve × Curve) × Curve => (glueArms (back z.1, z.2), g₁ z.1)) =
      (fun w : (Curve × Arms) × Curve => (glueArms (w.1.1, w.2), w.1.2)) ∘
        Prod.map (fun z => (back z, g₁ z)) id := rfl
  have m2 : Measurable fun w : (Curve × Arms) × Curve => (glueArms (w.1.1, w.2), w.1.2) :=
    (measurable_glueArms.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).prodMk
      (measurable_snd.comp measurable_fst)
  rw [e3, ← Measure.map_map m2 (mb.prodMap measurable_id),
    ← Measure.map_prod_map _ _ mb measurable_id, ha, Measure.map_id]
  have e5 : (fun w : (Curve × Arms) × Curve => (glueArms (w.1.1, w.2), w.1.2)) =
      Prod.map glueArms id ∘ fun w => ((w.1.1, w.2), w.1.2) := rfl
  have m3 : Measurable fun w : (Curve × Arms) × Curve => ((w.1.1, w.2), w.1.2) := by fun_prop
  rw [e5, ← Measure.map_map (measurable_glueArms.prodMap measurable_id) m3, regroup,
    ← Measure.map_prod_map _ _ measurable_glueArms measurable_id, Measure.map_id]
  rfl

include hK in
/-- **The reflection preserves the law of the strip arms.** -/
theorem strip_reflect : (stripArms (dual K)).map reflectArms = stripArms (dual K) := by
  obtain ⟨hk, -⟩ := dual_range hK
  obtain ⟨g₁, g₂, m1, m2, a1, a2, b1, b2⟩ := two_funs hK
  have pμ : IsProbabilityMeasure (stripArms (dual K)) := strip_prob (par_near hK)
  have hc1 : ∀ᵐ c ∂lawC (dual K), ∀ t ∈ Ico (-1 : ℝ) 0, realPt t ∉ c.trace :=
    near_off_floor (par_far hK)
  have hroot := root_law hk m1 a1 b1 hc1
  obtain ⟨p1, p2, p3⟩ := adj_probs hk.1
  set k := dual K
  set A := lawY k
  set C := lawC k
  set B := lawV k
  set μ := stripArms k
  set Λ := pairLaw k
  have pΛ : IsProbabilityMeasure Λ :=
    (Measure.isProbabilityMeasure_map_iff measurable_glueArms.aemeasurable).2 inferInstance
  have pν : IsProbabilityMeasure (μ.map reflectArms) :=
    (Measure.isProbabilityMeasure_map_iff measurable_reflect.aemeasurable).2 inferInstance
  set Ω := A.prod (C.prod B)
  have mg₁ : Measurable fun q : Curve × Curve × Curve => g₁ (q.1, q.2.1) :=
    m1.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have mg₂ : Measurable fun q : Curve × Curve × Curve => g₂ q.2 := m2.comp measurable_snd
  -- the law of the reflected pair from the second seed with the second strip pair
  have htip : Ω.map (fun q => (tipPair q, g₂ q.2)) = Λ.prod μ := by
    have mb : Measurable fun z : Curve × Curve => (back z, g₂ z) := measurable_back.prodMk m2
    have m3 : Measurable fun w : Curve × Curve × Arms => (glueArms (w.1, w.2.1), w.2.2) :=
      (measurable_glueArms.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk
        (measurable_snd.comp measurable_snd)
    have e1 : (fun q : Curve × Curve × Curve => (tipPair q, g₂ q.2)) =
        Prod.map exchangeArms id ∘ (fun w : Curve × Curve × Arms => (glueArms (w.1, w.2.1), w.2.2)) ∘
          Prod.map id (fun z => (back z, g₂ z)) := rfl
    have e2 : (fun w : Curve × Curve × Arms => (glueArms (w.1, w.2.1), w.2.2)) =
        Prod.map glueArms id ∘ MeasurableEquiv.prodAssoc.symm := rfl
    have e3 : (A.prod (B.prod μ)).map MeasurableEquiv.prodAssoc.symm = (A.prod B).prod μ := by
      rw [← Measure.prodAssoc_prod, Measure.map_map MeasurableEquiv.prodAssoc.symm.measurable
        MeasurableEquiv.prodAssoc.measurable]
      simp
    rw [e1, ← Measure.map_map (N15_5Fin.measurable_exchangeArms.prodMap measurable_id)
      (m3.comp (measurable_id.prodMap mb)), ← Measure.map_map m3 (measurable_id.prodMap mb),
      ← Measure.map_prod_map _ _ measurable_id mb, Measure.map_id, a2, e2,
      ← Measure.map_map (measurable_glueArms.prodMap measurable_id)
        MeasurableEquiv.prodAssoc.symm.measurable, e3,
      ← Measure.map_prod_map _ _ measurable_glueArms measurable_id, Measure.map_id,
      ← Measure.map_prod_map _ _ N15_5Fin.measurable_exchangeArms measurable_id, Measure.map_id]
    congr 1
    exact pair_swap hK
  -- almost sure facts
  have ho : ∀ᵐ t ∂Λ, overOne t.2 := (N15_7Fin.n15_7 K hK Λ (pair_plane hk)).1
  have o1 : ∀ᵐ q ∂Ω, overOne (rootPair q).2 := by
    have h1 : ∀ᵐ w ∂Λ.prod μ, overOne w.1.2 := Measure.quasiMeasurePreserving_fst.ae ho
    rw [← hroot] at h1
    exact ae_of_ae_map (measurable_rootPair.prodMk mg₁).aemeasurable h1
  have o2 : ∀ᵐ q ∂Ω, overOne (tipPair q).2 := by
    have h1 : ∀ᵐ w ∂Λ.prod μ, overOne w.1.2 := Measure.quasiMeasurePreserving_fst.ae ho
    rw [← htip] at h1
    exact ae_of_ae_map (measurable_tipPair.prodMk mg₂).aemeasurable h1
  have f1 : ∀ᵐ q ∂Ω, Fact (back (q.1, q.2.1)) (g₁ (q.1, q.2.1)) q.1 q.2.1 := by
    have h1 : ∀ᵐ w ∂(A.prod C).prod B, Fact (back w.1) (g₁ w.1) w.1.1 w.1.2 :=
      Measure.quasiMeasurePreserving_fst.ae b1
    have h2 : Ω.map MeasurableEquiv.prodAssoc.symm = (A.prod C).prod B := by
      show (A.prod (C.prod B)).map _ = _
      rw [← Measure.prodAssoc_prod, Measure.map_map MeasurableEquiv.prodAssoc.symm.measurable
        MeasurableEquiv.prodAssoc.measurable]
      simp
    rw [← h2] at h1
    exact ae_of_ae_map MeasurableEquiv.prodAssoc.symm.measurable.aemeasurable h1
  have hfam : ∀ᵐ q ∂Ω, Fam g₁ g₂ q := by
    filter_upwards [f1, Measure.quasiMeasurePreserving_snd.ae b2,
      Measure.quasiMeasurePreserving_fst.ae (open_line hk), o1, o2] with q h1 h2 h3 h4 h5
    have e1 : rootPair q = firstPair q.1 q.2.1 q.2.2 (back (q.1, q.2.1)) :=
      rootPair_eq h1.inn h2.inn h2.gv.2.2.2
    have e2 : tipPair q = lastPair q.1 (back q.2) := tipPair_eq h3 h2.gx.2.2.2
    have h6 := config h1 h2 h3 h4 (by rw [← e2]; exact h5)
    rw [← e1, ← e2] at h6
    exact ⟨h6.1, h6.2⟩
  -- the event of node 15.7
  obtain ⟨S, hS, hSsub, hS0⟩ := (N15_7Fin.n15_7 K hK Λ (pair_plane hk)).2
  have mJ : Measurable fun q => (rootPair q, g₁ (q.1, q.2.1), g₂ q.2) :=
    measurable_rootPair.prodMk (mg₁.prodMk mg₂)
  have mJ' : Measurable fun q => (tipPair q, reflectArms (g₂ q.2), reflectArms (g₁ (q.1, q.2.1))) :=
    measurable_tipPair.prodMk ((measurable_reflect.comp mg₂).prodMk (measurable_reflect.comp mg₁))
  have marg1 : Ω.map (fun q => g₁ (q.1, q.2.1)) = μ := by
    have := congrArg (Measure.map Prod.snd) hroot
    rw [Measure.map_map measurable_snd (measurable_rootPair.prodMk mg₁)] at this
    exact this.trans (Measure.map_snd_prod.trans (by simp))
  have marg2 : Ω.map (fun q => g₂ q.2) = μ := by
    have := congrArg (Measure.map Prod.snd) htip
    rw [Measure.map_map measurable_snd (measurable_tipPair.prodMk mg₂)] at this
    exact this.trans (Measure.map_snd_prod.trans (by simp))
  have pJ : IsProbabilityMeasure (Ω.map fun q => (rootPair q, g₁ (q.1, q.2.1), g₂ q.2)) :=
    (Measure.isProbabilityMeasure_map_iff mJ.aemeasurable).2 inferInstance
  have pJ' : IsProbabilityMeasure
      (Ω.map fun q => (tipPair q, reflectArms (g₂ q.2), reflectArms (g₁ (q.1, q.2.1)))) :=
    (Measure.isProbabilityMeasure_map_iff mJ'.aemeasurable).2 inferInstance
  have m12 : Measurable fun z : Arms × Arms × Arms => (z.1, z.2.1) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have m3 : Measurable fun z : Arms × Arms × Arms => z.2.2 := measurable_snd.comp measurable_snd
  let N : Set (Arms × Arms × Arms) := {z | ∃ t', Cfg z.1 z.2.1 t' (reflectArms z.2.2)}
  refine (contract (P := Λ) (μ := μ) (ν := μ.map reflectArms)
    (J := Ω.map fun q => (rootPair q, g₁ (q.1, q.2.1), g₂ q.2))
    (J' := Ω.map fun q => (tipPair q, reflectArms (g₂ q.2), reflectArms (g₁ (q.1, q.2.1))))
    ?_ ?_ ?_ ?_ (N := N) ?_ ?_ ?_ hS hS0 ?_).symm
  · rw [Measure.map_map m12 mJ]; exact hroot
  · rw [Measure.map_map m3 mJ]; exact marg2
  · rw [Measure.map_map m12 mJ']
    have e1 : (fun z : Arms × Arms × Arms => (z.1, z.2.1)) ∘
        (fun q : Curve × Curve × Curve => (tipPair q, reflectArms (g₂ q.2),
          reflectArms (g₁ (q.1, q.2.1)))) = Prod.map id reflectArms ∘ fun q => (tipPair q, g₂ q.2) := rfl
    rw [e1, ← Measure.map_map (measurable_id.prodMap measurable_reflect)
      (measurable_tipPair.prodMk mg₂), htip, ← Measure.map_prod_map _ _ measurable_id measurable_reflect,
      Measure.map_id]
  · rw [Measure.map_map m3 mJ', ← marg1, Measure.map_map measurable_reflect mg₁]; rfl
  · refine AeFactor.ae_map_of_ae mJ (p := fun z => z ∈ N) (hfam.mono fun q hq => ⟨tipPair q, hq.first⟩)
  · refine AeFactor.ae_map_of_ae mJ' (p := fun z => z ∈ N) (hfam.mono fun q hq => ⟨rootPair q, ?_⟩)
    show Cfg (tipPair q) (reflectArms (g₂ q.2)) (rootPair q) (reflectArms (reflectArms (g₁ (q.1, q.2.1))))
    rw [reflect_invol]
    exact hq.second
  · rintro t s a b ⟨t', h1⟩ ⟨t'', h2⟩
    have := h1.unique h2
    have h3 := congrArg reflectArms this
    rwa [reflect_invol, reflect_invol] at h3
  · rintro t ht s s' a b ⟨t', h1⟩ ⟨t'', h2⟩
    obtain ⟨h3, h4⟩ := hSsub ht
    have h5 := congrArg reflectArms (h1.free h2 h3 h4)
    rwa [reflect_invol, reflect_invol] at h5

end Main

end IGBlueprint.Lib.N15_8Fin
