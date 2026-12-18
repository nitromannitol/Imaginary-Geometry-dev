import IGBlueprint.Lib.N4_1Shift
import IGBlueprint.Lib.N6_1Curve

/-! # Node 4.1, the translation clause: avoidance of the segment and of the stopped tracks

"On avoidance the record is read from the orthogonal remainder" (IG.tex 1529-1545). If the
segment avoids the support of a smooth `u`, the tracks up to the announcing stops avoid the support
of the pushed test `w` of `u`: a point of a track before the first visit of the inner edge image
lies on the path stopped there, and its preimage under the launch chart lies on the segment.

* `mem_trace_path_through`: a point of a stage before the first visit of a closed set lies on the
  path stopped there.
* `mem_finiteTrace_segment`: a point of the outer cap whose image lies on the stopped path lies on
  the segment.
* `avoid_stage`, **`avoid_of_segment`**: the avoidance relation, pathwise and on a coupling.
* **`translate_segment`**: the translation clause on a completed coupling.
* **`agreement_translate`**: the translation clause under the paired law.
* `graph_of_ac`, **`agreement_common`**: one graph for two launches with equivalent experiments.
* **`n4_1_of`**: node 4.1 from L2 (`ExperimentEquivalent`) and the corridor clause.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace IGBlueprint.Lib.N4_1

open IGBlueprint IGBlueprint.Lib.PathMeasurable

local notation "I" => unitInterval

/-- **A point before the first visit of a closed set lies on the stopped path.** -/
theorem mem_trace_path_through {a : Stage} (ha : a ∈ good) {U : Set Sph} (hU : IsClosed U)
    {t : ℝ≥0} (hbefore : ∀ r : ℝ≥0, r < t → pt (a.η r) ∉ U) :
    pt (a.η t) ∈ (a.path.through U).trace := by
  set p := raw a with hpdef
  have hp : ∀ u : I, p u = a.fromTime u := fun u => by rw [hpdef, raw_apply, if_pos ha]
  have ht0 : (0 : ℝ) ≤ t := t.2
  have h1t : (0 : ℝ) < 1 + t := by linarith
  set τ0 : I := ⟨(t : ℝ) / (1 + t), div_nonneg ht0 h1t.le, (div_le_one h1t).2 (by linarith)⟩
    with hτ0def
  have hτ01 : (τ0 : ℝ) < 1 := by
    show (t : ℝ) / (1 + t) < 1
    rw [div_lt_one h1t]
    linarith
  have hτ0 : p τ0 = pt (a.η t) := by
    rw [hp, N6_1.fromTime_lt a hτ01]
    congr 2
    have e : (τ0 : ℝ) / (1 - τ0) = t := by
      show (t : ℝ) / (1 + t) / (1 - (t : ℝ) / (1 + t)) = t
      field_simp
      ring
    rw [e, Real.toNNReal_coe]
  have hbef' : ∀ u : I, u < τ0 → p u ∉ U := by
    intro u hu
    have hu1 : (u : ℝ) < 1 := lt_of_lt_of_le hu hτ01.le
    rw [hp, N6_1.fromTime_lt a hu1]
    refine hbefore _ ?_
    have hu' : (u : ℝ) < t / (1 + t) := hu
    have hpos : (0 : ℝ) < 1 - u := by linarith
    have hlt : (u : ℝ) / (1 - u) < t := by
      rw [div_lt_iff₀ hpos]
      rw [lt_div_iff₀ h1t] at hu'
      linarith
    exact (Real.toNNReal_lt_iff_lt_coe (div_nonneg u.2.1 hpos.le)).2 hlt
  obtain ⟨τ, h1, h2, hle⟩ : ∃ τ : I, (∀ u : I, u < τ → p u ∉ U) ∧ (p τ ∈ U ∨ τ = 1) ∧
      τ0 ≤ τ := by
    by_cases hS : ∃ u : I, p u ∈ U
    · have hSc : IsCompact {u : I | p u ∈ U} := (hU.preimage p.continuous).isCompact
      obtain ⟨τ, hτS, hmin⟩ := hSc.exists_isLeast hS
      refine ⟨τ, fun u hu hpu => not_le.2 hu (hmin hpu), Or.inl hτS, ?_⟩
      by_contra hlt
      exact hbef' τ (not_le.1 hlt) hτS
    · push Not at hS
      exact ⟨1, fun u _ => hS u, Or.inr rfl, unitInterval.le_one τ0⟩
  rw [path_eq_raw ha, N6_1.through_ofRaw p h1 h2, trace_ofRaw]
  by_cases hτz : (τ : ℝ) = 0
  · have hτ00 : (τ0 : ℝ) = 0 := le_antisymm (hτz ▸ hle) τ0.2.1
    refine ⟨0, ?_⟩
    show p (N6_1C.tmul τ 0) = _
    have e : N6_1C.tmul τ 0 = τ0 := Subtype.ext (by
      show (τ : ℝ) * 0 = τ0
      rw [hτ00, mul_zero])
    rw [e, hτ0]
  · have hτp : (0 : ℝ) < τ := lt_of_le_of_ne τ.2.1 (Ne.symm hτz)
    refine ⟨⟨(τ0 : ℝ) / τ, div_nonneg τ0.2.1 hτp.le, (div_le_one hτp).2 hle⟩, ?_⟩
    show p (N6_1C.tmul τ _) = _
    have e : N6_1C.tmul τ ⟨(τ0 : ℝ) / τ, div_nonneg τ0.2.1 hτp.le, (div_le_one hτp).2 hle⟩ =
        τ0 := Subtype.ext (by
      show (τ : ℝ) * ((τ0 : ℝ) / τ) = τ0
      field_simp)
    rw [e, hτ0]

variable {N : Nest} {A : Launch}

/-- **A point of the outer cap whose image lies on the stopped path lies on the segment.** -/
theorem mem_finiteTrace_segment (hN : N.valid) (hA : A.valid N) {c : Curve}
    (h0 : c.start = pt 0) (hc : c.trace ⊆ closure half) {z : ℂ}
    (hz : z ∈ points N.outer.inside) (hzc : A.embed (pt z) ∈ (c.through (capE N A)).trace) :
    z ∈ (A.segment N c).finiteTrace := by
  have hsub := segment_trace_subset hN hA h0 hc
  show pt z ∈ (Launch.segment N A c).trace
  unfold Launch.segment
  rw [N17_2Chart.map_eq (isCompact_F hN hA) hsub (continuousOn_inverseOn hN hA), trace_ofRaw]
  rw [trace_eq_range] at hzc
  obtain ⟨u, hu⟩ := hzc
  refine ⟨u, ?_⟩
  rw [N17_2Chart.comp_apply]
  show InverseOn A.embed (closure (onSphere N.outer.inside)) ((c.through (capE N A)).rep u) = _
  rw [hu]
  have hzK : pt z ∈ closure (onSphere N.outer.inside) := subset_closure ⟨z, hz, rfl⟩
  have hex : ∃ y, y ∈ closure (onSphere N.outer.inside) ∧ A.embed y = A.embed (pt z) :=
    ⟨pt z, hzK, rfl⟩
  have hs := Classical.epsilon_spec hex
  exact hA.2.2.2.1 hs.1 hzK hs.2

/-- **Avoidance of the segment gives avoidance of the stopped track**, along one stage. -/
theorem avoid_stage (hN : N.valid) (hA : A.valid N) {a : Stage} (hg : a.generated) {τ : ℝ≥0}
    (hhit : ∀ r : ℝ≥0, r < τ → pt (a.η r) ∉ capE N A) {u : ℂ → ℝ} {w : HTest}
    (hw : tsupport (w : ℂ → ℝ) ⊆ localCoord A.embed '' (tsupport u ∩ points N.outer.inside))
    (hdis : Disjoint (A.segment N a.path).finiteTrace (tsupport u)) :
    tsupport (w : ℂ → ℝ) ⊆ H \ (H ∩ a.track τ) := by
  intro y hy
  refine ⟨w.tsupport_subset hy, ?_⟩
  rintro ⟨-, s, hs, rfl⟩
  obtain ⟨z, ⟨hzu, hz⟩, hzy⟩ := hw hy
  have hpt : A.embed (pt z) = pt (a.η s) := by
    rw [(embed_pt hA hz).1, hzy]
  have hmem := mem_trace_path_through (good_of_generated hg) (isClosed_E hN hA)
    (fun r hr => hhit r (lt_of_lt_of_le hr hs.2))
  rw [← hpt] at hmem
  have h0 : a.path.start = pt 0 := by
    rw [N4_3Start.path_start hg]
    simp [realPt]
  have hseg := mem_finiteTrace_segment hN hA h0 (trace_path_subset hg) hz hmem
  exact Set.disjoint_left.1 hdis hseg hzu

/-- **T1: the avoidance relation on a coupling.** -/
theorem avoid_of_segment {q : ℝ} {e : Experiment} {X : e.space → Stage} {h : e.space → HField}
    (hN : N.valid) (hA : A.valid N) (hCC : CompletedCoupling q A.word e.law X h)
    {τ : ℕ → e.space → ℝ≥0∞}
    (hhit : ∀ n, ∀ᵐ ω ∂e.law, ∀ r : ℝ≥0, r < (τ n ω).toNNReal → pt ((X ω).η r) ∉ capE N A)
    {u : ℂ → ℝ} {w : HTest}
    (hw : tsupport (w : ℂ → ℝ) ⊆ localCoord A.embed '' (tsupport u ∩ points N.outer.inside)) :
    ∀ᵐ ω ∂e.law, Disjoint (A.segment N (X ω).path).finiteTrace (tsupport u) →
      ∀ n, tsupport (w : ℂ → ℝ) ⊆ H \ (H ∩ (X ω).track (τ n ω).toNNReal) := by
  filter_upwards [hCC.2.2, ae_all_iff.2 hhit] with ω hω hh hdis n
  exact avoid_stage hN hA hω.2 (hh n) hw hdis

/-- **The translation clause on a completed coupling.** -/
theorem translate_segment {q : ℝ} (hq : 0 < q) (hN : N.valid) (hA : A.valid N) {e : Experiment}
    {X : e.space → Stage} {h : e.space → HField}
    (hCC : CompletedCoupling q A.word e.law X h)
    {G : Fld N.middle.inside → Curve} (hGm : Measurable G)
    (hG : ∀ᵐ ω ∂e.law, G (A.localField N q (h ω)) = A.segment N (X ω).path)
    {u : ℂ → ℝ} (hu : smooth u) (hdisj : Disjoint (tsupport u) (Complex.ofReal '' N.outer.flat)) :
    ∀ᵐ ω ∂e.law, Disjoint (A.segment N (X ω).path).finiteTrace (tsupport u) →
      G (A.localField N q (h ω) + regular N.middle.inside u) = A.segment N (X ω).path := by
  obtain ⟨τ, -, -, -, hhit, hsh⟩ := translate_coupling hq hN hA hCC hGm hG
  obtain ⟨w, hwu, hws⟩ := exists_push_test hN hA hu hdisj
  filter_upwards [hsh w, avoid_of_segment hN hA hCC hhit hws] with ω h1 h2 hdis
  rw [← localField_add_regular hN hA q (h ω) w hu.continuous.continuousOn hwu]
  exact h1 (h2 hdis)

/-! ### Transfer to the paired law -/

/-- **T2: the translation clause under the paired law.** -/
theorem agreement_translate {q : ℝ} (hq : 0 < q) (hN : N.valid) (hA : A.valid N)
    {G : Fld N.middle.inside → Curve} (hGm : Measurable G)
    (hG : ∀ᵐ x ∂paired q A.word, G (A.localField N q x.2) = A.segment N x.1) :
    ∀ u : ℂ → ℝ, smooth u → Disjoint (tsupport u) (Complex.ofReal '' N.outer.flat) →
      ∀ᵐ x ∂paired q A.word, Disjoint (A.segment N x.1).finiteTrace (tsupport u) →
        G (A.localField N q x.2 + regular N.middle.inside u) = A.segment N x.1 := by
  intro u hu hdisj
  have hw : A.word.ordered := hA.1.1
  obtain ⟨e, X, h, hCC, hXh, hlaw⟩ := coupled_spec hq hw
  obtain ⟨-, ⟨F, B, hC⟩, -⟩ := id hCC
  have : IsProbabilityMeasure e.law := hC.1
  have hlaw' : HasLawOn e.law (fun ω => ((X ω).path, h ω)) (paired q A.word) := by
    have hpp := aemeasurable_pathPair hq hw
    rw [← hlaw] at hpp
    refine ⟨hpp.comp_aemeasurable hXh, ?_⟩
    unfold paired
    rw [← hlaw, AEMeasurable.map_map_of_aemeasurable hpp hXh]
    rfl
  have hS := aemeasurable_segment hN hA hq
  set S := hS.mk _ with hSdef
  have hSm : Measurable S := hS.measurable_mk
  have hSe : (fun x : Curve × HField => A.segment N x.1) =ᵐ[paired q A.word] S := hS.ae_eq_mk
  set Bad : Set (Curve × HField) := {x | Disjoint (S x).finiteTrace (tsupport u)} ∩
    {x | G (A.localField N q x.2 + regular N.middle.inside u) = S x}ᶜ with hBad
  have hBm : MeasurableSet Bad := by
    refine (hSm (measurableSet_disjoint_finiteTrace (isClosed_tsupport u))).inter
      (measurableSet_eq_fun ?_ hSm).compl
    exact hGm.comp ((N25_2.measurable_add_fld _).comp
      ((measurable_localField hN hA q).comp measurable_snd))
  have hGc := mem_ae_of_mem_ae_map hlaw'.1 (hlaw'.2 ▸ hG)
  have hSc := mem_ae_of_mem_ae_map hlaw'.1 (hlaw'.2 ▸ hSe)
  have hBad0 : ∀ᵐ x ∂paired q A.word, x ∉ Bad := by
    rw [← hlaw'.2, ae_map_iff hlaw'.1 hBm.compl]
    filter_upwards [translate_segment hq hN hA hCC hGm hGc hu hdisj, hSc] with ω h1 h2
    have h2' : A.segment N (X ω).path = S ((X ω).path, h ω) := h2
    rintro ⟨hd, hne⟩
    apply hne
    have hd' : Disjoint (S ((X ω).path, h ω)).finiteTrace (tsupport u) := hd
    show G (A.localField N q (h ω) + regular N.middle.inside u) = S ((X ω).path, h ω)
    rw [← h2'] at hd' ⊢
    exact h1 hd'
  filter_upwards [hBad0, hSe] with x h1 h2 hd
  have h2' : A.segment N x.1 = S x := h2
  rw [h2'] at hd ⊢
  by_contra hne
  exact h1 ⟨hd, hne⟩

end IGBlueprint.Lib.N4_1

namespace IGBlueprint.Lib.N4_1

open IGBlueprint

variable {N : Nest}

/-- **Agreement from the graph**: clause one gives clause two. -/
theorem agreement_of_graph {q : ℝ} (hq : 0 < q) (hN : N.valid) {A : Launch} (hA : A.valid N)
    {G : Fld N.middle.inside → Curve} (hGm : Measurable G)
    (hG : ∀ᵐ x ∂paired q A.word, G (A.localField N q x.2) = A.segment N x.1) :
    A.agreement N q G :=
  ⟨hG, agreement_translate hq hN hA hGm hG⟩

/-- The pair (segment, local field) is a.e. measurable under the paired law. -/
theorem aemeasurable_segField {q : ℝ} (hq : 0 < q) (hN : N.valid) {A : Launch}
    (hA : A.valid N) :
    AEMeasurable (fun x : Curve × HField => (A.segment N x.1, A.localField N q x.2))
      (paired q A.word) :=
  (aemeasurable_segment hN hA hq).prodMk
    ((measurable_localField hN hA q).comp measurable_snd).aemeasurable

/-- **The graph moves along an equivalence of the experiments.** -/
theorem graph_of_ac {q : ℝ} (hq : 0 < q) (hN : N.valid) {A B : Launch} (hA : A.valid N)
    (hB : B.valid N) (hAB : B.experiment N q ≪ A.experiment N q)
    {G : Fld N.middle.inside → Curve} (hGm : Measurable G)
    (hG : ∀ᵐ x ∂paired q A.word, G (A.localField N q x.2) = A.segment N x.1) :
    ∀ᵐ x ∂paired q B.word, G (B.localField N q x.2) = B.segment N x.1 := by
  have hS : MeasurableSet {y : Curve × Fld N.middle.inside | G y.2 = y.1} :=
    measurableSet_eq_fun (hGm.comp measurable_snd) measurable_fst
  have hA' : ∀ᵐ y ∂A.experiment N q, G y.2 = y.1 := by
    unfold Launch.experiment
    exact (ae_map_iff (aemeasurable_segField hq hN hA) hS).2 hG
  have hB' : ∀ᵐ y ∂B.experiment N q, G y.2 = y.1 := hAB.ae_le hA'
  unfold Launch.experiment at hB'
  exact (ae_map_iff (aemeasurable_segField hq hN hB) hS).1 hB'

/-- **The common agreement graph** of two launches with equivalent experiments. -/
theorem agreement_common {q : ℝ} (hq : 0 < q) (hN : N.valid) {A B : Launch} (hA : A.valid N)
    (hB : B.valid N) (hAB : Equivalent (A.experiment N q) (B.experiment N q)) :
    ∃ G, Measurable G ∧ A.agreement N q G ∧ B.agreement N q G := by
  obtain ⟨G, hGm, hG⟩ := agreement_graph_L3 hq hN hA
  exact ⟨G, hGm, agreement_of_graph hq hN hA hGm hG,
    agreement_of_graph hq hN hB hGm (graph_of_ac hq hN hA hB hAB.2 hGm hG)⟩

end IGBlueprint.Lib.N4_1

namespace IGBlueprint.Lib.N4_1

open IGBlueprint

/-- **L2** (IG.tex 1329-1479): matched launches have equivalent experiments. -/
def ExperimentEquivalent (q : ℝ) : Prop :=
  ∀ (N : Nest) (A B : Launch), N.valid → A.valid N → B.valid N → A.matchesOn N q B →
    Equivalent (A.experiment N q) (B.experiment N q)

/-- **The corridor clause** (IG.tex 1323-1327, from the ambient means and the noise comparison, IG.tex 1407-1479). -/
def CorridorClause (q : ℝ) : Prop :=
  ∀ (C : Corridor) (V : Window) (w : Word) (m : ℂ → ℝ), C.fits V →
    w.ordered → Harmonic (points V) m → C.matched q w m → C.comparison V q w m

/-- **Node 4.1 from L2 and the corridor clause.** The common agreement graph is proved. -/
theorem n4_1_of {q : ℝ} (hq : 0 < q) (hL2 : ExperimentEquivalent q) (hC : CorridorClause q) :
    (∀ (N : Nest) (A B : Launch), N.valid → A.valid N → B.valid N → A.matchesOn N q B →
      Equivalent (A.experiment N q) (B.experiment N q) ∧
      ∃ G, Measurable G ∧ A.agreement N q G ∧ B.agreement N q G) ∧
    (∀ (C : Corridor) (V : Window) (w : Word) (m : ℂ → ℝ), C.fits V →
      w.ordered → Harmonic (points V) m → C.matched q w m → C.comparison V q w m) := by
  refine ⟨fun N A B hN hA hB hAB => ?_, hC⟩
  have hE := hL2 N A B hN hA hB hAB
  exact ⟨hE, agreement_common hq hN hA hB hE⟩

end IGBlueprint.Lib.N4_1
