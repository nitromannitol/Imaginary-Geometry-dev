import IGBlueprint.Lib.N19_1CorLine
import IGBlueprint.Lib.N8_1FinFit
import IGBlueprint.Lib.N17_1FinArm

/-!
# Node 19.1, repaired: the arc of the past

`arm c`: the curve `c` up to its first visit of `(-∞,-1]`. `arm_wall`: the left wall of a past is the escaping path of
the arm of the first piece of the left walk. `rep_front`: the walls of the past of a filling chord.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N19_1Rep

open IGBlueprint IGBlueprint.Lib InteractingSLE IGBlueprint.Lib.N19_1Cor IGBlueprint.Lib.N15_8Fin
open IGBlueprint.Lib.FlowLineLaw (flowWord drvPath evolution_wordOf chordal_flowWord)
open IGBlueprint.Lib.N17_1Fin (Front right_wall land_of esc_good chord_sub ray_finite trace_sub_of_finite
  drv_trace first_tips lam_pos dual_pos')
open IGBlueprint.Lib.N5_3Fin (Good)

local notation "I" => unitInterval

variable {K : ℝ} {w : Word} {x : ℝ}

/-! ### The end of the first piece of the walk -/

/-- The first piece of the left walk is simple and ends at `∞` or on the negative ray. -/
theorem arcW_end (hK : 4 < K) (hw : w.filling K) (hx : 0 < x) : ∀ᵐ c ∂chordal (dual K) (arcW K w x),
    c.Simple ∧ c.start = pt 0 ∧ (c.finish = pole ∨ ∃ y < 0, c.finish = realPt y) := by
  have hk := dual_flow hK
  have hko : ordinary (dual K) := ⟨hk.1, hk.2.le⟩
  obtain ⟨r1, r2, -, -⟩ := arc_reads hK hw hx
  have ho : (arcW K w x).ordered := N5_2.word_ordered _ _ _ _
  have hr : (arcW K w x).ready := N5_2Fin.ready_of_cum ho fun s => by
    cases s
    · exact r2
    · exact r1 0 le_rfl
  have hopp : ∀ r, 0 ≤ r → -2 < (arcW K w x).cum Side.left.opp r := r1
  have hp : AEMeasurable Stage.path (stageLaw (dual K) (arcW K w x)) := PathMeasurable.aemeasurable_path hk.1 ho
  obtain ⟨e, X, hstd, hR, hlaw⟩ := ExtMillerWu.exists_std_run hk.1 ho
  have hP : IsProbabilityMeasure e.law := by obtain ⟨F, B, hE⟩ := hR.2.1; exact hE.1
  obtain ⟨hXm, ⟨F, B, hE⟩, -⟩ := hR
  have hXa : AEMeasurable X e.law := hXm.aemeasurable
  have hF := N7_2Fin.ae_facts hko hr
  have hl := N6_2Assembly.ae_life_pos hko hr
  rw [← hlaw] at hp hF hl
  have h1 : chordal (dual K) (arcW K w x) = e.law.map (fun ω => (X ω).path) := by
    show (stageLaw (dual K) (arcW K w x)).map Stage.path = _
    rw [← hlaw, AEMeasurable.map_map_of_aemeasurable hp hXa]; rfl
  rw [h1]
  refine frame_ae (hp.comp_aemeasurable hXa) ?_
  filter_upwards [hE.2.2.2.2.2, ae_of_ae_map hXa hF, ae_of_ae_map hXa hl] with ω h1 h2 h3
  have hfa : N7_3Fin.Facts (arcW K w x) (X ω) := ⟨h2.1, h2.2.1, h2.2.2.1, h2.2.2.2.1, h2.2.2.2.2.1⟩
  have hd := fun hl => (N7_3Fin.dies_of (s := .left) hr h1 hfa hopp (lt_top_iff_ne_top.2 hl)).2
  refine ⟨N7_3Fin.path_simple hfa.gen hfa.simple h3 fun hl => (hd hl).first, ?_, ?_⟩
  · show (X ω).path.start = pt 0
    rw [N4_3Start.path_start hfa.gen]; simp [realPt]
  · show (X ω).path.finish = pole ∨ ∃ y < 0, (X ω).path.finish = realPt y
    rw [N7_3Fin.finish_eq hfa.gen]
    split_ifs with h
    · exact Or.inl rfl
    · obtain ⟨y, hy, he⟩ := (hd h).land
      refine Or.inr ⟨y, ?_, by rw [he]; rfl⟩
      have : 0 < -1 * y := hy
      linarith

/-! ### The arm -/

/-- The far part of the boundary. -/
def farS : Set Sph := insert pole (realPt '' Iic (-1))

theorem farS_closed : IsClosed farS := by
  have h1 : IsClosed ((↑) '' Iic (-1 : ℝ) : Set ℂ) := Complex.isometry_ofReal.isClosedEmbedding.isClosedMap _ isClosed_Iic
  have e : farS = (((↑) : ℂ → Sph) '' (((↑) : ℝ → ℂ) '' Iic (-1 : ℝ))ᶜ)ᶜ := by
    ext z
    induction z using OnePoint.rec with
    | infty => exact iff_of_true (Or.inl rfl) (by rintro ⟨u, -, h⟩; exact OnePoint.coe_ne_infty _ h)
    | coe z =>
      show (z : Sph) ∈ insert pole (realPt '' Iic (-1)) ↔ ¬ _
      constructor
      · rintro (h | ⟨y, hy, he⟩)
        · exact absurd h (OnePoint.coe_ne_infty _)
        · rintro ⟨u, hu, hu'⟩
          exact hu ⟨y, hy, (OnePoint.coe_injective he).trans (OnePoint.coe_injective hu').symm⟩
      · intro h
        by_contra h2
        exact h ⟨z, fun ⟨y, hy, he⟩ => h2 (Or.inr ⟨y, hy, by rw [← he]; rfl⟩), rfl⟩
  rw [e, isClosed_compl_iff]
  exact OnePoint.isOpenMap_coe _ h1.isOpen_compl

def arm (c : Curve) : Curve := c.through farS

theorem measurable_arm : Measurable arm := N37_3.measurable_through farS_closed

/-- **The left wall is the escaping path of the arm.** -/
theorem arm_wall {L c B : Curve} (f : Front L (alongRay .right) c) (he : Edge 1 c) (hs : B.Simple)
    (h0 : B.start = pt 0) (hsub : B.finiteTrace ⊆ L.finiteTrace)
    (hf : B.finish = pole ∨ ∃ y < 0, B.finish = realPt y) :
    landed (arm B) ∧ escaping (arm B) = L ∧ (arm B).trace ⊆ B.trace := by
  have hLg : Good L := ⟨f.order.1, f.order.2.2.1⟩
  have hBL : B.trace ⊆ L.trace := fun z hz => by
    induction z using OnePoint.rec with
    | infty => exact (show pole ∈ L.trace from hLg.2.2.1 ▸ finish_mem L)
    | coe z => exact hsub hz
  have hneg : ∀ y < 0, realPt y ∈ L.trace → y < -1 := fun y hy hm => by
    by_contra h
    exact he.gap y (not_lt.1 h) hy (f.floorL.subset ⟨hm, y, hy.le, rfl⟩).1
  set τ := B.firstTime farS with hτ
  have hτI : τ ∈ I := N15_4Fin.ft_mem _ _
  have hfin : B.finish ∈ farS := by
    rcases hf with h | ⟨y, hy, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨y, (hneg y hy (hBL (h ▸ finish_mem B))).le, h.symm⟩
  have hhit : B.run τ ∈ farS := by
    have h1 := N15_4Fin.rep_ft (K := farS) (c := B) farS_closed ⟨1, by
      rw [← N17_2Chart.run_coe]; exact hfin⟩
    rwa [← N17_2Chart.run_coe] at h1
  have h0n : pt 0 ∉ farS := by
    rintro (h | ⟨y, hy, h⟩)
    · exact OnePoint.coe_ne_infty _ h
    · have : y = 0 := N9_8.realPt_injective (h.trans (by simp [realPt]))
      rw [this] at hy; norm_num at hy
  have hτ0 : 0 < τ := lt_of_le_of_ne hτI.1 fun h => h0n (by
    rw [← h0, show B.start = B.run 0 from rfl, h]; exact hhit)
  have hbefore : ∀ t ∈ I, t < τ → B.run t ∉ farS := fun t ht hlt hm =>
    absurd (N15_4Fin.ft_le (K := farS) (c := B) (w := ⟨t, ht⟩) (by rw [← N17_2Chart.run_coe]; exact hm)) (not_le.2 hlt)
  have htr : (arm B).trace = B.run '' Icc 0 τ := N15_1.trace_part B le_rfl hτI.1 hτI.2
  have hAB : (arm B).trace ⊆ B.trace := by
    rw [htr]; exact image_mono (Icc_subset_Icc_right hτI.2)
  have hAs : (arm B).Simple := N4_5B.simple_part hs le_rfl hτ0 hτI.2
  have hA0 : (arm B).start = pt 0 := (N31_6.start_part B 0 τ).trans h0
  have hA1 : (arm B).finish = B.run τ := N31_6.finish_part B 0 τ
  obtain ⟨u, hu, hu'⟩ := he.far
  have huL : realPt u ∈ L.trace := (f.floorL.symm.subset ⟨hu', u, by show u ≤ 0; linarith, rfl⟩).1
  -- the end of the arm is not the pole
  have hnp : B.run τ ≠ pole := fun hp => by
    have hAc : Good (arm B) := ⟨hAs, hA0, hA1.trans hp, (hAB.trans hBL).trans hLg.2.2.2⟩
    have h1 : arm B = L := chord_sub hAc hLg (hAB.trans hBL)
    rw [← h1, htr] at huL
    obtain ⟨t, ht, h2⟩ := huL
    rcases ht.2.lt_or_eq with h3 | h3
    · exact hbefore t ⟨ht.1, ht.2.trans hτI.2⟩ h3 (Or.inr ⟨u, hu.le, h2.symm⟩)
    · rw [h3, hp] at h2; exact OnePoint.infty_ne_coe _ h2
  obtain ⟨y, hy, hyτ⟩ : ∃ y < -1, B.run τ = realPt y := by
    rcases hhit with h | ⟨y, hy, h⟩
    · exact absurd h hnp
    · have hy' : y ≤ -1 := hy
      exact ⟨y, hneg y (by linarith) (h ▸ hBL ⟨τ, hτI, rfl⟩), h.symm⟩
  have hland : landed (arm B) := by
    refine N15_6P.landed_of ⟨hAs, hA0, ⟨y, hy, by rw [hA1, hyτ]⟩, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    have h1 : (arm B).run t ∈ (arm B).trace := ⟨t, ⟨ht.1, ht.2.le⟩, rfl⟩
    have h2 : (arm B).run t ∉ farS := by
      intro h
      rw [htr] at h1
      obtain ⟨r, hr, h3⟩ := h1
      rcases hr.2.lt_or_eq with h4 | h4
      · exact hbefore r ⟨hr.1, hr.2.trans hτI.2⟩ h4 (h3 ▸ h)
      · rw [h4, ← hA1] at h3
        exact ht.2.ne (hAs ⟨ht.1, ht.2.le⟩ ⟨zero_le_one, le_rfl⟩ h3.symm)
    have h3 := hLg.2.2.2 (hBL (hAB h1))
    rcases N5_2Fin.closure_half_cases' h3 with ⟨z, hz, h4⟩ | h4 | ⟨z, h4⟩
    · exact Or.inl ⟨z, hz, h4⟩
    · exact absurd (Or.inl h4) h2
    · refine Or.inr ⟨z, ?_, h4.symm⟩
      by_contra h5
      have h6 := hneg z (not_le.1 h5) (h4 ▸ hBL (hAB h1))
      exact h2 (Or.inr ⟨z, h6.le, h4.symm⟩)
  refine ⟨hland, ?_, hAB⟩
  obtain ⟨v, hv, hf', hL⟩ := land_of hland
  refine chord_sub (esc_good hland) hLg ?_
  rw [esc_trace hL]
  refine union_subset (hAB.trans hBL) (insert_subset (by rw [← hLg.2.2.1]; exact finish_mem L) ?_)
  rintro _ ⟨z, hz, rfl⟩
  have h10 : realPt v ∈ L.trace := by rw [← hf']; exact hBL (hAB (finish_mem _))
  have h11 := (f.floorL.subset ⟨h10, v, by show v ≤ 0; linarith, rfl⟩).1
  have h12 := he.down z v hz hv h11
  exact (f.floorL.symm.subset ⟨h12, z, by show z ≤ 0; linarith [show z ≤ v from hz], rfl⟩).1

/-! ### The walls of the past -/

/-- The facts of the arc. -/
structure ArcOK (w : Word) (A : Curve) : Prop where
  land : landed A
  rat : ∀ q : ℚ, (q : ℝ) ≠ 0 → realPt q ∉ A.trace
  pos : w.nonneg → ∀ y > 0, realPt y ∉ A.trace

variable {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {h : Ω → HField} {X : Ω → Stage} {E : History Ω}

/-- **The walls of the past.** -/
theorem rep_front (hK : 4 < K) (hw : w.filling K)
    (F : N17_1Fin.Frame K (pastS K w 1) (pastW K w 1) P h X E) : ∃ A : Ω → Curve, AEMeasurable A P ∧
    ∀ᵐ ω ∂P, ArcOK w (A ω) ∧ Edge 1 ((X ω).path.map exchange) ∧
      Front (escaping (A ω)) (alongRay .right) ((X ω).path.map exchange) ∧
      (escaping (A ω)).finiteTrace = boundaryWalkSet (dual K) (pastS K w 1) E .left ω ∧
      (alongRay .right).finiteTrace = boundaryWalkSet (dual K) (pastS K w 1) E .right ω := by
  have hK0 : 0 < K := by linarith
  have hk := dual_flow hK
  have h1 : (0 : ℝ) < 1 := one_pos
  set spec := boundaryWalkSpec (pastS K w 1).value (pastS K w 1).changes (Real.pi / 2) false with hspec
  have hprog : IsBoundaryContinuedProgram spec.2.2 :=
    Theorem14.isBoundaryContinuedProgram_boundaryWalkSpec _ _ ⟨by linarith [Real.pi_pos], le_rfl⟩ _
  have hF : IsFlowLineDriver (dual K) (pastS K w 1).value (pastS K w 1).changes (Real.pi / 2) P h
      (fun t ω => (E spec 0 ω).1 t) (fun ω => (E spec 0 ω).2) := by
    refine IsStagedHistory.isFlowLineDriver_first hk.1 F.valid F.gff (F.hist spec hprog).1 rfl (t := ⊤)
      (rest := (spec.2.2).tail) ?_
    simp [hspec, boundaryWalkSpec, List.replicate_succ]
  have hAm : AEMeasurable (fun ω => drvPath (fun t => (E spec 0 ω).1 t) (E spec 0 ω).2) P := by
    obtain ⟨h₁, 𝓕, VL, VR, B, _, hC⟩ := hF
    obtain ⟨VL', VR', hE⟩ := evolution_wordOf hC.1
    exact ExtYu.aemeasurable_drvPath
      (w := flowWord (dual K) (pastS K w 1).value (pastS K w 1).changes (Real.pi / 2)) hk.1 hE
  have hAl : P.map (fun ω => drvPath (fun t => (E spec 0 ω).1 t) (E spec 0 ω).2) = chordal (dual K) (arcW K w 1) :=
    (chordal_flowWord hk.1 hF).symm
  have hfix := (arcW_facts hK hw h1).and (arcW_end hK hw h1)
  rw [← hAl] at hfix
  have hspec0 : spec.2.2[0]? = some (Sum.inl (Real.pi / 2, ⊤)) := by
    simp [hspec, boundaryWalkSpec, List.replicate_succ]
  refine ⟨fun ω => arm (drvPath (fun t => (E spec 0 ω).1 t) (E spec 0 ω).2),
    measurable_arm.comp_aemeasurable hAm, ?_⟩
  filter_upwards [(F.hist spec hprog).2, ae_of_ae_map hAm hfix, past_edge hK hw h1 F, F.front hK]
    with ω h4 ⟨h5, h6, h7, h8⟩ h9 ⟨L, R, f, fL, fR⟩
  rw [inv_one] at h9
  obtain ⟨g0, hW, η, hη, hi⟩ := h4 0 (Real.pi / 2) ⊤ (Chart.id.recenter 0) hspec0 (by
    rw [Theorem14.GW1Conn.run_one_boundaryWalkSpec, Exist.Staged.launches_launch, Function.update_self]
    rfl)
  rw [top_inf_eq] at hW hη hi
  have e2 : (-(Side.left.sign) * Real.pi / 2) = Real.pi / 2 := by simp [Side.sign]
  have e3 : boundaryWalkSet (dual K) (pastS K w 1) E .left ω =
      ExplState.physSet (dual K) (pastS K w 1).value (pastS K w 1).changes spec (fun k => E spec k ω) := by
    unfold boundaryWalkSet
    simp only [e2, reduceCtorEq, decide_false]
    rfl
  have hsub : (drvPath (fun t => (E spec 0 ω).1 t) (E spec 0 ω).2).finiteTrace ⊆ L.finiteTrace := by
    rw [fL, e3]
    exact (drv_trace g0 hW hη hi).trans (first_tips (D := fun j => E spec j ω) g0 hW hη)
  obtain rfl : R = alongRay .right := right_wall f (by
    rintro _ ⟨u, hu, rfl⟩
    exact (f.floorR.symm.subset ⟨h9.floor u hu, ⟨u, hu, rfl⟩⟩).1)
  obtain ⟨a1, a2, a3⟩ := arm_wall f h9 h6 h7 hsub h8
  exact ⟨⟨a1, fun q hq hm => h5.1 q hq (a3 hm), fun hn y hy hm => h5.2 hn y hy (a3 hm)⟩, h9, a2 ▸ f, a2 ▸ fL, fR⟩

end IGBlueprint.Lib.N19_1Rep
