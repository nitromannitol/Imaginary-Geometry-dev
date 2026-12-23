import IGBlueprint.Lib.N12_1FinChr
import IGBlueprint.Lib.N9_4FinStat

/-!
# Node 12.1: the germs of two passes

`walk_tt`: the two arcs of a double pass, read in two charts which agree at both ends, have the same trivial
tail for two walls with the same bottom and top. The second pass is a kernel of the first arc and of the
wall that remains.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped Classical NNReal ENNReal

namespace IGBlueprint.Lib.N12_1Fin

open IGBlueprint
open IGBlueprint.Lib.N6_3 (stubSeq)
open IGBlueprint.Lib.N9_3Fin (Cht cht_exchange)
open IGBlueprint.Lib.N7_3Fin
open IGBlueprint.Lib.N3_2 (BankMap fillChart wallChart)
open IGBlueprint.Lib.N8_1Fin (bk fill_bk imgB measurable_imgB Rec arcH measurable_arcH)

variable {k : ℝ} {s : Side} {v v' : Wall}

/-- The charts that fix both ends. -/
structure ChF (Φ : SphereMap) : Prop where
  cht : Cht Φ
  zero : Φ (pt 0) = pt 0
  inf : Φ pole = pole

theorem LC2.symm {f f' : SphereMap} (hf : Cht f) (hf' : Cht f') (h : LC2 f f') : LC2 f' f :=
  ⟨h.1.symm hf hf', h.2.symm (hf.comp cht_exchange) (hf'.comp cht_exchange)⟩

theorem imgB_sc {Φ : SphereMap} (hΦ : Cht Φ) {c : Curve} (hc : c.trace ⊆ closure half) :
    imgB (bk Φ, c) = c.map Φ := by
  rw [imgB_eq hc]
  exact N17_2Chart.map_congr hc (fill_bk hΦ.cont)

/-- A chart, the first arc and the wall of the second pass. -/
abbrev X2 := BankMap × Curve × Wall

/-- The second arc in its place. -/
def walkB (s : Side) (x : X2) (c : Curve) : Curve := imgB (x.1, imgB (wallChart s.opp x.2.1, c.map exchange))

theorem measurable_walkB (s : Side) : Measurable fun z : X2 × Curve => walkB s z.1 z.2 :=
  measurable_imgB.comp ((measurable_fst.comp measurable_fst).prodMk (measurable_imgB.comp
    (((N3_2.measurable_wallChart _).comp (measurable_fst.comp (measurable_snd.comp measurable_fst))).prodMk
      (measurable_exch.comp measurable_snd))))

/-- The field of the second pass. -/
def K2 (k : ℝ) (s : Side) : Kernel X2 HField := (kap0 Unit k s.opp).comap (fun x => ((), x.2.2))
  (measurable_const.prodMk (measurable_snd.comp measurable_snd))

instance : IsMarkovKernel (K2 k s) := by unfold K2; infer_instance

def T2 (k : ℝ) (s : Side) (z : X2 × HField) : Curve := walkB s z.1 (upPass k s.opp z.1.2.2 z.2).arc

/-- The law of the second arc. -/
def κ2 (k : ℝ) (s : Side) (x : X2) : Measure Curve := (K2 k s x).map fun h => T2 k s (x, h)

theorem K2_eq (x : X2) : K2 k s x = kap0 Unit k s.opp ((), x.2.2) := Kernel.comap_apply _ _ _

/-- The arc of a pass is a measurable function of the wall and of the field. -/
theorem arc_noise {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (hk : ordinary k)
    {s : Side} {U : Ω → Wall} {H : Ω → HField} (hU : ∀ᵐ ω ∂P, (U ω).valid)
    (hC : CL P (fun ω => ((), U ω)) H (kap0 Unit k s)) :
    AEMeasurable (fun ω => (upPass k s (U ω) (H ω)).arc) P := by
  have h2 := (pass_noise hk hU hC).mF
  exact measurable_arcH.comp_aemeasurable (measurable_snd.comp_aemeasurable (measurable_fst.comp_aemeasurable h2))

theorem T2_cl {μ : Measure X2} [IsProbabilityMeasure μ] :
    CL (μ ⊗ₘ K2 k s) (fun z => ((), z.1.2.2)) Prod.snd (kap0 Unit k s.opp) := by
  have h1 : (μ ⊗ₘ K2 k s).map Prod.fst = μ := Measure.fst_compProd _ _
  have hC0 : CL (μ ⊗ₘ K2 k s) Prod.fst Prod.snd (K2 k s) := by
    refine cl_of_map_eq measurable_fst.aemeasurable measurable_snd.aemeasurable ?_
    rw [h1]
    exact Measure.map_id
  exact hC0.coarsen (g := fun x : X2 => ((), x.2.2))
    (measurable_const.prodMk (measurable_snd.comp measurable_snd)) (Eventually.of_forall fun z => K2_eq z.1)

theorem T2_aem (hk : ordinary k) {μ : Measure X2} [IsProbabilityMeasure μ] (hμ : ∀ᵐ x ∂μ, x.2.2.valid) :
    AEMeasurable (T2 k s) (μ ⊗ₘ K2 k s) := by
  have h1 : (μ ⊗ₘ K2 k s).map Prod.fst = μ := Measure.fst_compProd _ _
  have hU : ∀ᵐ z ∂μ ⊗ₘ K2 k s, z.1.2.2.valid :=
    ae_of_ae_map (f := Prod.fst) (p := fun x : X2 => x.2.2.valid) measurable_fst.aemeasurable (by rw [h1]; exact hμ)
  have h3 : AEMeasurable (fun z : X2 × HField => (upPass k s.opp z.1.2.2 z.2).arc) (μ ⊗ₘ K2 k s) :=
    arc_noise hk (U := fun z : X2 × HField => z.1.2.2) (H := Prod.snd) hU T2_cl
  have h4 : AEMeasurable (fun z : X2 × HField => (z.1, (upPass k s.opp z.1.2.2 z.2).arc)) (μ ⊗ₘ K2 k s) :=
    measurable_fst.aemeasurable.prodMk h3
  have h5 := (measurable_walkB s).comp_aemeasurable h4
  have e : T2 k s = (fun z : X2 × Curve => walkB s z.1 z.2) ∘
      fun z : X2 × HField => (z.1, (upPass k s.opp z.1.2.2 z.2).arc) := rfl
  rw [e]
  exact h5

theorem CL.map_eq {Ω X C : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace C] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Ω → X} {G : Ω → C} {K : Kernel X C} [IsMarkovKernel K] (h : CL P F G K) :
    P.map (fun ω => (F ω, G ω)) = P.map F ⊗ₘ K := by
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [lintegral_map' hf.aemeasurable (h.mF.prodMk h.mG), Measure.lintegral_compProd hf,
    lintegral_map' hf.lintegral_kernel_prod_right'.aemeasurable h.mF]
  exact h.test f hf

/-! ### The base law -/

/-- The data of the second pass. -/
def xv (k : ℝ) (s : Side) (v : Wall) (Φ : SphereMap) (h : HField) : X2 :=
  (bk Φ, (upPass k s v h).arc, (upPass k s v h).remaining.flip)

theorem xv_cl (hk : ordinary k) (hv : v.valid) (Φ : SphereMap) :
    CL ((passWord k s v).field k) (xv k s v Φ) (fun h => (upPass k s v h).turnedField) (K2 k s) := by
  have hp : IsProbabilityMeasure ((passWord k s v).field k) := N7_1F.isProb_word k _
  have h1 := second (P := (passWord k s v).field k) (s := s) (Y := fun _ : HField => ()) (U := fun _ => v)
    (H := id) hk (Eventually.of_forall fun _ => hv) (first hk hv)
  exact h1.coarsen (g := fun z : (ℕ → Rec) × Wall => ((bk Φ, arcH z.1, z.2) : X2)) (K' := K2 k s)
    (measurable_const.prodMk ((measurable_arcH.comp measurable_fst).prodMk measurable_snd))
    (Eventually.of_forall fun _ => rfl)

theorem flip_ends {u : Wall} (hu : u.valid) : u.flip.bottom = -u.top ∧ u.flip.top = -u.bottom := by
  rw [N8_1Fin.flip_eq hu]
  refine ⟨rfl, ?_⟩
  rw [top_list, top_list]
  simp only [List.map_map, Function.comp_def, List.map_reverse, List.sum_reverse]
  ring

/-- The good data. -/
def S2 (s : Side) (𝒞 : SphereMap → Prop) (b t : ℝ) : Set X2 :=
  {x | (∃ Ψ, 𝒞 Ψ ∧ x.1 = bk Ψ) ∧ (halfChord x.2.1 ∧ x.2.1.Simple ∧ Disjoint x.2.1.trace s.opp.physicalRay) ∧
    x.2.2.valid ∧ x.2.2.bottom = b ∧ x.2.2.top = t}

theorem xv_mem (hk : ordinary k) (hv : v.valid) {𝒞 : SphereMap → Prop} {Φ : SphereMap} (hΦ : 𝒞 Φ) :
    ∀ᵐ h ∂(passWord k s v).field k, xv k s v Φ h ∈ S2 s 𝒞 (-min v.top 0) (-min v.bottom 0) := by
  filter_upwards [two_good (s := s) hk hv, rem_ae (s := s) hk hv] with h h1 h2
  obtain ⟨⟨-, g1, g2, g3, -, -, g4, -⟩, -⟩ := h1
  obtain ⟨e1, e2⟩ := flip_ends g4.1
  exact ⟨⟨Φ, hΦ, rfl⟩, ⟨g1, g2, g3⟩, N8_1Fin.flip_valid g4.1, e1.trans (by rw [h2.2]), e2.trans (by rw [h2.1])⟩

theorem measurable_top : Measurable Wall.top := by
  have e : Wall.top = fun u : Wall => u.bottom + (u.steps.map fun m => m.2).sum := funext top_list
  rw [e]
  exact measurable_bottom.add (N7_3Fin.measurable_sum (Ω := Wall) measurable_steps (f := fun q => q.2.2)
    (measurable_snd.comp measurable_snd))

theorem measurableSet_S3 (s : Side) (b t : ℝ) :
    MeasurableSet {x : X2 | ((halfChord x.2.1 ∧ x.2.1.Simple) ∧ Disjoint x.2.1.trace s.opp.physicalRay) ∧
      x.2.2.valid ∧ x.2.2.bottom = b ∧ x.2.2.top = t} := by
  have hA : Measurable fun x : X2 => x.2.1 := measurable_fst.comp measurable_snd
  have hw : Measurable fun x : X2 => x.2.2 := measurable_snd.comp measurable_snd
  have h1 := hA (N9_4Fin.measurableSet_chord.inter (N7_2Fin.measurableSet_av s.opp))
  have h2 := hw (measurableSet_valid.inter ((measurable_bottom (measurableSet_singleton b)).inter
    (measurable_top (measurableSet_singleton t))))
  exact h1.inter h2

theorem xv_memS (hk : ordinary k) (hv : v.valid) {𝒞 : SphereMap → Prop} {Φ : SphereMap} (hΦ : 𝒞 Φ) :
    ∀ᵐ x ∂((passWord k s v).field k).map (xv k s v Φ), x ∈ S2 s 𝒞 (-min v.top 0) (-min v.bottom 0) := by
  have hm := (xv_cl (s := s) hk hv Φ).mF
  have h1 : ∀ᵐ x ∂((passWord k s v).field k).map (xv k s v Φ), x.1 = bk Φ :=
    (ae_map_iff hm (measurable_fst (measurableSet_singleton (bk Φ)))).2 (Eventually.of_forall fun _ => rfl)
  have h2 := (ae_map_iff hm (measurableSet_S3 s (-min v.top 0) (-min v.bottom 0))).2 (by
    filter_upwards [xv_mem (s := s) hk hv hΦ] with h hh using ⟨⟨⟨hh.2.1.1, hh.2.1.2.1⟩, hh.2.1.2.2⟩, hh.2.2⟩)
  filter_upwards [h1, h2] with x e1 e2 using ⟨⟨Φ, hΦ, e1⟩, ⟨e2.1.1.1, e2.1.1.2, e2.1.2⟩, e2.2⟩

/-! ### The second arc for given data -/

/-- The chart of the second arc. -/
def f2 (s : Side) (Ψ : SphereMap) (A : Curve) : SphereMap := Ψ ∘ (incident A s.opp.sign).chart ∘ exchange

theorem arc_side {A : Curve} (h : halfChord A ∧ A.Simple ∧ Disjoint A.trace s.opp.physicalRay) :
    N9_8.ispec A s.opp.sign (incident A s.opp.sign) ∧ Side1 s A (incident A s.opp.sign) :=
  side1_incident ⟨h.1.1, h.1.2.2, h.2.2⟩ h.2.1 h.1.2.1

theorem κ2_eq (hk : ordinary k) {𝒞 : SphereMap → Prop} {b t : ℝ} {x : X2} (hx : x ∈ S2 s 𝒞 b t) {Ψ : SphereMap}
    (hΨ : Cht Ψ) (e : x.1 = bk Ψ) : κ2 k s x = inChart (cf (f2 s Ψ x.2.1))
      (((passWord k s.opp x.2.2).field k).map fun h => (upPass k s.opp x.2.2 h).arc) := by
  obtain ⟨-, hA, hv, -⟩ := hx
  obtain ⟨hi, hS⟩ := arc_side hA
  have hr := hS.emb.cht
  have hf : Cht (f2 s Ψ x.2.1) := hΨ.comp (hr.comp cht_exchange)
  unfold inChart
  rw [AEMeasurable.map_map_of_aemeasurable (measurable_cf hf).aemeasurable (arc_aem hk s.opp hv)]
  have e1 : K2 k s x = (passWord k s.opp x.2.2).field k := WK_eq hk (passWord_ordered hv)
  unfold κ2
  rw [e1]
  refine Measure.map_congr ?_
  filter_upwards [two_good (s := s.opp) hk hv] with h hh
  have hc : (upPass k s.opp x.2.2 h).arc.trace ⊆ closure half := hh.1.2.1.2.2
  show walkB s x _ = (upPass k s.opp x.2.2 h).arc.map (cf (f2 s Ψ x.2.1))
  set c := (upPass k s.opp x.2.2 h).arc
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  have h1 : (c.map exchange).trace ⊆ closure half := by
    rw [(map_facts hc cht_exchange.cont).2.2]
    rintro _ ⟨p, hp, rfl⟩
    exact cht_exchange.maps (hc hp)
  have h2 : ((c.map exchange).map (incident x.2.1 s.opp.sign).chart).trace ⊆ closure half := by
    rw [(map_facts h1 hr.cont).2.2]
    rintro _ ⟨p, hp, rfl⟩
    exact hr.maps (h1 hp)
  rw [cf_map _ hc]
  unfold walkB
  rw [e, imgB_eq h1, N17_2Chart.map_congr h1 (N3_2.wallChart_and_fit hi).1, imgB_sc hΨ h2,
    N17_2Chart.map_map hK hK h1 hr.cont hr.maps hΨ.cont,
    N17_2Chart.map_map hK hK hc cht_exchange.cont cht_exchange.maps (hΨ.comp hr).cont]
  rfl

/-- The first arc in its chart. -/
def e2 (x : X2) : Curve := imgB (x.1, x.2.1)

theorem measurable_e2 : Measurable e2 :=
  measurable_imgB.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))

theorem κ2_tt (hk : ordinary k) {𝒞 : SphereMap → Prop} (h𝒞 : ∀ Ψ, 𝒞 Ψ → ChF Ψ)
    (hL : ∀ Ψ Ψ', 𝒞 Ψ → 𝒞 Ψ' → LC2 Ψ Ψ') {b t : ℝ} {x y : X2} (hx : x ∈ S2 s 𝒞 b t) (hy : y ∈ S2 s 𝒞 b t)
    (hr : Rel (fun n x => tw n (e2 x)) x y) : TT tw (κ2 k s x) (κ2 k s y) := by
  obtain ⟨⟨Ψ, hΨ, ex⟩, hA, hv, hb, ht⟩ := id hx
  obtain ⟨⟨Ψ', hΨ', ey⟩, hA', hv', hb', ht'⟩ := id hy
  have c1 := h𝒞 Ψ hΨ
  have c2 := h𝒞 Ψ' hΨ'
  rw [κ2_eq hk hx c1.cht ex, κ2_eq hk hy c2.cht ey]
  have hS := (arc_side hA).2
  have hS' := (arc_side hA').2
  have hsA : x.2.1 ∈ SC := ⟨hA.2.1, hA.1.2.2⟩
  have hsA' : y.2.1 ∈ SC := ⟨hA'.2.1, hA'.1.2.2⟩
  have hr' : Rel tw (x.2.1.map Ψ) (y.2.1.map Ψ') := by
    have h1 : Rel tw (e2 x) (e2 y) := hr
    unfold e2 at h1
    rwa [ex, ey, imgB_sc c1.cht hsA.2, imgB_sc c2.cht hsA'.2] at h1
  obtain ⟨r1, r2⟩ := rel_tw.1 hr'
  have m1 := sc_map c1.cht hsA
  have m2 := sc_map c2.cht hsA'
  obtain ⟨n1, n2, n3⟩ := map_facts hsA.2 c1.cht.cont
  obtain ⟨n1', n2', n3'⟩ := map_facts hsA'.2 c2.cht.cont
  have p1 := (near_of_rel m1.1 m2.1 r1).2
  have p2 := (near_of_rel (sc_rev m1).1 (sc_rev m2).1 r2).2
  rw [n1, hA.1.1, n3, n3'] at p1
  rw [N31_6.start_rev, n2, hA.1.2.1, N14_1.trace_rev_eq, N14_1.trace_rev_eq, n3, n3'] at p2
  have hL2 : LC2 (f2 s Ψ x.2.1) (f2 s Ψ' y.2.1) :=
    (Reg.lc2 c1.cht c2.cht (hL _ _ hΨ hΨ') (side1_reg hS) (side1_reg hS') p1 p2).exch
  have q1 := arc_ref (s := s.opp) hk hv
  have q2 := arc_ref (s := s.opp) hk hv'
  rw [hb, ht] at q1
  rw [hb', ht'] at q2
  exact chart_tt hk (c1.cht.comp (hS.emb.cht.comp cht_exchange)) (c2.cht.comp (hS'.emb.cht.comp cht_exchange)) hL2 q1 q2

/-! ### The two arcs -/

/-- The walks in a chart. -/
def mapW (Φ : SphereMap) (ab : WalkPair) : WalkPair := (ab.1.map Φ, ab.2.map Φ)

theorem joint_law (hk : ordinary k) (hv : v.valid) {Φ : SphereMap} (hΦ : Cht Φ) :
    (joint (((passWord k s v).field k).map (xv k s v Φ)) (κ2 k s)).map (fun z => (e2 z.1, z.2)) =
      (directWalkLaw k s v).map (mapW Φ) := by
  have hp : IsProbabilityMeasure ((passWord k s v).field k) := N7_1F.isProb_word k _
  have hC := xv_cl (s := s) hk hv Φ
  have hx := hC.mF
  have := (Measure.isProbabilityMeasure_map_iff hx).2 hp
  have hvm : MeasurableSet {x : X2 | x.2.2.valid} := by
    have h1 : MeasurableSet {u : Wall | u.valid} := N7_3Fin.measurableSet_valid
    exact h1.preimage (measurable_snd.comp measurable_snd)
  have hT : AEMeasurable (T2 k s) (((passWord k s v).field k).map (xv k s v Φ) ⊗ₘ K2 k s) := by
    refine T2_aem hk ((ae_map_iff hx hvm).2 ?_)
    filter_upwards [xv_mem (𝒞 := fun _ => True) (Φ := Φ) (s := s) hk hv trivial] with h hh using hh.2.2.1
  have e1 : joint (((passWord k s v).field k).map (xv k s v Φ)) (κ2 k s) = _ := joint_kmap hT
  rw [← CL.map_eq hC] at e1 hT
  have hG : Measurable fun z : X2 × Curve => (e2 z.1, z.2) := (measurable_e2.comp measurable_fst).prodMk measurable_snd
  have hB := base k hk s v hv
  have hD := (N8_1Fin.dbl_of hB).meas
  have hm1 : AEMeasurable (fun z : X2 × HField => (z.1, T2 k s z))
      (((passWord k s v).field k).map fun ω => (xv k s v Φ ω, (upPass k s v ω).turnedField)) :=
    measurable_fst.aemeasurable.prodMk hT
  rw [e1, AEMeasurable.map_map_of_aemeasurable hG.aemeasurable hm1,
    AEMeasurable.map_map_of_aemeasurable (hG.comp_aemeasurable hm1) (hC.mF.prodMk hC.mG)]
  have hF : Measurable fun ab : WalkPair => ((imgB (bk Φ, ab.1), imgB (bk Φ, ab.2)) : WalkPair) :=
    (measurable_imgB.comp (measurable_const.prodMk measurable_fst)).prodMk
      (measurable_imgB.comp (measurable_const.prodMk measurable_snd))
  have hsub : ∀ᵐ ab ∂directWalkLaw k s v, ab.1.trace ⊆ closure half ∧ ab.2.trace ⊆ closure half := by
    unfold directWalkLaw
    refine (ae_map_iff hD ((measurable_fst measurableSet_sub).inter (measurable_snd measurableSet_sub))).2 ?_
    filter_upwards [N8_1Fin.down_facts hB] with h hh using ⟨hh.1, hh.2.1⟩
  have e3 : (directWalkLaw k s v).map (mapW Φ) =
      (directWalkLaw k s v).map fun ab : WalkPair => ((imgB (bk Φ, ab.1), imgB (bk Φ, ab.2)) : WalkPair) :=
    Measure.map_congr (hsub.mono fun ab h => Prod.ext (imgB_sc hΦ h.1).symm (imgB_sc hΦ h.2).symm)
  rw [e3]
  unfold directWalkLaw
  rw [AEMeasurable.map_map_of_aemeasurable hF.aemeasurable hD]
  refine Measure.map_congr ?_
  filter_upwards [N8_1Fin.down_facts hB] with h hh
  refine Prod.ext rfl ?_
  show walkB s (xv k s v Φ h) (upPass k s v h).down.arc = imgB (bk Φ, (bothPasses k s v h).2)
  rw [hh.2.2]
  rfl

/-- **The germs of two passes.** -/
theorem walk_tt (hk : ordinary k) (hv : v.valid) (hv' : v'.valid) (hb : v.bottom = v'.bottom) (ht : v.top = v'.top)
    {Φ Φ' : SphereMap} (hΦ : ChF Φ) (hΦ' : ChF Φ') (hL : LC2 Φ Φ') :
    TT (two tw tw) ((directWalkLaw k s v).map (mapW Φ)) ((directWalkLaw k s v').map (mapW Φ')) := by
  have hp : IsProbabilityMeasure ((passWord k s v).field k) := N7_1F.isProb_word k _
  have hp' : IsProbabilityMeasure ((passWord k s v').field k) := N7_1F.isProb_word k _
  have hx := (xv_cl (s := s) hk hv Φ).mF
  have hx' := (xv_cl (s := s) hk hv' Φ').mF
  have i1 := (Measure.isProbabilityMeasure_map_iff hx).2 hp
  have i2 := (Measure.isProbabilityMeasure_map_iff hx').2 hp'
  let 𝒞 : SphereMap → Prop := fun Ψ => Ψ = Φ ∨ Ψ = Φ'
  have h𝒞 : ∀ Ψ, 𝒞 Ψ → ChF Ψ := by rintro Ψ (rfl | rfl); exacts [hΦ, hΦ']
  have hLL : ∀ Ψ Ψ', 𝒞 Ψ → 𝒞 Ψ' → LC2 Ψ Ψ' := by
    rintro Ψ Ψ' (rfl | rfl) (rfl | rfl)
    exacts [LC2.refl _, hL, hL.symm hΦ.cht hΦ'.cht, LC2.refl _]
  set S := S2 s 𝒞 (-min v.top 0) (-min v.bottom 0) with hS
  have a1 := xv_memS (s := s) hk hv (𝒞 := 𝒞) (Φ := Φ) (.inl rfl)
  have a2 := xv_memS (s := s) hk hv' (𝒞 := 𝒞) (Φ := Φ') (.inr rfl)
  rw [← hb, ← ht] at a2
  -- the first arc
  have e1 : ∀ {u : Wall} (hu : u.valid) {Ψ : SphereMap} (hΨ : Cht Ψ),
      (((passWord k s u).field k).map (xv k s u Ψ)).map e2 =
        inChart (cf Ψ) (((passWord k s u).field k).map fun h => (upPass k s u h).arc) := fun {u} hu {Ψ} hΨ => by
    unfold inChart
    rw [AEMeasurable.map_map_of_aemeasurable measurable_e2.aemeasurable (xv_cl (s := s) hk hu Ψ).mF,
      AEMeasurable.map_map_of_aemeasurable (measurable_cf hΨ).aemeasurable (arc_aem hk s hu)]
    refine Measure.map_congr ?_
    filter_upwards [two_good (s := s) hk hu] with h hh
    have hc : (upPass k s u h).arc.trace ⊆ closure half := hh.1.2.1.2.2
    exact (imgB_sc hΨ hc).trans (cf_map Ψ hc).symm
  have t1 : TT (fun n x => tw n (e2 x)) (((passWord k s v).field k).map (xv k s v Φ))
      (((passWord k s v').field k).map (xv k s v' Φ')) := by
    refine TT.pull flt_tw measurable_e2 ?_
    rw [e1 hv hΦ.cht, e1 hv' hΦ'.cht]
    have q2 := arc_ref (s := s) hk hv'
    rw [← hb, ← ht] at q2
    exact chart_tt hk hΦ.cht hΦ'.cht hL (arc_ref hk hv) q2
  -- the second arc
  have hval : ∀ {u : Wall} (hu : u.valid) (Ψ : SphereMap), ∀ᵐ x ∂((passWord k s u).field k).map (xv k s u Ψ),
      x.2.2.valid := fun {u} hu Ψ => by
    have hvm : MeasurableSet {x : X2 | x.2.2.valid} :=
      N7_3Fin.measurableSet_valid.preimage (measurable_snd.comp measurable_snd)
    refine (ae_map_iff (xv_cl (s := s) hk hu Ψ).mF hvm).2 ?_
    filter_upwards [xv_mem (𝒞 := fun _ => True) (Φ := Ψ) (s := s) hk hu trivial] with h hh using hh.2.2.1
  have k1 : AEMeasurable (κ2 k s) (((passWord k s v).field k).map (xv k s v Φ)) :=
    (kmap_aem (T2_aem hk (hval hv Φ))).1
  have k2 : AEMeasurable (κ2 k s) (((passWord k s v').field k).map (xv k s v' Φ')) :=
    (kmap_aem (T2_aem hk (hval hv' Φ'))).1
  have t2 := TT.comp (flt_tw.pull measurable_e2) flt_tw t1 k1 k2 (S := S)
    (ae_add_measure_iff.2 ⟨a1, a2⟩)
    fun x hx y hy hr => κ2_tt hk h𝒞 hLL hx hy hr
  have hG : Measurable fun z : X2 × Curve => (e2 z.1, z.2) := (measurable_e2.comp measurable_fst).prodMk measurable_snd
  have t3 := t2.map ((flt_tw.pull measurable_e2).two flt_tw) (flt_tw.two flt_tw) hG.aemeasurable hG.aemeasurable
    (S := univ) (Eventually.of_forall fun _ => mem_univ _) fun x _ y _ h => h
  rwa [joint_law hk hv hΦ.cht, joint_law hk hv' hΦ'.cht] at t3

end IGBlueprint.Lib.N12_1Fin
