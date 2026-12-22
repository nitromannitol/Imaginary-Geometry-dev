import IGBlueprint.Lib.N12_1FinWk
import IGBlueprint.Lib.N42_1FinMList

/-!
# Node 12.1: the runs

`fw`: one output, the walks beside a middle path with the redraw. `Rep`, `exists_rep`: the law of a run is an
image of a law with a common trivial tail.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped Classical NNReal ENNReal

namespace IGBlueprint.Lib.N12_1Fin

open IGBlueprint
open IGBlueprint.Lib.N6_3 (stubSeq)
open IGBlueprint.Lib.N9_4Fin (rd wk GP measurableSet_gp measurable_shields measurableSet_middle measurableSet_chord)
open IGBlueprint.Lib.N5_3Fin (Good)

/-! ### Families of joint laws -/

section Fam

variable {X Y Z W : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z] [MeasurableSpace W]

theorem joint_aem [Nonempty Y] [Nonempty Z] {μ : Measure X} [IsProbabilityMeasure μ] {κ : X → Measure Y}
    (hκ : AEMeasurable κ μ) (hp : ∀ᵐ x ∂μ, IsProbabilityMeasure (κ x)) {K : X × Y → Measure Z}
    (hK : AEMeasurable K (joint μ κ)) (hKp : ∀ᵐ z ∂joint μ κ, IsProbabilityMeasure (K z)) :
    AEMeasurable (fun x => joint (κ x) fun y => K (x, y)) μ := by
  obtain ⟨κ₀, h0, e0, e1⟩ := joint_eq hκ hp
  obtain ⟨K₀, h1, e2⟩ := N9_4Fin.exists_markov hK hKp
  refine ⟨fun x => (κ₀ ⊗ₖ K₀) x, (κ₀ ⊗ₖ K₀).measurable, ?_⟩
  rw [e1] at e2
  filter_upwards [e0, Measure.ae_ae_of_ae_compProd e2] with x a1 a2
  rw [a1]
  have h2 : AEMeasurable (fun y => K (x, y)) (κ₀ x) :=
    ⟨fun y => K₀ (x, y), K₀.measurable.comp measurable_prodMk_left, a2⟩
  have h3 : ∀ᵐ y ∂κ₀ x, IsProbabilityMeasure (K (x, y)) := a2.mono fun y hy => by rw [hy]; infer_instance
  ext B hB
  rw [(joint_apply h2 h3 hB).2, Kernel.compProd_apply hB]
  exact lintegral_congr_ae (a2.mono fun y hy => by simp only [hy])

theorem joint_map [Nonempty Y] {μ : Measure X} [IsProbabilityMeasure μ] {K : X → Measure Y}
    (hK : AEMeasurable K μ) (hp : ∀ᵐ x ∂μ, IsProbabilityMeasure (K x)) {f : X × Y → W} (hf : Measurable f) :
    (joint μ K).map f = μ.bind fun x => (K x).map fun y => f (x, y) := by
  obtain ⟨κ, h0, e0, e1⟩ := joint_eq hK hp
  have e2 : (fun x => (κ x).map fun y => f (x, y)) = fun x => ((Kernel.id ×ₖ κ) x).map f := funext fun x => by
    rw [Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod, Measure.map_map hf measurable_prodMk_left]
    rfl
  have h1 : Measurable fun x => (κ x).map fun y => f (x, y) := by
    rw [e2]; exact (Measure.measurable_map f hf).comp (Kernel.id ×ₖ κ).measurable
  rw [Measure.bind_congr_right (g := fun x => (κ x).map fun y => f (x, y)) (e0.mono fun x hx => by simp only [hx])]
  ext B hB
  rw [Measure.map_apply hf hB, (joint_apply hK hp (hf hB)).2, Measure.bind_apply hB h1.aemeasurable]
  refine lintegral_congr_ae (e0.mono fun x hx => ?_)
  show K x (Prod.mk x ⁻¹' (f ⁻¹' B)) = ((κ x).map fun y => f (x, y)) B
  rw [hx]
  exact (Measure.map_apply (hf.comp measurable_prodMk_left) hB).symm

end Fam

variable {k : ℝ} {p : Profile}

/-! ### One output -/

/-- The law of one output. -/
def fw (k : ℝ) (p : Profile) (x : Curve) : Measure Output := joint (wk k p x) fun W => rd k (shields W)

theorem forward_eq (h : p.one = none) (x : Curve) : p.forward k x = fw k p x := by
  unfold Profile.forward fw
  rw [N9_4Fin.K_eq h]
  congr 1
  exact funext fun W => N9_4Fin.redraw_eq h _

theorem rd_aemW (hk : ordinary k) (hp : p.valid) {x : Curve} (hx : Middle x) :
    AEMeasurable (fun W => rd k (shields W)) (wk k p x) := by
  have hm : Measurable fun W : Walks => (x, shields W) := measurable_const.prodMk measurable_shields
  have hL : ∀ᵐ z ∂(wk k p x).map fun W : Walks => (x, shields W), z ∈ GP :=
    (ae_map_iff hm.aemeasurable measurableSet_gp).2 ((wk_good hk hp hx).mono fun _ h => h.2)
  exact (N9_4Fin.rd_aem hk hL).comp_measurable hm

theorem rd_probW (hk : ordinary k) (hp : p.valid) {x : Curve} (hx : Middle x) :
    ∀ᵐ W ∂wk k p x, IsProbabilityMeasure (rd k (shields W)) :=
  (wk_good hk hp hx).mono fun W h => N9_4Fin.rd_prob (z := (x, shields W)) hk h.2

theorem wk_probM (hk : ordinary k) (hp : p.valid) {x : Curve} (hx : Middle x) : IsProbabilityMeasure (wk k p x) :=
  N9_4Fin.wk_prob (N9_4Fin.fam hk) hp hx

theorem fw_prob (hk : ordinary k) (hp : p.valid) {x : Curve} (hx : Middle x) : IsProbabilityMeasure (fw k p x) := by
  have := wk_probM hk hp hx
  exact joint_prob (rd_aemW hk hp hx) (rd_probW hk hp hx)

/-- The stubs of an output. -/
abbrev twO := two twW tw

theorem flt_twO : Flt twO := flt_twW.two flt_tw

theorem fw_tt (hk : ordinary k) (hp : p.valid) {x y : Curve} (hx : Middle x) (hy : Middle y) (h : Rel tw x y) :
    TT twO (fw k p x) (fw k p y) :=
  TT.comp flt_twW flt_tw (wk_tt hk hp hx hy h) (rd_aemW hk hp hx) (rd_aemW hk hp hy)
    (S := {W | ∃ M, (M, shields W) ∈ GP})
    (ae_add_measure_iff.2 ⟨(wk_good hk hp hx).mono fun _ h => ⟨x, h.2⟩, (wk_good hk hp hy).mono fun _ h => ⟨y, h.2⟩⟩)
    fun _ hW _ hW' hr => rd_walk hk hW hW' hr

/-- The good outputs. -/
def SO : Set Output := {z | (Good z.1.1.1 ∧ Good z.1.1.2.rev) ∧ (Good z.1.2.1 ∧ Good z.1.2.2.rev) ∧ Middle z.2}

theorem measurableSet_good : MeasurableSet {c : Curve | Good c} := by
  have e : {c : Curve | Good c} = {c | halfChord c ∧ c.Simple} := ext fun c => and_comm
  rw [e]; exact measurableSet_chord

/-- The good walks. -/
def SW' : Set Walks := {w | (Good w.1.1 ∧ Good w.1.2.rev) ∧ (Good w.2.1 ∧ Good w.2.2.rev)}

theorem measurableSet_sw : MeasurableSet SW' := by
  have h := measurableSet_good
  have h' := measurable_rev h
  exact ((measurable_fst.comp measurable_fst h).inter (measurable_snd.comp measurable_fst h')).inter
    ((measurable_fst.comp measurable_snd h).inter (measurable_snd.comp measurable_snd h'))

theorem sw_good {W : Walks} (h : W ∈ SW) : W ∈ SW' := by
  obtain ⟨M, -, h1, h2⟩ := h
  exact ⟨⟨⟨h1.2.2.1, h1.1⟩, ⟨N14_1.simple_rev h1.2.2.2.1, h1.2.1⟩⟩,
    ⟨⟨h2.2.2.1, h2.1⟩, ⟨N14_1.simple_rev h2.2.2.2.1, h2.2.1⟩⟩⟩

theorem measurableSet_so : MeasurableSet SO := by
  have h := (measurable_fst measurableSet_sw).inter (measurable_snd (α := Walks) measurableSet_middle)
  convert h using 1
  ext z
  exact and_assoc.symm

theorem fw_good (hk : ordinary k) (hp : p.valid) {x : Curve} (hx : Middle x) : ∀ᵐ z ∂fw k p x, z ∈ SO := by
  have := wk_probM hk hp hx
  refine joint_ae (rd_aemW hk hp hx) (rd_probW hk hp hx) ⟨SO, measurableSet_so, fun _ h => h, ?_⟩
  filter_upwards [wk_good hk hp hx] with W hW
  have h1 := (rd_tt hk hW.2 hW.2 (Rel.refl _) (Rel.refl _)).2
  filter_upwards [h1] with c hc
  exact ⟨(sw_good hW.1).1, (sw_good hW.1).2, hc⟩

/-- A family of laws which is measurable on the middle paths. -/
def Msb {Y : Type} [MeasurableSpace Y] (R : Curve → Measure Y) : Prop :=
  ∀ μ : Measure Curve, IsProbabilityMeasure μ → (∀ᵐ M ∂μ, Middle M) → AEMeasurable R μ

theorem gp_joint (hk : ordinary k) (hp : p.valid) {μ : Measure Curve} [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ M ∂μ, Middle M) : ∀ᵐ z ∂joint μ (wk k p), (z.1, shields z.2) ∈ GP := by
  have hw := N9_4Fin.wk_aem hk (N9_4Fin.fam hk) hp hμ
  have hwp : ∀ᵐ x ∂μ, IsProbabilityMeasure (wk k p x) := hμ.mono fun x hx => wk_probM hk hp hx
  refine joint_ae hw hwp ⟨{z | (z.1, shields z.2) ∈ GP}, N9_4Fin.measurable_msh measurableSet_gp, fun _ h => h, ?_⟩
  filter_upwards [hμ] with x hx
  filter_upwards [wk_good hk hp hx] with W h
  exact h.2

theorem fw_msb (hk : ordinary k) (hp : p.valid) : Msb (fw k p) := by
  intro μ hμp hμ
  have hw := N9_4Fin.wk_aem hk (N9_4Fin.fam hk) hp hμ
  have hwp : ∀ᵐ x ∂μ, IsProbabilityMeasure (wk k p x) := hμ.mono fun x hx => wk_probM hk hp hx
  have hG := gp_joint hk hp hμ
  have hK : AEMeasurable (fun z : Curve × Walks => rd k (shields z.2)) (joint μ (wk k p)) := N9_4Fin.rd_aem' hk hG
  have hKp : ∀ᵐ z ∂joint μ (wk k p), IsProbabilityMeasure (rd k (shields z.2)) := by
    filter_upwards [hG] with z hz
    exact N9_4Fin.rd_prob (z := (z.1, shields z.2)) hk hz
  have h := joint_aem hw hwp hK hKp
  unfold fw
  exact h

/-! ### The records -/

theorem jWalk_mono {h h' : ℝ} (h0 : 0 < h) (hh : h ≤ h') {v w : Walks} (e : jWalk h v = jWalk h w) :
    jWalk h' v = jWalk h' w := by
  obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
  obtain ⟨a1, a2⟩ := Prod.ext_iff.1 e1
  obtain ⟨a3, a4⟩ := Prod.ext_iff.1 e2
  exact Prod.ext (Prod.ext (J_mono h0 hh a1) (J_mono h0 hh a2)) (Prod.ext (J_mono h0 hh a3) (J_mono h0 hh a4))

theorem jRun_mono {h h' : ℝ} (h0 : 0 < h) (hh : h ≤ h') : ∀ {v w : List Output}, jRun h v = jRun h w →
    jRun h' v = jRun h' w
  | [], [], _ => rfl
  | [], _ :: _, e => by simp [jRun] at e
  | _ :: _, [], e => by simp [jRun] at e
  | a :: v, b :: w, e => by
    obtain ⟨e1, e2⟩ := List.cons.inj e
    obtain ⟨a1, a2⟩ := Prod.ext_iff.1 e1
    have h3 := jRun_mono h0 hh (v := v) (w := w) e2
    show (jWalk h' a.1, J h' a.2) :: jRun h' v = (jWalk h' b.1, J h' b.2) :: jRun h' w
    rw [h3, jWalk_mono h0 hh a1, J_mono h0 hh a2]

theorem measurable_jWalk (h : ℝ) : Measurable (jWalk h) :=
  (((measurable_J h).comp (measurable_fst.comp measurable_fst)).prodMk
    ((measurable_J h).comp (measurable_snd.comp measurable_fst))).prodMk
  (((measurable_J h).comp (measurable_fst.comp measurable_snd)).prodMk
    ((measurable_J h).comp (measurable_snd.comp measurable_snd)))

theorem measurable_jRun (h : ℝ) : Measurable (jRun h) := by
  have : Inhabited Output := ⟨((N1_2.axisCurve, N1_2.axisCurve), (N1_2.axisCurve, N1_2.axisCurve)), N1_2.axisCurve⟩
  exact N42_1Fin.measurable_map (l := fun v : List Output => v) measurable_id
    (f := fun _ z => (jWalk h z.1, J h z.2)) ((((measurable_jWalk h).comp measurable_fst).prodMk
      ((measurable_J h).comp measurable_snd)).comp measurable_snd)

theorem jWalk_of {v w : Walks} (hv : v ∈ SW') (hw : w ∈ SW') (h : Rel twW v w) :
    ∃ H : ℝ, 0 < H ∧ jWalk H v = jWalk H w := by
  obtain ⟨h1, h2⟩ := (rel_two (flt_tw.two flt_tw) (flt_tw.two flt_tw)).1 h
  obtain ⟨r1, r2⟩ := (rel_two flt_tw flt_tw).1 h1
  obtain ⟨r3, r4⟩ := (rel_two flt_tw flt_tw).1 h2
  obtain ⟨H1, p1, m1⟩ := mat_of hv.1.1 hw.1.1 r1
  obtain ⟨H2, p2, m2⟩ := mat_of_rev hv.1.2 hw.1.2 r2
  obtain ⟨H3, p3, m3⟩ := mat_of hv.2.1 hw.2.1 r3
  obtain ⟨H4, p4, m4⟩ := mat_of_rev hv.2.2 hw.2.2 r4
  have l1 : H1 ≤ max (max H1 H2) (max H3 H4) := (le_max_left _ _).trans (le_max_left _ _)
  have l2 : H2 ≤ max (max H1 H2) (max H3 H4) := (le_max_right _ _).trans (le_max_left _ _)
  have l3 : H3 ≤ max (max H1 H2) (max H3 H4) := (le_max_left _ _).trans (le_max_right _ _)
  have l4 : H4 ≤ max (max H1 H2) (max H3 H4) := (le_max_right _ _).trans (le_max_right _ _)
  exact ⟨_, p1.trans_le l1, Prod.ext (Prod.ext (J_mono p1 l1 m1.J) (J_mono p2 l2 m2.J))
    (Prod.ext (J_mono p3 l3 m3.J) (J_mono p4 l4 m4.J))⟩

/-! ### The runs -/

/-- A family of laws of lists as an image of laws with a common trivial tail. -/
structure Rep (L : Curve → Measure (List Output)) where
  X : Type
  [mX : MeasurableSpace X]
  [sX : StandardBorelSpace X]
  [nX : Nonempty X]
  Z : Type
  [mZ : MeasurableSpace Z]
  [sZ : StandardBorelSpace Z]
  s : ℕ → X → Z
  flt : Flt s
  e : X → List Output
  he : Measurable e
  Λ : Curve → Measure X
  S : Set X
  hS : MeasurableSet S
  eq : ∀ x, Middle x → L x = (Λ x).map e
  prob : ∀ x, Middle x → IsProbabilityMeasure (Λ x)
  good : ∀ x, Middle x → ∀ᵐ v ∂(Λ x), v ∈ S
  tt : ∀ x y, Middle x → Middle y → Rel tw x y → TT s (Λ x) (Λ y)
  msb : Msb Λ
  rcd : ∀ v ∈ S, ∀ w ∈ S, Rel s v w → ∃ H : ℝ, 0 < H ∧ jRun H (e v) = jRun H (e w)

attribute [instance] Rep.mX Rep.sX Rep.nX Rep.mZ Rep.sZ

theorem rep_zero : Nonempty (Rep (p.runLaw k 0)) := by
  refine ⟨{
    X := Unit
    Z := Unit
    s := fun _ _ => ()
    flt := ⟨fun _ => measurable_const, fun _ _ _ => ⟨id, measurable_id, fun _ => rfl⟩⟩
    e := fun _ => []
    he := measurable_const
    Λ := fun _ => Measure.dirac ()
    S := univ
    hS := MeasurableSet.univ
    eq := fun x _ => ?_
    prob := fun _ _ => inferInstance
    good := fun _ _ => Eventually.of_forall fun _ => mem_univ _
    tt := fun _ _ _ _ _ => ⟨inferInstance, inferInstance, fun B hB => ⟨rfl, ?_⟩⟩
    msb := fun _ _ _ => measurable_const.aemeasurable
    rcd := fun _ _ _ _ _ => ⟨1, one_pos, rfl⟩ }⟩
  · show Measure.dirac [] = _
    exact (Measure.map_dirac' measurable_const ()).symm
  · rw [Measure.dirac_apply]
    by_cases h : () ∈ B
    · exact .inr (indicator_of_mem h _)
    · exact .inl (indicator_of_notMem h _)

theorem snd_mid (hk : ordinary k) (hp : p.valid) {x : Curve} (hx : Middle x) :
    ∀ᵐ c ∂(fw k p x).map Prod.snd, Middle c :=
  (ae_map_iff measurable_snd.aemeasurable measurableSet_middle).2 ((fw_good hk hp hx).mono fun _ h => h.2.2)

theorem msb_snd (hk : ordinary k) (hp : p.valid) {Y : Type} [MeasurableSpace Y] {R : Curve → Measure Y} (hR : Msb R)
    {x : Curve} (hx : Middle x) : AEMeasurable (fun z : Output => R z.2) (fw k p x) := by
  have := fw_prob hk hp hx
  exact (hR _ ((Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).2 this)
    (snd_mid hk hp hx)).comp_measurable measurable_snd

theorem msb_joint (hk : ordinary k) (hp : p.valid) {Y : Type} [MeasurableSpace Y] [Nonempty Y]
    {R : Curve → Measure Y} (hR : Msb R) (hRp : ∀ x, Middle x → IsProbabilityMeasure (R x)) :
    Msb fun x => joint (fw k p x) fun z => R z.2 := fun μ hμp hμ => by
  have h1 := fw_msb hk hp μ hμp hμ
  have h2 : ∀ᵐ x ∂μ, IsProbabilityMeasure (fw k p x) := hμ.mono fun x hx => fw_prob hk hp hx
  have h3 : ∀ᵐ z ∂joint μ (fw k p), Middle z.2.2 :=
    joint_ae h1 h2 ⟨{z | Middle z.2.2}, (measurable_snd.comp measurable_snd) measurableSet_middle, fun _ h => h,
      hμ.mono fun x hx => (fw_good hk hp hx).mono fun z h => h.2.2⟩
  have hm : Measurable fun z : Curve × Output => z.2.2 := measurable_snd.comp measurable_snd
  have := joint_prob h1 h2
  have h4 := (hR ((joint μ (fw k p)).map fun z => z.2.2)
    ((Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 this)
    ((ae_map_iff hm.aemeasurable measurableSet_middle).2 h3)).comp_measurable hm
  exact joint_aem h1 h2 (K := fun z => R z.2.2) h4 (h3.mono fun z hz => hRp _ hz)

theorem rep_succ (hk : ordinary k) (hp : p.valid) (hw : p.one = none) {n : ℕ} (r : Rep (p.runLaw k n)) :
    Nonempty (Rep (p.runLaw k (n + 1))) := by
  have hpR : ∀ {x : Curve}, Middle x → ∀ᵐ z ∂fw k p x, IsProbabilityMeasure (r.Λ z.2) := fun {x} hx =>
    (fw_good hk hp hx).mono fun z h => r.prob _ h.2.2
  have hcons : Measurable fun z : Output × r.X => z.1 :: r.e z.2 :=
    N42_1Fin.measurable_cons measurable_fst (r.he.comp measurable_snd)
  refine ⟨{
    X := Output × r.X
    Z := _
    s := two twO r.s
    flt := flt_twO.two r.flt
    e := fun z => z.1 :: r.e z.2
    he := hcons
    Λ := fun x => joint (fw k p x) fun z => r.Λ z.2
    S := SO ×ˢ r.S
    hS := measurableSet_so.prod r.hS
    eq := fun x hx => ?_
    prob := fun x hx => ?_
    good := fun x hx => ?_
    tt := fun x y hx hy h => ?_
    msb := msb_joint hk hp r.msb r.prob
    rcd := ?_ }⟩
  · have := fw_prob hk hp hx
    rw [joint_map (msb_snd hk hp r.msb hx) (hpR hx) hcons]
    show (p.forward k x).bind _ = _
    rw [forward_eq hw]
    refine Measure.bind_congr_right ((fw_good hk hp hx).mono fun z h => ?_)
    show (p.runLaw k n z.2).map (List.cons z) = _
    have hc : Measurable fun v : List Output => z :: v := N42_1Fin.measurable_cons measurable_const measurable_id
    rw [r.eq _ h.2.2]
    exact Measure.map_map hc r.he
  · have := fw_prob hk hp hx
    exact joint_prob (msb_snd hk hp r.msb hx) (hpR hx)
  · have := fw_prob hk hp hx
    refine joint_ae (msb_snd hk hp r.msb hx) (hpR hx) ⟨SO ×ˢ r.S, measurableSet_so.prod r.hS, fun _ h => h, ?_⟩
    filter_upwards [fw_good hk hp hx] with z hz
    filter_upwards [r.good _ hz.2.2] with v hv using ⟨hz, hv⟩
  · refine TT.comp flt_twO r.flt (fw_tt hk hp hx hy h) (msb_snd hk hp r.msb hx) (msb_snd hk hp r.msb hy) (S := SO)
      (ae_add_measure_iff.2 ⟨fw_good hk hp hx, fw_good hk hp hy⟩) fun z hz w hw hr => ?_
    exact r.tt _ _ hz.2.2 hw.2.2 ((rel_two flt_twW flt_tw).1 hr).2
  · rintro v ⟨h1, h2⟩ w ⟨h1', h2'⟩ hr
    obtain ⟨a1, a2⟩ := (rel_two flt_twO r.flt).1 hr
    obtain ⟨a3, a4⟩ := (rel_two flt_twW flt_tw).1 a1
    obtain ⟨H1, p1, m1⟩ := jWalk_of (v := v.1.1) (w := w.1.1) ⟨h1.1, h1.2.1⟩ ⟨h1'.1, h1'.2.1⟩ a3
    obtain ⟨H2, p2, m2⟩ := mat_of (mid_good h1.2.2) (mid_good h1'.2.2) a4
    obtain ⟨H3, p3, m3⟩ := r.rcd _ h2 _ h2' a2
    have l1 : H1 ≤ max H1 (max H2 H3) := le_max_left _ _
    have l2 : H2 ≤ max H1 (max H2 H3) := (le_max_left _ _).trans (le_max_right _ _)
    have l3 : H3 ≤ max H1 (max H2 H3) := (le_max_right _ _).trans (le_max_right _ _)
    refine ⟨_, p1.trans_le l1, ?_⟩
    show (jWalk _ v.1.1, J _ v.1.2) :: jRun _ (r.e v.2) = (jWalk _ w.1.1, J _ w.1.2) :: jRun _ (r.e w.2)
    rw [jRun_mono p3 l3 m3, jWalk_mono p1 l1 m1, J_mono p2 l2 m2.J]

theorem exists_rep (hk : ordinary k) (hp : p.valid) (hw : p.one = none) : ∀ n, Nonempty (Rep (p.runLaw k n))
  | 0 => rep_zero
  | n + 1 => (exists_rep hk hp hw n).elim fun r => rep_succ hk hp hw r

end IGBlueprint.Lib.N12_1Fin
