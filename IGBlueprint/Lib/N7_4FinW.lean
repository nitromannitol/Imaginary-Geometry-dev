import IGBlueprint.Lib.N7_4FinV
import IGBlueprint.Lib.N9_4FinCnjF

/-!
# Node 7.4: the pair of lines as an image of the first line and a stage in its pocket

`joint_eq`: the law `J` of the two lines is the image of the law of the first line and of a stage sampled in
its pocket. `inner_swap`: means over the stage are means over `J`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N7_4Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N5_2Fin
open IGBlueprint.Lib.N7_3Fin (Cst Fit Emb Cls Facts smp measurable_smp pth measurable_pth pth_eq WK WK_eq imgB_eq
  measurable_fillChart)
open IGBlueprint.Lib.N8_1Fin (rdr Reg bk fill_bk imgB measurable_imgB measurable_bk)
open IGBlueprint.Lib.N3_2 (BankMap fillChart wallChart measurable_wallChart)
open IGBlueprint.Lib.N17_2Chart (aff)

variable {k : ℝ} {s : Side} {w : Word} {e : ℝ}

/-- The chart of the pocket of `m`, read from the launch point. -/
def pkc (s : Side) (e : ℝ) (m : Curve) : SphereMap := fillChart (wallChart s m) ∘ aff 1 (lp0 s e m)

theorem pkc_eq {m : Curve} (hm : Line m) (hg : m ∈ Gd s) {x₀ : ℝ} (hx : (pk s m).chart (realPt x₀) = realPt e) :
    EqOn (pkc s e m) ((pk s m).chart ∘ aff 1 x₀) (closure half) := fun p hp => by
  show fillChart (wallChart s m) (aff 1 (lp0 s e m) p) = (pk s m).chart (aff 1 x₀ p)
  rw [lp0_eq hm hg hx]
  exact wch_eq hm hg (N17_2Chart.mapsTo_aff one_pos _ hp)

theorem pkc_emb {m : Curve} (hm : Line m) (hg : m ∈ Gd s) {x₀ : ℝ}
    (hx : (pk s m).chart (realPt x₀) = realPt e) : Emb (pkc s e m) := by
  exact N8_1Fin.emb_congr ((side1_pk hm hg).emb.comp (N7_3Fin.Emb.aff one_pos x₀)) (pkc_eq hm hg hx)

theorem measurable_pkB (s : Side) (e : ℝ) : Measurable fun m : Curve => bk (pkc s e m) := by
  refine measurable_bk.comp (Measurable.of_eval fun z => ?_)
  refine measurable_fillChart.comp ((measurable_wallChart s).prodMk ?_)
  have h1 : Measurable ((fun x : ℝ => translate (x : ℂ) z) ∘ lp0 s e) :=
    (N7_3Fin.measurable_translate z).comp (measurable_lp0 e)
  have h2 : (fun m : Curve => aff 1 (lp0 s e m) z) = (fun x : ℝ => translate (x : ℂ) z) ∘ lp0 s e :=
    funext fun m => (congrFun (N7_3Fin.translate_eq (lp0 s e m)) z).symm
  show Measurable fun m : Curve => aff 1 (lp0 s e m) z
  exact h2 ▸ h1

/-- The preimage of a curve in the pocket. -/
def lift (s : Side) (e : ℝ) (m Y : Curve) : Curve :=
  if h : ∃ A : Curve, Line A ∧ A.map (pkc s e m) = Y then h.choose else default

theorem lift_map {m : Curve} (hE : Emb (pkc s e m)) {A : Curve} (hA : Line A) :
    lift s e m (A.map (pkc s e m)) = A := by
  have h : ∃ B : Curve, Line B ∧ B.map (pkc s e m) = A.map (pkc s e m) := ⟨A, hA, rfl⟩
  unfold lift
  rw [dite_eq_left h]
  exact N9_4Fin.map_inj' hE.cont hE.inj h.choose_spec.1.sub hA.sub h.choose_spec.2

/-- The second line can be launched in the pocket of the first. -/
def InOk (k : ℝ) (s : Side) (w : Word) (e : ℝ) : Prop :=
  ∀ᵐ c ∂chordal k w, c ∈ Gd s → ∃ x₀, (pk s c).chart (realPt x₀) = realPt e ∧
    (wdOf k (hin k s w c) x₀).ready ∧ Cls k s (wdOf k (hin k s w c) x₀)

/-- The stages that fit a word, with an injective trace. -/
def Tg (s : Side) : Set (Word × Stage) :=
  {p | p ∈ N7_3Fin.fitSet s ∧ InjOn p.2.η {t : ℝ≥0 | (t : ℝ≥0∞) < p.2.life}}

/-- **The path determines the stage.** -/
theorem tg_same {v v' : Word} {a b : Stage} (ha : (v, a) ∈ Tg s) (hb : (v', b) ∈ Tg s) (h : a.path = b.path) :
    N8_3Fin.Same a b := by
  obtain ⟨⟨ra, fa⟩, ia⟩ := ha
  obtain ⟨⟨rb, fb⟩, ib⟩ := hb
  have fr : ∀ {c : Stage}, c ∈ Reg → ∀ t : ℝ≥0, c.life ≤ (t : ℝ≥0∞) → c.W t = c.W c.life.toNNReal :=
    fun {c} hc t ht => by
      have hl : c.life ≠ ⊤ := (ht.trans_lt ENNReal.coe_lt_top).ne
      refine ((N7_3Fin.reg_more hc).2.2.2.2 hl).2.1 t ?_
      rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal hl]; exact ht
  obtain ⟨hl, he⟩ := N4_5CapacityRead.life_eta_eq_of_path_eq fa.gen fb.gen ia ib fa.cont fb.cont fa.zero
    fb.zero h
  have hW := N4_5CapacityRead.driver_eq_before_end fa.gen fb.gen fa.cont fb.cont fa.zero fb.zero hl he
  refine ⟨hl, funext fun t => ?_, funext fun t => ?_⟩
  · exact N8_1Fin.eq_all (N2_5.continuous_eta_of_generated fa.gen) (N2_5.continuous_eta_of_generated fb.gen)
      (fa.gen.1.1.trans fb.gen.1.1.symm) (fun t ht => he ht) fa.gen.2.2.1 (by rw [hl]; exact fb.gen.2.2.1) t
  · exact N8_1Fin.eq_all fa.cont fb.cont (fa.zero.trans fb.zero.symm) (fun t ht => hW ht) (fr ra)
      (by rw [hl]; exact fr rb) t

theorem tg_line {v : Word} {a : Stage} (h : (v, a) ∈ Tg s) : Line a.path := by
  have hF := h.1.2
  refine ⟨hF.walk.start, hF.walk.sub, fun t ht t' ht' e => hF.simple ⟨ht.1, ht.2.le⟩ ⟨ht'.1, ht'.2.le⟩ e,
    fun t ht e => ?_⟩
  have hm : a.path.run t ∈ a.path.trace := ⟨t, ⟨ht.1, ht.2.le⟩, rfl⟩
  by_cases hl : a.life = ⊤
  · have h1 : a.path.run 1 = pole := StrongMarkov.path_finish' hF.gen hl
    exact absurd (hF.simple ⟨ht.1, ht.2.le⟩ ⟨zero_le_one, le_rfl⟩ (e.trans h1.symm)) ht.2.ne
  · obtain ⟨x, Sa, -, -⟩ := hF.stop_at (lt_top_iff_ne_top.2 hl)
    rw [e, Sa.tr] at hm
    obtain ⟨z, -, hz⟩ := hm
    exact OnePoint.coe_ne_infty z hz

theorem measurableSet_tg (s : Side) : MeasurableSet (Tg s) := by
  have h1 : MeasurableSet {p : Word × Stage | InjOn (StrongMarkov.ηP p.2) {t : ℝ≥0 | (t : ℝ≥0∞) < p.2.life}} :=
    N4_5DriverRead.measurableSet_injective_before (η := fun p : Word × Stage => StrongMarkov.ηP p.2)
      (fun p => StrongMarkov.continuous_ηP p.2) (fun t => (StrongMarkov.measurable_ηP t).comp measurable_snd)
      (PathMeasurable.measurable_life.comp measurable_snd)
  convert (N7_3Fin.measurableSet_fitSet s).inter h1 using 1
  ext p
  refine and_congr_right fun h => ?_
  have h2 : StrongMarkov.ηP p.2 = p.2.η := by
    simp only [StrongMarkov.ηP, ite_eq_left (N2_5.continuous_eta_of_generated h.2.gen)]
  show InjOn p.2.η _ ↔ InjOn (StrongMarkov.ηP p.2) _
  rw [h2]

/-- The stage of a word with a given path. -/
def stg (s : Side) (v : Word) (A : Curve) : Stage :=
  if h : ∃ a : Stage, (v, a) ∈ Tg s ∧ a.path = A then h.choose else default

theorem stg_spec {v : Word} {a : Stage} (h : (v, a) ∈ Tg s) :
    (v, stg s v a.path) ∈ Tg s ∧ (stg s v a.path).path = a.path := by
  have h1 : ∃ b : Stage, (v, b) ∈ Tg s ∧ b.path = a.path := ⟨a, h, rfl⟩
  unfold stg
  rw [dite_eq_left h1]
  exact h1.choose_spec

/-- What holds for almost every pair of lines. -/
def PGood (k : ℝ) (s : Side) (w : Word) (e : ℝ) (z : Curve × Curve) : Prop :=
  Line z.1 ∧ z.1 ∈ Gd s ∧ ∃ x₀ a, (pk s z.1).chart (realPt x₀) = realPt e ∧
    iw k s w e z.1 = wdOf k (hin k s w z.1) x₀ ∧ (iw k s w e z.1).ready ∧ Cls k s (iw k s w e z.1) ∧
    (iw k s w e z.1, a) ∈ Tg s ∧ z.2 = a.path.map (pkc s e z.1)

/-- The law of the first line on the good event and of the field in its pocket. -/
def Tht (k : ℝ) (s : Side) (w : Word) (e : ℝ) : Measure (Curve × HField) :=
  ((chordal k w).restrict (Gd s)) ⊗ₘ ((WK k).comap (iw k s w e) (measurable_iw e))

/-- The two lines. -/
def two (k : ℝ) (s : Side) (w : Word) (e : ℝ) (p : Curve × HField) : Curve × Curve :=
  (p.1, imgB (bk (pkc s e p.1), pth (smp k (iw k s w e p.1, p.2))))

theorem measurable_smpq : Measurable fun p : Curve × HField => smp k (iw k s w e p.1, p.2) :=
  (measurable_smp k).comp (((measurable_iw e).comp measurable_fst).prodMk measurable_snd)

theorem measurable_two : Measurable (two k s w e) :=
  measurable_fst.prodMk (measurable_imgB.comp (((measurable_pkB s e).comp measurable_fst).prodMk
    (measurable_pth.comp measurable_smpq)))

/-- **Facts on the fibre of a good first line.** -/
theorem fibre_facts (hk : ordinary k) {m : Curve} (hm : Line m) (hg : m ∈ Gd s) {x₀ : ℝ}
    (hx : (pk s m).chart (realPt x₀) = realPt e) (hr : (wdOf k (hin k s w m) x₀).ready)
    (hc : Cls k s (wdOf k (hin k s w m) x₀)) :
    ∀ᵐ h ∂(iw k s w e m).field k, smp k (iw k s w e m, h) =
        rdr k (iw k s w e m) (graphPath k (iw k s w e m) h) ∧
      two k s w e (m, h) = (m, (graphPath k (iw k s w e m) h).map (pkc s e m)) ∧
      (iw k s w e m, smp k (iw k s w e m, h)) ∈ Tg s := by
  have hw := iw_eq hk.1 hm hg hx (w := w)
  set v := iw k s w e m with hv
  rw [← hw] at hr hc
  have hE := pkc_emb hm hg hx
  have h1 := N8_1Fin.sampler_paired N42_1Fin.sampler hk hr
  have h2 : ∀ᵐ c ∂chordal k v, (rdr k v c).path = c ∧ Facts v (rdr k v c) ∧ Fit s v (rdr k v c) ∧
      rdr k v c ∈ Reg := by
    have h3 := (N8_1Fin.ae_reg hk hr).and (N8_1Fin.aeFit hk s v hr hc.2)
    rw [← (N8_1Fin.rdr_spec hk hr).2.1] at h3
    filter_upwards [(N8_1Fin.rdr_spec hk hr).2.2.1, ae_of_ae_map (N8_1Fin.rdr_spec hk hr).1.aemeasurable h3]
      with c h4 h5 using ⟨h4.1, h4.2, h5.2, h5.1⟩
  have h2' := h2
  rw [← chordal_map hk.1 hr.1] at h2'
  rw [← graph_pair hk.1 hr.1] at h1
  have hgm := meas_graph hk.1 hr.1
  filter_upwards [ae_of_ae_map (hgm.prodMk measurable_id).aemeasurable h1,
    ae_of_ae_map hgm.aemeasurable h2', ae_line hk hr] with h h3 h4 h5
  obtain ⟨p1, p2, p3, p4⟩ := h4
  have h6 : smp k (v, h) = rdr k v (graphPath k v h) := (ite_eq_left hr).trans h3
  have h7 : two k s w e (m, h) = (m, (graphPath k v h).map (pkc s e m)) := by
    unfold two
    refine Prod.ext rfl ?_
    show imgB (bk (pkc s e m), pth (smp k (v, h))) = _
    rw [h6, pth_eq p4, p1, imgB_bk hE.cont h5.sub]
  refine ⟨h6, h7, ?_⟩
  rw [h6]
  exact ⟨⟨p4, p3⟩, p2.simple.1⟩

/-- The first half of a pair law. -/
def FstLaw (k : ℝ) (s : Side) (w : Word) (e : ℝ) (J : Measure (Curve × Curve)) : Prop :=
  ∃ J₁ : Curve → Measure Curve,
    (∀ Ψ : Curve × Curve → ℝ≥0∞, AEMeasurable Ψ J →
      ∫⁻ z, Ψ z ∂J = ∫⁻ c, ∫⁻ Y, Ψ (c, Y) ∂J₁ c ∂chordal k w) ∧
    ∀ᵐ c ∂chordal k w, (c ∉ Gd s → J₁ c = 0) ∧ (c ∈ Gd s → ∃ x₀, 0 ≤ s.sign * x₀ ∧
      (pk s c).chart (realPt x₀) = realPt e ∧
      J₁ c = (chordal k (wdOf k (hin k s w c) x₀)).map fun A => A.map ((pk s c).chart ∘ aff 1 x₀))

theorem prob_chordal (hk : ordinary k) (hw : w.ready) : IsProbabilityMeasure (chordal k w) := by
  have h := N4_5K.isProb_paired hk hw
  rw [← N15_6.paired_fst hk.1 hw.1]
  exact (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 h

/-- **The law of the two lines is the image of the law of the first and of the field in its pocket.** -/
theorem joint_eq (hk : ordinary k) (hw : w.ready) (hI : InOk k s w e) {J : Measure (Curve × Curve)}
    (hJ : FstLaw k s w e J) : J = (Tht k s w e).map (two k s w e) := by
  have hp := prob_chordal hk hw
  obtain ⟨J₁, h1, h2⟩ := hJ
  ext B hB
  have hG := measurableSet_gd s
  have h3 : J B = ∫⁻ c, J₁ c (Prod.mk c ⁻¹' B) ∂chordal k w := by
    rw [← lintegral_indicator_one hB, h1 _ (measurable_one.indicator hB).aemeasurable]
    refine lintegral_congr fun c => ?_
    rw [← lintegral_indicator_one (measurable_prodMk_left hB)]
    rfl
  rw [h3, Measure.map_apply measurable_two hB, Tht, Measure.compProd_apply (measurable_two hB),
    ← lintegral_indicator hG]
  refine lintegral_congr_ae ?_
  filter_upwards [h2, hI, ae_line' hk hw] with c h4 h5 hL
  by_cases hc : c ∈ Gd s
  swap
  · rw [h4.1 hc, indicator_of_notMem hc]; rfl
  obtain ⟨x₀, -, hx, h6⟩ := h4.2 hc
  obtain ⟨x₁, hx', hr, hC⟩ := h5 hc
  obtain rfl : x₀ = x₁ := (lp0_eq hL hc hx).symm.trans (lp0_eq hL hc hx')
  have hiw := iw_eq hk.1 hL hc hx (w := w)
  have hf := fibre_facts hk hL hc hx hr hC
  have hE := pkc_emb hL hc hx
  rw [indicator_of_mem hc, h6, Kernel.comap_apply, ← hiw]
  rw [← hiw] at hr
  set v := iw k s w e c
  have hgm := meas_graph hk.1 hr.1
  have hLv := ae_line' hk hr
  have hcl : IsCompact (closure half) := isClosed_closure.isCompact
  have h7 : (chordal k v).map (fun A => A.map ((pk s c).chart ∘ aff 1 x₀)) =
      (chordal k v).map fun A => A.map (pkc s e c) :=
    Measure.map_congr (by
      filter_upwards [hLv] with A hA using (N17_2Chart.map_congr hA.sub (pkc_eq hL hc hx)).symm)
  have h8 : AEMeasurable (fun A : Curve => A.map (pkc s e c)) (chordal k v) :=
    N17_2Chart.aemeasurable_map hcl hE.cont (by filter_upwards [hLv] with A hA using hA.sub)
  rw [h7, Measure.map_apply_of_aemeasurable h8 (measurable_prodMk_left hB), WK_eq hk hr.1]
  rw [← chordal_map hk.1 hr.1] at h8 ⊢
  have h9 := h8.nullMeasurable (show MeasurableSet (Prod.mk c ⁻¹' B) from measurable_prodMk_left hB)
  rw [Measure.map_apply₀ hgm.aemeasurable h9]
  refine measure_congr ?_
  filter_upwards [hf] with h hh
  refine propext ?_
  show (c, (graphPath k v h).map (pkc s e c)) ∈ B ↔ two k s w e (c, h) ∈ B
  rw [hh.2.1]

/-- The mean of a function of the first line and of the stage, as a function of the two lines. -/
def psi (k : ℝ) (s : Side) (w : Word) (e : ℝ) (φ : Curve × Stage → ℝ≥0∞) (z : Curve × Curve) : ℝ≥0∞ :=
  φ (z.1, stg s (iw k s w e z.1) (lift s e z.1 z.2))

/-- The function does not see how a stage is chosen. -/
def Sees' (k : ℝ) (s : Side) (w : Word) (e : ℝ) (φ : Curve × Stage → ℝ≥0∞) : Prop :=
  ∀ (c : Curve) (a b : Stage), (iw k s w e c, a) ∈ Tg s → (iw k s w e c, b) ∈ Tg s → a.path = b.path →
    φ (c, a) = φ (c, b)

theorem psi_eq {φ : Curve × Stage → ℝ≥0∞} (hs : Sees' k s w e φ) {m : Curve} {a : Stage}
    (hE : Emb (pkc s e m)) (ha : (iw k s w e m, a) ∈ Tg s) :
    psi k s w e φ (m, a.path.map (pkc s e m)) = φ (m, a) := by
  show φ (m, stg s (iw k s w e m) (lift s e m (a.path.map (pkc s e m)))) = _
  rw [lift_map hE (tg_line ha)]
  obtain ⟨h1, h2⟩ := stg_spec ha
  exact hs m _ _ h1 ha h2

/-- **Means over the stage in the pocket are means over the two lines.** -/
theorem inner_swap (hk : ordinary k) (hw : w.ready) (hI : InOk k s w e) {J : Measure (Curve × Curve)}
    (hJ : FstLaw k s w e J) {φ : Curve × Stage → ℝ≥0∞} (hφ : Measurable φ)
    (hs : Sees' k s w e φ) : AEMeasurable (psi k s w e φ) J ∧ (∀ᵐ z ∂J, PGood k s w e z) ∧
      ∫⁻ c in Gd s, ∫⁻ h, φ (c, smp k (iw k s w e c, h)) ∂WK k (iw k s w e c) ∂chordal k w =
        ∫⁻ z, psi k s w e φ z ∂J := by
  have hp := prob_chordal hk hw
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have hfin : IsFiniteMeasure (Tht k s w e) := by unfold Tht; infer_instance
  have hφ' : Measurable fun p : Curve × HField => φ (p.1, smp k (iw k s w e p.1, p.2)) :=
    hφ.comp (measurable_fst.prodMk measurable_smpq)
  have hae : ∀ᵐ p ∂Tht k s w e, PGood k s w e (two k s w e p) ∧
      φ (p.1, smp k (iw k s w e p.1, p.2)) = psi k s w e φ (two k s w e p) := by
    have hN : MeasurableSet {p : Curve × HField | (iw k s w e p.1, smp k (iw k s w e p.1, p.2)) ∈ Tg s} :=
      (((measurable_iw e).comp measurable_fst).prodMk measurable_smpq) (measurableSet_tg s)
    have hc : ∀ᵐ c ∂(chordal k w).restrict (Gd s), Line c ∧ c ∈ Gd s ∧ ∃ x₀,
        (pk s c).chart (realPt x₀) = realPt e ∧ (wdOf k (hin k s w c) x₀).ready ∧
          Cls k s (wdOf k (hin k s w c) x₀) := by
      rw [ae_restrict_iff' (measurableSet_gd s)]
      filter_upwards [hI, ae_line' hk hw] with c h1 h2 h3 using ⟨h2, h3, h1 h3⟩
    have h1 : ∀ᵐ p ∂Tht k s w e, (iw k s w e p.1, smp k (iw k s w e p.1, p.2)) ∈ Tg s := by
      unfold Tht
      rw [Measure.ae_compProd_iff hN]
      filter_upwards [hc] with c ⟨h2, h3, x₀, h4, h5, h6⟩
      rw [Kernel.comap_apply, WK_eq hk (by rw [iw_eq hk.1 h2 h3 h4]; exact h5.1)]
      exact (fibre_facts hk h2 h3 h4 h5 h6).mono fun h hh => hh.2.2
    have h2 : ∀ᵐ p ∂Tht k s w e, Line p.1 ∧ p.1 ∈ Gd s ∧ ∃ x₀,
        (pk s p.1).chart (realPt x₀) = realPt e ∧ (wdOf k (hin k s w p.1) x₀).ready ∧
          Cls k s (wdOf k (hin k s w p.1) x₀) := by
      have hf : (Tht k s w e).map Prod.fst = (chordal k w).restrict (Gd s) := Measure.fst_compProd _ _
      rw [← hf] at hc
      exact ae_of_ae_map measurable_fst.aemeasurable hc
    filter_upwards [h1, h2] with p h1 ⟨h2, h3, x₀, h4, h5, h6⟩
    have hw' := iw_eq hk.1 h2 h3 h4 (w := w)
    have hE := pkc_emb h2 h3 h4
    have h7 : two k s w e p = (p.1, (smp k (iw k s w e p.1, p.2)).path.map (pkc s e p.1)) := by
      unfold two
      rw [pth_eq h1.1.1, imgB_bk hE.cont (tg_line h1).sub]
    rw [h7]
    exact ⟨⟨h2, h3, x₀, _, h4, hw', by rw [hw']; exact h5, by rw [hw']; exact h6, h1, rfl⟩, (psi_eq hs hE h1).symm⟩
  rw [joint_eq hk hw hI hJ]
  have h1 := AeFactor.aemeasurable_of_factor (P := Tht k s w e) measurable_two hφ' (hae.mono fun p h => h.2)
  refine ⟨h1, AeFactor.ae_map_of_ae measurable_two (hae.mono fun p h => h.1), ?_⟩
  rw [lintegral_map' h1 measurable_two.aemeasurable, ← lintegral_congr_ae (hae.mono fun p h => h.2)]
  unfold Tht
  rw [Measure.lintegral_compProd hφ']
  rfl

end IGBlueprint.Lib.N7_4Fin
