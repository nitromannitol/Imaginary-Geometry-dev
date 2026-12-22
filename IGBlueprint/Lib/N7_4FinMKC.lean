import IGBlueprint.Lib.N7_4FinMKB

/-!
# Node 7.4: the mean after both cuts is a measurable function of the two pieces

`exists_K`: the mean `GA` after the two cuts, which is a function `K₀` of the two pieces, agrees with a
measurable function `K` of the pieces off a measurable set that the pieces almost surely avoid.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N7_4FinMK

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N7_4Fin
open IGBlueprint.Lib.N7_3Fin (smp measurable_smp WK WK_eq)
open IGBlueprint.Lib.N8_3Fin (farSet)
open IGBlueprint.Lib.N37_3Kl (ae_map_continuous_stage)
open InteractingSLE.Sec2.Assembly

/-! ### Between fields and stages -/

/-- A function of a random continuous stage is almost everywhere measurable for its law when it is
measurable in the randomness. -/
theorem aemeas_stage {P : Measure HField} [IsFiniteMeasure P] {Z : HField → Stage} (hZ : Measurable Z)
    (hc : ∀ᵐ h ∂P, N37_3Kl.AllCont (Z h)) {f : Stage → ℝ≥0∞} (hf : AEMeasurable (f ∘ Z) P) :
    AEMeasurable f (P.map Z) := by
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have : StandardBorelSpace N2_3.StageCode := N2_3.standardBorelSpace_stageCode
  have : StandardBorelSpace (ℕ → ℂ) := StandardBorelSpace.pi_countable
  have : StandardBorelSpace (ℕ → ℕ → ℂ) := StandardBorelSpace.pi_countable
  have : StandardBorelSpace (N2_3.StageCode × (ℕ → ℕ → ℂ)) := StandardBorelSpace.prod
  let c : Stage → N2_3.StageCode × (ℕ → ℕ → ℂ) := fun a => (N2_3.code a, fun n j => a.η (dyad n j))
  have hcm : Measurable c := N2_3.measurable_code.prodMk (measurable_pi_iff.2 fun n =>
    measurable_pi_iff.2 fun j => PathMeasurable.measurable_eta_at _)
  have hci : ∀ {a b : Stage}, N37_3Kl.AllCont a → N37_3Kl.AllCont b → c a = c b → a = b :=
    fun {a b} ha hb e => by
      have h : N2_3.code a = N2_3.code b := congrArg Prod.fst e
      refine N2_3.stage_ext ?_ (N37_3Stage.eq_of_dyad_complex ha.2 hb.2 ?_)
      · rw [← N2_3.decodeDrive_code ha.1, ← N2_3.decodeDrive_code hb.1, h]
      · intro n j
        exact congrArg (fun p => p.2 n j) e
  let ψ : N2_3.StageCode × (ℕ → ℕ → ℂ) → ℝ≥0∞ := fun x =>
    if h : ∃ a, N37_3Kl.AllCont a ∧ c a = x then f h.choose else 0
  have hψ : ∀ {a : Stage}, N37_3Kl.AllCont a → ψ (c a) = f a := fun {a} ha => by
    have h : ∃ b, N37_3Kl.AllCont b ∧ c b = c a := ⟨a, ha, rfl⟩
    show dite _ _ _ = _
    rw [dite_eq_left h, hci h.choose_spec.1 ha h.choose_spec.2]
  have h1 : AEMeasurable ψ (P.map (c ∘ Z)) := by
    refine AeFactor.aemeasurable_of_factor (hcm.comp hZ) hf.measurable_mk ?_
    filter_upwards [hf.ae_eq_mk, hc] with h h2 h3
    rw [← h2]; exact (hψ h3).symm
  rw [← Measure.map_map hcm hZ] at h1
  refine (h1.comp_measurable hcm).congr ?_
  have h2 : ∀ᵐ a ∂P.map Z, N37_3Kl.AllCont a := ae_map_continuous_stage hZ.aemeasurable hc hc
  filter_upwards [h2] with a ha using hψ ha

variable {k : ℝ} {s : Side} {w : Word} {R : ℝ}

theorem measurable_smpv (v : Word) : Measurable fun h => smp k (v, h) :=
  (measurable_smp k).comp measurable_prodMk_left

theorem law_smp (hk : ordinary k) {v : Word} (hr : v.ready) :
    (WK k v).map (fun h => smp k (v, h)) = stageLaw k v := by
  have hm : Measurable fun h : HField => (smp k (v, h), h) := (measurable_smpv v).prodMk measurable_id
  rw [WK_eq hk hr.1, ← N15_6.coupled_fst hk.1 hr.1, ← N7_3Fin.smp_law hk hr, Measure.map_map measurable_fst hm]
  rfl

theorem ae_down (hk : ordinary k) {v : Word} (hr : v.ready) {p : Stage → Prop} (h : ∀ᵐ a ∂stageLaw k v, p a) :
    ∀ᵐ g ∂WK k v, p (smp k (v, g)) := by
  rw [← law_smp hk hr] at h
  exact ae_of_ae_map (measurable_smpv v).aemeasurable h

theorem allc (hk : ordinary k) {v : Word} (hr : v.ready) : ∀ᵐ g ∂WK k v, N37_3Kl.AllCont (smp k (v, g)) := by
  filter_upwards [ae_down hk hr (ae_regular hk hr)] with g h
  exact ⟨⟨h.2.fr.1, h.2.fr.2.1⟩, N2_5.continuous_eta_of_generated h.2.gen⟩

theorem ae_up (hk : ordinary k) {v : Word} (hr : v.ready) {p : Stage → Prop}
    (h : ∀ᵐ g ∂WK k v, p (smp k (v, g))) : ∀ᵐ a ∂stageLaw k v, p a := by
  rw [← law_smp hk hr]
  exact ae_map_continuous_stage (measurable_smpv v).aemeasurable (allc hk hr) h

/-- Almost every stage of a ready word is regular with a positive lifetime. -/
theorem ae_regpos (hk : ordinary k) {v : Word} (hr : v.ready) :
    ∀ᵐ a ∂stageLaw k v, N42_1Fin.Reg v a ∧ 0 < a.life := by
  filter_upwards [ae_regular hk hr, N6_2Assembly.ae_life_pos hk hr] with a h1 h2 using ⟨h1.2, h2⟩

theorem facts_of {v : Word} {a : Stage} (h : N42_1Fin.Reg v a) : N7_3Fin.Facts v a :=
  ⟨h.fr, h.gen, N2_8Transfer.simpleStage_of_mem (N2_8Transfer.mem_G8 h.fr h.gen h.zero h.inj), h.zero, h.tr⟩

/-! ### The two lines on a standard space -/

/-- The law of the two fields. -/
def QQ (k : ℝ) (w : Word) (V : HField → Word) (hV : Measurable V) : Measure (HField × HField) :=
  WK k w ⊗ₘ (WK k).comap V hV

instance (k : ℝ) (w : Word) (V : HField → Word) (hV : Measurable V) : IsProbabilityMeasure (QQ k w V hV) := by
  unfold QQ; infer_instance

theorem ae_fst {V : HField → Word} {hV : Measurable V} {p : HField → Prop} (h : ∀ᵐ g ∂WK k w, p g) :
    ∀ᵐ ω ∂QQ k w V hV, p ω.1 := by
  have hf : (QQ k w V hV).map Prod.fst = WK k w := Measure.fst_compProd _ _
  rw [← hf] at h
  exact ae_of_ae_map measurable_fst.aemeasurable h

/-- What holds for almost every pair of stages holds for almost every pair of fields. -/
theorem nest_down (hk : ordinary k) (hw : w.ready) {V : HField → Word} {hV : Measurable V} {O : Stage → Word}
    (hO : ∀ᵐ g ∂WK k w, V g = O (smp k (w, g))) (hr : ∀ᵐ a ∂stageLaw k w, (O a).ready)
    {p : Stage → Stage → Prop} (h : ∀ᵐ a ∂stageLaw k w, ∀ᵐ b ∂stageLaw k (O a), p a b) :
    ∀ᵐ g ∂WK k w, ∀ᵐ g' ∂(WK k).comap V hV g, p (smp k (w, g)) (smp k (V g, g')) := by
  filter_upwards [hO, ae_down hk hw hr, ae_down hk hw h] with g h1 h2 h3
  rw [Kernel.comap_apply, h1]
  exact ae_down hk h2 h3

/-- **The pair of stages read from the pair of fields.** -/
theorem exists_two (hk : ordinary k) (hw : w.ready)
    (h1 : ∀ᵐ a ∂stageLaw k w, Ok₁ s w R a)
    (h3 : ∀ᵐ a ∂stageLaw k w, 0 < s.sign * eA s R a ∧ St k s (wA k w R a) (eA s R a)) :
    ∃ (V : HField → Word) (hV : Measurable V),
      (∀ᵐ g ∂WK k w, V g = oword k s (wA k w R (smp k (w, g))) (eA s R (smp k (w, g)))) ∧
      Two (QQ k w V hV) k s w R (fun ω => smp k (w, ω.1)) (fun ω => smp k (V ω.1, ω.2)) ∧
      ∀ᵐ ω ∂QQ k w V hV, (V ω.1).ordered := by
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have hone : One (WK k w) w R (fun g => smp k (w, g)) :=
    ⟨⟨(measurable_smpv w).aemeasurable, ae_down hk hw (ae_regpos hk hw)⟩,
      (ae_down hk hw h1).mono fun g h => ⟨h.1.pos, h.1.lt⟩⟩
  have m := hone.mow (s := s) hk.1
  refine ⟨m.mk _, m.measurable_mk, m.ae_eq_mk.symm, ?_⟩
  set V := m.mk _ with hVdef
  have hV : Measurable V := m.measurable_mk
  have hO : ∀ᵐ g ∂WK k w, V g = oword k s (wA k w R (smp k (w, g))) (eA s R (smp k (w, g))) := m.ae_eq_mk.symm
  have hY : Measurable fun ω : HField × HField => smp k (V ω.1, ω.2) :=
    (measurable_smp k).comp ((hV.comp measurable_fst).prodMk measurable_snd)
  have hj : ∀ᵐ ω ∂QQ k w V hV, (V ω.1).ordered ∧ N42_1Fin.Reg (V ω.1) (smp k (V ω.1, ω.2)) ∧
      0 < (smp k (V ω.1, ω.2)).life := by
    refine joint_ae (nullMeas_reg _ (hV.comp measurable_fst) hY) ?_
    filter_upwards [hO, ae_down hk hw h3] with g h4 h5
    have h6 : (V g).ready := by rw [h4]; exact h5.2.out
    rw [Kernel.comap_apply]
    exact (ae_down hk h6 (ae_regpos hk h6)).mono fun g' h7 => ⟨h6.1, h7⟩
  refine ⟨⟨⟨⟨((measurable_smpv w).comp measurable_fst).aemeasurable, ae_fst hone.fam.reg⟩, ae_fst hone.time⟩,
    ⟨hY.aemeasurable, ?_⟩⟩, hj.mono fun ω h => h.1⟩
  filter_upwards [hj, ae_fst (hV := hV) hO] with ω h4 h5
  rw [← h5]; exact h4.2

/-- **Means over the second line are measurable in the first one.** -/
theorem mean_meas (hk : ordinary k) (hw : w.ready) {V : HField → Word} {hV : Measurable V} {O : Stage → Word}
    (hO : ∀ᵐ g ∂WK k w, V g = O (smp k (w, g))) (hr : ∀ᵐ a ∂stageLaw k w, (O a).ready)
    {G : Stage → Stage → ℝ≥0∞}
    (hG : AEMeasurable (fun ω : HField × HField => G (smp k (w, ω.1)) (smp k (V ω.1, ω.2))) (QQ k w V hV)) :
    AEMeasurable (fun a => ∫⁻ b, G a b ∂stageLaw k (O a)) (stageLaw k w) := by
  rw [← law_smp hk hw]
  refine aemeas_stage (measurable_smpv w) (allc hk hw) ?_
  refine ⟨fun g => ∫⁻ g', hG.mk _ (g, g') ∂(WK k).comap V hV g, hG.measurable_mk.lintegral_kernel_prod_right', ?_⟩
  have h1 := Measure.ae_ae_of_ae_compProd (μ := WK k w) (κ := (WK k).comap V hV) hG.ae_eq_mk
  filter_upwards [h1, hO, ae_down hk hw hr] with g h2 h3 h4
  rw [Kernel.comap_apply, h3] at h2 ⊢
  have h5 : AEMeasurable (fun b => G (smp k (w, g)) b) ((WK k (O (smp k (w, g)))).map
      fun h => smp k (O (smp k (w, g)), h)) :=
    aemeas_stage (measurable_smpv _) (allc hk h4) ⟨fun g' => hG.mk _ (g, g'),
      hG.measurable_mk.comp measurable_prodMk_left, h2⟩
  show ∫⁻ b, G (smp k (w, g)) b ∂stageLaw k (O (smp k (w, g))) = _
  rw [← law_smp hk h4, lintegral_map' h5 (measurable_smpv _).aemeasurable]
  exact lintegral_congr_ae h2

/-- The first stage of a pair of fields. -/
def sA (k : ℝ) (w : Word) (ω : HField × HField) : Stage := smp k (w, ω.1)

/-- The second stage of a pair of fields. -/
def sB (k : ℝ) (V : HField → Word) (ω : HField × HField) : Stage := smp k (V ω.1, ω.2)

/-- The exit of the second line, on the pairs of fields. -/
theorem ok_cut {V : HField → Word} {hV : Measurable V}
    (hT : Two (QQ k w V hV) k s w R (sA k w) (sB k V))
    (n2 : ∀ᵐ g ∂WK k w, ∀ᵐ g' ∂(WK k).comap V hV g, Ok₂ k s w R (sA k w (g, g')) (sB k V (g, g'))) :
    Two.Cut (QQ k w V hV) s R (sA k w) (sB k V) := by
  have a1 := nullMeasurableSet_lt (aemeasurable_const (b := (0 : ℝ≥0))) hT.mTA
  have a2 := nullMeasurableSet_lt hT.mTA.coe_nnreal_ennreal
    (PathMeasurable.measurable_life.comp_aemeasurable hT.fam.meas)
  exact joint_ae (a1.inter a2) (n2.mono fun _ h5 => h5.mono fun _ h6 => ⟨h6.1.pos, h6.1.lt⟩)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel in
theorem ok_off {V : HField → Word} {hV : Measurable V}
    (hT : Two (QQ k w V hV) k s w R (sA k w) (sB k V))
    (n2 : ∀ᵐ g ∂WK k w, ∀ᵐ g' ∂(WK k).comap V hV g, Ok₂ k s w R (sA k w (g, g')) (sB k V (g, g'))) :
    ∀ᵐ ω ∂QQ k w V hV, Disjoint ((sB k V ω).segment (TA s R (sA k w ω) (sB k V ω))).trace s.opp.physicalRay ∧
      ((sB k V ω).segment (TA s R (sA k w ω) (sB k V ω))).finish ∈ half := by
  refine joint_ae (p := fun ω => Disjoint ((sB k V ω).segment
    (TA s R (sA k w ω) (sB k V ω))).trace s.opp.physicalRay ∧
      ((sB k V ω).segment (TA s R (sA k w ω) (sB k V ω))).finish ∈ half) ?_
    (n2.mono fun _ h5 => h5.mono fun _ h6 => ⟨h6.1.off, h6.2⟩)
  exact hT.msT.nullMeasurable ((N7_2Fin.measurableSet_av s.opp).inter
    (N1_1.measurable_finish N1_1.isOpen_half.measurableSet))

/-- The words after both cuts are ready. -/
def Rd (k : ℝ) (s : Side) (w : Word) (R : ℝ) (a b : Stage) : Prop :=
  (yW k s (wA k w R a) (eA s R a) b (TA s R a b)).ready ∧
    (oword k s (yW k s (wA k w R a) (eA s R a) b (TA s R a b)) (yE s (eA s R a) b (TA s R a b))).ready

theorem ok_rdy (hk : ordinary k) {V : HField → Word} {hV : Measurable V}
    (hT : Two (QQ k w V hV) k s w R (sA k w) (sB k V))
    (n4 : ∀ᵐ g ∂WK k w, ∀ᵐ g' ∂(WK k).comap V hV g, Rd k s w R (sA k w (g, g')) (sB k V (g, g'))) :
    ∀ᵐ ω ∂QQ k w V hV, Rd k s w R (sA k w ω) (sB k V ω) := by
  obtain ⟨g, hg, hgo⟩ := exists_ow hk.1 s
  have h1 := (hg.comp_aemeasurable ((hT.myW hk.1).prodMk hT.myE)).congr (Eventually.of_forall fun ω => hgo _ _)
  exact joint_ae (NullMeasurableSet.inter ((hT.myW hk.1).nullMeasurable N7_3Fin.measurableSet_rdy)
    (h1.nullMeasurable N7_3Fin.measurableSet_rdy)) n4

/-- **The two cut lines on the pairs of fields.** -/
theorem exists_good (hk : ordinary k) (hw : w.ready) (h1 : ∀ᵐ a ∂stageLaw k w, Ok₁ s w R a)
    (h2 : ∀ᵐ a ∂stageLaw k w, ∀ᵐ b ∂stageLaw k (oword k s (wA k w R a) (eA s R a)), Ok₂ k s w R a b)
    (h3 : ∀ᵐ a ∂stageLaw k w, 0 < s.sign * eA s R a ∧ St k s (wA k w R a) (eA s R a))
    (h4 : ∀ᵐ a ∂stageLaw k w, ∀ᵐ b ∂stageLaw k (oword k s (wA k w R a) (eA s R a)), Rd k s w R a b)
    {Ψ : Curve × Curve → ℝ≥0∞} (hΨ : Measurable Ψ) : ∃ (V : HField → Word) (hV : Measurable V),
      (∀ᵐ g ∂WK k w, V g = oword k s (wA k w R (smp k (w, g))) (eA s R (smp k (w, g)))) ∧
      AEMeasurable (fun ω => (sgA R (sA k w ω), alA s R (sA k w ω) (sB k V ω))) (QQ k w V hV) ∧
      AEMeasurable (fun ω => GA k s w R Ψ (sA k w ω) (sB k V ω)) (QQ k w V hV) ∧
      ∀ᵐ ω ∂QQ k w V hV, Ok₁ s w R (sA k w ω) ∧ Ok₂ k s w R (sA k w ω) (sB k V ω) := by
  obtain ⟨V, hV, hO, hT, ho⟩ := exists_two hk hw h1 h3
  have hT' : Two (QQ k w V hV) k s w R (sA k w) (sB k V) := hT
  have hr : ∀ᵐ a ∂stageLaw k w, (oword k s (wA k w R a) (eA s R a)).ready := h3.mono fun a h => h.2.out
  have n2 := nest_down (hV := hV) (O := fun a => oword k s (wA k w R a) (eA s R a)) (p := Ok₂ k s w R)
    hk hw hO hr h2
  have n4 := nest_down (hV := hV) (O := fun a => oword k s (wA k w R a) (eA s R a)) (p := Rd k s w R)
    hk hw hO hr h4
  have hc := ok_cut hT' n2
  have hs := ok_off hT' n2
  have hrr := ok_rdy hk hT' n4
  refine ⟨V, hV, hO, hT'.one.msg.prodMk (hT'.mal hc), hT'.mGA hk hc hrr hΨ, ?_⟩
  filter_upwards [hT'.fam.reg, ho, hc, hs, ae_fst (hV := hV) hO, ae_fst (hV := hV) (ae_down hk hw h1)]
    with ω h5 h6 h7 h8 h9 h10
  refine ⟨h10, ⟨facts_of h5.1, pre_of_reg h5.1, ?_, h7.1, h7.2, h8.1⟩, h8.2⟩
  have h11 : V ω.1 = oword k s (wA k w R (sA k w ω)) (eA s R (sA k w ω)) := h9
  rw [← h11]; exact h6

end IGBlueprint.Lib.N7_4FinMK

namespace IGBlueprint.Lib.N7_4Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N7_4FinMK
open IGBlueprint.Lib.N7_3Fin (smp WK)

variable {k : ℝ} {s : Side} {w : Word}

set_option linter.unusedVariables false in
/-- **The mean after both cuts is a measurable function of the two pieces.** -/
theorem exists_K (hk : ordinary k) (h41 : N5_2Fin.Local41 k) (h : St k s w 0) {R : ℝ} (hR : 0 < R)
    (h1 : ∀ᵐ a ∂stageLaw k w, Ok₁ s w R a)
    (h2 : ∀ᵐ a ∂stageLaw k w, ∀ᵐ b ∂stageLaw k (oword k s (wA k w R a) (eA s R a)), Ok₂ k s w R a b)
    (h3 : ∀ᵐ a ∂stageLaw k w, 0 < s.sign * eA s R a ∧ St k s (wA k w R a) (eA s R a))
    (h4 : ∀ᵐ a ∂stageLaw k w, ∀ᵐ b ∂stageLaw k (oword k s (wA k w R a) (eA s R a)),
      0 < s.sign * yE s (eA s R a) b (TA s R a b) ∧
        St k s (yW k s (wA k w R a) (eA s R a) b (TA s R a b)) (yE s (eA s R a) b (TA s R a b)))
    {Ψ : Curve × Curve → ℝ≥0∞} (hΨ : Measurable Ψ) (hΨ1 : ∀ z, Ψ z ≤ 1) {K₀ : Curve × Curve → ℝ≥0∞}
    (hK : ∀ a b, Ok₁ s w R a → Ok₂ k s w R a b → GA k s w R Ψ a b = K₀ (sgA R a, alA s R a b)) :
    ∃ (K : Curve × Curve → ℝ≥0∞) (N : Set (Curve × Curve)), Measurable K ∧ MeasurableSet N ∧
      (∀ z ∉ N, K z = K₀ z) ∧
      (∀ᵐ a ∂stageLaw k w, ∀ᵐ b ∂stageLaw k (oword k s (wA k w R a) (eA s R a)),
        (sgA R a, alA s R a b) ∉ N) ∧
      AEMeasurable (fun a => ∫⁻ b, K (sgA R a, alA s R a b) ∂stageLaw k (oword k s (wA k w R a) (eA s R a)))
        (stageLaw k w) := by
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have hr : ∀ᵐ a ∂stageLaw k w, (oword k s (wA k w R a) (eA s R a)).ready := h3.mono fun a h => h.2.out
  obtain ⟨V, hV, hO, hp, hG, hok⟩ := exists_good hk h.rdy h1 h2 h3
    (h4.mono fun a h5 => h5.mono fun b h6 => ⟨h6.2.rdy, h6.2.out⟩) hΨ
  have he : ∀ᵐ ω ∂QQ k w V hV, hG.mk _ ω = K₀ (hp.mk _ ω) := by
    filter_upwards [hG.ae_eq_mk, hp.ae_eq_mk, hok] with ω e1 e2 h5
    rw [← e1, ← e2]
    exact hK _ _ h5.1 h5.2
  obtain ⟨K, hKm, hKe, -⟩ := AeFactor.ae_factor hp.measurable_mk hG.measurable_mk he
  refine ⟨K, toMeasurable ((QQ k w V hV).map (hp.mk _)) {x | ¬ K₀ x = K x}, hKm, measurableSet_toMeasurable _ _,
    fun z hz => ?_, ?_, mean_meas (O := fun a => oword k s (wA k w R a) (eA s R a))
      (G := fun a b => K (sgA R a, alA s R a b)) hk h.rdy hO hr
      (hKm.comp_aemeasurable hp)⟩
  · by_contra hn
    exact hz (subset_toMeasurable _ _ fun e => hn e.symm)
  · set N := toMeasurable ((QQ k w V hV).map (hp.mk _)) {x | ¬ K₀ x = K x} with hN
    have h5 : ∀ᵐ x ∂(QQ k w V hV).map (hp.mk _), x ∉ N := by
      rw [← measure_eq_zero_iff_ae_notMem, hN, measure_toMeasurable]
      exact ae_iff.1 hKe
    have h6 : ∀ᵐ ω ∂QQ k w V hV, (sgA R (sA k w ω), alA s R (sA k w ω) (sB k V ω)) ∉ N := by
      filter_upwards [hp.ae_eq_mk, ae_of_ae_map hp.measurable_mk.aemeasurable h5] with ω e1 e2
      rw [e1]; exact e2
    refine ae_up (p := fun a => ∀ᵐ b ∂stageLaw k (oword k s (wA k w R a) (eA s R a)), (sgA R a, alA s R a b) ∉ N)
      hk h.rdy ?_
    filter_upwards [Measure.ae_ae_of_ae_compProd h6, hO, ae_down hk h.rdy hr] with g h7 h8 h9
    rw [Kernel.comap_apply] at h7
    unfold sA sB at h7
    dsimp only at h7
    rw [h8] at h7
    exact ae_up hk h9 h7

end IGBlueprint.Lib.N7_4Fin
