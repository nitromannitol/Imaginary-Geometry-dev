import IGBlueprint.Lib.N63_6FinPre
import IGBlueprint.Lib.PlaneFieldChart

/-!
# Node 63.6: one full property of a sample, for almost all charts

`Rdg k z A Q`: for almost all charts, all codes of the field `A` in the chart are beginnings of `Q`. `ae_rdg`: almost every sample
has this property (Fubini, with measurable versions of the inverse chart, of the field in the chart and of the image of a code).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N63_6Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N43_1Fin (codeO Conf imW Pair ratW ratW_basis RatIx Reads version_of pullW Trk)
open IGBlueprint.Lib.N43_2Fin
open IGBlueprint.Lib.N62_4ChartLaw IGBlueprint.Lib.N62_4

variable {k θ c : ℝ} {b : Steps} {z : ℂ}

/-- The windows which fit in the chart of `u`. -/
def Fit (u : ℂ) (i : RatIx (points hWin)) : Prop :=
  Complex.I ∈ points (ratW (points hWin) i).1 ∧ closure (points (ratW (points hWin) i).2) ⊆ points (dw u)

/-- All codes in the chart `o` are beginnings of `Q`. -/
def Rdo (k c : ℝ) (z : ℂ) (o : Smp) (A : HField) (Q : Curve) : Prop :=
  ∀ u, 0 < u.im → ‖u‖ < 1 → cf o u = z → ∀ i, Fit u i → Rel k c o u (ratW _ i) A Q

/-- **For almost all charts all codes are beginnings of `Q`.** -/
def Rdg (k : ℝ) (z : ℂ) (A : HField) (Q : Curve) : Prop :=
  ∀ᵐ s : ℝ, ∀ᵐ X ∂gauss, X ∈ ChartCodeGood → Rdo k 0 z (s,X) A Q

/-- The angle may be put into the field. -/
theorem cde_shift {o : Smp} {u : ℂ} {w : Window × Window} (ho : o.2 ∈ ChartCodeGood) (hu : 0 < u.im)
    (hw : points w.2 ⊆ points (dw u)) (c : ℝ) (h : HField) : cde k c o u w h = cde k 0 o u w (shift h c) := by
  have hm : ∀ v ∈ points (around w.2 Complex.I), v + Complex.I ∈ points w.2 := fun v hv => N25_1Fin.mem_around.1 hv
  have h1 : fq k o u w.2 (shift h c) = shift (fq k o u w.2 h) c := by
    have h2 := IGBlueprint.Lib.PlaneTurn.pullAdd_shift (U := hWin) (V := w.2) (f := cq o u) ((cq_hol ho).mono hw) ((cq_inj ho hu).mono hw)
      (fun v hv => cq_up ho hu (hw hv)) (g := fun v => -chi k * ca o u v) (g' := fun v => -chi k * ca o u v)
      (continuousOn_const.mul ((ca_cont ho).mono hw)) c 0 (fun v _ => (sub_zero _).symm) h
    rw [sub_zero] at h2; exact h2
  unfold cde codeO
  rw [h1]
  congr 3
  unfold moveField
  have h3 := IGBlueprint.Lib.PlaneTurn.pullAdd_shift (U := w.2) (V := around w.2 Complex.I) (f := fun v => v + Complex.I)
    (differentiableOn_id.add_const _) (fun _ _ _ _ h => add_right_cancel h) hm (g := fun _ => c) (g' := fun _ => 0)
    continuousOn_const c c (fun v _ => (sub_self c).symm) (fq k o u w.2 h)
  rw [h3, sub_self]
  exact N25_2Pin.fld_ext fun φ => by rw [N25_2Pin.shift_apply]; ring

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

/-- **The property of one chart is measurable.** -/
theorem exists_test (hk : flowing k) {Q : HField → Curve} (hQ : Measurable Q) (i : RatIx (points hWin)) :
    ∃ M : Set (Smp × HField), MeasurableSet M ∧ ∀ o h, o.2 ∈ ChartCodeGood → ((o,h) ∈ M ↔
      ∀ u, 0 < u.im → ‖u‖ < 1 → cf o u = z → Fit u i → Rel k c o u (ratW _ i) h (Q h)) := by
  obtain ⟨R, D, hR, hD, hRD, hDR⟩ := exists_inv
  set w := ratW (points hWin) i with hw
  have hP : Pair (points hWin) w := (ratW_basis (points hWin)).pair i
  let U : Smp → ℂ := fun o => R (o, z)
  have hU : Measurable U := hR.comp (measurable_id.prodMk measurable_const)
  let F : Smp → ℂ → ℂ := fun o => cq o (U o)
  let G : Smp → ℂ → ℂ := fun o y => (R (o,y) - (U o).re) / (U o).im
  have hUre : Measurable fun o => (((U o).re : ℝ) : ℂ) := Complex.measurable_ofReal.comp (Complex.measurable_re.comp hU)
  have hUim : Measurable fun o => (((U o).im : ℝ) : ℂ) := Complex.measurable_ofReal.comp (Complex.measurable_im.comp hU)
  have hG : ∀ y, Measurable fun o => G o y := fun y =>
    ((hR.comp (measurable_id.prodMk measurable_const)).sub hUre).div hUim
  have haf : Measurable fun p : Smp × ℂ => af (U p.1) p.2 :=
    (hUre.comp measurable_fst).add ((hUim.comp measurable_fst).mul measurable_snd)
  have hF : Measurable fun p : Smp × ℂ => F p.1 p.2 := measurable_cf.comp (measurable_fst.prodMk haf)
  have hB : Measurable fun p : Smp × ℂ => -chi k * ca p.1 (U p.1) p.2 :=
    (Complex.measurable_im.comp (measurable_logCode.comp ((measurable_snd.comp measurable_fst).prodMk haf))).const_mul _
  let E0 : Smp → Set ℂ := fun o => {y | (o,y) ∈ D ∧ G o y ∈ points w.2}
  have hE0 : ∀ y, MeasurableSet {o | y ∈ E0 o} := fun y =>
    (hD.preimage (measurable_id.prodMk measurable_const)).inter ((hG y) w.2.isOpen.measurableSet)
  obtain ⟨E, hE, hEe⟩ := N4_6FieldCode.exists_pullAdd_version (U := hWin) (V := w.2) (F := F) (G := G) (D := E0)
    (b := fun o v => -chi k * ca o (U o) v) hE0 hG hB
  obtain ⟨S, hS, hSe⟩ := exists_fwd hF
  let C : Smp × HField → Curve := fun p => codeO (.flow k 0 0) Complex.I c w.1 w.2 (E p)
  by_cases hI : Complex.I ∈ points w.1
  swap
  · exact ⟨univ, MeasurableSet.univ, fun o h _ => ⟨fun _ u _ _ _ h1 => absurd h1.1 hI, fun _ => mem_univ _⟩⟩
  have hC : Measurable C :=
    (N43_1Fin.measurable_codeO (N26_1Fin.flow_good k hk) (version_of frozen28_3 hk) hI hP.ins c).comp hE
  let T : Set Smp := {o | (o,z) ∈ D ∧ 0 < (U o).im ∧ closure (points w.2) ⊆ points (dw (U o))}
  have hT : MeasurableSet T := (hD.preimage (measurable_id.prodMk measurable_const)).inter
    ((measurableSet_lt measurable_const (Complex.measurable_im.comp hU)).inter (hU (fit_open hP.cpt).measurableSet))
  let N : Set (Smp × HField) := {p | (C p).trace ⊆ pt '' closure (points w.2) ∧ (C p).finish ∉ pt '' points w.1 ∧
    (S (p.1, C p)).Prefix (Q p.2)}
  have hN : MeasurableSet N := by
    refine (hC (N17_2Chart.isClosed_traceIn (hP.cpt.image OnePoint.continuous_coe).isClosed).measurableSet).inter
      (((N1_1.measurable_finish.comp hC) (OnePoint.isOpenEmbedding_coe.isOpenMap _ w.1.isOpen).measurableSet).compl.inter ?_)
    exact N64_3Fin.measurableSet_prefix.preimage ((hS.comp (measurable_fst.prodMk hC)).prodMk (hQ.comp measurable_snd))
  have key : ∀ o h, o.2 ∈ ChartCodeGood → o ∈ T → ((o,h) ∈ N ↔ Rel k c o (U o) w h (Q h)) := by
    intro o h ho ⟨t1, t2, t3⟩
    obtain ⟨v, hv, hve⟩ := hDR o z t1
    have hUv : U o = v := by show R (o,z) = v; rw [← hve]; exact (hRD o v ho hv).2
    have hO : points w.2 ⊆ points (dw (U o)) := subset_closure.trans t3
    have hGF : ∀ v ∈ points (dw (U o)), G o (F o v) = v := fun v hv => by
      show (R (o, cf o (af (U o) v)) - _) / _ = v
      rw [(hRD o _ ho (af_ball hv)).2]
      have : (((U o).im : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 t2.ne'
      unfold af; field_simp; ring
    have h1 : E (o,h) = fq k o (U o) w.2 h := by
      refine hEe o ((cq_hol ho).mono hO) ((cq_inj ho t2).mono hO) (fun v hv => cq_up ho t2 (hO hv))
        (continuousOn_const.mul ((ca_cont ho).mono hO)) (fun v hv => hGF v (hO hv)) ?_ h
      ext y
      constructor
      · rintro ⟨y1, y2⟩
        obtain ⟨v, hv, rfl⟩ := hDR o y y1
        refine ⟨_, y2, ?_⟩
        show cf o (af (U o) ((R (o, cf o v) - _) / _)) = _
        rw [(hRD o v ho hv).2]
        have : (((U o).im : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 t2.ne'
        congr 1
        unfold af; field_simp; ring
      · rintro ⟨v, hv, rfl⟩
        exact ⟨(hRD o _ ho (af_ball (hO hv))).1, by rw [hGF v (hO hv)]; exact hv⟩
    have h2 : C (o,h) = cde k c o (U o) w h := by show codeO _ _ _ _ _ _ = _; rw [h1]; rfl
    show (_ ∧ _ ∧ _) ↔ _
    rw [h2]
    unfold Rel
    refine and_congr_right fun h3 => and_congr_right fun _ => ?_
    rw [hSe o _ (((N43_1Fin.contOn_atInfinity (dw (U o)).isOpen (cq_hol ho).continuousOn).mono (image_mono t3)).mono h3)]
  refine ⟨{p | p.1 ∈ T → p ∈ N}, ?_, fun o h ho => ⟨fun h1 u u1 u2 u3 u4 => ?_, fun h1 ht => ?_⟩⟩
  · have : {p : Smp × HField | p.1 ∈ T → p ∈ N} = (Prod.fst ⁻¹' T)ᶜ ∪ N := by
      ext p; simp only [mem_ofPred_eq, mem_union, mem_compl_iff, mem_preimage]; tauto
    rw [this]; exact (measurable_fst hT).compl.union hN
  · have h2 := hRD o u ho (mem_ball_zero_iff.2 u2)
    rw [u3] at h2
    have h3 : U o = u := h2.2
    have ht : o ∈ T := ⟨h2.1, by rw [h3]; exact u1, by rw [h3]; exact u4.2⟩
    have h4 := (key o h ho ht).1 (h1 ht)
    rwa [h3] at h4
  · refine (key o h ho ht).2 ?_
    obtain ⟨v, hv, hve⟩ := hDR o z ht.1
    have hUv : U o = v := by show R (o,z) = v; rw [← hve]; exact (hRD o v ho hv).2
    refine h1 _ ht.2.1 ?_ ?_ ⟨hI, ht.2.2⟩
    · rw [hUv]; exact mem_ball_zero_iff.1 hv
    · rw [hUv]; exact hve

/-- **Almost every sample is read in almost all charts.** -/
theorem ae_rdg (hk : flowing k) (hb : b.valid) (hz : z ∈ H) :
    ∀ᵐ h ∂b.law, Rdg k z (shift h (θ * chi k)) (halfPath k θ b z h) := by
  have hprob : IsProbabilityMeasure b.law := isProb_law hk hb
  have hm := N43_4Fin.aem_half (θ := θ) hk hb hz
  choose M hM hMe using fun i => exists_test (z := z) (c := θ * chi k) hk hm.measurable_mk i
  let p : Smp → HField → Prop := fun o h => o.2 ∈ ChartCodeGood → ∀ i, (o,h) ∈ M i
  have hp : MeasurableSet {q : Smp × HField | p q.1 q.2} := by
    have : {q : Smp × HField | p q.1 q.2} = (Prod.fst ⁻¹' (Prod.snd ⁻¹' ChartCodeGood))ᶜ ∪ ⋂ i, M i := by
      ext q; simp only [p, mem_ofPred_eq, mem_union, mem_compl_iff, mem_preimage, mem_iInter]; tauto
    rw [this]
    exact (measurable_fst (measurable_snd measurableSet_code)).compl.union (MeasurableSet.iInter hM)
  have h1 : ∀ᵐ o ∂((volume : Measure ℝ).prod gauss), ∀ᵐ h ∂b.law, p o h := by
    refine ae_of_all _ fun o => ?_
    by_cases ho : o.2 ∈ ChartCodeGood
    swap
    · exact ae_of_all _ fun h h1 => absurd h1 ho
    by_cases hu : ∃ u : ℂ, 0 < u.im ∧ ‖u‖ < 1 ∧ cf o u = z
    · obtain ⟨u, u1, u2, u3⟩ := hu
      filter_upwards [ae_rel (θ := θ) hk hb ho u1 u2 u3, hm.ae_eq_mk] with h g1 g2 _ i
      refine (hMe i o h ho).2 fun v v1 v2 v3 v4 => ?_
      obtain rfl : u = v := cf_inj ho (mem_ball_zero_iff.2 u2) (mem_ball_zero_iff.2 v2) (u3.trans v3.symm)
      rw [← g2]; exact g1 i v4.1 v4.2
    · exact ae_of_all _ fun h _ i => (hMe i o h ho).2 fun v v1 v2 v3 _ => absurd ⟨v, v1, v2, v3⟩ hu
  filter_upwards [(Measure.ae_ae_comm hp).1 h1, hm.ae_eq_mk] with h h2 h3
  filter_upwards [Measure.ae_ae_of_ae_prod h2] with s h4
  filter_upwards [h4] with X h5 hX u u1 u2 u3 i hi
  have h6 := (hMe i (s,X) h hX).1 (h5 hX i) u u1 u2 u3 hi
  have hP := (ratW_basis (points hWin)).pair i
  rw [← h3] at h6
  unfold Rel at h6 ⊢
  rwa [cde_shift (o := (s,X)) hX u1 (subset_closure.trans hi.2)] at h6

end IGBlueprint.Lib.N63_6Fin
