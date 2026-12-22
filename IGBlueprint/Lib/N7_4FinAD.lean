import IGBlueprint.Lib.N7_4FinAC

/-!
# Node 7.4: the recursion over the pieces of a pass

`actv`: the value when the second line is launched, in the reverse order of exposure. `rec_eq`: two payoffs
with the same means over the first line at the end of the exposure have the same means over the pass.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N7_4Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N5_2Fin
open IGBlueprint.Lib.N7_3Fin (Cst Emb Fit Side1 Stop Trav Cls realPt_mem realPt_inj sign_ne sign_opp realPt_zero smp WK)
open IGBlueprint.Lib.N8_1Fin (bk fill_bk bk_congr ch arcOf actS conS sit nxt outS imgB measurable_imgB measurable_bk Reg)
open IGBlueprint.Lib.N3_2 (fillChart BankMap)
open IGBlueprint.Lib.N17_2Chart (aff)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

variable {k : ℝ} {s : Side} {w w₀ : Word} {e : ℝ} {g : SphereMap} {P : Curve}

/-- The payoff of one piece, for the first line `c` and the stage `a`. -/
def pyo (k : ℝ) (s : Side) (P : Curve) (g : SphereMap) (e : ℝ) (w : Word) (F : Curve × Curve → ℝ≥0∞) (n : ℕ)
    (p : Curve × Stage) : ℝ≥0∞ :=
  if (iw k s w e p.1).ready then pay k s F (VV k s F n) ((imgB (bk g, p.1), xinM k s P g e w p.1), p.2) else 0

theorem measurable_pyo {F : Curve × Curve → ℝ≥0∞} (hF : Measurable F) (n : ℕ) :
    Measurable (pyo k s P g e w F n) := by
  have h1 : Measurable fun p : Curve × Stage => ((imgB (bk g, p.1), xinM k s P g e w p.1), p.2) :=
    ((measurable_imgB.comp (measurable_const.prodMk measurable_fst)).prodMk
      (measurable_xinM.comp measurable_fst)).prodMk measurable_snd
  exact Measurable.ite ((measurable_iw e).comp measurable_fst N7_3Fin.measurableSet_rdy)
    ((measurable_pay hF (measurable_VV hF n)).comp h1) measurable_const

theorem pyo_sees (F : Curve × Curve → ℝ≥0∞) (n : ℕ) : Sees' k s w e (pyo k s P g e w F n) := by
  intro c a b ha hb h
  unfold pyo
  by_cases hr : (iw k s w e c).ready
  · rw [ite_eq_left hr, ite_eq_left hr, pay_out hr ha.1.1 ha.1.2.walk.sub, pay_out hr hb.1.1 hb.1.2.walk.sub]
    exact outS_tg ha hb h
  · rw [ite_eq_right hr, ite_eq_right hr]

theorem pyo_eq (h : Out k s w₀ g P w e) (F : Curve × Curve → ℝ≥0∞) (n : ℕ) {m : Curve} (hm : Line m) (hg : m ∈ Gd s)
    {a : Stage} (hr : (iw k s w e m).ready) (ha : (iw k s w e m, a) ∈ Tg s) :
    pyo k s P g e w F n (m, a) = outS (fun c => F (m.map g, c)) (fun y => VV k s F n (m.map g, y))
      (xin k s P g e w m) a := by
  unfold pyo
  have h1 : imgB (bk g, m) = m.map g := imgB_bk h.emb.cont hm.sub
  rw [ite_eq_left hr]
  show pay k s F (VV k s F n) ((imgB (bk g, m), xinM k s P g e w m), a) = _
  rw [h1, xinM_eq h hm hg, pay_out hr ha.1.1 ha.1.2.walk.sub]

/-- The mean after a stage `a` of the second line. -/
def aft (k : ℝ) (s : Side) (P : Curve) (g : SphereMap) (e : ℝ) (w : Word) (F : Curve × Curve → ℝ≥0∞) (n : ℕ)
    (a : Stage) (o : ℝ) : ℝ≥0∞ :=
  if a.life = ⊤ then ∫⁻ m in Gd s, F (m.map (g ∘ phi s e a o), P.join ((a.path.map (aff 1 e)).map g))
      ∂chordal k (wdOf k (hout k s (oword k s w e) a) o)
  else ∫⁻ m in Gd s, VV k s F n (m.map (g ∘ phi s e a o), xin k s (P.join ((a.path.map (aff 1 e)).map g))
      (g ∘ phi s e a o) (-o) (wdOf k (hout k s (oword k s w e) a) o) m)
      ∂chordal k (wdOf k (hout k s (oword k s w e) a) o)

theorem pole_of_map {A B : Curve} {f f' : SphereMap} (hf : Emb f) (hf' : Emb f') (hA : A.trace ⊆ closure half)
    (hB : B.trace ⊆ closure half) (h : A.map f = B.map f') (hp : A.finish = pole) : B.finish = pole := by
  have h1 := (N7_3Fin.map_facts hA hf.cont).2.1
  have h2 := (N7_3Fin.map_facts hB hf'.cont).2.1
  rw [h, h2, hp, hf.inf, ← hf'.inf] at h1
  exact hf'.inj (hB (N7_3Fin.finish_mem _)) N17_2Chart.pole_mem h1

theorem life_iff {v : Word} {a : Stage} (ha : Fit s v a) : a.life = ⊤ ↔ a.path.finish = pole := by
  refine ⟨StrongMarkov.path_finish' ha.gen, fun h => ?_⟩
  by_contra hl
  obtain ⟨x, hX, -, -⟩ := ha.stop_at (lt_top_iff_ne_top.2 hl)
  exact hX.pole_tr (h ▸ N7_3Fin.finish_mem _)

/-- **The value of a good pair of lines.** -/
theorem pair_val (hk : ordinary k) (h : Out k s w₀ g P w e) {F : Curve × Curve → ℝ≥0∞} (hF : Measurable F) (n : ℕ)
    {a₂ : Stage} (ha₂ : Fit s (oword k s w e) a₂) {o : ℝ} (hr0 : s.sign * o ≤ 0)
    (ho : rch s a₂ (realPt o) = realPt (-e))
    (hr' : (wdOf k (hout k s (oword k s w e) a₂) o).ready) {m' : Curve} (hm' : Line m') (hgm' : m' ∈ Gd s)
    (hG : PGood k s w e (m'.map (phi s e a₂ o), a₂.path.map (aff 1 e))) :
    psi k s w e (pyo k s P g e w F n) (m'.map (phi s e a₂ o), a₂.path.map (aff 1 e)) =
      if a₂.life = ⊤ then F (m'.map (g ∘ phi s e a₂ o), P.join ((a₂.path.map (aff 1 e)).map g))
      else VV k s F n (m'.map (g ∘ phi s e a₂ o), xin k s (P.join ((a₂.path.map (aff 1 e)).map g))
        (g ∘ phi s e a₂ o) (-o) (wdOf k (hout k s (oword k s w e) a₂) o) m') := by
  obtain ⟨hm, hgm, x₀, a, hx, hiw, hir, hic, haT, hYY⟩ := hG
  set m := m'.map (phi s e a₂ o) with hmd
  replace hYY : a₂.path.map (aff 1 e) = a.path.map (pkc s e m) := hYY
  have hP := pkc_emb hm hgm hx
  obtain ⟨y₁, J, hB⟩ := reg_all hk.1 ha₂
  have hφ := emb_phi hB (e := e) o
  have hmg : m.map g = m'.map (g ∘ phi s e a₂ o) :=
    N17_2Chart.map_map isClosed_closure.isCompact isClosed_closure.isCompact hm'.sub hφ.cont hφ.maps h.emb.cont
  have hF1 : Fit s (iw k s w e m) a := haT.1.2
  have hls : a.life = ⊤ ↔ a₂.life = ⊤ := by
    rw [life_iff hF1, life_iff ha₂]
    exact ⟨pole_of_map hP (Emb.aff one_pos e) hF1.walk.sub ha₂.walk.sub hYY.symm,
      pole_of_map (Emb.aff one_pos e) hP ha₂.walk.sub hF1.walk.sub hYY⟩
  have hv : psi k s w e (pyo k s P g e w F n) (m, a₂.path.map (aff 1 e)) = pyo k s P g e w F n (m, a) := by
    rw [hYY]; exact psi_eq (pyo_sees F n) hP haT
  rw [hv, pyo_eq h F n hm hgm hir haT]
  unfold outS
  by_cases hl : a₂.life = ⊤
  · rw [ite_eq_left (hls.2 hl), ite_eq_left hl, hmg]
    refine congrArg (fun c => F (_, c)) ?_
    have hiC : Cls k s (wdOf k (hin k s w m) x₀) := hiw ▸ hic
    have cκ : ContinuousOn (g ∘ pkc s e m) (closure half) := h.emb.cont.comp hP.cont hP.maps
    have hPκ : P.finish = (g ∘ pkc s e m) (pt 0) := by
      rw [Function.comp_apply, pkc_zero hm hgm hx, h.fin_eq]
    show arcOf (pre P (g ∘ pkc s e m) (st0 (iw k s w e m))) a.path = _
    rw [(arcOf_pre cκ hPκ (inw_st0 hic) hF1.walk.sub hF1.walk.start).2]
    congr 1
    have h1 : arcOf (st0 (iw k s w e m)) a.path = a.path := by
      show (Curve.const (pt 0)).join (a.path.map (ch (st0 (iw k s w e m)))) = _
      rw [(N17_2Chart.map_congr hF1.walk.sub (ch_st0 _)).trans (map_ident _), ← hF1.walk.start]
      exact N7_3Fin.const_join hF1.simple
    rw [h1, show a₂.path.map (aff 1 e) = a.path.map (pkc s e m) from hYY]
    exact (N17_2Chart.map_map isClosed_closure.isCompact isClosed_closure.isCompact hF1.walk.sub hP.cont
      hP.maps h.emb.cont).symm
  · have hl1 : a.life ≠ ⊤ := fun h => hl (hls.1 h)
    rw [ite_eq_right hl1, ite_eq_right hl, ← hmg]
    have hoy : s.sign * o ≤ s.sign * y₁ := by
      by_contra hcon
      have hcon := not_le.1 hcon
      obtain ⟨x, hX, -, -⟩ := ha₂.stop_at (lt_top_iff_ne_top.2 hl)
      have hrch : rch s a₂ = a₂.zipChart a₂.life.toNNReal := ite_eq_right hl
      have hz := hX.trav.piece
      rw [← hrch] at hz
      have h2 : realPt (-e) ∈ a₂.path.trace := by
        rcases hB.far o hcon.le with h3 | ⟨v, hv, h3⟩
        · rwa [ho] at h3
        · rw [ho] at h3
          rw [← realPt_inj h3, mul_neg] at hv
          linarith [h.le]
      have h3 := ha₂.walk.shut_inter h2 ⟨-e, by show s.sign * -e ≤ 0; rw [mul_neg]; linarith [h.le], rfl⟩
      rw [← ho, ← hB.data.tip] at h3
      have := realPt_inj (hB.data.emb.inj (realPt_mem _) (realPt_mem _) h3)
      rw [this] at hcon
      exact lt_irrefl _ hcon
    have ho' : 0 ≤ s.sign * -o := by rw [mul_neg]; linarith
    obtain ⟨x₁, h1, hx1⟩ := exists_root (e := -o) hm' hgm' ho'
    have hiC : Cls k s (wdOf k (hin k s w m) x₀) := hiw ▸ hic
    rw [hiw] at hF1
    have hO := h.act hk ha₂ hl hB hr0 ho hr'
    have hiC' := (inner_gen hk (hO.low.low hk) hm' hgm' hx1 h1).1
    exact match_next hk hF n _ h.emb.cont h.fin_eq hm hgm hx hiC hF1 hl1 hB ha₂ hl hoy hm' hgm' rfl hYY.symm hx1 hiC'

/-- **A launched line.** -/
theorem actv (hk : ordinary k) (h : Out k s w₀ g P w e) (ho : (oword k s w e).ready) {J : Measure (Curve × Curve)}
    (hJf : FstLaw k s w e J) {J₂ : Curve → Measure Curve} (hJ₂ : Measurable J₂) (hJ1 : ∀ Y, J₂ Y univ ≤ 1)
    (hJs : ∀ Ψ : Curve × Curve → ℝ≥0∞, AEMeasurable Ψ J →
      ∫⁻ z, Ψ z ∂J = ∫⁻ Y, ∫⁻ c, Ψ (c, Y.map (aff 1 e)) ∂J₂ Y ∂chordal k (oword k s w e))
    {F : Curve × Curve → ℝ≥0∞} (hF : Measurable F) (n : ℕ) :
    ∃ H : Curve → ℝ≥0∞, ∫⁻ m in Gd s, VV k s F (n + 1) (m.map g, xin k s P g e w m) ∂chordal k w =
        ∫⁻ Y, H Y ∂chordal k (oword k s w e) ∧
      (∀ Y, J₂ Y = 0 → H Y = 0) ∧
      ∀ᵐ Y ∂chordal k (oword k s w e), ∀ a o, a.path = Y → Fit s (oword k s w e) a → s.sign * o ≤ 0 →
        rch s a (realPt o) = realPt (-e) → (wdOf k (hout k s (oword k s w e) a) o).ready →
        J₂ Y = ((chordal k (wdOf k (hout k s (oword k s w e) a) o)).restrict (Gd s)).map
          (fun m => m.map (phi s e a o)) → H Y = aft k s P g e w F n a o := by
  have hI : InOk k s w e := by
    filter_upwards [ae_line' hk h.rdy] with c hc hg
    obtain ⟨x₀, h0, hx⟩ := exists_root hc hg h.le
    exact ⟨x₀, hx, (inner_ready hk (h.low.low hk) hc hg hx h0).2 (ExtWangWuLevel.cum_of_ready ho s),
      (inner_gen hk (h.low.low hk) hc hg hx h0).1⟩
  obtain ⟨m1, m2, m3⟩ := inner_swap hk h.rdy hI hJf (measurable_pyo hF n) (pyo_sees (P := P) (g := g) F n)
  set ψ := psi k s w e (pyo k s P g e w F n) with hψ
  obtain ⟨Ψ, hΨ, hae⟩ := m1
  have hmY : Measurable fun Y : Curve => Y.map (aff 1 e) :=
    N61_1.measurable_cmap (N17_2Chart.continuous_aff one_pos e)
  refine ⟨fun Y => ∫⁻ c, Ψ (c, Y.map (aff 1 e)) ∂J₂ Y, ?_, fun Y hY => by simp only [hY, lintegral_zero_measure], ?_⟩
  · rw [← hJs Ψ hΨ.aemeasurable, ← lintegral_congr_ae hae, ← m3]
    refine lintegral_congr_ae ?_
    have hE : ∀ᵐ c ∂(chordal k w).restrict (Gd s), (iw k s w e c).ready := by
      rw [ae_restrict_iff' (measurableSet_gd s)]
      filter_upwards [hI, ae_line' hk h.rdy] with c h1 h2 h3
      obtain ⟨x₀, h4, h5, -⟩ := h1 h3
      rw [iw_eq hk.1 h2 h3 h4]; exact h5
    filter_upwards [ae_good_line hk h.rdy, hE] with m ⟨hm, hgm⟩ hr
    show ∫⁻ u, pay k s F (VV k s F n) ((m.map g, xin k s P g e w m), smp k (iw k s w e m, u)) ∂WK k (iw k s w e m) =
      ∫⁻ u, pyo k s P g e w F n (m, smp k (iw k s w e m, u)) ∂WK k (iw k s w e m)
    refine lintegral_congr fun u => ?_
    unfold pyo
    rw [ite_eq_left hr]
    show _ = pay k s F (VV k s F n) ((imgB (bk g, m), xinM k s P g e w m), _)
    rw [imgB_bk h.emb.cont hm.sub, xinM_eq h hm hgm]
  · -- the good pairs on almost every fibre
    obtain ⟨N, hNs, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 (hae.and m2))
    have h1 := hJs (N.indicator 1) (measurable_one.indicator hNm).aemeasurable
    rw [lintegral_indicator_one hNm, hN0] at h1
    have h2 : Measurable fun Y => ∫⁻ c, N.indicator (1 : Curve × Curve → ℝ≥0∞) (c, Y.map (aff 1 e)) ∂J₂ Y := by
      let κ : Kernel Curve Curve := ⟨J₂, hJ₂⟩
      have : IsFiniteKernel κ := ⟨1, ENNReal.one_lt_top, hJ1⟩
      have h4 : Measurable fun p : Curve × Curve =>
          N.indicator (1 : Curve × Curve → ℝ≥0∞) (p.2, p.1.map (aff 1 e)) :=
        (measurable_one.indicator hNm).comp (measurable_snd.prodMk (hmY.comp measurable_fst))
      exact h4.lintegral_kernel_prod_right' (κ := κ)
    have h3 := (lintegral_eq_zero_iff h2).1 h1.symm
    filter_upwards [h3] with Y hY a o ha hfit hr0 hro hr' hJY
    have hO : ∀ᵐ c ∂J₂ Y, (c, Y.map (aff 1 e)) ∉ N := by
      have h4 : Measurable fun c : Curve => N.indicator (1 : Curve × Curve → ℝ≥0∞) (c, Y.map (aff 1 e)) :=
        (measurable_one.indicator hNm).comp (measurable_id.prodMk measurable_const)
      filter_upwards [(lintegral_eq_zero_iff h4).1 hY] with c hc hcN
      have hc' : N.indicator (1 : Curve × Curve → ℝ≥0∞) (c, Y.map (aff 1 e)) = 0 := hc
      rw [indicator_of_mem hcN] at hc'
      exact one_ne_zero hc'
    obtain ⟨y₁, J', hB⟩ := reg_all hk.1 hfit
    have hφ := emb_phi hB (e := e) o
    have hmφ : AEMeasurable (fun m : Curve => m.map (phi s e a o))
        ((chordal k (wdOf k (hout k s (oword k s w e) a) o)).restrict (Gd s)) := by
      have h5 : Measurable fun m : Curve => imgB (bk (phi s e a o), m) :=
        measurable_imgB.comp (measurable_const.prodMk measurable_id)
      refine ⟨_, h5, ?_⟩
      filter_upwards [ae_good_line hk hr'] with m hm
      exact (imgB_bk hφ.cont hm.1.sub).symm
    show ∫⁻ c, Ψ (c, Y.map (aff 1 e)) ∂J₂ Y = _
    rw [hJY] at hO ⊢
    have hO' := ae_of_ae_map hmφ hO
    have hΨY : Measurable fun c : Curve => Ψ (c, Y.map (aff 1 e)) :=
      hΨ.comp (measurable_id.prodMk measurable_const)
    rw [lintegral_map' hΨY.aemeasurable hmφ]
    have hval : ∀ᵐ m ∂(chordal k (wdOf k (hout k s (oword k s w e) a) o)).restrict (Gd s),
        Ψ (m.map (phi s e a o), Y.map (aff 1 e)) =
          if a.life = ⊤ then F (m.map (g ∘ phi s e a o), P.join ((a.path.map (aff 1 e)).map g))
          else VV k s F n (m.map (g ∘ phi s e a o), xin k s (P.join ((a.path.map (aff 1 e)).map g))
            (g ∘ phi s e a o) (-o) (wdOf k (hout k s (oword k s w e) a) o) m) := by
      filter_upwards [hO', ae_good_line hk hr'] with m h5 ⟨h6, h7⟩
      have h8 := not_not.1 fun h9 => h5 (hNs h9)
      rw [← h8.1, ← ha]
      exact pair_val hk h hF n hfit hr0 hro hr' h6 h7 (by rw [ha]; exact h8.2)
    unfold aft
    by_cases hl : a.life = ⊤
    · rw [ite_eq_left hl]
      refine lintegral_congr_ae (hval.mono fun m hm => ?_)
      rw [ite_eq_left hl] at hm
      exact hm
    · rw [ite_eq_right hl]
      refine lintegral_congr_ae (hval.mono fun m hm => ?_)
      rw [ite_eq_right hl] at hm
      exact hm

end IGBlueprint.Lib.N7_4Fin
