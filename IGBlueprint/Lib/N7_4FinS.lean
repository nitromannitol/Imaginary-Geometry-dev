import IGBlueprint.Lib.N7_4FinR
import IGBlueprint.Lib.N8_1FinAct
import IGBlueprint.Lib.N8_2FinNid
import IGBlueprint.Lib.N8_4FinTwo

/-!
# Node 7.4: the value of a pass does not see dilations

`VV_dil`: two states of passes with the same arc, whose words and charts differ by a dilation, have the
same value.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N7_4Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N5_2Fin
open IGBlueprint.Lib.N7_3Fin (Cst Fit Emb Trav Stop realPt_mem loc pushed sign_opp)
open IGBlueprint.Lib.N3_2 (fillChart)
open IGBlueprint.Lib.N8_1Fin (Inv actS conS outS arcOf sit nxt rdr Reg AeFit bk fill_bk ch ch_cont ch_bk mvW
  mvM Scaled)

variable {Z : Type} [MeasurableSpace Z] {k : ℝ} {s : Side}

/-- Multiplication by a positive number. -/
def mT (d : ℝ≥0) (hd : 0 < d) : ℝ ≃o ℝ := OrderIso.mulLeft₀ (d : ℝ) (NNReal.coe_pos.2 hd)

theorem mT_apply {d : ℝ≥0} (hd : 0 < d) (y : ℝ) : mT d hd y = d * y := rfl
theorem mT_zero {d : ℝ≥0} (hd : 0 < d) : mT d hd 0 = 0 := mul_zero _

theorem dil_real (d y : ℝ) : dilation d (realPt y) = realPt (d * y) := by
  rw [N17_2Chart.dilation_eq]
  show N17_2Chart.aff d 0 (pt (y : ℂ)) = pt _
  rw [N17_2Chart.aff_pt]; push_cast; rw [add_zero]

theorem dil_undo {d : ℝ} (hd : d ≠ 0) (p : Sph) : dilation d⁻¹ (dilation d p) = p :=
  congrFun (N61_1.dil_inv_comp hd) p

theorem dil_redo {d : ℝ} (hd : d ≠ 0) (p : Sph) : dilation d (dilation d⁻¹ p) = p := by
  have h := dil_undo (inv_ne_zero hd) p
  rwa [inv_inv] at h

/-- The state `x'` is the state `x` with its chart read at another scale. -/
structure Dst (d : ℝ≥0) (hd : 0 < d) (x x' : Cst) : Prop where
  arc : x'.1 = x.1
  word : x'.2.1 = mvW (mT d hd) x.2.1
  chart : EqOn (ch x') (ch x ∘ dilation (d : ℝ)⁻¹) (closure half)

variable {d : ℝ≥0} {hd : 0 < d} {x x' : Cst}

theorem arcOf_dil (h : Dst d hd x x') {c : Curve} (hc : c.trace ⊆ closure half) :
    arcOf x' (c.map (dilation d)) = arcOf x c := by
  have hd' : (0 : ℝ) < d := NNReal.coe_pos.2 hd
  have hcl : IsCompact (closure half) := isClosed_closure.isCompact
  show x'.1.join ((c.map (dilation d)).map (ch x')) = x.1.join (c.map (ch x))
  rw [h.arc, N17_2Chart.map_map hcl hcl hc (N61_1.continuous_dilation hd'.ne').continuousOn
    (N8_1Fin.dilation_mem hd') (ch_cont x')]
  refine congrArg _ (N17_2Chart.map_congr hc fun p hp => ?_)
  show ch x' (dilation d p) = ch x p
  rw [h.chart (N8_1Fin.dilation_mem hd' hp)]
  show ch x (dilation (d : ℝ)⁻¹ (dilation d p)) = _
  rw [dil_undo hd'.ne']

/-- **Images of marks under a scaled stage.** -/
theorem loc_dil (hd : 0 < d) {a b : Stage} (h : Scaled d a b) (hp : b.path = a.path.map (dilation d))
    (hs : a.path.trace ⊆ closure half) {A A' : Set ℂ} {xa xb : ℝ}
    (ha : Stop s a.toDrive.realDriver a.life.toNNReal A (a.zipChart a.life.toNNReal) xa a.path)
    (hb : Stop s b.toDrive.realDriver b.life.toNNReal A' (b.zipChart b.life.toNNReal) xb b.path)
    (σ : Side) {m : ℝ} (hm : 0 ≤ σ.sign * m) :
    loc σ b.toDrive.realDriver b.life.toNNReal (d * m) = d * loc σ a.toDrive.realDriver a.life.toNNReal m := by
  have hd' : (0 : ℝ) < d := NNReal.coe_pos.2 hd
  have hZ := N8_1Fin.scale hd h ha hb
  have key : ∀ y : ℝ, b.zipChart b.life.toNNReal (realPt (d * y)) =
      dilation d (a.zipChart a.life.toNNReal (realPt y)) := fun y => by
    rw [hZ (realPt_mem _)]
    show dilation d (a.zipChart _ (dilation (d : ℝ)⁻¹ (realPt (d * y)))) = _
    rw [dil_real, inv_mul_cancel_left₀ hd'.ne']
  have fin : ∀ y y' : ℝ, b.zipChart b.life.toNNReal (realPt y') = realPt (d * m) →
      a.zipChart a.life.toNNReal (realPt y) = realPt m → y' = d * y := fun y y' h1 h2 => by
    refine N7_3Fin.realPt_inj (hb.emb.inj (realPt_mem _) (realPt_mem _) ?_)
    rw [h1, key, h2, dil_real]
  have hx : xb = d * xa := by
    have h1 := hb.fin
    rw [hp, (N7_3Fin.map_facts hs (N61_1.continuous_dilation hd'.ne').continuousOn).2.1, ha.fin, dil_real] at h1
    exact (N7_3Fin.realPt_inj h1).symm
  by_cases hσ : σ = s
  · subst hσ
    rcases le_or_gt (σ.sign * m) (σ.sign * xa) with h1 | h1
    · rw [(ha.lnd.iff m).2 h1, (hb.lnd.iff (d * m)).2 (by rw [hx]; nlinarith), mul_zero]
    · have h2 : σ.sign * xb < σ.sign * (d * m) := by rw [hx]; nlinarith
      have h3 : 0 < σ.sign * m := ha.lnd.pos.trans h1
      have h4 : 0 < σ.sign * (d * m) := hb.lnd.pos.trans h2
      have h5 := ha.lnd.beyond ha.drv h1
      have h6 := hb.lnd.beyond hb.drv h2
      rw [ha.drv.loc_self h3 h5, hb.drv.loc_self h4 h6]
      exact fin _ _ (hb.cut.zip h6) (ha.cut.zip h5)
  · have hσ' : σ = s.opp := by cases σ <;> cases s <;> simp_all [Side.opp]
    subst hσ'
    exact fin _ _ (N8_1Fin.back_opp hb (by nlinarith)) (N8_1Fin.back_opp ha hm)

theorem act_dil (h : Dst d hd x x') (ho : x.2.1.ordered) {a b : Stage} (hs : Scaled d a b)
    (hp : b.path = a.path.map (dilation d)) (ha : Fit s x.2.1 a) (hb : Fit s x'.2.1 b) (hl : a.life ≠ ⊤)
    (hl' : b.life ≠ ⊤) : Dst d hd (actS x a) (actS x' b) := by
  have hd' : (0 : ℝ) < d := NNReal.coe_pos.2 hd
  obtain ⟨xa, Sa, wa, -⟩ := ha.stop_at (lt_top_iff_ne_top.2 hl)
  obtain ⟨xb, Sb, wb, -⟩ := hb.stop_at (lt_top_iff_ne_top.2 hl')
  refine ⟨?_, ?_, ?_⟩
  · show arcOf x' b.path = arcOf x a.path
    rw [hp, arcOf_dil h ha.walk.sub]
  · show b.reword x'.2.1 b.life.toNNReal = mvW _ (a.reword x.2.1 a.life.toNNReal)
    rw [wa, wb, h.word]
    have h1 : ∀ σ : Side, ((pushed (mvW (mT d hd) x.2.1) b.toDrive.realDriver b.life.toNNReal).atSide σ) =
        (mvW (mT d hd) (pushed x.2.1 a.toDrive.realDriver a.life.toNNReal)).atSide σ := fun σ => by
      rw [N7_3Fin.atSide_pushed, N8_1Fin.mvW_atSide, N8_1Fin.mvW_atSide, N7_3Fin.atSide_pushed]
      unfold mvM
      rw [List.map_map, List.map_map]
      refine List.map_congr_left fun p hp' => Prod.ext ?_ rfl
      exact loc_dil hd hs hp ha.walk.sub Sa Sb σ (N8_2Fin.mark_side ho hp')
    exact N8_4Fin.tw_ext .left (h1 .left) (h1 .right)
  · intro p hp'
    have hq := N8_1Fin.dilation_mem (inv_pos.2 hd') hp'
    have h1 := ch_bk (N8_1Fin.comp_cont (ch_cont x') Sb.emb) (arcOf x' b.path) (b.reword x'.2.1 b.life.toNNReal) hp'
    have h2 := ch_bk (N8_1Fin.comp_cont (ch_cont x) Sa.emb) (arcOf x a.path) (a.reword x.2.1 a.life.toNNReal) hq
    refine h1.trans (Eq.trans ?_ h2.symm)
    show ch x' (b.zipChart _ p) = ch x (a.zipChart _ (dilation (d : ℝ)⁻¹ p))
    rw [h.chart (Sb.emb.maps hp'), N8_1Fin.scale hd hs Sa Sb hp']
    show ch x (dilation (d : ℝ)⁻¹ (dilation d _)) = _
    rw [dil_undo hd'.ne']
    rfl

theorem con_dil (h : Dst d hd x x') (hE : sit s x.2.1 ≠ ∅) :
    Dst d hd (conS k s x) (conS k s x') := by
  have hd' : (0 : ℝ) < d := NNReal.coe_pos.2 hd
  have hn : nxt s x'.2.1 = d * nxt s x.2.1 := by rw [h.word, N8_1Fin.nxt_mv (mT_zero hd) hE]; rfl
  refine ⟨?_, ?_, ?_⟩
  · show arcOf x' (linePiece 0 (nxt s x'.2.1)) = arcOf x (linePiece 0 (nxt s x.2.1))
    rw [hn, N8_1Fin.linePiece_map hd', arcOf_dil h (N8_1Fin.line_sub s x.2.1)]
  · show x'.2.1.atNewRoot k (nxt s x'.2.1) = mvW _ (x.2.1.atNewRoot k (nxt s x.2.1))
    rw [hn, h.word]
    refine (N8_1Fin.atNewRoot_mv (mT_zero hd) x.2.1 k (nxt s x.2.1)).trans ?_
    congr 1
    funext y
    rw [mT_apply, mT_apply, mT_apply]; ring
  · intro p hp'
    have hq := N8_1Fin.dilation_mem (inv_pos.2 hd') hp'
    have hc : ∀ y : ℝ, MapsTo (translate (y : ℂ)) (closure half) (closure half) := fun y =>
      (N8_2Fin.emb_translate y).maps
    have h1 := ch_bk (N8_1Fin.comp_cont (ch_cont x') (N8_2Fin.emb_translate (nxt s x'.2.1)))
      (arcOf x' (linePiece 0 (nxt s x'.2.1))) (x'.2.1.atNewRoot k (nxt s x'.2.1)) hp'
    have h2 := ch_bk (N8_1Fin.comp_cont (ch_cont x) (N8_2Fin.emb_translate (nxt s x.2.1)))
      (arcOf x (linePiece 0 (nxt s x.2.1))) (x.2.1.atNewRoot k (nxt s x.2.1)) hq
    refine h1.trans (Eq.trans ?_ h2.symm)
    show ch x' (translate _ p) = ch x (translate _ (dilation (d : ℝ)⁻¹ p))
    rw [h.chart (hc _ hp')]
    refine congrArg (ch x) ?_
    show dilation (d : ℝ)⁻¹ (translate ((nxt s x'.2.1 : ℝ) : ℂ) p) = _
    rw [hn, N17_2Chart.dilation_eq, N7_3Fin.translate_eq, N7_3Fin.translate_eq]
    induction p using OnePoint.rec with
    | infty => rfl
    | coe w =>
      show N17_2Chart.aff _ _ (N17_2Chart.aff _ _ (pt w)) = N17_2Chart.aff _ _ (N17_2Chart.aff _ _ (pt w))
      simp only [N17_2Chart.aff_pt]
      congr 1
      have : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
      push_cast
      field_simp
      ring

/-- The ray as a raw curve. -/
def ryr (s : Side) : RawCurve := N1_1.rawOf (N14_1.continuousOn_rayFun s)

theorem ray_ryr (s : Side) : alongRay s = Curve.ofRaw (ryr s) := N14_1.alongRay_eq s

/-- Dilations keep the ray. -/
theorem ray_dil (s : Side) {r : ℝ} (hr : 0 < r) : (alongRay s).map (dilation r) = alongRay s := by
  have hc := N61_1.continuous_dilation hr.ne'
  have hcl : IsCompact (closure half) := isClosed_closure.isCompact
  have hmem : ∀ u, ryr s u ∈ closure half := fun u => by
    have h1 := N8_1Fin.along_sub s
    rw [ray_ryr, N19_2.trace_ofRaw] at h1
    exact h1 ⟨u, rfl⟩
  have hinj : Function.Injective (dilation r) := fun p q h => by
    rw [← dil_undo hr.ne' p, ← dil_undo hr.ne' q, h]
  have htr : (alongRay s).trace = range (ryr s) := by
    rw [ray_ryr, N19_2.trace_ofRaw]
  have himg : dilation r '' (alongRay s).trace = (alongRay s).trace := by
    have h1 : ∀ {q : ℝ}, 0 < q → dilation q '' (alongRay s).trace ⊆ (alongRay s).trace := by
      rintro q hq _ ⟨p, hp, rfl⟩
      rw [N7_3Fin.alongRay_trace] at hp ⊢
      rcases hp with rfl | ⟨y, hy, rfl⟩
      · left
        rw [N17_2Chart.dilation_eq]; rfl
      · right
        exact ⟨q * y, by show 0 ≤ s.sign * (q * y); rw [mul_left_comm]; exact mul_nonneg hq.le hy,
          (dil_real q y).symm⟩
    refine (h1 hr).antisymm fun p hp => ⟨dilation r⁻¹ p, h1 (inv_pos.2 hr) ⟨p, hp, rfl⟩, dil_redo hr.ne' p⟩
  have hst := N14_1.alongRay_start s
  have hfi := N14_1.alongRay_finish s
  rw [ray_ryr] at hst hfi
  rw [N4_3Rep.start_ofRaw] at hst
  rw [N4_3Rep.finish_ofRaw] at hfi
  rw [ray_ryr, N17_2Chart.map_ofRaw hcl hmem hc.continuousOn]
  refine N7_1C.ofRaw_eq_of_range (hinj.comp (N14_1.injective_rayRaw s)) (N14_1.injective_rayRaw s) ?_ ?_ ?_
  · rw [htr] at himg
    refine Eq.trans ?_ himg
    exact range_comp (dilation r) (ryr s)
  · show dilation r (ryr s 0) = ryr s 0
    rw [show ryr s 0 = pt 0 from hst, ← N7_3Fin.realPt_zero, dil_real, mul_zero]
  · show dilation r (ryr s 1) = ryr s 1
    rw [show ryr s 1 = pole from hfi, N17_2Chart.dilation_eq]
    rfl

/-- **The value does not see dilations.** -/
theorem VV_dil (hk : ordinary k) {F : Z × Curve → ℝ≥0∞} (hF : Measurable F) (n : ℕ) (z : Z)
    (hx : Inw k s x) (hx' : Inw k s x') (h : Dst d hd x x') : VV k s F n (z, x') = VV k s F n (z, x) := by
  have hd' : (0 : ℝ) < d := NNReal.coe_pos.2 hd
  induction n generalizing x x' with
  | zero => rfl
  | succ n ih =>
    have hri : x'.2.1.ready ↔ x.2.1.ready := by rw [h.word]; exact N8_1Fin.mvW_ready (mT_zero hd) hx.ord
    by_cases hr : x.2.1.ready
    · have hr' := hri.2 hr
      have hlaw : chordal k x'.2.1 = (chordal k x.2.1).map fun c => c.map (dilation d) := by
        rw [h.word]; exact N61_1.chordal_wdil' hk.1 hx.ord hd'
      obtain ⟨m1, e1⟩ := VV_ready (s := s) (z := z) hk hF n hr'
      have hdm : Measurable fun c : Curve => c.map (dilation d) :=
        N61_1.measurable_cmap (N61_1.continuous_dilation hd'.ne')
      have hreg : ∀ {w : Word}, w.ready → ∀ᵐ c ∂chordal k w, rdr k w c ∈ Reg := fun {w} hw => by
        have h1 := N8_1Fin.ae_reg hk hw
        rw [← (N8_1Fin.rdr_spec hk hw).2.1] at h1
        exact ae_of_ae_map (N8_1Fin.rdr_spec hk hw).1.aemeasurable h1
      have hb := (inw_fit hk hx' hr').and (hreg hr')
      rw [hlaw] at m1 e1 hb
      rw [e1, lintegral_map' m1 hdm.aemeasurable, (VV_ready hk hF n hr).2]
      refine lintegral_congr_ae ?_
      filter_upwards [inw_fit hk hx hr, hreg hr, ae_of_ae_map hdm.aemeasurable hb] with c hc hR hc'
      obtain ⟨⟨p1, f1, t1⟩, R1⟩ := hc'
      obtain ⟨p0, f0, t0⟩ := hc
      set a := rdr k x.2.1 c
      set b := rdr k x'.2.1 (c.map (dilation d))
      have hp : b.path = a.path.map (dilation d) := by rw [p1, p0]
      have hS := N8_1Fin.scaled_of_path f0 f1 hd hp
      show pay k s F _ ((z, x'), b) = pay k s F _ ((z, x), a)
      rw [pay_out hr' R1 t1.walk.sub, pay_out hr hR t0.walk.sub]
      have hd2 : (d : ℝ≥0∞) ^ 2 ≠ 0 := pow_ne_zero 2 (ENNReal.coe_ne_zero.2 hd.ne')
      have hli : b.life = ⊤ ↔ a.life = ⊤ := by
        rw [hS.life]
        constructor
        · intro h1
          by_contra h2
          exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top) h2 h1
        · rintro h1
          rw [h1, ENNReal.mul_top hd2]
      unfold outS
      by_cases hl : a.life = ⊤
      · rw [ite_eq_left (hli.2 hl), ite_eq_left hl, hp, arcOf_dil h t0.walk.sub]
      · have hl' : b.life ≠ ⊤ := fun h1 => hl (hli.1 h1)
        rw [ite_eq_right hl', ite_eq_right hl]
        exact ih (inw_act hk hx t0 hl) (inw_act hk hx' t1 hl') (act_dil h hx.ord hS hp t0 t1 hl hl')
    · have hr' : ¬ x'.2.1.ready := fun h1 => hr (hri.1 h1)
      have hsi : sit s x'.2.1 = ∅ ↔ sit s x.2.1 = ∅ := by
        rw [h.word, N8_1Fin.sit_mv (mT_zero hd)]; exact image_eq_empty
      rw [VV_stop hk F n z hx'.ord hr' rfl, VV_stop hk F n z hx.ord hr rfl]
      by_cases hE : sit s x.2.1 = ∅
      · rw [ite_eq_left (hsi.2 hE), ite_eq_left hE]
        have h1 := arcOf_dil h (N8_1Fin.along_sub s)
        rw [ray_dil s hd'] at h1
        rw [h1]
      · have hE' : sit s x'.2.1 ≠ ∅ := fun h1 => hE (hsi.1 h1)
        rw [ite_eq_right hE', ite_eq_right hE]
        exact ih (inw_con hk hx hr hE).2 (inw_con hk hx' hr' hE').2 (con_dil h hE)

end IGBlueprint.Lib.N7_4Fin
