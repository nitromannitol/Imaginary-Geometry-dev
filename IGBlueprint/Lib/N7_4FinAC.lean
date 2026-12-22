import IGBlueprint.Lib.N7_4FinAB
import IGBlueprint.Lib.N7_4FinW
import IGBlueprint.Lib.N7_4FinO

/-!
# Node 7.4: one step of the exposure from outside

`blk`: the value in the pocket of the first line when the launch is blocked. `actv`: the value when the
second line is launched, in the reverse order of exposure.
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

/-- The ray, seen from the pocket. -/
theorem ray_match {m : Curve} {x₀ : ℝ} (hm : Line m) (hg : m ∈ Gd s) (hx : (pk s m).chart (realPt x₀) = realPt e)
    (h0 : 0 ≤ s.sign * x₀) (he : 0 ≤ s.sign * e) :
    (alongRay s).map (pkc s e m) = (alongRay s).map (aff 1 e) := by
  have hE := pkc_emb hm hg hx
  have hA : Emb (aff 1 e) := Emb.aff one_pos e
  have hL := N7_3Fin.last_alongRay s
  obtain ⟨a1, a2, a3⟩ := N7_3Fin.map_facts hL.walk.sub hE.cont
  obtain ⟨b1, b2, b3⟩ := N7_3Fin.map_facts hL.walk.sub hA.cont
  have es : ∀ y : ℝ, s.sign * (s.sign * y) = y := fun y => by rw [← mul_assoc, N7_3Fin.sign_sq, one_mul]
  have hch : ∀ z : ℝ, 0 < s.sign * z → pkc s e m (realPt z) = realPt (s.sign * tht s e m x₀ (s.sign * z) + e) := by
    intro z hz
    rw [pkc_eq hm hg hx (realPt_mem z)]
    show (pk s m).chart (aff 1 x₀ (realPt z)) = _
    rw [aff_real]
    have := (tht_real (e := e) hm hg h0 hz).1
    rwa [es] at this
  have hc0 : pkc s e m (pt 0) = realPt e := pkc_zero hm hg hx
  refine N9_4Fin.simple_eq (simple_map' hL.simple (hE.cont.mono hL.walk.sub) (hE.inj.mono hL.walk.sub))
    (simple_map' hL.simple (hA.cont.mono hL.walk.sub) (hA.inj.mono hL.walk.sub)) ?_ ?_ ?_
  · rw [a3, b3, N9_4Fin.ray_split]
    ext p
    constructor
    · rintro ⟨_, (rfl | rfl) | ⟨z, hz, rfl⟩, rfl⟩
      · exact ⟨realPt 0, .inl (.inl realPt_zero), by rw [aff_real, zero_add, hc0]⟩
      · exact ⟨pole, .inl (.inr rfl), by rw [hE.inf]; rfl⟩
      · refine ⟨realPt (s.sign * tht s e m x₀ (s.sign * z)), .inr ⟨_, ?_, rfl⟩, ?_⟩
        · show 0 < s.sign * _
          rw [es]; exact tht_pos hm hg hx h0 hz
        · rw [aff_real]; exact (hch z hz).symm
    · rintro ⟨_, (rfl | rfl) | ⟨z, hz, rfl⟩, rfl⟩
      · exact ⟨pt 0, .inl (.inl rfl), by rw [hc0, ← realPt_zero, aff_real, zero_add]⟩
      · exact ⟨pole, .inl (.inr rfl), by rw [hE.inf]; rfl⟩
      · obtain ⟨r, hr, hr'⟩ := tht_surj hm hg hx h0 he hz
        refine ⟨realPt (s.sign * r), .inr ⟨_, ?_, rfl⟩, ?_⟩
        · show 0 < s.sign * _
          rw [es]; exact hr
        · rw [hch _ (by rw [es]; exact hr), es, hr', es]; exact (aff_real e z).symm
  · rw [a1, b1, hL.walk.start, hc0, ← realPt_zero, aff_real, zero_add]
  · rw [a2, b2, hL.fin, hE.inf]; rfl

theorem ae_good_line (hk : ordinary k) (hw : w.ready) :
    ∀ᵐ m ∂(chordal k w).restrict (Gd s), Line m ∧ m ∈ Gd s := by
  rw [ae_restrict_iff' (measurableSet_gd s)]
  filter_upwards [ae_line' hk hw] with m h1 h2 using ⟨h1, h2⟩

theorem Out.fin_eq (h : Out k s w₀ g P w e) : P.finish = g (realPt e) := by
  rw [h.trv.tip, Function.comp_apply, ← realPt_zero, aff_real, zero_add]

/-- **A blocked launch.** -/
theorem blk (hk : ordinary k) (h : Out k s w₀ g P w e) (hc : (oword k s w e).cum s 0 ≤ -2)
    (F : Curve × Curve → ℝ≥0∞) (n : ℕ) : ∀ᵐ m ∂(chordal k w).restrict (Gd s),
      VV k s F (n + 1) (m.map g, xin k s P g e w m) =
        if sit s (oword k s w e) = ∅ then F (m.map g, P.join (((alongRay s).map (aff 1 e)).map g)) else
          VV k s F n (m.map g, xin k s
            (P.join (((linePiece 0 (nxt s (oword k s w e))).map (aff 1 e)).map g)) g (nxt s (oword k s w e) + e) w m) := by
  filter_upwards [ae_good_line hk h.rdy] with m ⟨hm, hgm⟩
  obtain ⟨x₀, h0, hx⟩ := exists_root hm hgm h.le
  have hi := iw_eq (w := w) hk.1 hm hgm hx
  obtain ⟨hC, -⟩ := inner_gen hk (h.low.low hk) hm hgm hx h0
  have hnr : ¬ (iw k s w e m).ready := by
    rw [hi, inner_ready hk (h.low.low hk) hm hgm hx h0]; exact not_lt.2 hc
  have hw : (xin k s P g e w m).2.1 = iw k s w e m := rfl
  rw [VV_stop hk F n _ (by rw [hw, hi]; exact hC.1) (by rw [hw]; exact hnr) rfl, hw, hi]
  obtain ⟨n1, -⟩ := inner_next (w := w) hk hm hgm hx h0 h.le
  by_cases hE : sit s (oword k s w e) = ∅
  · rw [ite_eq_left hE, ite_eq_left (n1.2 hE)]
    refine congrArg (fun c => F (m.map g, c)) ?_
    have hP := pkc_emb hm hgm hx
    have cκ : ContinuousOn (g ∘ pkc s e m) (closure half) := h.emb.cont.comp hP.cont hP.maps
    have hPκ : P.finish = (g ∘ pkc s e m) (pt 0) := by
      rw [Function.comp_apply, pkc_zero hm hgm hx, h.fin_eq]
    have hL := N7_3Fin.last_alongRay s
    have hI := inw_st0 (s := s) hC
    show arcOf (pre P (g ∘ pkc s e m) (st0 (iw k s w e m))) (alongRay s) = _
    rw [hi, (arcOf_pre cκ hPκ hI hL.walk.sub hL.walk.start).2]
    congr 1
    have h1 : arcOf (st0 (wdOf k (hin k s w m) x₀)) (alongRay s) = alongRay s := by
      show (Curve.const (pt 0)).join ((alongRay s).map (ch (st0 (wdOf k (hin k s w m) x₀)))) = _
      rw [(N17_2Chart.map_congr hL.walk.sub (ch_st0 _)).trans (map_ident _), ← hL.walk.start]
      exact N7_3Fin.const_join hL.simple
    rw [h1, ← ray_match hm hgm hx h0 h.le]
    exact (N17_2Chart.map_map isClosed_closure.isCompact isClosed_closure.isCompact hL.walk.sub hP.cont
      hP.maps h.emb.cont).symm
  · rw [ite_eq_right hE, ite_eq_right fun h1 => hE (n1.1 h1), match_conn hk h.emb.cont h.fin_eq hm hgm hx h0 h.le hC hE]

/-- A measurable form of the starting state. -/
def xinM (k : ℝ) (s : Side) (P : Curve) (g : SphereMap) (e : ℝ) (w : Word) (m : Curve) : Cst :=
  (P, iw k s w e m, bk (fillChart (bk g) ∘ pkc s e m))

theorem measurable_xinM : Measurable (xinM k s P g e w) := by
  refine measurable_const.prodMk ((measurable_iw e).prodMk (measurable_bk.comp (Measurable.of_eval fun z => ?_)))
  have h1 : Measurable fun m => pkc s e m z := by
    show Measurable fun m => fillChart (N3_2.wallChart s m) (aff 1 (lp0 s e m) z)
    refine N7_3Fin.measurable_fillChart.comp ((N3_2.measurable_wallChart s).prodMk ?_)
    have h2 : Measurable fun x : ℝ => aff 1 x z := by
      have h3 : (fun x : ℝ => aff 1 x z) = fun x : ℝ => translate (x : ℂ) z := by
        funext x; rw [translate_aff]
      rw [h3]
      exact N7_3Fin.measurable_translate z
    exact h2.comp (measurable_lp0 e)
  exact N7_3Fin.measurable_fillChart.comp (measurable_const.prodMk h1)

theorem xinM_eq (h : Out k s w₀ g P w e) {m : Curve} (hm : Line m) (hg : m ∈ Gd s) :
    xinM k s P g e w m = xin k s P g e w m := by
  obtain ⟨x₀, h0, hx⟩ := exists_root hm hg h.le
  have hP := pkc_emb hm hg hx
  refine Prod.ext ?_ (Prod.ext rfl (bk_congr fun p hp => ?_))
  · show P = P.join ((Curve.const (pt 0)).map (g ∘ pkc s e m))
    rw [const_map, Function.comp_apply, pkc_zero hm hg hx, ← h.fin_eq, N8_4Fin.join_const]
  · show fillChart (bk g) (pkc s e m p) = g (pkc s e m (ch (st0 _) p))
    rw [ch_st0 _ hp, fill_bk h.emb.cont (hP.maps hp)]
    rfl

/-- The outcome of a piece does not see how the stage is chosen. -/
theorem outS_tg {Φ : Curve → ℝ≥0∞} {V : Cst → ℝ≥0∞} {x : Cst} {a b : Stage} (ha : (x.2.1, a) ∈ Tg s)
    (hb : (x.2.1, b) ∈ Tg s) (h : a.path = b.path) : outS Φ V x a = outS Φ V x b := by
  have hS := tg_same ha hb h
  have hl : a.life = b.life := hS.1
  unfold outS
  rw [hl, h]
  by_cases hT : b.life = ⊤
  · rw [ite_eq_left hT, ite_eq_left hT]
  · rw [ite_eq_right hT, ite_eq_right hT]
    refine congrArg V (Prod.ext ?_ (Prod.ext ?_ ?_))
    · show arcOf x a.path = arcOf x b.path
      rw [h]
    · show a.reword x.2.1 a.life.toNNReal = b.reword x.2.1 b.life.toNNReal
      obtain ⟨-, -, h1, -⟩ := ha.1.2.stop_at (lt_top_iff_ne_top.2 (hl ▸ hT))
      obtain ⟨-, -, h2, -⟩ := hb.1.2.stop_at (lt_top_iff_ne_top.2 hT)
      rw [h1, h2, hl]
      have h3 : a.toDrive.realDriver = b.toDrive.realDriver := by
        funext r
        show a.W r.toNNReal = b.W r.toNNReal
        rw [hS.2.2]
      rw [h3]
    · show bk (fillChart x.2.2 ∘ a.zipChart a.life.toNNReal) = bk (fillChart x.2.2 ∘ b.zipChart b.life.toNNReal)
      rw [hl, N8_2Fin.zip_congr hS]

end IGBlueprint.Lib.N7_4Fin
