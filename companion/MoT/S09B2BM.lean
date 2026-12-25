import MoT.S09B2BL
import MoT.S03F5

/-!
# Piece 9b2b, part M: the coupling along a subsequence (`12-inward.tex` lines 44 to 70)
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical unitInterval

namespace MoT.S09B2B

open Anc Anc6 Sk09 S03F3 S03F5 S09D2 S03S2

variable {γ d : ℝ}

theorem exp_zero {u : ℕ → ℝ} (h : Tendsto u atTop atBot) : Tendsto (fun j => ENNReal.ofReal (Real.exp (u j))) atTop (𝓝 0) := by
  have := ENNReal.tendsto_ofReal (Real.tendsto_exp_atBot.comp h)
  rwa [ENNReal.ofReal_zero] at this

/-- **The coupling.** One wedge field `f`, and fields `k j` each with the law of `ofStrip H`, such that along a subsequence `k j - b j` satisfies `Close`. -/
theorem coupling (hγ : γ ∈ Ioo 0 2) {W : ℝ} (hW : γ ^ 2 / 2 ≤ W) {Ω : Type} {𝒪 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {H : Ω → Fld quantumStrip} (C : CutFuture γ (wedgeDrift γ W) 𝒪 P H) {b : ℕ → ℝ} (hb : Tendsto b atTop atTop) :
    ∃ (μ : Measure Big) (_ : IsProbabilityMeasure μ) (f : Big → HField) (k : ℕ → Big → HField) (ns : ℕ → ℕ),
      HasLawOn μ f (thickField γ W) ∧ (∀ j, Measurable (k j) ∧ μ.map (k j) = P.map fun ω => ofStrip γ (H ω)) ∧
      (∀ᵐ p ∂μ, ∀ j, GoodK γ (k j p) ∧ GrowK γ (k j p)) ∧
      ∀ᵐ p ∂μ, ∃ D B w, Close γ (f p) (fun i => shift (k (ns i) p) (-b (ns i))) D B w := by
  set d := wedgeDrift γ W with hd'
  have hd : 0 ≤ d := div_nonneg (sub_nonneg.2 hW) hγ.1.le
  have := C.prob
  have std1 : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn _
  have std2 : StandardBorelSpace (Fld outH) := LQGMetric.standardBorelSpace_distOn _
  have ne : Nonempty HField := ⟨0⟩
  have mk : AEMeasurable (fun ω => ofStrip γ (H ω)) P := (measurable_chg γ Sk08.conf_log).comp_aemeasurable C.meas
  set ρ := P.map fun ω => ofStrip γ (H ω) with hρ
  have pρ : IsProbabilityMeasure ρ := (Measure.isProbabilityMeasure_map_iff mk).2 inferInstance
  have gρ : ∀ᵐ h ∂ρ, GoodK γ h := by
    refine (ae_map_iff mk (measurableSet_goodK γ)).2 ?_
    filter_upwards [C.area, C.sect, C.left] with ω h1 h2 h3 using (goodK h1 h2 h3).1
  obtain ⟨α, pα, hα, hcut⟩ := exists_cut C
  obtain ⟨Ψ, mΨ, hΨ, hs⟩ := modes_half
  have hΨ : (gaussField hWin latH).map Ψ = mdsLaw := hΨ
  obtain ⟨T, S, -, hT, mS, -, hS, -, hlS, -, -⟩ := exists_inverse
  have mR : Measurable (restrictField outH : HField → Fld outH) := Lib.N2_3R.measurable_restrictField out_le
  have hL : ρ.map (restrictField outH) = (α.prod mixField).map fun p => glue γ d p.1 p.2 := by
    rw [← hcut]; exact AEMeasurable.map_map_of_aemeasurable mR.aemeasurable mk
  obtain ⟨g, mg, hg⟩ := glue_law ρ mR
  let V : ℕ → Bas → Fld outH := fun j x => glue γ d x.1.1 (S (paths d (b j) (smp Ψ x)).2)
  have hV := fun j => law_out (γ := γ) hd (α := α) mΨ hΨ mS hlS (b j)
  have mV : ∀ j, Measurable (V j) := fun j => (hV j).1
  let k : ℕ → Big → HField := fun j p => g (V j p.1, p.2)
  have mk' : ∀ j, Measurable (k j) := fun j => mg.comp (((mV j).comp measurable_fst).prodMk measurable_snd)
  have hj : ∀ j, (bigLaw α).map (fun p => (V j p.1, k j p)) = ρ.map fun y => (restrictField outH y, y) := fun j =>
    hg (basLaw α) (mV j) ((hV j).2.trans hL.symm)
  have mVk : ∀ j, Measurable fun p : Big => (V j p.1, k j p) := fun j => ((mV j).comp measurable_fst).prodMk (mk' j)
  have mRi : Measurable fun y : HField => (restrictField outH y, y) := mR.prodMk measurable_id
  have lk : ∀ j, (bigLaw α).map (k j) = ρ := fun j => by
    have h := congrArg (Measure.map Prod.snd) (hj j)
    rw [Measure.map_map measurable_snd (mVk j), Measure.map_map measurable_snd mRi] at h
    exact h.trans Measure.map_id
  have ek : ∀ᵐ p ∂bigLaw α, ∀ j, restrictField outH (k j p) = V j p.1 := ae_all_iff.2 fun j => by
    have mE : MeasurableSet {z : Fld outH × HField | restrictField outH z.2 = z.1} := measurableSet_eq_fun (mR.comp measurable_snd) measurable_fst
    have h1 : ∀ᵐ z ∂(ρ.map fun y => (restrictField outH y, y)), restrictField outH z.2 = z.1 :=
      (ae_map_iff mRi.aemeasurable mE).2 (ae_of_all _ fun _ => rfl)
    rw [← hj j] at h1
    exact ae_of_ae_map (mVk j).aemeasurable h1
  have gk : ∀ᵐ p ∂bigLaw α, ∀ j, GoodK γ (k j p) := ae_all_iff.2 fun j => by
    have h1 := gρ
    rw [← lk j] at h1
    exact ae_of_ae_map (mk' j).aemeasurable h1
  have pT : ∀ᵐ x ∂basLaw α, ∀ j, (paths d (b j) (smp Ψ x)).2 ∈ T := ae_all_iff.2 fun j => by
    have : IsProbabilityMeasure mixPaths := by unfold mixPaths; infer_instance
    have m2 : MeasurePreserving (paths d (b j)) ((α.prod twoSided).prod mdsLaw) (α.prod mixPaths) := ⟨measurable_paths d (b j), law_paths hd (b j) α⟩
    exact (m2.comp (bas_smp α mΨ hΨ)).quasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_snd.ae hT)
  have up : ∀ {p : Bas → Prop}, (∀ᵐ x ∂basLaw α, p x) → ∀ᵐ x ∂bigLaw α, p x.1 := fun h => (big_fst α).quasiMeasurePreserving.ae h
  have nice := up (ae_nice hγ hW hα hs)
  have ident : ∀ᵐ p ∂bigLaw α, ∀ j, restrictField outH (k j p) =
      restrictField outH (dl γ (Real.exp (-tim d (b j) (smp Ψ p.1).1)) (wf γ d p.1.1.2 p.1.2)) +
        regular outH fun z => lvl (b j) p.1.1.1 + cor d (b j) (smp Ψ p.1) z := by
    filter_upwards [ek, nice, up pT] with p h1 h2 h3 j
    rw [h1 j]
    exact h2.glue_eq (b j) (hS _ (h3 j))
  obtain ⟨fm, mfm, hfm⟩ := exists_wf γ d α
  have mt : ∀ j, Measurable fun p : Big => Real.exp (-tim d (b j) (smp Ψ p.1).1 / 2) := fun j =>
    (((measurable_tim d (b j)).comp (measurable_fst.comp (measurable_fst : Measurable (Prod.fst : Big → Bas)))).neg.div_const 2).exp
  have mb : ∀ j, Measurable fun p : Big => bdd (pr d (b j) (smp Ψ p.1)) := fun j =>
    measurable_bdd.comp ((measurable_pr d (b j)).comp ((bas_smp α mΨ hΨ).measurable.comp measurable_fst))
  have far : ∀ᵐ p ∂bigLaw α, Tendsto (fun j => -tim d (b j) (smp Ψ p.1).1 / 2) atTop atBot := nice.mono fun p h =>
    (tendsto_neg_atTop_atBot.comp (h.tim_far hb)).atBot_div_const two_pos
  have mB : MeasurableSet (Metric.closedBall (0 : ℂ) (Real.exp 1)) := Metric.isClosed_closedBall.measurableSet
  have mA : Measurable fun h : HField => qArea γ h (Metric.closedBall 0 (Real.exp 1)) := S05M4.measurable_area γ hWin mB
  have t1 : TightSmall (bigLaw α) (fun j p => qArea γ (k j p) (Metric.closedBall 0 (Real.exp 1))) fun j _ => ENNReal.ofReal (Real.exp (γ * -b j)) :=
    { measC := fun j => mA.comp (mk' j)
      law := fun i j => by
        have h : ∀ j, (bigLaw α).map (fun p => qArea γ (k j p) (Metric.closedBall 0 (Real.exp 1))) = ρ.map fun h => qArea γ h (Metric.closedBall 0 (Real.exp 1)) :=
          fun j => by rw [← lk j, Measure.map_map mA (mk' j)]; rfl
        rw [h, h]
      fin := fun j => gk.mono fun p h => (h j).fin
      measZ := fun _ => measurable_const
      zero := ae_of_all _ fun _ => exp_zero ((tendsto_neg_atTop_atBot.comp hb).const_mul_atBot hγ.1) }
  have t2 : TightSmall (bigLaw α) (fun j p => ENNReal.ofReal (Real.exp (γ * bdd (pr d (b j) (smp Ψ p.1)))))
      fun j p => qArea γ (fm p.1) (Metric.ball 0 (Real.exp (-tim d (b j) (smp Ψ p.1).1 / 2))) :=
    { measC := fun j => ((mb j).const_mul γ).exp.ennreal_ofReal
      law := fun i j => law_pr mΨ hΨ (F := fun q => ENNReal.ofReal (Real.exp (γ * bdd q))) (measurable_bdd.const_mul γ).exp.ennreal_ofReal (b i) (b j)
      fin := fun _ => ae_of_all _ fun _ => ENNReal.ofReal_lt_top
      measZ := fun j => measurable_ball2.comp ((((S03A2M.choice_borel γ).1 hWin).1.comp (mfm.comp measurable_fst)).prodMk (mt j))
      zero := by
        filter_upwards [nice, up hfm, far] with p h1 h2 h3
        rw [← h2]
        exact h1.grows.zero.comp (tendsto_nhdsWithin_iff.2 ⟨Real.tendsto_exp_atBot.comp h3, Eventually.of_forall fun _ => Real.exp_pos _⟩) }
  have t3 : TightSmall (bigLaw α) (fun j p => ENNReal.ofReal (bdd (pr d (b j) (smp Ψ p.1))))
      fun j p => ENNReal.ofReal (Real.exp (-tim d (b j) (smp Ψ p.1).1 / 2)) :=
    { measC := fun j => (mb j).ennreal_ofReal
      law := fun i j => law_pr mΨ hΨ (F := fun q => ENNReal.ofReal (bdd q)) measurable_bdd.ennreal_ofReal (b i) (b j)
      fin := fun _ => ae_of_all _ fun _ => ENNReal.ofReal_lt_top
      measZ := fun j => (mt j).ennreal_ofReal
      zero := far.mono fun p h => exp_zero h }
  obtain ⟨ns, hn, hlim⟩ := three_sub t1 t2 t3
  have mw := (bas_wedge α).comp (big_fst α)
  have lw := S04L4.firstHit_law γ Lat.strip d
  refine ⟨bigLaw α, inferInstance, fun p => wf γ d p.1.1.2 p.1.2, k, ns, ⟨?_, ?_⟩, fun j => ⟨mk' j, lk j⟩, ?_, ?_⟩
  · exact (lw.1.comp_quasiMeasurePreserving mw.quasiMeasurePreserving : AEMeasurable _ (bigLaw α))
  · have h1 : AEMeasurable (fun p : TwoSided × HField => radField γ (firstHit 2 d p.1) p.2) ((bigLaw α).map fun p : Big => (p.1.1.2, p.1.2)) := by
      rw [show (bigLaw α).map (fun p : Big => (p.1.1.2, p.1.2)) = fieldSample hWin latH from mw.map_eq]; exact lw.1
    have h2 := AEMeasurable.map_map_of_aemeasurable h1 mw.measurable.aemeasurable
    rw [show (bigLaw α).map (fun p : Big => (p.1.1.2, p.1.2)) = fieldSample hWin latH from mw.map_eq] at h2
    exact h2.symm
  · filter_upwards [gk, nice, ident] with p h1 h2 h3 j
    exact ⟨h1 j, h2.growK hγ (h1 j) (h3 j)⟩
  · filter_upwards [gk, nice, ident, hlim, up hfm] with p h1 h2 h3 h4 h5
    refine ⟨_, _, _, h2.close (hb.comp hn.tendsto_atTop) (fun i => h1 (ns i)) (fun i => h3 (ns i)) h4.1 ?_ h4.2.2⟩
    have h6 := h4.2.1
    rw [← h5] at h6
    exact h6

end MoT.S09B2B
