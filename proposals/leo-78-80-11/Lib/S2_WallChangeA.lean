import IGBlueprint.Lib.S2_N11_4ProtectedStroke
import IGBlueprint.Lib.S2_N11_4ProtectedDepart
import IGBlueprint.Lib.N9_4FinStat
import IGBlueprint.Lib.N9_3FinBetween
import IGBlueprint.Lib.N13_1FinFrame
import IGBlueprint.Lib.N37_3Opening
import IGBlueprint.Lib.S2_N11_4TransitionW
import IGBlueprint.Lib.S2_N11_4Repaired

section
/-!
# The redrawn chord of 11.4: from the chords after the departures to the chord

The redrawn chord is read at the first hit of `w` of the first box. A set of records which the chord
does not charge after almost any departure is not charged by the chord on the test. This uses the
domain Markov property at the first hit and the measurable reading of the middle. No comparison of the
redrawn chord with another chord enters.
-/

set_option autoImplicit false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.R11w.Redrawn

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N11_4Protected
open IGBlueprint.Lib.N11_4Gate IGBlueprint.Lib.N11_4ProtectedStroke

noncomputable section

section

variable (k : ℝ) (J₀ J₁ : Junction) (d₀ : ChordData) (c : Side → Curve) (D₀ D₁ : ℝ)

/- A zoomed map is again a good map. -/
theorem good_zoom_up {d : ChordData} (hd : d.good) (e : End) (h : ℝ) : (zoomData e h d).good := by
  set a : ℝ := Real.exp (-(e.sign * h)) with ha'
  have ha : 0 < a := Real.exp_pos _
  obtain ⟨hr, ⟨⟨hhalf, hreg, hbij, hcont, hdiff⟩, hext⟩, hsub⟩ := hd
  have D := extended_dil ha
  have hc : Continuous (dilation a) := N17_2Rev.continuous_dilation ha
  have mono : d.f '' half ⊆ half := hsub
  have img : (dilation a ∘ d.f) '' half = dilation a '' (d.f '' half) := image_comp _ _ _
  have inj : InjOn (dilation a) half := D.1.2.2.1.injOn
  have maps : MapsTo (dilation a) half half := D.1.2.2.1.mapsTo
  change d.w.ready ∧ Extended (dilation a ∘ d.f) half ((dilation a ∘ d.f) '' half) ∧
    (dilation a ∘ d.f) '' half ⊆ half
  have sub' : (dilation a ∘ d.f) '' half ⊆ half := by
    rw [img]
    exact (image_mono mono).trans maps.image_subset
  refine ⟨hr, ⟨⟨hhalf, ?_, ?_, hc.comp_continuousOn hcont, ?_⟩, hc.comp_continuousOn hext⟩, sub'⟩
  · have haC : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
    have hdh : dilation a = (Homeomorph.mulLeft₀ (a : ℂ) haC).onePointCongr := by
      funext q
      induction q using OnePoint.rec <;> rfl
    refine ⟨?_, hhalf.2.image _ (hc.comp_continuousOn hcont)⟩
    rw [img, hdh]
    exact (Homeomorph.mulLeft₀ (a : ℂ) haC).onePointCongr.isOpenMap _ hreg.1
  · exact (inj.mono mono |>.comp hbij.injOn hbij.mapsTo).bijOn_image
  · intro z hz hp
    have hfz : d.f (pt z) ∈ half := hsub (mem_image_of_mem _ hz)
    have hne : d.f (pt z) ≠ pole := fun h => N15_1.pole_notMem_half (h ▸ hfz)
    have e1 : localCoord (dilation a ∘ d.f) =ᶠ[𝓝 z] fun w => (a : ℂ) * localCoord d.f w := by
      have hU : {w : ℂ | pt w ∈ half} ∈ 𝓝 z :=
        (hhalf.1.preimage OnePoint.continuous_coe).mem_nhds hz
      filter_upwards [hU] with w hw
      have hfw : d.f (pt w) ∈ half := hsub (mem_image_of_mem _ hw)
      obtain ⟨y, -, hy⟩ := hfw
      show value (dilation a (d.f (pt w))) = (a : ℂ) * value (d.f (pt w))
      rw [← hy]
      rfl
    exact ((hdiff z hz hne).const_mul _).congr_of_eventuallyEq e1

/-- After almost every departure the redrawn chord `d₀`, with the shields `c`, satisfies the hypotheses of the
middle statement. -/
def RedrawnMiddle (r₀ r₁ : Side → ℝ) (ρ : Side → Sph → ℝ) (N₀ : ℕ) (B₀ : ℝ) : Prop :=
  ∀ᵐ u ∂fr k J₀ d₀ D₀, (xm k J₀ d₀ c D₀ D₁ u).OK J₀ J₁ .redraw r₀ r₁ ρ N₀ B₀

end

/-- The redrawn chord is read on the test `E` at the first hit of `w`: then an arc of the middle follows, and the
record `R` is the crossing followed by that arc. -/
def ReadUpR (k : ℝ) (J₀ J₁ : Junction) (d₀ : ChordData) (c : Side → Curve) (D₀ D₁ : ℝ) (Pc : Measure Curve)
    (E : Set Curve) (R : Curve → Curve) : Prop :=
  ∀ᵐ x ∂Pc, x ∈ E →
    let w := zoomEnd J₀.e (h₀ J₀ D₀) x
    let u := (box₀ J₀).box.toW w
    let μ := zoomEnd J₀.e (-(h₀ J₀ D₀)) ((box₀ J₀).box.fromW w)
    w ∈ (box₀ J₀).startEvent ∧ ∃ m, (xm k J₀ d₀ c D₀ D₁ u).Arc J₀ J₁ .redraw m ∧ m.Prefix μ ∧
      R x = (zoomEnd J₀.e (-(h₀ J₀ D₀)) ((box₀ J₀).box.crossing u)).join m

/-- The measurable reading of the middle of the redrawn chord. -/
structure ReadingR (k : ℝ) (J₀ J₁ : Junction) (r₀ r₁ : Side → ℝ) (ρ : Side → Sph → ℝ) (N₀ : ℕ) (B₀ : ℝ)
    (rd phys : ((ℝ × ℝ) × Key) × Curve → Curve) (Kp : Set (((ℝ × ℝ) × Key) × Curve)) : Prop where
  meas_rd : Measurable rd
  meas_phys : Measurable phys
  meas_Kp : MeasurableSet Kp
  arc : ∀ x : MidChord, x.OK J₀ J₁ .redraw r₀ r₁ ρ N₀ B₀ → ∀ m, x.Arc J₀ J₁ .redraw m →
    (x.record J₀ .redraw, m) ∈ Kp ∧ phys (x.record J₀ .redraw, rd (x.record J₀ .redraw, m)) = m
  pre : ∀ x : MidChord, x.OK J₀ J₁ .redraw r₀ r₁ ρ N₀ B₀ → ∀ m, (x.record J₀ .redraw, m) ∈ Kp →
    (phys (x.record J₀ .redraw, rd (x.record J₀ .redraw, m))).Prefix m
  ae : ∀ x : MidChord, x.OK J₀ J₁ .redraw r₀ r₁ ρ N₀ B₀ → ∀ᵐ m ∂(x.d.law k),
    (x.record J₀ .redraw, m) ∈ Kp → x.Arc J₀ J₁ .redraw (phys (x.record J₀ .redraw, rd (x.record J₀ .redraw, m)))
  stop : ∀ x : MidChord, x.OK J₀ J₁ .redraw r₀ r₁ ρ N₀ B₀ → ∀ m c, x.Arc J₀ J₁ .redraw m → m.Prefix c →
    (x.record J₀ .redraw, c) ∈ Kp ∧ rd (x.record J₀ .redraw, c) = rd (x.record J₀ .redraw, m)

/-- **The redrawn side.** The records of the tube test are carried by a measurable set, and a set of
records which the redrawn chord does not charge after almost any departure is not charged on the test. -/
theorem read_up {k : ℝ} (hk : ordinary k) {J₀ J₁ : Junction} {d₀ : ChordData} (hd₀ : d₀.good)
    (hl₀ : d₀.w.legal) (hla : d₀.launch = pt 0) (hgo : d₀.goal = pole) (hbot : J₀.e = .bottom) {c : Side → Curve}
    {D₀ D₁ : ℝ} {r₀ r₁ : Side → ℝ}
    {ρ : Side → Sph → ℝ} {N₀ : ℕ} {B₀ : ℝ} (S : RedrawnMiddle k J₀ J₁ d₀ c D₀ D₁ r₀ r₁ ρ N₀ B₀)
    (hE : (box₀ J₀).box.valid) (hmK : MeasurableSet (box₀ J₀).K) (hArcs : N11_3Fin.Arcs (box₀ J₀).box.w {c | (box₀ J₀).front c})
    (rdm physm : ((ℝ × ℝ) × Key) × Curve → Curve) (Kpm : Set (((ℝ × ℝ) × Key) × Curve))
    (M : ReadingR k J₀ J₁ r₀ r₁ ρ N₀ B₀ rdm physm Kpm)
    {Pc : Measure Curve} (hPc : d₀.law k = Pc) {E : Set Curve} {Rc : Curve → Curve}
    (up : ReadUpR k J₀ J₁ d₀ c D₀ D₁ Pc E Rc) (mE : MeasurableSet E) :
    (∃ Rec : Set Curve, MeasurableSet Rec ∧ (∀ r ∈ Rec, ∃ x ∈ E, Rc x = r) ∧ Pc (E ∩ Rc ⁻¹' Recᶜ) = 0) ∧
      ∀ Z : Set Curve, MeasurableSet Z →
        (∀ᵐ u ∂fr k J₀ d₀ D₀, (box₀ J₀).box.crossing u ∈ (box₀ J₀).K →
          (sd k J₀ d₀ D₀ u).law k {μ | ∃ m, (xm k J₀ d₀ c D₀ D₁ u).Arc J₀ J₁ .redraw m ∧ m.Prefix μ ∧
            (zoomEnd J₀.e (-(h₀ J₀ D₀)) ((box₀ J₀).box.crossing u)).join m ∈ Z} = 0) →
        Pc (E ∩ Rc ⁻¹' Z) = 0 := by
  set F := box₀ J₀ with hFd
  set d := dz J₀ d₀ D₀ with hd
  have dgood : d.good := good_zoom_up hd₀ _ _
  have : IsProbabilityMeasure (d.law k) := law_prob hk dgood
  have hfin : IsFiniteMeasure Pc := by rw [← hPc]; have := law_prob hk hd₀; infer_instance
  have dlaw : d.law k = Pc.map (zoomEnd J₀.e (h₀ J₀ D₀)) := by
    rw [← hPc]; exact zoom_law' hk hd₀ _ _
  have mF : MeasurableSet {c : Curve | F.front c} := hArcs.meas
  have mW : Measurable F.box.toW := N11_3Fin.meas_toW hE
  have mFr : Measurable F.box.fromW := N11_3Fin.meas_fromW hE
  have mcr : Measurable F.box.crossing := N11_3Fin.meas_crossing hE
  have mstart : MeasurableSet F.startEvent := mF.preimage mW
  set zc : Curve → (ℝ × ℝ) × Key := fun cr => ((D₀, D₁), c, cr) with hzc
  have mzc : Measurable zc := measurable_const.prodMk (measurable_const.prodMk measurable_id)
  set ι : Curve → Curve := zoomEnd J₀.e (-(h₀ J₀ D₀)) with hι
  have mι : Measurable ι := meas_zoom _ _
  set x : Curve → MidChord := xm k J₀ d₀ c D₀ D₁ with hx
  have xrec : ∀ u, (x u).record J₀ .redraw = zc (F.box.crossing u) := by
    intro u
    show ((D₀, D₁), c, F.box.crossing (zoomEnd J₀.e (h₀ J₀ D₀) (zoomEnd J₀.e (-(h₀ J₀ D₀)) u))) = _
    rw [zoom_neg_cancel]
  set zoom₀ : Curve → Curve := zoomEnd J₀.e (h₀ J₀ D₀) with hz0
  have mz0 : Measurable zoom₀ := meas_zoom _ _
  have h0 : d.launch ∉ F.box.w := by
    have e : d.launch = pt 0 := by
      change dilation (Real.exp (-(J₀.e.sign * h₀ J₀ D₀))) d₀.launch = pt 0
      rw [hla]
      change pt ((Real.exp (-(J₀.e.sign * h₀ J₀ D₀)) : ℂ) * 0) = pt 0
      rw [mul_zero]
    rw [e]
    rintro ⟨z, ⟨hz, -⟩, h⟩
    exact N15_1.pt_notMem_half (z := 0) rfl (hE.2.2 ⟨z, hz, h⟩)
  have hg : d.goal ∉ F.box.w := by
    have e : d.goal = pole := by
      change dilation (Real.exp (-(J₀.e.sign * h₀ J₀ D₀))) d₀.goal = pole
      rw [hgo]
      rfl
    rw [e]
    rintro ⟨z, ⟨hz, -⟩, h⟩
    exact N15_1.pole_notMem_half (hE.2.2 ⟨z, hz, h⟩)
  have : IsFiniteMeasure (splitW F d k) := by unfold splitW; infer_instance
  have : IsFiniteMeasure (fr k J₀ d₀ D₀) := by
    show IsFiniteMeasure (((d.law k).restrict F.startEvent).map F.box.toW)
    infer_instance
  have : Nonempty Curve := ⟨Curve.ofFun fun _ => pt 0⟩
  set L₀ := (splitW F d k).condKernel with hL₀
  have hsplit₀ : splitW F d k = fr k J₀ d₀ D₀ ⊗ₘ L₀ := by
    rw [show fr k J₀ d₀ D₀ = (splitW F d k).fst from (Measure.fst_map_prodMk mW mFr).symm]
    exact ((splitW F d k).disintegrate L₀).symm
  have gate : ∀ᵐ u ∂fr k J₀ d₀ D₀, L₀ u = (gateData k d F.box.w u).law k ∧
      (sd k J₀ d₀ D₀ u).law k = ((gateData k d F.box.w u).law k).map ι := by
    have := first_markov hk dgood (show d.w.legal from hl₀) (F := F) hE hArcs h0 hg L₀ hsplit₀
    exact this.mono fun u hu => ⟨hu.1, zoom_law' hk hu.2.1 J₀.e (-(h₀ J₀ D₀))⟩
  -- the reading of the record of one chord
  obtain ⟨rcd, hrcd⟩ : ∃ f : Curve → Curve → Curve,
      ∀ cr μ, f cr μ = (ι cr).join (physm (zc cr, rdm (zc cr, μ))) := ⟨_, fun _ _ => rfl⟩
  have mrd : Measurable fun q : Curve × Curve => rdm (zc q.1, q.2) :=
    M.meas_rd.comp ((mzc.comp measurable_fst).prodMk measurable_snd)
  have mrec : Measurable fun q : Curve × Curve => rcd q.1 q.2 := by
    rw [show (fun q : Curve × Curve => rcd q.1 q.2) =
      fun q => (ι q.1).join (physm (zc q.1, rdm (zc q.1, q.2))) from funext fun q => hrcd q.1 q.2]
    exact CurveMeas.measurable_join.comp ((mι.comp measurable_fst).prodMk
      (M.meas_phys.comp ((mzc.comp measurable_fst).prodMk mrd)))
  have mpair : Measurable fun w => (F.box.toW w, F.box.fromW w) := mW.prodMk mFr
  have transferW : ∀ {P : Curve → Prop}, (∀ᵐ w ∂(d.law k).restrict F.startEvent, P w) →
      ∀ᵐ y ∂Pc, zoom₀ y ∈ F.startEvent → P (zoom₀ y) := by
    intro P h
    rw [ae_restrict_iff' mstart, dlaw] at h
    exact ae_of_ae_map mz0.aemeasurable h
  have hokx : ∀ᵐ y ∂Pc, zoom₀ y ∈ F.startEvent →
      (x (F.box.toW (zoom₀ y))).OK J₀ J₁ .redraw r₀ r₁ ρ N₀ B₀ := by
    refine transferW (P := fun w => (x (F.box.toW w)).OK J₀ J₁ .redraw r₀ r₁ ρ N₀ B₀) ?_
    exact ae_of_ae_map mW.aemeasurable S
  obtain ⟨Rt, hRt⟩ : ∃ f : Curve → Curve, ∀ y, f y =
      rcd (F.box.crossing (F.box.toW (zoom₀ y))) (ι (F.box.fromW (zoom₀ y))) := ⟨_, fun _ => rfl⟩
  have mRt : Measurable Rt := by
    rw [funext hRt]
    exact mrec.comp ((mcr.comp (mW.comp mz0)).prodMk (mι.comp (mFr.comp mz0)))
  have hup : ∀ᵐ y ∂Pc, y ∈ E → Rt y = Rc y ∧ zoom₀ y ∈ F.startEvent ∧
      F.box.crossing (F.box.toW (zoom₀ y)) ∈ F.K ∧
      (zc (F.box.crossing (F.box.toW (zoom₀ y))), ι (F.box.fromW (zoom₀ y))) ∈ Kpm := by
    filter_upwards [up, hokx] with y h1 h2 hyE
    obtain ⟨hw, m, hArc, hpre, hR⟩ := h1 hyE
    set u := F.box.toW (zoom₀ y) with hu
    have ok : (x u).OK J₀ J₁ .redraw r₀ r₁ ρ N₀ B₀ := h2 hw
    have a1 := M.arc _ ok m hArc
    have a2 := M.stop _ ok m _ hArc hpre
    rw [xrec] at a1 a2
    refine ⟨?_, hw, hw.2.2.1, a2.1⟩
    have e1 : (ι (F.box.crossing u)).join m = Rc y := hR.symm
    have e2 : rdm (zc (F.box.crossing u), ι (F.box.fromW (zoom₀ y))) = rdm (zc (F.box.crossing u), m) := a2.2
    rw [hRt, ← hu, hrcd]
    show (ι (F.box.crossing u)).join (physm (zc (F.box.crossing u),
      rdm (zc (F.box.crossing u), ι (F.box.fromW (zoom₀ y))))) = Rc y
    rw [e2, a1.2, e1]
  refine ⟨?_, fun Z mZ h => ?_⟩
  · obtain ⟨E₁, hE₁⟩ : ∃ S : Set Curve, S = E \ toMeasurable Pc {y | y ∈ E ∧ Rt y ≠ Rc y} := ⟨_, rfl⟩
    have mE₁ : MeasurableSet E₁ := by
      rw [hE₁]
      exact mE.diff (measurableSet_toMeasurable _ _)
    have hE₁R : ∀ y ∈ E₁, y ∈ E ∧ Rc y = Rt y := fun y hy => by
      rw [hE₁] at hy
      refine ⟨hy.1, ?_⟩
      by_contra h
      exact hy.2 (subset_toMeasurable _ _ ⟨hy.1, Ne.symm h⟩)
    obtain ⟨Rec, mRec, hRec, hRec0⟩ := fibre_rec Pc mRt mE₁
    have hnull : Pc (toMeasurable Pc {y | y ∈ E ∧ Rt y ≠ Rc y}) = 0 := by
      rw [measure_toMeasurable]
      refine measure_eq_zero_iff_ae_notMem.2 ?_
      filter_upwards [hup] with y hy h
      exact h.2 (hy h.1).1
    have hRecR : ∀ r ∈ Rec, ∃ x ∈ E, Rc x = r := fun r hr => by
      obtain ⟨x, hx, hxr⟩ := hRec r hr
      exact ⟨x, (hE₁R x hx).1, by rw [(hE₁R x hx).2, hxr]⟩
    refine ⟨Rec, mRec, hRecR, ?_⟩
    refine measure_mono_null (t := (E₁ ∩ Rt ⁻¹' Recᶜ) ∪ toMeasurable Pc {y | y ∈ E ∧ Rt y ≠ Rc y}) ?_
      (measure_union_null hRec0 hnull)
    rintro y ⟨hyE, hy⟩
    by_cases h : y ∈ toMeasurable Pc {y | y ∈ E ∧ Rt y ≠ Rc y}
    · exact Or.inr h
    · have h1 : y ∈ E₁ := by rw [hE₁]; exact ⟨hyE, h⟩
      exact Or.inl ⟨h1, fun h2 => hy (show Rc y ∈ Rec by rw [(hE₁R y h1).2]; exact h2)⟩
  · have mK : MeasurableSet F.K := hmK
    set W : Set (Curve × Curve) := {q | F.box.crossing q.1 ∈ F.K ∧ (zc (F.box.crossing q.1), ι q.2) ∈ Kpm ∧
      rcd (F.box.crossing q.1) (ι q.2) ∈ Z} with hW
    have m1 : Measurable fun q : Curve × Curve => F.box.crossing q.1 := mcr.comp measurable_fst
    have m2 : Measurable fun q : Curve × Curve => ι q.2 := mι.comp measurable_snd
    have mWs : MeasurableSet W :=
      (mK.preimage m1).inter ((M.meas_Kp.preimage ((mzc.comp m1).prodMk m2)).inter
        (mZ.preimage (mrec.comp (m1.prodMk m2))))
    have zero : splitW F d k W = 0 := by
      rw [hsplit₀, Measure.compProd_apply mWs]
      refine (lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left mWs)).2 ?_
      filter_upwards [h, gate, S] with u hu hgate hm
      show L₀ u (Prod.mk u ⁻¹' W) = 0
      by_cases hK : F.box.crossing u ∈ F.K
      swap
      · refine measure_mono_null (t := ∅) (fun v hv => ?_) measure_empty
        exact hK hv.1
      have ok : (x u).OK J₀ J₁ .redraw r₀ r₁ ρ N₀ B₀ := hm
      set V : Set Curve := {μ | (zc (F.box.crossing u), μ) ∈ Kpm ∧ rcd (F.box.crossing u) μ ∈ Z} with hV
      have mV : MeasurableSet V := (M.meas_Kp.preimage measurable_prodMk_left).inter
        (mZ.preimage (mrec.comp measurable_prodMk_left))
      have e : Prod.mk u ⁻¹' W = ι ⁻¹' V := by
        ext v
        exact ⟨fun hv => hv.2, fun hv => ⟨hK, hv⟩⟩
      have ed : (x u).d = sd k J₀ d₀ D₀ u := rfl
      rw [e, hgate.1, ← Measure.map_apply mι mV, ← hgate.2]
      refine measure_mono_null_ae ?_ (hu hK)
      have hae := M.ae _ ok
      rw [ed] at hae
      filter_upwards [hae] with μ ha hμ
      obtain ⟨hK', hZ'⟩ := hμ
      rw [← xrec] at hK'
      refine ⟨_, ha hK', M.pre _ ok μ hK', ?_⟩
      rw [hrcd] at hZ'
      rw [xrec]
      exact hZ'
    have le : Pc (E ∩ Rc ⁻¹' Z) ≤ splitW F d k W := by
      have e : splitW F d k W = Pc {y | zoom₀ y ∈ F.startEvent ∧
          (F.box.toW (zoom₀ y), F.box.fromW (zoom₀ y)) ∈ W} := by
        unfold splitW
        rw [Measure.map_apply mpair mWs, Measure.restrict_apply' mstart, dlaw]
        refine (zoomEquiv J₀.e (h₀ J₀ D₀)).map_apply _ |>.trans ?_
        congr 1
        ext y
        exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩
      rw [e]
      refine measure_mono_ae ?_
      filter_upwards [hup] with y h2 hy
      obtain ⟨hyE, hyZ⟩ := hy
      obtain ⟨e1, hw, hK, hKp⟩ := h2 hyE
      have hm : Rt y ∈ Z := by rw [e1]; exact hyZ
      rw [hRt] at hm
      exact ⟨hw, hK, hKp, hm⟩
    exact le_antisymm (le.trans (le_of_eq zero)) bot_le

end

end IGBlueprint.R11w.Redrawn
end

section
/-!
# The redrawn chord of 11.4: the data of one pair of shields

`redrawn_data` takes the departure statement (for the box only, at the shape `free`), the middle
statement (for the reading of the record) and one named statement on the redrawn chord and its two
shields (`RedrawPieces`), and returns for each pair of shields of the test the data which the comparison
with the protected chord may use. No departure or arrival comparison of the redrawn chord enters.
-/

set_option autoImplicit false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.unusedVariables false

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.R11w.Redrawn

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N11_4Protected
open IGBlueprint.Lib.N11_4Gate IGBlueprint.Lib.N11_4ProtectedStroke

noncomputable section

/-- The admissibility of the statement `redraw_record` (no condition on unused shield labels). -/
def Admissible0 (p : Profile) (L : ℝ) (A : Scheme) : Prop :=
  (∀ e, (A e).valid p e L) ∧ ∀ e, Modelled (A e) p e L

/-- The tube test is an event. -/
theorem meas_mTest {p : Profile} {L : ℝ} {A : Scheme} (hA : Admissible0 p L A) (C : Copy A) (D : ℝ)
    (out : Bool) : MeasurableSet (C.mTest L D out false) := by
  have h : ∀ e : End, MeasurableSet {x : Curve | (C.label out e).fits e (C.height L D out e) false x} := by
    intro e
    have m : MeasurableSet {c : Curve | (C.label out e).uses e false c} :=
      (((hA.1 e).1 (if out then C.j e else C.i e)).2.2.2.2.1).1
    exact m.preimage (meas_zoom e (C.height L D out e))
  have e0 : C.mTest L D out false = {x : Curve | Middle x} ∩
      ({x | (C.label out .bottom).fits .bottom (C.height L D out .bottom) false x} ∩
        {x | (C.label out .top).fits .top (C.height L D out .top) false x}) := by
    ext x
    exact ⟨fun hx => ⟨hx.1, hx.2 .bottom, hx.2 .top⟩, fun hx => ⟨hx.1, fun e => by
      cases e
      exacts [hx.2.1, hx.2.2]⟩⟩
  rw [e0]
  exact N9_4Fin.measurableSet_middle.inter ((h .bottom).inter (h .top))

/-- The data of the redrawn chord between the shields `S`. -/
def redrawData (k : ℝ) (p : Profile) (S : Shields) : ChordData :=
  ⟨.adjacent (p.redrawWeight k .left) (p.redrawWeight k .right), betweenChart S.1 S.2⟩

theorem redrawData_law (k : ℝ) (p : Profile) (S : Shields) : (redrawData k p S).law k = p.redraw k S := rfl

/-- The two shields, as the flanks of the chord. -/
def flanks (w : Walks) : Side → Curve := fun s => s.select (shields w).1 (shields w).2

/-- The redrawn chord between usable shields is a chord of the kind the domain Markov property takes: it is good,
its word is legal, it starts at `0` and it ends at infinity. -/
theorem redraw_good {k : ℝ} (hk : ordinary k) {p : Profile} (hp : p.valid) {S : Shields} (hS : usable S) :
    (redrawData k p S).good ∧ (redrawData k p S).w.legal ∧ (redrawData k p S).launch = pt 0 ∧
      (redrawData k p S).goal = pole := by
  have hw : ∀ s, -2 < p.redrawWeight k s := by
    intro s
    unfold Profile.redrawWeight
    split_ifs with h
    · unfold avoid
      linarith [hk.1]
    · refine hp.2 fun e => h (Or.inl e)
  have B := IGBlueprint.Lib.N13_1Fin.btw_of_usable hS
  have T := B.emb.strip B.zero
  have ready : (Word.adjacent (p.redrawWeight k .left) (p.redrawWeight k .right)).ready :=
    IGBlueprint.Lib.N37_3.adjacent_ready (hw _) (hw _)
  refine ⟨⟨ready, T.1.1, B.emb.up.image_subset⟩, ⟨ready.1, ?_⟩, B.zero, B.emb.inf⟩
  intro s r hr
  have h0 : ∀ i : Fin ((Word.adjacent (p.redrawWeight k .left) (p.redrawWeight k .right)).atSide s).length,
      ((Word.adjacent (p.redrawWeight k .left) (p.redrawWeight k .right)).atSide s).get i =
        (0, p.redrawWeight k s) := by
    intro i
    cases s <;> exact List.mem_singleton.1 (List.get_mem _ i)
  have len : ((Word.adjacent (p.redrawWeight k .left) (p.redrawWeight k .right)).atSide s).length = 1 := by
    cases s <;> rfl
  show -2 < (Word.adjacent (p.redrawWeight k .left) (p.redrawWeight k .right)).cum s r
  unfold Word.cum
  dsimp only
  simp only [h0, abs_zero, if_pos hr, Finset.sum_const, Finset.card_univ, Fintype.card_fin, len, one_smul]
  exact hw s

/-- NAMED STATEMENT on the redrawn chord between the shields of the test: after almost every departure it satisfies
the hypotheses of the middle statement, and on the tube test it is read at the first hit of `w` of the first box. -/
def RedrawPieces (k : ℝ) (p : Profile) : Prop :=
  ∀ᶠ L : ℝ in atTop, ∀ A : Scheme, Admissible0 p L A → ∀ J₀ J₁ : Junction,
    MidChord.Ends J₀ J₁ → J₀.e = .bottom → J₁.e = .top → J₀.p = p → J₀.L = L → J₀.A = A .bottom → J₁.A = A .top →
    ∃ Dmin : ℝ, ∀ C : Copy A, C.compatible → ∀ D : ℝ, p.clearEnds (D - 40*L) → ∀ out, ∀ D₀ D₁ : ℝ,
      Dmin ≤ D₀ → Dmin ≤ D₁ →
      C.label out .bottom = J₀.A.mid J₀.i → C.label out .top = J₁.A.mid J₁.i →
      C.height L D out .bottom = h₀ J₀ D₀ → C.height L D out .top = h₁ J₁ D₁ →
      ∀ w ∈ C.wTest p L D,
        ∃ (r₀ r₁ : Side → ℝ) (ρ : Side → Sph → ℝ) (N₀ : ℕ) (B₀ : ℝ),
          (∀ s, -2 < r₀ s) ∧ (∀ s, -2 < r₁ s) ∧ (∀ s, Measurable (ρ s)) ∧
          RedrawnMiddle k J₀ J₁ (redrawData k p (shields w)) (flanks w) D₀ D₁ r₀ r₁ ρ N₀ B₀ ∧
          ReadUpR k J₀ J₁ (redrawData k p (shields w)) (flanks w) D₀ D₁ (p.redraw k (shields w))
            (C.mTest L D out false) (C.middle L D out)

/-- A further statement `Q` about the two junctions and the two heights which holds for large heights. -/
def Eventual (p : Profile) (L : ℝ) (A : Scheme)
    (Q : Copy A → ℝ → Bool → Junction → Junction → ℝ → ℝ → Prop) : Prop :=
  ∀ J₀ J₁ : Junction, MidChord.Ends J₀ J₁ → J₀.e = .bottom → J₁.e = .top → J₀.p = p → J₀.L = L →
    J₀.A = A .bottom → J₁.A = A .top →
    ∃ Dmin : ℝ, ∀ C : Copy A, C.compatible → ∀ D : ℝ, p.clearEnds (D - 40*L) → ∀ out, ∀ D₀ D₁ : ℝ,
      Dmin ≤ D₀ → Dmin ≤ D₁ → D ≤ D₀ → D ≤ D₁ →
      C.label out .bottom = J₀.A.mid J₀.i → C.label out .top = J₁.A.mid J₁.i →
      C.height L D out .bottom = h₀ J₀ D₀ → C.height L D out .top = h₁ J₁ D₁ → Q C D out J₀ J₁ D₀ D₁

/-- The redrawn chord at one pair of shields, with the reading of its middle. `E` is the tube test and
`R` the record between the cuts. -/
structure XData (k : ℝ) (p : Profile) (L : ℝ) (A : Scheme) (w : Walks) (E : Set Curve) (R : Curve → Curve) where
  J₀ : Junction
  J₁ : Junction
  ends : MidChord.Ends J₀ J₁
  bottom : J₀.e = .bottom
  top : J₁.e = .top
  prof : J₀.p = p
  len : J₀.L = L
  labels₀ : J₀.A = A .bottom
  labels₁ : J₁.A = A .top
  D₀ : ℝ
  D₁ : ℝ
  r₀ : Side → ℝ
  r₁ : Side → ℝ
  ρ : Side → Sph → ℝ
  N₀ : ℕ
  B₀ : ℝ
  N : ℕ
  rd : ((ℝ × ℝ) × Key) × Curve → Curve
  phys : ((ℝ × ℝ) × Key) × Curve → Curve
  Kp : Set (((ℝ × ℝ) × Key) × Curve)
  reading : ReadingR k J₀ J₁ r₀ r₁ ρ N₀ B₀ rd phys Kp
  mid : RedrawnMiddle k J₀ J₁ (redrawData k p (shields w)) (flanks w) D₀ D₁ r₀ r₁ ρ N₀ B₀
  up : ReadUpR k J₀ J₁ (redrawData k p (shields w)) (flanks w) D₀ D₁ (p.redraw k (shields w)) E R
  mE : MeasurableSet E
  good : (redrawData k p (shields w)).good
  legal : (redrawData k p (shields w)).w.legal
  launch : (redrawData k p (shields w)).launch = pt 0
  goal : (redrawData k p (shields w)).goal = pole
  box₀ok : (box₀ J₀).box.valid
  box₀K : MeasurableSet (box₀ J₀).K
  arcs₀ : N11_3Fin.Arcs (box₀ J₀).box.w {c | (box₀ J₀).front c}
  far₀ : (box₀ J₀).fixed.launch ∈ (box₀ J₀).box.F '' {z ∈ EndBox.frame | 2 < z.re}
  far₁ : (box₁ J₁).fixed.launch ∈ (box₁ J₁).box.F '' {z ∈ EndBox.frame | 2 < z.re}
  ok₀ : J₀.OK
  ok₁ : J₁.OK
  used_mid₀ : ∃ c, Uses (J₀.A.mid J₀.i) J₀.e c
  used_mid₁ : ∃ c, Uses (J₁.A.mid J₁.i) J₁.e c
  used₀ : ∀ s, J₀.e.wallValue (J₀.p.wall s) ≠ 0 → ∃ c, Uses (J₀.A.edge J₀.h s) J₀.e c
  used₁ : ∀ s, J₁.e.wallValue (J₁.p.wall s) ≠ 0 → ∃ c, Uses (J₁.A.edge J₁.h s) J₁.e c
  narrow₀ : Narrower (box₀ J₀) (J₀.A.mid J₀.i).longer N
  narrow₁ : Narrower (box₁ J₁) (J₁.A.mid J₁.i).longer N
  Rec : Set Curve
  mRec : MeasurableSet Rec
  hRec : ∀ r ∈ Rec, ∃ x ∈ E, R x = r
  hRecN : p.redraw k (shields w) (E ∩ R ⁻¹' Recᶜ) = 0

theorem redrawn_data {k : ℝ} (hk : ordinary k) (p : Profile) (hp : p.valid) (hdep : DepartureStmt)
    (hmid : MiddleStmt) (hP : RedrawPieces k p) :
    ∀ᶠ L : ℝ in atTop, ∀ A : Scheme, Admissible0 p L A →
      ∀ Q : Copy A → ℝ → Bool → Junction → Junction → ℝ → ℝ → Prop, Eventual p L A Q → ∃ D₀ : ℝ, 40*L < D₀ ∧
      ∀ C : Copy A, C.compatible → ∀ D : ℝ, D₀ ≤ D → p.clearEnds (D - 40*L) → ∀ out,
        (C.mTest L D out false).Nonempty → ∀ w ∈ C.wTest p L D,
          ∃ X : XData k p L A w (C.mTest L D out false) (C.middle L D out),
            Q C D out X.J₀ X.J₁ X.D₀ X.D₁ := by
  filter_upwards [hP, eventually_gt_atTop (0:ℝ)] with L hPL hL
  intro A hA Q hQ
  choose Nm Hm δm σm midm edgem midKm edgeKm hm hc using hA.2
  let Idx : End → Type := fun e =>
    {q : Fin (A e).m × Fin (A e).w × Fin (A e).m × Fin 2 × Fin 2 //
      (A e).fits q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 ∧ min (q.2.2.2.1 : ℕ) q.2.2.2.2 = 0 ∧
        ∃ c, Uses ((A e).mid q.1) e c}
  let J : (e : End) → Idx e → Junction := fun e q =>
    ⟨A e, p, e, L, Nm e, Hm e, δm e, σm e, midm e, edgem e, midKm e, edgeKm e, q.1.1, q.1.2.1, q.1.2.2.1,
      q.1.2.2.2.1, q.1.2.2.2.2⟩
  have Jok : ∀ e q, (J e q).OK := fun e q =>
    ⟨hL, hA.1 e, hm e, hc e, ⟨by show (q.1.2.2.2.1 : ℕ) ≤ 1; omega, by show (q.1.2.2.2.2 : ℕ) ≤ 1; omega, q.2.2.1⟩,
      q.2.1⟩
  have ends : ∀ x : Idx .bottom × Idx .top, MidChord.Ends (J .bottom x.1) (J .top x.2) := fun x =>
    ⟨Jok _ _, Jok _ _, rfl, rfl, show End.bottom ≠ End.top by decide⟩
  choose Dm hchord using fun x : Idx .bottom × Idx .top =>
    hPL A hA (J .bottom x.1) (J .top x.2) (ends x) rfl rfl rfl rfl rfl rfl
  choose Dq hq using fun x : Idx .bottom × Idx .top =>
    hQ (J .bottom x.1) (J .top x.2) (ends x) rfl rfl rfl rfl rfl rfl
  set D₀ : ℝ := 40*L + 1 + ∑ x, (max (Dm x) 0 + max (Dq x) 0) with hD₀
  have Dle : ∀ x, Dm x ≤ D₀ ∧ Dq x ≤ D₀ := by
    intro x
    have h := Finset.single_le_sum (f := fun x => max (Dm x) 0 + max (Dq x) 0)
      (fun y _ => add_nonneg (le_max_right _ _) (le_max_right _ _)) (Finset.mem_univ x)
    have := le_max_left (Dm x) 0; have := le_max_right (Dm x) 0
    have := le_max_left (Dq x) 0; have := le_max_right (Dq x) 0
    exact ⟨by linarith, by linarith⟩
  have Dbig : 40*L < D₀ := by
    have : 0 ≤ ∑ x, (max (Dm x) 0 + max (Dq x) 0) :=
      Finset.sum_nonneg fun y _ => add_nonneg (le_max_right _ _) (le_max_right _ _)
    linarith
  refine ⟨D₀, Dbig, ?_⟩
  intro C hC D hD hclear out hne w hw
  -- the record of the copy
  have rcd : ∀ e, ∃ q : Idx e, C.label out e = (A e).mid q.1.1 ∧ q.1.2.1 = C.h e ∧
      ∃ D' : ℝ, D ≤ D' ∧ C.height L D out e = D' + (q.1.2.2.2.1 : ℕ) * L := by
    intro e
    obtain ⟨x, hx⟩ := hne
    obtain ⟨cu, hcu⟩ := uses_zoom hx.1 (hx.2 e)
    obtain ⟨h1, h2, h3⟩ := hC e
    set m := min (C.x e) (C.y e) with hm'
    have nn : 0 ≤ (m : ℝ) * L := mul_nonneg (Nat.cast_nonneg _) hL.le
    cases out with
    | false =>
      have a2 : C.x e - m < 2 := by omega
      have b2 : C.y e - m < 2 := by omega
      refine ⟨⟨(C.i e, C.h e, C.j e, ⟨C.x e - m, a2⟩, ⟨C.y e - m, b2⟩), h3, ?_, cu, ?_⟩, rfl, rfl, D + m * L,
        by linarith, ?_⟩
      · show min (C.x e - m) (C.y e - m) = 0
        omega
      · exact hcu
      · show D + (C.x e : ℝ) * L = D + m * L + ((C.x e - m : ℕ) : ℝ) * L
        rw [Nat.cast_sub (by omega : m ≤ C.x e)]
        ring
    | true =>
      have a2 : C.y e - m < 2 := by omega
      have b2 : C.x e - m < 2 := by omega
      refine ⟨⟨(C.j e, C.h e, C.i e, ⟨C.y e - m, a2⟩, ⟨C.x e - m, b2⟩), ((hA.1 e).2.2 _ _ _ _ _).1 h3, ?_, cu, ?_⟩,
        rfl, rfl, D + m * L, by linarith, ?_⟩
      · show min (C.y e - m) (C.x e - m) = 0
        omega
      · exact hcu
      · show D + (C.y e : ℝ) * L = D + m * L + ((C.y e - m : ℕ) : ℝ) * L
        rw [Nat.cast_sub (by omega : m ≤ C.y e)]
        ring
  obtain ⟨qb, lb, eb, Db, hDb, htb⟩ := rcd .bottom
  obtain ⟨qt, lt, et, Dt, hDt, htt⟩ := rcd .top
  set x : Idx .bottom × Idx .top := (qb, qt) with hx
  have le_b : Dm x ≤ Db := (Dle x).1.trans (hD.trans hDb)
  have le_t : Dm x ≤ Dt := (Dle x).1.trans (hD.trans hDt)
  obtain ⟨r₀, r₁, ρ, N₀, B₀, hr₀, hr₁, hρ, Sx, up⟩ :=
    hchord x C hC D hclear out Db Dt le_b le_t lb lt htb htt w hw
  obtain ⟨hd₀, hl₀, hla, hgo⟩ := redraw_good hk hp hw.1.1
  have hQx := hq x C hC D hclear out Db Dt ((Dle x).2.trans (hD.trans hDb)) ((Dle x).2.trans (hD.trans hDt))
    hDb hDt lb lt htb htt
  have used : ∀ e (q : Idx e), q.1.2.1 = C.h e → ∀ s, e.wallValue (p.wall s) ≠ 0 →
      ∃ c, Uses ((A e).edge q.1.2.1 s) e c := by
    intro e q eq s hs
    rw [eq]
    have hu := (hw.2 e).2 s hs
    exact ⟨zoomEnd e (C.shieldHeight L D e) (walkArc w s false),
      N6_5.halfChord_map_dilation (hw.1.2 s false).2 (Real.exp_pos _),
      simple_zoom e _ (hw.1.2 s false).1, hu⟩
  -- the box of the departure and the reading of the middle
  obtain ⟨N1, B1, δ1, H1, -, -, -, hF1, -⟩ :=
    hdep (J .bottom x.1) (Jok _ _) .free trivial x.1.2.2.2 r₀ hr₀ N₀ B₀
  obtain ⟨-, -, -, -, -, Cm, -, -, -, hker, -⟩ :=
    hmid (J .bottom x.1) (J .top x.2) (ends x) .redraw trivial trivial r₀ r₁ hr₀ hr₁ ρ hρ N₀ B₀
  set N : ℕ := N1 + ((A .bottom).mid x.1.1.1).longer.n + ((A .top).mid x.2.1.1).longer.n with hN
  have fix : ∀ (D : BoxData), Inner D → D.fixed.launch ∈ D.box.F '' {z ∈ EndBox.frame | 2 < z.re} := by
    intro D hD
    obtain ⟨r, hr, hl, -⟩ := hD.fixed
    refine ⟨⟨r, 0⟩, ⟨?_, ?_⟩, hl.symm⟩
    · refine ⟨⟨?_, ?_⟩, ?_⟩
      · show (-4:ℝ) ≤ r; linarith [hr.1]
      · show r ≤ 5; linarith [hr.2]
      · show |(0:ℝ)| ≤ 4; norm_num
    · show (2:ℝ) < r; linarith [hr.1]
  have bv : IGBlueprint.Lib.N11_4R.boxValid (box₀ (J .bottom x.1)) N H1 :=
    boxValid_monoR (by omega) le_rfl hF1
  have nar : ∀ e (q : Idx e), ((A e).mid q.1.1).longer.n ≤ N →
      Narrower (box₀ (J e q)) ((A e).mid q.1.1).longer N := by
    intro e q hn
    refine ⟨(((hA.1 e).1 q.1.1).2.2.2.2.2.2 rfl).1, hn, fun c hc => ?_⟩
    have e1 : (box₀ (J e q)).outer = ((A e).mid q.1.1).broad := ((hm e).midBox q.1.1).outer
    rw [e1]
    exact (hm e).narrower q.1.1 c hc
  have nar₀ := nar .bottom x.1 (by omega)
  have nar₁ := nar .top x.2 (by omega)
  obtain ⟨Rm, rdm, physm, Kpm, -, m2, m3, m4, mx⟩ := hker k hk
  have M : ReadingR k (J .bottom x.1) (J .top x.2) r₀ r₁ ρ N₀ B₀ rdm physm Kpm :=
    { meas_rd := m2
      meas_phys := m3
      meas_Kp := m4
      arc := fun y hy => (mx y hy).2.2.1
      pre := fun y hy => (mx y hy).2.2.2.1
      ae := fun y hy => (mx y hy).2.2.2.2.1
      stop := fun y hy => (mx y hy).2.2.2.2.2 }
  have mK : MeasurableSet (box₀ (J .bottom x.1)).K := bv.2.2.2.2.2.2.1.1
  have arcs : N11_3Fin.Arcs (box₀ (J .bottom x.1)).box.w {c | (box₀ (J .bottom x.1)).front c} :=
    front_arcsR bv
  obtain ⟨⟨Rec, mRec, hRec, hRecN⟩, -⟩ :=
    read_up hk hd₀ hl₀ hla hgo (show (J .bottom x.1).e = .bottom from rfl) Sx bv.1 mK arcs rdm physm Kpm M
      (redrawData_law k p (shields w)) up (meas_mTest hA C D out)
  exact ⟨{
    J₀ := J .bottom x.1, J₁ := J .top x.2, ends := ends x, bottom := rfl, top := rfl, prof := rfl, len := rfl,
    labels₀ := rfl, labels₁ := rfl, D₀ := Db, D₁ := Dt, r₀ := r₀, r₁ := r₁, ρ := ρ, N₀ := N₀, B₀ := B₀,
    N := N, rd := rdm, phys := physm, Kp := Kpm, reading := M, mid := Sx, up := up, mE := meas_mTest hA C D out, good := hd₀, legal := hl₀, launch := hla, goal := hgo,
    box₀ok := bv.1, box₀K := mK, arcs₀ := arcs,
    far₀ := fix _ ((hm _).midInner _), far₁ := fix _ ((hm _).midInner _),
    ok₀ := Jok _ _, ok₁ := Jok _ _, used_mid₀ := x.1.2.2.2, used_mid₁ := x.2.2.2.2,
    used₀ := fun s hs => used .bottom x.1 eb s hs, used₁ := fun s hs => used .top x.2 et s hs,
    narrow₀ := nar₀, narrow₁ := nar₁, Rec := Rec, mRec := mRec, hRec := hRec, hRecN := hRecN }, hQx⟩

end

end IGBlueprint.R11w.Redrawn
end
