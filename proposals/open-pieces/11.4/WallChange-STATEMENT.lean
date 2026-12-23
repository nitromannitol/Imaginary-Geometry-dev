import IGBlueprint.S81Ends
import IGBlueprint.S78Annulus
import IGBlueprint.S79Gaussian
import IGBlueprint.S80Clock
import IGBlueprint.S80Entrance
import IGBlueprint.S77Ordered
import IGBlueprint.S77Support
import IGBlueprint.Lib.N11_4ProtectedStroke
import IGBlueprint.Lib.N11_4ProtectedDepart
import IGBlueprint.Lib.N9_4FinStat
import IGBlueprint.Lib.N9_3FinBetween
import IGBlueprint.Lib.N13_1FinFrame
import IGBlueprint.Lib.N37_3Opening
import IGBlueprint.Lib.N11_4TransitionW
import IGBlueprint.Lib.N11_4Repaired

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

section
/-! The protected strokes of 11.4, where the set of records may be asked to hold a given measurable set of
records of chords of the test.  The proof is the
one of `strokes_of`. -/

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.R11w.Rec

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N11_4Protected
open IGBlueprint.Lib.N11_4Gate IGBlueprint.Lib.N11_4ProtectedStroke

noncomputable section

theorem strokes_of_rec {k : ℝ} (hk : ordinary k) {J₀ J₁ : Junction} {d₀ : ChordData} (hd₀ : d₀.good)
    (hl₀ : d₀.w.legal) (hbot : J₀.e = .bottom) {c : Side → Curve} {D₀ D₁ : ℝ} {r₀ r₁ : Side → ℝ}
    {ρ : Side → Sph → ℝ} {N₀ : ℕ} {B₀ : ℝ} (S : ChordAt k J₀ J₁ d₀ c D₀ D₁ r₀ r₁ ρ N₀ B₀)
    {X Y : Tube} {N : ℕ} {B δ H : ℝ}
    (hF : BoxOK (box₀ J₀) N H) (hG : BoxOK (box₁ J₁) N H) (hX : Narrower (box₀ J₀) X N) (hY : Narrower (box₁ J₁) Y N)
    (A : Comparison 1) (hA : departureW (box₀ J₀) A r₀ N B δ H) (hAd : A.before.d = dz J₀ d₀ D₀)
    (hopen : ∀ cr ∈ (box₀ J₀).K, (narrowBox (box₀ J₀) X).openRoute A r₀ δ cr)
    (alt₂ : Key → ChordData)
    (harr : ∀ y : ArrChord, y.OK J₁ .free r₁ N₀ B₀ → ∃ A₂ : Comparison 2,
      arrivalW (box₁ J₁) A₂ r₁ N B δ H ∧ A₂.before.d = y.zoomed J₁ .free ∧
        A₂.alt.d = alt₂ (y.key J₁ .free) ∧ Y.room A₂.alt.d r₁ δ)
    (C : MidChord → Comparison 3) (Rm : Kernel ((ℝ × ℝ) × Key) Curve)
    (rdm physm : ((ℝ × ℝ) × Key) × Curve → Curve) (Kpm : Set (((ℝ × ℝ) × Key) × Curve))
    (M : MidFacts k J₀ J₁ r₀ r₁ ρ N₀ B₀ N B δ C Rm rdm physm Kpm)
    {Pc : Measure Curve} (hPc : d₀.law k = Pc) {E E' : Set Curve} {Rc : Curve → Curve} (mE : MeasurableSet E)
    (up : ReadUp k J₀ J₁ d₀ c D₀ D₁ Pc E Rc) (down : ReadDown k J₀ J₁ d₀ c D₀ D₁ X Y Pc E E' Rc)
    (Rec' : Set Curve) (mRec' : MeasurableSet Rec') (hRec' : ∀ r ∈ Rec', ∃ x ∈ E, Rc x = r) :
    ∃ (T : Stroke 3) (g : Curve × Curve → Curve) (Rec : Set Curve),
      Rec' ⊆ Rec ∧ T.ValidW (box₀ J₀) (box₁ J₁) k r₀ r₁ N B δ H ∧
      (narrowStroke T Y).ValidW (narrowBox (box₀ J₀) X) (narrowBox (box₁ J₁) Y) k r₀ r₁ N B δ H ∧
      Measurable g ∧ MeasurableSet Rec ∧ MeasurableSet {q : Curve × Curve | q.1 ∈ (box₀ J₀).K ∧ g q ∈ Rec} ∧
      (∀ q, g q = (zoomEnd J₀.e (-(h₀ J₀ D₀)) q.1).join (physm (((D₀, D₁), c, q.1), q.2))) ∧
      T.d = dz J₀ d₀ D₀ ∧ (∀ cr, T.R cr = Rm ((D₀, D₁), c, cr)) ∧
      (narrowStroke T Y).Supported (narrowBox (box₀ J₀) X) (narrowBox (box₁ J₁) Y) k r₀ r₁ δ
        {q : Curve × Curve | q.1 ∈ (box₀ J₀).K ∧ g q ∈ Rec} ∧
      (∀ S : Set Curve, MeasurableSet S → (narrowStroke T Y).law (narrowBox (box₀ J₀) X) k
        ({q : Curve × Curve | q.1 ∈ (box₀ J₀).K ∧ g q ∈ Rec} ∩ g ⁻¹' S) ≤ Pc (E' ∩ Rc ⁻¹' S)) ∧
      (∀ S : Set Curve, MeasurableSet S → Pc (E ∩ Rc ⁻¹' S) ≤
        T.law (box₀ J₀) k ({q : Curve × Curve | q.1 ∈ (box₀ J₀).K ∧ g q ∈ Rec} ∩ g ⁻¹' S)) := by
  have := M.fin
  set F := box₀ J₀ with hFd
  set G := box₁ J₁ with hGd
  have hE : F.box.valid := hF.1.1
  have hEG : G.box.valid := hG.1.1
  set d := dz J₀ d₀ D₀ with hd
  have dgood : d.good := S.depart.good
  have : IsProbabilityMeasure (d.law k) := law_prob hk dgood
  have : IsProbabilityMeasure (A.before.d.law k) := by rw [hAd]; infer_instance
  have dlaw : d.law k = Pc.map (zoomEnd J₀.e (h₀ J₀ D₀)) := by
    rw [← hPc]; exact zoom_law' hk hd₀ _ _
  have mF : MeasurableSet {c : Curve | F.front c} := (front_arcsR hF.1).meas
  have mW : Measurable F.box.toW := N11_3Fin.meas_toW hE
  have mFr : Measurable F.box.fromW := N11_3Fin.meas_fromW hE
  have mcr : Measurable F.box.crossing := N11_3Fin.meas_crossing hE
  have mstart : MeasurableSet F.startEvent := mF.preimage mW
  have hfr : ((A.before.d.law k).restrict F.startEvent).map F.box.toW = fr k J₀ d₀ D₀ := by
    rw [hAd]; rfl
  -- the middle
  set zc : Curve → (ℝ × ℝ) × Key := fun cr => ((D₀, D₁), c, cr) with hzc
  have mzc : Measurable zc := measurable_const.prodMk (measurable_const.prodMk measurable_id)
  set ι : Curve → Curve := zoomEnd J₀.e (-(h₀ J₀ D₀)) with hι
  have mι : Measurable ι := meas_zoom _ _
  set x : Curve → MidChord := xm k J₀ d₀ c D₀ D₁ with hx
  have xrec : ∀ u, (x u).record J₀ .free = zc (F.box.crossing u) := by
    intro u
    show ((D₀, D₁), c, F.box.crossing (zoomEnd J₀.e (h₀ J₀ D₀) (zoomEnd J₀.e (-(h₀ J₀ D₀)) u))) = _
    rw [zoom_neg_cancel]
  set cmp : Curve → Comparison 3 := fun u => if SFinite ((C (x u)).law k false) then C (x u) else noCmp 3 with hcmp
  have hsf : ∀ u, SFinite ((cmp u).law k false) := by
    intro u
    by_cases h : SFinite ((C (x u)).law k false)
    · simp only [hcmp, if_pos h]; exact h
    · simp only [hcmp, if_neg h, noCmp_law]; infer_instance
  set rd : Curve × Curve → Curve := fun q => rdm (zc (F.box.crossing q.1), q.2) with hrd
  have mrd : Measurable rd :=
    M.meas_rd.comp ((mzc.comp (mcr.comp measurable_fst)).prodMk measurable_snd)
  set h1 := h₁ J₁ D₁ with hh1
  set zo : Curve → Curve := zoomEnd J₁.e h1 with hzo
  have mzo : Measurable zo := meas_zoom _ _
  set tail : Curve × Curve → Curve := fun q => (zo q.2).after ((zo q.2).through G.box.v) with htail
  have mtail : Measurable tail := (N11_3Fin.meas_rest mzo (v_closed hEG)).comp measurable_snd
  set Kp : Set (Curve × Curve) := {q | (zc (F.box.crossing q.1), q.2) ∈ Kpm} with hKpd
  have mKp : MeasurableSet Kp :=
    M.meas_Kp.preimage ((mzc.comp (mcr.comp measurable_fst)).prodMk measurable_snd)
  set Rs : Kernel Curve Curve := Rm.comap zc mzc with hRs
  obtain ⟨Sa, mSa, hSa⟩ := S.arc
  set ph : Curve → Curve → Curve := fun u r => physm (zc (F.box.crossing u), r) with hph
  set far : Curve → Curve → Comparison 2 := fun u r =>
    if h : ArrChord.OK J₁ .free (ya k J₀ J₁ d₀ c D₀ D₁ u (ph u r)) r₁ N₀ B₀ then Classical.choose (harr _ h)
    else Classical.choice inferInstance
    with hfar
  set Dref : Curve → Curve → ChordData := fun cr r =>
    alt₂ (fun s => J₁.nearArc (J₁.deep D₁) (c s), J₁.nearSlit h1 (physm (zc cr, r))) with hDref
  set Eg : Set Curve := {c | G.outer.follows c} with hEg
  have mEg : MeasurableSet Eg := N11_3Fin.meas_follows hG.1.2.2.1
  -- the departure splitting
  have h0 : d.launch ∉ F.box.w := by
    have e : d.launch = pt 0 := S.depart.launch.trans (by rw [hbot]; rfl)
    rw [e]
    rintro ⟨z, ⟨hz, -⟩, h⟩
    exact N15_1.pt_notMem_half (z := 0) rfl (hE.2.2 ⟨z, hz, h⟩)
  have hg : d.goal ∉ F.box.w := by
    have e : d.goal = pole := S.depart.goal.trans (by rw [hbot]; rfl)
    rw [e]
    rintro ⟨z, ⟨hz, -⟩, h⟩
    exact N15_1.pole_notMem_half (hE.2.2 ⟨z, hz, h⟩)
  have hfm : ∀ L : Kernel Curve Curve, IsFiniteKernel L → splitW F d k = fr k J₀ d₀ D₀ ⊗ₘ L →
      ∀ᵐ u ∂fr k J₀ d₀ D₀, L u = (gateData k d F.box.w u).law k ∧ (gateData k d F.box.w u).good ∧
        (gateData k d F.box.w u).w.legal := by
    intro L hL hsplit
    have := first_markov hk dgood (show d.w.legal from hl₀) (F := F) hE (front_arcsR hF.1) h0 hg L hsplit
    exact this.mono fun u hu => ⟨hu.1, hu.2.1, hu.2.2.1⟩
  have : IsFiniteMeasure (splitW F d k) := by unfold splitW; infer_instance
  have : IsFiniteMeasure (fr k J₀ d₀ D₀) := by
    show IsFiniteMeasure (((d.law k).restrict F.startEvent).map F.box.toW)
    infer_instance
  have : Nonempty Curve := ⟨Curve.ofFun fun _ => pt 0⟩
  set L₀ := (splitW F d k).condKernel with hL₀
  have hsplit₀ : splitW F d k = fr k J₀ d₀ D₀ ⊗ₘ L₀ := by
    rw [show fr k J₀ d₀ D₀ = (splitW F d k).fst from (Measure.fst_map_prodMk mW mFr).symm]
    exact ((splitW F d k).disintegrate L₀).symm
  -- what holds after almost every departure
  have after : ∀ᵐ u ∂fr k J₀ d₀ D₀,
      (x u).OK J₀ J₁ .free r₀ r₁ ρ N₀ B₀ ∧ cmp u = C (x u) ∧ (x u).d = sd k J₀ d₀ D₀ u := by
    filter_upwards [S.middle] with u hu
    have ok : (x u).OK J₀ J₁ .free r₀ r₁ ρ N₀ B₀ := hu.1
    have : IsFiniteMeasure ((x u).d.law k) := by
      have := law_prob hk ok.good
      infer_instance
    have h : SFinite ((C (x u)).law k false) := by
      rw [M.law _ ok]; infer_instance
    exact ⟨ok, by simp only [hcmp, if_pos h], rfl⟩
  have hOkr : ∀ᵐ u ∂fr k J₀ d₀ D₀, ∀ᵐ r ∂(C (x u)).law k false,
      ArrChord.OK J₁ .free (ya k J₀ J₁ d₀ c D₀ D₁ u (ph u r)) r₁ N₀ B₀ ∧
      J₁.nearSlit h1 ((ι u).join (ph u r)) = J₁.nearSlit h1 (ph u r) := by
    filter_upwards [after, S.arrive] with u ⟨ok, _, ed⟩ ⟨Ok, mOk, hOk, hOku⟩
    have mKu : MeasurableSet {m | (u, m) ∈ Kp} := measurable_prodMk_left mKp
    have mrdu : Measurable fun m => rd (u, m) := mrd.comp measurable_prodMk_left
    have e0 : (C (x u)).law k false =
        (((x u).d.law k).restrict {m | (u, m) ∈ Kp}).map (fun m => rd (u, m)) := by
      rw [M.law _ ok, xrec]; rfl
    have mS : MeasurableSet {r | ph u r ∈ Ok} :=
      mOk.preimage (M.meas_phys.comp (measurable_const.prodMk measurable_id))
    have hin : ∀ᵐ r ∂(C (x u)).law k false, ph u r ∈ Ok := by
      rw [e0]
      refine (ae_map_iff (p := fun r => ph u r ∈ Ok) mrdu.aemeasurable mS).2 ?_
      have h1 := M.ae _ ok
      rw [ed] at h1 ⊢
      filter_upwards [ae_restrict_of_ae h1, ae_restrict_of_ae hOku, ae_restrict_mem mKu] with m h2 h3 hm
      have hm' : ((x u).record J₀ .free, m) ∈ Kpm := by rw [xrec]; exact hm
      have q1 := h2 hm'
      have q2 := M.pre _ ok m hm'
      rw [xrec] at q1 q2
      exact h3 _ q1 q2
    exact hin.mono fun r hr => (hOk _ hr).2
  obtain ⟨T, hT, Td, Tdep, TDref, Tmrec, Trest, Tkeep, TE, Tcmp, TR⟩ :=
    stroke_of_data (n := 3) F G k r₀ r₁ N B δ H hE A hA cmp hsf Rs (sd k J₀ d₀ D₀) ι mι rd tail mrd mtail Kp mKp
      far Dref Eg mEg
      (by
        rw [hfr]
        filter_upwards [after] with u ⟨ok, e, ed⟩
        rw [e]
        refine ⟨M.valid _ ok, ?_, ?_⟩
        · rw [M.ref _ ok, xrec]; rfl
        · rw [M.law _ ok, xrec, ed]; rfl)
      (by
        intro L hL hsplit
        rw [hfr]
        rw [hAd] at hsplit
        refine (hfm L hL hsplit).mono fun u hu => ?_
        rw [hu.1]
        exact (zoom_law' hk hu.2.1 J₀.e (-(h₀ J₀ D₀))).symm)
      (by
        rw [hfr]
        filter_upwards [after, S.middle, hOkr, hfm L₀ inferInstance hsplit₀] with u ⟨ok, ecmp, ed⟩ hS hOku hgate
        intro Lf hLf hsplit
        rw [ecmp] at hsplit ⊢
        have sdgood : (sd k J₀ d₀ D₀ u).good := ok.good
        have sdlegal : (sd k J₀ d₀ D₀ u).w.legal := hgate.2.2
        have mKu : MeasurableSet {m | (u, m) ∈ Kp} := measurable_prodMk_left mKp
        have mrdu : Measurable fun m => rd (u, m) := mrd.comp measurable_prodMk_left
        have e0 : (C (x u)).law k false =
            (((sd k J₀ d₀ D₀ u).law k).restrict {m | (u, m) ∈ Kp}).map (fun m => rd (u, m)) := by
          rw [M.law _ ok, xrec, ← ed]; rfl
        have hfs : ∀ᵐ r ∂(C (x u)).law k false,
            (Lf r).restrict Eg = G.outer.complete (gateData k (g₁ k J₀ J₁ d₀ D₀ D₁ u) G.box.v
              (zoomEnd J₁.e h1 (ph u r))) k := by
          rw [e0]
          refine far_step hk sdgood sdlegal J₁.e h1 (v_closed hEG)
            (fun q hq => by
              obtain ⟨z, ⟨hz, -⟩, h⟩ := hq
              exact hEG.2.2 ⟨z, hz, h⟩)
            hS.2.2.1 hS.2.2.2 hS.2.1 (fun m => rd (u, m)) (ph u) mrdu
            (M.meas_phys.comp (measurable_const.prodMk measurable_id)) mKu
            ((x u).Arc J₀ J₁ .free) (fun m hm => ⟨hm.simple, hm.finish, hm.first⟩) ?_ ?_ ?_ hG.1.2.2.1 Lf ?_
          · intro m hm
            have := M.pre _ ok m (by rw [xrec]; exact hm)
            rw [xrec] at this
            exact this
          · have h1' := M.ae _ ok
            rw [ed] at h1'
            refine h1'.mono fun m h2 hm => ?_
            have := h2 (by rw [xrec]; exact hm)
            rw [xrec] at this
            exact this
          · intro m c' hm hp
            have := M.stop _ ok m c' hm hp
            rw [xrec] at this
            exact this
          · exact hsplit.trans (by rw [e0])
        have hfar_u : ∀ᵐ r ∂(C (x u)).law k false,
            (ArrChord.OK J₁ .free (ya k J₀ J₁ d₀ c D₀ D₁ u (ph u r)) r₁ N₀ B₀ ∧
              J₁.nearSlit h1 ((ι u).join (ph u r)) = J₁.nearSlit h1 (ph u r)) ∧ (Lf r).restrict Eg = G.outer.complete
              (zoomData J₁.e h1 (dA k J₀ J₁ d₀ D₀ D₁ u (ph u r))) k := by
          filter_upwards [hOku, hfs] with r h1' h2
          refine ⟨h1', ?_⟩
          rw [show zoomData J₁.e h1 (dA k J₀ J₁ d₀ D₀ D₁ u (ph u r)) = gateData k (g₁ k J₀ J₁ d₀ D₀ D₁ u) G.box.v
            (zoomEnd J₁.e h1 (ph u r)) from zoomData_cancel _ _ _]
          exact h2
        refine hfar_u.mono fun r hr => ?_
        obtain ⟨hin, hlaw⟩ := hr
        have spec := Classical.choose_spec (harr _ hin.1)
        have efar : far u r = Classical.choose (harr _ hin.1) := by
          simp only [hfar, dif_pos hin.1]
        rw [efar]
        refine ⟨spec.1, ?_, ?_⟩
        · rw [spec.2.2.1]
          show alt₂ (fun s => J₁.nearArc (J₁.deep D₁) (c s), J₁.nearSlit h1 _) = _
          exact congrArg (fun q => alt₂ (fun s => J₁.nearArc (J₁.deep D₁) (c s), q)) hin.2
        · rw [spec.2.1]; exact hlaw)
  -- the stroke carries the chord
  obtain ⟨Gr, hGr⟩ : ∃ f : Curve × Curve → Curve, ∀ q, f q = (ι q.1).join (physm (zc q.1, q.2)) :=
    ⟨_, fun _ => rfl⟩
  have mGr : Measurable Gr := by
    rw [funext hGr]
    exact CurveMeas.measurable_join.comp ((mι.comp measurable_fst).prodMk
      (M.meas_phys.comp ((mzc.comp measurable_fst).prodMk measurable_snd)))
  have mK : MeasurableSet F.K := hF.1.2.2.2.2.2.2.1.1
  set zoom₀ : Curve → Curve := zoomEnd J₀.e (h₀ J₀ D₀) with hz0
  have mz0 : Measurable zoom₀ := meas_zoom _ _
  have mmrec : Measurable fun q : Curve × Curve => T.mrec q.1 q.2 := by
    rw [Tmrec]; exact mrd.comp (measurable_fst.prodMk (mι.comp measurable_snd))
  have mcrm : Measurable fun q : Curve × Curve => (F.box.crossing q.1, T.mrec q.1 q.2) :=
    (mcr.comp measurable_fst).prodMk mmrec
  obtain ⟨qx, hqx⟩ : ∃ f : Curve → Curve × Curve, ∀ y, f y = (F.box.crossing (F.box.toW (zoom₀ y)),
      T.mrec (F.box.toW (zoom₀ y)) (F.box.fromW (zoom₀ y))) := ⟨_, fun _ => rfl⟩
  have mqx : Measurable qx := by
    have h1 := mW.comp mz0
    have h2 := mFr.comp mz0
    have h3 := (mcr.comp h1).prodMk (mmrec.comp (h1.prodMk h2))
    rw [funext hqx]
    exact h3
  obtain ⟨Rt, hRt⟩ : ∃ f : Curve → Curve, ∀ y, f y = Gr (qx y) := ⟨_, fun _ => rfl⟩
  have mRt : Measurable Rt := by
    rw [funext hRt]
    exact mGr.comp mqx
  have : IsFiniteMeasure Pc := by rw [← hPc]; have := law_prob hk hd₀ ; infer_instance
  obtain ⟨E₁, hE₁⟩ : ∃ S : Set Curve, S = E \ toMeasurable Pc {y | y ∈ E ∧ Rt y ≠ Rc y} := ⟨_, rfl⟩
  have mE₁ : MeasurableSet E₁ := by
    rw [hE₁]
    exact mE.diff (measurableSet_toMeasurable _ _)
  have hE₁R : ∀ y ∈ E₁, y ∈ E ∧ Rc y = Rt y := fun y hy => by
    rw [hE₁] at hy
    refine ⟨hy.1, ?_⟩
    by_contra h
    exact hy.2 (subset_toMeasurable _ _ ⟨hy.1, Ne.symm h⟩)
  obtain ⟨Rec₁, mRec₁, hRec₁, hRec₁0⟩ := fibre_rec Pc mRt mE₁
  obtain ⟨Rec, hRecdef⟩ : ∃ S : Set Curve, S = Rec₁ ∪ Rec' := ⟨_, rfl⟩
  have hsub : Rec' ⊆ Rec := fun r h => by rw [hRecdef]; exact Or.inr h
  have mRec : MeasurableSet Rec := by rw [hRecdef]; exact mRec₁.union mRec'
  have hRec : ∀ r ∈ Rec, ∃ x ∈ E, Rc x = r := by
    intro r hr
    rw [hRecdef] at hr
    rcases hr with h | h
    · obtain ⟨x', hx', hxR⟩ := hRec₁ r h
      exact ⟨x', (hE₁R x' hx').1, by rw [(hE₁R x' hx').2, hxR]⟩
    · exact hRec' r h
  have hRec0 : Pc (E₁ ∩ Rt ⁻¹' Recᶜ) = 0 :=
    measure_mono_null (t := E₁ ∩ Rt ⁻¹' Rec₁ᶜ)
      (fun y hy => ⟨hy.1, fun h => hy.2 (by rw [hRecdef]; exact Or.inl h)⟩) hRec₁0
  set W : Set (Curve × Curve) := {q | q.1 ∈ F.K ∧ Gr q ∈ Rec} with hW
  have mW' : MeasurableSet W := (mK.preimage measurable_fst).inter (mRec.preimage mGr)
  have mZ : ∀ Sm : Set Curve, MeasurableSet Sm → MeasurableSet (W ∩ Gr ⁻¹' Sm) :=
    fun Sm mS => mW'.inter (mS.preimage mGr)
  -- transfer of almost-every statements to the protected chord
  have transferW : ∀ {P : Curve → Prop}, (∀ᵐ w ∂(d.law k).restrict F.startEvent, P w) →
      ∀ᵐ x ∂Pc, zoom₀ x ∈ F.startEvent → P (zoom₀ x) := by
    intro P h
    rw [ae_restrict_iff' mstart, dlaw] at h
    exact ae_of_ae_map mz0.aemeasurable h
  have mpair : Measurable fun w => (F.box.toW w, F.box.fromW w) := mW.prodMk mFr
  have mι2 : Measurable fun q : Curve × Curve => (q.1, ι q.2) :=
    measurable_fst.prodMk (mι.comp measurable_snd)
  have mphu : Measurable fun q : Curve × Curve => (q.1, ph q.1 (rd q)) :=
    measurable_fst.prodMk (M.meas_phys.comp ((mzc.comp (mcr.comp measurable_fst)).prodMk mrd))
  set Qk : Curve × Curve → Prop := fun q => q ∈ Kp → (q.1, ph q.1 (rd q)) ∈ Sa with hQk
  have mQk : MeasurableSet {q | Qk q} := by
    have : {q | Qk q} = Kpᶜ ∪ (fun q => (q.1, ph q.1 (rd q))) ⁻¹' Sa := by
      ext q
      exact imp_iff_not_or
    rw [this]
    exact mKp.compl.union (mSa.preimage mphu)
  have hQfr : ∀ᵐ w ∂(d.law k).restrict F.startEvent, Qk (F.box.toW w, ι (F.box.fromW w)) := by
    have h1 : ∀ᵐ q ∂fr k J₀ d₀ D₀ ⊗ₘ L₀, Qk (q.1, ι q.2) := by
      refine (Measure.ae_compProd_iff (mQk.preimage mι2)).2 ?_
      filter_upwards [hfm L₀ inferInstance hsplit₀, after, hSa] with u hu ⟨ok, _, ed⟩ hSu
      have el : (L₀ u).map ι = (sd k J₀ d₀ D₀ u).law k := by
        rw [hu.1]; exact (zoom_law' hk hu.2.1 J₀.e (-(h₀ J₀ D₀))).symm
      have h2 : ∀ᵐ μ ∂(sd k J₀ d₀ D₀ u).law k, Qk (u, μ) := by
        have h3 := M.ae _ ok
        rw [ed] at h3
        filter_upwards [h3] with μ h4 hμ
        have hμ' : ((x u).record J₀ .free, μ) ∈ Kpm := by rw [xrec]; exact hμ
        have q1 := h4 hμ'
        have q2 := M.pre _ ok μ hμ'
        rw [xrec] at q1 q2
        exact (hSu _).2 q1
      rw [← el] at h2
      exact ae_of_ae_map mι.aemeasurable h2
    rw [← hsplit₀] at h1
    exact ae_of_ae_map mpair.aemeasurable h1
  have hQx := transferW (P := fun w => Qk (F.box.toW w, ι (F.box.fromW w))) hQfr
  have hokx : ∀ᵐ x ∂Pc, zoom₀ x ∈ F.startEvent →
      (xm k J₀ d₀ c D₀ D₁ (F.box.toW (zoom₀ x))).OK J₀ J₁ .free r₀ r₁ ρ N₀ B₀ := by
    refine transferW (P := fun w => (x (F.box.toW w)).OK J₀ J₁ .free r₀ r₁ ρ N₀ B₀) ?_
    exact ae_of_ae_map mW.aemeasurable (after.mono fun u hu => hu.1)
  have hSx : ∀ᵐ x ∂Pc, zoom₀ x ∈ F.startEvent → ∀ m,
      ((F.box.toW (zoom₀ x), m) ∈ Sa ↔
        (xm k J₀ d₀ c D₀ D₁ (F.box.toW (zoom₀ x))).Arc J₀ J₁ .free m) := by
    refine transferW (P := fun w => ∀ m, ((F.box.toW w, m) ∈ Sa ↔ (x (F.box.toW w)).Arc J₀ J₁ .free m)) ?_
    exact ae_of_ae_map mW.aemeasurable hSa
  -- the laws of the stroke and of the narrowed stroke
  have key : ∀ (T' : Stroke 3) (F' : BoxData) (Z : Set (Curve × Curve)), MeasurableSet Z →
      T'.d = T.d → T'.mrec = T.mrec → F'.box = F.box → MeasurableSet F'.startEvent → MeasurableSet T'.good →
      T'.law F' k Z = Pc {x | zoom₀ x ∈ F'.startEvent ∧
        (F.box.toW (zoom₀ x), F.box.fromW (zoom₀ x)) ∈ T'.good ∧
        (F.box.crossing (F.box.toW (zoom₀ x)), T.mrec (F.box.toW (zoom₀ x)) (F.box.fromW (zoom₀ x))) ∈ Z} := by
    intro T' F' Z mZ e1 e2 e3 m1 m2
    unfold Stroke.law
    rw [e1, e2, e3, Td, Measure.map_apply mcrm mZ, Measure.restrict_apply (mZ.preimage mcrm),
      Measure.map_apply mpair ((mZ.preimage mcrm).inter m2), Measure.restrict_apply' m1]
    rw [hAd, dlaw]
    refine (zoomEquiv J₀.e (h₀ J₀ D₀)).map_apply _ |>.trans ?_
    congr 1
    ext y
    exact ⟨fun h => ⟨h.2, h.1.2, h.1.1⟩, fun h => ⟨⟨h.2.2, h.2.1⟩, h.1⟩⟩
  have mgood : MeasurableSet T.good := by
    have e : T.good = T.keep ∩ (fun p => ((p.1, T.mrec p.1 p.2), T.rest p.1 p.2)) ⁻¹'
        {q : (Curve × Curve) × Curve | q.2 ∈ T.E q.1} := rfl
    rw [e]
    exact hT.meas_keep.inter (hT.meas_E.preimage ((measurable_fst.prodMk hT.meas_rec).prodMk hT.meas_rest))
  have mYf : MeasurableSet {c : Curve | Y.follows c} := N11_3Fin.meas_follows hY.valid
  have mgoodY : MeasurableSet (narrowStroke T Y).good := by
    have e : (narrowStroke T Y).good = T.good ∩ (fun p => T.rest p.1 p.2) ⁻¹' {c | Y.follows c} := by
      ext p
      exact ⟨fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩, fun h => ⟨h.1.1, h.1.2, h.2⟩⟩
    rw [e]
    exact mgood.inter (mYf.preimage hT.meas_rest)
  have mstart' : MeasurableSet (narrowBox F X).startEvent :=
    (front_arcsR (valid_narrow hF.1 hX)).meas.preimage mW
  have memgood : ∀ u ff, (u, ff) ∈ T.good ↔
      (u, ι ff) ∈ Kp ∧ (zo (ι ff)).after ((zo (ι ff)).through G.box.v) ∈ Eg := by
    intro u ff
    show (u, ff) ∈ T.keep ∧ T.rest u ff ∈ T.E (u, T.mrec u ff) ↔ _
    rw [Tkeep, Trest, TE]
    rfl
  have memgoodY : ∀ u ff, (u, ff) ∈ (narrowStroke T Y).good ↔
      (u, ι ff) ∈ Kp ∧ (zo (ι ff)).after ((zo (ι ff)).through G.box.v) ∈ Eg ∧
        Y.follows ((zo (ι ff)).after ((zo (ι ff)).through G.box.v)) := by
    intro u ff
    have e : (u, ff) ∈ (narrowStroke T Y).good ↔ (u, ff) ∈ T.good ∧ Y.follows (T.rest u ff) :=
      ⟨fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩, fun h => ⟨h.1.1, h.1.2, h.2⟩⟩
    rw [e, memgood, Trest]
    exact and_assoc
  refine ⟨T, Gr, Rec, hsub, hT, validW_narrow hk hT hF.1 hX hY, mGr, mRec, mW', hGr, Td.trans hAd,
    fun cr => by rw [TR]; rfl, ⟨fun z hz => ?_, ?_⟩, fun Sm mS => ?_, fun Sm mS => ?_⟩
  · show (narrowBox F X).openRoute T.dep r₀ δ z.1
    rw [Tdep]
    exact hopen z.1 hz.1
  · have hle : (narrowStroke T Y).front (narrowBox F X) k ≤ fr k J₀ d₀ D₀ := by
      have e : (narrowStroke T Y).front (narrowBox F X) k =
          ((d.law k).restrict (narrowBox F X).startEvent).map F.box.toW := by
        show ((T.d.law k).restrict (narrowBox F X).startEvent).map F.box.toW = _
        rw [Td, hAd]
      rw [e]
      exact Measure.map_mono (Measure.restrict_mono
        (fun w hw => front_narrow hX hw) le_rfl) mW
    refine ae_mono hle ?_
    filter_upwards [after, hOkr] with u ⟨_, ecmp, _⟩ hOku
    have e : (narrowStroke T Y).cmp u = C (x u) := by
      show T.cmp u = _
      rw [Tcmp]; exact ecmp
    rw [e]
    filter_upwards [hOku] with r hr _
    have spec := Classical.choose_spec (harr _ hr.1)
    have eD : (Classical.choose (harr _ hr.1)).alt.d = Dref (F.box.crossing u) r := by
      rw [spec.2.2.1]
      exact congrArg (fun q => alt₂ (fun s => J₁.nearArc (J₁.deep D₁) (c s), q)) hr.2
    have := spec.2.2.2
    rw [eD] at this
    show Y.room (T.Dref (F.box.crossing u) r) r₁ δ
    rw [TDref]
    exact this
  · rw [key (narrowStroke T Y) (narrowBox F X) _ (mZ Sm mS) rfl rfl rfl mstart' mgoodY]
    refine measure_mono_ae ?_
    filter_upwards [down, hokx, hQx, hSx] with y h1 h2 h3 h4 hy
    obtain ⟨hw, hg', hZ'⟩ := hy
    have hwF : zoom₀ y ∈ F.startEvent := front_narrow hX hw
    set u := F.box.toW (zoom₀ y) with hu
    have ok : (x u).OK J₀ J₁ .free r₀ r₁ ρ N₀ B₀ := h2 hwF
    obtain ⟨hk1, htl, htlY⟩ := (memgoodY _ _).1 hg'
    set μ := ι (F.box.fromW (zoom₀ y)) with hμ
    have hArc : (x u).Arc J₀ J₁ .free (ph u (rd (u, μ))) := (h4 hwF _).1 (h3 hwF hk1)
    have hpre : (ph u (rd (u, μ))).Prefix μ := by
      have := M.pre _ ok μ (by rw [xrec]; exact hk1)
      rw [xrec] at this
      exact this
    have hG0 : Rt y = Gr (F.box.crossing u, T.mrec u (F.box.fromW (zoom₀ y))) := by rw [hRt, hqx]
    have hG : Rt y = (ι (F.box.crossing u)).join (ph u (rd (u, μ))) := by
      rw [hG0, hGr]
      show (ι (F.box.crossing u)).join (physm (zc (F.box.crossing u), T.mrec u (F.box.fromW (zoom₀ y)))) = _
      rw [Tmrec]
    have hr : Rt y ∈ Sm ∩ Rec := by
      rw [hG0]
      exact ⟨hZ'.2, hZ'.1.2⟩
    obtain ⟨x', hx', hxR⟩ := hRec _ hr.2
    obtain ⟨hE', hR⟩ := h1 hw _ hArc hpre htl htlY ⟨x', hx', by rw [hxR, hG]⟩
    refine ⟨hE', ?_⟩
    show Rc y ∈ Sm
    rw [hR, ← hG]
    exact hr.1

  · rw [key T F _ (mZ Sm mS) rfl rfl rfl mstart mgood]
    have hup : ∀ᵐ y ∂Pc, y ∈ E → Rt y = Rc y ∧ zoom₀ y ∈ F.startEvent ∧
        (F.box.toW (zoom₀ y), F.box.fromW (zoom₀ y)) ∈ T.good ∧ (qx y).1 ∈ F.K := by
      filter_upwards [up, hokx] with y h1 h2 hyE
      obtain ⟨hw, m, hArc, hpre, htl, hR⟩ := h1 hyE
      set u := F.box.toW (zoom₀ y) with hu
      have ok : (x u).OK J₀ J₁ .free r₀ r₁ ρ N₀ B₀ := h2 hw
      have a1 := M.arc _ ok m hArc
      have a2 := M.stop _ ok m _ hArc hpre
      rw [xrec] at a1 a2
      refine ⟨?_, hw, (memgood _ _).2 ⟨a2.1, htl⟩, by rw [hqx]; exact hw.2.2.1⟩
      have e2 : rdm (zc (F.box.crossing u), ι (F.box.fromW (zoom₀ y))) = rdm (zc (F.box.crossing u), m) := a2.2
      have e1 : (ι (F.box.crossing u)).join m = Rc y := hR.symm
      have e3 : T.mrec u (F.box.fromW (zoom₀ y)) = rdm (zc (F.box.crossing u), ι (F.box.fromW (zoom₀ y))) := by
        rw [Tmrec]
      rw [hRt, hGr, hqx]
      show (ι (F.box.crossing u)).join (physm (zc (F.box.crossing u), T.mrec u (F.box.fromW (zoom₀ y)))) = Rc y
      rw [e3, e2]
      show (ι (F.box.crossing u)).join (physm (zc (F.box.crossing u), rdm (zc (F.box.crossing u), m))) = Rc y
      rw [a1.2, e1]
    have hnull : Pc (toMeasurable Pc {y | y ∈ E ∧ Rt y ≠ Rc y}) = 0 := by
      rw [measure_toMeasurable]
      refine measure_eq_zero_iff_ae_notMem.2 ?_
      filter_upwards [hup] with y hy h
      exact h.2 (hy h.1).1
    have h1 : ∀ᵐ y ∂Pc, y ∈ E → y ∈ E₁ := by
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with y hy hyE
      rw [hE₁]
      exact ⟨hyE, hy⟩
    refine measure_mono_ae ?_
    filter_upwards [hup, h1, measure_eq_zero_iff_ae_notMem.1 hRec0] with y h2 h3 h4 hy
    obtain ⟨hyE, hyS⟩ := hy
    obtain ⟨e, hw, hg, hK⟩ := h2 hyE
    have hr : Rt y ∈ Rec := by
      by_contra h
      exact h4 ⟨h3 hyE, h⟩
    have hm : Rt y ∈ Sm := by rw [e]; exact hyS
    rw [hqx] at hK
    rw [hRt, hqx] at hm hr
    exact ⟨hw, hg, ⟨hK, hr⟩, hm⟩

end

end IGBlueprint.R11w.Rec
end

section
set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N11_4.R

open IGBlueprint

/-- `N11_3W` with `boxValid` in place of `BoxData.valid`. -/
def N11_3WR : Prop :=
  ∀ (k δ B H : ℝ), ordinary k → 0 < δ → 0 < B → 0 < H →
    ∀ (N : ℕ) (r : Side → ℝ), (∀ s, -2 < r s) → ∀ (F : BoxData), N11_4R.boxValid F N H →
    F.fixed.launch ∉ F.box.w →
    ∃ p M : ℝ, 0 < p ∧ 0 < M ∧
      arrivalsW F k r N B δ H p M ∧ departuresW F k r N B δ H p M

/-- **The single transition.** The constant depends on the two boxes and the bounds, not on the
data of the stroke, hence not on the strip level or the unobserved ends. -/
theorem single_transitionW (h11_1 : N11_1W) (h11_3 : N11_3WR) (k δ B H : ℝ) (hk : ordinary k) (hd : 0 < δ) (hB : 0 < B) (hH : 0 < H)
    (N n : ℕ) (r r' : Side → ℝ) (hr : ∀ s, -2 < r s) (hr' : ∀ s, -2 < r' s) (F G : BoxData) (hF : N11_4R.boxValid F N H)
    (hG : N11_4R.boxValid G N H) (hq : F.fixed.launch ∈ F.box.F '' {z ∈ EndBox.frame | 2 < z.re})
    (hqG : G.fixed.launch ∈ G.box.F '' {z ∈ EndBox.frame | 2 < z.re}) :
    ∃ M : ℝ, 0 < M ∧ ∀ T : Stroke n, T.ValidW F G k r r' N B δ H →
      IsFiniteMeasure (T.reference F k) ∧
      T.law F k ≤ ENNReal.ofReal M • T.reference F k ∧
      ∀ Z : Set (Curve × Curve), MeasurableSet Z → T.Supported F G k r r' δ Z →
        (T.reference F k).restrict Z ≤ ENNReal.ofReal M • T.law F k := by
  obtain ⟨p₁, M₁, hp₁, hM₁, _, hdep⟩ :=
    h11_3 k δ B H hk hd hB hH N r hr F hF (launch_notMem_w hF.1 hq)
  obtain ⟨p₃, M₃, hp₃, hM₃, harr, _⟩ :=
    h11_3 k δ B H hk hd hB hH N r' hr' G hG (launch_notMem_w hG.1 hqG)
  obtain ⟨g₃, ok₃, harr₁, _⟩ := harr
  obtain ⟨M₂, g₂, ok₂, _, hM₂, hcmp, _⟩ := h11_1 k δ B hk hd hB n N
  set c : ℝ := Real.exp M₁ * Real.exp M₂ * Real.exp M₃ with hc
  have hc0 : 0 < c := by positivity
  refine ⟨max c (c / (p₁ * p₃)), lt_max_of_lt_left hc0, fun T hT => ?_⟩
  obtain ⟨hfin, hup, hlo⟩ := front_boundsW T F k hF.1 hdep hT.dep hT.dom
  have := hfin
  have href : IsFiniteMeasure (T.reference F k) := by unfold Stroke.reference; infer_instance
  have hcr : Measurable F.box.crossing := N11_3Fin.meas_crossing hF.1
  -- the two other comparisons, at almost every front
  have mid : ∀ᵐ u ∂T.front F k, ∀ e : Curve → ℝ≥0∞, Measurable e →
      ∫⁻ m, e m ∂T.R (F.box.crossing u) ≤
          ENNReal.ofReal (Real.exp M₂) * ∫⁻ m, e m ∂(T.cmp u).law k false ∧
      ∫⁻ m, e m ∂(T.cmp u).law k false ≤
          ENNReal.ofReal (Real.exp M₂) * ∫⁻ m, e m ∂T.R (F.box.crossing u) := by
    filter_upwards [hT.mid] with u hu e he
    obtain ⟨hlog, _, _, hok, hbd⟩ := hcmp (T.cmp u) hu.1
    have b := lintegral_weight_bounds (M := M₂) hlog (hok.mono fun x hx => hbd x hx) e he
    rw [hu.2] at b
    refine ⟨b.1, ?_⟩
    have := mul_le_mul_right b.2 (ENNReal.ofReal (Real.exp M₂))
    rwa [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, add_neg_cancel,
      Real.exp_zero, ENNReal.ofReal_one, one_mul] at this
  have tail : ∀ᵐ u ∂T.front F k, ∀ᵐ m ∂(T.cmp u).law k false,
      T.L₂ (u, m) (T.E (u, m)) ≤ ENNReal.ofReal (Real.exp M₃) ∧
      (G.outer.room (T.Dref (F.box.crossing u) m) r' δ →
        ENNReal.ofReal (Real.exp (-M₃) * p₃) ≤ T.L₂ (u, m) (T.E (u, m))) := by
    filter_upwards [hT.far] with u hu
    filter_upwards [hu] with m hm
    obtain ⟨harrival, halt, hres⟩ := hm
    obtain ⟨h1, h2, hlog, hok, hbd⟩ := harr₁ (T.far u m) harrival
    have e0 : T.L₂ (u, m) (T.E (u, m)) =
        G.outer.complete (T.far u m).before.d k univ := by
      rw [← hres, Measure.restrict_apply_univ]
    have b := lintegral_weight_bounds (M := M₃) hlog (hok.mono fun x hx => hbd x hx)
      (fun _ => 1) measurable_const
    rw [lintegral_one, lintegral_one, ← e0] at b
    refine ⟨b.1.trans (mul_le_of_le_one_right' h1), fun hroom => ?_⟩
    rw [← halt] at hroom
    refine le_trans ?_ b.2
    rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
    refine mul_le_mul_right ?_ _
    have hne : G.outer.complete (T.far u m).alt.d k univ ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top h1
    calc ENNReal.ofReal p₃
        ≤ ENNReal.ofReal ((G.outer.complete (T.far u m).alt.d k).real univ) :=
          ENNReal.ofReal_le_ofReal (h2 hroom)
      _ = _ := ENNReal.ofReal_toReal hne
  have key : ∀ h : Curve × Curve → ℝ≥0∞, Measurable h →
      ∫⁻ z, h z ∂T.law F k ≤ ENNReal.ofReal c * ∫⁻ z, h z ∂T.reference F k ∧
      ((∀ z, h z ≠ 0 → F.openRoute T.dep r δ z.1) →
        (∀ᵐ u ∂T.front F k, ∀ᵐ m ∂(T.cmp u).law k false,
          h (F.box.crossing u, m) ≠ 0 → G.outer.room (T.Dref (F.box.crossing u) m) r' δ) →
        ∫⁻ z, h z ∂T.reference F k ≤ ENNReal.ofReal (c / (p₁ * p₃)) * ∫⁻ z, h z ∂T.law F k) := by
    intro h hh
    set Φ : Curve → ℝ≥0∞ := fun s => ∫⁻ m, h (s, m) ∂T.R s with hΦ
    have Φm : Measurable Φ := Measurable.lintegral_kernel_prod_right' (κ := T.R) hh
    have eref : ∫⁻ z, h z ∂T.reference F k = ∫⁻ s, Φ s ∂F.base k := by
      unfold Stroke.reference
      rw [Measure.lintegral_compProd hh]
    have hs : ∀ u : Curve, Measurable fun m => h (F.box.crossing u, m) := fun u =>
      hh.comp measurable_prodMk_left
    rw [lintegral_lawW T F G k hF.1 hT h hh, eref]
    constructor
    · have step : ∫⁻ u, ∫⁻ m, h (F.box.crossing u, m) * T.L₂ (u, m) (T.E (u, m))
          ∂(T.cmp u).law k false ∂T.front F k ≤
          ∫⁻ u, ENNReal.ofReal (Real.exp M₃) * (ENNReal.ofReal (Real.exp M₂) *
            Φ (F.box.crossing u)) ∂T.front F k := by
        refine lintegral_mono_ae ?_
        filter_upwards [mid, tail] with u hu ht
        refine le_trans (lintegral_mono_ae (g := fun m =>
          ENNReal.ofReal (Real.exp M₃) * h (F.box.crossing u, m)) (ht.mono fun m hm => ?_)) ?_
        · rw [mul_comm]
          exact mul_le_mul_left hm.1 _
        · rw [lintegral_const_mul _ (hs u)]
          exact mul_le_mul_right (hu _ (hs u)).2 _
      refine step.trans ?_
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine (mul_le_mul_right (mul_le_mul_right (hup Φ Φm) _) _).trans (le_of_eq ?_)
      rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
        ← ENNReal.ofReal_mul (by positivity)]
      congr 2
      rw [hc]
      ring
    · intro hsupp hroom
      have hΦsupp : ∀ s, Φ s ≠ 0 → F.openRoute T.dep r δ s := by
        intro s hs0
        by_contra hcon
        apply hs0
        have : (fun m => h (s, m)) = 0 := by
          funext m
          by_contra hm
          exact hcon (hsupp (s, m) hm)
        show lintegral (T.R s) (fun m => h (s, m)) = 0
        rw [this]
        exact lintegral_zero
      set a : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-M₃) * p₃) with ha
      have step : ∫⁻ u, a * Φ (F.box.crossing u) ∂T.front F k ≤
          ENNReal.ofReal (Real.exp M₂) * ∫⁻ u, ∫⁻ m, h (F.box.crossing u, m) *
            T.L₂ (u, m) (T.E (u, m)) ∂(T.cmp u).law k false ∂T.front F k := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_mono_ae ?_
        filter_upwards [mid, tail, hroom] with u hu ht hroomu
        refine (mul_le_mul_right (hu _ (hs u)).1 a).trans ?_
        rw [mul_left_comm]
        refine mul_le_mul_right ?_ _
        rw [← lintegral_const_mul _ (hs u)]
        refine lintegral_mono_ae ((ht.and hroomu).mono fun m hm => ?_)
        by_cases h0 : h (F.box.crossing u, m) = 0
        · simp [h0]
        rw [mul_comm]
        exact mul_le_mul_right (hm.1.2 (hm.2 h0)) _
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at step
      have low := (mul_le_mul_right (hlo Φ Φm hΦsupp) a).trans step
      set b : ℝ≥0∞ := ENNReal.ofReal (Real.exp M₁ * Real.exp M₃ / (p₁ * p₃)) with hb
      have e1 : b * (a * ENNReal.ofReal (Real.exp (-M₁)) * ENNReal.ofReal p₁) = 1 := by
        rw [ha, hb, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one]
        congr 1
        rw [Real.exp_neg, Real.exp_neg]
        field_simp
      have := mul_le_mul_right low b
      have e2 : b * (a * (ENNReal.ofReal (Real.exp (-M₁)) * (ENNReal.ofReal p₁ *
          ∫⁻ s, Φ s ∂F.base k))) = ∫⁻ s, Φ s ∂F.base k := by
        rw [← mul_assoc (ENNReal.ofReal (Real.exp (-M₁))), ← mul_assoc a,
          ← mul_assoc a (ENNReal.ofReal (Real.exp (-M₁))), ← mul_assoc b, e1, one_mul]
      rw [e2, ← mul_assoc, hb, ← ENNReal.ofReal_mul (by positivity)] at this
      refine this.trans (le_of_eq ?_)
      congr 2
      rw [hc]
      ring
  refine ⟨href, ?_, fun Z hZ hZr => ?_⟩
  · refine Measure.le_iff.2 fun S hS => ?_
    have := (key (S.indicator 1) (measurable_one.indicator hS)).1
    rw [lintegral_indicator_one hS, lintegral_indicator_one hS] at this
    rw [Measure.smul_apply, smul_eq_mul]
    exact this.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_left _ _)) _)
  · refine Measure.le_iff.2 fun S hS => ?_
    have := (key ((S ∩ Z).indicator 1) (measurable_one.indicator (hS.inter hZ))).2
      (fun z hz => hZr.1 z (mem_of_indicator_ne_zero hz).2)
      (hZr.2.mono fun u hu => hu.mono fun m hm h0 => hm (mem_of_indicator_ne_zero h0).2)
    rw [lintegral_indicator_one (hS.inter hZ), lintegral_indicator_one (hS.inter hZ)] at this
    rw [Measure.restrict_apply hS, Measure.smul_apply, smul_eq_mul]
    exact this.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_right _ _))
      (measure_mono inter_subset_left))

def SingleW : Prop :=
  ∀ (k δ B H : ℝ), ordinary k → 0 < δ → 0 < B → 0 < H →
    ∀ (N n : ℕ) (r r' : Side → ℝ), (∀ s, -2 < r s) → (∀ s, -2 < r' s) → ∀ (F G : BoxData), N11_4R.boxValid F N H →
      N11_4R.boxValid G N H → F.fixed.launch ∈ F.box.F '' {z ∈ EndBox.frame | 2 < z.re} →
      G.fixed.launch ∈ G.box.F '' {z ∈ EndBox.frame | 2 < z.re} →
      ∃ M : ℝ, 0 < M ∧ ∀ T : Stroke n, T.ValidW F G k r r' N B δ H →
        IsFiniteMeasure (T.reference F k) ∧
        T.law F k ≤ ENNReal.ofReal M • T.reference F k ∧
        ∀ Z : Set (Curve × Curve), MeasurableSet Z → T.Supported F G k r r' δ Z →
          (T.reference F k).restrict Z ≤ ENNReal.ofReal M • T.law F k

theorem singleW (h11_1 : N11_1W) (h11_3 : N11_3WR) : SingleW :=
  fun k δ B H hk hd hB hH N n r r' hr hr' F G hF hG hq hqG =>
    single_transitionW h11_1 h11_3 k δ B H hk hd hB hH N n r r' hr hr' F G hF hG hq hqG

end IGBlueprint.Lib.N11_4.R
end

section
/-!
# 11.4, `redraw_record`: a set of records which is null for the protected chord on the tube test is
null for the redrawn chord on the same test

(IG.tex, lem:stripfactor, "Comparison with the middle reference", last paragraph.)

This file is a ROOT. The redrawn chord is read at the first hit of `w` (`redrawn_data`, from the named
statement `RedrawPieces`); it needs no departure or arrival comparison. The protected chord is read as a stroke
through the two boxes of the same junctions (`strokes_of_rec`, with the records of the redrawn chord
among its records), from `Pieces` and `ReadPieces0`. What is not proved here about the passage between
the two chords is `ChordCompare`: a statement on the two chords after departures with the same
crossing. The single transition on both sides is proved here.
-/

set_option autoImplicit false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.unusedVariables false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Root11_4Redraw

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N11_4Protected
open IGBlueprint.Lib.N11_4Gate IGBlueprint.Lib.N11_4ProtectedStroke
open IGBlueprint.R11w.Redrawn IGBlueprint.R11w.Rec

/-- `ReadPieces`, for copies of labels without the condition on unused shield labels. -/
def ReadPieces0 (k : ℝ) (p : Profile) : Prop :=
  ∀ (c : Side → Curve), ∀ᶠ L : ℝ in atTop, ∀ A : Scheme, Admissible0 p L A → ∀ J₀ J₁ : Junction,
    MidChord.Ends J₀ J₁ → J₀.e = .bottom → J₁.e = .top → J₀.p = p → J₀.L = L → J₀.A = A .bottom → J₁.A = A .top →
    ∃ Dmin : ℝ, ∀ C : Copy A, C.compatible → ∀ D : ℝ, p.clearEnds (D - 40*L) → ∀ out, ∀ D₀ D₁ : ℝ,
      Dmin ≤ D₀ → Dmin ≤ D₁ →
      C.label out .bottom = J₀.A.mid J₀.i → C.label out .top = J₁.A.mid J₁.i →
      C.height L D out .bottom = h₀ J₀ D₀ → C.height L D out .top = h₁ J₁ D₁ →
        ReadUp k J₀ J₁ (base k p) c D₀ D₁ (p.reference k) (C.mTest L D out false) (C.middle L D out) ∧
        ReadDown k J₀ J₁ (base k p) c D₀ D₁ (J₀.A.mid J₀.i).longer (J₁.A.mid J₁.i).longer (p.reference k)
          (C.mTest L D out false) (C.mTest L D out true) (C.middle L D out)

/-- The arcs of the protected chord after the departure `u` whose record lies in `Z`. -/
def protArcs (k : ℝ) (p : Profile) (J₀ J₁ : Junction) (c : Side → Curve) (D₀ D₁ : ℝ) (Z : Set Curve)
    (u : Curve) : Set Curve :=
  {μ | ∃ m, (xm k J₀ (base k p) c D₀ D₁ u).Arc J₀ J₁ .free m ∧ m.Prefix μ ∧
    (zoomEnd J₀.e (-(h₀ J₀ D₀)) ((box₀ J₀).box.crossing u)).join m ∈ Z}

/-- The arcs of the redrawn chord after the departure `u` whose record lies in `Z`. -/
def redrawArcs (k : ℝ) (p : Profile) (J₀ J₁ : Junction) (w : Walks) (D₀ D₁ : ℝ) (Z : Set Curve)
    (u : Curve) : Set Curve :=
  {μ | ∃ m, (xm k J₀ (redrawData k p (shields w)) (flanks w) D₀ D₁ u).Arc J₀ J₁ .redraw m ∧ m.Prefix μ ∧
    (zoomEnd J₀.e (-(h₀ J₀ D₀)) ((box₀ J₀).box.crossing u)).join m ∈ Z}

/-- The comparison of the two chords after departures with the same crossing, for one copy: for almost
every departure `u'` of the redrawn chord there is a departure `u` of the protected chord, taken from a
given set of full measure, with the same crossing, such that a set of records of the tube test which the
protected chord does not charge after `u` is not charged by the redrawn chord after `u'`. -/
def Compare (k : ℝ) (p : Profile) (L : ℝ) {A : Scheme} (C : Copy A) (D : ℝ) (out : Bool)
    (J₀ J₁ : Junction) (c : Side → Curve) (D₀ D₁ : ℝ) : Prop :=
  ∀ w ∈ C.wTest p L D, ∀ G : Set Curve, (∀ᵐ u ∂fr k J₀ (base k p) D₀, u ∈ G) →
    ∀ Z : Set Curve, MeasurableSet Z → Z ⊆ C.middle L D out '' C.mTest L D out false →
      ∀ᵐ u' ∂fr k J₀ (redrawData k p (shields w)) D₀, (box₀ J₀).box.crossing u' ∈ (box₀ J₀).K →
        ∃ u ∈ G, (box₀ J₀).box.crossing u = (box₀ J₀).box.crossing u' ∧
          ((sd k J₀ (base k p) D₀ u).law k (protArcs k p J₀ J₁ c D₀ D₁ Z u) = 0 →
            (sd k J₀ (redrawData k p (shields w)) D₀ u').law k (redrawArcs k p J₀ J₁ w D₀ D₁ Z u') = 0)

/-- PART, not proved: `Compare` for large heights, when both chords are admissible at the two cuts. -/
def ChordCompare (k : ℝ) (p : Profile) : Prop :=
  ∀ᶠ L : ℝ in atTop, ∀ A : Scheme, Admissible0 p L A → ∀ J₀ J₁ : Junction,
    MidChord.Ends J₀ J₁ → J₀.e = .bottom → J₁.e = .top → J₀.p = p → J₀.L = L → J₀.A = A .bottom → J₁.A = A .top →
    ∃ Dmin : ℝ, ∀ C : Copy A, C.compatible → ∀ D : ℝ, p.clearEnds (D - 40*L) → ∀ out, ∀ D₀ D₁ : ℝ,
      Dmin ≤ D₀ → Dmin ≤ D₁ →
      C.label out .bottom = J₀.A.mid J₀.i → C.label out .top = J₁.A.mid J₁.i →
      C.height L D out .bottom = h₀ J₀ D₀ → C.height L D out .top = h₁ J₁ D₁ →
      ∀ (c : Side → Curve) (r₀ r₁ : Side → ℝ) (ρ : Side → Sph → ℝ) (N₀ : ℕ) (B₀ : ℝ),
        ChordAt k J₀ J₁ (base k p) c D₀ D₁ r₀ r₁ ρ N₀ B₀ → Compare k p L C D out J₀ J₁ c D₀ D₁

/-- One chord as a stroke through the two boxes `F` (departure) and `G` (arrival), with the data
which the single transition asks for. -/
structure Half (F : BoxData) (k : ℝ) where
  G : BoxData
  N : ℕ
  n : ℕ
  B : ℝ
  δ : ℝ
  H : ℝ
  r : Side → ℝ
  r' : Side → ℝ
  T : Stroke n
  B_pos : 0 < B
  δ_pos : 0 < δ
  H_pos : 0 < H
  r_gt : ∀ s, -2 < r s
  r'_gt : ∀ s, -2 < r' s
  F_valid : IGBlueprint.Lib.N11_4R.boxValid F N H
  G_valid : IGBlueprint.Lib.N11_4R.boxValid G N H
  F_far : F.fixed.launch ∈ F.box.F '' {z ∈ EndBox.frame | 2 < z.re}
  G_far : G.fixed.launch ∈ G.box.F '' {z ∈ EndBox.frame | 2 < z.re}
  valid : T.ValidW F G k r r' N B δ H

/-- The single transition, as absolute continuity: from above everywhere, from below where there is
room. -/
theorem Half.bounds {F : BoxData} {k : ℝ} (h1 : N11_1W) (h3 : R.N11_3WR) (hk : ordinary k) (X : Half F k) :
    X.T.law F k ≪ X.T.reference F k ∧
      ∀ Z : Set (Curve × Curve), MeasurableSet Z → X.T.Supported F X.G k X.r X.r' X.δ Z →
        (X.T.reference F k).restrict Z ≪ X.T.law F k := by
  obtain ⟨M, _, h⟩ := R.single_transitionW h1 h3 k X.δ X.B X.H hk X.δ_pos X.B_pos X.H_pos X.N X.n
    X.r X.r' X.r_gt X.r'_gt F X.G X.F_valid X.G_valid X.F_far X.G_far
  obtain ⟨_, up, low⟩ := h X.T X.valid
  exact ⟨Measure.absolutelyContinuous_of_le_smul up,
    fun Z hZ hr => Measure.absolutelyContinuous_of_le_smul (low Z hZ hr)⟩

/-- The two laws of a valid comparison have the same null sets. -/
theorem cmp_ac (h1 : N11_1W) {k δ B : ℝ} (hk : ordinary k) (hδ : 0 < δ) (hB : 0 < B) (n N : ℕ)
    (C : Comparison n) (hC : Comparison.validW C N B δ) :
    C.law k false ≪ C.law k true ∧ C.law k true ≪ C.law k false := by
  obtain ⟨M, g, ok, _, _, hcmp, _⟩ := h1 k δ B hk hδ hB n N
  obtain ⟨hlog, _, _, hok, hbd⟩ := hcmp C hC
  have key := fun (S : Set _) (hS : MeasurableSet S) =>
    lintegral_weight_bounds (M := M) hlog (hok.mono fun x hx => hbd x hx) (S.indicator 1)
      (measurable_one.indicator hS)
  constructor
  · refine Measure.AbsolutelyContinuous.mk fun S hS h0 => ?_
    have b := (key S hS).2
    rw [lintegral_indicator_one hS, lintegral_indicator_one hS, h0] at b
    have := le_antisymm b bot_le
    exact (mul_eq_zero.1 this).resolve_left (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
  · refine Measure.AbsolutelyContinuous.mk fun S hS h0 => ?_
    have b := (key S hS).1
    rw [lintegral_indicator_one hS, lintegral_indicator_one hS, h0, mul_zero] at b
    exact le_antisymm b bot_le

/-- The protected side: a set of records of the redrawn stroke which the protected chord does not charge
on the test is not charged by the protected chord after almost any departure. -/
theorem protected_null {k : ℝ} (hk : ordinary k) {p : Profile} (hgood : (base k p).good)
    (hlegal : (p.protectedWord k).legal) (hdep : DepartureStmt) (harr : ArrivalLocalStmt) (hmid : MiddleStmt)
    (h1 : N11_1W) (h3 : R.N11_3WR) {L : ℝ} {A : Scheme} {w : Walks} {E E' : Set Curve} {Rc : Curve → Curve}
    (X : XData k p L A w E Rc) {c : Side → Curve} {r₀ r₁ : Side → ℝ} {ρ : Side → Sph → ℝ} {N₀ : ℕ} {B₀ : ℝ}
    (hr₀ : ∀ s, -2 < r₀ s) (hr₁ : ∀ s, -2 < r₁ s) (hρ : ∀ s, Measurable (ρ s))
    (Sx : ChordAt k X.J₀ X.J₁ (base k p) c X.D₀ X.D₁ r₀ r₁ ρ N₀ B₀) (mE : MeasurableSet E)
    (up : ReadUp k X.J₀ X.J₁ (base k p) c X.D₀ X.D₁ (p.reference k) E Rc)
    (down : ReadDown k X.J₀ X.J₁ (base k p) c X.D₀ X.D₁ (X.J₀.A.mid X.J₀.i).longer
      (X.J₁.A.mid X.J₁.i).longer (p.reference k) E E' Rc)
    (sub : E' ⊆ E) (Z : Set Curve) (mZ : MeasurableSet Z) (hZ : Z ⊆ X.Rec)
    (hnull : p.reference k (E ∩ Rc ⁻¹' Z) = 0) :
    ∀ᵐ u ∂fr k X.J₀ (base k p) X.D₀, (box₀ X.J₀).box.crossing u ∈ (box₀ X.J₀).K →
      (sd k X.J₀ (base k p) X.D₀ u).law k (protArcs k p X.J₀ X.J₁ c X.D₀ X.D₁ Z u) = 0 := by
  have Jok₀ := X.ok₀
  have Jok₁ := X.ok₁
  -- the three statements at these junctions
  obtain ⟨N1, B1, δ1, H1, hB1, hδ1, hH1, hF1, hdep1⟩ := hdep X.J₀ Jok₀ .free trivial X.used_mid₀ r₀ hr₀ N₀ B₀
  obtain ⟨N2, B2, δ2, H2, hB2, hδ2, hH2, hF2, alt₂, place₂, _, harr2⟩ :=
    harr X.J₁ Jok₁ .free trivial X.used_mid₁ r₁ hr₁ N₀ B₀
  obtain ⟨N3, B3, δ3, hB3, hδ3, Cm, alt₃, place₃, _, hker, hval, _⟩ :=
    hmid X.J₀ X.J₁ X.ends .free trivial trivial r₀ r₁ hr₀ hr₁ ρ hρ N₀ B₀
  set N : ℕ := N1 + N2 + N3 + (X.J₀.A.mid X.J₀.i).longer.n + (X.J₁.A.mid X.J₁.i).longer.n with hN
  set B : ℝ := B1 + B2 + B3 with hB
  set H : ℝ := H1 + H2 with hH
  set δ : ℝ := min δ1 (min δ2 δ3) with hδd
  have hδ : 0 < δ := lt_min hδ1 (lt_min hδ2 hδ3)
  have Bpos : 0 < B := by linarith
  have Hpos : 0 < H := by linarith
  have n1 : N1 ≤ N := by omega
  have n2 : N2 ≤ N := by omega
  have n3 : N3 ≤ N := by omega
  have b1 : B1 ≤ B := by linarith
  have b2 : B2 ≤ B := by linarith
  have b3 : B3 ≤ B := by linarith
  have d1 : δ ≤ δ1 := min_le_left _ _
  have d2 : δ ≤ δ2 := (min_le_right _ _).trans (min_le_left _ _)
  have d3 : δ ≤ δ3 := (min_le_right _ _).trans (min_le_right _ _)
  have e1 : H1 ≤ H := by linarith
  have e2 : H2 ≤ H := by linarith
  have bF : BoxOK (box₀ X.J₀) N H := ⟨boxValid_monoR n1 e1 hF1, X.far₀⟩
  have bG : BoxOK (box₁ X.J₁) N H := ⟨boxValid_monoR n2 e2 hF2, X.far₁⟩
  have nar₀ : Narrower (box₀ X.J₀) (X.J₀.A.mid X.J₀.i).longer N :=
    ⟨X.narrow₀.valid, by omega, X.narrow₀.follows⟩
  have nar₁ : Narrower (box₁ X.J₁) (X.J₁.A.mid X.J₁.i).longer N :=
    ⟨X.narrow₁.valid, by omega, X.narrow₁.follows⟩
  obtain ⟨Ac, hAc, hAd, -, hopen⟩ := hdep1 ⟨X.D₀, base k p, c⟩ Sx.depart
  obtain ⟨Rm, rdm, physm, Kpm, m1, m2, m3, m4, mx⟩ := hker k hk
  have M : MidFacts k X.J₀ X.J₁ r₀ r₁ ρ N₀ B₀ N B δ Cm Rm rdm physm Kpm :=
    { fin := m1
      meas_rd := m2
      meas_phys := m3
      meas_Kp := m4
      valid := fun y hy => validW_mono n3 b3 d3 (hval y hy).1
      ref := fun y hy => (mx y hy).1
      law := fun y hy => (mx y hy).2.1
      arc := fun y hy => (mx y hy).2.2.1
      pre := fun y hy => (mx y hy).2.2.2.1
      ae := fun y hy => (mx y hy).2.2.2.2.1
      stop := fun y hy => (mx y hy).2.2.2.2.2 }
  have := M.fin
  obtain ⟨T, g, Rec, hsub, hT, hTn, mg, mRec, mW, gdef, Td, TR, supp, lawdown, _⟩ :=
    strokes_of_rec hk hgood hlegal X.bottom Sx bF bG nar₀ nar₁ Ac
      (departureW_mono n1 b1 hδ d1 e1 hAc) hAd
      (fun cr hcr => openRoute_mono d1 (hopen (by simp) X.used₀ cr hcr))
      alt₂ (fun y hy => by
        obtain ⟨A₂, a1, a2, a3, a4, -⟩ := harr2 y hy
        exact ⟨A₂, arrivalW_mono n2 b2 d2 e2 a1, a2, a3, room_mono d2 (a4 (by simp) X.used₁)⟩)
      Cm Rm rdm physm Kpm M (base_law k p) mE up down X.Rec X.mRec X.hRec
  -- the narrowed stroke does not charge the records
  have law0 : (narrowStroke T (X.J₁.A.mid X.J₁.i).longer).law (narrowBox (box₀ X.J₀) (X.J₀.A.mid X.J₀.i).longer) k
      ({q : Curve × Curve | q.1 ∈ (box₀ X.J₀).K ∧ g q ∈ Rec} ∩ g ⁻¹' Z) = 0 :=
    le_antisymm ((lawdown Z mZ).trans (le_of_eq
      (measure_mono_null (inter_subset_inter_left _ sub) hnull))) bot_le
  let Y : Half (narrowBox (box₀ X.J₀) (X.J₀.A.mid X.J₀.i).longer) k :=
    { G := narrowBox (box₁ X.J₁) (X.J₁.A.mid X.J₁.i).longer, N := N, n := 3, B := B, δ := δ, H := H,
      r := r₀, r' := r₁, T := narrowStroke T (X.J₁.A.mid X.J₁.i).longer, B_pos := Bpos, δ_pos := hδ,
      H_pos := Hpos, r_gt := hr₀, r'_gt := hr₁, F_valid := valid_narrow bF.1 nar₀,
      G_valid := valid_narrow bG.1 nar₁, F_far := bF.2, G_far := bG.2, valid := hTn }
  have low := (Y.bounds h1 h3 hk).2 _ mW supp
  have ref0 : (narrowStroke T (X.J₁.A.mid X.J₁.i).longer).reference
      (narrowBox (box₀ X.J₀) (X.J₀.A.mid X.J₀.i).longer) k
      ({q : Curve × Curve | q.1 ∈ (box₀ X.J₀).K ∧ g q ∈ Rec} ∩ g ⁻¹' Z) = 0 := by
    have h := low law0
    rw [Measure.restrict_apply (mW.inter (mZ.preimage mg))] at h
    rwa [inter_eq_left.2 inter_subset_left] at h
  -- the reference of the middle, at almost every crossing
  have mS : MeasurableSet ({q : Curve × Curve | q.1 ∈ (box₀ X.J₀).K ∧ g q ∈ Rec} ∩ g ⁻¹' Z) :=
    mW.inter (mZ.preimage mg)
  have mK : MeasurableSet (box₀ X.J₀).K := bF.1.2.2.2.2.2.2.1.1
  set f : Curve → ℝ≥0∞ := (box₀ X.J₀).K.indicator (fun cr => T.R cr {v | g (cr, v) ∈ Z}) with hf
  have := T.finR
  have mf : Measurable f :=
    (Kernel.measurable_kernel_prodMk_left (mZ.preimage mg)).indicator mK
  have : IsFiniteMeasure ((box₀ X.J₀).base k) := by
    obtain ⟨_, _, _, _, _, hd⟩ := h3 k δ B H hk hδ Bpos Hpos N r₀ hr₀ (box₀ X.J₀) bF.1
      (launch_notMem_w bF.1.1 bF.2)
    exact hd.1
  have f0 : ∫⁻ cr, f cr ∂(box₀ X.J₀).base k = 0 := by
    have e : (narrowStroke T (X.J₁.A.mid X.J₁.i).longer).reference
        (narrowBox (box₀ X.J₀) (X.J₀.A.mid X.J₀.i).longer) k = (box₀ X.J₀).base k ⊗ₘ T.R := rfl
    rw [e, Measure.compProd_apply mS] at ref0
    rw [← ref0]
    refine lintegral_congr fun cr => ?_
    by_cases hcr : cr ∈ (box₀ X.J₀).K
    · rw [hf, indicator_of_mem hcr]
      congr 1
      ext v
      exact ⟨fun h => ⟨⟨hcr, hZ.trans hsub h⟩, h⟩, fun h => h.2⟩
    · rw [hf, indicator_of_notMem hcr]
      symm
      refine measure_mono_null (t := ∅) (fun v hv => ?_) measure_empty
      exact hcr hv.1.1
  -- transfer to the departures of the protected chord
  obtain ⟨_, _, _, _, _, hd⟩ := h3 k δ B H hk hδ Bpos Hpos N r₀ hr₀ (box₀ X.J₀) bF.1
    (launch_notMem_w bF.1.1 bF.2)
  obtain ⟨_, hup, _⟩ := front_boundsW T (box₀ X.J₀) k bF.1.1 hd hT.dep hT.dom
  have efront : T.front (box₀ X.J₀) k = fr k X.J₀ (base k p) X.D₀ := by
    show ((T.d.law k).restrict (box₀ X.J₀).startEvent).map (box₀ X.J₀).box.toW = _
    rw [Td]; rfl
  have mcr : Measurable (box₀ X.J₀).box.crossing := N11_3Fin.meas_crossing bF.1.1
  have f1 : ∫⁻ u, f ((box₀ X.J₀).box.crossing u) ∂fr k X.J₀ (base k p) X.D₀ = 0 := by
    have h := hup f mf
    rw [efront, f0, mul_zero] at h
    exact le_antisymm h bot_le
  rw [lintegral_eq_zero_iff (mf.fun_comp mcr)] at f1
  filter_upwards [f1, Sx.middle] with u hu hm hK
  have ok := hm.1
  have xrec : (xm k X.J₀ (base k p) c X.D₀ X.D₁ u).record X.J₀ .free =
      ((X.D₀, X.D₁), c, (box₀ X.J₀).box.crossing u) := by
    show ((X.D₀, X.D₁), c, (box₀ X.J₀).box.crossing
      (zoomEnd X.J₀.e (h₀ X.J₀ X.D₀) (zoomEnd X.J₀.e (-(h₀ X.J₀ X.D₀)) u))) = _
    rw [zoom_neg_cancel]
  set x := xm k X.J₀ (base k p) c X.D₀ X.D₁ u with hx
  set cr := (box₀ X.J₀).box.crossing u with hcrd
  have hR : T.R cr {v | g (cr, v) ∈ Z} = 0 := by
    have : f cr = 0 := hu
    rwa [hf, indicator_of_mem hK] at this
  have mV : MeasurableSet {v | g (cr, v) ∈ Z} := mZ.preimage (mg.comp measurable_prodMk_left)
  have htrue : (Cm x).law k true {v | g (cr, v) ∈ Z} = 0 := by
    rw [M.ref _ ok, xrec, ← TR cr]; exact hR
  have hfalse : (Cm x).law k false {v | g (cr, v) ∈ Z} = 0 :=
    (cmp_ac h1 hk hδ Bpos 3 N (Cm x) (M.valid _ ok)).1 htrue
  have mrd : Measurable fun m => rdm (x.record X.J₀ .free, m) := M.meas_rd.comp measurable_prodMk_left
  rw [M.law _ ok, Measure.map_apply mrd mV, Measure.restrict_apply (mV.preimage mrd)] at hfalse
  refine measure_mono_null (fun μ hμ => ?_) hfalse
  obtain ⟨m, hArc, hpre, hmZ⟩ := hμ
  obtain ⟨s1, s2⟩ := M.stop _ ok m μ hArc hpre
  obtain ⟨_, a2⟩ := M.arc _ ok m hArc
  refine ⟨?_, s1⟩
  show g (cr, rdm (x.record X.J₀ .free, μ)) ∈ Z
  rw [s2, gdef]
  show (zoomEnd X.J₀.e (-(h₀ X.J₀ X.D₀)) cr).join
    (physm (((X.D₀, X.D₁), c, cr), rdm (x.record X.J₀ .free, m))) ∈ Z
  rw [← xrec, a2]
  exact hmZ

/-- The redrawn side: a set of records which the redrawn chord does not charge after almost any
departure is not charged by the redrawn chord on the test. Only the domain Markov property at the first
hit of `w` and the reading of the middle enter. -/
theorem redrawn_null {k : ℝ} (hk : ordinary k) {p : Profile} {L : ℝ}
    {A : Scheme} {w : Walks} {E : Set Curve} {Rc : Curve → Curve} (X : XData k p L A w E Rc)
    (Z : Set Curve) (mZ : MeasurableSet Z)
    (h0 : ∀ᵐ u ∂fr k X.J₀ (redrawData k p (shields w)) X.D₀, (box₀ X.J₀).box.crossing u ∈ (box₀ X.J₀).K →
      (sd k X.J₀ (redrawData k p (shields w)) X.D₀ u).law k (redrawArcs k p X.J₀ X.J₁ w X.D₀ X.D₁ Z u) = 0) :
    p.redraw k (shields w) (E ∩ Rc ⁻¹' Z) = 0 :=
  (read_up hk X.good X.legal X.launch X.goal X.bottom X.mid X.box₀ok X.box₀K X.arcs₀ X.rd X.phys X.Kp X.reading
    (redrawData_law k p (shields w)) X.up X.mE).2 Z mZ h0

/-- The conclusion for one copy and one choice of walks, from the data of the redrawn stroke, the
reading of the protected chord and the comparison of the two chords. -/
theorem redraw_of_data {k : ℝ} (hk : ordinary k) {p : Profile} (hgood : (base k p).good)
    (hlegal : (p.protectedWord k).legal) (hdep : DepartureStmt) (harr : ArrivalLocalStmt) (hmid : MiddleStmt)
    (h1 : N11_1W) (h3 : R.N11_3WR) {L : ℝ} {A : Scheme} {w : Walks} {E E' : Set Curve} {Rc : Curve → Curve}
    (X : XData k p L A w E Rc) {c : Side → Curve} {r₀ r₁ : Side → ℝ} {ρ : Side → Sph → ℝ} {N₀ : ℕ} {B₀ : ℝ}
    (hr₀ : ∀ s, -2 < r₀ s) (hr₁ : ∀ s, -2 < r₁ s) (hρ : ∀ s, Measurable (ρ s))
    (Sx : ChordAt k X.J₀ X.J₁ (base k p) c X.D₀ X.D₁ r₀ r₁ ρ N₀ B₀) (mE : MeasurableSet E)
    (up : ReadUp k X.J₀ X.J₁ (base k p) c X.D₀ X.D₁ (p.reference k) E Rc)
    (down : ReadDown k X.J₀ X.J₁ (base k p) c X.D₀ X.D₁ (X.J₀.A.mid X.J₀.i).longer
      (X.J₁.A.mid X.J₁.i).longer (p.reference k) E E' Rc)
    (sub : E' ⊆ E)
    (cmp : ∀ G : Set Curve, (∀ᵐ u ∂fr k X.J₀ (base k p) X.D₀, u ∈ G) →
      ∀ Z : Set Curve, MeasurableSet Z → Z ⊆ Rc '' E →
      ∀ᵐ u' ∂fr k X.J₀ (redrawData k p (shields w)) X.D₀, (box₀ X.J₀).box.crossing u' ∈ (box₀ X.J₀).K →
        ∃ u ∈ G, (box₀ X.J₀).box.crossing u = (box₀ X.J₀).box.crossing u' ∧
          ((sd k X.J₀ (base k p) X.D₀ u).law k (protArcs k p X.J₀ X.J₁ c X.D₀ X.D₁ Z u) = 0 →
            (sd k X.J₀ (redrawData k p (shields w)) X.D₀ u').law k
              (redrawArcs k p X.J₀ X.J₁ w X.D₀ X.D₁ Z u') = 0))
    (S : Set Curve) (mS : MeasurableSet S) (h0 : p.reference k (E ∩ Rc ⁻¹' S) = 0) :
    p.redraw k (shields w) (E ∩ Rc ⁻¹' S) = 0 := by
  set Z : Set Curve := S ∩ X.Rec with hZdef
  have mZ : MeasurableSet Z := mS.inter X.mRec
  have hZ : Z ⊆ X.Rec := inter_subset_right
  have prot : p.reference k (E ∩ Rc ⁻¹' Z) = 0 :=
    measure_mono_null (inter_subset_inter_right _ (preimage_mono inter_subset_left)) h0
  have G := protected_null hk hgood hlegal hdep harr hmid h1 h3 X hr₀ hr₁ hρ Sx mE up down sub Z mZ hZ prot
  have hZim : Z ⊆ Rc '' E := fun r hr => by
    obtain ⟨x, hx, hxr⟩ := X.hRec r (hZ hr)
    exact ⟨x, hx, hxr⟩
  have red : ∀ᵐ u ∂fr k X.J₀ (redrawData k p (shields w)) X.D₀, (box₀ X.J₀).box.crossing u ∈ (box₀ X.J₀).K →
      (sd k X.J₀ (redrawData k p (shields w)) X.D₀ u).law k
        (redrawArcs k p X.J₀ X.J₁ w X.D₀ X.D₁ Z u) = 0 := by
    have := cmp {u | (box₀ X.J₀).box.crossing u ∈ (box₀ X.J₀).K →
      (sd k X.J₀ (base k p) X.D₀ u).law k (protArcs k p X.J₀ X.J₁ c X.D₀ X.D₁ Z u) = 0} G Z mZ hZim
    filter_upwards [this] with u' hu' hK
    obtain ⟨u, hu, e, imp⟩ := hu' hK
    have hu0 : (box₀ X.J₀).box.crossing u ∈ (box₀ X.J₀).K →
        (sd k X.J₀ (base k p) X.D₀ u).law k (protArcs k p X.J₀ X.J₁ c X.D₀ X.D₁ Z u) = 0 := hu
    exact imp (hu0 (by rw [e]; exact hK))
  have onZ := redrawn_null hk X Z mZ red
  refine measure_mono_null (t := (E ∩ Rc ⁻¹' Z) ∪ (E ∩ Rc ⁻¹' X.Recᶜ)) (fun x hx => ?_)
    (measure_union_null onZ X.hRecN)
  by_cases hr : Rc x ∈ X.Rec
  · exact Or.inl ⟨hx.1, hx.2, hr⟩
  · exact Or.inr ⟨hx.1, hr⟩

/-- `redraw_record` of CompareRoot, with `N11_3WR` for `N11_3W`, from the three frame statements, the
statements on the two chords and their reading, and `ChordCompare`. -/
theorem redraw_record_of_parts (hdep : DepartureStmt) (harr : ArrivalLocalStmt) (hmid : MiddleStmt)
    (h1 : N11_1W) (h3 : R.N11_3WR) (k : ℝ) (hk : ordinary k) (p : Profile) (hp : p.valid) (hw : p.one = none)
    (hP : RedrawPieces k p) (hS : Pieces k p) (hR : ReadPieces0 k p) (hC : ChordCompare k p) :
    ∀ᶠ L : ℝ in atTop, ∀ A : Scheme, Admissible0 p L A →
      ∃ D₀ : ℝ, 40*L < D₀ ∧
        ∀ C : Copy A, C.compatible → ∀ D : ℝ, D₀ ≤ D → p.clearEnds (D-40*L) → ∀ out,
          ∀ w ∈ C.wTest p L D, ∀ S : Set Curve, MeasurableSet S →
            p.reference k (C.mTest L D out false ∩ C.middle L D out ⁻¹' S) = 0 →
            p.redraw k (shields w) (C.mTest L D out false ∩ C.middle L D out ⁻¹' S) = 0 := by
  obtain ⟨hgood, hlegal, c, r₀, r₁, ρ, N₀, B₀, hr₀, hr₁, hρ, hPL⟩ := hS
  filter_upwards [redrawn_data hk p hp hdep hmid hP, hPL, hR c, hC] with L hX hPL hR hC A hA
  let Q : Copy A → ℝ → Bool → Junction → Junction → ℝ → ℝ → Prop := fun C D out J₀ J₁ D₀ D₁ =>
    MeasurableSet (C.mTest L D out false) ∧
    ReadUp k J₀ J₁ (base k p) c D₀ D₁ (p.reference k) (C.mTest L D out false) (C.middle L D out) ∧
    ReadDown k J₀ J₁ (base k p) c D₀ D₁ (J₀.A.mid J₀.i).longer (J₁.A.mid J₁.i).longer (p.reference k)
      (C.mTest L D out false) (C.mTest L D out true) (C.middle L D out) ∧
    ChordAt k J₀ J₁ (base k p) c D₀ D₁ r₀ r₁ ρ N₀ B₀ ∧ Compare k p L C D out J₀ J₁ c D₀ D₁
  have hQ : Eventual p L A Q := by
    intro J₀ J₁ ends e0 e1 ep eL eA eB
    obtain ⟨D1, hD1⟩ := hPL J₀ J₁ ends e0 e1 ep eL
    obtain ⟨D2, hD2⟩ := hR A hA J₀ J₁ ends e0 e1 ep eL eA eB
    obtain ⟨D3, hD3⟩ := hC A hA J₀ J₁ ends e0 e1 ep eL eA eB
    refine ⟨max D1 (max D2 D3), fun C hc D hcl out Da Db ha hb hDa hDb lb lt htb htt => ?_⟩
    have a1 := (le_max_left _ _).trans ha
    have b1 := (le_max_left _ _).trans hb
    have a2 := ((le_max_left _ _).trans (le_max_right _ _)).trans ha
    have b2 := ((le_max_left _ _).trans (le_max_right _ _)).trans hb
    have a3 := ((le_max_right _ _).trans (le_max_right _ _)).trans ha
    have b3 := ((le_max_right _ _).trans (le_max_right _ _)).trans hb
    have Sx := hD1 Da Db a1 b1 (clearEnds_mono (by linarith) hcl) (clearEnds_mono (by linarith) hcl)
    obtain ⟨up, down⟩ := hD2 C hc D hcl out Da Db a2 b2 lb lt htb htt
    exact ⟨meas_mTest hA C D out, up, down, Sx, hD3 C hc D hcl out Da Db a3 b3 lb lt htb htt c r₀ r₁ ρ N₀ B₀ Sx⟩
  obtain ⟨D₀, hD, h⟩ := hX A hA Q hQ
  refine ⟨D₀, hD, fun C hc D hD' hcl out w hwt S mS h0 => ?_⟩
  by_cases hne : (C.mTest L D out false).Nonempty
  swap
  · rw [Set.not_nonempty_iff_eq_empty.1 hne, Set.empty_inter, measure_empty]
  obtain ⟨X, mE, up, down, Sx, cmp⟩ := h C hc D hD' hcl out hne w hwt
  have sub : C.mTest L D out true ⊆ C.mTest L D out false := by
    intro x hx
    refine ⟨hx.1, fun e => ?_⟩
    have huse : ∀ c, (C.label out e).uses e true c → (C.label out e).uses e false c :=
      (((hA.1 e).1 _).2.2.2.2.2.2 rfl).2.2.2
    exact huse _ (hx.2 e)
  exact redraw_of_data hk hgood hlegal hdep harr hmid h1 h3 X hr₀ hr₁ hρ Sx mE up down sub
    (fun G hG Z mZ hZ => cmp w hwt G hG Z mZ hZ) S mS h0

end IGBlueprint.Root11_4Redraw
end

section
/-!
# 11.4, the redrawn middle through the protected chord whose past is the redrawn departure

For a departure `u` of the redrawn chord let `y` be the chord with the walls of the protected chord whose past is `u`:
word `segWord` of the protected word along the path, chart `segChart` of the path.  `y` and the protected chord after a
departure with the same crossing have the same record, so `MiddleStmt` compares their middles in one step.  Then `y` and
the redrawn chord after `u` have the same past and differ only in the walls: `WallChange`.

PROVED here: `compare_of_parts`, the comparison of the two middles, from the statements below.
NOT proved (each ends in `sorry`): `past_ok`, `wall_change`, `crossing_lift`.
`WallChange` is stated at the data of this chain (the set is `redrawArcs`), not for two general chords.
-/

set_option autoImplicit false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.unusedVariables false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.R11w.Wall

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N11_4Protected
open IGBlueprint.Lib.N11_4Gate IGBlueprint.Lib.N11_4ProtectedStroke IGBlueprint.Lib.StrongMarkov
open IGBlueprint.R11w.Redrawn IGBlueprint.R11w.Rec IGBlueprint.Root11_4Redraw

/-- The redrawn departure `u`, taken from the box coordinates back to the coordinates of the chords. -/
def pastPath (J₀ : Junction) (D₀ : ℝ) (u : Curve) : Curve := zoomEnd J₀.e (-(h₀ J₀ D₀)) u

/-- The chord `y`: walls `c` of the protected chord, past the redrawn departure `u`. -/
def pastChord (k : ℝ) (p : Profile) (J₀ : Junction) (c : Side → Curve) (D₀ D₁ : ℝ) (u : Curve) : MidChord :=
  ⟨D₀, D₁, ⟨segWord (p.protectedWord k) (pastPath J₀ D₀ u), segChart (pastPath J₀ D₀ u)⟩, c, pastPath J₀ D₀ u⟩

/-- `y` is admissible for almost every departure of the redrawn chord, and an arc of the redrawn chord is an arc of
`y`. -/
def PastOK (k : ℝ) (p : Profile) (J₀ J₁ : Junction) (w : Walks) (c : Side → Curve) (D₀ D₁ : ℝ)
    (r₀ r₁ : Side → ℝ) (ρ : Side → Sph → ℝ) (N₀ : ℕ) (B₀ : ℝ) : Prop :=
  ∀ᵐ u ∂fr k J₀ (redrawData k p (shields w)) D₀, (box₀ J₀).box.crossing u ∈ (box₀ J₀).K →
    (pastChord k p J₀ c D₀ D₁ u).OK J₀ J₁ .free r₀ r₁ ρ N₀ B₀ ∧
    ∀ m, (xm k J₀ (redrawData k p (shields w)) (flanks w) D₀ D₁ u).Arc J₀ J₁ .redraw m →
      (pastChord k p J₀ c D₀ D₁ u).Arc J₀ J₁ .free m

/-- After the same departure, a set of records which `y` does not charge is not charged by the redrawn chord: the two
have the same past and differ in the walls. -/
def WallChange (k : ℝ) (p : Profile) (J₀ J₁ : Junction) (w : Walks) (c : Side → Curve) (D₀ D₁ : ℝ) : Prop :=
  ∀ᵐ u ∂fr k J₀ (redrawData k p (shields w)) D₀, (box₀ J₀).box.crossing u ∈ (box₀ J₀).K →
    ∀ Z : Set Curve, MeasurableSet Z →
      (pastChord k p J₀ c D₀ D₁ u).d.law k (redrawArcs k p J₀ J₁ w D₀ D₁ Z u) = 0 →
      (sd k J₀ (redrawData k p (shields w)) D₀ u).law k (redrawArcs k p J₀ J₁ w D₀ D₁ Z u) = 0

/-- The crossings of the redrawn chord are crossings of protected departures, taken from any set of full measure. -/
def CrossingLift (k : ℝ) (p : Profile) (J₀ : Junction) (w : Walks) (D₀ : ℝ) : Prop :=
  ∀ G : Set Curve, (∀ᵐ u ∂fr k J₀ (base k p) D₀, u ∈ G) →
    ∀ᵐ u' ∂fr k J₀ (redrawData k p (shields w)) D₀, (box₀ J₀).box.crossing u' ∈ (box₀ J₀).K →
      ∃ u ∈ G, (box₀ J₀).box.crossing u = (box₀ J₀).box.crossing u'

/-- The statements of one copy at large heights: `Q` holds for every pair of shields of the test. -/
def ForShields (p : Profile) (L : ℝ) (A : Scheme) (J₀ J₁ : Junction) (D₀ D₁ : ℝ) (Q : Walks → Prop) : Prop :=
  ∀ C : Copy A, C.compatible → ∀ D : ℝ, p.clearEnds (D - 40*L) → ∀ out,
    C.label out .bottom = J₀.A.mid J₀.i → C.label out .top = J₁.A.mid J₁.i →
    C.height L D out .bottom = h₀ J₀ D₀ → C.height L D out .top = h₁ J₁ D₁ → ∀ w ∈ C.wTest p L D, Q w

/-- `Pieces`, with the chord `y` admissible for the same constants. -/
def PastPieces (k : ℝ) (p : Profile) : Prop :=
  (base k p).good ∧ (p.protectedWord k).legal ∧
  ∃ (c : Side → Curve) (r₀ r₁ : Side → ℝ) (ρ : Side → Sph → ℝ) (N₀ : ℕ) (B₀ : ℝ),
    (∀ s, -2 < r₀ s) ∧ (∀ s, -2 < r₁ s) ∧ (∀ s, Measurable (ρ s)) ∧
    ∀ᶠ L : ℝ in atTop, ∀ A : Scheme, Admissible0 p L A → ∀ J₀ J₁ : Junction,
      MidChord.Ends J₀ J₁ → J₀.e = .bottom → J₁.e = .top → J₀.p = p → J₀.L = L → J₀.A = A .bottom → J₁.A = A .top →
      ∃ Dmin : ℝ, ∀ D₀ D₁ : ℝ, Dmin ≤ D₀ → Dmin ≤ D₁ → p.clearEnds (D₀ - 40*L) → p.clearEnds (D₁ - 40*L) →
        ChordAt k J₀ J₁ (base k p) c D₀ D₁ r₀ r₁ ρ N₀ B₀ ∧
        ForShields p L A J₀ J₁ D₀ D₁ (fun w => PastOK k p J₀ J₁ w c D₀ D₁ r₀ r₁ ρ N₀ B₀)

/-- NOT PROVED: `y` is admissible. -/
theorem past_ok {k : ℝ} (hk : ordinary k) {p : Profile} (hp : p.valid) (hw : p.one = none) (hS : Pieces k p) :
    PastPieces k p := by
  sorry

/-- NOT PROVED: the change of walls (11.1 with one gate, on an exhaustion by tubes). -/
theorem wall_change (h1 : N11_1W) {k : ℝ} (hk : ordinary k) {p : Profile} (hp : p.valid) (hw : p.one = none) :
    ∀ᶠ L : ℝ in atTop, ∀ A : Scheme, Admissible0 p L A → ∀ J₀ J₁ : Junction,
      MidChord.Ends J₀ J₁ → J₀.e = .bottom → J₁.e = .top → J₀.p = p → J₀.L = L → J₀.A = A .bottom → J₁.A = A .top →
      ∃ Dmin : ℝ, ∀ D₀ D₁ : ℝ, Dmin ≤ D₀ → Dmin ≤ D₁ →
        ForShields p L A J₀ J₁ D₀ D₁ (fun w => ∀ c, WallChange k p J₀ J₁ w c D₀ D₁) := by
  sorry

/-- NOT PROVED: the law of the crossing of the redrawn departure is absolutely continuous with respect to the
protected one (11.3 `restores`, `DepartureStmt` at `redraw`). -/
theorem crossing_lift (hdep : DepartureStmt) {k : ℝ} (hk : ordinary k) {p : Profile} (hp : p.valid)
    (hw : p.one = none) :
    ∀ᶠ L : ℝ in atTop, ∀ A : Scheme, Admissible0 p L A → ∀ J₀ J₁ : Junction,
      MidChord.Ends J₀ J₁ → J₀.e = .bottom → J₁.e = .top → J₀.p = p → J₀.L = L → J₀.A = A .bottom → J₁.A = A .top →
      ∃ Dmin : ℝ, ∀ D₀ D₁ : ℝ, Dmin ≤ D₀ → Dmin ≤ D₁ →
        ForShields p L A J₀ J₁ D₀ D₁ (fun w => CrossingLift k p J₀ w D₀) := by
  sorry

/-- PROVED: the comparison of the two middles, from `MiddleStmt` at `y`, `WallChange` and the crossings. -/
theorem compare_of_parts (h1 : N11_1W) (hmid : MiddleStmt) {k : ℝ} (hk : ordinary k) {p : Profile}
    {J₀ J₁ : Junction} (ends : MidChord.Ends J₀ J₁) {w : Walks} {c : Side → Curve} {D₀ D₁ : ℝ}
    {r₀ r₁ : Side → ℝ} {ρ : Side → Sph → ℝ} {N₀ : ℕ} {B₀ : ℝ}
    (hr₀ : ∀ s, -2 < r₀ s) (hr₁ : ∀ s, -2 < r₁ s) (hρ : ∀ s, Measurable (ρ s))
    (Sx : ChordAt k J₀ J₁ (base k p) c D₀ D₁ r₀ r₁ ρ N₀ B₀)
    (py : PastOK k p J₀ J₁ w c D₀ D₁ r₀ r₁ ρ N₀ B₀) (lift : CrossingLift k p J₀ w D₀)
    (wc : WallChange k p J₀ J₁ w c D₀ D₁) :
    ∀ G : Set Curve, (∀ᵐ u ∂fr k J₀ (base k p) D₀, u ∈ G) → ∀ Z : Set Curve, MeasurableSet Z →
      ∀ᵐ u' ∂fr k J₀ (redrawData k p (shields w)) D₀, (box₀ J₀).box.crossing u' ∈ (box₀ J₀).K →
        ∃ u ∈ G, (box₀ J₀).box.crossing u = (box₀ J₀).box.crossing u' ∧
          ((sd k J₀ (base k p) D₀ u).law k (protArcs k p J₀ J₁ c D₀ D₁ Z u) = 0 →
            (sd k J₀ (redrawData k p (shields w)) D₀ u').law k (redrawArcs k p J₀ J₁ w D₀ D₁ Z u') = 0) := by
  intro G hG Z mZ
  obtain ⟨N3, B3, δ3, hB3, hδ3, Cm, alt₃, place₃, _, hker, hval, _⟩ :=
    hmid J₀ J₁ ends .free trivial trivial r₀ r₁ hr₀ hr₁ ρ hρ N₀ B₀
  obtain ⟨Rm, rdm, physm, Kpm, _, m1, m2, _, mx⟩ := hker k hk
  have hG' : ∀ᵐ u ∂fr k J₀ (base k p) D₀,
      u ∈ G ∩ {u | (xm k J₀ (base k p) c D₀ D₁ u).OK J₀ J₁ .free r₀ r₁ ρ N₀ B₀} := by
    filter_upwards [hG, Sx.middle] with u a b
    exact ⟨a, b.1⟩
  filter_upwards [lift _ hG', py, wc] with u' hlift hy hwc hK
  obtain ⟨u, ⟨huG, hux⟩, e⟩ := hlift hK
  have ux : (xm k J₀ (base k p) c D₀ D₁ u).OK J₀ J₁ .free r₀ r₁ ρ N₀ B₀ := hux
  obtain ⟨oky, incl⟩ := hy hK
  refine ⟨u, huG, e, fun h0 => hwc hK Z mZ ?_⟩
  set x := xm k J₀ (base k p) c D₀ D₁ u with hx
  set y := pastChord k p J₀ c D₀ D₁ u' with hydef
  set cr := (box₀ J₀).box.crossing u' with hcr
  set z : (ℝ × ℝ) × Key := ((D₀, D₁), c, cr) with hz
  have xrec : x.record J₀ .free = z := by
    show ((D₀, D₁), c, (box₀ J₀).box.crossing (zoomEnd J₀.e (h₀ J₀ D₀) (zoomEnd J₀.e (-(h₀ J₀ D₀)) u))) = _
    rw [zoom_neg_cancel, e]
  have yrec : y.record J₀ .free = z := by
    show ((D₀, D₁), c, (box₀ J₀).box.crossing (zoomEnd J₀.e (h₀ J₀ D₀) (zoomEnd J₀.e (-(h₀ J₀ D₀)) u'))) = _
    rw [zoom_neg_cancel]
  set V : Set Curve := {v | (zoomEnd J₀.e (-(h₀ J₀ D₀)) cr).join (physm (z, v)) ∈ Z} with hV
  have mV : MeasurableSet V :=
    mZ.preimage (CurveMeas.measurable_join.comp (measurable_const.prodMk (m2.comp measurable_prodMk_left)))
  have mrd : Measurable fun m => rdm (z, m) := m1.comp measurable_prodMk_left
  obtain ⟨_, xlaw, xarc, xpre, xae, _⟩ := mx x ux
  obtain ⟨ytrue, ylaw, yarc, _, _, ystop⟩ := mx y oky
  obtain ⟨xtrue, _⟩ := mx x ux
  rw [xrec] at xlaw xarc xpre xae xtrue
  rw [yrec] at ylaw yarc ystop ytrue
  have xfalse : (Cm x).law k false V = 0 := by
    rw [xlaw, Measure.map_apply mrd mV, Measure.restrict_apply (mV.preimage mrd), measure_eq_zero_iff_ae_notMem]
    have h0' : ∀ᵐ μ ∂(x.d.law k), μ ∉ protArcs k p J₀ J₁ c D₀ D₁ Z u := measure_eq_zero_iff_ae_notMem.1 h0
    filter_upwards [xae, h0'] with μ harc hnot hμ
    obtain ⟨hμV, hμK⟩ := hμ
    refine hnot ⟨physm (z, rdm (z, μ)), harc hμK, xpre μ hμK, ?_⟩
    show (zoomEnd J₀.e (-(h₀ J₀ D₀)) ((box₀ J₀).box.crossing u)).join (physm (z, rdm (z, μ))) ∈ Z
    rw [e]
    exact hμV
  have xt : (Cm x).law k true V = 0 := (cmp_ac h1 hk hδ3 hB3 3 N3 (Cm x) (hval x ux).1).2 xfalse
  have yt : (Cm y).law k true V = 0 := by
    rw [ytrue, ← xtrue]; exact xt
  have yfalse : (Cm y).law k false V = 0 := (cmp_ac h1 hk hδ3 hB3 3 N3 (Cm y) (hval y oky).1).1 yt
  rw [ylaw] at yfalse
  have ynull : (y.d.law k).restrict {m | (z, m) ∈ Kpm} ((fun m => rdm (z, m)) ⁻¹' V) = 0 :=
    le_antisymm (le_trans (Measure.le_map_apply mrd.aemeasurable V) yfalse.le) bot_le
  rw [Measure.restrict_apply (mV.preimage mrd)] at ynull
  refine measure_mono_null (fun μ hμ => ?_) ynull
  obtain ⟨m, hArc, hpre, hmZ⟩ := hμ
  have ya : y.Arc J₀ J₁ .free m := incl m hArc
  obtain ⟨s1, s2⟩ := ystop m μ ya hpre
  obtain ⟨_, a2⟩ := yarc m ya
  refine ⟨?_, s1⟩
  show (zoomEnd J₀.e (-(h₀ J₀ D₀)) cr).join (physm (z, rdm (z, μ))) ∈ Z
  rw [s2, a2]
  exact hmZ

end IGBlueprint.R11w.Wall
end
