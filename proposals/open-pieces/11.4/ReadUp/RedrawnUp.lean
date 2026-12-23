import IGBlueprint.Lib.N11_4ProtectedStroke
import IGBlueprint.Lib.N11_4ProtectedDepart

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

#print axioms IGBlueprint.R11w.Redrawn.read_up
