import IGBlueprint.Lib.N27_5AbsoluteRead
import IGBlueprint.Lib.N21_2FieldSequence
import IGBlueprint.Lib.N4_1CorrH

/-! Local absolute continuity for a regular field from either prescribed
background. Quotient law equivalence is supplied by the already proved
25.2; the lift to the actual representative uses the countable shift
saturation lemma. No phase variable is added to the original sample. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Classical ENNReal

namespace IGBlueprint.Lib.N27_5LocalField
open N25_2 N25_2Pin N27_5AbsoluteRead LQGMetric InteractingSLE.GFF

/-- Restricting an actual plane representative then pinning it in the
smaller window agrees with pinning it first in the plane. -/
theorem pin_localize_top {V : Window} (hV : (points V).Nonempty) {r : ℝ} (hr : 0<r)
    (f : Fld ⊤) : (Gauge.turns r).localize V ((Gauge.turns r).localize ⊤ f)=(Gauge.turns r).localize V f := by
  have ht : (points (⊤:Window)).Nonempty := ⟨0,by simp [points]⟩
  unfold Gauge.localize
  rw [N21_2.restrictField_self,pin_turns ht hr]
  unfold canon
  rw [restrictField_shift,pin_turns_shift hV hr]

/-- The exact absolute restriction law of either background is
absolutely continuous relative to the chosen larger proper reference
window, on the same compactly contained observation. -/
theorem local_regular_ac {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {p : Seed} (hp : p.good) (b : Background) (hb : b.fits p) (h : Ω→Fld b.U)
    (hH : HasLawOn P h b.law) {V W : Window} (hV : (points V).Nonempty)
    (hVB : insideCompactly V b.U) (hVW : insideCompactly V W) (hW : Greenian W) :
    P.map (fun ω=>restrictField V (h ω))≪(gffLaw W 0).map (restrictField V) := by
  let r := p.r
  have hr : 0<r := mul_pos (by linarith [hp.2]) (N4_3.lam_pos hp.1)
  have hVB' : V≤b.U := subset_closure.trans hVB.2
  have hVW' : V≤W := subset_closure.trans hVW.2
  let Q := (gffLaw W 0).map (restrictField (U:=W) V)
  let R := P.map (fun ω=>restrictField V (h ω))
  have hm := measurable_pin_turns hV hr
  have hR : R.map (Gauge.turns r).pin=b.law.map ((Gauge.turns r).localize V) := by
    unfold R Gauge.localize
    rw [AEMeasurable.map_map_of_aemeasurable hm.aemeasurable ((measurable_restrictField hVB').comp_aemeasurable hH.1)]
    change P.map (((Gauge.turns r).pin ∘ restrictField V) ∘ h)=b.law.map ((Gauge.turns r).pin ∘ restrictField V)
    rw [←AEMeasurable.map_map_of_aemeasurable (hm.comp (measurable_restrictField hVB')).aemeasurable hH.1,hH.2]
  have hQ : Equivalent (Q.map (Gauge.turns r).pin) ((Gauge.turns r).planeLaw V) := by
    unfold Q
    rw [Measure.map_map hm (measurable_restrictField hVW')]
    exact clause_one hr hW (fun _ _=>InnerProductSpace.harmonicAt_const 0) hVW
  have hRplane : R.map (Gauge.turns r).pin≪(Gauge.turns r).planeLaw V := by
    rw [hR]
    rcases hb.1 with ⟨hBg,hBtop,hBm,hBgauge⟩ | ⟨hBtop,hBm,hBgauge⟩
    · unfold Background.law
      rw [if_neg hBtop]
      exact (clause_one hr hBg hBm hVB).1
    · have hBphase : b.gauge=Gauge.turns r := hb.2.2 hBtop
      rcases b with ⟨U,m,g⟩
      change U=⊤ at hBtop
      change g=Gauge.turns r at hBphase
      subst U;subst g
      unfold Background.law
      rw [if_pos rfl]
      change (((Gauge.turns r).planeLaw ⊤).map ((Gauge.turns r).localize V))≪(Gauge.turns r).planeLaw V
      unfold Gauge.planeLaw period
      have hRm : Measurable (fun f : WPField r=>(Gauge.turns r).localize (⊤:Window) f.rep) := by
        apply (measurable_pin_turns (show (points (⊤:Window)).Nonempty from ⟨0,by simp [points]⟩) hr).comp
        exact (measurable_restrictField le_rfl).comp (N21_2.measurable_rep hr)
      rw [Measure.map_map (hm.comp (measurable_restrictField le_top)) hRm]
      have he : ((Gauge.turns r).localize V)∘(fun f : WPField r=>(Gauge.turns r).localize (⊤:Window) f.rep)=
          (fun f : WPField r=>(Gauge.turns r).localize V f.rep) := funext fun f=>pin_localize_top hV hr f.rep
      rw [he]
  have hPW : R.map (Gauge.turns r).pin≪Q.map (Gauge.turns r).pin := hRplane.trans hQ.2
  have hDist : Q=(gffLaw W 0).map (restrictDist V) := by
    unfold Q
    congr 1
    funext f
    exact restrictField_eq hVW' f
  change R≪Q
  rw [hDist] at hPW ⊢
  exact absolute_reference_ac hV hW.2 hW.1 hVW.1 hVW.2 hr hPW

end IGBlueprint.Lib.N27_5LocalField

#print axioms IGBlueprint.Lib.N27_5LocalField.pin_localize_top
#print axioms IGBlueprint.Lib.N27_5LocalField.local_regular_ac
