import IGBlueprint.Lib.N28_2MaximalStopLaw
import IGBlueprint.Lib.N28_2ProperRecordCarrier

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal N25Bank
open LQGMetric

namespace IGBlueprint.Lib.N28_2
open IGBlueprint IGBlueprint.Lib N22_1 N21_2 N20_0 N29_1 PlaneTurn

/-- For the actual canonical exhaustion, choose the seam enclosing
its entire compact exit region inside the next observation window. -/
theorem maximal_exit_seams {p : Seed} {U : Window} {m : ℂ→ℝ}
    (hp : p.good) (hU : properData U m) :
    ∀ n : ℕ, Nonempty (ExitSeamSetup U (exhauster U (n+1))
      (closure (points (exhauster U n)))) := by
  have hE : Exhausts U (exhauster U) := Classical.epsilon_spec (n22_1 p U m hp hU).2.1
  intro n
  have hK := (hE.1 n).2
  have hV := (hE.1 n).1
  have hO := (hE.1 (n+1)).1
  exact exists_exit_seam_setup hK.1 ⟨0,subset_closure hV.1⟩ hK.2
    (subset_closure.trans hO.2.2.2)

/-- Preimpose a countable family of normalized reference tests on
every deterministic record time and every compact member of the
actual maximal law. The field used in each test is the literal
restriction of the one maximal field to its enclosing seam. -/
theorem ae_maximal_record_tests_of_entrance {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω→PlaneField}
    (hh : IsNormalizedWPGFF h P) {p : Seed} (hp : p.good)
    {U : Window} {m : ℂ→ℝ} (hU : properData U m)
    (hUnique : ∀ V, exitWindow V U →
      ∀ S S' : Measure (PlaneRay×PlaneField),AbsoluteExitLaw p V S → AbsoluteExitLaw p V S' →
      S.map Prod.snd=(P.prod volume).map (model 1 h) → S'.map Prod.snd=(P.prod volume).map (model 1 h) → S=S')
    {I : Type*} [Countable I]
    (Z : I→ExteriorRecord→ℂ) (hZ : ∀ i,Measurable (Z i)) (hZim : ∀ i a,8<(Z i a).im)
    (x : I→ℝ) (label : I→ExteriorRecord→Side×ℚ) (hlabel : ∀ i,Measurable (label i))
    (D : I→Set ExteriorRecord) (hD : ∀ i,MeasurableSet (D i))
    (hReady : ∀ i a,a∈D i → let o := before a.2.2.w (RMk.headV a.2.2) p.ρ (Z i a) 1 (x i)
      o.valid ∧ o.unforced ∧ o.interval=N29_2.unmarkedAnchorInterval 1 (x i) ∧
      o.word=Word.one (label i a).1 ((label i a).2:ℝ) p.ρ ∧ o.word.ready)
    (B : ℚ→I→ExteriorRecord→Side×ℚ→Curve×Fld (hCap (2*1))→Prop)
    (hEnt : ∀ (s : ℚ) i,∀ᵐ ω∂entrance p,
      let a := ω.1.record p.ρ s
      a∈D i → let o := before a.2.2.w (RMk.headV a.2.2) p.ρ (Z i a) 1 (x i)
      B s i a (label i a) (o.cut (ω.1.inward s),o.anchored p (ω.1.rechart p s ω.2))) :
    ∃ G : ∀ n : ℕ,ExitSeamSetup U (exhauster U (n+1)) (closure (points (exhauster U n))),
      ∀ᵐ y∂maximal p U m,∀ (n : ℕ) (s : ℚ) (i : I),
        let e := y.1 n
        let a := e.record p.ρ s
        let o := before a.2.2.w (RMk.headV a.2.2) p.ρ (Z i a) 1 (x i)
        let O := before (-e.U s) (-e.V s) p.ρ (Z i a) 1 (x i)
        (s:ℝ)≤e.exitTime (exhauster U n) → a∈D i →
        (s:ℝ)+(o.time (e.inward s):ℝ)≤e.exitTime (exhauster U n) →
        1≤‖o.inv ((e.inward s).tip (o.time (e.inward s)))‖ →
        MapsTo (localCoord (e.inv s)∘O.f) (points (hCap (2*1))) (points (G n).A) →
        B s i a (label i a) (o.cut (e.inward s),recordCapRead p e s O (restrictDist (G n).A y.2)) := by
  let G := fun n=>Classical.choice (maximal_exit_seams hp hU n)
  have hn := n22_1 p U m hp hU
  have hE : Exhausts U (exhauster U) := Classical.epsilon_spec hn.2.1
  have hMax := (maximal_reference_law hp hU).1
  refine ⟨G,ae_all_iff.2 fun n=>ae_all_iff.2 fun s=>ae_all_iff.2 fun i=>?_⟩
  let V := exhauster U n
  have hV : exitWindow V U := (hE.1 n).1
  obtain ⟨J,hJ,_⟩ := (hn.1 V hV).1
  have hExit : ExitPrescription p m V (exitJoint p m V U) := Classical.epsilon_spec ⟨J,hJ⟩
  have h := ae_proper_record_tests_of_entrance hh hp hU hV (G n) hExit (hUnique V hV)
    (s:ℝ) (Z i) (hZ i) (hZim i) (x i) (label i) (hlabel i) (hD i) (hReady i) (B s i) (hEnt s i)
  have hLaw := hMax.2.2 n
  exact ae_of_ae_map hLaw.1 (hLaw.2.symm ▸ h)

/-- Fixed full-reference tests, including arbitrary non-Borel tests,
are preimposed at the countable family of actual maximal records. -/
theorem ae_maximal_fixed_record_tests {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω→PlaneField}
    (hh : IsNormalizedWPGFF h P) {p : Seed} (hp : p.good)
    {U : Window} {m : ℂ→ℝ} (hU : properData U m)
    (hUnique : ∀ V, exitWindow V U →
      ∀ S S' : Measure (PlaneRay×PlaneField),AbsoluteExitLaw p V S → AbsoluteExitLaw p V S' →
      S.map Prod.snd=(P.prod volume).map (model 1 h) → S'.map Prod.snd=(P.prod volume).map (model 1 h) → S=S')
    {I : Type*} [Countable I]
    (Z : I→ExteriorRecord→ℂ) (hZ : ∀ i,Measurable (Z i)) (hZim : ∀ i a,8<(Z i a).im)
    (x : I→ℝ) (label : I→ExteriorRecord→Side×ℚ) (hlabel : ∀ i,Measurable (label i))
    (D : I→Set ExteriorRecord) (hD : ∀ i,MeasurableSet (D i))
    (hReady : ∀ i a,a∈D i → let o := before a.2.2.w (RMk.headV a.2.2) p.ρ (Z i a) 1 (x i)
      o.valid ∧ o.unforced ∧ o.interval=N29_2.unmarkedAnchorInterval 1 (x i) ∧
      o.word=Word.one (label i a).1 ((label i a).2:ℝ) p.ρ ∧ o.word.ready)
    (B : I→Side×ℚ→Curve×Fld (hCap (2*1))→Prop)
    (hB : ∀ i l,(Word.one l.1 (l.2:ℝ) p.ρ).ready →
      ∀ᵐ y∂(paired p.q (Word.one l.1 (l.2:ℝ) p.ρ)).map (fun y=>
        (y.1.through (outerCircle 1),restrictField (hCap (2*1)) y.2)),B i l y) :
    ∃ G : ∀ n : ℕ,ExitSeamSetup U (exhauster U (n+1)) (closure (points (exhauster U n))),
      ∀ᵐ y∂maximal p U m,∀ (n : ℕ) (s : ℚ) (i : I),
        let e := y.1 n
        let a := e.record p.ρ s
        let o := before a.2.2.w (RMk.headV a.2.2) p.ρ (Z i a) 1 (x i)
        let O := before (-e.U s) (-e.V s) p.ρ (Z i a) 1 (x i)
        (s:ℝ)≤e.exitTime (exhauster U n) → a∈D i →
        (s:ℝ)+(o.time (e.inward s):ℝ)≤e.exitTime (exhauster U n) →
        1≤‖o.inv ((e.inward s).tip (o.time (e.inward s)))‖ →
        MapsTo (localCoord (e.inv s)∘O.f) (points (hCap (2*1))) (points (G n).A) →
        B i (label i a) (o.cut (e.inward s),recordCapRead p e s O (restrictDist (G n).A y.2)) := by
  apply ae_maximal_record_tests_of_entrance hh hp hU hUnique Z hZ hZim x label hlabel D hD hReady (fun _ i _=>B i)
  intro s i
  have hτ : RecordStop p.rayLaw PlaneRay.past (fun _=>(s:ℝ)) := by
    rw [←N24_5.map_fst_entrance hp]
    exact N21_3.recordStop_const (entrance p) _
  exact ae_entrance_fixed_record_tests hp hτ (Z i) (hZ i) (hZim i) (x i) (label i) (hlabel i) (hD i) (hReady i) (B i) (hB i)

/-- Record-dependent Borel tests retain the actual full marked
record on every maximal coordinate and at all rational cuts. -/
theorem ae_maximal_varying_record_tests {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω→PlaneField}
    (hh : IsNormalizedWPGFF h P) {p : Seed} (hp : p.good)
    {U : Window} {m : ℂ→ℝ} (hU : properData U m)
    (hUnique : ∀ V, exitWindow V U →
      ∀ S S' : Measure (PlaneRay×PlaneField),AbsoluteExitLaw p V S → AbsoluteExitLaw p V S' →
      S.map Prod.snd=(P.prod volume).map (model 1 h) → S'.map Prod.snd=(P.prod volume).map (model 1 h) → S=S')
    {I : Type*} [Countable I]
    (Z : I→ExteriorRecord→ℂ) (hZ : ∀ i,Measurable (Z i)) (hZim : ∀ i a,8<(Z i a).im)
    (x : I→ℝ) (label : I→ExteriorRecord→Side×ℚ) (hlabel : ∀ i,Measurable (label i))
    (D : I→Set ExteriorRecord) (hD : ∀ i,MeasurableSet (D i))
    (hReady : ∀ i a,a∈D i → let o := before a.2.2.w (RMk.headV a.2.2) p.ρ (Z i a) 1 (x i)
      o.valid ∧ o.unforced ∧ o.interval=N29_2.unmarkedAnchorInterval 1 (x i) ∧
      o.word=Word.one (label i a).1 ((label i a).2:ℝ) p.ρ ∧ o.word.ready)
    (B : ℚ→I→Set (ExteriorRecord×(Curve×Fld (hCap (2*1))))) (hB : ∀ s i,MeasurableSet (B s i))
    (hFull : ∀ (s : ℚ) i,∀ᵐ a∂(entrance p).map (fun ω=>ω.1.record p.ρ s),a∈D i →
      ∀ᵐ y∂(paired p.q (Word.one (label i a).1 ((label i a).2:ℝ) p.ρ)).map (fun y=>
        (y.1.through (outerCircle 1),restrictField (hCap (2*1)) y.2)),(a,y)∈B s i) :
    ∃ G : ∀ n : ℕ,ExitSeamSetup U (exhauster U (n+1)) (closure (points (exhauster U n))),
      ∀ᵐ y∂maximal p U m,∀ (n : ℕ) (s : ℚ) (i : I),
        let e := y.1 n
        let a := e.record p.ρ s
        let o := before a.2.2.w (RMk.headV a.2.2) p.ρ (Z i a) 1 (x i)
        let O := before (-e.U s) (-e.V s) p.ρ (Z i a) 1 (x i)
        (s:ℝ)≤e.exitTime (exhauster U n) → a∈D i →
        (s:ℝ)+(o.time (e.inward s):ℝ)≤e.exitTime (exhauster U n) →
        1≤‖o.inv ((e.inward s).tip (o.time (e.inward s)))‖ →
        MapsTo (localCoord (e.inv s)∘O.f) (points (hCap (2*1))) (points (G n).A) →
        (a,(o.cut (e.inward s),recordCapRead p e s O (restrictDist (G n).A y.2)))∈B s i := by
  apply ae_maximal_record_tests_of_entrance hh hp hU hUnique Z hZ hZim x label hlabel D hD hReady (fun s i a _ y=>(a,y)∈B s i)
  intro s i
  have hτ : RecordStop p.rayLaw PlaneRay.past (fun _=>(s:ℝ)) := by
    rw [←N24_5.map_fst_entrance hp]
    exact N21_3.recordStop_const (entrance p) _
  have hr : ∀ᵐ a∂(entrance p).map (fun ω=>ω.1.record p.ρ s),a∈D i →
      let o := before a.2.2.w (RMk.headV a.2.2) p.ρ (Z i a) 1 (x i)
      o.valid ∧ o.unforced ∧ o.interval=N29_2.unmarkedAnchorInterval 1 (x i) ∧
      o.word=Word.one (label i a).1 ((label i a).2:ℝ) p.ρ := ae_of_all _ fun a ha=>
    let h:=hReady i a ha;⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩
  obtain ⟨T,hT,hLaw⟩ := entrance_variable_record_law hp hτ (Z i) (hZ i) (hZim i) (x i)
    (label i) (hlabel i) (hD i) hr
  exact hLaw.2 (B s i) (hB s i) (hFull s i)

/-- A jointly Borel test of only the calibrated record field needs
no future cap-exit condition. It can be imposed at a later cut to
recruit a helper approaching an already exposed fresh bank. -/
theorem ae_maximal_varying_field_tests {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω→PlaneField}
    (hh : IsNormalizedWPGFF h P) {p : Seed} (hp : p.good)
    {U : Window} {m : ℂ→ℝ} (hU : properData U m)
    (hUnique : ∀ V, exitWindow V U →
      ∀ S S' : Measure (PlaneRay×PlaneField),AbsoluteExitLaw p V S → AbsoluteExitLaw p V S' →
      S.map Prod.snd=(P.prod volume).map (model 1 h) → S'.map Prod.snd=(P.prod volume).map (model 1 h) → S=S')
    {I : Type*} [Countable I]
    (Z : I→ExteriorRecord→ℂ) (hZ : ∀ i,Measurable (Z i)) (hZim : ∀ i a,8<(Z i a).im)
    (x : I→ℝ) (label : I→ExteriorRecord→Side×ℚ) (hlabel : ∀ i,Measurable (label i))
    (D : I→Set ExteriorRecord) (hD : ∀ i,MeasurableSet (D i))
    (hReady : ∀ i a,a∈D i → let o := before a.2.2.w (RMk.headV a.2.2) p.ρ (Z i a) 1 (x i)
      o.valid ∧ o.unforced ∧ o.interval=N29_2.unmarkedAnchorInterval 1 (x i) ∧
      o.word=Word.one (label i a).1 ((label i a).2:ℝ) p.ρ ∧ o.word.ready)
    (B : ℚ→I→Set (ExteriorRecord×Fld (hCap (2*1)))) (hB : ∀ s i,MeasurableSet (B s i))
    (hFull : ∀ (s : ℚ) i,∀ᵐ a∂(entrance p).map (fun ω=>ω.1.record p.ρ s),a∈D i →
      ∀ᵐ y∂(paired p.q (Word.one (label i a).1 ((label i a).2:ℝ) p.ρ)).map (fun y=>
        (y.1.through (outerCircle 1),restrictField (hCap (2*1)) y.2)),(a,y.2)∈B s i) :
    ∃ G : ∀ n : ℕ,ExitSeamSetup U (exhauster U (n+1)) (closure (points (exhauster U n))),
      ∀ᵐ y∂maximal p U m,∀ (n : ℕ) (s : ℚ) (i : I),
        let e := y.1 n
        let a := e.record p.ρ s
        let O := before (-e.U s) (-e.V s) p.ρ (Z i a) 1 (x i)
        (s:ℝ)≤e.exitTime (exhauster U n) → a∈D i →
        MapsTo (localCoord (e.inv s)∘O.f) (points (hCap (2*1))) (points (G n).A) →
        (a,recordCapRead p e s O (restrictDist (G n).A y.2))∈B s i := by
  let G := fun n=>Classical.choice (maximal_exit_seams hp hU n)
  have hn := n22_1 p U m hp hU
  have hE : Exhausts U (exhauster U) := Classical.epsilon_spec hn.2.1
  have hMax := (maximal_reference_law hp hU).1
  refine ⟨G,ae_all_iff.2 fun n=>ae_all_iff.2 fun s=>ae_all_iff.2 fun i=>?_⟩
  let V := exhauster U n
  have hV : exitWindow V U := (hE.1 n).1
  obtain ⟨J,hJ,_⟩ := (hn.1 V hV).1
  have hExit : ExitPrescription p m V (exitJoint p m V U) := Classical.epsilon_spec ⟨J,hJ⟩
  have hτ : RecordStop p.rayLaw PlaneRay.past (fun _=>(s:ℝ)) := by
    rw [←N24_5.map_fst_entrance hp]
    exact N21_3.recordStop_const (entrance p) _
  have hr : ∀ᵐ a∂(entrance p).map (fun ω=>ω.1.record p.ρ s),a∈D i →
      let o := before a.2.2.w (RMk.headV a.2.2) p.ρ (Z i a) 1 (x i)
      o.valid ∧ o.unforced ∧ o.interval=N29_2.unmarkedAnchorInterval 1 (x i) ∧
      o.word=Word.one (label i a).1 ((label i a).2:ℝ) p.ρ := ae_of_all _ fun a ha=>
    let h:=hReady i a ha;⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩
  obtain ⟨T,hT,hLaw⟩ := entrance_variable_record_law hp hτ (Z i) (hZ i) (hZim i) (x i)
    (label i) (hlabel i) (hD i) hr
  let S := (fun y : ExteriorRecord×(Curve×Fld (hCap (2*1)))=>(y.1,y.2.2)) ⁻¹' B s i
  have hS : MeasurableSet S := (measurable_fst.prodMk measurable_snd.snd) (hB s i)
  have hEnt := (hLaw.2 S hS (hFull s i)).mono fun ω hω hd=>⟨hω hd,True.intro⟩
  have h := ae_proper_record_field_and_pair_tests hh hp hU hV (G n) hExit (hUnique V hV)
    (s:ℝ) (Z i) (hZ i) (hZim i) (x i) (label i) (hlabel i) (hD i) (hReady i)
    (fun a g=>(a,g)∈B s i) (fun _ _ _=>True) hEnt
  have hLaw := hMax.2.2 n
  have hTransfer := ae_of_ae_map hLaw.1 (hLaw.2.symm ▸ h)
  exact hTransfer.mono fun y hy hs hd hmap=>(hy hs hd hmap).1

end IGBlueprint.Lib.N28_2
