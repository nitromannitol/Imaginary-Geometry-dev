
/-- The compact-point protection stop is a genuine stopping time for
any right-continuous radial observing filtration. -/
theorem isStoppingTime_diskPointStop {Ω : Type} [mΩ : MeasurableSpace Ω] {F : Filtration ℝ≥0 mΩ}
    [F.IsRightContinuous] {X : Ω → Radial} {B : ℝ≥0 → Ω → ℝ}
    (hX : Adapted F (fun t ω => (X ω).past t)) (hB : Adapted F B)
    (hc : ∀ ω,Continuous (X ω).W ∧ ∀ i,Continuous ((X ω).V i))
    (a : CircleWord) (q b : ℝ) (z : ℂ) (ρ n : ℝ) (T : ℝ≥0) :
    IsStoppingTime F (fun ω => (diskPointStop a q b (X ω) (B · ω) z ρ n T:WithTop ℝ≥0)) := by
  apply isStoppingTime_diskDyadStop
  intro j k
  let t := dyad j k
  let p (ω : Ω) := encodePast (X ω) t
  have hp : Measurable[F t] p := adapted_encodePast hX t
  letI : MeasurableSpace Ω := F t
  let E := {ω | (p ω).2.2≤(t:ℝ≥0∞)}
  let S := {ω | z∈radialDomain (decodeAngle (p ω).1) t}
  let G := {ω | ρ<‖diskMapRead ((p ω).1,t,z)‖}
  let V := {ω | n<diskVariationRead a q b z (p ω,t)}
  let H := {ω | n < |B t ω|}
  have hE : MeasurableSet E := measurableSet_le hp.snd.snd measurable_const
  have hS : MeasurableSet S := (hp.fst.prodMk (measurable_const.prodMk measurable_const)) measurableSet_diskSurvives
  have hG : MeasurableSet G := measurableSet_lt measurable_const ((measurable_diskMapRead.comp
    (hp.fst.prodMk (measurable_const.prodMk measurable_const))).norm)
  have hV : MeasurableSet V := measurableSet_lt measurable_const ((measurable_diskVariationRead a q b z).comp
    (hp.prodMk measurable_const))
  have hH : MeasurableSet H := measurableSet_lt measurable_const ((hB t).abs)
  have he : {ω | diskPointBad a q b (X ω) (B · ω) z ρ n t}=E∪Sᶜ∪G∪H∪V := by
    ext ω
    have hEs : ((p ω).2.2≤(t:ℝ≥0∞)) ↔ (X ω).life≤(t:ℝ≥0∞) := by
      change (if (X ω).life≤(t:ℝ≥0∞) then (X ω).life else ⊤)≤(t:ℝ≥0∞) ↔ _
      by_cases hh : (X ω).life≤(t:ℝ≥0∞)
      · simp [hh]
      · rw [if_neg hh]
        exact iff_of_false (fun h => ENNReal.coe_ne_top (top_le_iff.1 h)) hh
    have hSs := (diskMapRead_past (hc ω) (s := t) (t := t) le_rfl z).1
    by_cases hz : z∈(X ω).dom t
    · have hGs := (diskMapRead_past (hc ω) (s := t) (t := t) le_rfl z).2 hz
      have hVs := diskVariationRead_past a q b (hc ω) z t hz
      simp only [diskPointBad,E,S,G,H,V,p,mem_setOf_eq,mem_union,mem_compl_iff,hEs,hSs,hGs,hVs,hz,not_true_eq_false,or_false]
      tauto
    · have hSn := fun h => hz (hSs.1 h)
      simp only [diskPointBad,E,S,G,H,V,p,mem_setOf_eq,mem_union,mem_compl_iff,hEs,hSs,hz,not_false_eq_true,or_true,true_or]
  change MeasurableSet {ω | diskPointBad a q b (X ω) (B · ω) z ρ n t}
  rw [he]
  exact ((((hE.union hS.compl).union hG).union hH).union hV)
