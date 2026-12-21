import IGBlueprint.Lib.N28_2RationalRecordLabels
import IGBlueprint.Lib.N28_2BareReference
import IGBlueprint.Lib.N28_3EntranceBank

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped Real

namespace IGBlueprint.Lib.N28_2
open IGBlueprint PlaneTurn N29_1 N28_3

/-- Choose the measurable countable rationalizations with a strict
force-free outer cap. Every eligible base record with that strict
clearance is eventually retained. The resulting reference pair
for every retained label is equivalent to the bare chord pair. -/
theorem separated_record_labels (p : Seed) (hp : p.good) (hk : flowing p.q)
    (h41 : N4_6.Launch41 p.q) (z : ℂ) (hz : 8<z.im) (x : ℝ)
    (hx : |x|∈Ioo (3*(1:ℝ)/2) (2*1)) :
    ∃ c : ℕ→ExteriorRecord→ℝ, (∀ n,Measurable (c n)) ∧
      ∃ q : ℕ→ExteriorRecord→ℚ, (∀ n,Measurable (q n)) ∧
      ∃ D : ℕ→Set ExteriorRecord, (∀ n,MeasurableSet (D n)) ∧
        (∀ a,Tendsto (fun n=>c n a) atTop (𝓝 1)) ∧
        (∀ n a,0<c n a ∧ 8<((c n a:ℂ)*z).im) ∧
        (∀ n a,a∈D n →
          let O := before a.2.2.w (RMk.headV a.2.2) p.ρ ((c n a:ℂ)*z) 1 x
          let i : Side×ℚ := (if x<0 then .right else .left,q n a)
          O.valid ∧ O.unforced ∧ O.interval=N29_2.unmarkedAnchorInterval 1 x ∧
          O.word=Word.one i.1 (i.2:ℝ) p.ρ ∧ O.word.ready ∧
          Equivalent (unitRecordReference p.q O.word) (unitRecordReference p.q .bare)) ∧
        ∀ a,a.2.2∈reciprocalRecordSet p.ρ →
          let o := before a.2.2.w (RMk.headV a.2.2) p.ρ z 1 x
          o.valid → o.unforced → 3<|o.location (0:Fin 1)| →
          ∀ᶠ n in atTop,a∈D n := by
  let w := fun a : ExteriorRecord=>a.2.2.w
  let v := fun a : ExteriorRecord=>RMk.headV a.2.2
  have hw : Measurable w := RMk.measurable_cw.comp measurable_snd.snd
  have hv : Measurable v := RMk.measurable_headV.comp measurable_snd.snd
  obtain ⟨c,hc,q,hq,E,hE,hlim,hZ,hSite,hReady,hCover⟩ := rational_record_labels p hp w v hw hv z hz x hx
  let D := fun n=>E n∩({a : ExteriorRecord|a.2.2∈reciprocalRecordSet p.ρ}∩{a | 3<|(q n a:ℝ)|})
  have hD (n : ℕ) : MeasurableSet (D n) := (hE n).inter
    (((measurableSet_reciprocalRecordSet p.ρ).preimage measurable_snd.snd).inter
      (measurableSet_lt measurable_const (((measurable_of_countable (fun r : ℚ=>(r:ℝ))).comp (hq n)).abs)))
  refine ⟨c,hc,q,hq,D,hD,hlim,hZ,?_,?_⟩
  · intro n a ha
    obtain ⟨hv,hu,hi,hw',hr⟩ := hReady n a ha.1 (legal_reciprocalRecord hp.2 ha.2.1)
    refine ⟨hv,hu,hi,hw',hr,?_⟩
    rw [hw']
    exact bare_reference_one_equiv hk h41 (hw' ▸ hr) ha.2.2
  · intro a ha hv hu hclear
    have hroom : |(before (w a) (v a) p.ρ z 1 x).location (0:Fin 1)|∉Icc (3*(1:ℝ)/2) (2*1) := by
      intro h;linarith [h.2]
    have hCover' := hCover a hv hu hroom
    let O := before (w a) (v a) p.ρ z 1 x
    have hLim := ((continuous_abs.tendsto (1*O.location (0:Fin 1))).comp
      ((hlim a).mul_const (O.location (0:Fin 1))))
    have hfar : ∀ᶠ n in atTop,3<|c n a*O.location (0:Fin 1)| := hLim.eventually
      (isOpen_Ioi.mem_nhds (by simpa using hclear))
    filter_upwards [hCover',hfar] with n hn hfar
    rw [hSite n a] at hfar
    exact ⟨hn,ha,hfar⟩

end IGBlueprint.Lib.N28_2
