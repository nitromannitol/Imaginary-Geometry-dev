import IGBlueprint.Lib.N28_2EntranceRecordLaw

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory

namespace IGBlueprint.Lib.N28_2
open IGBlueprint N29_1 PlaneTurn
local instance : MeasurableSingletonClass Side := ⟨fun _=>trivial⟩
local instance : Countable Side := Function.Injective.countable
  (f:=fun s : Side=>match s with | .left=>false | .right=>true)
  (by intro s t h;cases s <;> cases t <;> simp_all)

/-- Any preselected Borel record family with ready rational singleton
labels transfers every full-reference test to the actual entrance
field and original path at that record. -/
theorem ae_entrance_fixed_record_tests {p : Seed} (hp : p.good) {τ : PlaneRay→ℝ}
    (hτ : RecordStop p.rayLaw PlaneRay.past τ) (Z : ExteriorRecord→ℂ)
    (hZ : Measurable Z) (hZim : ∀ a,8<(Z a).im) (x : ℝ)
    (label : ExteriorRecord→Side×ℚ) (hlabel : Measurable label)
    {D : Set ExteriorRecord} (hD : MeasurableSet D)
    (hReady : ∀ a∈D,let o := before a.2.2.w (RMk.headV a.2.2) p.ρ (Z a) 1 x
      o.valid ∧ o.unforced ∧ o.interval=N29_2.unmarkedAnchorInterval 1 x ∧
      o.word=Word.one (label a).1 ((label a).2:ℝ) p.ρ ∧ o.word.ready)
    (B : Side×ℚ→Curve×Fld (hCap (2*1))→Prop)
    (hB : ∀ i,(Word.one i.1 (i.2:ℝ) p.ρ).ready →
      ∀ᵐ y∂(paired p.q (Word.one i.1 (i.2:ℝ) p.ρ)).map (fun y=>
        (y.1.through (outerCircle 1),restrictField (hCap (2*1)) y.2)),B i y) :
    ∀ᵐ ω∂entrance p,
      let a := ω.1.record p.ρ (τ ω.1)
      a∈D → let o := before a.2.2.w (RMk.headV a.2.2) p.ρ (Z a) 1 x
      B (label a) (o.cut (ω.1.inward (τ ω.1)),o.anchored p (ω.1.rechart p (τ ω.1) ω.2)) := by
  let P := entrance p
  let R := fun ω : PlanePair p=>ω.1.record p.ρ (τ ω.1)
  let Y := fun ω : PlanePair p=>(ω.1.inward (τ ω.1),ω.1.rechart p (τ ω.1) ω.2)
  obtain ⟨Q,hQ,hGraph⟩ := n24_1.1 p hp τ hτ
  have hR : ∀ᵐ a∂P.map R,a∈D →
      let o := before a.2.2.w (RMk.headV a.2.2) p.ρ (Z a) 1 x
      o.valid ∧ o.unforced ∧ o.interval=N29_2.unmarkedAnchorInterval 1 x ∧
      o.word=Word.one (label a).1 ((label a).2:ℝ) p.ρ := ae_of_all _ fun a ha=>
    let h:=hReady a ha;⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩
  obtain ⟨T,hT,hL⟩ := entrance_variable_record_law hp hτ Z hZ hZim x label hlabel hD hR
  have hTest (i : Side×ℚ) : ∀ᵐ ω∂P,R ω∈D → label (R ω)=i →
      let o := before (R ω).2.2.w (RMk.headV (R ω).2.2) p.ρ (Z (R ω)) 1 x
      B i (o.cut (Y ω).1,o.anchored p (Y ω).2) := by
    by_cases hi : (Word.one i.1 (i.2:ℝ) p.ρ).ready
    · have hm : NullMeasurableSet {ω | R ω∈D ∧ label (R ω)=i} P :=
        hQ.1.nullMeasurableSet_preimage (hD.inter (hlabel (measurableSet_singleton i)))
      have h := hL.1 i
      exact ((ae_restrict_iff'₀ hm).1 (ae_of_ae_map h.2.1 (h.1.ae_le (hB i hi)))).mono
        fun ω h hd hl=>h ⟨hd,hl⟩
    · exact Eventually.of_forall fun ω hd hl=>False.elim (hi (by
        have h:=hReady (R ω) hd
        rw [←hl,←h.2.2.2.1];exact h.2.2.2.2))
  filter_upwards [ae_all_iff.2 hTest] with ω h hd
  exact h (label (R ω)) hd rfl

end IGBlueprint.Lib.N28_2
