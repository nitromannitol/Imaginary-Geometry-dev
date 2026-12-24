import IGBlueprint.Lib.N29_8PropLaw
import IGBlueprint.Lib.N30_1SelectedCut
import IGBlueprint.Lib.N29_12Fin
import IGBlueprint.Lib.N26_1FinMain
import IGBlueprint.Lib.N25_2FieldBasics

/-!
# Theorem 1.7 for two lines: two families of ordinary rays

Two families of ordinary rays, each for the field of a disc, under any joint law whose marginals
are absolutely continuous with respect to the laws of the families. Where the two fields differ by
a constant on a smaller disc, a ray of one family and a ray of the other satisfy the meeting rule at
fresh contacts, with the constant added to the second height.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.PrintedP8d

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N25_1Fin
  IGBlueprint.Lib.N29_12Fin IGBlueprint.Lib.N29_8Prop

/-- A flow line of `g + d` at the angle reduced by `d / σ` is the same ray. -/
theorem shift_sheet {k θ : ℝ} (d : ℝ) {V O : Window} {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} {g : Ω → Fld V} {γ : Ω → Ray} {j : Sheet} (hk : flowing k)
    (hV : Greenian V) (hVt : V ≠ ⊤)
    (hs : OnSheet P k (.proper V 0) (.flow k 0 0) θ g γ O j) :
    OnSheet P k (.proper V fun _ => d) (.flow k 0 0) (θ - d / (sd k).σ)
      (fun x => shift (g x) d) γ O j := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hs
  have hσ : (sd k).σ ≠ 0 := σ_ne (IGBlueprint.Lib.N26_1Fin.flow_good k hk) hk.2
  have hlaw : HasLawOn P g (gffLaw V 0) := by
    have : (Background.proper V 0).law = gffLaw V 0 := if_neg hVt
    exact this ▸ h4
  obtain ⟨a1, a2, a3⟩ := h5
  refine ⟨h1, h2, ⟨Or.inl ⟨hV, hVt, InnerProductSpace.harmonicOnNhd_const d, rfl⟩, h3.2.1,
    fun h => absurd h hVt⟩, ?_, ⟨a1, a2, ?_⟩, h6, h7⟩
  · have e : (Background.proper V fun _ => d).law = gffLaw V (fun _ => d) := if_neg hVt
    have hm : Measurable fun h : Fld V => shift h d := IGBlueprint.Lib.N25_2.measurable_add_fld _
    have hsh := gffLaw_shift (m := 0) hV continuousOn_const d
    have e2 : (fun w : ℂ => (0 : ℂ → ℝ) w + d) = fun _ => d := funext fun _ => zero_add d
    rw [e2] at hsh
    refine e ▸ ⟨hm.comp_aemeasurable hlaw.1, ?_⟩
    rw [← hsh, ← hlaw.2, AEMeasurable.map_map_of_aemeasurable hm.aemeasurable hlaw.1]
    rfl
  · have a4 : HasLawOn P (fun x => (γ x, moveField (around V j.z) j.z (θ * (sd k).σ) (g x)))
        (maximal (sd k) (around V j.z) (fun w => (0 : ℂ → ℝ) (w + j.z) + θ * (sd k).σ)) := by
      have := a3
      rw [if_neg (show (Background.proper V 0).U ≠ ⊤ from hVt)] at this
      exact this
    have hin : ∀ w ∈ points (around V j.z), w + j.z ∈ points V :=
      fun w hw => IGBlueprint.Lib.N30_1SelectedCut.mem_around_iff.mp hw
    have e1 : (fun x => (γ x, moveField (around V j.z) j.z ((θ - d / (sd k).σ) * (sd k).σ)
        (shift (g x) d))) = fun x => (γ x, moveField (around V j.z) j.z (θ * (sd k).σ) (g x)) := by
      funext x
      have : (θ - d / (sd k).σ) * (sd k).σ + d = θ * (sd k).σ := by
        rw [sub_mul, div_mul_cancel₀ d hσ]; ring
      rw [moveField_shift hin, this]
    have e2 : (fun w : ℂ => d + (θ - d / (sd k).σ) * (sd k).σ)
        = fun w => (0 : ℂ → ℝ) (w + j.z) + θ * (sd k).σ := by
      funext w
      rw [sub_mul, div_mul_cancel₀ d hσ, Pi.zero_apply]; ring
    rw [if_neg (show (Background.proper V fun _ => d).U ≠ ⊤ from hVt)]
    show HasLawOn P (fun x => (γ x, moveField (around V j.z) j.z
          ((θ - d / (sd k).σ) * (sd k).σ) (shift (g x) d)))
        (maximal (sd k) (around V j.z) (fun _ => d + (θ - d / (sd k).σ) * (sd k).σ))
    rw [e1, e2]
    exact a4

/-- The sample of one member of a family, read through a map of spaces. -/
theorem family_sheet {k φ : ℝ} {V B : Window} {Λ : Measure (Std V)} {z : ℕ → ℂ}
    (f : OrdinaryFamily (.proper V 0) k Λ z (fun _ => φ) Prod.fst raysOf) (hB : B ≤ V)
    {j : Sheet} {i : ℕ} (e : j.z = z i) (o : j.over B) {Ω : Type} [MeasurableSpace Ω]
    {Q : Measure Ω} {X : Ω → Std V} (hX : Measurable X) (hQ : Q.map X = Λ) :
    OnSheet Q k (.proper V 0) (.flow k 0 0) φ (fun w => (X w).1) (fun w => raysOf (X w) i) B j := by
  refine ⟨IGBlueprint.Lib.N26_1Fin.flow_good k f.1, rfl, f.2.1, hasLawOn_comp hX hQ f.2.2.2.1, ?_, hB, o⟩
  rw [e]
  exact raySample_comp hX hQ (f.2.2.2.2.1 i)

/-- **The meeting rule between two families.** -/
theorem flows_rule {k : ℝ} (hk : flowing k) {V1 V2 : Window} (hV2 : Greenian V2) (hV2t : V2 ≠ ⊤)
    {Λ1 : Measure (Std V1)} {Λ2 : Measure (Std V2)} {z1 z2 : ℕ → ℂ} {φ1 φ2 : ℝ}
    (f1 : OrdinaryFamily (.proper V1 0) k Λ1 z1 (fun _ => φ1) Prod.fst raysOf)
    (f2 : OrdinaryFamily (.proper V2 0) k Λ2 z2 (fun _ => φ2) Prod.fst raysOf)
    {M : Measure (Std V1 × Std V2)} [IsFiniteMeasure M] (h1 : M.map Prod.fst ≪ Λ1)
    (h2 : M.map Prod.snd ≪ Λ2) {B : Window} (hB1 : B ≤ V1) (hB2 : B ≤ V2) {j1 j2 : Sheet}
    {i1 i2 : ℕ} (e1 : j1.z = z1 i1) (o1 : j1.over B) (e2 : j2.z = z2 i2) (o2 : j2.over B) (d : ℝ) :
    ∀ᵐ w ∂M, restrictField B w.1.1 = shift (restrictField B w.2.1) d → ∀ (m n : ℤ) (s t : ℝ),
      let A := Passage.fromRay V1 (z1 i1) (raysOf w.1 i1) (sd k) φ1 m
      let C := Passage.fromRay V2 (z2 i2) (raysOf w.2 i2) (sd k) φ2 n
      let C' : Passage := { C with offset := C.offset + d }
      A.freshAt C' s t → A.pos s ∈ points B → j1.marked V1 (raysOf w.1 i1) s m →
        j2.marked V2 (raysOf w.2 i2) t n →
          LocalRule k (fun _ => univ) (restrictField B w.1.1) A C' s t := by
  have : IsProbabilityMeasure Λ1 := f1.2.2.1
  have : IsProbabilityMeasure Λ2 := f2.2.2.1
  refine ae_of_couplings Λ1 Λ2 M h1 h2 fun Q hQ q1 q2 => ?_
  have a := family_sheet f1 hB1 e1 o1 (Q := Q) measurable_fst q1
  have b := shift_sheet d hk hV2 hV2t (family_sheet f2 hB2 e2 o2 (Q := Q) measurable_snd q2)
  have h := frozen27_5 Q k B (.proper V1 0) (.proper V2 fun _ => d) (.flow k 0 0) (.flow k 0 0)
    j1 j2 φ1 (φ2 - d / (sd k).σ) _ _ _ _ hk hQ a b (fun _ => univ)
    (fun _ _ => ae_of_all _ fun _ => trivial)
  filter_upwards [h] with w hw he m n s t
  have hfield : j1.field B (.flow k 0 0) w.1.1 = j2.field B (.flow k 0 0) (shift w.2.1 d) := by
    rw [flow_field hk.1, flow_field hk.1, restrict_shift hB2]
    exact he
  have h3 := hw hfield m n s t
  dsimp only [Background.proper] at h3
  rw [flow_field hk.1, e1, e2] at h3
  have hσ : (sd k).σ ≠ 0 := σ_ne (IGBlueprint.Lib.N26_1Fin.flow_good k hk) hk.2
  have e : (Passage.fromRay V2 (z2 i2) (raysOf w.2 i2) (.flow k 0 0) (φ2 - d / (sd k).σ) n :
        Passage)
      = { Passage.fromRay V2 (z2 i2) (raysOf w.2 i2) (sd k) φ2 n with
          offset := (Passage.fromRay V2 (z2 i2) (raysOf w.2 i2) (sd k) φ2 n).offset + d } := by
    change Passage.mk _ _ _ (-(φ2 - d / (sd k).σ) * (sd k).σ - n * (sd k).r)
      = Passage.mk _ _ _ (-φ2 * (sd k).σ - n * (sd k).r + d)
    congr 1
    rw [neg_mul, sub_mul, div_mul_cancel₀ d hσ]; ring
  intro A C C'
  have key : ∀ X : Passage,
      X = (Passage.fromRay V2 (z2 i2) (raysOf w.2 i2) (.flow k 0 0) (φ2 - d / (sd k).σ) n :
        Passage) →
      A.freshAt X s t → A.pos s ∈ points B → j1.marked V1 (raysOf w.1 i1) s m →
        j2.marked V2 (raysOf w.2 i2) t n →
          LocalRule k (fun _ => univ) (restrictField B w.1.1) A X s t := by
    rintro X rfl
    exact h3
  exact key C' e.symm

end IGBlueprint.PrintedP8d
