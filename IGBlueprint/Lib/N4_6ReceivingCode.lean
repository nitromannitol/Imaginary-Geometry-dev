import IGBlueprint.Lib.N4_6BoundaryCode
import IGBlueprint.Lib.N4_6SegmentCode
import IGBlueprint.Lib.N4_6FieldCode
import IGBlueprint.Lib.N4_6FieldRead

/-! Every valid random receiving launch has a pair of Borel observations
exactly computing its frozen segment and local field. Validity itself need
not be a measurable event. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped Classical

namespace IGBlueprint.Lib.N4_6ReceivingCode

open IGBlueprint IGBlueprint.Lib.N4_6BoundaryCode IGBlueprint.Lib.N4_6CompactInverse
open IGBlueprint.Lib.N4_6SegmentCode IGBlueprint.Lib.N4_6FieldCode IGBlueprint.Lib.N4_6FieldRead
open IGBlueprint.Lib.N4_1
open QuantumZipper (H Hbar)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

/-- Total Borel observations of candidate receiving charts, with exact
agreement whenever the chart has a valid launch and the boundary limits. -/
theorem exists_receiving_code {Ω : Type*} [MeasurableSpace Ω] {N : Nest} (hN : N.valid) (k : ℝ)
    {F : Ω → ℂ → ℂ} {arg : Ω → ℂ → ℝ}
    (hF : Measurable fun p : Ω × ℂ => F p.1 p.2)
    (harg : Measurable fun p : Ω × ℂ => arg p.1 p.2) :
    ∃ S : Ω × Curve → Curve, ∃ E : Ω × HField → Fld N.middle.inside,
      Measurable S ∧ Measurable E ∧
      ∀ ω (L : Launch), L.valid N →
        EqOn (F ω) (localCoord L.embed) (points N.middle.inside) →
        EqOn (arg ω) L.arg (points N.middle.inside) →
        (∀ z ∈ closure (onSphere N.outer.inside), value z ∈ Hbar ∧
          Tendsto (fun w => pt (F ω w)) (𝓝[H] (value z)) (𝓝 (L.embed z))) →
        (∀ c, c.start = pt 0 → c.trace ⊆ closure half → S (ω,c) = L.segment N c) ∧
        (∀ h, E (ω,h) = L.localField N k h) := by
  let K := closure (onSphere N.outer.inside)
  have hK : IsCompact K := isClosed_closure.isCompact
  letI : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have h0 : pt 0 ∈ K := realPt_mem_closure hN.2.2.1 ⟨hN.2.2.1.1.le,hN.2.2.1.2.1.le⟩
  let a : K := ⟨pt 0,h0⟩
  letI : Nonempty K := ⟨a⟩
  obtain ⟨C,hCm,hCe⟩ := exists_boundary_code hK a hF
  obtain ⟨S₀,hS₀m,hS₀e⟩ := exists_segment_code hN
  let S (p : Ω × Curve) := S₀ (C p.1,p.2)
  have hSm : Measurable S := hS₀m.comp ((hCm.comp measurable_fst).prodMk measurable_snd)
  obtain ⟨G,hGm,hGe⟩ := exists_measurable_compact_inverse (X := K) (Y := Sph)
  let Q (ω : Ω) (z : ℂ) := value (G (C ω,pt z))
  have hQm : Measurable fun p : Ω × ℂ => Q p.1 p.2 :=
    IGBlueprint.Lib.N1_1.measurable_value.comp (measurable_subtype_coe.comp
      (hGm.comp ((hCm.comp measurable_fst).prodMk (PathMeasurable.measurable_pt.comp measurable_snd))))
  let D (ω : Ω) : Set ℂ := {z | Q ω z ∈ points N.middle.inside ∧ F ω (Q ω z) = z}
  have hD (z : ℂ) : MeasurableSet {ω | z ∈ D ω} := by
    have hQ : Measurable fun ω => Q ω z := hQm.comp (measurable_id.prodMk measurable_const)
    exact (hQ N.middle.inside.isOpen.measurableSet).inter
      (measurableSet_eq_fun (hF.comp (measurable_id.prodMk hQ)) measurable_const)
  obtain ⟨E,hEm,hEe⟩ := exists_pullAdd_version (U := hWin) (V := N.middle.inside)
    (F := F) (G := Q) (D := D) (b := fun ω z => -chi k * arg ω z)
    hD (fun z => hQm.comp (measurable_id.prodMk measurable_const)) (harg.const_mul _)
  refine ⟨S,E,hSm,hEm,?_⟩
  intro ω L hL hF' harg' hlim
  have hC (z : K) : C ω z = L.embed z := hCe ω L.embed hL.2.2.1 hlim z
  have hCi : Function.Injective (C ω) := by
    intro x y he
    apply Subtype.ext
    rw [hC,hC] at he
    exact hL.2.2.2.1 x.2 y.2 he
  have hsub := middle_subset_outer hN
  have hQ (z : ℂ) (hz : z ∈ points N.middle.inside) : Q ω (F ω z) = z := by
    have hzK : pt z ∈ K := subset_closure ⟨_,hsub hz,rfl⟩
    have hpt := (embed_pt hL (hsub hz)).1
    have hval : C ω ⟨pt z,hzK⟩ = pt (F ω z) := by rw [hC,hF' hz]; exact hpt
    unfold Q
    rw [← hval,hGe (C ω) hCi]
    rfl
  have hd : D ω = F ω '' points N.middle.inside := by
    ext z
    constructor
    · intro hz
      exact ⟨Q ω z,hz.1,hz.2⟩
    · rintro ⟨w,hw,rfl⟩
      change Q ω (F ω w) ∈ points N.middle.inside ∧ F ω (Q ω (F ω w)) = F ω w
      rw [hQ w hw]
      exact ⟨hw,rfl⟩
  have hFd : DifferentiableOn ℂ (F ω) (points N.middle.inside) :=
    (hL.2.2.2.2.2.2.1.mono hsub).congr hF'
  have hFi : InjOn (F ω) (points N.middle.inside) := ((injOn_localCoord hL).mono hsub).congr hF'.symm
  have hFm : MapsTo (F ω) (points N.middle.inside) (points hWin) := by
    intro z hz
    rw [hF' hz]
    exact (embed_pt hL (hsub hz)).2
  have hb : ContinuousOn (fun z => -chi k * arg ω z) (points N.middle.inside) :=
    ((hL.2.2.2.2.2.2.2.1.1.mono hsub).congr harg').const_mul _
  refine ⟨fun c hc ht => hS₀e (C ω) L hL hC c hc ht,fun h => ?_⟩
  rw [hEe ω hFd hFi hFm hb hQ hd h]
  exact pullAdd_congr_on h hF' (fun z hz => by rw [harg' hz])

end IGBlueprint.Lib.N4_6ReceivingCode
