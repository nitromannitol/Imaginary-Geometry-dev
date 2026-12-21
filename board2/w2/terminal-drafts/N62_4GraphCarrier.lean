import IGBlueprint.Lib.N62_4GraphReference
import IGBlueprint.Lib.N4_6ReceivingCode
import IGBlueprint.Lib.N6_3Nest

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
namespace IGBlueprint.Lib.N62_4
open N4_1 N6_3Nest

/-- Concentric nested half-disks, with the three radii chosen independently. -/
def diskNest (a b c : ℝ) : Nest := ⟨semiCap a,semiCap b,semiCap c⟩

theorem diskNest_valid {a b c : ℝ} (ha : 0<a) (hab : a<b) (hbc : b<c) :
    (diskNest a b c).valid :=
  ⟨semiCap_valid ha,semiCap_valid (ha.trans hab),semiCap_valid (ha.trans (hab.trans hbc)),
    semiCap_within ha hab,semiCap_within (ha.trans hab) hbc⟩

/-- A Borel family of coordinate tests gives a single full carrier in the
original word and sample by Fubini. Valid coordinates are tested separately
at each fixed code before exchanging the two almost-sure quantifiers. -/
theorem exists_launch_carrier {k : ℝ} (hk : 0<k) (h41 : N4_6.Launch41 k)
    {X ι : Type} [MeasurableSpace X] [Countable ι] (γ : Measure X) [IsProbabilityMeasure γ]
    (N : ι → Nest) (hN : ∀ i,(N i).valid)
    (F : X → ℂ → ℂ) (arg : X → ℂ → ℝ)
    (hF : Measurable fun p : X × ℂ => F p.1 p.2)
    (ha : Measurable fun p : X × ℂ => arg p.1 p.2)
    (V : ι → Set (Word × X)) (hV : ∀ i,MeasurableSet (V i))
    (hLaunch : ∀ i w x, w.ready → (w,x)∈V i → ∃ L : Launch,
      L.word=w ∧ L.valid (N i) ∧ (identityLaunch (openingWord w)).matchesOn (N i) k L ∧
      EqOn (F x) (localCoord L.embed) (points (N i).middle.inside) ∧
      EqOn (arg x) L.arg (points (N i).middle.inside) ∧
      (∀ z ∈ closure (onSphere (N i).outer.inside), value z ∈ QuantumZipper.Hbar ∧
        Tendsto (fun u => pt (F x u)) (𝓝[QuantumZipper.H] (value z)) (𝓝 (L.embed z)))) :
    ∃ G : ∀ i, Word × Fld (N i).middle.inside → Curve,
    ∃ S : ∀ i, X × Curve → Curve, ∃ E : ∀ i, X × HField → Fld (N i).middle.inside,
    ∃ U : Set (Word × (Curve × HField)), MeasurableSet U ∧
      (∀ w,w.ready → ∀ᵐ z ∂paired k w,(w,z)∈U) ∧
      (∀ p ∈ U, ∀ᵐ x ∂γ, ∀ i,(p.1,x)∈V i →
        G i (openingWord p.1,E i (x,p.2.2))=S i (x,p.2.1)) ∧
      (∀ i x (L : Launch), L.valid (N i) →
        EqOn (F x) (localCoord L.embed) (points (N i).middle.inside) →
        EqOn (arg x) L.arg (points (N i).middle.inside) →
        (∀ z ∈ closure (onSphere (N i).outer.inside), value z ∈ QuantumZipper.Hbar ∧
          Tendsto (fun u => pt (F x u)) (𝓝[QuantumZipper.H] (value z)) (𝓝 (L.embed z))) →
        (∀ c, c.start=pt 0 → c.trace⊆closure half → S i (x,c)=L.segment (N i) c) ∧
        ∀ h,E i (x,h)=L.localField (N i) k h) := by
  choose G hGm hG using fun i=>exists_uniform_reference_graph hk h41 (hN i)
  choose S E hSm hEm hCode using fun i=>N4_6ReceivingCode.exists_receiving_code (hN i) k hF ha
  let P := Word × (Curve × HField)
  let D : Set (P × X) := {p | ∀ i,(p.1.1,p.2)∈V i →
    G i (openingWord p.1.1,E i (p.2,p.1.2.2))=S i (p.2,p.1.2.1)}
  have hD : MeasurableSet D := by
    have he : D=⋂ i,{p : P × X | (p.1.1,p.2)∉V i ∨
      G i (openingWord p.1.1,E i (p.2,p.1.2.2))=S i (p.2,p.1.2.1)} := by
      ext p
      simp [D,imp_iff_not_or]
    rw [he]
    apply MeasurableSet.iInter
    intro i
    exact (((measurable_fst.fst.prodMk measurable_snd) (hV i)).compl).union
      (measurableSet_eq_fun ((hGm i).comp ((measurable_openingWord.comp measurable_fst.fst).prodMk
        ((hEm i).comp (measurable_snd.prodMk measurable_fst.snd.snd))))
        ((hSm i).comp (measurable_snd.prodMk measurable_fst.snd.fst)))
  let U : Set P := {p | ∀ᵐ x ∂γ,(p,x)∈D}
  have hU : MeasurableSet U := by
    have he : U={p | γ (Prod.mk p ⁻¹' Dᶜ)=0} := by
      ext p
      simp only [U,mem_setOf_eq,ae_iff]
      rfl
    rw [he]
    exact (measurable_measure_prodMk_left hD.compl) (measurableSet_singleton 0)
  refine ⟨G,S,E,U,hU,?_,fun p hp=>hp,hCode⟩
  intro w hw
  haveI := isProbabilityMeasure_paired hk hw.1
  have hDw : MeasurableSet {p : (Curve × HField) × X | ((w,p.1),p.2)∈D} :=
    ((measurable_const.prodMk measurable_fst).prodMk measurable_snd) hD
  apply (Measure.ae_ae_comm hDw).2
  apply ae_of_all
  intro x
  apply ae_all_iff.2
  intro i
  by_cases hx : (w,x)∈V i
  · obtain ⟨L,hwL,hL,hM,hf,harg,hlim⟩ := hLaunch i w x hw hx
    have h := hG i (openingWord w) (openingWord_ready hw) L hL hM
    rw [hwL] at h
    filter_upwards [h,ae_paired_geom hk hw.1] with z hz hg _
    obtain ⟨hs,he⟩ := hCode i x L hL hf harg hlim
    rw [hs z.1 hg.1 hg.2,he]
    exact hz
  · exact ae_of_all _ fun z hz=>(hx hz).elim

end IGBlueprint.Lib.N62_4
