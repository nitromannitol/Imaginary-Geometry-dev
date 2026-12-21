import IGBlueprint.Lib.N28_2CountableFieldArrays
import IGBlueprint.Lib.N28_2SheetLocalLaw
import IGBlueprint.Lib.N28_2OrdinaryRecruit

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory

namespace IGBlueprint.Lib.N28_2
open IGBlueprint

/-- Realize full ordinary reference arrays on every countably
prescribed buffered physical sheet, on one extension of the
original conic experiment. Each true retained sheet field is
recovered and every actual complete helper sample is dominated
by its frozen maximal law. -/
theorem complete_sheet_arrays {Ω : Type*} [MeasurableSpace Ω]
    {b : Background} {p : Seed} (hp : p.good) (hb : b.fits p) (hk : flowing p.q)
    (P : Measure Ω) [IsProbabilityMeasure P] (H : Ω→Fld b.U) (hH : HasLawOn P H b.law)
    (V O : ℕ→Window) (l : ℕ→Sheet)
    (hV : ∀ n,Greenian (V n)) (hVtop : ∀ n,V n≠⊤) (hVC : ∀ n,IsConnected (points (V n)))
    (hVU : ∀ n,V n≤b.U) (hO : ∀ n,(points (O n)).Nonempty)
    (hOV : ∀ n,insideCompactly (O n) (V n)) (hL : ∀ n,(l n).«over» (V n))
    (z : ℕ→ℕ→ℂ) (θ : ℕ→ℕ→ℝ) (hz : ∀ n i,z n i∈points (V n))
    (hW : ∀ n i,Greenian (around (V n) (z n i)))
    (hWtop : ∀ n i,around (V n) (z n i)≠⊤)
    (hWC : ∀ n i,IsConnected (points (around (V n) (z n i)))) :
    let Z := fun n : ℕ=>Fld (V n)×(ℕ→ℕ→PlaneCode)
    ∃ K : (n : ℕ)→ℕ→Kernel (Fld (V n)) (ℕ→PlaneCode),∃ hK : ∀ n i,IsMarkovKernel (K n i),
      letI := hK
      let ν := fun n=>gffLaw (V n) (fun _=>0)
      let μ := fun n=>ν n⊗ₘ arrayKernel (K n)
      ∃ Q : Measure (Ω×((n : ℕ)→Z n)),
      (∀ n,OrdinaryFamily (.proper (V n) (fun _=>0)) p.q (μ n) (z n) (θ n) Prod.fst
        (fun x i=>rayDecode (x.2 i))) ∧
      (∀ n i,ν n⊗ₘ K n i=(maximal (.flow p.q 0 0) (around (V n) (z n i)) (fun _=>θ n i*chi p.q)).map
        (fun y=>(moveField (V n) (-(z n i)) (-(θ n i*chi p.q)) y.2,rayCode y.1))) ∧
      IsProbabilityMeasure Q ∧ Q.map Prod.fst=P ∧ (∀ n,Q.map (fun x=>x.2 n)≪μ n) ∧
      (∀ n,let F := fun x : Ω=>(l n).field (O n) p (hH.1.mk H x)
        ∃ hFm : Measurable F,
          let C := P⊗ₘ((condDistrib id (restrictField (O n)) (ν n)).comap F hFm)
          Q.map (fun x=>((x.1,(x.2 n).1),(x.2 n).2))=
            C⊗ₘ((arrayKernel (K n)).comap Prod.snd measurable_snd)) ∧
      (∀ᵐ x∂Q,∀ n,restrictField (O n) (x.2 n).1=(l n).field (O n) p (H x.1)) ∧
      ∀ n i,let Y := fun x : Ω×((n : ℕ)→Z n)=>
        (rayDecode ((x.2 n).2 i),moveField (around (V n) (z n i)) (z n i) (θ n i*chi p.q) (x.2 n).1)
      AEMeasurable Y Q ∧ Q.map Y≪maximal (.flow p.q 0 0) (around (V n) (z n i))
        (fun _=>θ n i*chi p.q) := by
  intro Z
  have hRef (n : ℕ) := exists_ordinary_array_with_kernel (hV n) (hVtop n) (hVC n)
    p.q hk (z n) (θ n) (hz n) (hW n) (hWtop n) (hWC n)
  choose K hK hKL using hRef
  letI := hK
  let ν := fun n=>gffLaw (V n) (fun _=>0)
  let μ := fun n=>ν n⊗ₘ arrayKernel (K n)
  have hμ (n : ℕ) := (hKL n).2
  haveI (n : ℕ) : IsProbabilityMeasure (μ n) := (hμ n).2.2.1
  haveI (n : ℕ) : IsProbabilityMeasure (ν n) := N25_2.isProbabilityMeasure_gffLaw (hV n).2 locallyIntegrableOn_zero
  let F := fun n (x : Ω)=>(l n).field (O n) p (hH.1.mk H x)
  let G := fun n (x : Fld (V n))=>restrictField (O n) x
  have hOV' (n : ℕ) : O n≤V n := fun z hz=> (hOV n).2 (subset_closure hz)
  have hOU (n : ℕ) : O n≤b.U := (hOV' n).trans (hVU n)
  have hFm (n : ℕ) : Measurable (F n) := by
    unfold F Sheet.field
    exact (N25_2.measurable_add_fld _).comp ((N25_2.measurable_restrictField (hOU n)).comp hH.1.measurable_mk)
  have hGm (n : ℕ) : Measurable (G n) := N25_2.measurable_restrictField (hOV' n)
  have hHlaw : P.map (hH.1.mk H)=b.law := (Measure.map_congr hH.1.ae_eq_mk).symm.trans hH.2
  have hFmap (n : ℕ) : P.map (F n)=b.law.map ((l n).field (O n) p) := by
    have hm : Measurable ((l n).field (O n) p) := by
      unfold Sheet.field
      exact (N25_2.measurable_add_fld _).comp (N25_2.measurable_restrictField (hOU n))
    rw [show F n=(l n).field (O n) p∘hH.1.mk H from rfl,←Measure.map_map hm hH.1.measurable_mk,hHlaw]
  have hAC (n : ℕ) : P.map (F n)≪(ν n).map (G n) := by
    rw [hFmap n]
    exact sheet_local_ac hp hb (hV n) (hO n) (hVU n) (hOV n) (hL n)
  obtain ⟨Q,hQ,hQP,hObs,hQμ,hMatch⟩ := complete_countable_field_arrays P ν F G hFm hGm hAC K
  have hActual := ae_of_ae_map measurable_fst.aemeasurable (hQP.symm ▸ hH.1.ae_eq_mk)
  refine ⟨K,hK,Q,hμ,fun n i=>(hKL n).1 i,hQ,hQP,hQμ,fun n=>⟨hFm n,hObs n⟩,?_,?_⟩
  · filter_upwards [hMatch,hActual] with x hx hActual' n
    simpa [F,G,←hActual'] using hx n
  · intro n i
    let Y₀ := fun x : Z n=>(rayDecode (x.2 i),moveField (around (V n) (z n i)) (z n i)
      (θ n i*chi p.q) x.1)
    have hY : HasLawOn (μ n) Y₀ (maximal (.flow p.q 0 0) (around (V n) (z n i)) (fun _=>θ n i*chi p.q)) := by
      have hh := (hμ n).2.2.2.2.1 i
      simpa [Y₀,RaySample,Background.proper,hVtop n,Seed.σ] using hh.2.2
    let R := fun x : Ω×((n : ℕ)→Z n)=>x.2 n
    have hR : Measurable R := (measurable_pi_apply n).comp measurable_snd
    have hY' := hY.1.mono_ac (hQμ n)
    refine ⟨hY'.comp_measurable hR,?_⟩
    rw [show (fun x : Ω×((n : ℕ)→Z n)=>(rayDecode ((x.2 n).2 i),moveField
      (around (V n) (z n i)) (z n i) (θ n i*chi p.q) (x.2 n).1))=Y₀∘R from rfl,
      ←hY'.map_map_of_aemeasurable hR.aemeasurable,←hY.2]
    rw [Measure.map_congr ((hQμ n).ae_le hY.1.ae_eq_mk),Measure.map_congr hY.1.ae_eq_mk]
    exact (hQμ n).map hY.1.measurable_mk

end IGBlueprint.Lib.N28_2
