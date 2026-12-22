import IGBlueprint.Lib.N28_2P8f
import IGBlueprint.Lib.N28_2FinPerAsm

/-!
# Node 28.2: a second family of ordinary helpers, of all angles

`exists_double`: over the joint experiment of `JointLaw` there is a second family of ordinary rays over the same
field, for countably many angles at once, drawn from the field alone. `doubles`: `Doubles k`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal
open IGBlueprint IGBlueprint.Lib.N27_3Fin IGBlueprint.Lib.N28_2FinPer
open IGBlueprint.Lib.N27_5Fin (regions)
open IGBlueprint.Lib.N28_2Fin (IsPath ratC Fine Track)
open IGBlueprint.Lib.N28_2Fin

namespace IGBlueprint.Lib.N28_2P8

/-- The composition of two kernels, read at an observation of the first variable. -/
theorem compProd_two {Ω A S X : Type} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace S] [MeasurableSpace X]
    (P : Measure Ω) [IsProbabilityMeasure P] (κ : Kernel A S) [IsMarkovKernel κ] (η : Kernel S X) [IsMarkovKernel η]
    {F : Ω → A} (hF : Measurable F) :
    ((P ⊗ₘ κ.comap F hF) ⊗ₘ η.comap (Prod.snd : Ω × S → S) measurable_snd).map MeasurableEquiv.prodAssoc =
      P ⊗ₘ (κ ⊗ₖ η.comap (Prod.snd : A × S → S) measurable_snd).comap F hF := by
  rw [Measure.compProd_assoc']
  congr 1
  ext x s hs
  rw [Kernel.compProd_apply hs, Kernel.comap_apply, Kernel.comap_apply, Kernel.compProd_apply hs]
  rfl

theorem exists_double (h22 : type_of% @IGBlueprint.n22_1) {k : ℝ} (hk : flowing k) {Ω S : Type} [MeasurableSpace Ω]
    [MeasurableSpace S] {Q : Measure (Ω × S)} {P : Measure Ω} {Λ : Measure S} {b : Background} {p : Seed} {θ : ℝ}
    {h : Ω → Fld b.U} {γ : Ω → Ray} {O : Window} {l : Sheet} {V : Window} {z : ℕ → ℂ} {ψ : ℝ} {g : S → Fld V}
    {δ : S → ℕ → Ray} (hJ : JointLaw Q P Λ k b p θ h γ O l V z ψ g δ) (φ : ℤ → ℝ) :
    ∃ (X : Type) (_ : MeasurableSpace X) (Q' : Measure (Ω × (S × X))) (Λ' : Measure (S × X)) (ε : X → ℤ → ℕ → Ray),
      Q'.map (fun e => (e.1, e.2.1)) = Q ∧ (∀ q : Ω × S → Prop, (∀ᵐ e ∂Q', q (e.1, e.2.1)) → ∀ᵐ e ∂Q, q e) ∧
      (∀ m, JointLaw Q' P Λ' k b p θ h γ O l V z (φ m) (fun e => g e.1) fun e => ε e.2 m) ∧
      (∀ q q' : ℤ × ℕ, q ≠ q' → OrdinaryFamily (.proper V 0) k Λ' ![z q.2, z q'.2] ![φ q.1, φ q'.1] (fun e => g e.1)
        fun e => ![ε e.2 q.1 q.2, ε e.2 q'.1 q'.2]) ∧
      ∀ (q : ℤ × ℕ) (i : ℕ), OrdinaryFamily (.proper V 0) k Λ' ![z q.2, z i] ![φ q.1, ψ] (fun e => g e.1)
        fun e => ![ε e.2 q.1 q.2, δ e.1 i] := by
  have hP := hJ.prob
  have hΛ : IsProbabilityMeasure Λ := hJ.fam.2.2.1
  obtain ⟨hV, hVt, hVc⟩ : Greenian V ∧ V ≠ ⊤ ∧ IsConnected (points V) := by
    rcases N25_1Fin.bg_cases hJ.fam.2.1 with ⟨hU, U, m, he, h1, h2, h3⟩ | ⟨hU, he⟩
    · cases he; exact ⟨h1, hU, h3⟩
    · cases he
  have hz : ∀ i, z i ∈ points V := fun i => (hJ.fam.2.2.2.2.1 i).1
  have hg := hJ.mg
  -- the family of all angles on the standard space, and its kernel over the field
  let E : ℕ ≃ ℤ × ℕ := (Denumerable.eqv (ℤ × ℕ)).symm
  obtain ⟨Λ₀, hΛ₀⟩ := family_angles h22 hk hV hVt hVc (fun n => z (E n).2) (fun n => hz _) fun n => φ (E n).1
  have hPΛ₀ : IsProbabilityMeasure Λ₀ := hΛ₀.2.2.1
  have hfst : Λ₀.map Prod.fst = Λ.map g := hΛ₀.2.2.2.1.2.trans hJ.fam.2.2.2.1.2.symm
  let η : Kernel (Fld V) (ℕ → RayStd) := Λ₀.condKernel
  have hη : Λ.map g ⊗ₘ η = Λ₀ := by
    rw [← hfst]; exact Λ₀.disintegrate Λ₀.condKernel
  let ηg : Kernel S (ℕ → RayStd) := η.comap g hg
  let Λ' : Measure (S × (ℕ → RayStd)) := Λ ⊗ₘ ηg
  have hΛ'0 : Λ'.map (fun e => (g e.1, e.2)) = Λ₀ := by
    have h1 := compProd_comap_map (J₀ := Λ) hg rfl η (F := id) measurable_id hg (ae_of_all _ fun _ => rfl)
    rw [show η.comap id measurable_id = η from Kernel.comap_id η, hη] at h1
    exact h1
  have hT : Measurable fun e : S × (ℕ → RayStd) => (g e.1, e.2) := (hg.comp measurable_fst).prodMk measurable_snd
  let ε : (ℕ → RayStd) → ℤ → ℕ → Ray := fun x m i => decR (x (E.symm (m, i)))
  have hε : ∀ m i, Measurable fun x => ε x m i := fun m i => measurable_decR.comp (measurable_pi_apply _)
  -- the new family over the field of the experiment
  have hN : OrdinaryFamily (.proper V 0) k Λ' (fun n => z (E n).2) (fun n => φ (E n).1) (fun e => g e.1)
      fun e n => decR (e.2 n) :=
    ordinaryFamily_comp (b := .proper V 0) (h := Prod.fst) (γ := raysOf) hT hΛ'0 measurable_fst measurable_raysOf hΛ₀
  have hNs : ∀ q : ℤ × ℕ, RaySample (.proper V 0) (.flow k 0 0) Λ' (z q.2) (φ q.1) (fun e => g e.1)
      fun e => ε e.2 q.1 q.2 := fun q => by
    have h1 := hN.2.2.2.2.1 (E.symm q)
    simp only [Equiv.apply_symm_apply] at h1
    exact h1
  have hOs : ∀ i, RaySample (.proper V 0) (.flow k 0 0) Λ' (z i) ψ (fun e => g e.1) fun e => δ e.1 i := fun i =>
    raySample_comp (X := (Prod.fst : S × (ℕ → RayStd) → S)) (J := Λ') measurable_fst (Measure.fst_compProd _ _)
      (hJ.fam.2.2.2.2.1 i)
  have hfam : ∀ m, OrdinaryFamily (.proper V 0) k Λ' z (fun _ => φ m) (fun e => g e.1) fun e => ε e.2 m := by
    intro m
    have h1 := N27_5Fin.ordinary_precomp hN (fun i => E.symm (m, i)) fun i j hij => by
      have := E.symm.injective hij; simpa using this
    have e1 : (fun n => z (E n).2) ∘ (fun i => E.symm (m, i)) = z := funext fun i => by simp
    have e2 : (fun n => φ (E n).1) ∘ (fun i => E.symm (m, i)) = fun _ => φ m := funext fun i => by simp
    rw [e1, e2] at h1
    exact h1
  -- the joint law on the larger space
  let Q₁ : Measure ((Ω × S) × (ℕ → RayStd)) := Q ⊗ₘ ηg.comap Prod.snd measurable_snd
  let Q' : Measure (Ω × (S × (ℕ → RayStd))) := Q₁.map MeasurableEquiv.prodAssoc
  have hQ : IsProbabilityMeasure Q := by
    obtain ⟨κ, hκ, F, hF, -, -, rfl⟩ := hJ.law; infer_instance
  have hpr : Measurable fun e : Ω × (S × (ℕ → RayStd)) => (e.1, e.2.1) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have hR : Measurable fun s => restrictField O (g s) := (N25_2.measurable_restrictField hJ.le).comp hg
  have hRe : Λ'.map (fun e => restrictField O (g e.1)) = Λ.map fun s => restrictField O (g s) := by
    have h1 : Λ'.map Prod.fst = Λ := Measure.fst_compProd _ _
    conv_rhs => rw [← h1]
    rw [Measure.map_map hR measurable_fst]; rfl
  refine ⟨ℕ → RayStd, inferInstance, Q', Λ', ε, ?_, fun q hq => ?_, fun m => ?_, fun q q' hqq => ?_, fun q i => ?_⟩
  · rw [Measure.map_map hpr MeasurableEquiv.prodAssoc.measurable]
    exact Measure.fst_compProd Q _
  · have h1 : ∀ᵐ e ∂Q₁, q e.1 :=
      ae_of_ae_map (p := fun e : Ω × (S × (ℕ → RayStd)) => q (e.1, e.2.1))
        MeasurableEquiv.prodAssoc.measurable.aemeasurable hq
    filter_upwards [Measure.ae_ae_of_ae_compProd h1] with e he
    exact he.exists.choose_spec
  · refine ⟨hP, hJ.force, hJ.root, hJ.sheet, hfam m, hJ.dense, hg.comp measurable_fst,
      measurable_pi_iff.2 fun i => (hε m i).comp measurable_snd, hJ.le, by rw [hRe]; exact hJ.dom, ?_⟩
    obtain ⟨κ, hκ, F, hF, k1, k2, k3⟩ := hJ.law
    refine ⟨κ ⊗ₖ ηg.comap Prod.snd measurable_snd, inferInstance, F, hF, ?_, k2, ?_⟩
    · rw [hRe]
      have h1 := compProd_comap_map (J₀ := Λ) (X := fun s => (restrictField O (g s), s)) (hR.prodMk measurable_id) rfl
        (ηg.comap (Prod.snd : Fld O × S → S) measurable_snd) (F := id) measurable_id (hR.prodMk measurable_id)
        (ae_of_all _ fun _ => rfl)
      rw [k1, show (ηg.comap (Prod.snd : Fld O × S → S) measurable_snd).comap id measurable_id =
        ηg.comap Prod.snd measurable_snd from Kernel.comap_id _] at h1
      have hm : Measurable fun e : S × (ℕ → RayStd) => ((restrictField O (g e.1), e.1), e.2) :=
        ((hR.comp measurable_fst).prodMk measurable_fst).prodMk measurable_snd
      have h3 := Measure.map_map (μ := Λ') MeasurableEquiv.prodAssoc.measurable hm
      rw [← Measure.compProd_assoc', ← h1]
      exact h3.symm
    · show Q₁.map _ = _
      rw [← compProd_two P κ ηg hF, ← k3]
  · have h1 := N27_5Fin.ordinary_precomp hN ![E.symm q, E.symm q'] (by
      intro i j hij
      fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; simp at hij; first | exact hqq hij | exact hqq hij.symm))
    have e1 : (fun n => z (E n).2) ∘ ![E.symm q, E.symm q'] = ![z q.2, z q'.2] := funext fun i => by
      fin_cases i <;> simp
    have e2 : (fun n => φ (E n).1) ∘ ![E.symm q, E.symm q'] = ![φ q.1, φ q'.1] := funext fun i => by
      fin_cases i <;> simp
    have e3 : (fun (e : S × (ℕ → RayStd)) (i : Fin 2) => decR (e.2 ((![E.symm q, E.symm q'] : Fin 2 → ℕ) i))) =
        fun e => ![ε e.2 q.1 q.2, ε e.2 q'.1 q'.2] := funext fun e => funext fun i => by
      fin_cases i <;> rfl
    rw [e1, e2, e3] at h1
    exact h1
  · refine ⟨hk, hN.2.1, hN.2.2.1, hN.2.2.2.1, fun j => ?_, ?_⟩
    · fin_cases j
      · exact hNs q
      · exact hOs i
    · obtain ⟨K, h1, -⟩ := hJ.fam.2.2.2.2.2
      have h2 := IGBlueprint.Lib.N29_2.given_comp_output h1 (measurable_pi_apply i)
      exact indep_pair (ε := fun x => ε x q.1 q.2) hg ((measurable_pi_apply i).comp hJ.mδ) (hε _ _) h2 η

/-- **`Doubles k` for every flowing `k`.** -/
theorem doubles {k : ℝ} (hk : flowing k) : Doubles k := fun hJ φ =>
  exists_double (@IGBlueprint.Lib.N22_1Fin.n22_1_of) hk hJ φ

end IGBlueprint.Lib.N28_2P8
