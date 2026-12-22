import IGBlueprint.Lib.N31_8FinDefs
import IGBlueprint.Lib.N31_3FinDiscs
import IGBlueprint.Lib.N28_2FinFam
import IGBlueprint.Lib.N28_2FinJoint

/-!
# Node 31.8: additional rays on a larger space

`extend`: any field of the proper law carries, on a larger space, rays of one angle from countably many further points.
`skeleton`: 31.7 for two samples with the same geometries, with the rays from all dyadic points adjoined.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real ProbabilityTheory

namespace IGBlueprint.Lib.N31_8Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin

variable {U : Window} {m : ℂ → ℝ} {k θ : ℝ}

/-- Rays from countably many points over one field with mean `m`. -/
theorem exists_noise (hk : flowing k) (hm : properMean U m) (θ : ℝ) (w : ℕ → ℂ) (hw : ∀ i, w i ∈ points U) :
    ∃ Λ : Measure (Fld U × (ℕ → RayStd)), IsProbabilityMeasure Λ ∧ Λ.map Prod.fst = gffLaw U m ∧
      ∀ i, Λ.map (fun e => (decR (e.2 i), moveField (around U (w i)) (w i) (θ * (sd k).σ) e.1)) =
        maximal (sd k) (around U (w i)) (fun v => m (v + w i) + θ * (sd k).σ) := by
  obtain ⟨hV, hVt, hVc, h0⟩ := hm
  have hp : (sd k).good := good hk
  set c := θ * (sd k).σ with hc
  have h0c : ContinuousOn m (points U) := N25_2.continuousOn_of_harmonic h0
  have E : ∀ i, N25_1Fin.ExitLaws (sd k) (around U (w i)) (fun v => m (v + w i) + c) := fun i =>
    N25_1Fin.exitLaws_of N22_1Fin.n22_1_of hp (N30_2Around.properData_around c hV hVt hVc h0 (hw i))
  let M : ∀ i, Measure (MaxPair (around U (w i))) := fun i => maximal (sd k) (around U (w i)) (fun v => m (v + w i) + c)
  have hMp : ∀ i, IsProbabilityMeasure (M i) := fun i => (E i).max.1
  let G : Measure (Fld U) := gffLaw U m
  have hG : IsProbabilityMeasure G :=
    N25_2.isProbabilityMeasure_gffLaw hV.2 (h0c.locallyIntegrableOn U.isOpen.measurableSet)
  have hB : ∀ i, Measurable (moveField U (-w i) (-c) : Fld (around U (w i)) → Fld U) :=
    fun i => measurable_moveField maps_around
  have hF : ∀ i, Measurable (moveField (around U (w i)) (w i) c : Fld U → Fld (around U (w i))) :=
    fun i => measurable_moveField around_maps
  let T : ∀ i, MaxPair (around U (w i)) → Fld U × RayStd := fun i x => (moveField U (-w i) (-c) x.2, encR x.1)
  have hT : ∀ i, Measurable (T i) := fun i =>
    ((hB i).comp measurable_snd).prodMk (measurable_encR.comp measurable_fst)
  have hfst : ∀ i, ((M i).map (T i)).map Prod.fst = G := fun i => by
    rw [Measure.map_map measurable_fst (hT i)]
    have e1 : (M i).map (Prod.fst ∘ T i) = ((M i).map Prod.snd).map (moveField U (-w i) (-c)) := by
      rw [Measure.map_map (hB i) measurable_snd]; rfl
    rw [e1, maximal_snd (E i), ← moveField_law hV h0c, Measure.map_map (hB i) (hF i)]
    have e2 : (moveField U (-w i) (-c) ∘ moveField (around U (w i)) (w i) c : Fld U → Fld U) = id :=
      funext fun h => move_back_self h
    rw [e2, Measure.map_id]
  obtain ⟨Λ, hΛ, hΛf, hΛi, -⟩ := exists_noise_family G (fun i => (M i).map (T i)) (fun i => inferInstance) hfst
  refine ⟨Λ, hΛ, hΛf, fun i => ?_⟩
  have hS : Measurable fun y : Fld U × RayStd => (decR y.2, moveField (around U (w i)) (w i) c y.1) :=
    (measurable_decR.comp measurable_snd).prodMk ((hF i).comp measurable_fst)
  have hpi : Measurable fun e : Fld U × (ℕ → RayStd) => (e.1, e.2 i) :=
    measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)
  have e1 : Λ.map (fun e => (decR (e.2 i), moveField (around U (w i)) (w i) c e.1)) =
      (Λ.map fun e => (e.1, e.2 i)).map fun y => (decR y.2, moveField (around U (w i)) (w i) c y.1) := by
    rw [Measure.map_map hS hpi]; rfl
  rw [e1, hΛi i, Measure.map_map hS (hT i)]
  refine (Measure.map_congr ?_).trans Measure.map_id
  filter_upwards [ae_good_maximal (E i)] with x hx
  show (decR (encR x.1), moveField _ _ c (moveField U (-w i) (-c) x.2)) = x
  rw [decR_encR hx, move_forth]

variable {Ω : Type} [MeasurableSpace Ω]

theorem sameField_comp {b : Background} {W ι : Type} [MeasurableSpace W] {P : Measure Ω} {J : Measure W} {X : W → Ω}
    {z : ι → ℂ} {θ : ι → ℝ} {h : Ω → Fld b.U} {γ : Ω → ι → Ray} (hJp : IsProbabilityMeasure J) (hX : Measurable X)
    (hJ : J.map X = P) (hs : SameField b k P z θ h γ) :
    SameField b k J z θ (fun w => h (X w)) (fun w => γ (X w)) :=
  ⟨hs.1, hs.2.1, hJp, hasLawOn_comp hX hJ hs.2.2.2.1, fun i => raySample_comp hX hJ (hs.2.2.2.2 i)⟩

/-- **Additional rays.** -/
theorem extend {P : Measure Ω} {z : ℕ → ℂ} {h : Ω → Fld U} {γ : Ω → ℕ → Ray} (hm : properMean U m)
    (hs : SameField (.proper U m) k P z (fun _ => θ) h γ) (w : ℕ → ℂ) (hw : ∀ i, w i ∈ points U) :
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (J : Measure Ω') (X : Ω' → Ω) (δ : Ω' → ℕ → Ray), IsProbabilityMeasure J ∧
      Measurable X ∧ J.map X = P ∧ (∀ q : Ω → Prop, (∀ᵐ e ∂J, q (X e)) → ∀ᵐ x ∂P, q x) ∧
        SameField (.proper U m) k J w (fun _ => θ) (fun e => h (X e)) δ := by
  obtain ⟨hk, hfit, hP, hlaw, -⟩ := id hs
  obtain ⟨Λ, hΛ, hΛf, hΛi⟩ := exists_noise hk hm θ w hw
  have hVt : ¬ (Background.proper U m).U = ⊤ := hm.2.1
  have hlaw' : HasLawOn P h (gffLaw U m) := by rwa [Background.law, ite_eq_right hVt] at hlaw
  have := LQGMetric.standardBorelSpace_distOn U
  obtain ⟨J, hJ, hJ1, -, hJe, hJq, κ, _, F', hF', hd, hFe, rfl⟩ := exists_conditional_sample P Λ hlaw'.1
    (measurable_fst : Measurable (Prod.fst : Fld U × (ℕ → RayStd) → Fld U)) (by rw [hlaw'.2, hΛf])
  have hJ2 : (P ⊗ₘ κ.comap F' hF').map Prod.snd = Λ := by
    have e1 : (Λ.map fun s => (s.1, s)).map Prod.snd = Λ := by
      have hms : Measurable fun s : Fld U × (ℕ → RayStd) => (s.1, s) := measurable_fst.prodMk measurable_id
      rw [Measure.map_map measurable_snd hms]; exact Measure.map_id
    rw [← e1, hd, ← Measure.snd, ← Measure.snd, Measure.snd_compProd, Measure.snd_compProd, hΛf, ← hlaw'.2, Measure.map_congr hFe]
    ext B hB
    rw [Measure.bind_apply hB (Kernel.aemeasurable _), Measure.bind_apply hB (Kernel.aemeasurable _),
      lintegral_map (κ.measurable_coe hB) hF']
    rfl
  refine ⟨Ω × (Fld U × (ℕ → RayStd)), inferInstance, _, Prod.fst, fun e i => decR (e.2.2 i), hJ, measurable_fst, hJ1,
    fun q hq => (hJq (fun e => q e.1) hq).mono fun x hx => hx.elim fun _ h => h, hk, hfit, hJ, hasLawOn_comp measurable_fst hJ1 hlaw,
    fun i => ?_⟩
  have m1 : Measurable fun e : Fld U × (ℕ → RayStd) => decR (e.2 i) :=
    measurable_decR.comp ((measurable_pi_apply i).comp measurable_snd)
  have m2 : Measurable fun e : Fld U × (ℕ → RayStd) => (decR (e.2 i), moveField (around U (w i)) (w i) (θ * (sd k).σ) e.1) :=
    m1.prodMk ((measurable_moveField around_maps).comp measurable_fst)
  refine ⟨hw i, (m1.comp measurable_snd).aemeasurable, (ite_eq_right hVt).mpr ?_⟩
  have h1 : HasLawOn (P ⊗ₘ κ.comap F' hF') (fun e => (decR (e.2.2 i), moveField (around U (w i)) (w i) (θ * (sd k).σ) e.2.1))
      (maximal (sd k) (around U (w i)) (fun v => m (v + w i) + θ * (sd k).σ)) := by
    refine ⟨(m2.comp measurable_snd).aemeasurable, ?_⟩
    rw [← hΛi i, ← hJ2, Measure.map_map m2 measurable_snd]
    rfl
  have h2 : (fun e : Ω × (Fld U × (ℕ → RayStd)) => (decR (e.2.2 i), moveField (around U (w i)) (w i) (θ * (sd k).σ) e.2.1))
      =ᵐ[P ⊗ₘ κ.comap F' hF'] fun e => (decR (e.2.2 i), moveField (around U (w i)) (w i) (θ * (sd k).σ) (h e.1)) :=
    hJe.mono fun e he => by
      show (_, _) = (_, _)
      rw [show e.2.1 = h e.1 from he]
  exact ⟨h1.1.congr h2, (Measure.map_congr h2).symm.trans h1.2⟩

/-- **Step 1.** -/
theorem skeleton (h31_7 : Frozen31_7) : Skeleton := by
  intro Ω _ U P m k θ z h₁ h₂ γ₁ γ₂ a₁ a₂ he o s hs ho V r
  obtain ⟨hm, hd, s₁⟩ := a₁
  obtain ⟨-, -, s₂⟩ := a₂
  -- the dyadic points
  have hcount : (dyadicSeeds U).Countable := by
    refine (countable_range fun q : ℕ × ℤ × ℤ => ((q.2.1 : ℂ) + q.2.2 * Complex.I) / 2 ^ q.1).mono ?_
    rintro z ⟨-, n, a, b, rfl⟩
    exact ⟨(n, a, b), rfl⟩
  have hne : (dyadicSeeds U).Nonempty := by
    obtain ⟨u, hu⟩ := hm.2.2.1.nonempty
    exact closure_nonempty_iff.1 ⟨u, N31_3Fin.dyadic_dense U hu⟩
  obtain ⟨w, hw⟩ := hcount.exists_eq_range hne
  have hwU : ∀ i, w i ∈ points U := fun i => (hw ▸ mem_range_self i : w i ∈ dyadicSeeds U).1
  -- both families
  obtain ⟨Ω₁, _, J₁, X₁, δ₁, j1, x1, e1, c1, d1⟩ := extend hm s₁ w hwU
  have s₂' := sameField_comp j1 x1 e1 s₂
  obtain ⟨Ω₂, _, J₂, X₂, δ₂, j2, x2, e2, c2, d2⟩ := extend hm s₂' w hwU
  have hX : Measurable fun e => X₁ (X₂ e) := x1.comp x2
  have hJ : J₂.map (fun e => X₁ (X₂ e)) = P := by
    rw [← e1, ← e2, Measure.map_map x1 x2]; rfl
  let a : TreeSample U Ω₂ := ⟨fun e => h₁ (X₁ (X₂ e)), fun e => γ₁ (X₁ (X₂ e)), fun e => δ₁ (X₂ e)⟩
  let b : TreeSample U Ω₂ := ⟨fun e => h₂ (X₁ (X₂ e)), fun e => γ₂ (X₁ (X₂ e)), δ₂⟩
  have d1' : SameField (.proper U m) k J₂ w (fun _ => θ) (fun e => h₁ (X₁ (X₂ e))) (fun e => δ₁ (X₂ e)) :=
    sameField_comp (b := .proper U m) (P := J₁) (X := X₂) (h := fun e => h₁ (X₁ e)) (γ := δ₁) j2 x2 e2 d1
  have s₁' : SameField (.proper U m) k J₂ z (fun _ => θ) (fun e => h₁ (X₁ (X₂ e))) (fun e => γ₁ (X₁ (X₂ e))) :=
    sameField_comp (b := .proper U m) (P := P) (X := fun e => X₁ (X₂ e)) (h := h₁) (γ := γ₁) j2 hX hJ s₁
  have s₂'' : SameField (.proper U m) k J₂ z (fun _ => θ) (fun e => h₂ (X₁ (X₂ e))) (fun e => γ₂ (X₁ (X₂ e))) :=
    sameField_comp (b := .proper U m) (P := P) (X := fun e => X₁ (X₂ e)) (h := h₂) (γ := γ₂) j2 hX hJ s₂
  have ha : a.valid J₂ m k θ z w := ⟨hm, hd, s₁', d1'⟩
  have hb : b.valid J₂ m k θ z w := ⟨hm, hd, s₂'', d2⟩
  have hab : a.observedAt z =ᵐ[J₂] b.observedAt z := by
    rw [← hJ] at he
    exact ae_of_ae_map hX.aemeasurable he
  obtain ⟨K, hK, hKe⟩ := h31_7 J₂ m k θ z w a b ha hb hw.symm hab o s hs ho
  refine ⟨K, hK, c1 _ (c2 _ ?_)⟩
  filter_upwards [hKe] with x hx e
  filter_upwards [hx e] with f hf
  obtain ⟨hf1, Z, h1, h2, h3, -, g, h4, h5, h6, h7⟩ := hf
  exact ⟨hf1, Z, h1, h2, h3, g, h4, h5, h6, fun A hA => (h7 A hA).imp fun c hc => hc.2⟩

end IGBlueprint.Lib.N31_8Fin
