import IGBlueprint.Lib.N27_5CnlTwo
import IGBlueprint.Lib.N27_5FinHR
import IGBlueprint.Lib.N27_5Fam

/-!
# Node 28.2: the family of the joint law on the standard space, and almost sure facts of the joint law

`family_std`: the family of a joint law, coded in the standard space. `pathOf`, `endOf`: the path of a ray up to a
level and the end of this level, as measurable functions. `ae_snd`: almost sure facts about the family hold almost
surely for the joint law.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric

namespace IGBlueprint.Lib.N27_5Cnl

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N27_5Fin IGBlueprint.Lib.N22_1Fin

/-- A family over a proper window may be changed on a null set. -/
theorem family_congr {ι Ω : Type} [Countable ι] [MeasurableSpace Ω] {P : Measure Ω} {b : Background} {k : ℝ}
    {z : ι → ℂ} {θ : ι → ℝ} {h : Ω → Fld b.U} {γ γ' : Ω → ι → Ray} (hU : b.U ≠ ⊤) (he : γ =ᵐ[P] γ')
    (hs : OrdinaryFamily b k P z θ h γ) : OrdinaryFamily b k P z θ h γ' := by
  obtain ⟨h0, h1, h2, h3, h4, K, ⟨h5, h5', h6, h7, h8⟩, h9⟩ := hs
  refine ⟨h0, h1, h2, h3, fun i => ?_, K, ⟨h5, h5'.congr he, h6, h7, fun A B hA hB => ?_⟩, h9⟩
  · obtain ⟨k1, k2, k3⟩ := h4 i
    have hi : (fun x => γ x i) =ᵐ[P] fun x => γ' x i := he.mono fun x hx => congrFun hx i
    refine ⟨k1, k2.congr hi, (ite_eq_right hU).mpr ?_⟩
    have k4 := (ite_eq_right hU ▸ k3 : HasLawOn P _ _)
    have hj := hi.mono fun x hx => (congrArg (fun r => (r, moveField (around b.U (z i)) (z i)
      (θ i * (Seed.flow k 0 0).σ) (h x))) hx)
    exact ⟨k4.1.congr hj, (Measure.map_congr hj).symm.trans k4.2⟩
  · rw [← h8 A B hA hB]
    refine measure_congr ?_
    filter_upwards [he] with x hx
    exact congrArg (fun r => (h x ∈ A ∧ r ∈ B)) hx.symm

/-- The rays of an ordinary sample are good at every level. -/
theorem ae_good_ray {Ω : Type} [MeasurableSpace Ω] {b : Background} {p : Seed} (hp : p.good) (hb : b.fits p)
    {P : Measure Ω} {z : ℂ} {θ : ℝ} {h : Ω → Fld b.U} {γ : Ω → Ray} (hs : RaySample b p P z θ h γ) :
    ∀ᵐ x ∂P, ∀ n, γ x n ∈ Good :=
  (N27_5FinHR.ae_rg1 hp hb hs).mono fun _ hx n => (hx.adm n).good

/-- The sample of the standard space made from a field and a list of rays. -/
def toStd {S : Type} {V : Window} (g : S → Fld V) (δ : S → ℕ → Ray) (e : S) : Std V := (g e, fun i => encR (δ e i))

theorem measurable_toStd {S : Type} [MeasurableSpace S] {V : Window} {g : S → Fld V} {δ : S → ℕ → Ray}
    (hg : Measurable g) (hδ : Measurable δ) : Measurable (toStd g δ) :=
  hg.prodMk (measurable_pi_iff.2 fun i => measurable_encR.comp ((measurable_pi_apply i).comp hδ))

theorem raysOf_toStd {S : Type} {V : Window} {g : S → Fld V} {δ : S → ℕ → Ray} {e : S}
    (h : ∀ i n, δ e i n ∈ Good) : raysOf (toStd g δ e) = δ e := funext fun i => decR_encR (h i)

theorem ae_good_fam {S : Type} [MeasurableSpace S] {Λ : Measure S} {V : Window} {k : ℝ} {z : ℕ → ℂ} {θ : ℕ → ℝ}
    {g : S → Fld V} {δ : S → ℕ → Ray} (hF : OrdinaryFamily (.proper V 0) k Λ z θ g δ) :
    ∀ᵐ e ∂Λ, ∀ i n, δ e i n ∈ Good :=
  ae_all_iff.2 fun i => ae_good_ray (N26_1Fin.flow_good k hF.1) hF.2.1 (hF.2.2.2.2.1 i)

/-- **The family on the standard space.** -/
theorem family_std {S : Type} [MeasurableSpace S] {Λ : Measure S} {V : Window} (hV : V ≠ ⊤) {k : ℝ} {z : ℕ → ℂ}
    {θ : ℕ → ℝ} {g : S → Fld V} {δ : S → ℕ → Ray} (hg : Measurable g) (hδ : Measurable δ)
    (hF : OrdinaryFamily (.proper V 0) k Λ z θ g δ) :
    OrdinaryFamily (.proper V 0) k (Λ.map (toStd g δ)) z θ Prod.fst raysOf := by
  refine family_map (b := .proper V 0) (h := Prod.fst) (γ := raysOf) (T := toStd g δ) hV (measurable_toStd hg hδ)
    measurable_fst measurable_raysOf ?_
  exact family_congr (b := .proper V 0) hV ((ae_good_fam hF).mono fun e he => (raysOf_toStd he).symm) hF

/-- The path of a ray in the plane, moved to its seed. -/
def pathOf (z : ℂ) (e : PlaneRay) : C(ℝ, ℂ) := (rayCode e).2.2 + ContinuousMap.const ℝ z

theorem pathOf_eq {z : ℂ} {e : PlaneRay} (h : e ∈ Good) (t : ℝ) : pathOf z e t = e.η t + z := by
  have h1 : (rayCode e).2.2 t = e.η t := congrArg (fun a : PlaneRay => a.η t) (rayDecode_rayCode h)
  show (rayCode e).2.2 t + z = _
  rw [h1]

theorem measurable_pathOf (z : ℂ) : Measurable (pathOf z) :=
  (continuous_id.add continuous_const).measurable.comp (measurable_snd.comp (measurable_snd.comp measurable_rayCode))

/-- The exit time of a ray from a window. -/
def endOf (W : Window) : PlaneRay → ℝ := onGood fun e => e.exitTime W

theorem measurable_endOf (W : Window) : Measurable (endOf W) := measurable_onGood (measurable_exitTime W)

theorem endOf_eq {W : Window} {e : PlaneRay} (h : e ∈ Good) : endOf W e = e.exitTime W :=
  onGood_eq (f := fun e : PlaneRay => e.exitTime W) h

/-- The passage of a ray up to a level is the path of this level. -/
theorem pos_level {U : Window} {z : ℂ} {γ : Ray} {p : Seed} {θ : ℝ} {j : ℤ} (h : Fine (around U z) γ)
    (hg : ∀ n, γ n ∈ Good) {n : ℕ} {t : ℝ} (ht : t ≤ Ray.endTime (around U z) γ n) :
    (Passage.fromRay U z γ p θ j).pos t = pathOf z (γ n) t := by
  rw [h.pos_eq ⟨n, ht⟩, (h.walks.read ht).2, pathOf_eq (hg n)]

section Joint

variable {Ω S X : Type} [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace X] {P : Measure Ω}
  [IsProbabilityMeasure P] {Λ : Measure S} {F : Ω → X} {κ : Kernel X S} [IsMarkovKernel κ]

theorem ae_fst (hF : Measurable F) {q : Ω → Prop} (h : ∀ᵐ x ∂P, q x) : ∀ᵐ y ∂P ⊗ₘ κ.comap F hF, q y.1 := by
  have h8 : (P ⊗ₘ κ.comap F hF).map Prod.fst = P := Measure.fst_compProd _ _
  rw [← h8] at h
  exact ae_of_ae_map measurable_fst.aemeasurable h

theorem aemeas_fst (hF : Measurable F) {Y : Type} [MeasurableSpace Y] {f : Ω → Y} (h : AEMeasurable f P) :
    AEMeasurable (fun y : Ω × S => f y.1) (P ⊗ₘ κ.comap F hF) := by
  have h8 : (P ⊗ₘ κ.comap F hF).map Prod.fst = P := Measure.fst_compProd _ _
  rw [← h8] at h
  exact h.comp_measurable measurable_fst

omit [IsProbabilityMeasure P] in
/-- **Almost sure facts about the family hold for the joint law.** -/
theorem ae_snd [SFinite Λ] (hF : Measurable F) {R : S → X} (hR : Measurable R) (hac : P.map F ≪ Λ.map R)
    (hκ : (Λ.map fun s => (R s, s)) = (Λ.map R) ⊗ₘ κ) {q : S → Prop} (hq : ∀ᵐ s ∂Λ, q s) :
    ∀ᵐ y ∂P ⊗ₘ κ.comap F hF, q y.2 := by
  set N := toMeasurable Λ {s | ¬ q s}
  have hN : MeasurableSet N := measurableSet_toMeasurable _ _
  have h0 : ∀ᵐ s ∂Λ, s ∉ N := by
    refine measure_eq_zero_iff_ae_notMem.1 ?_
    rw [measure_toMeasurable]; exact ae_iff.1 hq
  have h1 := ae_fiber hF.aemeasurable hR hac hκ h0
  have h2 : ∀ᵐ y ∂P ⊗ₘ κ.comap F hF, y.2 ∉ N := Measure.ae_compProd_of_ae_ae (measurable_snd hN).compl h1
  filter_upwards [h2] with y hy
  by_contra hns
  exact hy (subset_toMeasurable Λ _ hns)

omit [IsProbabilityMeasure P] in
/-- The two observations agree for the joint law. -/
theorem ae_same [SFinite Λ] [MeasurableEq X] (hF : Measurable F) {R : S → X} (hR : Measurable R)
    (hac : P.map F ≪ Λ.map R) (hκ : (Λ.map fun s => (R s, s)) = (Λ.map R) ⊗ₘ κ) :
    ∀ᵐ y ∂P ⊗ₘ κ.comap F hF, R y.2 = F y.1 :=
  Measure.ae_compProd_of_ae_ae (measurableSet_eq_fun (hR.comp measurable_snd) (hF.comp measurable_fst))
    (ae_fiber_eq hF.aemeasurable hR hac hκ)

end Joint

/-- **Helpers for every ray of a family over a dense list**, from the short helpers of 27.3. -/
theorem ae_help_all {k : ℝ} (hS : ShortHelpers k) {S : Type} [MeasurableSpace S] {Λ : Measure S} {V : Window}
    {z : ℕ → ℂ} {φ : ℝ} {g : S → Fld V} {δ : S → ℕ → Ray}
    (hF : OrdinaryFamily (.proper V 0) k Λ z (fun _ => φ) g δ) (hd : denseList V z) :
    ∀ᵐ e ∂Λ, ∀ j, ∀ α β : ℝ,
      Help (Passage.ray V (z j) (δ e j) k φ) (fun i => Passage.ray V (z i) (δ e i) k φ) k α β := by
  have h1 := ae_all_iff.2 fun j => ae_confined hS (b := .proper V 0) hF hd j
  filter_upwards [h1, ae_fine_all hF] with e he hf j α β
  refine help_of_confined ((hf _).isPath) (fun i => (hf _).isPath) (fun i => rfl) fun r u v _ _ hru huv hI O hO => ?_
  obtain ⟨i, hi⟩ := he j r u v hru huv hI O hO
  exact ⟨i.1, hi⟩

end IGBlueprint.Lib.N27_5Cnl
