import IGBlueprint.Lib.N3_2FiniteTargetRemoteReads
import IGBlueprint.Lib.N3_2CountableFieldMeas
import InteractingSLE.Spec.ZhanGT4.A1RLawEightFam
import InteractingSLE.Spec.ZhanGT4.A1G3L2StopGen

set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N3_2
open IGBlueprint InteractingSLE QuantumZipper InteractingSLE.ZhanGT4
open A1Marg A1Common A1Patch

/-- A single global density of the original sampled finite-target
records. The right record starts at zero and the left record is
translated to the physical other source. -/
def finiteTargetDensity {X Y : Type*} (k ρ p : ℝ)
    (W₁ : ℝ≥0→X→ℝ) (VR₁ : Fin 2→ℝ≥0→X→ℝ)
    (W₂ : ℝ≥0→Y→ℝ) (VL₂ : Fin 2→ℝ≥0→Y→ℝ)
    (ω : X×Y) : ℝ→ℝ→ℝ :=
  canonicalPrefixDensity k ρ p (Strip.extPath (W₁ · ω.1))
    (fun t=>Strip.extPath (W₂ · ω.2) t+p)
    (Strip.extPath (VR₁ 0 · ω.1)) (fun t=>Strip.extPath (VL₂ 0 · ω.2) t+p)
    (Strip.extPath (VR₁ 1 · ω.1)) (fun t=>Strip.extPath (VL₂ 1 · ω.2) t+p)

/-- The full field of the genuine finite-target marginal records is
measurable on the countable protected rectangles. The Borel random
height reads are instantiated with the original integrated force
coordinates and their exact variational integrals. -/
theorem finite_target_field_measurable {X Y : Type*} [mX : MeasurableSpace X] [mY : MeasurableSpace Y] [Nonempty X] [Nonempty Y]
    {P₁ : Measure X} {P₂ : Measure Y} {𝓕₁ : Filtration ℝ≥0 mX} {𝓕₂ : Filtration ℝ≥0 mY}
    {k ρ p : ℝ} (hk : 0<k) (hk4 : k<4) (hρ : 0≤ρ) (hp : 0<p)
    {W₁ : ℝ≥0→X→ℝ} {VL₁ : Fin 0→ℝ≥0→X→ℝ} {VR₁ : Fin 2→ℝ≥0→X→ℝ}
    {B₁ : ℝ≥0→X→ℝ} {ζ₁ : X→ℝ≥0∞}
    {W₂ : ℝ≥0→Y→ℝ} {VL₂ : Fin 2→ℝ≥0→Y→ℝ} {VR₂ : Fin 0→ℝ≥0→Y→ℝ}
    {B₂ : ℝ≥0→Y→ℝ} {ζ₂ : Y→ℝ≥0∞}
    (h₁ : IsRegMarginal k Fin.elim0 ![0,p] Fin.elim0 ![ρ,k-6-ρ] P₁ 𝓕₁ W₁ VL₁ VR₁ B₁ ζ₁)
    (h₂ : IsRegMarginal k ![0,-p] Fin.elim0 ![ρ,k-6-ρ] Fin.elim0 P₂ 𝓕₂ W₂ VL₂ VR₂ B₂ ζ₂)
    (hg₁ : ∀ x,GoodFiniteTargetRight (W₁ · x) (fun i t=>VL₁ i t x) (fun i t=>VR₁ i t x) (B₁ · x) (ζ₁ x))
    (hg₂ : ∀ y,GoodFiniteTargetLeft (W₂ · y) (fun i t=>VL₂ i t y) (fun i t=>VR₂ i t y) (B₂ · y) (ζ₂ y))
    (hBc₁ : ∀ x,Continuous (B₁ · x)) (hBc₂ : ∀ y,Continuous (B₂ · y))
    {H₁ H₂ : ℕ→Set ℂ} {δ q dd : ℕ→ℝ} {N : ℕ→ℝ≥0} {Tm : ℕ→ℝ}
    (hF : IsEnclFamily H₁ H₂ δ q dd p N Tm)
    {S : ℕ→X→ℝ≥0} {T : ℕ→Y→ℝ≥0}
    (hS : ∀ m x,S m x=lifeExit (W₁ · x) (ζ₁ x) (H₁ m) (N m))
    (hT : ∀ m y,T m y=lifeExit (fun t=>W₂ t y+p) (ζ₂ y) (H₂ m) (N m))
    (hs₁ : ∀ m,IsStoppingTime 𝓕₁ fun x=>(S m x:WithTop ℝ≥0))
    (hs₂ : ∀ m,IsStoppingTime 𝓕₂ fun y=>(T m y:WithTop ℝ≥0)) :
    IsFieldMeas (finiteTargetDensity k ρ p W₁ VR₁ W₂ VL₂) S T := by
  have hSm (m : ℕ) : Measurable (S m) :=
    (A1G3L2.measurable_stop_self (hs₁ m) (fun _=>rfl)).mono (hs₁ m).measurableSpace_le le_rfl
  have hTm (m : ℕ) : Measurable (T m) :=
    (A1G3L2.measurable_stop_self (hs₂ m) (fun _=>rfl)).mono (hs₂ m).measurableSpace_le le_rfl
  apply isFieldMeas_of_countable_rectangles hSm hTm
  intro m
  let D₁ (x : X) := A1Ref.stopDrv (Strip.extPath (W₁ · x)) (S m x)
  let D₂ (y : Y) := fun u=>A1Ref.stopDrv (Strip.extPath (W₂ · y)) (T m y) u+p
  let V₁ (x : X) := Strip.extPath (VR₁ 0 · x)
  let V₂ (y : Y) := fun u=>Strip.extPath (VL₂ 0 · y) u+p
  let Q₁ (x : X) := Strip.extPath (VR₁ 1 · x)
  let Q₂ (y : Y) := fun u=>Strip.extPath (VL₂ 1 · y) u+p
  have hrect (x : X) (y : Y) :
      (S m x:ℝ≥0∞)<ζ₁ x ∧ (T m y:ℝ≥0∞)<ζ₂ y ∧
      OneSeedViewSetup (H₁ m) (H₂ m) (δ m) p (q m) (dd m) (Tm m) (D₁ x) (D₂ y) (S m x) (T m y) ∧
      IsSeedCoordinate (D₁ x) (V₁ x) (S m x) ∧
      IsSeedCoordinate (D₂ y) (V₂ y) (T m y) ∧
      (∀ s∈Icc (0:ℝ) (S m x),D₁ x s≤V₁ x s) ∧
      (∀ t∈Icc (0:ℝ) (T m y),V₂ y t≤D₂ y t) ∧
      (∀ s∈Ioc (0:ℝ) (S m x),D₁ x s<V₁ x s) ∧
      (∀ t∈Ioc (0:ℝ) (T m y),V₂ y t<D₂ y t) := by
    have hh := finite_target_rectangle hρ hp (h₁.path x) (h₂.path y) (hg₁ x) (hg₂ y)
      (hBc₁ x) (hBc₂ y) hF m
    simpa only [←hS m x,←hT m y,D₁,D₂,V₁,V₂] using hh
  -- Expand the actual record facts explicitly, since the path stop
  -- is the only place the finite-target lifetime enters the read.
  have hSL (x : X) : (S m x:ℝ≥0∞)<ζ₁ x := (hrect x (Classical.choice (inferInstance : Nonempty Y))).1
  have hTL (y : Y) : (T m y:ℝ≥0∞)<ζ₂ y := (hrect (Classical.choice (inferInstance : Nonempty X)) y).2.1
  have hDc₁ (x : X) : Continuous (D₁ x) := (hrect x (Classical.choice (inferInstance : Nonempty Y))).2.2.1.cont₁
  have hDc₂ (y : Y) : Continuous (D₂ y) := (hrect (Classical.choice (inferInstance : Nonempty X)) y).2.2.1.cont₂
  have hD₁m (u : ℝ) : Measurable (fun x=>D₁ x u) := by
    have hh := (A1Common.measurable_stopDrv_of_progressive h₁.progW (hs₁ m) u.toNNReal).mono (𝓕₁.le _) le_rfl
    exact hh.congr fun x=>(A1RectMeas.stopDrv_toNNReal _ (S m x).coe_nonneg u)
  have hD₂m (u : ℝ) : Measurable (fun y=>D₂ y u) := by
    have hh := (A1Common.measurable_stopDrv_of_progressive h₂.progW (hs₂ m) u.toNNReal).mono (𝓕₂.le _) le_rfl
    exact (hh.add_const p).congr fun y=>congrArg (fun v=>v+p) (A1RectMeas.stopDrv_toNNReal _ (T m y).coe_nonneg u)
  have hW₂0 (y : Y) : D₂ y 0=p := by
    dsimp [D₂];rw [A1Ref.stopDrv_eqOn _ _ ⟨le_rfl,(T m y).coe_nonneg⟩]
    simp [Strip.extPath,(h₂.path y).1]
  have hV₁m : Measurable (Function.uncurry V₁) :=
    (A1RLaw.measurable_uncurry_of_isStronglyProgressive (h₁.progVR 0)).comp
      ((measurable_real_toNNReal.comp measurable_snd).prodMk measurable_fst)
  have hV₂m : Measurable (Function.uncurry V₂) :=
    ((A1RLaw.measurable_uncurry_of_isStronglyProgressive (h₂.progVL 0)).comp
      ((measurable_real_toNNReal.comp measurable_snd).prodMk measurable_fst)).add_const p
  have hQ₁m : Measurable (Function.uncurry Q₁) :=
    (A1RLaw.measurable_uncurry_of_isStronglyProgressive (h₁.progVR 1)).comp
      ((measurable_real_toNNReal.comp measurable_snd).prodMk measurable_fst)
  have hQ₂m : Measurable (Function.uncurry Q₂) :=
    ((A1RLaw.measurable_uncurry_of_isStronglyProgressive (h₂.progVL 1)).comp
      ((measurable_real_toNNReal.comp measurable_snd).prodMk measurable_fst)).add_const p
  have hR₁ (x : X) := finite_target_right_remote_read hp (h₁.path x) (hg₁ x) (hSL x)
  have hR₂ (y : Y) := finite_target_left_remote_read hp (h₂.path y) (hg₂ y) (hTL y)
  have hJ₁ (s : ℝ) (hs : 0≤s) :
      Measurable ({x|s≤S m x}.indicator fun x=>(deriv (fwdMap (D₁ x) s) p).re) := by
    have h := measurable_random_force_variation (w:=W₁) (v:=VR₁ 1) (t:=fun _=>s)
      measurable_const (fun _=>hs) (A1RLaw.measurable_uncurry_of_isStronglyProgressive h₁.progW)
      (A1RLaw.measurable_uncurry_of_isStronglyProgressive (h₁.progVR 1))
    have hE := measurableSet_le measurable_const (NNReal.continuous_coe.measurable.comp (hSm m))
    apply (h.indicator hE).congr
    intro x
    by_cases hx : s≤S m x
    · simp only [indicator_of_mem hx]
      exact ((hR₁ x).2 s ⟨hs,hx⟩).symm
    · simp [hx]
  have hJ₂ (u : X×Y→ℝ) (hu : Measurable u) (hu0 : ∀ ω,0≤u ω) (huT : ∀ ω,u ω≤T m ω.2) :
      Measurable (fun ω=>(deriv (fwdMap (D₂ ω.2) (u ω)) 0).re) := by
    have hpair : Measurable (fun q : ℝ≥0×(X×Y)=>(q.1,q.2.2)) := measurable_fst.prodMk measurable_snd.snd
    have h := measurable_random_force_variation (w:=fun t (ω : X×Y)=>W₂ t ω.2)
      (v:=fun t (ω : X×Y)=>VL₂ 1 t ω.2) hu hu0
      ((A1RLaw.measurable_uncurry_of_isStronglyProgressive h₂.progW).comp hpair)
      ((A1RLaw.measurable_uncurry_of_isStronglyProgressive (h₂.progVL 1)).comp hpair)
    exact h.congr fun ω=>((hR₂ ω.2).2 (u ω) ⟨hu0 ω,huT ω⟩).symm
  have hlocal := protected_fieldMeas_single hk hk4 hρ (hF.pp m) (hF.zero_mem_closure₁ m)
    (hSm m) (hTm m) hDc₁ hDc₂ hD₁m hD₂m hW₂0 hV₁m hV₂m hQ₁m hQ₂m hJ₁ hJ₂
    (fun x y=>(hrect x y).2.2.1)
    (fun x=>(hrect x (Classical.choice (inferInstance : Nonempty Y))).2.2.2.1)
    (fun y=>(hrect (Classical.choice (inferInstance : Nonempty X)) y).2.2.2.2.1)
    (fun x=>(hrect x (Classical.choice (inferInstance : Nonempty Y))).2.2.2.2.2.1)
    (fun y=>(hrect (Classical.choice (inferInstance : Nonempty X)) y).2.2.2.2.2.2.1)
    (fun x=>(hrect x (Classical.choice (inferInstance : Nonempty Y))).2.2.2.2.2.2.2.1)
    (fun y=>(hrect (Classical.choice (inferInstance : Nonempty X)) y).2.2.2.2.2.2.2.2)
    (fun x=>(hR₁ x).1) (fun y=>(hR₂ y).1)
  intro u v hu hv hu0 hv0 hUV
  have hm := hlocal u v hu hv hu0 hv0 hUV
  apply hm.congr
  intro ω
  obtain ⟨_,hu',hv'⟩ := hUV ω
  exact canonicalPrefixDensity_congr (hu0 ω) (hv0 ω)
    (fun t ht=>A1Ref.stopDrv_eqOn _ _ ⟨ht.1,ht.2.trans hu'⟩)
    (fun t ht=>congrArg (fun r=>r+p) (A1Ref.stopDrv_eqOn _ _ ⟨ht.1,ht.2.trans hv'⟩))
    rfl rfl rfl rfl

end IGBlueprint.Lib.N3_2
