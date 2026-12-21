import IGBlueprint.Lib.N3_2ReflectedDensity
import IGBlueprint.Lib.N3_2ReflectedMarginal
import IGBlueprint.Lib.N3_2FiniteTargetFieldMeas
import InteractingSLE.Spec.ZhanGT4.A1PatchStair

set_option autoImplicit false
noncomputable section
open Set Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N3_2
open InteractingSLE QuantumZipper InteractingSLE.ZhanGT4
open A1Marg A1Common A1Patch

/-- The actual global one-force finite-target density has both
coordinate martingales, both entrance-continuity properties, and
uniform positive bounded density on every protected rectangle. -/
theorem finite_target_rectField {X Y : Type} [mX : MeasurableSpace X] [mY : MeasurableSpace Y]
    [Nonempty X] [Nonempty Y] {P₁ : Measure X} {P₂ : Measure Y}
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {𝓕₁ : Filtration ℝ≥0 mX} {𝓕₂ : Filtration ℝ≥0 mY}
    {k ρ p : ℝ} (hk : 0<k) (hk4 : k<4) (hρ : 0≤ρ) (hp : 0<p)
    {W₁ : ℝ≥0→X→ℝ} {VR₁ : Fin 2→ℝ≥0→X→ℝ} {B₁ : ℝ≥0→X→ℝ} {ζ₁ : X→ℝ≥0∞}
    {W₂ : ℝ≥0→Y→ℝ} {VL₂ : Fin 2→ℝ≥0→Y→ℝ} {B₂ : ℝ≥0→Y→ℝ} {ζ₂ : Y→ℝ≥0∞}
    (h₁ : IsRegMarginal k (Fin.elim0 : Fin 0→ℝ) ![0,p] Fin.elim0 ![ρ,k-6-ρ] P₁ 𝓕₁ W₁ Fin.elim0 VR₁ B₁ ζ₁)
    (h₂ : IsRegMarginal k ![0,-p] (Fin.elim0 : Fin 0→ℝ) ![ρ,k-6-ρ] Fin.elim0 P₂ 𝓕₂ W₂ VL₂ Fin.elim0 B₂ ζ₂)
    (hg₁ : ∀ x,GoodFiniteTargetRight (W₁ · x) Fin.elim0 (fun i t=>VR₁ i t x) (B₁ · x) (ζ₁ x))
    (hg₂ : ∀ y,GoodFiniteTargetLeft (W₂ · y) (fun i t=>VL₂ i t y) Fin.elim0 (B₂ · y) (ζ₂ y))
    (hBc₁ : ∀ x,Continuous (B₁ · x)) (hBc₂ : ∀ y,Continuous (B₂ · y))
    {H₁ H₂ : ℕ→Set ℂ} {δ q dd : ℕ→ℝ} {N : ℕ→ℝ≥0} {Tm : ℕ→ℝ}
    (hF : IsEnclFamily H₁ H₂ δ q dd p N Tm)
    {S : ℕ→X→ℝ≥0} {T : ℕ→Y→ℝ≥0}
    (hS : ∀ m x,S m x=lifeExit (W₁ · x) (ζ₁ x) (H₁ m) (N m))
    (hT : ∀ m y,T m y=lifeExit (fun t=>W₂ t y+p) (ζ₂ y) (H₂ m) (N m))
    (hs₁ : ∀ m,IsStoppingTime 𝓕₁ fun x=>(S m x:WithTop ℝ≥0))
    (hs₂ : ∀ m,IsStoppingTime 𝓕₂ fun y=>(T m y:WithTop ℝ≥0)) (m : ℕ) :
    IsRectField P₁ P₂ 𝓕₁ 𝓕₂ (S m) (T m) (finiteTargetDensity k ρ p W₁ VR₁ W₂ VL₂) := by
  let D₁ (x : X) := A1Ref.stopDrv (Strip.extPath (W₁ · x)) (S m x)
  let D₂ (y : Y) := fun u=>A1Ref.stopDrv (Strip.extPath (W₂ · y)) (T m y) u+p
  let V₁ (x : X) := Strip.extPath (VR₁ 0 · x)
  let V₂ (y : Y) := fun u=>Strip.extPath (VL₂ 0 · y) u+p
  let M (x : X) (y : Y) (s t : ℝ) := canonicalPrefixDensity k ρ p (D₁ x) (D₂ y) (V₁ x) (V₂ y)
    (originalTargetRead (D₁ x) p) (originalTargetRead (D₂ y) 0) s t
  let G := finiteTargetDensity k ρ p W₁ VR₁ W₂ VL₂
  have hrect (x : X) (y : Y) :
      (S m x:ℝ≥0∞)<ζ₁ x ∧ (T m y:ℝ≥0∞)<ζ₂ y ∧
      OneSeedViewSetup (H₁ m) (H₂ m) (δ m) p (q m) (dd m) (Tm m) (D₁ x) (D₂ y) (S m x) (T m y) ∧
      IsSeedCoordinate (D₁ x) (V₁ x) (S m x) ∧ IsSeedCoordinate (D₂ y) (V₂ y) (T m y) ∧
      (∀ s∈Icc (0:ℝ) (S m x),D₁ x s≤V₁ x s) ∧ (∀ t∈Icc (0:ℝ) (T m y),V₂ y t≤D₂ y t) ∧
      (∀ s∈Ioc (0:ℝ) (S m x),D₁ x s<V₁ x s) ∧ (∀ t∈Ioc (0:ℝ) (T m y),V₂ y t<D₂ y t) := by
    have hh := finite_target_rectangle hρ hp (h₁.path x) (h₂.path y) (hg₁ x) (hg₂ y)
      (hBc₁ x) (hBc₂ y) hF m
    simpa only [←hS m x,←hT m y,D₁,D₂,V₁,V₂] using hh
  have hsN (x : X) : S m x≤N m := by rw [hS];exact lifeExit_le
  have htN (y : Y) : T m y≤N m := by rw [hT];exact lifeExit_le
  let x₀ := Classical.choice (inferInstance : Nonempty X)
  let y₀ := Classical.choice (inferInstance : Nonempty Y)
  have hSζ (x : X) := (hrect x y₀).1
  have hTζ (y : Y) := (hrect x₀ y).2.1
  have hRemote₁ (x : X) (s : ℝ) (hs : s∈Icc (0:ℝ) (S m x)) :=
    (finite_target_right_remote_read hp (h₁.path x) (hg₁ x) (hSζ x)).1 s hs
  have hRemote₂ (y : Y) (t : ℝ) (ht : t∈Icc (0:ℝ) (T m y)) :=
    (finite_target_left_remote_read hp (h₂.path y) (hg₂ y) (hTζ y)).1 t ht
  have hGM (x : X) (y : Y) (s t : ℝ) (hs : s∈Icc (0:ℝ) (S m x)) (ht : t∈Icc (0:ℝ) (T m y)) :
      G (x,y) s t=M x y s t := by
    unfold G finiteTargetDensity M
    exact canonicalPrefixDensity_congr hs.1 ht.1
      (fun u hu=>A1Ref.stopDrv_eqOn _ _ ⟨hu.1,hu.2.trans hs.2⟩)
      (fun u hu=>congrArg (fun z=>z+p) (A1Ref.stopDrv_eqOn _ _ ⟨hu.1,hu.2.trans ht.2⟩))
      rfl rfl (hRemote₁ x s hs) (hRemote₂ y t ht)
  obtain ⟨c,C,hc,hBound⟩ := exists_protected_prefix_density_bounds (Tm:=Tm m) hk hk4 hρ (hF.pp m) (hF.zero_mem_closure₁ m)
  have hcol (y : Y) (t : ℝ) (ht : t∈Icc (0:ℝ) (T m y)) :
      Martingale (fun s : ℝ≥0=>fun x=>M x y (min (s:ℝ) (S m x)) t) 𝓕₁ P₁ := by
    rcases ht.1.eq_or_lt with hzero|htpos
    · rw [←hzero]
      have he : (fun s : ℝ≥0=>fun x=>M x y (min (s:ℝ) (S m x)) 0)=fun _ _=>1 := by
        funext s x
        exact (canonicalPrefixDensity_axes k ρ p (D₁ x) (D₂ y) (V₁ x) (V₂ y) _ _).2 _
      rw [he]
      exact martingale_const 𝓕₁ P₁ 1
    have hremote (x : X) (u : ℝ≥0) (hu : u≤S m x) : VR₁ 1 u x≠W₁ u x := by
      rcases eq_zero_or_pos u with rfl|hu0
      · rw [(h₁.path x).2.2.1 1,(h₁.path x).1];simpa using hp.ne'
      · exact ((hg₁ x).2.1 u hu0 ((ENNReal.coe_le_coe.2 hu).trans_lt (hSζ x)) 1).ne'
    exact (actual_protected_column_ito hk hk4 hρ h₁ hBc₁ (hs₁ m) hSζ hremote hsN
      (hF.zero_mem_closure₁ m) ((hrect x₀ y).2.2.2.2.1) ((hrect x₀ y).2.2.2.2.2.2.1)
      ((hrect x₀ y).2.2.2.2.2.2.2.2) ⟨htpos,ht.2⟩
      (fun x=>(hrect x y).2.2.1) (fun x=>(hrect x y).2.2.2.1)
      (fun x=>(hrect x y).2.2.2.2.2.1) (fun x=>(hrect x y).2.2.2.2.2.2.2.1)).2.2.2.1
  have hrow (x : X) (s : ℝ) (hs : s∈Icc (0:ℝ) (S m x)) :
      Martingale (fun t : ℝ≥0=>fun y=>M x y s (min (t:ℝ) (T m y))) 𝓕₂ P₂ := by
    rcases hs.1.eq_or_lt with hzero|hspos
    · rw [←hzero]
      have he : (fun t : ℝ≥0=>fun y=>M x y 0 (min (t:ℝ) (T m y)))=fun _ _=>1 := by
        funext t y
        exact (canonicalPrefixDensity_axes k ρ p (D₁ x) (D₂ y) (V₁ x) (V₂ y) _ _).1 _
      rw [he]
      exact martingale_const 𝓕₂ P₂ 1
    let D₁' (y : Y) := fun u=>p-D₂ y u
    let V₁' (y : Y) := fun u=>p-V₂ y u
    let D₂' := fun u=>p-D₁ x u
    let V₂' := fun u=>p-V₁ x u
    have hD₁' (y : Y) : D₁' y=A1Ref.stopDrv (Strip.extPath ((-W₂) · y)) (T m y) := by
      funext u;dsimp [D₁',D₂,A1Ref.stopDrv,Strip.extPath];simp;ring
    have hV₁' (y : Y) : V₁' y=Strip.extPath ((-VL₂ 0) · y) := by
      funext u;dsimp [V₁',V₂,Strip.extPath];simp;ring
    have hsource : ((0:ℝ):ℂ)∈closure (sourceReflection p '' H₂ m) := by
      have hh := (sourceReflection_isometry p).continuous.image_closure_subset_closure_image
        (mem_image_of_mem _ (hF.pp m).src)
      rwa [sourceReflection_real,sub_self,Complex.ofReal_zero] at hh
    have hsetup (y : Y) := (hrect x y).2.2.1.reflected (hF.zero_mem_closure₁ m)
    have hV₂' : IsSeedCoordinate D₂' V₂' (S m x) :=
      seed_coordinate_reflection (hrect x y₀).2.2.2.1 p
    have hremote (y : Y) (u : ℝ≥0) (hu : u≤T m y) : (-VL₂ 1) u y≠(-W₂) u y := by
      have hne : VL₂ 1 u y≠W₂ u y := by
        rcases eq_zero_or_pos u with rfl|hu0
        · rw [(h₂.path y).2.1 1,(h₂.path y).1];simpa using (neg_lt_zero.mpr hp).ne
        · exact ((hg₂ y).2.1 u hu0 ((ENNReal.coe_le_coe.2 hu).trans_lt (hTζ y)) 1).ne
      simpa using hne
    have hV₁r (y : Y) := seed_coordinate_reflection (hrect x y).2.2.2.2.1 p
    have hord₂ (u : ℝ) (hu : u∈Icc (0:ℝ) (S m x)) : V₂' u≤D₂' u :=
      sub_le_sub_left ((hrect x y₀).2.2.2.2.2.1 u hu) p
    have hsep₂ (u : ℝ) (hu : u∈Ioc (0:ℝ) (S m x)) : V₂' u<D₂' u :=
      sub_lt_sub_left ((hrect x y₀).2.2.2.2.2.2.2.1 u hu) p
    have hord₁ (y : Y) (u : ℝ) (hu : u∈Icc (0:ℝ) (T m y)) : D₁' y u≤V₁' y u :=
      sub_le_sub_left ((hrect x y).2.2.2.2.2.2.1 u hu) p
    have hsep₁ (y : Y) (u : ℝ) (hu : u∈Ioc (0:ℝ) (T m y)) : D₁' y u<V₁' y u :=
      sub_lt_sub_left ((hrect x y).2.2.2.2.2.2.2.2 u hu) p
    have hIt := actual_protected_column_ito hk hk4 hρ (reflect_finite_target_marginal h₂)
      (fun y=>(hBc₂ y).neg) (hs₂ m) hTζ hremote htN hsource hV₂' hord₂ hsep₂ ⟨hspos,hs.2⟩
      (fun y=>by simpa only [←hD₁' y] using hsetup y)
      (fun y=>by simpa only [←hD₁' y,←hV₁' y] using hV₁r y)
      (fun y u hu=>by simpa only [←hD₁' y,←hV₁' y] using hord₁ y u hu)
      (fun y u hu=>by simpa only [←hD₁' y,←hV₁' y] using hsep₁ y u hu)
    have heq : (fun t : ℝ≥0=>fun y=>canonicalPrefixDensity k ρ p (D₁' y) D₂' (V₁' y) V₂'
      (originalTargetRead (D₁' y) p) (originalTargetRead D₂' 0) (min (t:ℝ) (T m y)) s)=
      (fun t : ℝ≥0=>fun y=>M x y s (min (t:ℝ) (T m y))) := by
      funext t y
      exact canonical_density_reflected_row hk hk4 hρ (hrect x y).2.2.1 (hF.zero_mem_closure₁ m)
        (hrect x y).2.2.2.1 (hrect x y).2.2.2.2.1 (hrect x y).2.2.2.2.2.1
        (hrect x y).2.2.2.2.2.2.1 (hrect x y).2.2.2.2.2.2.2.1
        (hrect x y).2.2.2.2.2.2.2.2 hs ⟨by positivity,min_le_right _ _⟩
    simpa only [←hD₁',←hV₁',heq] using hIt.2.2.2.1
  have hColC (x : X) (y : Y) (t : ℝ) (ht : t∈Icc (0:ℝ) (T m y)) :
      Continuous (fun s : ℝ≥0=>M x y (min (s:ℝ) (S m x)) t) := by
    have hh := protected_prefix_column_continuous hk hk4 hρ (hrect x y).2.2.1
      (hF.zero_mem_closure₁ m) (hrect x y).2.2.2.1 (hrect x y).2.2.2.2.1 (hrect x y).2.2.2.2.2.1
      (hrect x y).2.2.2.2.2.2.1 (hrect x y).2.2.2.2.2.2.2.1 (hrect x y).2.2.2.2.2.2.2.2 ht
    exact continuousOn_univ.1 (hh.comp (NNReal.continuous_coe.min continuous_const).continuousOn
      (fun s _=>⟨by positivity,min_le_right _ _⟩))
  have hRowC (x : X) (y : Y) (s : ℝ) (hs : s∈Icc (0:ℝ) (S m x)) :
      Continuous (fun t : ℝ≥0=>M x y s (min (t:ℝ) (T m y))) := by
    let h := hrect x y
    let D₁' := fun t=>p-D₂ y t
    let D₂' := fun t=>p-D₁ x t
    let V₁' := fun t=>p-V₂ y t
    let V₂' := fun t=>p-V₁ x t
    have hsource : ((0:ℝ):ℂ)∈closure (sourceReflection p '' H₂ m) := by
      have hh := (sourceReflection_isometry p).continuous.image_closure_subset_closure_image
        (mem_image_of_mem _ (hF.pp m).src)
      rwa [sourceReflection_real,sub_self,Complex.ofReal_zero] at hh
    have hh := protected_prefix_column_continuous hk hk4 hρ (h.2.2.1.reflected (hF.zero_mem_closure₁ m))
      hsource (seed_coordinate_reflection h.2.2.2.2.1 p) (seed_coordinate_reflection h.2.2.2.1 p)
      (fun t ht=>sub_le_sub_left (h.2.2.2.2.2.2.1 t ht) p)
      (fun t ht=>sub_le_sub_left (h.2.2.2.2.2.1 t ht) p)
      (fun t ht=>sub_lt_sub_left (h.2.2.2.2.2.2.2.2 t ht) p)
      (fun t ht=>sub_lt_sub_left (h.2.2.2.2.2.2.2.1 t ht) p) hs
    have hc := continuousOn_univ.1 (hh.comp (NNReal.continuous_coe.min continuous_const).continuousOn
      (fun t _=>⟨by positivity,min_le_right _ _⟩))
    apply hc.congr
    intro t
    exact canonical_density_reflected_row hk hk4 hρ h.2.2.1 (hF.zero_mem_closure₁ m)
      h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2.1
      h.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2 hs ⟨by positivity,min_le_right _ _⟩
  refine ⟨hs₁ m,hs₂ m,⟨N m,hsN,htN⟩,⟨c,C,hc,?_⟩,?_ ,?_,?_,?_⟩
  · intro x y s t hs hs' ht ht'
    rw [hGM x y s t ⟨hs,hs'⟩ ⟨ht,ht'⟩]
    exact hBound (hrect x y).2.2.1 (hrect x y).2.2.2.1 (hrect x y).2.2.2.2.1
      (hrect x y).2.2.2.2.2.1 (hrect x y).2.2.2.2.2.2.1
      (hrect x y).2.2.2.2.2.2.2.1 (hrect x y).2.2.2.2.2.2.2.2 s ⟨hs,hs'⟩ t ⟨ht,ht'⟩
  · intro y
    convert hcol y (T m y) ⟨(T m y).coe_nonneg,le_rfl⟩ using 1
    funext s x
    exact hGM x y _ _ ⟨by positivity,min_le_right _ _⟩ ⟨(T m y).coe_nonneg,le_rfl⟩
  · intro x y
    apply (hColC x y (T m y) ⟨(T m y).coe_nonneg,le_rfl⟩).congr
    intro s;exact (hGM x y _ _ ⟨by positivity,min_le_right _ _⟩ ⟨(T m y).coe_nonneg,le_rfl⟩).symm
  · intro x a ha haS
    convert hrow x a ⟨ha,haS⟩ using 1
    funext t y
    exact hGM x y a _ ⟨ha,haS⟩ ⟨by positivity,min_le_right _ _⟩
  · intro x y a ha haS
    apply (hRowC x y a ⟨ha,haS⟩).congr
    intro t;exact (hGM x y a _ ⟨ha,haS⟩ ⟨by positivity,min_le_right _ _⟩).symm

end IGBlueprint.Lib.N3_2
