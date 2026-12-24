import IGBlueprint.Lib.P6bInvert
import IGBlueprint.Lib.N35_1Inversion
import IGBlueprint.Lib.N35_1Coupling
import IGBlueprint.S31Samples

/-!
The coupling.  Two samples are built over one set of dense lines, with fields which are independent
given those lines.  If the two fields of every such pair agree then the lines determine the field.
The only change from the disk case is that the mean is a harmonic function, not a constant.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.P6b

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N35_1 LQGMetric

local instance : BorelSpace Sph := ⟨rfl⟩

local instance : SecondCountableTopology Sph := CurveBorel.sph_secondCountable

/-- Translating a proper field with harmonic mean to the window seen from a seed. -/
theorem map_moveField_mean {U V : Window} (z : ℂ) (c : ℝ) (m : ℂ → ℝ) (hm : Harmonic (points U) m)
    (hU : ZBAdmissible U) (hV : ZBAdmissible V) (hpts : points V = {w : ℂ | w + z ∈ points U}) :
    (gffLaw U m).map (moveField V z c) = gffLaw V fun w => m (w + z) + c := by
  have hmap : MapsTo (fun w : ℂ => w + z) (points V) (points U) := fun w hw => by
    rwa [hpts] at hw
  have hd : DifferentiableOn ℂ (fun w : ℂ => w + z) (points V) :=
    (differentiable_id.add_const _).differentiableOn
  have hi : InjOn (fun w : ℂ => w + z) (points V) := fun a _ b _ h => add_right_cancel h
  obtain ⟨P1, hs1, hP1, -, hq1⟩ := N4_6FieldCompose.pullAdd_rule
    (U := U) (b := fun _ => c) hd hi hmap continuousOn_const
  obtain ⟨P0, hs0, hP0, hA0, hq0⟩ := N4_6FieldCompose.pullAdd_rule
    (U := U) (b := fun _ => 0) hd hi hmap continuousOn_const
  have hform : ∀ (P : Test V → Test U),
      (∀ φ, tsupport (P φ : ℂ → ℝ) ⊆ (fun w : ℂ => w + z) '' points V) →
      (∀ (φ : Test V), ∀ w ∈ points V,
        P φ (w + z) * ‖deriv (fun w : ℂ => w + z) w‖ ^ 2 = φ w) →
      ∀ φ u, P φ u = φ (u - z) := by
    intro P hs hq φ u
    by_cases hu : u - z ∈ points V
    · have h := hq φ (u - z) hu
      have hder : deriv (fun w : ℂ => w + z) (u - z) = 1 := by simp
      rwa [hder, norm_one, one_pow, mul_one, sub_add_cancel] at h
    · have h1 : u ∉ tsupport (P φ : ℂ → ℝ) := fun h => hu (by
        obtain ⟨w, hw, rfl⟩ := hs φ h
        simpa using hw)
      have h2 : u - z ∉ tsupport (φ : ℂ → ℝ) := fun h => hu (φ.tsupport_subset h)
      rw [image_eq_zero_of_notMem_tsupport h1, image_eq_zero_of_notMem_tsupport h2]
  have hmc : ContinuousOn m (points U) := N25_2.continuousOn_of_harmonic hm
  have hmU : LocallyIntegrableOn m (points U) :=
    hmc.locallyIntegrableOn U.isOpen.measurableSet
  have hm'c : ContinuousOn (fun w => m (w + z) + c) (points V) :=
    (hmc.comp (continuous_id.add continuous_const).continuousOn hmap).add continuousOn_const
  have hm'V : LocallyIntegrableOn (fun w => m (w + z) + c) (points V) :=
    hm'c.locallyIntegrableOn V.isOpen.measurableSet
  have key : ∀ T : Fld U, moveField V z c (T + regular U m) =
      moveField V z 0 T + regular V (fun w => m (w + z) + c) := by
    intro T
    refine N25_2.fld_ext fun φ => ?_
    have h1 : moveField V z c (T + regular U m) φ =
        (T + regular U m) (P1 φ) + ∫ w, c * φ w := hP1 _ φ
    have h2 : moveField V z 0 T φ = T (P0 φ) + ∫ w, (0 : ℝ) * φ w := hP0 _ φ
    have hP : P1 φ = P0 φ :=
      DFunLike.ext _ _ fun u => (hform P1 hs1 hq1 φ u).trans (hform P0 hs0 hq0 φ u).symm
    change _ = moveField V z 0 T φ + regular V (fun w => m (w + z) + c) φ
    rw [h1, h2, hP, N25_2.regular_apply hm'V]
    have h3 : (T + regular U m) (P0 φ) = T (P0 φ) + ∫ u, m u * P0 φ u := by
      change T (P0 φ) + regular U m (P0 φ) = _
      rw [N25_2.regular_apply hmU]
    have h4 : ∫ u, m u * P0 φ u = ∫ w, m (w + z) * φ w := by
      rw [← integral_add_right_eq_self (fun u => m u * P0 φ u) z]
      refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
      simp only [hform P0 hs0 hq0 φ (w + z), add_sub_cancel_right]
    have hint1 : Integrable fun w => m (w + z) * φ w := by
      have hcont : ContinuousOn (fun w => m (w + z)) (points V) :=
        hmc.comp (continuous_id.add continuous_const).continuousOn hmap
      have hts : tsupport (fun w => m (w + z) * φ w) ⊆ points V :=
        tsupport_mul_subset_right.trans φ.tsupport_subset
      exact ((hcont.mul φ.contDiff.continuous.continuousOn).continuous_of_tsupport_subset
        V.isOpen hts).integrable_of_hasCompactSupport φ.hasCompactSupport.mul_left
    have hint2 : Integrable fun w => c * φ w :=
      (φ.contDiff.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport).const_mul c
    have h5 : ∫ w, (m (w + z) + c) * φ w =
        (∫ w, m (w + z) * φ w) + ∫ w, c * φ w := by
      rw [← integral_add hint1 hint2]
      exact integral_congr_ae (Filter.Eventually.of_forall fun w => add_mul _ _ _)
    rw [h3, h4, h5]
    simp only [zero_mul, integral_zero, add_zero]
    ring
  rw [gffLaw_eq_map_regular hU hmU, Measure.map_map (N25_1.measurable_moveField z c hmap)
    (N25_2.measurable_add_fld _)]
  have : moveField (U := U) V z c ∘ (fun T => T + regular U m) =
      (fun T => T + regular V (fun w => m (w + z) + c)) ∘ moveField (U := U) V z 0 := funext key
  rw [this, ← Measure.map_map (N25_2.measurable_add_fld _)
    (N25_1.measurable_moveField z 0 hmap), N27_5.map_moveField_gffLaw z 0 hU hV hpts,
    ← gffLaw_eq_map_regular hV hm'V]

/-! ### Rays seen from a point of the domain -/

attribute [-instance] IGBlueprint.curveTopology in
theorem exists_point_rays_mean (U : Window) (m : ℂ → ℝ) (θ : ℝ) (hG : Greenian U) (hU : U ≠ ⊤)
    (hm : Harmonic (points U) m) (hc : IsConnected (points U)) (x : ℂ) (hx : x ∈ points U) :
    ∃ (γ : Fld U × unitInterval → Ray) (G : Fld U → OpenPath),
      Measurable γ ∧ Measurable G ∧
      HasLawOn ((gffLaw U m).prod volume)
        (fun q => (γ q, moveField (around U x) x (θ * (Seed.flow 2 0 0).σ) q.1))
        (maximal (Seed.flow 2 0 0) (around U x) (fun w => m (w + x) + θ * (Seed.flow 2 0 0).σ)) ∧
      (∀ᵐ q ∂(gffLaw U m).prod volume, Ray.geometry U x (γ q) = G q.1) ∧
      ∀ {Λ : Type} [MeasurableSpace Λ] (Q : Measure Λ) (h : Λ → Fld U) (δ : Λ → Ray),
        HasLawOn Q (fun l => (δ l, moveField (around U x) x (θ * (Seed.flow 2 0 0).σ) (h l)))
          (maximal (Seed.flow 2 0 0) (around U x) (fun w => m (w + x) + θ * (Seed.flow 2 0 0).σ)) →
        ∀ᵐ l ∂Q, Ray.geometry U x (δ l) = G (h l) := by
  set p := Seed.flow 2 0 0 with hpdef
  set c := θ * p.σ with hcdef
  have h28 := IGBlueprint.n28_3 2 0 0 flowing_two (by linarith [chi_two_pos])
  have hp : p.good := h28.1
  have hPG : PlaneGraph p := h28.2.2.1
  have hpd : properData (around U x) (fun w => m (w + x) + c) :=
    N30_2Around.properData_around c hG hU hc hm hx
  have hpts : points (around U x) = {w : ℂ | w + x ∈ points U} :=
    N30_2Around.points_around hU x
  obtain ⟨hMp, hC, hsnd⟩ := maximal_data p hp (around U x) _ hpd
  have := hMp
  set M := maximal p (around U x) (fun w => m (w + x) + c) with hMdef
  set mv : Fld U → Fld (around U x) := moveField (around U x) x c with hmvdef
  have hmv : Measurable mv := N25_1.measurable_moveField x c fun w hw => by rwa [hpts] at hw
  have hmU : LocallyIntegrableOn m (points U) :=
    (N25_2.continuousOn_of_harmonic hm).locallyIntegrableOn U.isOpen.measurableSet
  have := N25_2.isProbabilityMeasure_gffLaw hG.2 hmU
  have hmap : (gffLaw U m).map mv = M.map Prod.snd := by
    rw [hsnd]
    exact map_moveField_mean x c m hm hG.2 hpd.1.2 hpts
  obtain ⟨γ0, hγ0, hlaw0⟩ := exists_ray_noise M hC
  let γ : Fld U × unitInterval → Ray := fun q => γ0 (mv q.1, q.2)
  have hγpair : Measurable (Prod.map mv (id : unitInterval → unitInterval)) :=
    hmv.prodMap measurable_id
  have hγ : Measurable γ := hγ0.comp hγpair
  have hlaw : HasLawOn ((gffLaw U m).prod volume) (fun q => (γ q, mv q.1)) M := by
    refine ⟨(hγ.prodMk (hmv.comp measurable_fst)).aemeasurable, ?_⟩
    have h1 : (fun q : Fld U × unitInterval => (γ q, mv q.1)) =
        (fun q => (γ0 q, q.1)) ∘ Prod.map mv id := rfl
    rw [h1, ← Measure.map_map (hγ0.prodMk measurable_fst) hγpair,
      ← Measure.map_prod_map _ _ hmv measurable_id, Measure.map_id, hmap, hlaw0]
  obtain ⟨-, f, hf, hfa⟩ := (IGBlueprint.n22_1 p (around U x) _ hp hpd).2.2.2 hPG
  let G : Fld U → OpenPath := fun T n => (f (reduceField p.r (mv T)) n).map (translate x)
  have hred : Measurable (reduceField (U := around U x) p.r) := fun _ hs => hs
  have hG' : Measurable G := measurable_pi_iff.2 fun n => by
    have h1 : Measurable fun T : Fld U => f (reduceField p.r (mv T)) n :=
      (measurable_pi_apply n).comp (hf.comp (hred.comp hmv))
    have h2 : (fun T => G T n) = fun T =>
        Curve.ofRaw (N27_5.translatedRep (f (reduceField p.r (mv T)) n, x)) :=
      funext fun T => N27_5.map_translate_eq _ _
    rw [h2]
    exact CurveBorel.continuous_ofRaw.measurable.comp
      (N27_5.measurable_translatedRep.comp (h1.prodMk measurable_const))
  have htransfer : ∀ {Λ : Type} [MeasurableSpace Λ] (Q : Measure Λ) (h : Λ → Fld U)
      (δ : Λ → Ray), HasLawOn Q (fun l => (δ l, mv (h l))) M →
      ∀ᵐ l ∂Q, Ray.geometry U x (δ l) = G (h l) := by
    intro Λ _ Q h δ hδ
    have h1 : ∀ᵐ y ∂Q.map (fun l => (δ l, mv (h l))),
        f (reduceField p.r y.2) = Ray.code (around U x) y.1 := by
      rw [hδ.2]
      exact hfa
    filter_upwards [ae_of_ae_map hδ.1 h1] with l hl
    funext n
    change (Ray.code (around U x) (δ l) n).map (translate x) = G (h l) n
    rw [← hl]
  exact ⟨γ, G, hγ, hG', hlaw, htransfer _ _ _ hlaw, htransfer⟩

/-! ### The coupling -/

/-- The two fields of every pair over the dense lines agree. -/
def Diagonal (U : Window) (a : ℂ) (m : ℂ → ℝ) (θ : ℝ) (z : ℕ → ℂ) : Prop :=
  ∀ {Λ : Type} [MeasurableSpace Λ] (Q : Measure Λ) (w : ℕ → ℂ) (A B : View U a Λ),
    Pair Q m θ z w A B → A.sample.field =ᵐ[Q] B.sample.field

/-- The labels of the dyadic seeds of a domain which contains a neighbourhood of infinity. -/
theorem exists_labels (U : Window) (hK : ∃ R : ℝ, ∀ v : ℂ, R < ‖v‖ → v ∈ points U) :
    ∃ w : ℕ → ℂ, range w = dyadicSeeds U ∧ Function.Injective w := by
  obtain ⟨R, hR⟩ := hK
  set S := dyadicSeeds U with hS
  have hc : S.Countable := by
    refine (Set.countable_range (fun p : ℕ × ℤ × ℤ =>
      ((p.2.1 : ℂ) + p.2.2 * Complex.I) / 2 ^ p.1)).mono ?_
    rintro z ⟨_, j, b, c, rfl⟩
    exact ⟨(j, b, c), rfl⟩
  have hi : S.Infinite := by
    set N := ⌈R⌉₊ + 1 with hN
    refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ => ((N + k : ℕ) : ℂ))
      (fun i j h => by
        have h' : N + i = N + j := by
          simp only at h
          exact_mod_cast h
        omega) fun k => ?_
    refine ⟨hR _ ?_, 0, (N + k : ℕ), 0, by simp⟩
    rw [Complex.norm_natCast]
    have h3 := Nat.le_ceil R
    have h4 : ((⌈R⌉₊ : ℕ) : ℝ) < ((N + k : ℕ) : ℝ) := by
      exact_mod_cast (show ⌈R⌉₊ < N + k by omega)
    linarith
  have := hc.to_subtype
  have := hi.to_subtype
  obtain ⟨e⟩ : Nonempty (ℕ ≃ S) := nonempty_equiv_of_countable
  refine ⟨fun i => (e i : ℂ), ?_, Subtype.val_injective.comp e.injective⟩
  change range (Subtype.val ∘ e) = S
  rw [e.surjective.range_comp, Subtype.range_coe]

set_option maxHeartbeats 1000000 in
-- the two copies are one long construction
theorem recovers_of_diagonal {Ω : Type} [MeasurableSpace Ω] {U : Window} {a : ℂ} {m : ℂ → ℝ}
    {θ : ℝ} {P : Measure Ω} {z : ℕ → ℂ} (hD : Dom U m a) (h : Ω → Fld U)
    (γ : Ω → ℕ → Ray) (hd : denseRays P m 2 θ z h γ)
    (hc : Diagonal U a m θ z) :
    Recovers P (fun x => geometries U z (γ x)) h := by
  obtain ⟨hpm, hlist, hk, hfit, hP, hh, hray⟩ := hd
  obtain ⟨hG, hU, hcon, hharm⟩ := id hpm
  let ν : Measure (Fld U) := gffLaw U m
  have : IsProbabilityMeasure ν :=
    N25_2.isProbabilityMeasure_gffLaw hG.2 (locallyIntegrableOn_mean hD)
  have hlaw : (Background.proper U m).law = ν := by
    unfold Background.law
    exact ite_eq_right hU
  have hhν : HasLawOn P h ν := by
    rw [hlaw] at hh
    exact hh
  obtain ⟨w, hwr, hwi⟩ := exists_labels U hD.outer
  have hzU : ∀ i, z i ∈ points U := fun i => hlist.1 ⟨i, rfl⟩
  have hwU : ∀ i, w i ∈ points U := fun i => by
    have h1 : w i ∈ dyadicSeeds U := hwr ▸ mem_range_self i
    exact h1.1
  -- point rays over the field
  choose γz Fz hγz hFz hlz hgz htz using fun i =>
    exists_point_rays_mean U m θ hG hU hharm hcon (z i) (hzU i)
  choose γw _Fw hγw _hFw hlw _hgw _htw using fun i =>
    exists_point_rays_mean U m θ hG hU hharm hcon (w i) (hwU i)
  obtain ⟨G, hGm, hGlaw, hGpull⟩ := exists_disk hD (N35_1.shift351 θ)
  set F : Fld U → ℕ → OpenPath := fun T i => Fz i T with hF
  have hFm : Measurable F := measurable_pi_iff.2 fun i => hFz i
  set lam1 : Measure (ℕ → unitInterval) := Measure.infinitePi fun _ => volume with hlam1
  set lam : Measure ((ℕ → unitInterval) × (unitInterval × unitInterval)) :=
    lam1.prod (volume.prod volume) with hlam
  set ρ := ν.prod lam with hρ
  let view : ∀ {Λ : Type}, (Λ → Fld U × ((ℕ → unitInterval) × (unitInterval × unitInterval))) →
      View U a Λ := fun pj =>
    { sample :=
        { field := fun l => (pj l).1
          dense := fun l i => γz i ((pj l).1, (pj l).2.1 i)
          extra := fun l i => γw i ((pj l).1, (pj l).2.1 i) }
      growth := fun l => (G ((pj l).1, (pj l).2.2)).1
      inv := fun l => (G ((pj l).1, (pj l).2.2)).2 }
  -- the law of every copy
  have hcoord : ∀ i, MeasurePreserving
      (fun s : Fld U × ((ℕ → unitInterval) × (unitInterval × unitInterval)) => (s.1, s.2.1 i))
      ρ (ν.prod volume) := fun i =>
    (MeasurePreserving.id ν).prod
      ((measurePreserving_eval_infinitePi (fun _ : ℕ => (volume : Measure unitInterval)) i).comp
        measurePreserving_fst)
  have hfield : MeasurePreserving
      (fun s : Fld U × ((ℕ → unitInterval) × (unitInterval × unitInterval)) => s.1) ρ ν :=
    measurePreserving_fst
  have hlawview : ∀ {Λ : Type} [MeasurableSpace Λ] (Q : Measure Λ) [IsProbabilityMeasure Q]
      (pj : Λ → Fld U × ((ℕ → unitInterval) × (unitInterval × unitInterval)))
      (_hpj : MeasurePreserving pj Q ρ), Law Q m θ z w (view pj) := by
    intro Λ _ Q _ pj hpj
    have hf : HasLawOn Q (fun l => (pj l).1) (Background.proper U m).law := by
      rw [hlaw]
      have h1 := hfield.comp hpj
      exact ⟨h1.measurable.aemeasurable, h1.map_eq⟩
    have hsame : ∀ (y : ℕ → ℂ) (γy : ℕ → Fld U × unitInterval → Ray),
        (∀ i, y i ∈ points U) → (∀ i, Measurable (γy i)) →
        (∀ i, HasLawOn (ν.prod volume) (fun q => (γy i q,
            moveField (around U (y i)) (y i) (θ * (Seed.flow 2 0 0).σ) q.1))
          (maximal (Seed.flow 2 0 0) (around U (y i))
            (fun w => m (w + y i) + θ * (Seed.flow 2 0 0).σ))) →
        SameField (.proper U m) 2 Q y (fun _ => θ) (fun l => (pj l).1)
          (fun l i => γy i ((pj l).1, (pj l).2.1 i)) := by
      intro y γy hy hγm hγl
      refine ⟨hk, hfit, inferInstance, hf, fun i => ⟨hy i, ?_, ?_⟩⟩
      · exact ((hγm i).comp ((hcoord i).comp hpj).measurable).aemeasurable
      · dsimp only [Background.proper]
        refine Eq.mpr (ite_eq_right hU) ?_
        exact hasLawOn_comp_mp (hγl i) ((hcoord i).comp hpj)
    refine ⟨⟨hpm, hlist, hsame z γz hzU hγz hlz, hsame w γw hwU hγw hlw⟩, ?_, ?_⟩
    · have h2 : MeasurePreserving
          (fun s : Fld U × ((ℕ → unitInterval) × (unitInterval × unitInterval)) => (s.1, s.2.2))
          ρ (ν.prod (volume.prod volume)) :=
        (MeasurePreserving.id ν).prod measurePreserving_snd
      exact hasLawOn_comp_mp hGlaw (h2.comp hpj)
    · have h2 : MeasurePreserving
          (fun s : Fld U × ((ℕ → unitInterval) × (unitInterval × unitInterval)) => (s.1, s.2.2))
          ρ (ν.prod (volume.prod volume)) :=
        (MeasurePreserving.id ν).prod measurePreserving_snd
      exact (h2.comp hpj).quasiMeasurePreserving.ae hGpull
  -- the dense geometries of a copy are read from its field
  have hobs : ∀ {Λ : Type} [MeasurableSpace Λ] (Q : Measure Λ)
      (pj : Λ → Fld U × ((ℕ → unitInterval) × (unitInterval × unitInterval)))
      (_hpj : MeasurePreserving pj Q ρ),
      ∀ᵐ l ∂Q, (view pj).sample.observedAt z l = F (pj l).1 := by
    intro Λ _ Q pj hpj
    have h1 : ∀ i, ∀ᵐ l ∂Q,
        Ray.geometry U (z i) (γz i ((pj l).1, (pj l).2.1 i)) = Fz i (pj l).1 := fun i =>
      ((hcoord i).comp hpj).quasiMeasurePreserving.ae (hgz i)
    filter_upwards [ae_all_iff.2 h1] with l hl
    exact funext hl
  have hcan : MeasurePreserving
      (id : Fld U × ((ℕ → unitInterval) × (unitInterval × unitInterval)) → _) ρ ρ :=
    MeasurePreserving.id ρ
  obtain ⟨_, f, hfm, hfa⟩ := (IGBlueprint.n31_3 ρ m 2 θ z w (view id).sample
    (hlawview ρ id hcan).1).1
  have hextra0 : ∀ᵐ s ∂ρ, (view id).sample.additional w s = f (F s.1) := by
    filter_upwards [hfa, hobs ρ id hcan] with s h1 h2
    rw [← h1, h2]
    rfl
  -- the two copies
  set μd := ν.map F with hμd
  have : IsProbabilityMeasure μd := (Measure.isProbabilityMeasure_map_iff hFm.aemeasurable).2 inferInstance
  set κ := condDistrib (id : Fld U → Fld U) F ν with hκ
  have hjoint : μd ⊗ₘ κ = ν.map (fun T => (F T, T)) :=
    compProd_map_condDistrib hFm.aemeasurable measurable_id.aemeasurable
  set Q0 := μd ⊗ₘ (κ ×ₖ κ) with hQ0
  set Q := Q0.prod lam with hQ
  have hpick : ∀ pick : Fld U × Fld U → Fld U, Measurable pick → (κ ×ₖ κ).map pick = κ →
      MeasurePreserving (fun p : (ℕ → OpenPath) × (Fld U × Fld U) => (p.1, pick p.2))
        Q0 (μd ⊗ₘ κ) := by
    intro pick hp hk'
    have hm : Measurable
        (fun p : (ℕ → OpenPath) × (Fld U × Fld U) => (p.1, pick p.2)) :=
      measurable_fst.prodMk (hp.comp measurable_snd)
    refine ⟨hm, ?_⟩
    have h1 := Measure.compProd_map (μ := μd) (κ := κ ×ₖ κ) hp
    rw [hk'] at h1
    exact h1.symm
  have hpick1 : (κ ×ₖ κ).map Prod.fst = κ := by
    rw [← Kernel.fst_eq, Kernel.fst_prod]
  have hpick2 : (κ ×ₖ κ).map Prod.snd = κ := by
    rw [← Kernel.snd_eq, Kernel.snd_prod]
  have hsnd : MeasurePreserving (Prod.snd : (ℕ → OpenPath) × Fld U → Fld U) (μd ⊗ₘ κ) ν := by
    refine ⟨measurable_snd, ?_⟩
    rw [hjoint]
    exact (Measure.map_map measurable_snd (hFm.prodMk measurable_id)).trans Measure.map_id
  have hFeq : ∀ᵐ p ∂μd ⊗ₘ κ, F p.2 = p.1 := by
    rw [hjoint]
    refine (ae_map_iff (hFm.prodMk measurable_id).aemeasurable
      (measurableSet_eq_fun (hFm.comp measurable_snd) measurable_fst)).2 ?_
    exact Eventually.of_forall fun _ => rfl
  have hcopy : ∀ pick : Fld U × Fld U → Fld U, Measurable pick → (κ ×ₖ κ).map pick = κ →
      MeasurePreserving (fun q : ((ℕ → OpenPath) × (Fld U × Fld U)) ×
          ((ℕ → unitInterval) × (unitInterval × unitInterval)) => (pick q.1.2, q.2)) Q ρ ∧
      ∀ᵐ q ∂Q, F (pick q.1.2) = q.1.1 := by
    intro pick hp hk'
    have h1 := hpick pick hp hk'
    refine ⟨(hsnd.comp h1).prod (MeasurePreserving.id lam), ?_⟩
    exact (h1.comp measurePreserving_fst).quasiMeasurePreserving.ae hFeq
  obtain ⟨hA, hAF⟩ := hcopy Prod.fst measurable_fst hpick1
  obtain ⟨hB, hBF⟩ := hcopy Prod.snd measurable_snd hpick2
  set pA := fun q : ((ℕ → OpenPath) × (Fld U × Fld U)) ×
      ((ℕ → unitInterval) × (unitInterval × unitInterval)) => (q.1.2.1, q.2) with hpA
  set pB := fun q : ((ℕ → OpenPath) × (Fld U × Fld U)) ×
      ((ℕ → unitInterval) × (unitInterval × unitInterval)) => (q.1.2.2, q.2) with hpB
  -- conditional independence of the extra rays of the first copy
  have hind : IndependentOver Q (view pA).sample.field (view pA).sample.extra := by
    set Γ : Fld U × (ℕ → unitInterval) → ℕ → Ray := fun p i => γw i (p.1, p.2 i) with hΓdef
    have hΓ : Measurable Γ := by
      refine measurable_pi_iff.2 fun i => ?_
      have h1 : Measurable (fun p : Fld U × (ℕ → unitInterval) => (p.1, p.2 i)) :=
        measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)
      exact (hγw i).comp h1
    set K : Fld U → Measure (ℕ → Ray) := fun T => lam1.map (fun u => Γ (T, u)) with hK
    have hKm : Measurable K := by
      have e : K = fun T => (lam1.map (Prod.mk T)).map Γ := funext fun T =>
        (Measure.map_map hΓ measurable_prodMk_left).symm
      rw [e]
      exact (Measure.measurable_map Γ hΓ).comp Measurable.map_prodMk_left
    have hfm' : Measurable (view pA).sample.field := hfield.measurable.comp hA.measurable
    have hem : Measurable (view pA).sample.extra :=
      hΓ.comp ((hfield.measurable.comp hA.measurable).prodMk
        ((measurable_fst.comp measurable_snd).comp hA.measurable))
    have hQf : Q.map (view pA).sample.field = ν := (hfield.comp hA).map_eq
    refine ⟨K, ⟨hfm'.aemeasurable, hem.aemeasurable, hKm.aemeasurable,
      Eventually.of_forall fun T =>
        (Measure.isProbabilityMeasure_map_iff (hΓ.comp measurable_prodMk_left).aemeasurable).2 inferInstance,
      fun S B hS hB' => ?_⟩, Eventually.of_forall fun T => ?_⟩
    · have hg : MeasurePreserving (fun s : Fld U ×
          ((ℕ → unitInterval) × (unitInterval × unitInterval)) => (s.1, s.2.1)) ρ
          (ν.prod lam1) := (MeasurePreserving.id ν).prod measurePreserving_fst
      have hE : MeasurableSet {p : Fld U × (ℕ → unitInterval) | p.1 ∈ S ∧ Γ p ∈ B} :=
        (measurable_fst hS).inter (hΓ hB')
      have h1 : Q {ω | (view pA).sample.field ω ∈ S ∧ (view pA).sample.extra ω ∈ B} =
          (ν.prod lam1) {p | p.1 ∈ S ∧ Γ p ∈ B} :=
        (hg.comp hA).measure_preimage hE.nullMeasurableSet
      have h2 : ∫⁻ ω in (view pA).sample.field ⁻¹' S, K ((view pA).sample.field ω) B ∂Q =
          ∫⁻ T in S, K T B ∂ν := by
        rw [← hQf, setLIntegral_map hS (f := fun T => K T B)
          ((Measure.measurable_coe hB').comp hKm) hfm']
      rw [h1, h2, Measure.prod_apply hE, ← lintegral_indicator hS]
      refine lintegral_congr fun T => ?_
      by_cases hT : T ∈ S
      · rw [indicator_of_mem hT]
        change _ = lam1.map (fun u => Γ (T, u)) B
        refine Eq.trans ?_ (Measure.map_apply (f := fun u => Γ (T, u))
          (hΓ.comp measurable_prodMk_left) hB').symm
        congr 1
        ext u
        simp [hT]
      · rw [indicator_of_notMem hT]
        have e : Prod.mk T ⁻¹' {p : Fld U × (ℕ → unitInterval) | p.1 ∈ S ∧ Γ p ∈ B} = ∅ := by
          ext u
          simp [hT]
        rw [e, measure_empty]
    · have hm1 : ∀ i, Measurable (fun u : unitInterval => γw i (T, u)) := fun i =>
        (hγw i).comp measurable_prodMk_left
      have : ∀ i, IsProbabilityMeasure
          ((volume : Measure unitInterval).map (fun u => γw i (T, u))) := fun i =>
        (Measure.isProbabilityMeasure_map_iff (hm1 i).aemeasurable).2 inferInstance
      have e : K T = Measure.infinitePi
          (fun i => (volume : Measure unitInterval).map (fun u => γw i (T, u))) :=
        Measure.infinitePi_map_pi (fun _ : ℕ => (volume : Measure unitInterval)) hm1
      rw [e]
      exact iIndepFun_infinitePi (X := fun _ (y : Ray) => y) fun _ => measurable_id
  have hpair : Pair Q m θ z w (view pA) (view pB) := by
    refine ⟨hD, hwr, hwi, hlawview Q pA hA, hlawview Q pB hB, hind, ?_, ?_, ?_⟩
    · have hem : Measurable (view id).sample.extra :=
        measurable_pi_iff.2 fun i => (hγw i).comp (hcoord i).measurable
      have h1 : ∀ pj : _ → Fld U × ((ℕ → unitInterval) × (unitInterval × unitInterval)),
          MeasurePreserving pj Q ρ → Q.map (view pj).sample.extra = ρ.map (view id).sample.extra := by
        intro pj hpj
        rw [← hpj.map_eq, Measure.map_map hem hpj.measurable]
        rfl
      rw [h1 pA hA, h1 pB hB]
    · filter_upwards [hobs Q pA hA, hobs Q pB hB, hAF, hBF] with q h1 h2 h3 h4
      rw [h1, h2]
      exact h3.trans h4.symm
    · filter_upwards [hA.quasiMeasurePreserving.ae hextra0,
        hB.quasiMeasurePreserving.ae hextra0, hAF, hBF] with q h1 h2 h3 h4
      refine h1.trans (Eq.trans ?_ h2.symm)
      exact congrArg f (h3.trans h4.symm)
  have heq : ∀ᵐ q ∂Q, q.1.2.1 = q.1.2.2 := hc Q w (view pA) (view pB) hpair
  have heq0 : ∀ᵐ p ∂Q0, p.2.1 = p.2.2 := by
    have hf1 : MeasurePreserving (Prod.fst : _ × ((ℕ → unitInterval) ×
        (unitInterval × unitInterval)) → (ℕ → OpenPath) × (Fld U × Fld U)) Q Q0 :=
      measurePreserving_fst
    rw [← hf1.map_eq]
    exact (ae_map_iff hf1.measurable.aemeasurable (measurableSet_eq_fun
      (measurable_fst.comp measurable_snd) (measurable_snd.comp measurable_snd))).2 heq
  have hdirac : ∀ᵐ d ∂μd, ∃ y, κ d = Measure.dirac y := by
    have h1 := (Measure.ae_compProd_iff (measurableSet_eq_fun
      (measurable_fst.comp measurable_snd) (measurable_snd.comp measurable_snd))).1 heq0
    filter_upwards [h1] with d hd'
    rw [Kernel.prod_apply] at hd'
    exact N21_1Pair.exists_dirac_of_independent_equal hd'
  obtain ⟨e, he⟩ := exists_measurableEmbedding_real (Fld U)
  let g : (ℕ → OpenPath) → Fld U := fun d => he.invFun (∫ T, e T ∂κ d)
  have hgm : Measurable g := he.measurable_invFun.comp
    (he.measurable.stronglyMeasurable.integral_kernel (κ := κ)).measurable
  have hg1 : ∀ᵐ d ∂μd, κ d = Measure.dirac (g d) := by
    filter_upwards [hdirac] with d ⟨y, hy⟩
    have : g d = y := by
      change he.invFun (∫ T, e T ∂κ d) = y
      rw [hy, integral_dirac]
      exact he.leftInverse_invFun y
    rw [this, hy]
  have hg2 : ∀ᵐ p ∂μd ⊗ₘ κ, p.2 = g p.1 := by
    refine (Measure.ae_compProd_iff (measurableSet_eq_fun measurable_snd
      (hgm.comp measurable_fst))).2 ?_
    filter_upwards [hg1] with d hd'
    rw [hd']
    exact (ae_dirac_iff (measurableSet_eq_fun measurable_id measurable_const)).2 rfl
  have hg3 : ∀ᵐ T ∂ν, g (F T) = T := by
    rw [hjoint] at hg2
    have h1 := ae_of_ae_map (hFm.prodMk measurable_id).aemeasurable hg2
    filter_upwards [h1] with T hT
    exact hT.symm
  -- back to the given sample
  have hPF : ∀ᵐ x ∂P, geometries U z (γ x) = F (h x) := by
    have h1 : ∀ i, ∀ᵐ x ∂P, Ray.geometry U (z i) (γ x i) = Fz i (h x) := by
      intro i
      have h2 := (hray i).2.2
      dsimp only [Background.proper] at h2
      exact htz i P h (fun x => γ x i) (Eq.mp (ite_eq_right hU) h2)
    filter_upwards [ae_all_iff.2 h1] with x hx
    exact funext hx
  refine ⟨(hFm.comp_aemeasurable hhν.1).congr (hPF.mono fun x hx => hx.symm), g, hgm, ?_⟩
  have h1 : ∀ᵐ x ∂P, g (F (h x)) = h x := by
    have h2 : ∀ᵐ T ∂P.map h, g (F T) = T := by rw [hhν.2]; exact hg3
    exact ae_of_ae_map hhν.1 h2
  filter_upwards [h1, hPF] with x h2 h3
  rw [h3]
  exact h2

end IGBlueprint.Lib.P6b
