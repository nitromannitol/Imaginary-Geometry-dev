import IGBlueprint.Lib.N35_1Defs
import IGBlueprint.S22
import IGBlueprint.S28Graph
import IGBlueprint.S31Samples
import IGBlueprint.Lib.N30_2AroundBase
import IGBlueprint.Lib.N27_5DrawRows
import IGBlueprint.Lib.N27_5SitesBorel
import IGBlueprint.Lib.N27_1History
import IGBlueprint.Lib.N27_1Fields
import IGBlueprint.Lib.N25_2GffLaw
import IGBlueprint.Lib.N25_2FieldBasics
import IGBlueprint.Lib.N22_1MarkovCore
import IGBlueprint.Lib.N25_1ZeroOnly
import IGBlueprint.Lib.N21_1DiskKilled
import IGBlueprint.Lib.N21_1PairCodeAtom
import IGBlueprint.Lib.N21_2PlaneCode
import IGBlueprint.Lib.N22_1AdmissibleBall
import IGBlueprint.Lib.N4_6FieldCompose
import IGBlueprint.Lib.CurveBorel
import Mathlib.Probability.Kernel.Representation
import Mathlib.Probability.Kernel.CondDistrib

/-! 35.1, step 1. The field is recovered from the geometries of the
dense rays once the diagonal statement holds: two copies of one augmented
law are built over the common geometries, and they form a `Pair351`. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N35_1

open IGBlueprint IGBlueprint.Lib LQGMetric

local instance : BorelSpace Sph := ⟨rfl⟩

local instance : SecondCountableTopology Sph := CurveBorel.sph_secondCountable

local instance codeSpace (V : Window) : MeasurableSpace (Fld V × (ℕ → N21_2.PlaneCode)) :=
  @Prod.instMeasurableSpace _ _ inferInstance MeasurableSpace.pi

/-! ### Rays with a given joint law, as functions of the field and a noise -/

theorem exists_noise {α β γ : Type} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [StandardBorelSpace γ] [Nonempty γ] (μ : Measure α) [IsFiniteMeasure μ]
    {Y : α → β} {X : α → γ} (hY : Measurable Y) (hX : Measurable X) :
    ∃ f : β → unitInterval → γ, Measurable (fun q : β × unitInterval => f q.1 q.2) ∧
      ((μ.map Y).prod volume).map (fun q => (q.1, f q.1 q.2)) = μ.map (fun a => (Y a, X a)) := by
  let κ : Kernel β γ := condDistrib X Y μ
  have hκ : (μ.map Y) ⊗ₘ κ = μ.map (fun a => (Y a, X a)) :=
    compProd_map_condDistrib hY.aemeasurable hX.aemeasurable
  obtain ⟨f, hf, hfκ⟩ := Kernel.exists_measurable_map_eq_unitInterval κ
  have hf' : Measurable (fun q : β × unitInterval => f q.1 q.2) := hf
  have hpair : Measurable (fun q : β × unitInterval => (q.1, f q.1 q.2)) :=
    measurable_fst.prodMk hf'
  refine ⟨f, hf', ?_⟩
  rw [← hκ]
  ext s hs
  rw [Measure.map_apply hpair hs, Measure.prod_apply (hpair hs), Measure.compProd_apply hs]
  refine lintegral_congr fun g => ?_
  rw [← hfκ g, Measure.map_apply (show Measurable (f g) from hf'.comp measurable_prodMk_left)
    (measurable_prodMk_left hs)]
  rfl

theorem exists_ray_noise {V : Window} (M : Measure (MaxPair V)) [IsProbabilityMeasure M]
    (hC : ∀ᵐ x ∂M, ∀ n, x.1 n ∈ N20_0.planeCont) :
    ∃ γ : Fld V × unitInterval → Ray, Measurable γ ∧
      ((M.map Prod.snd).prod volume).map (fun q => (γ q, q.1)) = M := by
  let c : MaxPair V → ℕ → N21_2.PlaneCode := fun x n => N21_2.encodePlane (x.1 n)
  have hc : Measurable c := measurable_pi_iff.2 fun n =>
    N21_2.measurable_encodePlane.comp ((measurable_pi_apply n).comp measurable_fst)
  obtain ⟨f, hf', h1⟩ := exists_noise M (Y := Prod.snd) measurable_snd hc
  have hpair : Measurable (fun q : Fld V × unitInterval => (q.1, f q.1 q.2)) :=
    measurable_fst.prodMk hf'
  let dec : (Fld V) × (ℕ → N21_2.PlaneCode) → MaxPair V := fun p =>
    (fun n => N21_2.decodePlane (p.2 n), p.1)
  have hdec : Measurable dec := (measurable_pi_iff.2 fun n => N21_2.measurable_decodePlane.comp
    ((measurable_pi_apply n).comp measurable_snd)).prodMk measurable_fst
  refine ⟨fun q n => N21_2.decodePlane (f q.1 q.2 n), measurable_pi_iff.2 fun n =>
    N21_2.measurable_decodePlane.comp ((measurable_pi_apply n).comp hf'), ?_⟩
  have h2 : (fun q : Fld V × unitInterval => ((fun n => N21_2.decodePlane (f q.1 q.2 n)), q.1)) =
      dec ∘ (fun q => (q.1, f q.1 q.2)) := rfl
  rw [h2, ← Measure.map_map hdec hpair, h1, Measure.map_map hdec (measurable_snd.prodMk hc)]
  have h3 : (dec ∘ fun x : MaxPair V => (x.2, c x)) =ᵐ[M] id := by
    filter_upwards [hC] with x hx
    exact Prod.ext (funext fun n => N21_2.decodePlane_encode (hx n)) rfl
  rw [Measure.map_congr h3, Measure.map_id]

/-! ### The maximal law of 22.1 -/

theorem maximal_data (p : Seed) (hp : p.good) (U : Window) (m : ℂ → ℝ) (hU : properData U m) :
    IsProbabilityMeasure (maximal p U m) ∧
      (∀ᵐ x ∂maximal p U m, ∀ n, x.1 n ∈ N20_0.planeCont) ∧
      (maximal p U m).map Prod.snd = gffLaw U m := by
  have h := IGBlueprint.n22_1 p U m hp hU
  obtain ⟨V0, hV0⟩ := h.2.1
  have hE : Exhausts U (exhauster U) := Classical.epsilon_spec ⟨V0, hV0⟩
  have hM : Maximal p U m (exhauster U) (maximal p U m) :=
    Classical.epsilon_spec (h.2.2.1 _ hE).exists
  have hspec : ∀ i, ExitPrescription p m (exhauster U i) (exitJoint p m (exhauster U i) U) :=
    fun i => Classical.epsilon_spec (h.1 (exhauster U i) (hE.1 i).1).1.exists
  refine ⟨hM.1, N27_1.ae_planeCont_of_exitLaws hM.2.2 hspec, ?_⟩
  have hlaw := hM.2.2 0
  have hz : (maximal p U m).map Prod.snd =
      (exitJoint p m (exhauster U 0) U).map Prod.snd := by
    rw [← hlaw.2, AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hlaw.1]
    rfl
  have hG := (hspec 0).1
  haveI := hG.1
  rw [hz]
  exact N27_1.map_eq_gffLaw_of hU.1.2
    ((N25_2.continuousOn_of_harmonic hU.2.2.2.2).locallyIntegrableOn U.isOpen.measurableSet) hG

/-! ### Transport of the field -/

theorem gffLaw_eq_map_regular {U : Window} (hU : ZBAdmissible U) {m : ℂ → ℝ}
    (hm : LocallyIntegrableOn m (points U)) :
    gffLaw U m = (gffLaw U fun _ => 0).map (fun T => T + regular U m) := by
  have h := N25_2.map_eq_gffLaw_zero hU (N25_2.isZeroBoundaryGFF_gffLaw hU hm)
  rw [← h, Measure.map_map (N25_2.measurable_add_fld _) (N25_2.measurable_sub_fld _)]
  have : (fun T : Fld U => T + regular U m) ∘ (fun T => T - regular U m) = id := by
    funext T
    simp
  rw [this, Measure.map_id]

/-- Translating a proper field with constant mean to the window seen from a seed. -/
theorem map_moveField_const {U V : Window} (z : ℂ) (c m : ℝ) (hU : ZBAdmissible U)
    (hV : ZBAdmissible V) (hpts : points V = {w : ℂ | w + z ∈ points U}) :
    (gffLaw U fun _ => m).map (moveField V z c) = gffLaw V fun _ => m + c := by
  have hm : MapsTo (fun w : ℂ => w + z) (points V) (points U) := fun w hw => by
    rwa [hpts] at hw
  have hd : DifferentiableOn ℂ (fun w : ℂ => w + z) (points V) :=
    (differentiable_id.add_const _).differentiableOn
  have hi : InjOn (fun w : ℂ => w + z) (points V) := fun a _ b _ h => add_right_cancel h
  obtain ⟨P1, hs1, hP1, -, hq1⟩ := N4_6FieldCompose.pullAdd_rule
    (U := U) (b := fun _ => c) hd hi hm continuousOn_const
  obtain ⟨P2, hs2, hP2, hA2, hq2⟩ := N4_6FieldCompose.pullAdd_rule
    (U := U) (b := fun _ => m + c) hd hi hm continuousOn_const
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
  have hmU : LocallyIntegrableOn (fun _ : ℂ => m) (points U) := locallyIntegrableOn_const m
  have key : ∀ T : Fld U, moveField V z c (T + regular U fun _ => m) = moveField V z (m + c) T := by
    intro T
    refine N25_2.fld_ext fun φ => ?_
    have h1 : moveField V z c (T + regular U fun _ => m) φ =
        (T + regular U fun _ => m) (P1 φ) + ∫ w, c * φ w := hP1 _ φ
    have h2 : moveField V z (m + c) T φ = T (P2 φ) + ∫ w, (m + c) * φ w := hP2 _ φ
    -- the two test maps agree
    have hP : P1 φ = P2 φ :=
      DFunLike.ext _ _ fun u => (hform P1 hs1 hq1 φ u).trans (hform P2 hs2 hq2 φ u).symm
    rw [h1, h2, hP]
    have h3 : (T + regular U fun _ => m) (P2 φ) = T (P2 φ) + ∫ w, m * φ w := by
      change T (P2 φ) + regular U (fun _ => m) (P2 φ) = _
      rw [N25_2.regular_apply hmU, hA2 (fun _ => m) φ]
    have hint : ∀ a : ℝ, ∫ w, a * φ w = a * ∫ w, φ w := fun a => integral_const_mul a _
    rw [h3, hint, hint, hint]
    ring
  rw [gffLaw_eq_map_regular hU hmU, Measure.map_map (N25_1.measurable_moveField z c hm)
    (N25_2.measurable_add_fld _)]
  have : moveField (U := U) V z c ∘ (fun T => T + regular U fun _ => m) =
      moveField V z (m + c) := funext key
  rw [this]
  exact N27_5.map_moveField_gffLaw z (m + c) hU hV hpts

/-! ### Rays seen from a point of the window -/

theorem flowing_two : flowing 2 := ⟨by norm_num, by norm_num⟩

theorem chi_two_pos : 0 < chi 2 := by
  change 0 < 2 / Real.sqrt 2 - Real.sqrt 2 / 2
  have h : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h0 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  rw [sub_pos, div_lt_div_iff₀ (by norm_num) h0, h]
  norm_num

attribute [-instance] IGBlueprint.curveTopology in
theorem exists_point_rays (U : Window) (m θ : ℝ) (hG : Greenian U) (hU : U ≠ ⊤)
    (hc : IsConnected (points U)) (x : ℂ) (hx : x ∈ points U) :
    ∃ (γ : Fld U × unitInterval → Ray) (G : Fld U → OpenPath),
      Measurable γ ∧ Measurable G ∧
      HasLawOn ((gffLaw U fun _ => m).prod volume)
        (fun q => (γ q, moveField (around U x) x (θ * (Seed.flow 2 0 0).σ) q.1))
        (maximal (Seed.flow 2 0 0) (around U x) (fun _ => m + θ * (Seed.flow 2 0 0).σ)) ∧
      (∀ᵐ q ∂(gffLaw U fun _ => m).prod volume, Ray.geometry U x (γ q) = G q.1) ∧
      ∀ {Λ : Type} [MeasurableSpace Λ] (Q : Measure Λ) (h : Λ → Fld U) (δ : Λ → Ray),
        HasLawOn Q (fun l => (δ l, moveField (around U x) x (θ * (Seed.flow 2 0 0).σ) (h l)))
          (maximal (Seed.flow 2 0 0) (around U x) (fun _ => m + θ * (Seed.flow 2 0 0).σ)) →
        ∀ᵐ l ∂Q, Ray.geometry U x (δ l) = G (h l) := by
  set p := Seed.flow 2 0 0 with hpdef
  set c := θ * p.σ with hcdef
  have h28 := IGBlueprint.n28_3 2 0 0 flowing_two (by linarith [chi_two_pos])
  have hp : p.good := h28.1
  have hPG : PlaneGraph p := h28.2.2.1
  have hpd : properData (around U x) (fun _ => m + c) :=
    N30_2Around.properData_around (m := fun _ => m) c hG hU hc
      (fun y _ => InnerProductSpace.harmonicAt_const m) hx
  have hpts : points (around U x) = {w : ℂ | w + x ∈ points U} :=
    N30_2Around.points_around hU x
  obtain ⟨hMp, hC, hsnd⟩ := maximal_data p hp (around U x) _ hpd
  haveI := hMp
  set M := maximal p (around U x) (fun _ => m + c) with hMdef
  set mv : Fld U → Fld (around U x) := moveField (around U x) x c with hmvdef
  have hmv : Measurable mv := N25_1.measurable_moveField x c fun w hw => by rwa [hpts] at hw
  have hmU : LocallyIntegrableOn (fun _ : ℂ => m) (points U) := locallyIntegrableOn_const m
  haveI := N25_2.isProbabilityMeasure_gffLaw hG.2 hmU
  have hmap : (gffLaw U fun _ => m).map mv = M.map Prod.snd := by
    rw [hsnd]
    exact map_moveField_const x c m hG.2 hpd.1.2 hpts
  obtain ⟨γ0, hγ0, hlaw0⟩ := exists_ray_noise M hC
  let γ : Fld U × unitInterval → Ray := fun q => γ0 (mv q.1, q.2)
  have hγpair : Measurable (Prod.map mv (id : unitInterval → unitInterval)) :=
    hmv.prodMap measurable_id
  have hγ : Measurable γ := hγ0.comp hγpair
  have hlaw : HasLawOn ((gffLaw U fun _ => m).prod volume) (fun q => (γ q, mv q.1)) M := by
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

end IGBlueprint.Lib.N35_1
