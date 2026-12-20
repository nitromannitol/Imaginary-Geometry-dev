import IGBlueprint.Lib.N23_1EntranceGeometry
import IGBlueprint.Lib.N29_1
import IGBlueprint.Lib.N30_1PastGeometry
import IGBlueprint.Lib.N21_2GoodCode
import IGBlueprint.Lib.N21_2AeDescendPred
import IGBlueprint.Lib.N20_0RecordMeas
import IGBlueprint.CompactExits
import IGBlueprint.Lib.CurvePartClock
import LQGMetric.Field.StandardBorelRange

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal Real ENNReal

namespace IGBlueprint.Lib.N23_1
open IGBlueprint IGBlueprint.Lib N21_2 N20_0

/-! # Transfer of ordinary geometry to compact exits

IG.tex 9808: "Exhaust and use the positive exit tilt in Proposition
`prop:proper` for compact exits." The ordinary prefix assertions of the
frozen 23.1 depend only on the plane trace `η`. They hold for the stopped
whole-plane ray at its compact exit time. They therefore pass to any exit law
which a standard Borel stopped whole-plane representation dominates. This is
the form in which the transfer at a compact exit of 22.1 (IG.tex 9527–9545)
supplies them. Statements are written with the frozen `ordinaryTo` unfolded,
because this support file precedes `IGBlueprint.S23`. -/

/-- The compact exit time reads only the plane trace. -/
theorem exitTime_congr_eta {e e' : PlaneRay} (h : e.η = e'.η) (V : Window) :
    e.exitTime V = e'.exitTime V := by
  unfold PlaneRay.exitTime
  rw [h]

/-- The ordinary prefix assertions read only the plane trace. -/
theorem ordinary_congr_eta {e e' : PlaneRay} (h : e.η = e'.η) {T : ℝ}
    (ho : (∀ s t, s < t → t ≤ T →
        ¬ (e.portion s t).finiteTrace ⊆ e.trace s ∧
        ∀ ε : ℝ, 0 < ε → ∃ c : Curve, c.fd (e.portion s t) < ε ∧ c.trace ⊆ e.domain s) ∧
      (∃ l : ℝ → ℂ, ContinuousOn l (Iic T) ∧ InjOn l (Iic T) ∧
        ∀ t ≤ T, Complex.exp (l t) = e.η t) ∧
      ∀ t ≤ T, e.η t ≠ 0 ∧ ∀ V, IsComp (e.prefixTo t).traceᶜ V →
        (∃ f, Extended f disc V) ∧ ∀ f, Extended f disc V →
          volume {θ ∈ Icc (0 : ℝ) fullTurn | 1 < (e.prefixTo t).visits (f (cpt θ))} = 0) :
    (∀ s t, s < t → t ≤ T →
        ¬ (e'.portion s t).finiteTrace ⊆ e'.trace s ∧
        ∀ ε : ℝ, 0 < ε → ∃ c : Curve, c.fd (e'.portion s t) < ε ∧ c.trace ⊆ e'.domain s) ∧
      (∃ l : ℝ → ℂ, ContinuousOn l (Iic T) ∧ InjOn l (Iic T) ∧
        ∀ t ≤ T, Complex.exp (l t) = e'.η t) ∧
      ∀ t ≤ T, e'.η t ≠ 0 ∧ ∀ V, IsComp (e'.prefixTo t).traceᶜ V →
        (∃ f, Extended f disc V) ∧ ∀ f, Extended f disc V →
          volume {θ ∈ Icc (0 : ℝ) fullTurn | 1 < (e'.prefixTo t).visits (f (cpt θ))} = 0 := by
  obtain ⟨U, X, η⟩ := e
  obtain ⟨U', X', η'⟩ := e'
  change η = η' at h
  subst h
  exact ho

/-- The ordinary prefix assertions persist when a generated ray is stopped
precisely at the endpoint of the prefix. -/
theorem ordinary_absolute_of_generated {e : PlaneRay} (hg : e.generated) {T : ℝ}
    (ho : (∀ s t, s < t → t ≤ T →
        ¬ (e.portion s t).finiteTrace ⊆ e.trace s ∧
        ∀ ε : ℝ, 0 < ε → ∃ c : Curve, c.fd (e.portion s t) < ε ∧ c.trace ⊆ e.domain s) ∧
      (∃ l : ℝ → ℂ, ContinuousOn l (Iic T) ∧ InjOn l (Iic T) ∧
        ∀ t ≤ T, Complex.exp (l t) = e.η t) ∧
      ∀ t ≤ T, e.η t ≠ 0 ∧ ∀ V, IsComp (e.prefixTo t).traceᶜ V →
        (∃ f, Extended f disc V) ∧ ∀ f, Extended f disc V →
          volume {θ ∈ Icc (0 : ℝ) fullTurn | 1 < (e.prefixTo t).visits (f (cpt θ))} = 0) :
    (∀ s t, s < t → t ≤ T →
        ¬ ((e.absolute T).portion s t).finiteTrace ⊆ (e.absolute T).trace s ∧
        ∀ ε : ℝ, 0 < ε → ∃ c : Curve, c.fd ((e.absolute T).portion s t) < ε ∧
          c.trace ⊆ (e.absolute T).domain s) ∧
      (∃ l : ℝ → ℂ, ContinuousOn l (Iic T) ∧ InjOn l (Iic T) ∧
        ∀ t ≤ T, Complex.exp (l t) = (e.absolute T).η t) ∧
      ∀ t ≤ T, (e.absolute T).η t ≠ 0 ∧ ∀ V, IsComp ((e.absolute T).prefixTo t).traceᶜ V →
        (∃ f, Extended f disc V) ∧ ∀ f, Extended f disc V →
          volume {θ ∈ Icc (0 : ℝ) fullTurn |
            1 < ((e.absolute T).prefixTo t).visits (f (cpt θ))} = 0 := by
  have hgeom := N30_1PastGeometry.geometricTo_absolute (hg T) le_rfl
  refine ⟨noCross_of_geometricTo hgeom, ?_, ?_⟩
  · obtain ⟨l, hc, hi, he⟩ := ho.2.1
    refine ⟨l, hc, hi, fun t ht => ?_⟩
    change Complex.exp (l t) = e.η (min T t)
    rw [min_eq_right ht]
    exact he t ht
  · intro t ht
    obtain ⟨hn, hinv⟩ := ho.2.2 t ht
    have hpre : (e.absolute T).prefixTo t = e.prefixTo t := by
      unfold PlaneRay.prefixTo
      apply N5_2.ofFun_congr
      intro u hu
      by_cases hu0 : u ≤ 0
      · simp [hu0]
      · have hlog : Real.log u ≤ 0 := Real.log_nonpos (by linarith) hu.2
        have htu : t + Real.log u ≤ T := by linarith
        simp [hu0, PlaneRay.absolute, Function.comp_def, min_eq_right htu]
    refine ⟨?_, ?_⟩
    · change e.η (min T t) ≠ 0
      rwa [min_eq_right ht]
    · rw [hpre]
      exact hinv

/-- Stopped whole-plane samples satisfy the ordinary prefix assertions up
to their compact exit time. -/
theorem ae_ordinary_stopped_entrance {p : Seed} (hp : p.good) (hq : p.q < 4) {V U : Window}
    (hV : exitWindow V U) :
    ∀ᵐ e ∂p.rayLaw,
      (∀ s t, s < t → t ≤ (e.exitRay V).exitTime V →
        ¬ ((e.exitRay V).portion s t).finiteTrace ⊆ (e.exitRay V).trace s ∧
        ∀ ε : ℝ, 0 < ε → ∃ c : Curve, c.fd ((e.exitRay V).portion s t) < ε ∧
          c.trace ⊆ (e.exitRay V).domain s) ∧
      (∃ l : ℝ → ℂ, ContinuousOn l (Iic ((e.exitRay V).exitTime V)) ∧
        InjOn l (Iic ((e.exitRay V).exitTime V)) ∧
        ∀ t ≤ (e.exitRay V).exitTime V, Complex.exp (l t) = (e.exitRay V).η t) ∧
      ∀ t ≤ (e.exitRay V).exitTime V, (e.exitRay V).η t ≠ 0 ∧
        ∀ W, IsComp ((e.exitRay V).prefixTo t).traceᶜ W →
          (∃ f, Extended f disc W) ∧ ∀ f, Extended f disc W →
            volume {θ ∈ Icc (0 : ℝ) fullTurn |
              1 < ((e.exitRay V).prefixTo t).visits (f (cpt θ))} = 0 := by
  filter_upwards [(N24_5.planeLaw_rayLaw hp).2.1, ae_ordinary_prefix_geometry hp hq,
    (n20_1 p.q p.ρ p.μ hp.1 hp.2).2] with e hg ho hInfty
  have htip : N29_1.TipProps e :=
    ⟨N24_5.continuous_η_of_generated hg.1, (hg.1 0).1, N24_5.tendsto_cobounded_of_pt hInfty⟩
  have hVb : Bornology.IsBounded (points V) := hV.2.2.1.isBounded.subset subset_closure
  have hT := N29_1.exitTime_absolute htip hV.1 hVb
  unfold PlaneRay.exitRay
  rw [hT]
  exact ordinary_absolute_of_generated hg.1 (ho _)

/-! ### Descent of arbitrary assertions along exit maps -/

/-- An arbitrary assertion holding at almost every image point of a
standard Borel probability sample holds almost everywhere for the image exit
law, provided the image rays are continuous. The plane rays are coded by the
standard Borel plane code on the continuity locus. -/
theorem ae_map_exitPair_standard {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [Nonempty Ω] {P : Measure Ω} [IsProbabilityMeasure P] {U : Window}
    {Φ : Ω → ExitPair U} (hΦ : Measurable Φ) (hc : ∀ᵐ ω ∂P, (Φ ω).1 ∈ planeCont)
    {A : ExitPair U → Prop} (hA : ∀ᵐ ω ∂P, A (Φ ω)) : ∀ᵐ x ∂P.map Φ, A x := by
  let E : ExitPair U → PlaneCode × Fld U := fun x => (encodePlane x.1, x.2)
  let D : PlaneCode × Fld U → ExitPair U := fun c => (decodePlane c.1, c.2)
  have hE : Measurable E := (measurable_encodePlane.comp measurable_fst).prodMk measurable_snd
  have hDE : ∀ x : ExitPair U, x.1 ∈ planeCont → D (E x) = x :=
    fun x hx => Prod.ext (decodePlane_encode hx) rfl
  letI : StandardBorelSpace (PlaneCode × Fld U) := StandardBorelSpace.prod
  have h1 : ∀ᵐ ω ∂P, A (D ((E ∘ Φ) ω)) := by
    filter_upwards [hA, hc] with ω hω hcω
    change A (D (E (Φ ω)))
    rw [hDE _ hcω]
    exact hω
  have h2 := ae_map_pred_standard (P := P) (f := E ∘ Φ) (p := fun c => A (D c)) (hE.comp hΦ) h1
  rw [← Measure.map_map hE hΦ] at h2
  have h3 := ae_of_ae_map hE.aemeasurable h2
  have h4 : ∀ᵐ x ∂P.map Φ, x.1 ∈ planeCont :=
    (ae_map_iff hΦ.aemeasurable (measurableSet_planeCont.preimage measurable_fst)).2 hc
  filter_upwards [h3, h4] with x hx hcx
  change A (D (E x)) at hx
  rwa [hDE x hcx] at hx

/-! ### The proper-exit interface -/

/-- A standard Borel stopped whole-plane representation dominating an exit
law. The sample space carries a probability `P`; `Φ` is the stopped exit pair
and `g` the whole-plane ray whose compact exit it records. The ray law of `g`
is absolutely continuous with respect to the frozen whole-plane ray law, and
the exit law is absolutely continuous with respect to the image of `P`. Any
finite positive tilt of the image (IG.tex 9469–9479, 9527–9545), any integer
branch shift of the driver and any independent exterior field are allowed,
since only the plane trace is compared. -/
def StoppedPlaneRep (p : Seed) (V : Window) {U : Window} (K : Measure (ExitPair U)) : Prop :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : StandardBorelSpace Ω) (_ : Nonempty Ω)
    (P : Measure Ω) (_ : IsProbabilityMeasure P) (Φ : Ω → ExitPair U) (g : Ω → PlaneRay),
    AEMeasurable Φ P ∧ AEMeasurable g P ∧ K ≪ P.map Φ ∧ P.map g ≪ p.rayLaw ∧
    ∀ᵐ ω ∂P, (Φ ω).1 ∈ planeCont ∧ (Φ ω).1.η = ((g ω).exitRay V).η

/-- A representation persists under absolute continuity, in particular under
any finite tilt of the exit law. -/
theorem StoppedPlaneRep.mono {p : Seed} {V U : Window} {K K' : Measure (ExitPair U)}
    (hK : StoppedPlaneRep p V K) (h : K' ≪ K) : StoppedPlaneRep p V K' := by
  obtain ⟨Ω, i₁, i₂, i₃, P, i₄, Φ, g, hΦ, hg, hKP, hgP, hη⟩ := hK
  exact ⟨Ω, i₁, i₂, i₃, P, i₄, Φ, g, hΦ, hg, h.trans hKP, hgP, hη⟩

/-- An s-finite nonzero reference measure on a standard Borel sample space,
such as an integer-lift counting intensity tilted by a positive density, gives
a representation through its equivalent probability measure. -/
theorem StoppedPlaneRep.of_sfinite {p : Seed} {V U : Window} {K : Measure (ExitPair U)}
    {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    (ν : Measure Ω) [SFinite ν] [NeZero ν] {Φ : Ω → ExitPair U} {g : Ω → PlaneRay}
    (hΦ : Measurable Φ) (hg : Measurable g) (hK : K ≪ ν.map Φ) (hgν : ν.map g ≪ p.rayLaw)
    (hη : ∀ᵐ ω ∂ν, (Φ ω).1 ∈ planeCont ∧ (Φ ω).1.η = ((g ω).exitRay V).η) :
    StoppedPlaneRep p V K :=
  ⟨Ω, inferInstance, inferInstance, inferInstance, ν.toFinite, inferInstance, Φ, g,
    hΦ.aemeasurable, hg.aemeasurable,
    hK.trans ((absolutelyContinuous_toFinite ν).map hΦ),
    ((toFinite_absolutelyContinuous ν).map hg).trans hgν,
    (toFinite_absolutelyContinuous ν).ae_le hη⟩

/-- The unbundled s-finite form, stated without any 23.1 vocabulary, so that
the 22.1 construction can supply it from its own modules. -/
theorem StoppedPlaneRep.of_exists_sfinite {p : Seed} {V U : Window} {K : Measure (ExitPair U)}
    (h : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : StandardBorelSpace Ω) (_ : Nonempty Ω)
      (ν : Measure Ω) (_ : SFinite ν) (_ : NeZero ν) (Φ : Ω → ExitPair U) (g : Ω → PlaneRay),
      Measurable Φ ∧ Measurable g ∧ K ≪ ν.map Φ ∧ ν.map g ≪ p.rayLaw ∧
      ∀ᵐ ω ∂ν, (Φ ω).1 ∈ planeCont ∧ (Φ ω).1.η = ((g ω).exitRay V).η) :
    StoppedPlaneRep p V K := by
  obtain ⟨Ω, i₁, i₂, i₃, ν, i₄, i₅, Φ, g, hΦ, hg, hK, hgν, hη⟩ := h
  exact StoppedPlaneRep.of_sfinite ν hΦ hg hK hgν hη

/-- The frozen exit law is any law satisfying the prescription, once the
prescription has a unique solution. -/
theorem exitJoint_eq_of_unique {p : Seed} {m : ℂ → ℝ} {V U : Window}
    {K : Measure (ExitPair U)} (hu : ∃! J : Measure (ExitPair U), ExitPrescription p m V J)
    (hK : ExitPrescription p m V K) : exitJoint p m V U = K :=
  hu.unique (Classical.epsilon_spec (p := ExitPrescription p m V) ⟨K, hK⟩) hK

/-- Every assertion about the plane trace which holds for almost every
stopped whole-plane ray holds almost everywhere for a represented exit law. -/
theorem StoppedPlaneRep.ae {p : Seed} {V U : Window} {K : Measure (ExitPair U)}
    (hK : StoppedPlaneRep p V K) {A : PlaneRay → Prop}
    (hA : ∀ e e' : PlaneRay, e.η = e'.η → A e → A e')
    (hlaw : ∀ᵐ e ∂p.rayLaw, A (e.exitRay V)) : ∀ᵐ x ∂K, A x.1 := by
  obtain ⟨Ω, i₁, i₂, i₃, P, i₄, Φ, g, hΦ, hg, hKP, hgP, hη⟩ := hK
  have hg' : ∀ᵐ ω ∂P, A ((g ω).exitRay V) :=
    ae_of_ae_map hg (hgP.ae_le hlaw)
  have hmap : P.map Φ = P.map (hΦ.mk Φ) := Measure.map_congr hΦ.ae_eq_mk
  have hc : ∀ᵐ ω ∂P, (hΦ.mk Φ ω).1 ∈ planeCont := by
    filter_upwards [hη, hΦ.ae_eq_mk] with ω h he
    rw [← he]
    exact h.1
  have hA' : ∀ᵐ ω ∂P, A (hΦ.mk Φ ω).1 := by
    filter_upwards [hη, hΦ.ae_eq_mk, hg'] with ω h he hω
    rw [← he]
    exact hA _ _ h.2.symm hω
  have h := ae_map_exitPair_standard hΦ.measurable_mk hc (A := fun x => A x.1) hA'
  rw [← hmap] at h
  exact hKP.ae_le h

/-- The proper-exit clause of 23.1 for a represented exit law. -/
theorem ae_ordinary_exit_of_rep {p : Seed} (hp : p.good) (hq : p.q < 4) {V U : Window}
    (hV : exitWindow V U) {K : Measure (ExitPair U)} (hK : StoppedPlaneRep p V K) :
    ∀ᵐ x ∂K,
      (∀ s t, s < t → t ≤ x.1.exitTime V →
        ¬ (x.1.portion s t).finiteTrace ⊆ x.1.trace s ∧
        ∀ ε : ℝ, 0 < ε → ∃ c : Curve, c.fd (x.1.portion s t) < ε ∧ c.trace ⊆ x.1.domain s) ∧
      (∃ l : ℝ → ℂ, ContinuousOn l (Iic (x.1.exitTime V)) ∧ InjOn l (Iic (x.1.exitTime V)) ∧
        ∀ t ≤ x.1.exitTime V, Complex.exp (l t) = x.1.η t) ∧
      ∀ t ≤ x.1.exitTime V, x.1.η t ≠ 0 ∧ ∀ W, IsComp (x.1.prefixTo t).traceᶜ W →
        (∃ f, Extended f disc W) ∧ ∀ f, Extended f disc W →
          volume {θ ∈ Icc (0 : ℝ) fullTurn | 1 < (x.1.prefixTo t).visits (f (cpt θ))} = 0 := by
  refine hK.ae (A := fun e => (∀ s t, s < t → t ≤ e.exitTime V →
        ¬ (e.portion s t).finiteTrace ⊆ e.trace s ∧
        ∀ ε : ℝ, 0 < ε → ∃ c : Curve, c.fd (e.portion s t) < ε ∧ c.trace ⊆ e.domain s) ∧
      (∃ l : ℝ → ℂ, ContinuousOn l (Iic (e.exitTime V)) ∧ InjOn l (Iic (e.exitTime V)) ∧
        ∀ t ≤ e.exitTime V, Complex.exp (l t) = e.η t) ∧
      ∀ t ≤ e.exitTime V, e.η t ≠ 0 ∧ ∀ W, IsComp (e.prefixTo t).traceᶜ W →
        (∃ f, Extended f disc W) ∧ ∀ f, Extended f disc W →
          volume {θ ∈ Icc (0 : ℝ) fullTurn | 1 < (e.prefixTo t).visits (f (cpt θ))} = 0)
    ?_ (ae_ordinary_stopped_entrance hp hq hV)
  intro e e' h ho
  have hT := exitTime_congr_eta h V
  beta_reduce at ho ⊢
  have ho' := ordinary_congr_eta h ho
  rwa [hT] at ho'

/-- The frozen 23.1 conjunction, given a stopped whole-plane representation
of every proper compact exit law. The first, chordal and radial clauses are
unconditional. -/
theorem n23_1_of_stoppedPlaneRep (p : Seed) (hp : p.good) (hq : p.q < 4)
    (hrep : ∀ U V m, properData U m → exitWindow V U → StoppedPlaneRep p V (exitJoint p m V U)) :
    (∀ᵐ e ∂p.rayLaw, ∀ T : ℝ,
      (∀ s t, s < t → t ≤ T →
        ¬ (e.portion s t).finiteTrace ⊆ e.trace s ∧
        ∀ ε : ℝ, 0 < ε → ∃ c : Curve, c.fd (e.portion s t) < ε ∧ c.trace ⊆ e.domain s) ∧
      (∃ l : ℝ → ℂ, ContinuousOn l (Iic T) ∧ InjOn l (Iic T) ∧
        ∀ t ≤ T, Complex.exp (l t) = e.η t) ∧
      ∀ t ≤ T, e.η t ≠ 0 ∧ ∀ V, IsComp (e.prefixTo t).traceᶜ V →
        (∃ f, Extended f disc V) ∧ ∀ f, Extended f disc V →
          volume {θ ∈ Icc (0 : ℝ) fullTurn | 1 < (e.prefixTo t).visits (f (cpt θ))} = 0) ∧
    (∀ U V m, properData U m → exitWindow V U →
      ∀ᵐ x ∂exitJoint p m V U,
      (∀ s t, s < t → t ≤ x.1.exitTime V →
        ¬ (x.1.portion s t).finiteTrace ⊆ x.1.trace s ∧
        ∀ ε : ℝ, 0 < ε → ∃ c : Curve, c.fd (x.1.portion s t) < ε ∧ c.trace ⊆ x.1.domain s) ∧
      (∃ l : ℝ → ℂ, ContinuousOn l (Iic (x.1.exitTime V)) ∧ InjOn l (Iic (x.1.exitTime V)) ∧
        ∀ t ≤ x.1.exitTime V, Complex.exp (l t) = x.1.η t) ∧
      ∀ t ≤ x.1.exitTime V, x.1.η t ≠ 0 ∧ ∀ W, IsComp (x.1.prefixTo t).traceᶜ W →
        (∃ f, Extended f disc W) ∧ ∀ f, Extended f disc W →
          volume {θ ∈ Icc (0 : ℝ) fullTurn | 1 < (x.1.prefixTo t).visits (f (cpt θ))} = 0) ∧
    (∀ s : Side, ∀ x ∈ insert (0 : ℝ) s.ray,
      let L := chordal p.q (.one s x p.ρ)
      (∀ᵐ c ∂L, c.Simple ∧ (avoid p.q ≤ p.ρ → c.realTrace = {0})) ∧
      ∀ y : ℝ, y ≠ 0 → ∀ᵐ c ∂L, y ∉ c.realTrace) ∧
    ∀ w g, g ∈ Icc (0 : ℝ) fullTurn → ∀ y ∈ circle, y ≠ cis w →
      ∀ᵐ r ∂OneRadial p.q p.ρ (-p.μ) w g, y ∉ range r.tip :=
  ⟨ae_ordinary_prefix_geometry hp hq,
    fun U V m hU hV => ae_ordinary_exit_of_rep hp hq hV (hrep U V m hU hV),
    chordal_clause hp hq,
    fun _ _ hg _ hy hyw => ae_radial_circle_polar ⟨hp.1, hq⟩ hp.2 hg hy hyw⟩

end IGBlueprint.Lib.N23_1

namespace IGBlueprint.Lib.N23_1
open IGBlueprint IGBlueprint.Lib N21_2 N20_0

/-- The frozen 23.1 conjunction with the 22.1 witness as a named argument,
stated exactly in the unbundled s-finite form W1 delivers from its own
modules (no 23.1 vocabulary). The S23 proof body is this term applied to the
witness. -/
theorem n23_1_of_exitWitness (p : Seed) (hp : p.good) (hq : p.q < 4)
    (hW1 : ∀ U V m, properData U m → exitWindow V U →
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : StandardBorelSpace Ω) (_ : Nonempty Ω)
        (ν : Measure Ω) (_ : SFinite ν) (_ : NeZero ν) (Φ : Ω → ExitPair U) (g : Ω → PlaneRay),
        Measurable Φ ∧ Measurable g ∧ exitJoint p m V U ≪ ν.map Φ ∧ ν.map g ≪ p.rayLaw ∧
        ∀ᵐ ω ∂ν, (Φ ω).1 ∈ planeCont ∧ (Φ ω).1.η = ((g ω).exitRay V).η) :
    (∀ᵐ e ∂p.rayLaw, ∀ T : ℝ,
      (∀ s t, s < t → t ≤ T →
        ¬ (e.portion s t).finiteTrace ⊆ e.trace s ∧
        ∀ ε : ℝ, 0 < ε → ∃ c : Curve, c.fd (e.portion s t) < ε ∧ c.trace ⊆ e.domain s) ∧
      (∃ l : ℝ → ℂ, ContinuousOn l (Iic T) ∧ InjOn l (Iic T) ∧
        ∀ t ≤ T, Complex.exp (l t) = e.η t) ∧
      ∀ t ≤ T, e.η t ≠ 0 ∧ ∀ V, IsComp (e.prefixTo t).traceᶜ V →
        (∃ f, Extended f disc V) ∧ ∀ f, Extended f disc V →
          volume {θ ∈ Icc (0 : ℝ) fullTurn | 1 < (e.prefixTo t).visits (f (cpt θ))} = 0) ∧
    (∀ U V m, properData U m → exitWindow V U →
      ∀ᵐ x ∂exitJoint p m V U,
      (∀ s t, s < t → t ≤ x.1.exitTime V →
        ¬ (x.1.portion s t).finiteTrace ⊆ x.1.trace s ∧
        ∀ ε : ℝ, 0 < ε → ∃ c : Curve, c.fd (x.1.portion s t) < ε ∧ c.trace ⊆ x.1.domain s) ∧
      (∃ l : ℝ → ℂ, ContinuousOn l (Iic (x.1.exitTime V)) ∧ InjOn l (Iic (x.1.exitTime V)) ∧
        ∀ t ≤ x.1.exitTime V, Complex.exp (l t) = x.1.η t) ∧
      ∀ t ≤ x.1.exitTime V, x.1.η t ≠ 0 ∧ ∀ W, IsComp (x.1.prefixTo t).traceᶜ W →
        (∃ f, Extended f disc W) ∧ ∀ f, Extended f disc W →
          volume {θ ∈ Icc (0 : ℝ) fullTurn | 1 < (x.1.prefixTo t).visits (f (cpt θ))} = 0) ∧
    (∀ s : Side, ∀ x ∈ insert (0 : ℝ) s.ray,
      let L := chordal p.q (.one s x p.ρ)
      (∀ᵐ c ∂L, c.Simple ∧ (avoid p.q ≤ p.ρ → c.realTrace = {0})) ∧
      ∀ y : ℝ, y ≠ 0 → ∀ᵐ c ∂L, y ∉ c.realTrace) ∧
    ∀ w g, g ∈ Icc (0 : ℝ) fullTurn → ∀ y ∈ circle, y ≠ cis w →
      ∀ᵐ r ∂OneRadial p.q p.ρ (-p.μ) w g, y ∉ range r.tip :=
  n23_1_of_stoppedPlaneRep p hp hq fun U V m hU hV =>
    StoppedPlaneRep.of_exists_sfinite (hW1 U V m hU hV)

end IGBlueprint.Lib.N23_1
