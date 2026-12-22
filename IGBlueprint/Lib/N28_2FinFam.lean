import IGBlueprint.Lib.N28_2FinMove
import IGBlueprint.Lib.N28_2FinNoise
import IGBlueprint.Lib.N25_1FinFam
import IGBlueprint.Lib.N22_1FinMax
import IGBlueprint.Lib.N25_6FinRay
import IGBlueprint.Lib.N26_1FinMain

/-!
# Node 28.2: an ordinary family over a proper window on a standard space

`exists_family`: for a proper window `V`, countably many seeds and one angle, there is an ordinary
family of rays over the zero-boundary field of `V`, given all together on a standard Borel
probability space.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N28_2Fin

open IGBlueprint N22_1Fin N25_1Fin

/-- Codes of rays. -/
abbrev RayStd := ℕ → RayPath

def decR (s : RayStd) : Ray := fun n => rayDecode (s n)
def encR (γ : Ray) : RayStd := fun n => rayCode (γ n)

theorem measurable_decR : Measurable decR :=
  measurable_pi_iff.2 fun n => measurable_rayDecode.comp (measurable_pi_apply n)

theorem measurable_encR : Measurable encR :=
  measurable_pi_iff.2 fun n => measurable_rayCode.comp (measurable_pi_apply n)

theorem decR_encR {γ : Ray} (h : ∀ n, γ n ∈ Good) : decR (encR γ) = γ :=
  funext fun n => rayDecode_rayCode (h n)

theorem ae_good_maximal {p : Seed} {V : Window} {m : ℂ → ℝ} (E : ExitLaws p V m) :
    ∀ᵐ x ∂maximal p V m, ∀ n, x.1 n ∈ Good := by
  refine ae_all_iff.2 fun n => ?_
  obtain ⟨h1, h2⟩ := E.max.2.2 n
  have h3 := (E.pres _ (E.ex.1 n).1).2.1
  rw [← h2] at h3
  exact (ae_of_ae_map h1 h3).mono fun x hx => (show Adm p _ (x.1 n) from hx).good

theorem maximal_snd {p : Seed} {V : Window} {m : ℂ → ℝ} (E : ExitLaws p V m) :
    (maximal p V m).map Prod.snd = gffLaw V m := by
  obtain ⟨h1, h2⟩ := E.max.2.2 0
  have h3 := (E.pres _ (E.ex.1 0).1).1
  have hm : LocallyIntegrableOn m (points V) :=
    (N25_2.continuousOn_of_harmonic E.data.2.2.2.2).locallyIntegrableOn V.isOpen.measurableSet
  rw [← N22_1Weight.gff_map_adm E.data.1.2 hm h3, ← h2, AEMeasurable.map_map_of_aemeasurable
    measurable_snd.aemeasurable h1]
  rfl

/-- **An ordinary family on a standard space.** -/
theorem exists_family (h22 : N25_6Fin.Frozen22_1) {k : ℝ} (hk : flowing k) {V : Window}
    (hV : Greenian V) (hVt : V ≠ ⊤) (hVc : IsConnected (points V)) (z : ℕ → ℂ)
    (hz : ∀ i, z i ∈ points V) (φ : ℝ) :
    ∃ Λ : Measure (Fld V × (ℕ → RayStd)),
      OrdinaryFamily (.proper V 0) k Λ z (fun _ => φ) Prod.fst (fun e i => decR (e.2 i)) ∧
      ∀ i, Λ.map (fun e => (decR (e.2 i), moveField (around V (z i)) (z i)
          (φ * (Seed.flow k 0 0).σ) e.1)) =
        maximal (.flow k 0 0) (around V (z i)) (fun w => (0 : ℂ → ℝ) (w + z i) +
          φ * (Seed.flow k 0 0).σ) := by
  set p := Seed.flow k 0 0 with hpd
  have hp : p.good := N26_1Fin.flow_good k hk
  set c := φ * p.σ with hc
  have h0 : Harmonic (points V) (0 : ℂ → ℝ) := fun x _ => by
    exact (InnerProductSpace.harmonicOnNhd_const (0 : ℝ) (s := univ)) x trivial
  have h0c : ContinuousOn (0 : ℂ → ℝ) (points V) := continuousOn_const
  have E : ∀ i, ExitLaws p (around V (z i)) (fun w => (0 : ℂ → ℝ) (w + z i) + c) := fun i =>
    exitLaws_of h22 hp (N30_2Around.properData_around c hV hVt hVc h0 (hz i))
  let M : ∀ i, Measure (MaxPair (around V (z i))) := fun i =>
    maximal p (around V (z i)) (fun w => (0 : ℂ → ℝ) (w + z i) + c)
  have hMp : ∀ i, IsProbabilityMeasure (M i) := fun i => (E i).max.1
  let G : Measure (Fld V) := gffLaw V 0
  have hG : IsProbabilityMeasure G :=
    N25_2.isProbabilityMeasure_gffLaw hV.2 (h0c.locallyIntegrableOn V.isOpen.measurableSet)
  have hB : ∀ i, Measurable (moveField V (-z i) (-c) : Fld (around V (z i)) → Fld V) :=
    fun i => measurable_moveField maps_around
  have hF : ∀ i, Measurable (moveField (around V (z i)) (z i) c : Fld V → Fld (around V (z i))) :=
    fun i => measurable_moveField around_maps
  let T : ∀ i, MaxPair (around V (z i)) → Fld V × RayStd := fun i x =>
    (moveField V (-z i) (-c) x.2, encR x.1)
  have hT : ∀ i, Measurable (T i) := fun i =>
    ((hB i).comp measurable_snd).prodMk (measurable_encR.comp measurable_fst)
  have hfst : ∀ i, ((M i).map (T i)).map Prod.fst = G := fun i => by
    rw [Measure.map_map measurable_fst (hT i)]
    have e1 : (M i).map (Prod.fst ∘ T i) = ((M i).map Prod.snd).map (moveField V (-z i) (-c)) := by
      rw [Measure.map_map (hB i) measurable_snd]; rfl
    rw [e1, maximal_snd (E i), ← moveField_law hV h0c, Measure.map_map (hB i) (hF i)]
    have e2 : (moveField V (-z i) (-c) ∘ moveField (around V (z i)) (z i) c : Fld V → Fld V) = id :=
      funext fun h => move_back_self h
    rw [e2, Measure.map_id]
  obtain ⟨Λ, hΛ, hΛf, hΛi, hInd⟩ := exists_noise_family G (fun i => (M i).map (T i))
    (fun i => inferInstance) hfst
  have key : ∀ i, Λ.map (fun e => (decR (e.2 i), moveField (around V (z i)) (z i) c e.1)) = M i := by
    intro i
    have hS : Measurable fun y : Fld V × RayStd =>
        (decR y.2, moveField (around V (z i)) (z i) c y.1) :=
      (measurable_decR.comp measurable_snd).prodMk ((hF i).comp measurable_fst)
    have hpi : Measurable fun e : Fld V × (ℕ → RayStd) => (e.1, e.2 i) :=
      measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)
    have e1 : Λ.map (fun e => (decR (e.2 i), moveField (around V (z i)) (z i) c e.1)) =
        (Λ.map fun e => (e.1, e.2 i)).map fun y =>
          (decR y.2, moveField (around V (z i)) (z i) c y.1) := by
      rw [Measure.map_map hS hpi]; rfl
    rw [e1, hΛi i, Measure.map_map hS (hT i)]
    refine (Measure.map_congr ?_).trans Measure.map_id
    filter_upwards [ae_good_maximal (E i)] with x hx
    show (decR (encR x.1), moveField _ _ c (moveField V (-z i) (-c) x.2)) = x
    rw [decR_encR hx, move_forth]
  have hlaw : (Background.proper V 0).law = G := ite_eq_right hVt
  refine ⟨Λ, ⟨hk, ⟨Or.inl ⟨hV, hVt, h0, rfl⟩, hVc, fun h => absurd h hVt⟩, hΛ,
    ⟨measurable_fst.aemeasurable, hΛf.trans hlaw.symm⟩, fun i => ?_, ?_⟩, key⟩
  · have hm : Measurable fun e : Fld V × (ℕ → RayStd) => decR (e.2 i) :=
      measurable_decR.comp ((measurable_pi_apply i).comp measurable_snd)
    refine ⟨hz i, hm.aemeasurable, ?_⟩
    refine (ite_eq_right hVt).mpr ?_
    exact ⟨(hm.prodMk ((hF i).comp measurable_fst)).aemeasurable, key i⟩
  · exact N29_2.independentOver_coordinate_map hInd (fun _ => decR) fun _ => measurable_decR

end IGBlueprint.Lib.N28_2Fin
