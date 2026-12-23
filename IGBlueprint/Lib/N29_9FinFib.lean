import IGBlueprint.Lib.N29_9FinDet
import IGBlueprint.Lib.N29_9FinKer
import IGBlueprint.Lib.N29_9FinPi

/-!
# Node 29.9: the conditional law of the fields for a fixed first ray

For a fixed first ray `a`, the second coordinate `b` of a sample is the third ray and the last one is the grounded field.
The fields of different lenses are independent, the crossings of the third ray are the path maps of these fields, and
all crossings together determine the third ray (`det`). `fibre_law`: given the third ray, the fields of finitely many
lenses are independent, and the law in each lens is the kernel `Q` at the crossing of the third ray.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N29_9Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_7Fin IGBlueprint.Lib.N29_8Geo IGBlueprint.Lib.N28_4Fin
open IGBlueprint.Lib.N22_1Fin (rayCode rayDecode RayPath)

theorem rayDecode_inj {s s' : RayPath} (h : rayDecode s = rayDecode s') : s = s' := by
  have h1 := congrArg PlaneRay.U h
  have h2 := congrArg PlaneRay.X h
  have h3 := congrArg PlaneRay.η h
  exact Prod.ext (ContinuousMap.coe_injective h1) (Prod.ext (ContinuousMap.coe_injective h2)
    (ContinuousMap.coe_injective h3))

/-- The data in the fibre over the first ray `a`: the law `ρ` of the third ray and of the grounded field. -/
structure Fibre (p : Seed) (θ φ : ℝ) (a : PlaneRay) (ρ : Measure (RayPath × PlaneField)) : Prop where
  clean : Clean a
  pair : ∀ᵐ y ∂ρ, Pair p θ φ a (rayDecode y.1)
  form : ∀ᵐ y ∂ρ, ∃ E i, Nice E ∧ Fine E ∧ rayDecode y.1 = E.addIndex i
  field : LensFields p θ φ a.sequence (ρ.map Prod.snd)
  graph : ∀ᵐ y ∂ρ, ∀ l : Lens, l.based p θ a.sequence → l.scaled →
    l.transit p φ (rayDecode y.1).sequence = path₃ p ((φ - θ) * p.σ) (l.field p φ y.2)

variable {p : Seed} {θ φ : ℝ} {a : PlaneRay} {ρ : Measure (RayPath × PlaneField)}

/-- The domains of the based and scaled lenses. -/
def Doms (p : Seed) (θ : ℝ) (a : PlaneRay) := {D : Window // ∃ l : Lens, l.based p θ a.sequence ∧ l.scaled ∧ l.dom = D}

theorem countable_doms (h : Clean a) : Countable (Doms p θ a) := by
  have h1 : ∀ D : Doms p θ a, ∃ l : Lens, l.based p θ a.sequence ∧ l.scaled ∧ l.dom = D.1 := fun D => D.2
  choose m hm hs hd using h1
  refine Pairwise.countable_of_isOpen_disjoint (s := fun D : Doms p θ a => (m D).physical) (fun D D' hne => ?_)
    (fun D => physical_open _) fun D => ?_
  · refine h.disj (hm D).1 (hm D').1 fun he => hne (Subtype.ext ?_)
    rw [← hd D, ← hd D', he]
  · obtain ⟨z, hzS, hz⟩ := h.comp (hm D).1
    rw [hz]
    exact ⟨z, mem_connectedComponentIn hzS⟩

/-- **The conditional law in a fibre.** -/
theorem fibre_law [IsProbabilityMeasure ρ] (F : Fibre p θ φ a ρ) {κ₂ : Measure RayPath} [IsProbabilityMeasure κ₂]
    {K : Kernel RayPath PlaneField} [IsMarkovKernel K] (hρ : ρ = κ₂ ⊗ₘ K) (hp : p.good)
    {Q : Kernel Curve HField} [IsMarkovKernel Q]
    (hQ : (coneHeights p ((φ - θ) * p.σ)).law.map (fun g => (path₃ p ((φ - θ) * p.σ) g, g)) =
        (coneHeights p ((φ - θ) * p.σ)).law.map (path₃ p ((φ - θ) * p.σ)) ⊗ₘ Q)
    {N : ℕ} (l : Fin N → Lens) (hl : ∀ i, (l i).based p θ a.sequence ∧ (l i).scaled)
    (hinj : Function.Injective (Lens.dom ∘ l)) :
    ∀ᵐ b ∂κ₂, (K b).map (fun f i => (l i).field p φ f) =
      Measure.pi fun i => Q ((l i).transit p φ (rayDecode b).sequence) := by
  classical
  set d := (φ - θ) * p.σ with hd
  have hc := countable_doms (p := p) (θ := θ) F.clean
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have : StandardBorelSpace PlaneField := LQGMetric.standardBorelSpace_distOn ⊤
  have hH := cone_prob hp d
  -- one lens for every domain, with the given lenses among them
  have h1 : ∀ D : Doms p θ a, ∃ m : Lens, m.based p θ a.sequence ∧ m.scaled ∧ m.dom = D.1 ∧
      ∀ i, (l i).dom = D.1 → m = l i := by
    intro D
    by_cases h : ∃ i, (l i).dom = D.1
    · obtain ⟨i, hi⟩ := h
      exact ⟨l i, (hl i).1, (hl i).2, hi, fun j hj => congrArg l (hinj (hi.trans hj.symm))⟩
    · obtain ⟨m, h2, h3, h4⟩ := D.2
      exact ⟨m, h2, h3, h4, fun i hi => absurd ⟨i, hi⟩ h⟩
  choose m hmb hms hmd hml using h1
  let li : Fin N → Doms p θ a := fun i => ⟨(l i).dom, l i, (hl i).1, (hl i).2, rfl⟩
  have hli : ∀ i, m (li i) = l i := fun i => hml (li i) i rfl
  have hlinj : Function.Injective li := fun i j hij => hinj (congrArg Subtype.val hij)
  have hfm : ∀ {l : Lens}, l.based p θ a.sequence → Measurable (l.field p φ : PlaneField → HField) := fun hl =>
    measurable_field F.clean hl.1 φ
  let X : Doms p θ a → RayPath × PlaneField → HField := fun D y => (m D).field p φ y.2
  have hX : ∀ D, Measurable (X D) := fun D => (hfm (hmb D)).comp measurable_snd
  -- the fields are independent
  have hind : iIndepFun X ρ := by
    have hsp : IsProbabilityMeasure (ρ.map Prod.snd) :=
      (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).2 inferInstance
    have h2 : iIndepFun (fun (D : Doms p θ a) (f : PlaneField) => (m D).field p φ f) (ρ.map Prod.snd) := by
      rw [iIndepFun_iff_finset]
      intro s
      have e := (s.equivFin).symm
      have h' := F.field.2 s.card (fun j => m (e j).1) (fun j => hmb _) fun i j hij => by
        have h1 : (m (e i).1).dom = (m (e j).1).dom := hij
        rw [hmd, hmd] at h1
        exact e.injective (Subtype.ext (Subtype.ext h1))
      exact iIndepFun.of_precomp (g := e) e.surjective h'
    rw [iIndepFun_iff_finset] at h2 ⊢
    intro s
    have h3 := h2 s
    have hm1 : ∀ i : s, Measurable (s.restrict (fun (D : Doms p θ a) (f : PlaneField) => (m D).field p φ f) i) :=
      fun i => hfm (hmb _)
    have hm2 : ∀ i : s, Measurable (s.restrict X i) := fun i => hX _
    rw [iIndepFun_iff_map_fun_eq_pi_map fun i => (hm1 i).aemeasurable] at h3
    rw [iIndepFun_iff_map_fun_eq_pi_map fun i => (hm2 i).aemeasurable]
    rw [Measure.map_map (measurable_pi_iff.2 hm1) measurable_snd] at h3
    refine h3.trans (congrArg Measure.pi (funext fun i => ?_))
    exact Measure.map_map (hm1 i) measurable_snd
  have hlaw : ∀ D, ρ.map (X D) = (coneHeights p d).law := fun D => by
    rw [← (F.field.1 (m D) (hmb D)).2]
    exact (Measure.map_map (hfm (hmb D)) measurable_snd).symm
  -- the third ray is a function of the crossings
  let E : Set (RayPath × PlaneField) := {y | Pair p θ φ a (rayDecode y.1) ∧
    (∃ E i, Nice E ∧ Fine E ∧ rayDecode y.1 = E.addIndex i) ∧
      ∀ D, (m D).transit p φ (rayDecode y.1).sequence = path₃ p d (X D y)}
  have hE : ∀ᵐ y ∂ρ, y ∈ E := by
    filter_upwards [F.pair, F.form, F.graph] with y h2 h3 h4
    exact ⟨h2, h3, fun D => h4 (m D) (hmb D) (hms D)⟩
  have hm3 := measurable_path₃ hp d
  obtain ⟨g, hg, hBg⟩ := N26_1Fin.inj_factor (P := ρ) (N24_2Fin.stdAe_std ρ)
    (F := fun y (D : Doms p θ a) => path₃ p d (X D y)) (measurable_pi_iff.2 fun D => hm3.comp (hX D)).aemeasurable
    (G := fun y : RayPath × PlaneField => y.1) measurable_fst.aemeasurable (c := id) (d := id) measurable_id measurable_id
    (ae_of_all _ fun _ => rfl) (E := E) hE (by
      rintro y ⟨h2, ⟨E, i, h3, h4, h5⟩, h6⟩ y' ⟨h2', ⟨E', i', h3', h4', h5'⟩, h6'⟩ he
      refine rayDecode_inj ?_
      rw [h5, h5']
      rw [h5] at h2 h6
      rw [h5'] at h2' h6'
      refine det h3 h3' h4 h4' h2 h2' fun l' hl' hs' => ?_
      let D : Doms p θ a := ⟨l'.dom, l', hl', hs', rfl⟩
      exact ⟨m D, hmb D, hmd D, by rw [h6, h6']; exact congrFun he D⟩)
  have hKm : Measurable fun (f : PlaneField) (i : Fin N) => (l i).field p φ f := measurable_pi_iff.2 fun i => hfm (hl i).1
  have hKM : IsMarkovKernel (K.map fun f i => (l i).field p φ f) := Kernel.IsMarkovKernel.map K hKm
  have h7 : ρ.map Prod.fst = κ₂ := by rw [hρ]; exact Measure.fst_compProd κ₂ K
  have h8 := cond_pi (P := ρ) hX hind hlaw hm3 hQ hlinj (B := Prod.fst) measurable_fst
    (K := K.map fun f i => (l i).field p φ f) (by
      rw [h7, Measure.compProd_map hKm, ← hρ]
      refine congrArg (fun F => ρ.map F) (funext fun y => Prod.ext rfl (funext fun k => ?_))
      show (m (li k)).field p φ y.2 = (l k).field p φ y.2
      rw [hli]) (t := fun k b => (l k).transit p φ (rayDecode b).sequence) (fun k => by
      filter_upwards [F.graph] with y hy
      show path₃ p d ((m (li k)).field p φ y.2) = _
      rw [hli]
      exact (hy (l k) (hl k).1 (hl k).2).symm) hg hBg
  rw [h7] at h8
  filter_upwards [h8] with b hb
  rw [← hb, Kernel.map_apply _ hKm]

end IGBlueprint.Lib.N29_9Fin
