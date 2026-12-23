import IGBlueprint.Lib.N40_4FinKrn
import IGBlueprint.Lib.N40_4FinGfl
import IGBlueprint.Lib.N40_4FinBlk

/-!
# Node 40.4: the fields in the gaps between two rays

`gap_fields`: if the fields of the lenses of the lower ray are independent with the kernel `Q` at the crossings of the upper
ray, then the fields of the gaps are independent with the law `gapHeights`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N40_4Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_7Fin IGBlueprint.Lib.N29_8Geo IGBlueprint.Lib.N29_9Fin IGBlueprint.Lib.N48_1Fin
open IGBlueprint.Lib.N29_5Fin hiding exists_incident cell_of_incident
open IGBlueprint.Lib.N22_1Fin (rayDecode RayPath)

variable {p : Seed} {a c : PlaneRay}

/-- The statement on the fields of the gaps for one law. -/
def GapLaw (p : Seed) (d : Walls) (J : Measure PlaneField) : Prop :=
  AcrossLenses J (fun l => l.occupied p d) (fun l => l.field p 0) ∧
    ∀ l : Lens, l.occupied p d → HasLawOn J (l.field p 0) (gapHeights p.q).law

/-- One gap in one lens. -/
structure InLens (p : Seed) (a c : PlaneRay) (m l : Lens) (v : Pocket) : Prop where
  based : l.based p (π / 2) a.sequence
  scaled : l.scaled
  of : v.ofChord (l.transit p (3 * π / 2) c.sequence)
  side : v.side = .right
  image : l.liftMap '' points v.dom = points m.dom
  field : ∀ f : PlaneField, m.field p 0 f = shift (v.inPocket p.q (l.field p (3 * π / 2) f)) (-(3 * π / 2 * p.σ))

/-- A choice of a lens for a domain. -/
def rep (p : Seed) (a : PlaneRay) (D : Window) : Lens :=
  Classical.epsilon fun l => l.based p (π / 2) a.sequence ∧ l.scaled ∧ l.dom = D

theorem exists_inLens (hc : Clean a) (hP : Pair p (π / 2) (3 * π / 2) a c) {m : Lens} (hm : m.occupied p (a.sequence, c.sequence)) :
    ∃ (D : Window) (v : Pocket), (rep p a D).dom = D ∧ InLens p a c m (rep p a D) v := by
  have ea := sheet_zero hP.old p (π / 2)
  have ec := sheet_zero hP.new p (3 * π / 2)
  obtain ⟨z, hz, hz'⟩ := hm.1.2.1
  have hzm : z ∈ points m.dom := by rw [hz']; exact mem_connectedComponentIn hz
  have hg : z ∈ Gap a.tipLog c.tipLog := by
    have : z ∈ Gap (sheets p (π / 2) a.sequence 0).pos (sheets p (3 * π / 2) c.sequence 0).pos := hz
    rwa [ea, ec] at this
  obtain ⟨l, h1, h2, h3⟩ := exists_lens_at hP (z := z) ⟨hg.1, hP.below.2.1 hg.2⟩
  have hr : (rep p a l.dom).based p (π / 2) a.sequence ∧ (rep p a l.dom).scaled ∧ (rep p a l.dom).dom = l.dom :=
    Classical.epsilon_spec (p := fun l' : Lens => l'.based p (π / 2) a.sequence ∧ l'.scaled ∧ l'.dom = l.dom) ⟨l, h1, h2, rfl⟩
  obtain ⟨v, v1, v2, v3, v4⟩ := gap_chart hP hr.1.1 hm.1 ⟨z, hzm, by rw [hr.2.2]; exact h3⟩
  exact ⟨l.dom, v, hr.2.2, hr.1, hr.2.1, v1, v2, v3, gap_field hc hP hr.1 hm.1 hm.2.1 v1 v2 v4 _⟩

/-- Two gaps with one lens and one pocket domain are equal. -/
theorem InLens.dom_eq {m m' l : Lens} {v v' : Pocket} (h : InLens p a c m l v) (h' : InLens p a c m' l v') (he : v.dom = v'.dom) :
    m.dom = m'.dom := by
  have : points m.dom = points m'.dom := by rw [← h.image, ← h'.image, he]
  exact TopologicalSpace.Opens.ext this

theorem measurable_inPocket {k : ℝ} {C : Curve} {v : Pocket} (hv : v.ofChord C) : Measurable (v.inPocket k) := by
  rw [N5_3Fin.inPocket_transport hv]
  exact InteractingSLE.Chart.measurable_chartTransport _ 1 0 (-chi k)

/-- **The fields in the gaps between the two rays.** -/
theorem gap_fields (hp : p.good) (hk : p.q < 4) (h0 : 0 < π * p.σ) (h1 : π * p.σ < p.r) (hc : Clean a)
    {z : RayPath × RayPath} (hz : rayDecode z.2 = c)
    (hP : Pair p (π / 2) (3 * π / 2) a c) {Kf : Kernel (RayPath × RayPath) PlaneField} [IsMarkovKernel Kf] {Q : Kernel Curve HField}
    [IsMarkovKernel Q] {S : Set Curve} (hS : ∀ C ∈ S, PocketFields p.q (coneWord p (π * p.σ)) C (Q C))
    (hT : ∀ (N : ℕ) (l : Fin N → Lens), (∀ i, (l i).based p (π / 2) a.sequence ∧ (l i).scaled) →
      Function.Injective (Lens.dom ∘ l) → Tuples p (3 * π / 2) Kf Q S z l) :
    GapLaw p (a.sequence, c.sequence) (Kf z) := by
  classical
  have hJ : IsProbabilityMeasure (Kf z) := inferInstance
  have hfm : ∀ {l : Lens}, l.based p (π / 2) a.sequence → Measurable (l.field p (3 * π / 2) : PlaneField → HField) :=
    fun hl => measurable_field hc hl.1 _
  -- the law in one lens
  have hone : ∀ {l : Lens}, l.based p (π / 2) a.sequence → l.scaled →
      (Kf z).map (l.field p (3 * π / 2)) = Q (l.transit p (3 * π / 2) c.sequence) ∧ l.transit p (3 * π / 2) c.sequence ∈ S := by
    intro l hl hs
    obtain ⟨e1, e2⟩ := hT 1 (fun _ => l) (fun _ => ⟨hl, hs⟩) (Function.injective_of_subsingleton _)
    rw [hz] at e1 e2
    refine ⟨?_, e2 0⟩
    have h2 := congrArg (fun ν : Measure (Fin 1 → HField) => ν.map (fun f => f 0)) e1
    simp only at h2
    rw [Measure.map_map (measurable_pi_apply 0) (measurable_pi_iff.2 fun _ => hfm hl)] at h2
    exact h2.trans (measurePreserving_eval (fun _ : Fin 1 => Q (l.transit p (3 * π / 2) c.sequence)) 0).map_eq
  constructor
  · intro n m hm hinj
    choose D v hD hv using fun i => exists_inLens hc hP (hm i)
    -- the lenses which occur
    set T : Finset Window := Finset.univ.image D with hTd
    let E : Fin T.card ≃ T := T.equivFin.symm
    let L : Fin T.card → Lens := fun i => rep p a (E i).1
    let s : Fin n → Fin T.card := fun k => E.symm ⟨D k, Finset.mem_image_of_mem _ (Finset.mem_univ k)⟩
    have hLs : ∀ k, L (s k) = rep p a (D k) := fun k => by simp [L, s]
    have hLD : ∀ i, (L i).dom = (E i).1 ∧ (L i).based p (π / 2) a.sequence ∧ (L i).scaled := fun i => by
      obtain ⟨k, -, hk⟩ := Finset.mem_image.1 (E i).2
      show (rep p a (E i).1).dom = _ ∧ (rep p a (E i).1).based _ _ _ ∧ (rep p a (E i).1).scaled
      rw [← hk]; exact ⟨hD k, (hv k).based, (hv k).scaled⟩
    have hLi : Function.Injective (Lens.dom ∘ L) := fun i i' h => by
      have h : (L i).dom = (L i').dom := h
      rw [(hLD i).1, (hLD i').1] at h
      exact E.injective (Subtype.ext h)
    have hXm : ∀ i, Measurable ((L i).field p (3 * π / 2) : PlaneField → HField) := fun i => hfm (hLD i).2.1
    have hI : iIndepFun (fun i => ((L i).field p (3 * π / 2) : PlaneField → HField)) (Kf z) := by
      rw [iIndepFun_iff_map_fun_eq_pi_map fun i => (hXm i).aemeasurable]
      have e1 := (hT _ L (fun i => (hLD i).2) hLi).1
      rw [hz] at e1
      refine e1.trans ?_
      congr 1
      funext i
      exact (hone (hLD i).2.1 (hLD i).2.2).1.symm
    let g : Fin n → HField → HField := fun k f => shift ((v k).inPocket p.q f) (-(3 * π / 2 * p.σ))
    have hg : ∀ k, Measurable (g k) := fun k => (N5_3Fin.measurable_shift _).comp (measurable_inPocket (hv k).of)
    have hblk := indep_blocks (J := Kf z) hXm hI hg s fun i => by
      rw [(hone (hLD i).2.1 (hLD i).2.2).1]
      have h2 := (hS _ (hone (hLD i).2.1 (hLD i).2.2).2).2
      let e : Fin (Fintype.card {k // s k = i}) ≃ {k // s k = i} := (Fintype.equivFin _).symm
      have hvi : ∀ k : {k // s k = i}, InLens p a c (m k.1) (L i) (v k.1) := fun k => by
        have := hv k.1
        rwa [← hLs, k.2] at this
      have h3 := h2 _ (fun j => v (e j).1) (fun j => ⟨(hvi (e j)).of, .inr (.inl (cone_legal hp h0 h1))⟩) fun j j' h => by
        have h4 := (hvi (e j)).dom_eq (hvi (e j')) h
        exact e.injective (Subtype.ext (hinj h4))
      have h5 := h3.precomp e.symm.injective
      have h6 := h5.comp (fun _ f => shift f (-(3 * π / 2 * p.σ))) fun _ => N5_3Fin.measurable_shift _
      convert h6 using 2 with k
      funext f
      simp [g]
    convert hblk using 2 with k
    funext f
    show (m k).field p 0 f = shift ((v k).inPocket p.q ((L (s k)).field p (3 * π / 2) f)) _
    rw [hLs]; exact (hv k).field f
  · intro m hm
    obtain ⟨D, v, -, hv⟩ := exists_inLens hc hP hm
    obtain ⟨e1, e2⟩ := hone hv.based hv.scaled
    have hQ : IsProbabilityMeasure (Q ((rep p a D).transit p (3 * π / 2) c.sequence)) := inferInstance
    obtain ⟨h2, h3⟩ := pocket_gap_law hp hk h0 h1 (hS _ e2) (crossing_good hP hv.based.1) hv.of hv.side
    have hm2 : Measurable fun f : HField => shift (v.inPocket p.q f) (-(3 * π / 2 * p.σ)) :=
      (N5_3Fin.measurable_shift _).comp (measurable_inPocket hv.of)
    have he : (m.field p 0 : PlaneField → HField) = (fun f => shift (v.inPocket p.q f) (-(3 * π / 2 * p.σ))) ∘
        (rep p a D).field p (3 * π / 2) := funext hv.field
    refine ⟨he ▸ (hm2.comp (hfm hv.based)).aemeasurable, ?_⟩
    rw [he, ← Measure.map_map hm2 (hfm hv.based), e1]
    exact h3

end IGBlueprint.Lib.N40_4Fin
