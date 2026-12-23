import IGBlueprint.Lib.N36_3Defs
import IGBlueprint.Lib.N36_3Order
import IGBlueprint.S35TargetsData

/-!
# Node 36.3: branch domains are remaining components of the filling

If a filling projects to the branch of a probe (the frozen `projectsTo` of 36.2), then every
survivor domain of that branch is a full remaining component of the filling
(`isComp_of_projectsTo`). So `Structure` follows from `TreeStructure`, a statement about the
branching tree alone (`structure_of_tree`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N36_3

open IGBlueprint IGBlueprint.Lib

local notation "I" => unitInterval

theorem isClosed_trace (c : Curve) : IsClosed c.trace :=
  (isCompact_Icc.image_of_continuousOn (N1_2.continuousOn_run c)).isClosed

/-- At an interior point outside the past, the survivor is the component of that point. -/
theorem activeRegion_eq {u : ℂ} {past : Set Sph} (hp : IsClosed past) (hu : u ∈ H)
    (hx : pt u ∉ past) :
    activeRegion half (pt u) past = connectedComponentIn (half \ past) (pt u) := by
  have hO : IsOpen {w : ℂ | w ∈ H ∧ pt w ∉ past} :=
    (isOpen_lt continuous_const Complex.continuous_im).inter
      (hp.isOpen_compl.preimage OnePoint.continuous_coe)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hO u ⟨hu, hx⟩
  set W := pt '' Metric.ball u r with hW
  have hWo : IsOpen W := OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball
  have hWc : IsPreconnected W :=
    (convex_ball u r).isPreconnected.image _ OnePoint.continuous_coe.continuousOn
  have hxW : pt u ∈ W := mem_image_of_mem _ (Metric.mem_ball_self hr)
  have hWsub : W ⊆ half \ past := by
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨mem_image_of_mem _ (hball hw).1, (hball hw).2⟩
  have hWx : W ⊆ connectedComponentIn (half \ past) (pt u) :=
    hWc.subset_connectedComponentIn hxW hWsub
  rw [activeRegion, if_neg hx]
  ext w
  constructor
  · rintro ⟨hw, hcl⟩
    obtain ⟨y, hyW, hyw⟩ := mem_closure_iff.1 hcl W hWo hxW
    rw [connectedComponentIn_eq (hWx hyW), ← connectedComponentIn_eq hyw]
    exact mem_connectedComponentIn hw
  · intro hw
    refine ⟨connectedComponentIn_subset _ _ hw, ?_⟩
    rw [← connectedComponentIn_eq hw]
    exact subset_closure (hWx hxW)

theorem isComp_of_projectsTo (F b : Curve) {u : ℂ} (hu : u ∈ H) (h0 : F.start = pt 0)
    (hp : F.projectsTo half (pt u) b) {t : ℝ} (ht : t ∈ I) (hx : pt u ∉ (b.part 0 t).trace) :
    ∃ σ ∈ unitInterval, IsComp (F.remaining half σ)
      (connectedComponentIn (half \ (b.part 0 t).trace) (pt u)) := by
  have hne : pt u ≠ F.start := by
    rw [h0]
    intro e
    have : u = 0 := OnePoint.coe_injective e
    subst this
    have h1 : (0 : ℝ) < (0 : ℂ).im := hu
    simp at h1
  have h2 := hp.2
  rw [if_neg hne] at h2
  obtain ⟨T, ⟨-, -, hT⟩, -, -, hsur⟩ := h2
  obtain ⟨s, hs, hTs⟩ : t ∈ T '' I := by rw [hT]; exact ht
  set τ := F.firstTime {pt u} with hτ
  have hτI : τ ∈ I := by
    have hbdd : BddBelow (insert (1 : ℝ) {t ∈ I | F.run t ∈ ({pt u} : Set Sph)}) := by
      refine ⟨0, ?_⟩
      rintro x (rfl | hx)
      exacts [zero_le_one, hx.1.1]
    refine ⟨le_csInf (insert_nonempty _ _) ?_, csInf_le hbdd (mem_insert _ _)⟩
    rintro x (rfl | hx)
    exacts [zero_le_one, hx.1.1]
  have e := (hsur s hs).1
  have hpart : (F.through {pt u}).part 0 s = F.part 0 (τ * s) := N1_1.part_part F hτI hs
  have hσ : τ * s ∈ I := unitInterval.mul_mem hτI hs
  unfold Curve.survivor at e
  rw [hpart, hTs, activeRegion_eq (isClosed_trace _) hu hx] at e
  have hmem : pt u ∈ half \ (b.part 0 t).trace := ⟨mem_image_of_mem _ hu, hx⟩
  have hxF : pt u ∉ (F.part 0 (τ * s)).trace := by
    intro hin
    have h1 := mem_connectedComponentIn hmem
    rw [← e, activeRegion, if_pos hin] at h1
    exact h1
  rw [activeRegion_eq (isClosed_trace _) hu hxF] at e
  exact ⟨τ * s, hσ, pt u, ⟨mem_image_of_mem _ hu, hxF⟩, e.symm⟩

variable (K : ℝ) (w : Word) (i : ℕ) (z : SeedList) (h : HField)

/-- A survivor domain of one of the probe branches. -/
def IsBranchDom (V : Set Sph) : Prop :=
  ∃ q, ∃ t ∈ unitInterval, pt (z q) ∉ ((interiorTarget K w (z q) h).part 0 t).trace ∧
    V = connectedComponentIn (half \ ((interiorTarget K w (z q) h).part 0 t).trace) (pt (z q))

/-- `Structure` with branch domains in place of the components of a filling. -/
def TreeStructure : Prop :=
  ∃ (dom : Curve → Set Sph) (birth stop : Curve → ℕ → ℝ≥0) (far : Curve → ℕ → Set Sph),
    (∀ l ∈ loopsAt K w i z h, IsBranchDom K w z h (dom l) ∧ l.trace ⊆ closure (dom l)) ∧
    (∀ l ∈ loopsAt K w i z h, ∀ q, pt (z q) ∈ dom l →
      excur (radialTarget K w (z q) h) i (birth l q) (stop l q) ∧
      (far l q = ∅ ∨ IsBranchDom K w z h (far l q)) ∧
      Metric.diam (toDisk '' l.trace) ≤
        Metric.diam (diskPath K w z h q '' Icc (birth l q) (stop l q)) +
          Metric.diam (toDisk '' far l q)) ∧
    ∀ l ∈ loopsAt K w i z h, ∀ l' ∈ loopsAt K w i z h, l ≠ l' →
      ∀ q, pt (z q) ∈ dom l → pt (z q) ∈ dom l' →
        birth l q ≠ birth l' q ∧ Disjoint (far l q) (far l' q)

theorem structure_of_tree (hz : inHalf z) (F : Curve) (h0 : F.start = pt 0)
    (hp : ∀ q, F.projectsTo half (pt (z q)) (interiorTarget K w (z q) h))
    (hs : TreeStructure K w i z h) : Structure K w i z h F := by
  obtain ⟨dom, birth, stop, far, h1, h2, h3⟩ := hs
  have key : ∀ V, IsBranchDom K w z h V →
      ∃ σ ∈ unitInterval, IsComp (F.remaining half σ) V := by
    rintro V ⟨q, t, ht, hx, rfl⟩
    exact isComp_of_projectsTo F _ (hz.1.1 (mem_range_self q)) h0 (hp q) ht hx
  refine ⟨dom, birth, stop, far, fun l hl => ⟨key _ (h1 l hl).1, (h1 l hl).2⟩, ?_, h3⟩
  intro l hl q hq
  obtain ⟨a, b, c⟩ := h2 l hl q hq
  exact ⟨a, b.imp_right (key _), c⟩

end IGBlueprint.Lib.N36_3
