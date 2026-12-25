import MoT.S15B52A
import MoT.S16C7

/-!
# 15.B52, part C: the maps of the components of one bead have a common extension

`Bead` collects what is known of one ambient bead: the chart `F q` of each component of the half-plane off the chord `c`, the extended map
`g q` of the competitor, the time `u q` on the inner bank, and the path `Q` of the competitor in the time of `c`.
`Bead.extension`: the maps `g q ∘ (F q)⁻¹` have a common continuous extension `Φ` to the closed half-plane, with `Φ ∘ c = Q`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology IGBlueprint
open scoped Classical

namespace MoT.S15B52

/-- One ambient bead with a competitor. `σ q` is the side of the outer bank of the component `q`. -/
structure Bead {ι : Type} (J : Set ι) (c : Curve) (Q : ℝ → Sph) (σ : ι → Side) (F g : ι → SphereMap) (U V : ι → Region)
    (u : ι → ℝ → ℝ) (a b : ι → ℝ) : Prop where
  simple : c.Simple
  pole_mem : pole ∈ c.trace
  /-- every boundary point is a limit of boundary points off the chord -/
  free : ∀ z ∈ frontier half, z ∈ closure (frontier half \ c.trace)
  comp : ∀ q ∈ J, IsComp (half \ c.trace) (U q)
  all : ∀ W, IsComp (half \ c.trace) W → ∃ q ∈ J, U q = W
  once : ∀ q ∈ J, ∀ q' ∈ J, U q = U q' → q = q'
  chart : ∀ q ∈ J, Extended (F q) half (U q)
  time : ∀ q ∈ J, 0 ≤ a q ∧ a q < b q ∧ b q ≤ 1 ∧ StrictMonoOn (u q) (Ioi 0) ∧ u q '' Ioi 0 = Ioo (a q) (b q)
  inner : ∀ q ∈ J, ∀ x > 0, F q (realPt ((σ q).opp.sign * x)) = c.run (u q x)
  outer : ∀ q ∈ J, ∀ x > 0, F q (realPt ((σ q).sign * x)) ∈ frontier half \ c.trace
  outer_inj : ∀ q ∈ J, ∀ x > 0, ∀ y > 0, F q (realPt ((σ q).sign * x)) = F q (realPt ((σ q).sign * y)) → x = y
  path : ContinuousOn Q unitInterval
  path_in : MapsTo Q unitInterval (closure half)
  target : ∀ q ∈ J, Extended (g q) half (V q)
  target_in : ∀ q ∈ J, V q ⊆ half
  target_once : ∀ q ∈ J, ∀ q' ∈ J, ∀ z ∈ V q, z ∈ V q' → q = q'
  target_inner : ∀ q ∈ J, ∀ x > 0, g q (realPt ((σ q).opp.sign * x)) = Q (u q x)
  target_outer : ∀ q ∈ J, ∀ x > 0, g q (realPt ((σ q).sign * x)) ∈ frontier half
  target_small : ∀ ε > 0, {q | q ∈ J ∧ ε < sDiam (g q '' half)}.Finite

namespace Bead

variable {ι : Type} {J : Set ι} {c : Curve} {Q : ℝ → Sph} {σ : ι → Side} {F g : ι → SphereMap} {U V : ι → Region}
  {u : ι → ℝ → ℝ} {a b : ι → ℝ}

theorem img (h : Bead J c Q σ F g U V u a b) {q : ι} (hq : q ∈ J) : F q '' half = U q := (h.chart q hq).1.2.2.1.image_eq

theorem inside (h : Bead J c Q σ F g U V u a b) {q : ι} (hq : q ∈ J) {w : Sph} (hw : w ∈ half) : F q w ∈ half \ c.trace :=
  S16C7.comp_sub (h.comp q hq) ((h.chart q hq).1.2.2.1.mapsTo hw)

/-- The marks. -/
theorem marks (h : Bead J c Q σ F g U V u a b) {q : ι} (hq : q ∈ J) :
    (F q (pt 0) = c.run (a q) ∧ F q pole = c.run (b q)) ∧ g q (pt 0) = Q (a q) ∧ g q pole = Q (b q) := by
  obtain ⟨h0, hab, h1, hm, hi⟩ := h.time q hq
  exact ⟨S16C5.marks (h.chart q hq).2 (Lib.N1_2.continuousOn_run c) hm hi h0 hab h1 (h.inner q hq),
    S16C5.marks (h.target q hq).2 h.path hm hi h0 hab h1 (h.target_inner q hq)⟩

/-- A point of the closed half-plane is inside, on the outer bank, or its image is on the chord, at a time at which both maps are read. -/
theorem cases (h : Bead J c Q σ F g U V u a b) {q : ι} (hq : q ∈ J) {w : Sph} (hw : w ∈ closure half) :
    w ∈ half ∨ (∃ x > 0, w = realPt ((σ q).sign * x)) ∨ ∃ t ∈ unitInterval, F q w = c.run t ∧ g q w = Q t := by
  by_cases hwh : w ∈ half
  · exact .inl hwh
  obtain ⟨h0, hab, h1, hm, hi⟩ := h.time q hq
  obtain ⟨⟨m1, m2⟩, m3, m4⟩ := h.marks hq
  rcases Lib.N11_4F.boundary_cases hw hwh with rfl | rfl | ⟨s, y, hy, rfl⟩
  · exact .inr (.inr ⟨_, ⟨h0, hab.le.trans h1⟩, m1, m3⟩)
  · exact .inr (.inr ⟨_, ⟨h0.trans hab.le, h1⟩, m2, m4⟩)
  · have hy' : 0 < s.sign * y := hy
    have e : y = s.sign * (s.sign * y) := by cases s <;> simp [Side.sign]
    by_cases hs : s = σ q
    · subst hs; exact .inr (.inl ⟨_, hy', congrArg realPt e⟩)
    · obtain rfl : s = (σ q).opp := by revert hs; cases s <;> cases σ q <;> simp [Side.opp]
      have ht : u q ((σ q).opp.sign * y) ∈ Ioo (a q) (b q) := hi ▸ mem_image_of_mem _ hy'
      refine .inr (.inr ⟨_, ⟨h0.trans ht.1.le, ht.2.le.trans h1⟩, ?_, ?_⟩)
      · rw [← h.inner q hq _ hy', ← e]
      · rw [← h.target_inner q hq _ hy', ← e]

/-- Off the chord every point of the closed half-plane is read in a chart. -/
theorem cover (h : Bead J c Q σ F g U V u a b) {z : Sph} (hz : z ∈ closure half) (hzT : z ∉ c.trace) :
    ∃ q ∈ J, z ∈ F q '' closure half := by
  obtain ⟨W, hW, hzW, -⟩ := near_line (Lib.N9_8.isClosed_trace c) h.pole_mem hz hzT
  obtain ⟨q, hq, rfl⟩ := h.all W hW
  exact ⟨q, hq, by rwa [S05M7.image_closure_eq (h.chart q hq)]⟩

/-- Off the chord a point is read once. -/
theorem unique (h : Bead J c Q σ F g U V u a b) {q q' : ι} (hq : q ∈ J) (hq' : q' ∈ J) {w w' : Sph} (hw : w ∈ closure half)
    (hw' : w' ∈ closure half) (e : F q w = F q' w') (hT : F q w ∉ c.trace) : q = q' ∧ w = w' := by
  have hcl : ∀ {q}, q ∈ J → ∀ {w}, w ∈ closure half → F q w ∈ closure half := fun {q} hq {w} hw =>
    closure_mono ((S16C7.comp_sub (h.comp q hq)).trans sdiff_subset)
      (S05M7.image_closure_eq (h.chart q hq) ▸ mem_image_of_mem (F q) hw)
  obtain ⟨W, hW, -, hn⟩ := near_line (Lib.N9_8.isClosed_trace c) h.pole_mem (hcl hq hw) hT
  have key : ∀ {q}, q ∈ J → ∀ {w}, w ∈ closure half → (∀ᶠ y in 𝓝 (F q w), y ∈ half → y ∈ W) → U q = W := fun {q} hq {w} hw hn => by
    have : (𝓝[half] w).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hw
    have h1 : Tendsto (F q) (𝓝[half] w) (𝓝 (F q w)) := ((h.chart q hq).2 w hw).mono_left (nhdsWithin_mono _ subset_closure)
    obtain ⟨y, hy, hyh⟩ := ((h1.eventually hn).and self_mem_nhdsWithin).exists
    exact S16C7.comp_eq (h.comp q hq) hW ((h.chart q hq).1.2.2.1.mapsTo hyh) (hy (h.inside hq hyh).1)
  obtain rfl : q = q' := h.once q hq q' hq' ((key hq hw hn).trans (key hq' hw' (e ▸ hn)).symm)
  refine ⟨rfl, ?_⟩
  rcases h.cases hq hw with h1 | ⟨x, hx, rfl⟩ | ⟨t, ht, h1, -⟩
  · rcases h.cases hq hw' with h2 | ⟨y, hy, rfl⟩ | ⟨t, ht, h2, -⟩
    · exact (h.chart q hq).1.2.2.1.injOn h1 h2 e
    · exact absurd (h.outer q hq y hy).1 (half_front (e ▸ (h.inside hq h1).1))
    · exact absurd ⟨t, ht, (e.trans h2).symm⟩ hT
  · rcases h.cases hq hw' with h2 | ⟨y, hy, rfl⟩ | ⟨t, ht, h2, -⟩
    · exact absurd (h.outer q hq x hx).1 (half_front (e ▸ (h.inside hq h2).1))
    · rw [h.outer_inj q hq x hx y hy e]
    · exact absurd ⟨t, ht, (e.trans h2).symm⟩ hT
  · exact absurd ⟨t, ht, h1.symm⟩ hT

/-- **The common extension.** -/
theorem extension (h : Bead J c Q σ F g U V u a b) :
    ∃ Φ : SphereMap, ContinuousOn Φ (closure half) ∧ MapsTo Φ (closure half) (closure half) ∧
      MapsTo Φ (frontier half) (frontier half) ∧ MapsTo Φ (half \ c.trace) half ∧ InjOn Φ (half \ c.trace) ∧
      (∀ z, pt z ∈ half \ c.trace → DifferentiableAt ℂ (localCoord Φ) z) ∧
      (∀ t ∈ unitInterval, Φ (c.run t) = Q t) ∧ ∀ q ∈ J, EqOn (Φ ∘ F q) (g q) half := by
  let Φ : SphereMap := fun z =>
    if h : ∃ t ∈ unitInterval, c.run t = z then Q h.choose
    else if h : ∃ x : ι × Sph, x.1 ∈ J ∧ x.2 ∈ closure half ∧ F x.1 x.2 = z then g h.choose.1 h.choose.2 else z
  have h1 : ∀ t ∈ unitInterval, Φ (c.run t) = Q t := fun t ht => by
    have h' : ∃ t' ∈ unitInterval, c.run t' = c.run t := ⟨t, ht, rfl⟩
    simp only [Φ, dite_eq_left h']
    rw [h.simple h'.choose_spec.1 ht h'.choose_spec.2]
  have h2 : ∀ q ∈ J, ∀ w ∈ closure half, Φ (F q w) = g q w := fun q hq w hw => by
    by_cases hT : F q w ∈ c.trace
    · rcases h.cases hq hw with h3 | ⟨x, hx, rfl⟩ | ⟨t, ht, h3, h4⟩
      · exact absurd hT (h.inside hq h3).2
      · exact absurd hT (h.outer q hq x hx).2
      · rw [h3, h1 t ht, h4]
    · have h3 : ¬ ∃ t ∈ unitInterval, c.run t = F q w := hT
      have h4 : ∃ x : ι × Sph, x.1 ∈ J ∧ x.2 ∈ closure half ∧ F x.1 x.2 = F q w := ⟨(q, w), hq, hw, rfl⟩
      simp only [Φ, dite_eq_right h3, dite_eq_left h4]
      obtain ⟨e1, e2, e3⟩ := h4.choose_spec
      obtain ⟨i1, i2⟩ := h.unique hq e1 hw e2 e3.symm hT
      rw [← i1, ← i2]
  have hcont : ContinuousOn Φ (closure half) := by
    refine glue_on (c := c.run) (p := Q) (I := J) (F := F) (G := g) (Lib.N1_2.continuousOn_run c) h.path (fun q hq => (h.chart q hq).2)
      (fun q hq => (h.target q hq).2) (fun z hz => ?_) (fun q hq => ?_) (fun ε hε => ?_) h.target_small h1 h2
    · by_cases hT : z ∈ c.trace
      · exact .inl hT
      · exact .inr (h.cover hz hT)
    · obtain ⟨h0, hab, h1', -⟩ := h.time q hq
      exact ⟨_, ⟨h0, hab.le.trans h1'⟩, (h.marks hq).1.1.symm⟩
    · refine Set.Finite.of_injOn (f := U) ?_ (fun q hq q' hq' e => h.once q hq.1 q' hq'.1 e)
        (small_comps (P := c.trace) (isCompact_Icc.image_of_continuousOn (Lib.N1_2.continuousOn_run c))
          (path_conn isCompact_Icc conn_unit (Lib.N1_2.continuousOn_run c)) hε)
      exact fun q hq => ⟨h.comp q hq.1, h.img hq.1 ▸ hq.2⟩
  have hin : ∀ z ∈ half \ c.trace, ∃ q ∈ J, ∃ w ∈ half, F q w = z ∧ Φ z = g q w ∧ Φ z ∈ V q := fun z hz => by
    obtain ⟨q, hq, e⟩ := h.all _ ⟨z, hz, rfl⟩
    obtain ⟨w, hw, rfl⟩ := (h.chart q hq).1.2.2.1.surjOn (show z ∈ U q from e ▸ mem_connectedComponentIn hz)
    have h3 := h2 q hq w (subset_closure hw)
    exact ⟨q, hq, w, hw, rfl, h3, h3 ▸ (h.target q hq).1.2.2.1.mapsTo hw⟩
  have hfree : MapsTo Φ (frontier half \ c.trace) (frontier half) := fun z hz => by
    obtain ⟨q, hq, w, hw, rfl⟩ := h.cover (frontier_subset_closure hz.1) hz.2
    rw [h2 q hq w hw]
    rcases h.cases hq hw with h3 | ⟨x, hx, rfl⟩ | ⟨t, ht, h3, -⟩
    · exact absurd hz.1 (half_front (h.inside hq h3).1)
    · exact h.target_outer q hq x hx
    · exact absurd ⟨t, ht, h3.symm⟩ hz.2
  have hmaps : MapsTo Φ (half \ c.trace) half := fun z hz => by
    obtain ⟨q, hq, -, -, -, -, h3⟩ := hin z hz
    exact h.target_in q hq h3
  refine ⟨Φ, hcont, fun z hz => ?_, fun z hz => ?_, hmaps, fun z hz z' hz' e => ?_, fun z hz => ?_, h1,
    fun q hq w hw => h2 q hq w (subset_closure hw)⟩
  · by_cases hT : z ∈ c.trace
    · obtain ⟨t, ht, rfl⟩ := hT
      rw [h1 t ht]; exact h.path_in ht
    · by_cases hzh : z ∈ half
      · exact subset_closure (hmaps ⟨hzh, hT⟩)
      · exact frontier_subset_closure (hfree ⟨by rw [isOpen_half.frontier_eq]; exact ⟨hz, hzh⟩, hT⟩)
  · have h3 : (𝓝[frontier half \ c.trace] z).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (h.free z hz)
    exact isClosed_frontier.mem_of_tendsto
      ((hcont z (frontier_subset_closure hz)).mono_left (nhdsWithin_mono _ (sdiff_subset.trans frontier_subset_closure)))
      (eventually_nhdsWithin_of_forall hfree)
  · obtain ⟨q, hq, w, hw, rfl, e1, e2⟩ := hin z hz
    obtain ⟨q', hq', w', hw', rfl, e1', e2'⟩ := hin z' hz'
    obtain rfl := h.target_once q hq q' hq' _ e2 (e ▸ e2')
    rw [(h.target q hq).1.2.2.1.injOn hw hw' (e1.symm.trans (e.trans e1'))]
  · obtain ⟨q, hq, w, hw, e, -, -⟩ := hin _ hz
    have hp : ∀ {W : Region}, W ⊆ half → pole ∉ W := fun hW h => Lib.N1_1.pole_not_mem_half (hW h)
    exact S16C7.quotient_holo (h.chart q hq).1 (hp ((S16C7.comp_sub (h.comp q hq)).trans sdiff_subset)) (h.target q hq).1
      (hp (h.target_in q hq)) (Φ := Φ) (fun w hw => h2 q hq w (subset_closure hw)) (e ▸ (h.chart q hq).1.2.2.1.mapsTo hw)

end Bead

end MoT.S15B52
