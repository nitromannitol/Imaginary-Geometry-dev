import IGBlueprint.Lib.N11_4TgbLan
import IGBlueprint.Lib.N11_4SqoGat
import IGBlueprint.Lib.N10_7FinWts

/-! # Node 11.4, `TrimLaneStep`: one chord between its two flanks, plane part

`Strip a e₀ g V₀ V₁ Sl A₀ A₁ P s α β r`: a chord `a` which is launched on the slit `Sl` and goes to `g`; its region is cut out by the wall, by a set `A₀` near the first end
(it contains the slit), by the flanks `P t` between the times `s t` and `r t`, and by sets `A₁ t` near the other end. `V₀`, `V₁` are the two windows. `low₀ = A₀` with the flanks up
to `α`, `top₁ t = A₁ t` with the flank from `β` on, `mid t` = the flank between, with the clock `[0, 1]`.

`Strip.strands`, `Strip.chord`: these are the strands and the chord of a lane. The one topological point is that the two sides do not meet before `g` (`Strip.apart`): otherwise they
would link the launch point with `g` in the boundary of the region. -/

set_option autoImplicit false
open Set Filter Topology

noncomputable section

namespace IGBlueprint.Lib.N11_4Tgm
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Tgb
open IGBlueprint.R11w.Rrd (below below_conn below_half compl_below)

/-- What is taken as `K₀`. -/
def low₀ (A₀ : Set Sph) (P : Side → ℝ → Sph) (s α : Side → ℝ) : Set Sph :=
  A₀ ∪ (⋃ t, P t '' Icc (s t) (α t)) ∪ halfᶜ ∩ ⋃ t, P t '' Icc 0 (α t)

/-- What is taken as `K₁`. -/
def top₁ (A₁ : Side → Set Sph) (P : Side → ℝ → Sph) (β r : Side → ℝ) (t : Side) : Set Sph := A₁ t ∪ P t '' Icc (β t) (r t)

/-- The strands. -/
def mid (P : Side → ℝ → Sph) (α β : Side → ℝ) (t : Side) (v : ℝ) : Sph := P t (α t + v * (β t - α t))

/-- A chord between its two flanks. -/
structure Strip (a : ChordData) (e₀ : End) (g : Sph) (V₀ V₁ Sl A₀ : Set Sph) (A₁ : Side → Set Sph) (P : Side → ℝ → Sph) (s α β r : Side → ℝ) : Prop where
  cont : ∀ t, ContinuousOn (P t) (Icc 0 1)
  inj : ∀ t, InjOn (P t) (Icc 0 1)
  half : ∀ t, MapsTo (P t) (Icc 0 1) (closure half)
  s0 : ∀ t, 0 ≤ s t
  sα : ∀ t, s t < α t
  αβ : ∀ t, α t < β t
  βr : ∀ t, β t < r t
  r1 : ∀ t, r t ≤ 1
  comp₀ : IsCompact A₀
  comp₁ : ∀ t, IsCompact (A₁ t)
  far : Disjoint V₀ V₁
  open₁ : IsOpen V₁
  A₀V : A₀ ⊆ V₀
  SlA : Sl ⊆ A₀
  A₁V : ∀ t, A₁ t ⊆ V₁
  A₁h : ∀ t, A₁ t ⊆ closure IGBlueprint.half
  gA : ∀ t, g ∈ A₁ t
  gh : g ∉ IGBlueprint.half
  late : ∀ t, ∀ u ∈ Icc (α t) 1, P t u ∉ V₀
  early : ∀ t, ∀ u ∈ Icc 0 (β t), P t u ∉ V₁
  cross : ∀ t t', t ≠ t' → ∀ u ∈ Icc (α t) 1, ∀ v ∈ Icc 0 (α t'), P t u ≠ P t' v
  slit : IsPreconnected Sl
  slitw : (Sl ∩ IGBlueprint.halfᶜ).Nonempty
  launch : a.launch ∈ Sl
  hang : IsPreconnected (A₀ ∪ (⋃ t, P t '' Icc (s t) (α t)) ∪ IGBlueprint.halfᶜ)
  conn : ∀ t, IsPreconnected (top₁ A₁ P β r t)
  punct : ∀ t, IsPathConnected ((P t '' Icc (α t) (r t) ∪ A₁ t) \ {g})
  good : a.good
  goal : a.goal = g
  tight : LocalAt a.region g
  region : IsComp (IGBlueprint.half \ (A₀ ∪ ⋃ t, (P t '' Icc (s t) (r t) ∪ A₁ t))) a.region
  banks : ∀ s', bank a.f s' ⊆ A₀ ∪ (⋃ t, P t '' Icc 0 (α t)) ∪ (P (departSide e₀ s') '' Icc (s (departSide e₀ s')) (r (departSide e₀ s')) ∪ A₁ (departSide e₀ s'))

variable {a : ChordData} {e₀ : End} {g : Sph} {V₀ V₁ Sl A₀ : Set Sph} {A₁ : Side → Set Sph} {P : Side → ℝ → Sph} {s α β r : Side → ℝ}

theorem img_split {F : ℝ → Sph} {a b c : ℝ} (h : a ≤ b) (h' : b ≤ c) : F '' Icc a c = F '' Icc a b ∪ F '' Icc b c := by
  rw [← image_union, Icc_union_Icc_eq_Icc h h']

theorem mid_image (h : ∀ t, α t < β t) (t : Side) : mid P α β t '' Icc 0 1 = P t '' Icc (α t) (β t) := by
  have h0 := sub_pos.2 (h t)
  ext p
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨_, ⟨by nlinarith [hv.1], by nlinarith [hv.2]⟩, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    refine ⟨(u - α t) / (β t - α t), ⟨div_nonneg (by linarith [hu.1]) h0.le, (div_le_one h0).2 (by linarith [hu.2])⟩, ?_⟩
    unfold mid
    rw [div_mul_cancel₀ _ h0.ne']; congr 1; ring

namespace Strip
variable (T : Strip a e₀ g V₀ V₁ Sl A₀ A₁ P s α β r)
include T

theorem α0 (t : Side) : 0 < α t := (T.s0 t).trans_lt (T.sα t)
theorem αI (t : Side) : α t ∈ Icc (0 : ℝ) 1 := ⟨(T.α0 t).le, ((T.αβ t).trans (T.βr t)).le.trans (T.r1 t)⟩
theorem βI (t : Side) : β t ∈ Icc (0 : ℝ) 1 := ⟨((T.α0 t).trans (T.αβ t)).le, (T.βr t).le.trans (T.r1 t)⟩
theorem rI (t : Side) : r t ∈ Icc (0 : ℝ) 1 := ⟨(T.βI t).1.trans (T.βr t).le, T.r1 t⟩
theorem sI (t : Side) : s t ∈ Icc (0 : ℝ) 1 := ⟨T.s0 t, (T.sα t).le.trans (T.αI t).2⟩

/-- The whole side after the first level. -/
theorem side_eq (t : Side) : laneSide (top₁ A₁ P β r) (mid P α β) t = P t '' Icc (α t) (r t) ∪ A₁ t := by
  unfold laneSide top₁
  rw [mid_image T.αβ, img_split (T.αβ t).le (T.βr t).le]
  ext p; simp only [mem_union]; tauto

theorem side_off {t : Side} {p : Sph} (hp : p ∈ P t '' Icc (α t) (r t) ∪ A₁ t) : p ∉ V₀ := by
  rcases hp with ⟨u, hu, rfl⟩ | hp
  · exact T.late t u ⟨hu.1, hu.2.trans (T.r1 t)⟩
  · exact fun k => disjoint_left.1 T.far k (T.A₁V t hp)

theorem side_cl {t : Side} {p : Sph} (hp : p ∈ P t '' Icc (α t) (r t) ∪ A₁ t) : p ∈ closure IGBlueprint.half := by
  rcases hp with ⟨u, hu, rfl⟩ | hp
  · exact T.half t ⟨(T.αI t).1.trans hu.1, hu.2.trans (T.r1 t)⟩
  · exact T.A₁h t hp

theorem region_off {p : Sph} (hp : p ∈ a.region) : p ∈ IGBlueprint.half ∧ p ∉ A₀ ∧ ∀ t, p ∉ P t '' Icc (s t) (r t) ∪ A₁ t := by
  obtain ⟨z, -, e⟩ := T.region
  rw [e] at hp
  have := connectedComponentIn_subset _ _ hp
  exact ⟨this.1, fun k => this.2 (Or.inl k), fun t k => this.2 (Or.inr (mem_iUnion.2 ⟨t, k⟩))⟩

theorem side_region {t : Side} {p : Sph} (hp : p ∈ P t '' Icc (α t) (r t) ∪ A₁ t) : p ∉ a.region := fun k =>
  (T.region_off k).2.2 t (hp.imp_left fun ⟨u, hu, e⟩ => ⟨u, ⟨(T.sα t).le.trans hu.1, hu.2⟩, e⟩)

/-- A point of the wall far out, on a given side of the chart, is seen on the strand of its side, and is not `g`. -/
theorem far_bank (s' : Side) : ∃ y : ℝ, 0 < s'.sign * y ∧ a.f (realPt y) ∈ (P (departSide e₀ s') '' Icc (α (departSide e₀ s')) (r (departSide e₀ s')) ∪ A₁ (departSide e₀ s')) \ {g} := by
  have ss : s'.sign * s'.sign = 1 := by cases s' <;> norm_num [Side.sign]
  have cl : ∀ y : ℝ, realPt y ∈ closure IGBlueprint.half := N9_8.realPt_mem_closure_half
  have hE := T.good.2.1
  have h1 : Tendsto (fun x : ℝ => a.f (realPt (s'.sign * x))) atTop (𝓝 g) := by
    have h2 : Tendsto a.f (𝓝[closure IGBlueprint.half] pole) (𝓝 (a.f pole)) := hE.2 pole N11_4Sqo.pole_cl
    have h3 := h2.comp (tendsto_nhdsWithin_iff.2 ⟨N10_7Fin.far_pole s', Eventually.of_forall fun x => cl _⟩)
    have h4 : a.f pole = g := T.goal
    rw [h4] at h3; exact h3
  obtain ⟨x, hx, hx0⟩ := ((h1.eventually (T.open₁.mem_nhds (T.A₁V .left (T.gA .left)))).and (eventually_gt_atTop 0)).exists
  have pos : 0 < s'.sign * (s'.sign * x) := by rw [← mul_assoc, ss, one_mul]; exact hx0
  refine ⟨s'.sign * x, pos, ?_, fun k => ?_⟩
  · have hb := T.banks s' ⟨_, ⟨_, pos, rfl⟩, rfl⟩
    rcases hb with (hb | hb) | hb | hb
    · exact absurd hx (disjoint_left.1 T.far (T.A₀V hb))
    · obtain ⟨t, u, hu, e⟩ := mem_iUnion.1 hb
      exact absurd (e.symm ▸ hx) (T.early t u ⟨hu.1, hu.2.trans (T.αβ t).le⟩)
    · obtain ⟨u, hu, e⟩ := hb
      refine Or.inl ⟨u, ⟨le_of_not_ge fun k => ?_, hu.2⟩, e⟩
      exact T.early _ u ⟨(T.s0 _).trans hu.1, k.trans (T.αβ _).le⟩ (e.symm ▸ hx)
    · exact Or.inr hb
  · exact OnePoint.coe_ne_infty _ (fibre_unique_of_local hE T.good.2.2 T.tight (cl _) N11_4Sqo.pole_cl k T.goal)

/-- **The two sides do not meet before `g`.** -/
theorem apart : (P .left '' Icc (α .left) (r .left) ∪ A₁ .left) ∩ (P .right '' Icc (α .right) (r .right) ∪ A₁ .right) ⊆ {g} := by
  rintro q ⟨q1, q2⟩
  by_contra hq
  set S : Side → Set Sph := fun t => P t '' Icc (α t) (r t) ∪ A₁ t with hS
  set C : Set Sph := S .left \ {g} ∪ S .right \ {g} with hC
  have cC : IsPathConnected C := (T.punct .left).union (T.punct .right) ⟨q, ⟨q1, hq⟩, q2, hq⟩
  have inC : ∀ t, S t \ {g} ⊆ C := fun t => by
    cases t
    · exact subset_union_left
    · exact subset_union_right
  have ofC : ∀ p ∈ C, ∃ t, p ∈ S t ∧ p ≠ g := by
    rintro p (h | h)
    · exact ⟨_, h.1, h.2⟩
    · exact ⟨_, h.1, h.2⟩
  obtain ⟨y, hy, my⟩ := T.far_bank .left
  obtain ⟨y', hy', my'⟩ := T.far_bank .right
  obtain ⟨γ, hγ⟩ := cC.joinedIn _ (inC _ my) _ (inC _ my')
  -- the set of the launch point and of `g`
  set B : Set Sph := Sl ∪ IGBlueprint.halfᶜ \ C with hB
  have bh : below ⊆ IGBlueprint.halfᶜ \ C := fun p hp => by
    refine ⟨fun k => disjoint_left.1 below_half hp (subset_closure k), fun k => ?_⟩
    obtain ⟨t, h, -⟩ := ofC p k
    exact disjoint_left.1 below_half hp (T.side_cl h)
  have cw : IsPreconnected (IGBlueprint.halfᶜ \ C) := below_conn.subset_closure bh (sdiff_subset.trans compl_below)
  have slC : ∀ p ∈ Sl, p ∉ C := fun p hp k => by
    obtain ⟨t, h, -⟩ := ofC p k
    exact T.side_off h (T.A₀V (T.SlA hp))
  have cB : IsPreconnected B := by
    obtain ⟨p, h1, h2⟩ := T.slitw
    exact T.slit.union p h1 ⟨h2, slC p h1⟩ cw
  have e0 : a.f (realPt 0) ∈ B := Or.inl T.launch
  have ep : a.f pole ∈ B := by
    have : a.f pole = g := T.goal
    rw [this]
    refine Or.inr ⟨T.gh, fun k => ?_⟩
    obtain ⟨t, -, h⟩ := ofC g k
    exact h rfl
  refine N11_4Sqo.unlinked_pole T.good.2.1 (A := range γ) (B := B) (isCompact_range γ.continuous).isClosed (isPreconnected_range γ.continuous) ?_ cB ?_ ?_
    (y₁ := y) (y₂ := 0) (y₃ := y') ?_ ?_ ⟨0, γ.source⟩ e0 ⟨1, γ.target⟩ ep
  · refine disjoint_left.2 ?_
    rintro _ ⟨u, rfl⟩ k
    obtain ⟨t, h, -⟩ := ofC _ (hγ u)
    exact T.side_region h k
  · refine disjoint_left.2 fun p hp k => ?_
    have := T.region_off k
    rcases hp with hp | hp
    · exact this.2.1 (T.SlA hp)
    · exact hp.1 this.1
  · refine disjoint_left.2 ?_
    rintro _ ⟨u, rfl⟩ k
    rcases k with k | k
    · exact slC _ k (hγ u)
    · exact k.2 (hγ u)
  · simp only [Side.sign] at hy; linarith
  · simp only [Side.sign] at hy'; linarith

end Strip

end IGBlueprint.Lib.N11_4Tgm
