import IGBlueprint.Lib.N5_3FinMean

/-! Existence of the two-curve mean. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical
namespace IGBlueprint.Lib.N5_3Fin
open IGBlueprint N6_6Region N4_5J

variable {σ : Side} {c y : Curve} {p q r p' q' : Pocket} {k e b : ℝ} {w₁ w₂ v : Word}

theorem dom_meet (hp : p.ofChord c) (hq : q.ofChord c) {z : Sph} (hz : z ∈ onSphere p.dom)
    (hz' : z ∈ onSphere q.dom) : p.dom = q.dom :=
  SetLike.coe_injective (Set.image_injective.mpr OnePoint.coe_injective
    (region_eq (dom_region hp) (dom_region hq) (dom_in hp) (dom_in hq) (dom_closed hp)
      (dom_closed hq) ⟨z, hz, hz'⟩))

theorem side_ne (s : Side) : s ≠ s.opp := by cases s <;> simp [Side.opp]

theorem opp_region (D : Duo c y σ) (hp : p.ofChord c) (hs : p.side = σ.opp) (hq : q.ofChord y)
    (hqs : q.side = σ) : Disjoint (onSphere p.dom) (onSphere q.dom) := by
  rw [Set.disjoint_left]
  intro z hz hz'
  have h1 := other_side D.fwd hp hs
  have h2 := other_side D.symm.fwd hq (hqs.trans (opp_opp σ).symm)
  have e : onSphere p.dom = onSphere q.dom := Subset.antisymm
    ((dom_region hp).2.isPreconnected.subset_of_closure_inter_subset (dom_region hq).1 ⟨z, hz, hz'⟩
      ((inter_subset_inter_right (t := half \ y.trace) _ fun a ha =>
        ⟨(dom_in hp ha).1, Set.disjoint_left.1 h1 ha⟩).trans
        (dom_closed hq)))
    ((dom_region hq).2.isPreconnected.subset_of_closure_inter_subset (dom_region hp).1 ⟨z, hz', hz⟩
      ((inter_subset_inter_right (t := half \ c.trace) _ fun a ha =>
        ⟨(dom_in hq ha).1, Set.disjoint_left.1 h2 ha⟩).trans
        (dom_closed hp)))
  obtain ⟨t₀, ht₀⟩ : ∃ t₀, t₀ = p.side.sign := ⟨_, rfl⟩
  have hmb : p.chart (realPt t₀) ∈ p.base := mem_image_of_mem _ ⟨_, ht₀ ▸ sign_mem_ray _, rfl⟩
  have hcl := base_closure hp hmb
  have hnc := Set.disjoint_left.1 hp.2.2.2.2.2.2.1 hmb
  have hray := hp.2.2.2.2.2.1 hmb
  rw [hs] at hray
  rw [e] at hcl
  have hny : p.chart (realPt t₀) ∉ y.trace := fun h => hnc (D.bwd.2.2.1 _ ⟨h, hray⟩)
  rcases closed_cases hq hcl with h | h | ⟨t, -, h⟩
  · rw [← e] at h
    obtain ⟨x, -, hxe⟩ := hray
    rw [← hxe] at h
    exact (N4_5B.realPt_mem_frontier x).2 (dom_in hp h).1
  · obtain ⟨x, hx, hxe⟩ := hray
    obtain ⟨x', hx', hxe'⟩ := hq.2.2.2.2.2.1 h
    have : x = x' := N4_5D.realPt_inj (hxe.trans hxe'.symm)
    subst this
    rw [hqs] at hx'
    exact ray_disjoint hx' hx
  · exact hny (h ▸ N9_8.run_mem_trace _ _)

/-- Every reading of a gap from the first curve is one from the second. -/
theorem gap_match' (D : Duo c y σ) (hp : p.ofChord c) (hs : p.side = σ)
    (hq : q.ofChord (p.branch y)) (hqs : q.side = σ.opp) :
    ∃ p' q' : Pocket, p'.ofChord y ∧ p'.side = σ.opp ∧ q'.ofChord (p'.branch c) ∧ q'.side = σ ∧
      EqOn (p.chart ∘ q.chart) (p'.chart ∘ q'.chart) (closure half) := by
  obtain ⟨p', q', h1, h2, h3, h4, h5⟩ := gap_match D.symm hp (hs.trans (opp_opp σ).symm) hq hqs
  exact ⟨p', q', h1, h2, h3, h4.trans (opp_opp σ), h5⟩

theorem dom_pt (hp : p.ofChord c) {z : ℂ} (hz : z ∈ QuantumZipper.H) :
    pt (localCoord p.chart z) = p.chart (pt z) ∧ pt (localCoord p.chart z) ∈ onSphere p.dom := by
  have h1 : pt (localCoord p.chart z) = p.chart (pt z) := N17_2Chart.pt_value (upper_finite hp hz)
  exact ⟨h1, h1 ▸ dom_image hp (N4_5.pt_mem_half hz)⟩

theorem gap_pt (hp : p.ofChord c) (hq : q.ofChord (p.branch y)) {z : ℂ}
    (hz : z ∈ QuantumZipper.H) :
    pt (localCoord p.chart (localCoord q.chart z)) = p.chart (q.chart (pt z)) ∧
      pt (localCoord p.chart (localCoord q.chart z)) ∈ onSphere p.dom := by
  have h1 := dom_pt hq hz
  have h2 := dom_pt hp ((pocket_facts hq).2.1 hz)
  exact ⟨h2.1.trans (congrArg p.chart h1.1), h2.2⟩

/-- A reading of a point in a gap. -/
def GapAt (c y : Curve) (σ : Side) (z : ℂ) (x : Pocket × Pocket × ℂ) : Prop :=
  x.1.ofChord c ∧ x.1.side = σ ∧ x.2.1.ofChord (x.1.branch y) ∧ x.2.1.side = σ.opp ∧
    x.2.2 ∈ QuantumZipper.H ∧ z = localCoord x.1.chart (localCoord x.2.1.chart x.2.2)

def gapRead (k e : ℝ) (σ : Side) (x : Pocket × Pocket × ℂ) : ℝ :=
  gapH k e σ x.2.2 + chi k * (x.1.arg (localCoord x.2.1.chart x.2.2) + x.2.1.arg x.2.2)

theorem gapRead_eq (hc : Good c) (h : Pasted c y σ) {z : ℂ} {x x' : Pocket × Pocket × ℂ}
    (hx : GapAt c y σ z x) (hx' : GapAt c y σ z x') : gapRead k e σ x = gapRead k e σ x' := by
  obtain ⟨p, q, ζ⟩ := x
  obtain ⟨p', q', ζ'⟩ := x'
  obtain ⟨hp, hs, hq, hqs, hζ, hz⟩ := hx
  obtain ⟨hp', hs', hq', hqs', hζ', hz'⟩ := hx'
  dsimp only at *
  have h1 : p.chart (q.chart (pt ζ)) = p'.chart (q'.chart (pt ζ')) := by
    rw [← (gap_pt hp hq hζ).1, ← (gap_pt hp' hq' hζ').1, ← hz, ← hz']
  obtain ⟨⟨s, hs0, h2⟩, h3⟩ := gap_transfer hc h hp hs hq hqs hp' hs' hq' hqs' hζ hζ' h1
  unfold gapRead
  dsimp only
  rw [h3, h2, gapH_scale hs0]

/-- The region of the opposite pockets. -/
def Zone (c : Curve) (s : Side) : Set ℂ := {z | ∃ p : Pocket, p.ofChord c ∧ p.side = s ∧ z ∈ points p.dom}

/-- The two-curve mean assembled from the two one-curve means. -/
def jointMean (k e : ℝ) (σ : Side) (c y : Curve) (M₁ M₂ : ℂ → ℝ) (z : ℂ) : ℝ :=
  if z ∈ Zone c σ.opp then M₁ z else if z ∈ Zone y σ then M₂ z - e else
    if h : ∃ x, GapAt c y σ z x then gapRead k e σ h.choose else 0

theorem zone_disjoint (D : Duo c y σ) {z : ℂ} (h : z ∈ Zone y σ) : z ∉ Zone c σ.opp := by
  rintro ⟨p, hp, hs, hz⟩
  obtain ⟨q, hq, hqs, hz'⟩ := h
  exact Set.disjoint_left.1 (opp_region D hp hs hq hqs) (mem_image_of_mem _ hz) (mem_image_of_mem _ hz')

theorem gap_not_opp {z : ℂ} {x : Pocket × Pocket × ℂ} (h : GapAt c y σ z x) : z ∉ Zone c σ.opp := by
  rintro ⟨p', hp', hs', hz'⟩
  obtain ⟨hp, hs, hq, hqs, hζ, hz⟩ := h
  have h1 := (gap_pt hp hq hζ).2
  rw [← hz] at h1
  have h2 := side_of_near hp hp' (dom_meet hp hp' h1 (mem_image_of_mem _ hz'))
  rw [hs, hs'] at h2
  exact side_ne _ h2

theorem gap_flip (D : Duo c y σ) {z : ℂ} {x : Pocket × Pocket × ℂ} (h : GapAt c y σ z x) :
    ∃ x', GapAt y c σ.opp z x' := by
  obtain ⟨p, q, ζ⟩ := x
  obtain ⟨hp, hs, hq, hqs, hζ, hz⟩ := h
  dsimp only at *
  obtain ⟨p', q', hp', hs', hq', hqs', hE⟩ := gap_match' D hp hs hq hqs
  refine ⟨(p', q', ζ), hp', hs', hq', hqs'.trans (opp_opp σ).symm, hζ, ?_⟩
  dsimp only
  rw [hz, ← local_comp hq hζ, ← local_comp hq' hζ]
  exact congrArg value (hE (N6_1.pt_mem_closure_half' (le_of_lt hζ)))

theorem gap_not_near (D : Duo c y σ) {z : ℂ} {x : Pocket × Pocket × ℂ} (h : GapAt c y σ z x) :
    z ∉ Zone y σ := by
  obtain ⟨x', h'⟩ := gap_flip D h
  have := gap_not_opp h'
  rwa [opp_opp] at this

theorem zone_mem (hp : p.ofChord c) {z : ℂ} (hz : z ∈ QuantumZipper.H) :
    localCoord p.chart z ∈ Zone c p.side :=
  ⟨p, hp, rfl, by
    obtain ⟨w, hw, e⟩ := (dom_pt hp hz).2
    exact OnePoint.coe_injective e ▸ hw⟩

theorem pointMean_congr {w : Word} {m m' : ℂ → ℝ} (h : PointMean k w p m)
    (he : ∀ z ∈ QuantumZipper.H, m' (localCoord p.chart z) = m (localCoord p.chart z)) :
    PointMean k w p m' := by
  obtain ⟨u, hu, hm⟩ := h
  exact ⟨u, hu, fun z hz => (he z hz).trans (hm z hz)⟩

theorem jointMean_spec (D : Duo c y σ) {M₁ M₂ : ℂ → ℝ}
    (h₁ : ∀ p : Pocket, p.ofChord c → p.side = σ.opp → PointMean k w₁ p M₁)
    (h₂ : ∀ q : Pocket, q.ofChord y → q.side = σ → PointMean k w₂ q M₂) :
    Joint k w₁ w₂ e c y σ (jointMean k e σ c y M₁ M₂) := by
  refine ⟨fun p hp hs => ?_, fun q hq hqs => ?_, fun p q hp hs hq hqs ζ hζ => ?_⟩
  · refine pointMean_congr (h₁ p hp hs) fun z hz => ?_
    unfold jointMean
    rw [ite_eq_left (hs ▸ zone_mem hp hz)]
  · refine pointMean_congr (h₂ q hq hqs) fun z hz => ?_
    have h := hqs ▸ zone_mem hq hz
    unfold jointMean
    rw [ite_eq_right (zone_disjoint D h), ite_eq_left h]
    ring
  · set z := localCoord p.chart (localCoord q.chart ζ) with hz
    have h : GapAt c y σ z (p, q, ζ) := ⟨hp, hs, hq, hqs, hζ, hz⟩
    have h' : ∃ x, GapAt c y σ z x := ⟨_, h⟩
    unfold jointMean
    rw [ite_eq_right (gap_not_opp h), ite_eq_right (gap_not_near D h), dite_eq_left h',
      gapRead_eq (e := e) D.good D.fwd h'.choose_spec h]
    rfl

end IGBlueprint.Lib.N5_3Fin
