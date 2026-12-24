import IGBlueprint.Lib.N11_4TrimWordStep
import IGBlueprint.Lib.N11_4TrimOrder

/-!
# Node 11.4: the sides of the alternative chord from a chart of the first part

`TrimCommonChartStep` asks for a chart `c` of the capped part (`capPart`), which lies in the domains of both chords, and for the stretches of each side of the
alternative chord: the crossing, the near stretch, a stretch at which the points are points of both chords, seen through `c`, and then points of
the far window.  It is not proved here; `trimCommonChart_of_parts`
derives it from three parts: the chart (`TrimFirstChartStep`), the near side (`TrimNearSideStep`) and the far side (`TrimFarSideStep`).
`trimAltSides_of_commonChart` derives `TrimAltSidesStep` from it: the radius on the path's chord does not
go back because the changes of chart from `c` keep the order of the line (`line_order`).
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N11_4

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4Rdm2 IGBlueprint.Lib.N11_4Tfg IGBlueprint.Lib.N11_4W IGBlueprint.Lib.N11_4F

/-- The point of the line at `t`, seen through the chart `c`, is the point of the line at `y` of the chart `b`. -/
def Seen (c b : SphereMap) (t y : ℝ) : Prop :=
  Tendsto (InverseOn b half ∘ c) (𝓝[half] (realPt t)) (𝓝 (realPt y))

/-- The part of the chord's domain which is seen from the base point off the gates and off a closed cap at the far end.
The first part itself need not have a chart with continuous boundary values: the hull of the far end is cut out of it, and the tubes of
that hull may be arbitrary open sets. -/
def capPart (J₀ J₁ : Junction) (κ : Shape) (phys : (ℝ × ℝ) × Key × Key → Fin 2 → ℂ → Sph) (x : MidChord) : Set Sph :=
  connectedComponentIn (x.d.region \ ((⋃ i, phys (x.key J₀ J₁ κ) i '' transverse) ∪ closure (J₁.e.near (x.D₁ - 9 / 2 * J₁.L))))
    (basePt J₀ J₁ κ phys x)

/-- **The stretches of one side of the alternative chord**, with a chart `c` of the capped part.  `rc` is where the side leaves the crossing, `rg`
where it comes out from behind the gate, `re` where it goes into the far end; `U` is a radius of the path's chord beyond all of the common
stretch at which it is in the far window. -/
def CommonChartAt (J₀ J₁ : Junction) (κ : Shape) (phys : (ℝ × ℝ) × Key × Key → Fin 2 → ℂ → Sph) (Φ : MidRec → SphereMap) (x : MidChord)
    (s : Side) : Prop :=
  let z := trim J₀ J₁ κ x
  let a := midF J₁ κ Φ z
  let p := fun r : ℝ => a (realPt (s.sign * r))
  ∃ (c : SphereMap) (V : Region) (rc rg re U : ℝ) (F : Finset ℝ),
    -- the two charts
    Extended c half (capPart J₀ J₁ κ phys x) ∧ Extended a half V ∧ V ⊆ half ∧ capPart J₀ J₁ κ phys x ⊆ V ∧
    0 < rc ∧ rc ≤ rg ∧ rg ≤ re ∧
    -- the crossing and the near stretch
    p rc = dilation (Real.exp (J₀.e.sign * (z.1.1 + (J₀.box κ).off))) z.2.2.start ∧
    (∀ r, 0 ≤ r → r < rc → r ∉ F →
      p r ∈ movedCross J₀ κ z ∧ p r ∈ nearWin J₀ κ z ∧ p r ∉ farWin J₁ z ∧ p r ∉ ⋃ t, (z.2.1 t).trace) ∧
    (∀ r, rc < r → r < rg → r ∉ F → p r ∈ nearWin J₀ κ z ∧ p r ∉ farWin J₁ z ∧
      (p r ∈ movedCross J₀ κ z → p r ∈ ⋃ t, (z.2.1 t).trace)) ∧
    (∀ r, rc ≤ r → r ≤ rg → p r ∈ nearWin J₀ κ z) ∧
    -- the common stretch
    (∀ r, rg < r → r < re → r ∉ F → p r ∉ x.P.trace ∧ p r ∉ movedCross J₀ κ z ∧
      (p r ∈ (⋃ t, (x.c t).trace) → p r ∈ farWin J₁ z ∨ p r ∈ ⋃ t, (z.2.1 t).trace) ∧
      ∃ t w : ℝ, 0 < t ∧ 0 < w ∧ w ≤ U ∧ Seen c a (s.sign * t) (s.sign * r) ∧ Seen c x.d.f (s.sign * t) (s.sign * w)) ∧
    -- the far end
    (∀ r, re < r → r ∉ F → p r ∈ farWin J₁ z) ∧
    0 < U ∧ x.d.f (realPt (s.sign * U)) ∈ farWin J₁ z ∧
    -- two points of reference: the tip, and a point of the other side
    Seen c a 0 0 ∧ Seen c x.d.f 0 0 ∧
    ∃ t' y' w' : ℝ, 0 < t' ∧ 0 < y' ∧ 0 < w' ∧ Seen c a (-(s.sign * t')) (-(s.sign * y')) ∧
      Seen c x.d.f (-(s.sign * t')) (-(s.sign * w'))

/-- **The chart of the first part and its stretches.**  Not proved here. -/
def TrimCommonChartStep (κ : Shape) : Prop := MidSetupAt κ fun J₀ J₁ r₀ r₁ ρ N₀ B₀ =>
  J₀.LabelRoom κ → ∀ phys W x₀ R Φ, TrimAltSetup J₀ J₁ κ r₀ r₁ ρ N₀ B₀ phys W x₀ R Φ →
    ∀ x : MidChord, x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → HalfFlanks x → GateNear J₀ J₁ κ phys x → CompletionArc J₀ J₁ κ R x →
      GateFoot J₀ J₁ κ phys x →
      ∀ s, CommonChartAt J₀ J₁ κ phys Φ x s

/-! ### The three parts of `CommonChartAt` -/

/-- **(A)** A chart `c` of the capped part, with its pole in the closed cap, `0` at the tip of both chords and one point of the other side. -/
def FirstChartAt (J₀ J₁ : Junction) (κ : Shape) (phys : (ℝ × ℝ) × Key × Key → Fin 2 → ℂ → Sph) (Φ : MidRec → SphereMap) (x : MidChord)
    (s : Side) (c : SphereMap) (V : Region) : Prop :=
  let a := midF J₁ κ Φ (trim J₀ J₁ κ x)
  Extended c half (capPart J₀ J₁ κ phys x) ∧ c pole ∈ closure (J₁.e.near (x.D₁ - 9 / 2 * J₁.L)) ∧
    Extended a half V ∧ V ⊆ half ∧ capPart J₀ J₁ κ phys x ⊆ V ∧ Seen c a 0 0 ∧ Seen c x.d.f 0 0 ∧
    ∃ t' y' w' : ℝ, 0 < t' ∧ 0 < y' ∧ 0 < w' ∧ Seen c a (-(s.sign * t')) (-(s.sign * y')) ∧
      Seen c x.d.f (-(s.sign * t')) (-(s.sign * w'))

/-- **(B)** The crossing and the near stretch.  `rg` is where the side comes out from behind the gate: after `rc` and before `rg` it is off the
closure of the capped part, and just after `rg` it is on it. -/
def NearSideAt (J₀ J₁ : Junction) (κ : Shape) (phys : (ℝ × ℝ) × Key × Key → Fin 2 → ℂ → Sph) (Φ : MidRec → SphereMap) (x : MidChord)
    (s : Side) (rc rg : ℝ) (F : Finset ℝ) : Prop :=
  let z := trim J₀ J₁ κ x
  let p := fun r : ℝ => midF J₁ κ Φ z (realPt (s.sign * r))
  0 < rc ∧ rc ≤ rg ∧
    p rc = dilation (Real.exp (J₀.e.sign * (z.1.1 + (J₀.box κ).off))) z.2.2.start ∧
    (∀ r, 0 ≤ r → r < rc → r ∉ F →
      p r ∈ movedCross J₀ κ z ∧ p r ∈ nearWin J₀ κ z ∧ p r ∉ farWin J₁ z ∧ p r ∉ ⋃ t, (z.2.1 t).trace) ∧
    (∀ r, rc < r → r < rg → r ∉ F → p r ∈ nearWin J₀ κ z ∧ p r ∉ farWin J₁ z ∧
      (p r ∈ movedCross J₀ κ z → p r ∈ ⋃ t, (z.2.1 t).trace)) ∧
    (∀ r, rc ≤ r → r ≤ rg → p r ∈ nearWin J₀ κ z) ∧
    (∀ r, rc < r → r < rg → r ∉ F → p r ∉ closure (capPart J₀ J₁ κ phys x)) ∧
    (∀ᶠ r in 𝓝[>] rg, p r ∈ closure (capPart J₀ J₁ κ phys x)) ∧
    ∀ᶠ r in 𝓝[>] rg, ∀ᶠ w in 𝓝[half] (realPt (s.sign * r)), midF J₁ κ Φ z w ∈ capPart J₀ J₁ κ phys x

/-- **(C)** The common stretch, seen through `c`, and the far end. -/
def FarSideAt (J₀ J₁ : Junction) (κ : Shape) (Φ : MidRec → SphereMap) (x : MidChord) (s : Side) (c : SphereMap) (rg re U : ℝ)
    (F : Finset ℝ) : Prop :=
  let z := trim J₀ J₁ κ x
  let a := midF J₁ κ Φ z
  let p := fun r : ℝ => a (realPt (s.sign * r))
  rg ≤ re ∧
    (∀ r, rg < r → r < re → r ∉ F → p r ∉ x.P.trace ∧ p r ∉ movedCross J₀ κ z ∧
      (p r ∈ (⋃ t, (x.c t).trace) → p r ∈ farWin J₁ z ∨ p r ∈ ⋃ t, (z.2.1 t).trace) ∧
      ∃ t w : ℝ, 0 < t ∧ 0 < w ∧ w ≤ U ∧ Seen c a (s.sign * t) (s.sign * r) ∧ Seen c x.d.f (s.sign * t) (s.sign * w)) ∧
    (∀ r, re < r → r ∉ F → p r ∈ farWin J₁ z) ∧
    0 < U ∧ x.d.f (realPt (s.sign * U)) ∈ farWin J₁ z

def TrimFirstChartStep (κ : Shape) : Prop := MidSetupAt κ fun J₀ J₁ r₀ r₁ ρ N₀ B₀ =>
  J₀.LabelRoom κ → ∀ phys W x₀ R Φ, TrimAltSetup J₀ J₁ κ r₀ r₁ ρ N₀ B₀ phys W x₀ R Φ →
    ∀ x : MidChord, x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → HalfFlanks x → ∀ s, ∃ c V, FirstChartAt J₀ J₁ κ phys Φ x s c V

def TrimNearSideStep (κ : Shape) : Prop := MidSetupAt κ fun J₀ J₁ r₀ r₁ ρ N₀ B₀ =>
  J₀.LabelRoom κ → ∀ phys W x₀ R Φ, TrimAltSetup J₀ J₁ κ r₀ r₁ ρ N₀ B₀ phys W x₀ R Φ →
    ∀ x : MidChord, x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → HalfFlanks x → GateNear J₀ J₁ κ phys x → CompletionArc J₀ J₁ κ R x →
      GateFoot J₀ J₁ κ phys x →
      ∀ s, ∃ rc rg F, NearSideAt J₀ J₁ κ phys Φ x s rc rg F

def TrimFarSideStep (κ : Shape) : Prop := MidSetupAt κ fun J₀ J₁ r₀ r₁ ρ N₀ B₀ =>
  J₀.LabelRoom κ → ∀ phys W x₀ R Φ, TrimAltSetup J₀ J₁ κ r₀ r₁ ρ N₀ B₀ phys W x₀ R Φ →
    ∀ x : MidChord, x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → HalfFlanks x → GateNear J₀ J₁ κ phys x → CompletionArc J₀ J₁ κ R x →
      GateFoot J₀ J₁ κ phys x → ∀ s c V, FirstChartAt J₀ J₁ κ phys Φ x s c V →
      ∀ rc rg F, NearSideAt J₀ J₁ κ phys Φ x s rc rg F → ∃ re U F', FarSideAt J₀ J₁ κ Φ x s c rg re U F'

/-- The chart of the first part and its stretches from its three parts. -/
theorem trimCommonChart_of_parts {κ : Shape} (hA : TrimFirstChartStep κ) (hB : TrimNearSideStep κ) (hC : TrimFarSideStep κ) :
    TrimCommonChartStep κ := by
  intro J₀ J₁ hE hκ₀ hκ₁ r₀ r₁ hr₀ hr₁ ρ hρ N₀ B₀ room phys W x₀ R Φ setup x ok hs hg arc foot s
  obtain ⟨c, V, first⟩ := hA J₀ J₁ hE hκ₀ hκ₁ r₀ r₁ hr₀ hr₁ ρ hρ N₀ B₀ room phys W x₀ R Φ setup x ok hs s
  obtain ⟨rc, rg, F, near⟩ := hB J₀ J₁ hE hκ₀ hκ₁ r₀ r₁ hr₀ hr₁ ρ hρ N₀ B₀ room phys W x₀ R Φ setup x ok hs hg arc foot s
  obtain ⟨re, U, F', far⟩ :=
    hC J₀ J₁ hE hκ₀ hκ₁ r₀ r₁ hr₀ hr₁ ρ hρ N₀ B₀ room phys W x₀ R Φ setup x ok hs hg arc foot s c V first rc rg F near
  obtain ⟨hc, -, ha, Vh, fV, a0, d0, ref⟩ := first
  obtain ⟨rc0, rcg, hstart, hcross, hnear, hnw, -, -⟩ := near
  obtain ⟨rge, hcom, hfar, U0, hU⟩ := far
  refine ⟨c, V, rc, rg, re, U, F ∪ F', hc, ha, Vh, fV, rc0, rcg, rge, hstart,
    fun r a b f => hcross r a b fun k => f (Finset.mem_union_left _ k),
    fun r a b f => hnear r a b fun k => f (Finset.mem_union_left _ k), hnw,
    fun r a b f => hcom r a b fun k => f (Finset.mem_union_right _ k),
    fun r a f => hfar r a fun k => f (Finset.mem_union_right _ k), U0, hU, a0, d0, ref⟩

private theorem ne_pole' {z : Sph} (h : z ∈ half) : z ≠ pole := by
  obtain ⟨w, -, rfl⟩ := h
  exact OnePoint.coe_ne_infty w

/-- The change of chart from `c` to `b`, in the plane. -/
theorem seen_change {c b : SphereMap} {U V : Region} (hc : Extended c half V) (hb : Extended b half U) (hU : U ⊆ half)
    (VU : V ⊆ U) :
    ∃ F : ℂ → ℂ, ContinuousOn F H ∧ InjOn F H ∧ MapsTo F H H ∧
      ∀ t y : ℝ, Seen c b t y → Tendsto F (𝓝[H] (t : ℂ)) (𝓝 (y : ℂ)) ∧ b (realPt y) = c (realPt t) := by
  have hV : V ⊆ half := VU.trans hU
  obtain ⟨φ, φc, φe, φh, -, -⟩ := chart_change hb hU hc.2
    (fun z hz => hc.1.2.2.2.2 z hz.1 fun k => ne_pole' (hV (hc.1.2.2.1.mapsTo hz.1)) k)
    (S := ∅) (empty_subset _) (fun q hq => hq.elim)
  have hsub : half ⊆ half ∩ c ⁻¹' U := fun p hp => ⟨hp, VU (hc.1.2.2.1.mapsTo hp)⟩
  have inH : ∀ z ∈ H, pt z ∈ half := fun z hz => ⟨z, hz, rfl⟩
  have eq : ∀ p ∈ half, b (φ p) = c p := fun p hp => φe (Or.inr (hsub hp))
  have mh : ∀ p ∈ half, φ p ∈ half := fun p hp => φh (hsub hp)
  have val : ∀ z ∈ H, pt (value (φ (pt z))) = φ (pt z) := fun z hz => by
    obtain ⟨w, -, hw⟩ := mh _ (inH z hz)
    rw [← hw]; rfl
  refine ⟨fun z => value (φ (pt z)), fun z hz => ?_, fun z hz w hw e => ?_, fun z hz => ?_, fun t y h => ?_⟩
  · have h1 : ContinuousWithinAt φ half (pt z) := (φc _ (Or.inr (hsub (inH z hz)))).mono fun p hp => Or.inr (hsub hp)
    have h2 : ContinuousWithinAt (fun z : ℂ => φ (pt z)) H z :=
      h1.comp OnePoint.continuous_coe.continuousWithinAt fun w hw => inH w hw
    have h3 : ContinuousAt value (φ (pt z)) := by
      rw [← val z hz]; exact N1_1.continuousAt_value _
    exact ContinuousAt.comp_continuousWithinAt (f := fun z : ℂ => φ (pt z)) h3 h2
  · have e' : φ (pt z) = φ (pt w) := by rw [← val z hz, ← val w hw]; exact congrArg pt e
    have : c (pt z) = c (pt w) := by rw [← eq _ (inH z hz), ← eq _ (inH w hw), e']
    exact OnePoint.coe_injective (hc.1.2.2.1.injOn (inH z hz) (inH w hw) this)
  · obtain ⟨w, hw, e⟩ := mh _ (inH z hz)
    show value (φ (pt z)) ∈ H
    rw [← e]; exact hw
  · have nb : (𝓝[half] (realPt t)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (N7_3Fin.realPt_mem t)
    have ev : InverseOn b half ∘ c =ᶠ[𝓝[half] (realPt t)] φ := by
      refine eventually_mem_nhdsWithin.mono fun p hp => ?_
      show InverseOn b half (c p) = φ p
      rw [← eq p hp]
      have sp := Classical.epsilon_spec (p := fun q => q ∈ half ∧ b q = b (φ p)) ⟨φ p, mh p hp, rfl⟩
      exact hb.1.2.2.1.injOn sp.1 (mh p hp) sp.2
    have h1 : Tendsto φ (𝓝[half] (realPt t)) (𝓝 (realPt y)) := Tendsto.congr' ev h
    constructor
    · have h2 : Tendsto pt (𝓝[H] (t : ℂ)) (𝓝[half] (realPt t)) := tendsto_nhdsWithin_iff.2
        ⟨(OnePoint.continuous_coe.tendsto _).mono_left nhdsWithin_le_nhds, eventually_mem_nhdsWithin.mono fun z hz => inH z hz⟩
      exact (show Tendsto value (𝓝 (realPt y)) (𝓝 (value (realPt y))) from N1_1.continuousAt_value _).comp (h1.comp h2)
    · have c1 : Tendsto c (𝓝[half] (realPt t)) (𝓝 (c (realPt t))) :=
        (hc.2 _ (N7_3Fin.realPt_mem t)).mono_left (nhdsWithin_mono _ subset_closure)
      have c2 : Tendsto (b ∘ φ) (𝓝[half] (realPt t)) (𝓝 (b (realPt y))) := by
        have b1 : Tendsto b (𝓝[closure half] (realPt y)) (𝓝 (b (realPt y))) := hb.2 _ (N7_3Fin.realPt_mem y)
        exact b1.comp (tendsto_nhdsWithin_iff.2
          ⟨h1, eventually_mem_nhdsWithin.mono fun p hp => subset_closure (mh p hp)⟩)
      exact tendsto_nhds_unique (c2.congr' (eventually_mem_nhdsWithin.mono fun p hp => eq p hp)) c1

/-- On either side of the tip the change of chart keeps the order of the radii. -/
theorem side_order {F : ℂ → ℂ} (hc : ContinuousOn F H) (hi : InjOn F H) (hm : MapsTo F H H) (s : Side)
    {t' y' t1 t2 y1 y2 : ℝ} (t'0 : 0 < t') (y'0 : 0 < y') (t10 : 0 < t1) (t12 : t1 < t2) (y10 : 0 < y1) (y20 : 0 < y2)
    (h' : Tendsto F (𝓝[H] ((-(s.sign * t') : ℝ) : ℂ)) (𝓝 ((-(s.sign * y') : ℝ) : ℂ)))
    (h0 : Tendsto F (𝓝[H] ((0 : ℝ) : ℂ)) (𝓝 ((0 : ℝ) : ℂ)))
    (h1 : Tendsto F (𝓝[H] ((s.sign * t1 : ℝ) : ℂ)) (𝓝 ((s.sign * y1 : ℝ) : ℂ)))
    (h2 : Tendsto F (𝓝[H] ((s.sign * t2 : ℝ) : ℂ)) (𝓝 ((s.sign * y2 : ℝ) : ℂ))) : y1 ≤ y2 := by
  have key : ∀ G : ℂ → ℂ, ContinuousOn G H → InjOn G H → MapsTo G H H →
      Tendsto G (𝓝[H] ((-t' : ℝ) : ℂ)) (𝓝 ((-y' : ℝ) : ℂ)) → Tendsto G (𝓝[H] ((0 : ℝ) : ℂ)) (𝓝 ((0 : ℝ) : ℂ)) →
      Tendsto G (𝓝[H] ((t1 : ℝ) : ℂ)) (𝓝 ((y1 : ℝ) : ℂ)) → Tendsto G (𝓝[H] ((t2 : ℝ) : ℂ)) (𝓝 ((y2 : ℝ) : ℂ)) → y1 ≤ y2 := by
    intro G gc gi gm g' g0 g1 g2
    rcases line_order gc gi gm (neg_lt_zero.2 t'0) t10 t12 g' g0 g1 g2 (neg_lt_zero.2 y'0) y20 with h | h
    · exact h
    · exact absurd h (not_le.2 y10)
  have sgn : s.sign = 1 ∨ s.sign = -1 := by cases s <;> simp [Side.sign]
  rcases sgn with e | e
  · simp only [e, one_mul] at h' h1 h2
    exact key F hc hi hm h' h0 h1 h2
  · simp only [e, neg_one_mul, neg_neg] at h' h1 h2
    set m : ℂ → ℂ := fun z => -(starRingEnd ℂ z) with hm'
    have mc : Continuous m := Complex.continuous_conj.neg
    have mH : MapsTo m H H := fun z hz => by
      show 0 < (m z).im
      rw [hm']; simpa using (show 0 < z.im from hz)
    have mi : Function.Injective m := fun a b h => (starRingEnd ℂ).injective (neg_injective h)
    have mr : ∀ r : ℝ, m r = ((-r : ℝ) : ℂ) := fun r => by simp [hm']
    have tr : ∀ t y : ℝ, Tendsto F (𝓝[H] (t : ℂ)) (𝓝 (y : ℂ)) →
        Tendsto (m ∘ F ∘ m) (𝓝[H] ((-t : ℝ) : ℂ)) (𝓝 ((-y : ℝ) : ℂ)) := fun t y h => by
      have a1 : Tendsto m (𝓝[H] ((-t : ℝ) : ℂ)) (𝓝[H] (t : ℂ)) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono fun z hz => mH hz⟩
        have := (mc.tendsto ((-t : ℝ) : ℂ)).mono_left (nhdsWithin_le_nhds (s := H))
        rwa [mr, neg_neg] at this
      have a2 := (mc.tendsto (y : ℂ)).comp (h.comp a1)
      rwa [mr] at a2
    refine key (m ∘ F ∘ m) (mc.comp_continuousOn (hc.comp mc.continuousOn mH))
      (fun a ha b hb h => mi (hi (mH ha) (mH hb) (mi h))) (mH.comp (hm.comp mH)) ?_ ?_ ?_ ?_
    · simpa using tr _ _ h'
    · simpa using tr _ _ h0
    · simpa using tr _ _ h1
    · simpa using tr _ _ h2

/-- **The sides from the chart of the first part.** -/
theorem trimAltSides_of_commonChart {κ : Shape} (h : TrimCommonChartStep κ) : TrimAltSidesStep κ := by
  intro J₀ J₁ hE hκ₀ hκ₁ r₀ r₁ hr₀ hr₁ ρ hρ N₀ B₀ room phys W x₀ R Φ setup x ok half' hg arc foot s
  have H1 := h J₀ J₁ hE hκ₀ hκ₁ r₀ r₁ hr₀ hr₁ ρ hρ N₀ B₀ room phys W x₀ R Φ setup x ok half' hg arc foot s
  obtain ⟨c, V, rc, rg, re, U, F, hcV, haV, Vh, fV, rc0, rcg, rge, hstart, hcross, hnear, hnw, hcom, hfar, U0, hU, ha0, hd0,
    t', y', w', t'0, y'0, w'0, ha', hd'⟩ := H1
  classical
  have dgood := ok.good
  have dreg : capPart J₀ J₁ κ phys x ⊆ x.d.region := (connectedComponentIn_subset _ _).trans sdiff_subset
  obtain ⟨G, Gc, Gi, Gm, hG⟩ := seen_change hcV haV Vh fV
  obtain ⟨K, Kc, Ki, Km, hK⟩ := seen_change hcV dgood.2.1 dgood.2.2 dreg
  -- the point of the line of `c` and the radius on the path's chord
  set Q : ℝ → ℝ × ℝ → Prop := fun r q => 0 < q.1 ∧ 0 < q.2 ∧ q.2 ≤ U ∧
    Seen c (midF J₁ κ Φ (trim J₀ J₁ κ x)) (s.sign * q.1) (s.sign * r) ∧ Seen c x.d.f (s.sign * q.1) (s.sign * q.2) with hQ
  set u : ℝ → ℝ := fun r => if h : r < re ∧ ∃ q, Q r q then (Classical.choose h.2).2 else U with hu
  have common : ∀ r, rg < r → r < re → r ∉ F → ∃ q, Q r q ∧ u r = q.2 := fun r a b f => by
    obtain ⟨-, -, -, t, w, t0, w0, wU, sa, sd⟩ := hcom r a b f
    have hex : r < re ∧ ∃ q, Q r q := ⟨b, (t, w), t0, w0, wU, sa, sd⟩
    exact ⟨_, Classical.choose_spec hex.2, dif_pos hex⟩
  have far : ∀ r, ¬ r < re → u r = U := fun r a => dif_neg fun h => a h.1
  have le_U : ∀ r, u r ≤ U := fun r => by
    by_cases h : r < re ∧ ∃ q, Q r q
    · have e : u r = (Classical.choose h.2).2 := dif_pos h
      rw [e]; exact (Classical.choose_spec h.2).2.2.1
    · have e : u r = U := dif_neg h
      exact e.le
  have mono : ∀ r1 r2, rg < r1 → r1 < r2 → r2 < re → r1 ∉ F → r2 ∉ F → u r1 ≤ u r2 := by
    intro r1 r2 a lt b f1 f2
    obtain ⟨q1, h1, e1⟩ := common r1 a (lt.trans b) f1
    obtain ⟨q2, h2, e2⟩ := common r2 (a.trans lt) b f2
    have r10 : 0 < r1 := rc0.trans_le (rcg.trans a.le)
    have r20 : 0 < r2 := r10.trans lt
    have tt : q1.1 < q2.1 := by
      rcases lt_trichotomy q1.1 q2.1 with h | h | h
      · exact h
      · have l1 := (hG _ _ h1.2.2.2.1).1
        have l2 := (hG _ _ h2.2.2.2.1).1
        rw [← h] at l2
        have : (𝓝[H] ((s.sign * q1.1 : ℝ) : ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (by
          have : ((s.sign * q1.1 : ℝ) : ℂ) ∈ closure {z : ℂ | 0 < z.im} := by
            rw [Complex.closure_setOfPred_lt_im]; simp
          exact this)
        have e := Complex.ofReal_injective (tendsto_nhds_unique l1 l2)
        have sne : s.sign ≠ 0 := by cases s <;> simp [Side.sign]
        exact absurd (mul_left_cancel₀ sne e) lt.ne
      · have := side_order Gc Gi Gm s t'0 y'0 h2.1 h r20 r10 (hG _ _ ha').1 (hG _ _ ha0).1 (hG _ _ h2.2.2.2.1).1
          (hG _ _ h1.2.2.2.1).1
        exact absurd lt (not_lt.2 this)
    rw [e1, e2]
    exact side_order Kc Ki Km s t'0 w'0 h1.1 tt h1.2.1 h2.2.1 (hK _ _ hd').1 (hK _ _ hd0).1 (hK _ _ h1.2.2.2.2).1
      (hK _ _ h2.2.2.2.2).1
  refine ⟨rc, rg, u, insert re F, rc0, rcg, hstart, fun r a b f => hcross r a b fun k => f (Finset.mem_insert_of_mem k),
    fun r a b f => hnear r a b fun k => f (Finset.mem_insert_of_mem k), hnw, ?_, fun r a f => ?_⟩
  · intro r1 h1 r2 h2 le
    rcases le.lt_or_eq with lt | rfl
    swap
    · exact le_rfl
    have f1 : r1 ∉ F := fun k => h1.2 (Finset.mem_coe.2 (Finset.mem_insert_of_mem k))
    have f2 : r2 ∉ F := fun k => h2.2 (Finset.mem_coe.2 (Finset.mem_insert_of_mem k))
    by_cases b : r2 < re
    · exact mono r1 r2 h1.1 lt b f1 f2
    · rw [far r2 b]; exact le_U r1
  · have fF : r ∉ F := fun k => f (Finset.mem_insert_of_mem k)
    have ne : r ≠ re := fun k => f (by rw [k]; exact Finset.mem_insert_self _ _)
    rcases lt_or_gt_of_ne ne with b | b
    · obtain ⟨q, hq, e⟩ := common r a b fF
      obtain ⟨hP, hm, hfl, -⟩ := hcom r a b fF
      refine ⟨e ▸ hq.2.1, Or.inl ⟨?_, hP, hm, hfl⟩⟩
      rw [e]; exact (hG _ _ hq.2.2.2.1).2.trans (hK _ _ hq.2.2.2.2).2.symm
    · have e : u r = U := far r (not_lt.2 b.le)
      rw [e]
      exact ⟨U0, Or.inr ⟨hfar r b fF, hU⟩⟩

end IGBlueprint.Lib.N11_4
