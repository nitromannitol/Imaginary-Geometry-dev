import IGBlueprint.Lib.N34_4BandDefs
import IGBlueprint.Lib.N34_4WallContact
import IGBlueprint.Lib.N34_4WallSide
import IGBlueprint.Lib.N34_4WallJoined
import IGBlueprint.Lib.N34_4PinchEnd
import IGBlueprint.Lib.N34_4RoomLines
import IGBlueprint.Lib.N32_3FinCl
import IGBlueprint.Lib.N28_4FinBase
import IGBlueprint.Lib.N28_4FinRay
import IGBlueprint.Lib.N27_1TurnShift
import IGBlueprint.Lib.N29_1Fresh
import IGBlueprint.Lib.N29_11FinLog
import IGBlueprint.Lib.N34_4DiskJoint
import IGBlueprint.Lib.N34_4BandAssembly

/-!
# 34.4: an agreement of two samples passes a contact with a wall of the room

At a time where the ray of the first sample is on the boundary of the room, away from the entry and
the exit, it is on one wall. Near that point the wall is the same in both samples, and it is a ray
from the base point. Either the two rays run together already (then they go on along the wall), or
they cross it in the same way.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_4

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N28_2Fin (Co neg LocArc locArc_of)
open IGBlueprint.Lib.N28_4Fin (CR sd plaw pass Nice)
open IGBlueprint.Lib.N32_1Fin (World pth)
open IGBlueprint.Lib.N32_3Fin (Good good_ae seeds Smp)

variable {k : ℝ} {z : ℂ} {L R : PlaneField → Ray}

/-- The exponential of a sheet of a ray from the base point is the ray. -/
theorem exp_sheet {e : PlaneRay} (he : Nice e) (m n j : ℤ) (p : Seed) (θ r : ℝ) :
    Complex.exp ((sheets p θ (((e.addIndex m).sequence).addIndex n) j).pos r) = e.η r := by
  have hl := N29_11Fin.logProps he
  change Complex.exp (deck j (Ray.logPath ⊤ (((e.addIndex m).sequence).addIndex n) r)) = _
  rw [N29_1.exp_deck, N27_1.TurnShift.logPath_addIndex, N29_1.exp_deck,
    N29_1.logPath_sequence hl.toTipProps, N29_1.exp_deck,
    N29_1.exp_tipLog (hl.tip r) (hl.ne r)]

/-- A ray from a base point is a local arc at every time. -/
theorem locArc_ray {e : PlaneRay} (he : Nice e) (w : ℂ) (r : ℝ) :
    LocArc (N28_4Fin.pos e w) r := by
  have h := (he.isPath (p := Seed.flow 1 0 0) (θ := 0) (i := 0) (j := 0) (z := w)).arc r
    (by rw [he.dom]; trivial)
  have e1 : (Passage.fromRay ⊤ w (e.addIndex 0).sequence (Seed.flow 1 0 0) 0 0).pos =
      N28_4Fin.pos e w := funext fun t => he.pos_eq t
  have h' := locArc_of h
  rwa [e1] at h'

/-- A passage through a wall ray at the contact. -/
theorem step_of_wall {hk : flowing k} {hG : PlaneGraph (sd k)} {F : WPField (sd k).r → PlaneRay}
    (hB3 : ∀ (h₁ h₂ : PlaneField) (S : Set ℂ), RaySampleGood hk hG F S h₁ →
      RaySampleGood hk hG F S h₂ → PairOrder F S h₁ → PairOrder F S h₂ →
      PairDir F S h₁ → PairDir F S h₂ → dyadicSeeds ⊤ ⊆ S →
      ∀ (W : Window), SameOn k W h₁ h₂ →
      ∀ u ∈ S, ∀ a ∈ S, ∀ θ : ℝ, (θ = π/2 ∨ θ = -π/2) → (a, θ) ≠ (u, π/2) → ∀ s t r₁ r₂ : ℝ,
      PastEq (pth (N32_1Fin.rays F (π/2) h₁) u) (pth (N32_1Fin.rays F (π/2) h₂) u) s t →
      pth (N32_1Fin.rays F θ h₁) a r₁ = pth (N32_1Fin.rays F (π/2) h₁) u s →
      (∃ ε > 0, ∃ σ : ℝ ≃o ℝ, σ r₁ = r₂ ∧ ∀ r, |r - r₁| < ε →
        pth (N32_1Fin.rays F θ h₂) a (σ r) = pth (N32_1Fin.rays F θ h₁) a r) →
      (∃ (f : Flattening) (d : Side), f.straight (pass (pth (N32_1Fin.rays F θ h₁) a)) r₁ ∧
        (∀ᶠ p in 𝓝 (pth (N32_1Fin.rays F θ h₁) a r₁), 0 < d.sign * (f.F p).im → p ∈ points W) ∧
        ∀ᶠ r in 𝓝 s, 0 ≤ d.sign * (f.F (pth (N32_1Fin.rays F (π/2) h₁) u r)).im) →
      ¬ Co (neg (pth (N32_1Fin.rays F θ h₁) a)) (neg (pth (N32_1Fin.rays F (π/2) h₁) u)) (-r₁) (-s) →
      Beyond (pth (N32_1Fin.rays F (π/2) h₁) u) (pth (N32_1Fin.rays F (π/2) h₂) u) s t)
    {x y : PlaneField} (Ax : RaySampleGood hk hG F (seeds z) x)
    (Ay : RaySampleGood hk hG F (seeds z) y) (Ox : PairOrder F (seeds z) x)
    (Oy : PairOrder F (seeds z) y) (Qx : PairDir F (seeds z) x)
    (Qy : PairDir F (seeds z) y) {W : Window} (hW : SameOn k W x y)
    {u : ℂ} (hu : u ∈ seeds z) (huz : u ≠ z) {s t s₀ : ℝ}
    (hp : PastEq (pth (N32_1Fin.rays F (π/2) x) u) (pth (N32_1Fin.rays F (π/2) y) u) s t)
    (hss : s < s₀) {β : ℝ → ℂ} (hβc : ContinuousOn β (Iic s₀)) {dom : Set ℂ}
    (hβ : ∀ r ≤ s₀, Complex.exp (β r) + z = pth (N32_1Fin.rays F (π/2) x) u r ∧ β r ∈ closure dom)
    (hWd : (fun v => Complex.exp v + z) '' dom ⊆ points W)
    {θ : ℝ} (hθ : θ = π/2 ∨ θ = -π/2) {w w' o : ℝ → ℂ} {S S' O : Set ℂ} {u₀ : ℂ}
    (hw : N29_1.ProperLine w) (hS : N29_1.SidePair w S S') (hO : IsOpen O)
    (hOc : closure O ⊆ O ∪ range o) (hdom : dom = connectedComponentIn (O ∩ S) u₀) {s₁ : ℝ}
    (hv : w s₁ = β s) (hno : w s₁ ∉ range o)
    (hx : ∀ r, Complex.exp (w r) + z = pth (N32_1Fin.rays F θ x) z r)
    (hy : ∀ r, Complex.exp (w' r) + z = pth (N32_1Fin.rays F θ y) z r)
    (hτ : ∃ τ : ℝ ≃o ℝ, ∃ ε > 0, ∀ r, |r - s₁| < ε → w' (τ r) = w r) :
    Beyond (pth (N32_1Fin.rays F (π/2) x) u) (pth (N32_1Fin.rays F (π/2) y) u) s t := by
  have hz : z ∈ seeds z := mem_insert _ _
  obtain ⟨τ, ε, hε, hτ⟩ := hτ
  set x₁ := pth (N32_1Fin.rays F (π/2) x) u with hx₁
  set x₂ := pth (N32_1Fin.rays F (π/2) y) u with hx₂
  set w₁ := pth (N32_1Fin.rays F θ x) z with hw₁
  set w₂ := pth (N32_1Fin.rays F θ y) z with hw₂
  have hc : w₁ s₁ = x₁ s := by
    rw [← hx, hv, (hβ s hss.le).1]
  have hwall : ∀ r, |r - s₁| < ε → w₂ (τ r) = w₁ r := fun r hr => by
    rw [← hy, ← hx, hτ r hr]
  by_cases hco : Co (neg w₁) (neg x₁) (-s₁) (-s)
  · rcases hθ with rfl | rfl
    · exact joined_beyond hp hc hε τ rfl hwall hco (Ax.world.cL z hz u hu s₁ s hc)
        (fun h => Ay.world.cL z hz u hu (τ s₁) t h)
    · exact absurd hco (not_coneg_of_never fun r' s' h => (Ax.world.oR z hz u hu r' s' h).out)
  · have hne : (z, θ) ≠ (u, π/2) := fun h => huz (Prod.mk.inj h).1.symm
    refine hB3 x y _ Ax Ay Ox Oy Qx Qy (subset_insert _ _) W hW u hu z hz θ hθ hne s t s₁ (τ s₁) hp hc
      ⟨ε, hε, τ, rfl, hwall⟩ ?_ hco
    have hnice : Nice (N32_1Fin.rays F θ x z) := by
      rcases hθ with rfl | rfl
      · exact Ax.world.nL z hz
      · exact Ax.world.nR z hz
    obtain ⟨f, hf⟩ := N28_4Fin.exists_flat (x := w₁) (s := s₁) (locArc_ray hnice z s₁)
    have hf' := hf
    obtain ⟨-, h0, N, hN, hmono, hreal⟩ := hf'
    have e1 : (fun t => (f.F ((pass w₁).pos t)).re) = fun t => (f.F (Complex.exp (w t) + z)).re :=
      funext fun t => by rw [hx]; rfl
    obtain ⟨d, h1, h2⟩ := wall_side (z := z) (u₀ := u₀) (s := s₁) hw hS hO hOc hdom
      (by rw [hv]; exact (hβ s hss.le).2) hno f.F (by rw [hx]; exact h0) hN
      (by rw [← e1]; exact hmono) (fun t ht => by rw [hx]; exact hreal t ht)
    refine ⟨f, d, hf, ?_, ?_⟩
    · show ∀ᶠ p in 𝓝 (w₁ s₁), 0 < d.sign * (f.F p).im → p ∈ points W
      rw [← hx]
      exact h1.mono fun p hp hpos => hWd (hp hpos)
    · have hcont : ContinuousAt β s := hβc.continuousAt (Iic_mem_nhds hss)
      have h3 := h2
      rw [hv] at h3
      filter_upwards [hcont.eventually h3, Iio_mem_nhds hss] with r hr hr'
      have := hr (hβ r (le_of_lt hr')).2
      rwa [(hβ r (le_of_lt hr')).1] at this

/-- The closure of a side of a proper line adds only the line. -/
theorem closure_sidePair {f : ℝ → ℂ} {S S' : Set ℂ} (hf : N29_1.ProperLine f)
    (h : N29_1.SidePair f S S') : IsOpen S ∧ closure S ⊆ S ∪ range f := by
  obtain ⟨hSo, hS'o, hd, hu⟩ := h.props hf
  refine ⟨hSo, fun p hp => ?_⟩
  by_cases hr : p ∈ range f
  · exact Or.inr hr
  have h1 : p ∈ S ∪ S' := by rw [hu]; exact hr
  rcases h1 with h1 | h1
  · exact Or.inl h1
  · exact absurd (mem_closure_iff.1 hp S' hS'o h1) (by
      rintro ⟨q, hq, hq'⟩
      exact disjoint_left.1 hd hq' hq)

/-- **D2.** At a contact with a wall away from the ends of the room, an agreement of the two samples
goes on. -/
theorem wall_step (h28_3 : type_of% @IGBlueprint.n28_3)
    (B : RoomData k (plaw (sd k)) z id L R) {hk : flowing k} {hG : PlaneGraph (sd k)}
    {F : WPField (sd k).r → PlaneRay} (hF : PlaneVersion (sd k) F) (w : ℂ)
    (hnull : NullMeasurableSet {x : PlaneField |
      w ∈ points ((ordinaryContour k (id x)).openSide z .right)} (plaw (sd k)))
    (hB1 : ∀ᵐ h ∂plaw (sd k), RaySampleGood hk hG F (seeds z) h)
    (hO : ∀ᵐ h ∂plaw (sd k), PairOrder F (seeds z) h)
    (hQ : ∀ᵐ h ∂plaw (sd k), PairDir F (seeds z) h)
    (hB3 : ∀ (h₁ h₂ : PlaneField) (S : Set ℂ), RaySampleGood hk hG F S h₁ →
      RaySampleGood hk hG F S h₂ → PairOrder F S h₁ → PairOrder F S h₂ →
      PairDir F S h₁ → PairDir F S h₂ → dyadicSeeds ⊤ ⊆ S →
      ∀ (W : Window), SameOn k W h₁ h₂ →
      ∀ u ∈ S, ∀ a ∈ S, ∀ θ : ℝ, (θ = π/2 ∨ θ = -π/2) → (a, θ) ≠ (u, π/2) → ∀ s t r₁ r₂ : ℝ,
      PastEq (pth (N32_1Fin.rays F (π/2) h₁) u) (pth (N32_1Fin.rays F (π/2) h₂) u) s t →
      pth (N32_1Fin.rays F θ h₁) a r₁ = pth (N32_1Fin.rays F (π/2) h₁) u s →
      (∃ ε > 0, ∃ σ : ℝ ≃o ℝ, σ r₁ = r₂ ∧ ∀ r, |r - r₁| < ε →
        pth (N32_1Fin.rays F θ h₂) a (σ r) = pth (N32_1Fin.rays F θ h₁) a r) →
      (∃ (f : Flattening) (d : Side), f.straight (pass (pth (N32_1Fin.rays F θ h₁) a)) r₁ ∧
        (∀ᶠ p in 𝓝 (pth (N32_1Fin.rays F θ h₁) a r₁), 0 < d.sign * (f.F p).im → p ∈ points W) ∧
        ∀ᶠ r in 𝓝 s, 0 ≤ d.sign * (f.F (pth (N32_1Fin.rays F (π/2) h₁) u r)).im) →
      ¬ Co (neg (pth (N32_1Fin.rays F θ h₁) a)) (neg (pth (N32_1Fin.rays F (π/2) h₁) u)) (-r₁) (-s) →
      Beyond (pth (N32_1Fin.rays F (π/2) h₁) u) (pth (N32_1Fin.rays F (π/2) h₂) u) s t)
    (hD0 : ∃ D : Set PlaneField,
      (∀ᵐ x ∂(plaw (sd k)).restrict {x | w ∈ points ((ordinaryContour k (id x)).openSide z .right)},
        x ∈ D) ∧ ∀ x ∈ D, ∀ y ∈ D,
      (diskAt k (wallData L R x) .right (w - z)).chartCode =
        (diskAt k (wallData L R y) .right (w - z)).chartCode →
      (diskAt k (wallData L R x) .right (w - z)).unsigned k z (wallSection k L id x) =
        (diskAt k (wallData L R y) .right (w - z)).unsigned k z (wallSection k L id y) →
      SameOn k ((diskAt k (wallData L R x) .right (w - z)).window z) x y) :
    ∃ D : Set PlaneField,
      (∀ᵐ x ∂(plaw (sd k)).restrict {x | w ∈ points ((ordinaryContour k (id x)).openSide z .right)},
        x ∈ D) ∧ ∀ x ∈ D, ∀ y ∈ D,
      (diskAt k (wallData L R x) .right (w - z)).chartCode =
        (diskAt k (wallData L R y) .right (w - z)).chartCode →
      (diskAt k (wallData L R x) .right (w - z)).unsigned k z (wallSection k L id x) =
        (diskAt k (wallData L R y) .right (w - z)).unsigned k z (wallSection k L id y) →
      ∀ u ∈ seeds z, u ∈ points ((diskAt k (wallData L R x) .right (w - z)).window z) → ∀ s t : ℝ,
        PastEq (pth (N32_1Fin.rays F (π/2) x) u) (pth (N32_1Fin.rays F (π/2) y) u) s t →
        pth (N32_1Fin.rays F (π/2) x) u s ∈
          closure (points ((diskAt k (wallData L R x) .right (w - z)).window z)) →
        pth (N32_1Fin.rays F (π/2) x) u s ∉
          points ((diskAt k (wallData L R x) .right (w - z)).window z) →
        (∃ s₀ > s,
          LiftTo (diskAt k (wallData L R x) .right (w - z)) z u (pth (N32_1Fin.rays F (π/2) x) u) s₀) →
        Beyond (pth (N32_1Fin.rays F (π/2) x) u) (pth (N32_1Fin.rays F (π/2) y) u) s t := by
  obtain ⟨D0, hD0ae, hD0⟩ := hD0
  have hsm : Smp k z (π/2) L := B.left
  have hsm' : Smp k z (-π/2) R := B.right
  have hcell := cellLines k (plaw (sd k)) z id L R h28_3 (lt_trans (by norm_num) B.two) B.four
    B.prob B.left B.right
  set J := (plaw (sd k)).restrict {x | w ∈ points ((ordinaryContour k (id x)).openSide z .right)}
    with hJ
  set l : PlaneField → Lens := fun x => diskAt k (wallData L R x) .right (w - z) with hl
  set G : Set PlaneField := {x | Good k F z L R x ∧ RaySampleGood hk hG F (seeds z) x ∧
    CellLines k (wallData L R x) .right ∧ (l x).atWalls k (wallData L R x) .right ∧
    PairOrder F (seeds z) x ∧ PairDir F (seeds z) x} with hG'
  have hGae : ∀ᵐ x ∂J, x ∈ G := by
    filter_upwards [ae_restrict_of_ae (good_ae hk hF hsm hsm'), ae_restrict_of_ae hB1,
      ae_restrict_of_ae hcell, ae_restrict_of_ae B.rooms, ae_restrict_mem₀ hnull, ae_restrict_of_ae hO,
      ae_restrict_of_ae hQ] with x h1 h2 h3 h4 h5 h6 hq
    refine ⟨h1, h2, h3 .right, ?_, h6, hq⟩
    have hspec : ∃ m : Lens, m.atWalls k (wallData L R x) .right ∧ m.scaled ∧ w - z ∈ m.physical := by
      set V := points ((ordinaryContour k (id x)).openSide z .right) with hV
      have hwV : w ∈ V := h5
      obtain ⟨m, hm1, hm2, hm3⟩ := (h4 .right).2.1 (connectedComponentIn V w) ⟨w, hwV, rfl⟩
      refine ⟨m, hm1, hm2, ?_⟩
      have h7 : w ∈ points (m.window z) := by
        rw [hm3]; exact mem_connectedComponentIn hwV
      rw [points_window_lens] at h7
      obtain ⟨v, hv, hvw⟩ := h7
      have : v = w - z := by rw [← hvw]; ring
      rw [← this]; exact hv
    exact (Classical.epsilon_spec hspec).1
  refine ⟨G ∩ D0, hGae.and hD0ae, ?_⟩
  rintro x ⟨⟨hGx, Ax, hCx, hlx, Ox, Qx⟩, hxD⟩ y ⟨⟨hGy, Ay, hCy, hly, Oy, Qy⟩, hyD⟩ hchart hfield
    u hu huW s t hp - hnot ⟨s₀, hss, β, b, ⟨hβc, -, -, -, hβ⟩, hβex⟩
  have hsame := hD0 x hxD y hyD hchart hfield
  change (l x).chartCode = (l y).chartCode at hchart
  have hβs := hβ s hss.le
  have hpts : points ((l x).window z) = (fun v => Complex.exp v + z) '' points (l x).dom := by
    rw [points_window_lens, image_image]
  set v := β s with hv
  have hvc : v ∈ closure (points (l x).dom) := hβs.2.1
  have hvd : v ∉ points (l x).dom := fun h => hnot (by
    change pth (N32_1Fin.rays F (π/2) x) u s ∈ points ((l x).window z)
    rw [hpts]
    exact ⟨v, h, hβs.1⟩)
  have hen : packed v ≠ (l x).entry := hβs.2.2
  have hex : packed v ≠ (l x).exit := hβex s hss.le
  have huz : u ≠ z := by
    intro h
    change u ∈ points ((l x).window z) at huW
    rw [hpts] at huW
    obtain ⟨q, -, hq⟩ := huW
    rw [h] at hq
    exact Complex.exp_ne_zero q (by simpa using hq)
  set p := Seed.flow k 0 0 with hpd
  -- the two walls of each sample
  set a := (incidentPair k (wallData L R x) .right).1 with ha
  set c := (incidentPair k (wallData L R x) .right).2 with hcd
  set a' := (incidentPair k (wallData L R y) .right).1 with ha'
  set c' := (incidentPair k (wallData L R y) .right).2 with hcd'
  obtain ⟨hal, hcl', habove, -⟩ := hCx
  obtain ⟨hal2, hcl2, -, -⟩ := hCy
  have hinc : (l x).incident a c := hlx.1
  have hinc' : (l y).incident a' c' := hly.1
  have PL : ∀ q : Passage, q.line → N34_3.ProperLine q := fun q h =>
    ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
  have PL' : ∀ q : Passage, q.line → N29_1.ProperLine q.pos := fun q h =>
    ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
  have hch : EqOn (l x).chart (l y).chart (closure half) := by
    intro q hq
    have h := congrFun (congrArg (fun c => c.2.1) hchart) q
    simpa only [Lens.chartCode, if_pos hq] using h
  -- the rays of the walls
  have key : ∀ q : PlaneField, Good k F z L R q →
      (∀ r, Complex.exp ((incidentPair k (wallData L R q) .right).1.pos r) + z =
        pth (N32_1Fin.rays F (-π/2) q) z r) ∧
      ∀ r, Complex.exp ((incidentPair k (wallData L R q) .right).2.pos r) + z =
        pth (N32_1Fin.rays F (π/2) q) z r := by
    intro q hq
    have hz : z ∈ seeds z := mem_insert _ _
    obtain ⟨jl, hjl⟩ := hq.left
    obtain ⟨jr, hjr⟩ := hq.right
    refine ⟨fun r => ?_, fun r => ?_⟩
    · have e : (incidentPair k (wallData L R q) .right).1 =
          sheets p (-π/2) ((((N32_1Fin.rays F (-π/2) q z).addIndex jr).sequence).addIndex
            (L q).groundIndex) 0 := by
        rw [← hjr]; rfl
      rw [e]
      exact congrArg (· + z) (exp_sheet (hq.world.nR z hz) _ _ _ _ _ _)
    · have e : (incidentPair k (wallData L R q) .right).2 =
          sheets p (π/2) ((((N32_1Fin.rays F (π/2) q z).addIndex jl).sequence).addIndex
            (L q).groundIndex) 0 := by
        rw [← hjl]; rfl
      rw [e]
      exact congrArg (· + z) (exp_sheet (hq.world.nL z hz) _ _ _ _ _ _)
  obtain ⟨u₀, -, hdom⟩ := hinc.2.1
  change points (l x).dom = connectedComponentIn (a.above ∩ c.below) u₀ at hdom
  have hSa : N29_1.SidePair a.pos a.above a.below := Or.inl ⟨rfl, rfl⟩
  have hSc : N29_1.SidePair c.pos c.below c.above := Or.inr ⟨rfl, rfl⟩
  have hboth : ∀ q : ℂ, q ∈ closure (points (l x).dom) → q ∈ range a.pos → q ∈ range c.pos →
      packed q = (l x).entry ∨ packed q = (l x).exit :=
    fun q h1 h2 h3 => pinch_is_end (l x) a c hal hcl' hinc habove q h1 h2 h3
  have hWd : (fun v => Complex.exp v + z) '' points (l x).dom ⊆ points ((l x).window z) := by
    rw [hpts]
  have hβ' : ∀ r ≤ s₀, Complex.exp (β r) + z = pth (N32_1Fin.rays F (π/2) x) u r ∧
      β r ∈ closure (points (l x).dom) := fun r hr => ⟨(hβ r hr).1, (hβ r hr).2.1⟩
  change SameOn k ((l x).window z) x y at hsame
  rcases contact_germ (PL a hal) (PL c hcl') (PL a' hal2) (PL c' hcl2) hinc.1 hinc.2.2 hinc'.2.2
    hch hvc hvd hen hex with ⟨s₁, hs₁, hτ⟩ | ⟨s₁, hs₁, hτ⟩
  · have hno : a.pos s₁ ∉ range c.pos := fun h => by
      rcases hboth v hvc ⟨s₁, hs₁⟩ (hs₁ ▸ h) with h | h
      exacts [hen h, hex h]
    have hO := closure_sidePair (PL' c hcl') hSc
    exact step_of_wall hB3 Ax Ay Ox Oy Qx Qy hsame hu huz hp hss hβc hβ' hWd (Or.inr rfl) (PL' a hal) hSa
      hO.1 hO.2 (by rw [inter_comm]; exact hdom) hs₁ hno (key x hGx).1 (key y hGy).1 hτ
  · have hno : c.pos s₁ ∉ range a.pos := fun h => by
      rcases hboth v hvc (hs₁ ▸ h) ⟨s₁, hs₁⟩ with h | h
      exacts [hen h, hex h]
    have hO := closure_sidePair (PL' a hal) hSa
    exact step_of_wall hB3 Ax Ay Ox Oy Qx Qy hsame hu huz hp hss hβc hβ' hWd (Or.inl rfl) (PL' c hcl') hSc
      hO.1 hO.2 hdom hs₁ hno (key x hGx).2 (key y hGy).2 hτ

end IGBlueprint.Lib.N34_4
