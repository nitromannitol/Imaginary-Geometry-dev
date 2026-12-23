import IGBlueprint.Lib.N72_8FinTtc
import IGBlueprint.Lib.N72_8FinTtlSam
import IGBlueprint.Lib.N42_1FinTerm

/-!
# Node 72.8, `TurnCone`: the second repair of the text, and the data of the proof (U8TTC)

`TurnConeE` says nothing of the walk of the lap BEFORE the cut: `cutTest` gives the rest of the strand beyond the cut, and the tests `S` are only below `cutTest`. For a field `G` of
measure zero the walk before the cut may leave the closed half-plane, where the chart of the cut has no meaning, and then nothing is known at the base behind the root.
* `TurnConeS`: the tests are below a full family `S₁` which is chosen before (as `E` is below `E₁`). `turnConeS_of`: the old text gives the new one.
* `turnSeenT_of_parts2`: the assembly of `TurnSeenT` with the new text; the other eight texts are unchanged.
* `tameW`: the walk stays in the closed half-plane, and comes to the pole at its end only. `tame_full`: this family is full.
* `Dat`, `Ok`: the data of `CutStageT`, `CutTimeT` and `Rest`, and what is used of them. `ok_of`: they are given by the hypotheses of the text.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_8Fin.Ttc

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N72_8Fin IGBlueprint.Lib.N72_8Fin.Tsn
open IGBlueprint.Lib.N72_3Fin (Fit T)
open IGBlueprint.Lib.N72_5Fin (WalkTests Full)
open IGBlueprint.Lib.N69_3Fin (heldS)

/-- **`TurnConeE` with a full family `S₁` of tests chosen before.** -/
def TurnConeS : Prop := ∀ p, Fit p → ∃ ℋ 𝒟 : Set ℝ, ℋ.Countable ∧ 𝒟.Countable ∧ ∃ E₁, FullS (dual p.K) E₁ ∧ ∃ S₁ : WalkTests, Full (dual p.K) S₁ ∧
  ∀ E, FullS (dual p.K) E → E ⊆ E₁ → ∀ S : WalkTests, Full (dual p.K) S → (∀ b u, S b u ⊆ S₁ b u) →
  (∀ b u, S b u ⊆ cutTest E (dual p.K) b u) → AtCur p S fun x d => ∀ s, ∀ t ∈ Ioo (0 : ℝ) 1, RealLand p x d s t False →
    (∀ z : ℝ, (banks p x s).run t = realPt z → ¬p.realMark z) → ∀ w Y g, (w, (Y, g)) ∈ E → ∀ e : ℕ → ℝ, CutAtT p S x d s (banks p x s) t ⟨w, e, g, Y⟩ →
      ∃ w₁ X₁ h, (w₁, (X₁, h)) ∈ E ∧ ∃ gp ∈ 𝒟, 0 < gp ∧ gp < 2 * lam (dual p.K) ∧ ∃ Γ a r q T₁ t₀ t₁ y₀ ν,
        CapSlit (dual p.K) gp ℋ w₁ X₁ h w Y g Γ a r q T₁ t₀ t₁ y₀ ν ∧
        ∀ E₀ : Set StS, (∃ w' X' h', (w', (X', h')) ∈ E₀ ∧ ∃ Φ a' x₀ ρ ε κ, Φ x₀ = Γ y₀ ∧
          RealRide (dual p.K) (W := hWin) (shift h (-gp)) (fun o => Γ (value (Y.path.run o))) t₀ w' X' h' Φ a' 0 x₀ ρ ε κ) → RideAt p E₀ x s (banks p x s) t

theorem turnConeS_of (h : TurnConeE) : TurnConeS := by
  intro p hp
  obtain ⟨ℋ, 𝒟, c1, c2, E₁, hE₁, k⟩ := h p hp
  exact ⟨ℋ, 𝒟, c1, c2, E₁, hE₁, fun _ _ => univ, fun _ _ _ _ _ => Eventually.of_forall fun _ => mem_univ _, fun E hE hle S hS _ => k E hE hle S hS⟩

/-- **The assembly with the new text.** -/
theorem turnSeenT_of_parts2 (h1 : TurnLaw) (h2 : CutSample) (h3 : TubePartner) (h4 : LocalGo) (h5 : TubeExists) (h6 : TurnPlane) (h7 : TurnConeS) (h8 : SeenReal)
    (h9 : LandMark) : TurnSeenT := by
  intro p hp w P hF S' hS'
  have hk : flowing (dual p.K) := N47_2Fin.dual_flowing hp.1.1
  have hfin := hF.fin
  obtain ⟨E₀, hE₀, k8⟩ := h8 h3 h4 h5 p hp S' hS'
  obtain ⟨ℋ, 𝒟, c1, c2, E₁, hE₁, S₁, hS₁, k7⟩ := h7 p hp
  obtain ⟨E₂, hE₂, k6⟩ := h6 h1 h3 h4 h5 _ hk E₀ hE₀ ℋ 𝒟 c1 c2
  have hE := fullS_inter hE₂ hE₁
  refine ⟨fun b u => S₁ b u ∩ cutTest (E₂ ∩ E₁) (dual p.K) b u, full_inter hS₁ (h2 _ hk _ hE), fun n => {y | (w n, ((heldS (dual p.K) (w n, 0) y.2).X, y.2)) ∈ E₂ ∩ E₁},
    fun n => held_full hE (hF.held n), fun S hS hle => ?_⟩
  filter_upwards [k7 _ hE inter_subset_right S hS (fun b u => (hle b u).trans inter_subset_left) (fun b u => (hle b u).trans inter_subset_right), k8 S hS, h9 p hp S hS]
    with x a7 a8 a9 hf hs d hd s t ht hr n g hg hc
  have hm := a9 hf hs d hd s t ht hr
  obtain ⟨w₁, X₁, h, m1, gp, g0, g1, g2, Γ, a, r, q, T₁, t₀, t₁, y₀, ν, hC, back⟩ := a7 hf hs d hd s t ht hr hm (w n) _ g hg 0 hc
  exact a8 hf hs d hd s t ht hr hm (back E₀ (k6 _ _ _ _ _ _ m1.1 hg.1 gp g0 g1 g2 _ _ _ _ _ _ _ _ _ hC))

/-- The walks which stay in the closed half-plane and come to the pole at the end only. -/
def tameW (k : ℝ) : WalkTests := fun b u => {G | (Outward.result k b u G).state.past.trace ⊆ closure half ∧
  ∀ o ∈ Ico (0 : ℝ) 1, (Outward.result k b u G).state.past.run o ≠ pole}

theorem tame_full {k : ℝ} (hk : flowing k) : Full k (tameW k) := by
  intro b u hb hu ha
  filter_upwards [N42_1Fin.ae_path hk hb hu ha] with G h
  have h1 := h.st (Outward.count k b u G)
  refine ⟨h1.tame.sub, fun o ho e => ?_⟩
  change (Outward.atStage k b u G (Outward.count k b u G)).state.past.run o = pole at e
  cases hd : (Outward.atStage k b u G (Outward.count k b u G)).state.done with
  | false => exact (h1.live hd).1.geo.fin ⟨o, ⟨ho.1, ho.2.le⟩, e⟩
  | true =>
    have h2 := h1.dead hd
    have h3 : (Outward.atStage k b u G (Outward.count k b u G)).state.past.run 0 = pt 0 := h1.tame.start
    have h4 : (Outward.atStage k b u G (Outward.count k b u G)).state.past.Nontrivial :=
      ⟨_, ⟨0, ⟨le_rfl, zero_le_one⟩, h3⟩, _, ⟨1, ⟨zero_le_one, le_rfl⟩, h2⟩, OnePoint.coe_ne_infty _⟩
    exact ho.2.ne (h1.tame.simple h4 ⟨ho.1, ho.2.le⟩ ⟨zero_le_one, le_rfl⟩ (e.trans h2.symm))

/-- The data. -/
structure Dat where
  p : ConeProfile
  S : WalkTests
  x : DiskPair
  d : IGBlueprint.ConeCollision
  s : Side
  X : Curve
  t : ℝ
  w : Word
  e : ℕ → ℝ
  g : HField
  Y : Stage
  R : Receiver
  q : ℝ
  W : Window
  l : ℝ
  r : ℝ
  σ : ℝ → ℝ
  ν : ℝ → ℝ
  U : Region
  f : SphereMap
  a : ℂ → ℝ
  b : Steps
  O : Region
  V : Window
  G : HField
  A : Curve
  lB : ℝ
  rB : ℝ
  q₀ : ℝ
  w₀ : ℝ
  v : ℝ
  s₀ : ℝ
  s₁ : ℝ
  Z : SphereMap
  α : ℂ → ℝ
  w₁ : Word
  X₁ : Stage
  h : HField
  κ : ℝ → ℝ

/-- The angle of the lap. -/
def Dat.θ (_ : Dat) : ℝ := Side.right.θ + π - π

/-- The old right side. -/
def Dat.B (D : Dat) : Curve := D.d.old .right

/-- What is used of the data. -/
structure Dat.Ok (D : Dat) : Prop where
  fit : Fit D.p
  st : CutStage D.p D.S D.x D.d D.s D.X D.t ⟨D.w, D.e, D.g, D.Y⟩ D.R D.q D.W D.l D.r D.σ D.ν
  stay : ∃ ρ ∈ Ioo 0 D.R.radius, ∀ o ∈ Icc 0 (D.σ D.r), ∃ z : ℂ, 0 ≤ z.im ∧ ‖z‖ < ρ ∧ D.Y.path.run o = pt z
  sl : D.R.s = .left
  nice : N72_8Fin.Ttl.Nice (dual D.p.K) D.w D.Y D.g
  nice₁ : N72_8Fin.Ttl.Nice (dual D.p.K) D.w₁ D.X₁ D.h
  simB : D.B.Simple
  zerB : ∀ o ∈ Ioo (0 : ℝ) 1, D.B.run o ≠ pt 0 ∧ D.B.run o ≠ pole
  land : ∃ z : ℝ, D.X.run D.t = realPt z ∧ z ≠ 0
  chart : ChordChart D.f D.U (D.f (pt 0)) (D.f pole)
  sub : D.U ⊆ half
  inj : InjOn coneProjection D.U
  lift : Lift H (localCoord D.f) D.a
  hts : ∀ y ∉ D.b.changes, ∀ t : ℝ, D.f (realPt y) = realPt t → ¬D.p.realMark t →
    Tendsto D.a (𝓝[H] (y : ℂ)) (𝓝 (D.a y)) ∧ D.b.value y = D.p.coverHeight t - chi (dual D.p.K) * D.a y
  mks : ∀ y t : ℝ, D.f (realPt y) = realPt t → D.p.realMark t → y ∈ D.b.changes
  bdr : ∀ y : ℝ, realPt y ∈ D.O → D.f (realPt y) ∈ frontier half
  opn : IsOpen D.O
  win : onSphere D.V = D.O ∩ half
  fldV : restrictField D.V D.G = restrictField D.V (N72_5Fin.passageField D.p D.x D.f D.a)
  tr : D.A.trace ⊆ closure half
  fin : ∀ o ∈ Ico (0 : ℝ) 1, D.A.run o ≠ pole
  inside : ∀ z ∈ D.R.F '' onSphere D.R.cap, ∃ y ∈ D.O ∩ half, y ∉ D.A.trace ∧ coneProjection (D.f y) = coneProjection z
  hlB : 0 < D.lB
  hlr : D.lB < D.rB
  hrB : D.rB < 1
  base : D.ν '' D.R.base ⊆ Ioo D.lB D.rB
  hq₀ : 0 ≤ D.q₀
  hqv : D.q₀ < D.v
  hvw : D.v < D.w₀
  hw₀ : D.w₀ ≤ 1
  hs₀ : 0 ≤ D.s₀ ∧ D.s₀ ≤ D.q₀
  hs₁ : D.w₀ ≤ D.s₁ ∧ D.s₁ ≤ 1
  trO : (D.A.part D.q₀ D.w₀).trace ⊆ D.O
  map : (D.A.part D.q₀ D.w₀).map D.f = D.B.part D.lB D.rB
  at_ : D.f (D.A.run D.v) = D.B.run (D.ν 0)
  cut : D.A.run D.v ∈ half
  rest : Rest (dual D.p.K) D.b D.G D.A D.θ D.s₀ D.v D.s₁ D.Z D.α D.w₁ D.X₁ D.h D.κ

end IGBlueprint.Lib.N72_8Fin.Ttc
