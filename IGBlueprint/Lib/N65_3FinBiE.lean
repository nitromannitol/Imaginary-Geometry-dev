import IGBlueprint.Lib.N65_3FinSct
import IGBlueprint.Lib.N65_3FinCrs
import IGBlueprint.Lib.N65_4FinIHld
import IGBlueprint.Lib.N65_4FinIMee
import IGBlueprint.Lib.N65_4FinMe4
import IGBlueprint.Lib.N63_7FinOut
import IGBlueprint.Lib.N61_3FinRed

/-!
# Node 65.3: the crossing at the new birth lift, the steps and the assembly

`Cutting d t d' c O`: at the time `t` before the fusion, `d'` is a fusion of the bare word in the chart `Fo c` of the domain left by the past; its path is the rest of the path of `d`,
and its field is the field of `d` in this chart on the open set `O`, which contains the banks of `d'`.

* `CutStep` (almost sure, from 61.3): there are such cuts arbitrarily close to the fusion, with any almost sure property of the bare word.
* `MatchStep` (from `BankLater`): near the joint the opposite bank of `d` is the image of the bank of `d'`; there the bank of `d'` is at a real point, behind its own joint.
* `SideStep` (from the proof of `BareContact`): the flow stage at such a point, on the side given by the lap number.
* `WallStep` (B3): near this real point the chart carries the reals along a listed ray of the colour of the fusion.
* `PortStep` (B4, deterministic): the receiver, and the contact rule at it.
* `RunStep` (B5): a listed ray comes along the new part to the joint; if common arcs go on at the joint, a listed ray crosses it.

`crossLeft_of_cuts` is the assembly.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N65_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N57_2Fin (Stp Is Ph Str wp lc liftC)
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N63_7Fin (Fo ta)
open IGBlueprint.Lib.N61_3Fin (Ag)
open IGBlueprint.Lib.N64_5Fin (Trk)
open IGBlueprint.Lib.N62_8Fin (Carried)
open IGBlueprint.Lib.N65_4Fin (Facts Split HasStage StageAt Faced KeepsAt)
open IGBlueprint.Fusion (parentArm)

/-- The colour of the opposite bank. -/
abbrev opc (d : Fusion) : Side := (Fusion.side d).opp

/-- **A cut before the fusion, with the bare word in the chart of the cut.** -/
structure Cutting (d : Fusion) (t : ℝ≥0) (d' : Fusion) (c : OneCut) (O : Set ℂ) : Prop where
  lt : t < Fusion.time d
  cu : N49_1Fin.Cu c
  tgt : c.u = d.u
  tgt' : d'.u = c.v
  K : d'.K = d.K
  w : d'.w = .bare
  stp : Stp (Fusion.r d) t (Fusion.r d') d'.u (joined d')
  cov : ∀ x ∈ closure half, x ≠ pt 0 → coverOut d.u (Ph (Fusion.r d).W t x) = Fo c (coverOut d'.u x)
  opn : IsOpen O
  fld : Ag O (centeredOut (dual d.K) d'.g) (coordField hWin (localCoord (Fo c)) (ta c) (chi (dual d.K)) (originalField d))
  mem : ∀ s, ∀ x ∈ Ioo (0 : ℝ) 1, ∃ z ∈ O, (parentArm d' s).run x = pt z

/-- **There are cuts arbitrarily close to the fusion**, with any almost sure property of the bare word. -/
def CutStep : Prop := ∀ (K : ℝ) (w : Word) (u : ℂ), narrow K → w.branching K → u ∈ H → ∀ Q : ℂ → HField → Prop,
  (∀ v ∈ H, ∀ᵐ h ∂Word.bare.field K, Q v h) → ∀ᵐ g ∂w.field K, let d := fusedAt K w g u
    ∀ t₀ < Fusion.time d, ∃ t > t₀, ∃ v h c O, Q v h ∧ Cutting d t (fusedAt K .bare h v) c O

/-- Near the time `p` the opposite bank of `d` is the image of the bank of `d'` around the time `x`, at which it is the real point `y`. -/
structure Touch (d d' : Fusion) (c : OneCut) (p x y : ℝ) : Prop where
  real : (parentArm d' (opc d)).run x = realPt y
  clk : ∃ a b a' b' ζ, Trk (Fo c) (parentArm d' (opc d)) a b (parentArm d (opc d)) a' b' ζ ∧ x ∈ Ioo a b ∧ ζ x = p

/-- The time `x` of the bank `s` is behind the joint, and the lap number there has the sign of the side `σ.opp`. -/
def Behind (d : Fusion) (s : Side) (x : ℝ) (σ : Side) : Prop :=
  (∃ p q χ κ ψ, Split d s p q χ κ ψ ∧ x ∈ Ioo p 1) ∧ ∃ x' ∈ Ioo (0 : ℝ) 1, (parentArm d s).part 0 x = ((joined d s).part 0 x').map (coverOut d.u) ∧
    σ.sign * lapOf ((joined d s).run x') < 0

/-- **Near the joint the opposite bank is the image of the bank after a late cut.** For a fusion on the right the tip comes to the copy one turn to the right, so the lap number is
positive, and the side of the contact is the left. -/
def MatchStep : Prop := ∀ (K : ℝ) (w : Word) (u : ℂ), narrow K → w.branching K → u ∈ H → ∀ᵐ g ∂w.field K, let d := fusedAt K w g u
  ∃ t₀ < Fusion.time d, ∀ t > t₀, ∀ d' c O, Cutting d t d' c O → Facts d' → ∀ p q χ κ ψ, Split d (opc d) p q χ κ ψ →
    ∃ x y, Touch d d' c p x y ∧ Behind d' (opc d) x (opc d)

/-- **The stage at a real point behind the joint**, for the bare word, with its side. -/
def SideStep : Prop := ∀ K : ℝ, narrow K → ∀ E : Set (Word × (Stage × HField)), MeasurableSet E →
  (∀ w : Word, w.ready → ∀ᵐ p ∂coupled (dual K) w, (w, p) ∈ E) → ∀ v ∈ H, ∀ᵐ h ∂Word.bare.field K, let d := fusedAt K .bare h v
    ∀ (s σ : Side) (x y : ℝ), Behind d s x σ → (parentArm d s).run x = realPt y →
      HasStage E (dual K) s σ (centeredOut (dual K) h) (parentArm d s) x y

/-- Near `y` the chart of the cut carries the reals along the listed ray `i` of the colour of the fusion, to the other side (as `N65_4Fin.WallAt`). -/
def WallFor (d : Fusion) (c : OneCut) (y : ℝ) (i : ℕ) : Prop :=
  ∃ δ > 0, ∃ b : ℝ → ℝ, (lray d (Fusion.side d) i).localArc (b y) ∧ ContinuousOn b (Ioo (y - δ) (y + δ)) ∧
    StrictMonoOn (fun x => (opc d).sign * b x) (Ioo (y - δ) (y + δ)) ∧
    ∀ x ∈ Ioo (y - δ) (y + δ), pt ((lray d (Fusion.side d) i).pos (b x)) = Fo c (realPt x)

/-- **The old matching bank is a wall in the chart of a late cut** (B3). -/
def WallStep : Prop := ∀ (K : ℝ) (w : Word) (u : ℂ), narrow K → w.branching K → u ∈ H → ∀ᵐ g ∂w.field K, let d := fusedAt K w g u
  ∃ t₀ < Fusion.time d, ∀ t > t₀, ∀ d' c O, Cutting d t d' c O → Facts d' → ∀ p q χ κ ψ, Split d (opc d) p q χ κ ψ → ∀ x y, Touch d d' c p x y →
    (parentArm d (opc d)).run p ∈ half → ∃ i, planeList i ∈ H ∧ WallFor d c y i

/-- The contact rule for the samples in `E` at the walls and the rays of the list `z`. -/
def Holds (E : Set (Word × (Stage × HField))) (d : Fusion) (z : ℕ → ℂ) : Prop :=
  ∀ (i j : ℕ) (s : Side), planeList i ∈ H → ∀ w X G, (w, (X, G)) ∈ E →
    let b := Passage.ray hWin (z j) (halfRay (dual d.K) s.θ (originalSteps d) (z j) (originalField d)) (dual d.K) s.θ
    ∀ R q x₀ t s' ρ σ, Faced (dual d.K) s.θ (originalField d) w X G (lray d (Fusion.side d) i) b R q x₀ t s' ρ σ →
      ∃ r ∈ Ioo t 1, ∃ τ, τ t = σ t ∧ Carried R X.path b t r τ

/-- **The contact rule at the joint** (B4, deterministic). -/
def PortStep : Prop := ∀ (d d' : Fusion) (t : ℝ≥0) (c : OneCut) (O : Set ℂ) (E : Set (Word × (Stage × HField))) (z : ℕ → ℂ) (p x y : ℝ) (i : ℕ),
  d.u ∈ H → narrow d.K → Cutting d t d' c O → (∀ e ∈ E, e.1.ready ∧ e.2.1.path.trace ⊆ closure half) → Holds E d z →
    (∀ j, N28_2Fin.Fine (around hWin (z j)) (halfRay (dual d.K) (opc d).θ (originalSteps d) (z j) (originalField d))) →
    x ∈ Ioo (0 : ℝ) 1 → Touch d d' c p x y → HasStage E (dual d.K) (opc d) (opc d) (centeredOut (dual d.K) d'.g) (parentArm d' (opc d)) x y →
    planeList i ∈ H → WallFor d c y i → (parentArm d (opc d)).run p ∈ half → KeepsAt d.K d.w z (opc d) d.g (parentArm d (opc d)) p

/-- **Common arcs go on at the joint.** -/
def KeepJoint : Prop := ∀ (K : ℝ) (w : Word) (u : ℂ), narrow K → w.branching K → u ∈ H → ∀ z : ℕ → ℂ, denseList hWin z → ∀ᵐ g ∂w.field K,
  let d := fusedAt K w g u
  ∀ p q χ κ ψ, Split d (opc d) p q χ κ ψ → (parentArm d (opc d)).run p ∈ half → KeepsAt K w z (opc d) g (parentArm d (opc d)) p

/-- **A listed ray comes to the joint and goes on** (B5). -/
def RunStep : Prop := KeepJoint → CrossStep .left

/-! ### The assembly -/

/-- **The contact rule for all walls and all rays of a list**, almost surely. -/
theorem holds_ae {K : ℝ} {w : Word} (u : ℂ) (hK : narrow K) {z : ℕ → ℂ} (hz : denseList hWin z) {E : Set (Word × (Stage × HField))}
    (hH : ∀ {Ω ι : Type} [MeasurableSpace Ω] [Countable ι] (B : Background) (P : Measure Ω) (z : ι → ℂ) (θ : ι → ℝ) (h : Ω → Fld B.U) (γ : Ω → ι → Ray),
      SameField B (dual K) P z θ h γ → ∀ᵐ x ∂P, ∀ i j, ∀ w X G, (w, (X, G)) ∈ E →
        let a := Passage.ray B.U (z i) (γ x i) (dual K) (θ i)
        let b := Passage.ray B.U (z j) (γ x j) (dual K) (θ j)
        ∀ R q x₀ t s ρ σ, Faced (dual K) (θ j) (h x) w X G a b R q x₀ t s ρ σ → ∃ r ∈ Ioo t 1, ∃ τ, τ t = σ t ∧ Carried R X.path b t r τ) :
    ∀ᵐ g ∂w.field K, Holds E (fusedAt K w g u) z := by
  have hk := N47_2Fin.dual_flowing hK.1
  have hb := N47_2Fin.outerSteps_valid K w
  obtain ⟨n, hn, hn'⟩ := exists_list
  let Z : (ℕ ⊕ ℕ) × Side → ℂ := fun i => Sum.elim (fun j => planeList (n j)) z i.1
  obtain ⟨-, h1, h2, h3, -⟩ := N43_4Fin.same_field (θ := 0) hk hb hn
  have hSF : SameField (.proper hWin (w.outerSteps K).mean) (dual K) (w.outerSteps K).law Z (fun i => i.2.θ) id
      fun h i => halfRay (dual K) i.2.θ (w.outerSteps K) (Z i) h := ⟨hk, h1, h2, h3, fun i => by
    rcases i with ⟨j | j, e⟩
    · exact (N43_4Fin.same_field (θ := e.θ) hk hb hn).2.2.2.2 j
    · exact (N43_4Fin.same_field (θ := e.θ) hk hb hz).2.2.2.2 j⟩
  have h4 := hH _ _ _ _ _ _ hSF
  rw [← N56_9Fin.out_law] at h4
  filter_upwards [ae_of_ae_map (N56_9Fin.meas_out (dual K)).aemeasurable h4] with g a1 i j s hi w' X G hE
  have h5 := a1 (Sum.inl i, Fusion.side (fusedAt K w g u)) (Sum.inr j, s) w' X G hE
  simp only [Z, Sum.elim_inl, Sum.elim_inr, hn' i hi] at h5
  exact h5

/-- **Common arcs go on at the joint**, from the steps. -/
theorem keepJoint_of (hi : N66_3Fin.Inp) (h1 : CutStep) (h2 : MatchStep) (h3 : SideStep) (h4 : WallStep) (h5 : PortStep) : KeepJoint := by
  intro K w u hK hw hu z hz
  obtain ⟨E, hE, hEf, hEr, hH⟩ := N65_4Fin.hold_good (N47_2Fin.dual_flowing hK.1)
  filter_upwards [h1 K w u hK hw hu (fun v h => Facts (fusedAt K .bare h v) ∧ ∀ (s σ : Side) (x y : ℝ), Behind (fusedAt K .bare h v) s x σ →
      (parentArm (fusedAt K .bare h v) s).run x = realPt y → HasStage E (dual K) s σ (centeredOut (dual K) h) (parentArm (fusedAt K .bare h v) s) x y)
      fun v hv => ((N65_4Fin.facts_ae hi hK (N36_2Fin.bare_branching hK.1) hv).mono fun _ h => h.1).and (h3 K hK E hE hEf v hv),
    h2 K w u hK hw hu, h4 K w u hK hw hu, holds_ae u hK hz hH, N65_4Fin.rayStep K w hK hw z hz] with g a1 ⟨t₂, b2, a2⟩ ⟨t₄, b4, a4⟩ a5 a6
  intro d p q χ κ ψ hS hin
  obtain ⟨t, ht, v, h, c, O, ⟨hF, hside⟩, hC⟩ := a1 (max t₂ t₄) (max_lt b2 b4)
  obtain ⟨x, y, hT, hB⟩ := a2 t ((le_max_left _ _).trans_lt ht) _ c O hC hF p q χ κ ψ hS
  obtain ⟨i, hi', hW⟩ := a4 t ((le_max_right _ _).trans_lt ht) _ c O hC hF p q χ κ ψ hS x y hT hin
  obtain ⟨p', q', χ', κ', ψ', hS', hx⟩ := hB.1
  exact h5 d _ t c O E z p x y i hu hK hC (fun e he => hEr e he) a5 (fun j => (a6.good j _).1.1) ⟨hS'.mem.1.trans hx.1, hx.2⟩ hT (hside _ _ x y hB hT.real) hi' hW hin

/-- **The assembly**: the crossing at the new birth lift from the steps. -/
theorem crossLeft_of_cuts (hi : N66_3Fin.Inp) (h1 : CutStep) (h2 : MatchStep) (h3 : SideStep) (h4 : WallStep) (h5 : PortStep) (h6 : RunStep) :
    CrossStep .left := h6 (keepJoint_of hi h1 h2 h3 h4 h5)

end IGBlueprint.Lib.N65_3Fin
