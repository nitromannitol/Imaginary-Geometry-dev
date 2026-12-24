import IGBlueprint.Lib.N11_4Rdd2Mid

/-! # Node 11.4: `LivePart`, the four parts of the density on a larger set of walks

`live` holds the walks between whose shields the redrawn chord charges the test. `liveS` holds the walks of the test which have the RECORD
of a live walk. That the two are the same is `LivePart`, up to the measurable set.

`DepPart`, `MidPartA`, `ArrPart`, `JoinPart` speak of the walks in `live`. Here are the same words with `liveS` for `live` (`DepPartS`,
`MidPartS`, `ArrPartS`, `JoinPartS`). They give the old ones (`DepPartS.dep`, ...), as `live ⊆ liveS`, and they give `LivePart`
(`N11_4RdlRoot`): so nothing else is to be proved for it. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Rdl
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4ProtectedStroke IGBlueprint.Lib.N11_4Rdd2

/-- The walks of the test with the record of a live walk. -/
def liveS {A : Scheme} (C : Copy A) (p : Profile) (k L D : ℝ) : Set Walks :=
  {w | w ∈ C.wTest p L D ∧ ∃ w' ∈ live C p k L D, (recEnds C p L D w').1 = (recEnds C p L D w).1}

theorem live_sub {A : Scheme} (C : Copy A) (p : Profile) (k L D : ℝ) : live C p k L D ⊆ liveS C p k L D :=
  fun w hw => ⟨hw.1, w, hw, rfl⟩

/-! ### The words with a set `W` of walks for `live` -/

structure DepHoldsOn {A : Scheme} (W : Set Walks) (Q : DepData) (C : Copy A) (p : Profile) (k L D : ℝ) (J₀ : Junction) (D₀ M : ℝ) :
    Prop where
  finBase : IsFiniteMeasure ((box₀ J₀).base k)
  bdd : ∀ z, |Q.g z| ≤ M
  mass : ∀ z, Q.E z univ ≤ 1
  low : ∀ w ∈ W, ∀ᵐ q ∂(box₀ J₀).base k, 1/M ≤ (Q.E (recEnds C p L D w, q)).real univ
  adm : ∀ w ∈ W, ∀ᵐ x ∂(box₀ J₀).base k ⊗ₘ Q.E.comap (Prod.mk (recEnds C p L D w)) measurable_prodMk_left,
    (box₀ J₀).box.crossing (BoxData.frontOf x) = x.1 ∧ (box₀ J₀).box.toV (BoxData.frontOf x) = x.2.1.rev
  law : ∀ w ∈ W, frLaw k p J₀ D₀ w =
    (weight ((box₀ J₀).base k ⊗ₘ Q.E.comap (Prod.mk (recEnds C p L D w)) measurable_prodMk_left)
      fun x => Real.exp (Q.g (recEnds C p L D w, x))).map BoxData.frontOf

def DepNearOn {A : Scheme} (W : Set Walks) (Q : DepData) (C : Copy A) (p : Profile) (k L D : ℝ) (J₀ : Junction) (R ε : ℝ) : Prop :=
  ∀ w ∈ W, ∀ w' ∈ W, (recEnds C p L D w).2 = (recEnds C p L D w').2 →
    matchWalks C p L D R (recEnds C p L D w).1 (recEnds C p L D w').1 →
    (∀ q, Q.E (recEnds C p L D w, q) = Q.E (recEnds C p L D w', q)) ∧
    ∀ᵐ x ∂(box₀ J₀).base k ⊗ₘ Q.E.comap (Prod.mk (recEnds C p L D w)) measurable_prodMk_left,
      |Q.g (recEnds C p L D w, x) - Q.g (recEnds C p L D w', x)| ≤ ε

structure MidHoldsOn {A : Scheme} (W : Set Walks) (Q : MidDataA) (C : Copy A) (p : Profile) (k L D : ℝ) (J₀ J₁ : Junction)
    (D₀ D₁ M : ℝ) : Prop where
  bdd : ∀ z ∈ Q.G, |Q.g z| ≤ M
  law : ∀ w ∈ W, ∀ᵐ u ∂frLaw k p J₀ D₀ w,
    midLaw k p J₀ J₁ D₀ D₁ w u = weight (Q.R ((recEnds C p L D w).1, (box₀ J₀).box.crossing u))
      fun m => Real.exp (Q.g ((recEnds C p L D w, u), m))
  full : ∀ w ∈ W, ∀ᵐ u ∂frLaw k p J₀ D₀ w,
    ∀ᵐ m ∂Q.R ((recEnds C p L D w).1, (box₀ J₀).box.crossing u), ((recEnds C p L D w, u), m) ∈ Q.G

structure ArrHoldsOn {A : Scheme} (W : Set Walks) (Q : ArrData) (C : Copy A) (p : Profile) (k L D : ℝ) (J₀ J₁ : Junction)
    (D₀ D₁ M : ℝ) : Prop where
  bdd : ∀ z, |Q.g z| ≤ M
  mass : ∀ z, Q.E z univ ≤ 1
  law : ∀ w ∈ W, ∀ᵐ u ∂frLaw k p J₀ D₀ w, ∀ᵐ m ∂midLaw k p J₀ J₁ D₀ D₁ w u,
    ((recEnds C p L D w, u), m) ∈ Q.T ∧
    1/M ≤ (Q.E (recEnds C p L D w, ((box₀ J₀).box.crossing u, m))).real univ ∧
    arrLaw k p J₀ J₁ D₀ D₁ w u m = weight (Q.E (recEnds C p L D w, ((box₀ J₀).box.crossing u, m)))
      fun c => Real.exp (Q.g (((recEnds C p L D w, u), m), c))

/-! ### The four parts on `liveS` -/

section
variable (Adm : Profile → ℝ → Scheme → Prop) (k : ℝ) (p : Profile)

def DepPartS : Prop :=
  ∀ᶠ L : ℝ in atTop, ∀ A : Scheme, Adm p L A → ∀ J₀ J₁ : Junction, Based p L A J₀ J₁ →
    ∃ (M Dm : ℝ) (Q : Copy A → ℝ → DepData), 0 < M ∧
      (∀ (C : Copy A) (D D₀ D₁ : ℝ), Dm ≤ D → Tied p L J₀ J₁ C D D₀ D₁ →
        DepHoldsOn (liveS C p k L D) (Q C D) C p k L D J₀ D₀ M) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ R : ℝ in atTop, ∀ (C : Copy A) (D D₀ D₁ : ℝ), Dm ≤ D → Tied p L J₀ J₁ C D D₀ D₁ →
        p.clearEnds (D - 2*R) → DepNearOn (liveS C p k L D) (Q C D) C p k L D J₀ R ε

def MidPartS : Prop :=
  ∀ᶠ L : ℝ in atTop, ∀ A : Scheme, Adm p L A → ∀ J₀ J₁ : Junction, Based p L A J₀ J₁ →
    ∃ (M Dm : ℝ) (Q : Copy A → ℝ → MidDataA), 0 < M ∧
      (∀ (C : Copy A) (D D₀ D₁ : ℝ), Dm ≤ D → Tied p L J₀ J₁ C D D₀ D₁ →
        MidHoldsOn (liveS C p k L D) (Q C D) C p k L D J₀ J₁ D₀ D₁ M) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ R : ℝ in atTop, ∀ (C : Copy A) (D D₀ D₁ : ℝ), Dm ≤ D → Tied p L J₀ J₁ C D D₀ D₁ →
        p.clearEnds (D - 2*R) → MidNearA (Q C D) C p L D J₀ D₀ R ε

def ArrPartS : Prop :=
  ∀ᶠ L : ℝ in atTop, ∀ A : Scheme, Adm p L A → ∀ J₀ J₁ : Junction, Based p L A J₀ J₁ →
    ∃ (M Dm : ℝ) (Q : Copy A → ℝ → ArrData), 0 < M ∧
      (∀ (C : Copy A) (D D₀ D₁ : ℝ), Dm ≤ D → Tied p L J₀ J₁ C D D₀ D₁ →
        ArrHoldsOn (liveS C p k L D) (Q C D) C p k L D J₀ J₁ D₀ D₁ M) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ R : ℝ in atTop, ∀ (C : Copy A) (D D₀ D₁ : ℝ), Dm ≤ D → Tied p L J₀ J₁ C D D₀ D₁ →
        p.clearEnds (D - 2*R) → ArrNear (Q C D) C p L D J₀ D₀ R ε

def JoinPartS : Prop :=
  ∀ᶠ L : ℝ in atTop, ∀ A : Scheme, Adm p L A → ∀ J₀ J₁ : Junction, Based p L A J₀ J₁ →
    ∃ (Dm R₀ : ℝ) (Q : Copy A → ℝ → JoinData), ∀ (C : Copy A) (D D₀ D₁ : ℝ), Dm ≤ D → Tied p L J₀ J₁ C D D₀ D₁ →
      (∀ w ∈ liveS C p k L D, JoinHolds (Q C D) C p k L D J₀ J₁ D₀ D₁ w) ∧ ∀ R : ℝ, R₀ ≤ R → JoinNear (Q C D) C L D R

end

/-! ### They give the old parts -/

variable {Adm : Profile → ℝ → Scheme → Prop} {k : ℝ} {p : Profile}

theorem DepPartS.dep (h : DepPartS Adm k p) : DepPart Adm k p := by
  filter_upwards [h] with L h A hA J₀ J₁ hB
  obtain ⟨M, Dm, Q, hM, H, N⟩ := h A hA J₀ J₁ hB
  refine ⟨M, Dm, Q, hM, fun C D D₀ D₁ hD ht => ?_, fun ε hε => (N ε hε).mono fun R hR C D D₀ D₁ hD ht hc w hw w' hw' =>
    hR C D D₀ D₁ hD ht hc w (live_sub _ _ _ _ _ hw) w' (live_sub _ _ _ _ _ hw')⟩
  obtain ⟨a, b, c, d, e, f⟩ := H C D D₀ D₁ hD ht
  exact ⟨a, b, c, fun w hw => d w (live_sub _ _ _ _ _ hw), fun w hw => e w (live_sub _ _ _ _ _ hw),
    fun w hw => f w (live_sub _ _ _ _ _ hw)⟩

theorem MidPartS.mid (h : MidPartS Adm k p) : MidPartA Adm k p := by
  filter_upwards [h] with L h A hA J₀ J₁ hB
  obtain ⟨M, Dm, Q, hM, H, N⟩ := h A hA J₀ J₁ hB
  refine ⟨M, Dm, Q, hM, fun C D D₀ D₁ hD ht => ?_, N⟩
  obtain ⟨a, b, c⟩ := H C D D₀ D₁ hD ht
  exact ⟨a, fun w hw => b w (live_sub _ _ _ _ _ hw), fun w hw => c w (live_sub _ _ _ _ _ hw)⟩

theorem ArrPartS.arr (h : ArrPartS Adm k p) : ArrPart Adm k p := by
  filter_upwards [h] with L h A hA J₀ J₁ hB
  obtain ⟨M, Dm, Q, hM, H, N⟩ := h A hA J₀ J₁ hB
  refine ⟨M, Dm, Q, hM, fun C D D₀ D₁ hD ht => ?_, N⟩
  obtain ⟨a, b, c⟩ := H C D D₀ D₁ hD ht
  exact ⟨a, b, fun w hw => c w (live_sub _ _ _ _ _ hw)⟩

theorem JoinPartS.join (h : JoinPartS Adm k p) : JoinPart Adm k p := by
  filter_upwards [h] with L h A hA J₀ J₁ hB
  obtain ⟨Dm, R₀, Q, H⟩ := h A hA J₀ J₁ hB
  exact ⟨Dm, R₀, Q, fun C D D₀ D₁ hD ht => ⟨fun w hw => (H C D D₀ D₁ hD ht).1 w (live_sub _ _ _ _ _ hw), (H C D D₀ D₁ hD ht).2⟩⟩

end IGBlueprint.Lib.N11_4Rdl
