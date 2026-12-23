import IGBlueprint.S68OrderData
import IGBlueprint.LowStopsData
import IGBlueprint.Lib.N67_2FinDefs
import IGBlueprint.Lib.N29_13FinGap
import IGBlueprint.Lib.N44_1FinCod
import IGBlueprint.Lib.N51_3FinPlc

/-!
# Node 68.3: the statement, and the inputs

`Statement R` is the 68.3 of the shared main (`S68Order.lean`, `S68OrderData.lean`, `LowStopsData.lean`) over the functions of `Lib` which read their
`radialTarget`. As in 67.2 the rooted filling `R` is an argument: `R = rootFill` gives the
statement (`treeFill_typed`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N68_3Fin

open IGBlueprint IGBlueprint.Lib
export IGBlueprint (stoppedPrecedes stoppedFilling)
export IGBlueprint (boundaryTree)
export IGBlueprint.BoundaryTree (decodes)
export IGBlueprint (targetBranch jordanFilling)
export IGBlueprint.BoundaryTree (position)
export IGBlueprint.Lib.N56_9Fin (properShape geometricBanks stoppedArm stoppingLaw stopsExchange)
export IGBlueprint.Lib.N67_2Fin (Rooting block inserted)
export IGBlueprint.Lib.N67_2Fin (stoppedLoop exteriorClose)

/-! ### The statement -/

section Rep

def tourInsertions (R : Rooting) (K : ℝ) (w : Word) (g : HField) (e : BoundaryList) (z : SeedList) (X : Curve) :=
  let B := boundaryTree K w e g
  let D := fusedAt K w g ∘ z
  ∃ (Z : Curve) (v : Curve → ℝ) (T : ℝ → ℝ),
    let t := position B v ∘ D
    B.tours e Z v ∧ erasureClock T ∧ closure (range t) = unitInterval ∧
    (∀ i j, t i = t j ↔ Fusion.cell (D i) = Fusion.cell (D j)) ∧
    (∀ i, let d := D i
          decodes B d ∧ inserted R d X ∧ Z.run (t i) = (Fusion.past d).finish ∧
            ∀ s ∈ unitInterval, T s = t i ↔ s ∈ Icc (X.firstIn (Fusion.cell d)) (X.lastIn (Fusion.cell d))) ∧
    (∀ s ∈ unitInterval, ¬flatInterior T s → X.run s = Z.run (T s)) ∧
    ∀ s ∈ unitInterval, ∀ r ∈ unitInterval, s < r → T s = T r → T s ∈ range t

def toursBoundary (R : Rooting) (K : ℝ) (w : Word) (G : HGraph) :=
  jordanFilling K w G ∧ ∀ e : BoundaryList, e.good → ∀ z, inHalf z → ∀ᵐ g ∂w.field K, tourInsertions R K w g e z (G g)

def treeFill (R : Rooting) (K : ℝ) (w : Word) := Classical.epsilon (toursBoundary R K w)

/-- For `R = rootFill` this is the function of 51.3. -/
theorem treeFill_typed : treeFill N49_2Fin.rootFill = N51_3Fin.treeFill := rfl

/-- **68.3**. -/
def Statement (R : Rooting) : Prop := ∀ (K : ℝ) (w : Word) (_hK : narrow K) (_hw : w.stoppedProfile K),
    stoppedFilling K w (treeFill R K w) ∧
    (∀ G, stoppedFilling K w G → G =ᵐ[w.field K] treeFill R K w) ∧
    HasLawOn (w.field K) (exchangeSigned K) ((w.complement K).field K) ∧
    ∀ᵐ g ∂w.field K, ((treeFill R K w g).rev.map exchange) = treeFill R K (w.complement K) (exchangeSigned K g)

/-! ### The inputs -/

/-- The first clause of **51.3**. -/
def Open51_3 (R : Rooting) : Prop := ∀ (K : ℝ) (w : Word) (_hK : narrow K) (_hw : w.twoEnded K), toursBoundary R K w (treeFill R K w)

end Rep

/-! ### The steps -/

section Steps

/-- Every closing of the two arms at `u` winds `n` times about `p`. -/
def Idx (K : ℝ) (w : Word) (g : HField) (p u : ℂ) (n : ℤ) : Prop := ∀ E, exteriorClose K w u g E → (stoppedLoop K w u g E).winds p n

/-- `p` is in the projected band of `u`. -/
def Occ (K : ℝ) (w : Word) (g : HField) (p u : ℂ) : Prop := pt p ∈ coverIn u '' (geometricBanks K w u g).occupied

/-- **The stop of a bank is its first real point on the opening sheet of its side.** -/
def First (K : ℝ) (w : Word) (u : ℂ) (g : HField) : Prop := ∀ s : Side, ∀ τ ∈ Ioo (0 : ℝ) 1,
  stoppedArm K w u g s = ((geometricBanks K w u g s).part 0 τ).map (coverIn u) → ∀ t ∈ Ioo (0 : ℝ) 1, ∀ β y : ℝ,
    (geometricBanks K w u g s).run t = N57_2Fin.wp β → s.opp.sign * β ∈ Ioo 0 (2 * π) → coverIn u (N57_2Fin.wp β) = realPt y → 0 < s.opp.sign * y → τ ≤ t

/-- What the deterministic steps use at one field: `A` is the filling, `z` the list, `e` the boundary list. -/
structure Sit (R : Rooting) (K : ℝ) (w : Word) (g : HField) (e : BoundaryList) (z : SeedList) (A : Curve) : Prop where
  list : inHalf z
  labels : e.good
  tour : tourInsertions R K w g e z A
  cel : N51_3Fin.Cel K w g e z
  dense : A.denseVisits z
  good : ∀ i, N65_2Fin.Good (fusedAt K w g (z i))
  shape : ∀ i, properShape K w (z i) g (geometricBanks K w (z i) g)
  stop : ∀ i, stoppingLaw K w (z i) g
  away : ∀ i, pole ∉ coverIn (z i) '' (geometricBanks K w (z i) g).rim
  first : ∀ i, First K w (z i) g
  base : ∀ i, N64_5Fin.Base (fusedAt K w g (z i))
  glue : ∀ i, N64_5Fin.glue (fusedAt K w g (z i))
  past : ∀ i, N67_2Fin.rootedPast R (fusedAt K w g (z i))
  off : ∀ i j, i ≠ j → pt (z i) ∉ coverIn (z j) '' (geometricBanks K w (z j) g).rim ∧ pt (z i) ∉ (targetBranch K w (pt (z j)) g).trace

/-- The face of the past of `u` around `p` keeps an untouched boundary point. -/
def Collar (K : ℝ) (w : Word) (g : HField) (p u : ℂ) : Prop :=
  (Fusion.past (fusedAt K w g u)).collarAt ((Fusion.past (fusedAt K w g u)).atPoint p)

/-- **A closing exists.** -/
def CloseStep : Prop := ∀ (K : ℝ) (w : Word) (u : ℂ) (g : HField), stoppingLaw K w u g → ∃ E, exteriorClose K w u g E

/-- **The index is at least that of the band.** -/
def LowerStep : Prop := ∀ (K : ℝ) (w : Word) (u p : ℂ) (g : HField), u ∈ H → p ∈ H → N65_2Fin.Good (fusedAt K w g u) →
  properShape K w u g (geometricBanks K w u g) → stoppingLaw K w u g → pole ∉ coverIn u '' (geometricBanks K w u g).rim →
    pt p ∉ coverIn u '' (geometricBanks K w u g).rim →
    ∃ n : ℤ, (if Occ K w g p u then 1 else 0) ≤ n ∧ Idx K w g p u n

/-- **Exchange of the ends** turns the index `n` into `1 - n`. -/
def FlipStep : Prop := ∀ (K : ℝ) (w : Word) (u p : ℂ) (g : HField) (n : ℤ), u ∈ H → p ∈ H → properShape K w u g (geometricBanks K w u g) →
  stoppingLaw K w u g → pole ∉ coverIn u '' (geometricBanks K w u g).rim → pt p ∉ coverIn u '' (geometricBanks K w u g).rim → stopsExchange K w u g →
  (∀ s, pole ∉ (stoppedArm K (w.complement K) (localCoord exchange u) (exchangeSigned K g) s).trace) → Idx K w g p u n →
    Idx K (w.complement K) (exchangeSigned K g) (localCoord exchange p) (localCoord exchange u) (1 - n)

/-- **Two seeds in one cell**: the earlier one is in the band of the other. -/
def CellStep : Prop := ∀ (R : Rooting) (K : ℝ) (w : Word) (g : HField) (e : BoundaryList) (z : SeedList) (A : Curve), narrow K → Sit R K w g e z A →
  ∀ i j, i ≠ j → pt (z i) ∈ Fusion.cell (fusedAt K w g (z j)) → A.visitOrder z i j → Occ K w g (z i) (z j)

/-- **A seed in a face without a collar**, not in the cell of the other seed, is in its band. -/
def InnerStep : Prop := ∀ (R : Rooting) (K : ℝ) (w : Word) (g : HField) (e : BoundaryList) (z : SeedList) (A : Curve), narrow K → Sit R K w g e z A →
  ∀ i j, i ≠ j → pt (z i) ∉ Fusion.cell (fusedAt K w g (z j)) → ¬ Collar K w g (z i) (z j) → Occ K w g (z i) (z j)

/-- **An earlier seed in a face with a collar** has a positive index. -/
def CollarStep : Prop := ∀ (R : Rooting) (K : ℝ) (w : Word) (g : HField) (e : BoundaryList) (z : SeedList) (A : Curve), narrow K → Sit R K w g e z A →
  ∀ i j, i ≠ j → Collar K w g (z i) (z j) → A.visitOrder z i j → ∃ n : ℤ, 1 ≤ n ∧ Idx K w g (z i) (z j) n

/-- **Order and area fix the curve.** -/
def SameStep : Prop := ∀ (K : ℝ) (w : Word) (G G' : HGraph), narrow K → w.stoppedProfile K → jordanFilling K w G → jordanFilling K w G' →
  (∀ z, inHalf z → ∀ᵐ g ∂w.field K, ∀ i j, i ≠ j → ((G g).visitOrder z i j ↔ (G' g).visitOrder z i j)) → G =ᵐ[w.field K] G'

end Steps

/-! ### The index of a seed -/

theorem idx_unique {K : ℝ} {w : Word} {g : HField} {p u : ℂ} {n m : ℤ} (hC : ∃ E, exteriorClose K w u g E) (h1 : Idx K w g p u n) (h2 : Idx K w g p u m) :
    n = m := by
  obtain ⟨E, hE⟩ := hC
  obtain ⟨-, -, a, a1, a2, a3⟩ := h1 E hE
  obtain ⟨-, -, b, b1, b2, b3⟩ := h2 E hE
  obtain ⟨k, hk⟩ := N29_13Fin.lift_const isPreconnected_Icc ⟨0, by simp⟩ a1 b1 a2 b2
  have h3 := hk 1 (by simp)
  have h4 := hk 0 (by simp)
  have hpi : (0 : ℝ) < fullTurn := by unfold fullTurn; positivity
  have h5 : (n : ℝ) * fullTurn = m * fullTurn := by linarith
  exact_mod_cast mul_right_cancel₀ hpi.ne' h5

/-- If the index of `p` is known, `stoppedPrecedes` says that it is one. -/
theorem precedes_iff {K : ℝ} {w : Word} {g : HField} {p u : ℂ} {n : ℤ} (hC : ∃ E, exteriorClose K w u g E) (h : Idx K w g p u n) :
    stoppedPrecedes K w g p u ↔ n = 1 := by
  constructor
  · rintro ⟨E, hE, -, -, a, a1, a2, a3⟩
    obtain ⟨-, -, b, b1, b2, b3⟩ := h E hE
    obtain ⟨k, hk⟩ := N29_13Fin.lift_const isPreconnected_Icc ⟨0, by simp⟩ a1 b1 a2 b2
    have h3 := hk 1 (by simp)
    have h4 := hk 0 (by simp)
    have hpi : (0 : ℝ) < fullTurn := by unfold fullTurn; positivity
    have h5 : ((1 : ℤ) : ℝ) * fullTurn = n * fullTurn := by linarith
    exact_mod_cast (mul_right_cancel₀ hpi.ne' h5).symm
  · rintro rfl
    obtain ⟨E, hE⟩ := hC
    exact ⟨E, hE, h E hE⟩

variable {R : Rooting} {K : ℝ} {w : Word} {g : HField} {e : BoundaryList} {z : SeedList} {A : Curve}

/-- **An earlier seed has a positive index.** -/
theorem early_index (s2 : LowerStep) (s4 : CellStep) (s5 : InnerStep) (s6 : CollarStep) (hK : narrow K) (h : Sit R K w g e z A) {i j : ℕ} (hij : i ≠ j)
    (hlt : A.visitOrder z i j) : ∃ n : ℤ, 1 ≤ n ∧ Idx K w g (z i) (z j) n := by
  have hocc : Occ K w g (z i) (z j) → ∃ n : ℤ, 1 ≤ n ∧ Idx K w g (z i) (z j) n := fun ho => by
    obtain ⟨n, h1, h2⟩ := s2 K w (z j) (z i) g (h.good j).pos (h.good i).pos (h.good j) (h.shape j) (h.stop j) (h.away j) (h.off i j hij).1
    rw [ite_eq_left ho] at h1; exact ⟨n, h1, h2⟩
  by_cases h1 : pt (z i) ∈ Fusion.cell (fusedAt K w g (z j))
  · exact hocc (s4 R K w g e z A hK h i j hij h1 hlt)
  by_cases h2 : Collar K w g (z i) (z j)
  · exact s6 R K w g e z A hK h i j hij h2 hlt
  · exact hocc (s5 R K w g e z A hK h i j hij h1 h2)

theorem order_total (hA : A.denseVisits z) (hz : inHalf z) {i j : ℕ} (hij : i ≠ j) (h : ¬ A.visitOrder z i j) : A.visitOrder z j i := by
  refine lt_of_le_of_ne (not_lt.1 h) fun e => hij (hz.2 ?_)
  have h1 : A.run (A.firstTime {pt (z i)}) = pt (z i) := N44_1Fin.Cod.visit_run hA i
  have h2 : A.run (A.firstTime {pt (z j)}) = pt (z j) := N44_1Fin.Cod.visit_run hA j
  exact OnePoint.coe_injective (h1.symm.trans ((congrArg A.run e.symm).trans h2))

/-- **The order at one field**, from the steps for the word and for its complement. An earlier seed has the index one. In the exchanged field the index `n` becomes
`1 - n`, and it is not negative; so the two orders are opposite, and a later seed has the index zero. -/
theorem order_of (s1 : CloseStep) (s2 : LowerStep) (s3 : FlipStep) (s4 : CellStep) (s5 : InnerStep) (s6 : CollarStep) {e' : BoundaryList} {A' : Curve}
    (hK : narrow K) (h : Sit R K w g e z A) (h' : Sit R K (w.complement K) (exchangeSigned K g) e' (fun i => localCoord exchange (z i)) A')
    (hx : ∀ i, stopsExchange K w (z i) g)
    (hp : ∀ i s, pole ∉ (stoppedArm K (w.complement K) (localCoord exchange (z i)) (exchangeSigned K g) s).trace) {i j : ℕ} (hij : i ≠ j) :
    (A.visitOrder z i j ↔ stoppedPrecedes K w g (z i) (z j)) ∧ (A'.visitOrder (fun i => localCoord exchange (z i)) i j ↔ A.visitOrder z j i) := by
  have hC := fun j => s1 K w (z j) g (h.stop j)
  have key : ∀ i j, i ≠ j → ∃ n : ℤ, Idx K w g (z i) (z j) n ∧ (A.visitOrder z i j → n = 1) ∧
      (A'.visitOrder (fun i => localCoord exchange (z i)) i j → n = 0) := fun i j hij => by
    obtain ⟨n, h1, h2⟩ := s2 K w (z j) (z i) g (h.good j).pos (h.good i).pos (h.good j) (h.shape j) (h.stop j) (h.away j) (h.off i j hij).1
    obtain ⟨m, h3, h4⟩ := s2 K (w.complement K) _ _ _ (h'.good j).pos (h'.good i).pos (h'.good j) (h'.shape j) (h'.stop j) (h'.away j) (h'.off i j hij).1
    have hC' := s1 _ _ _ _ (h'.stop j)
    have h5 := s3 K w (z j) (z i) g n (h.good j).pos (h.good i).pos (h.shape j) (h.stop j) (h.away j) (h.off i j hij).1 (hx j) (hp j) h2
    have h6 : m = 1 - n := idx_unique hC' h4 h5
    have h7 : 0 ≤ n := le_trans (by split_ifs <;> simp) h1
    have h8 : 0 ≤ m := le_trans (by split_ifs <;> simp) h3
    refine ⟨n, h2, fun h9 => ?_, fun h9 => ?_⟩
    · obtain ⟨k, k1, k2⟩ := early_index s2 s4 s5 s6 hK h hij h9
      have := idx_unique (hC j) h2 k2; omega
    · obtain ⟨k, k1, k2⟩ := early_index s2 s4 s5 s6 hK h' hij h9
      have := idx_unique hC' h4 k2; omega
  obtain ⟨n, n1, n2, n3⟩ := key i j hij
  obtain ⟨m, m1, m2, m3⟩ := key j i hij.symm
  have t1 := order_total h.dense h.list hij
  have t2 := order_total h.dense h.list hij.symm
  have t3 := order_total h'.dense h'.list hij
  have t4 := order_total h'.dense h'.list hij.symm
  have a1 : A.visitOrder z i j → ¬ A.visitOrder z j i := fun a b => lt_asymm a b
  have k1 : A.visitOrder z j i → n = 0 := fun a => by
    by_contra hn
    have b1 : ¬ A'.visitOrder (fun i => localCoord exchange (z i)) i j := fun b => hn (n3 b)
    have := m3 (t3 b1)
    have := m2 a
    omega
  rw [precedes_iff (hC j) n1]
  refine ⟨⟨n2, fun a => ?_⟩, fun a => ?_, fun a => ?_⟩
  · by_contra hn
    have := k1 (t1 hn); omega
  · have b1 := n3 a
    exact t1 fun b => by have := n2 b; omega
  · by_contra hn
    have := m3 (t3 hn)
    have := m2 a
    omega

end IGBlueprint.Lib.N68_3Fin
