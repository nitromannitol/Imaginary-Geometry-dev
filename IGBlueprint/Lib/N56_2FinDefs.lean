import IGBlueprint.Lib.Stm56_2
import IGBlueprint.S56OrderData
import IGBlueprint.Lib.N55_1FinDefs
import IGBlueprint.Lib.N46_3FinDefs

/-!
# Node 56.2: chronological order at a mixed contact: the statement and its steps

`Shared56_2` is the text of the node; it and all definitions below it are the same on the shared main. No open input is used: neither 53.1 nor
55.1 is needed.

Let `a`, `c` be the lower and the upper wall of the band and `X` the strip path. The sheet `i` of the band is seen at the point `deck (-i) z`.

The steps; each of them stands alone:
* `DataStep`: what is used of almost every field (`Dat`).
* `DiskStep` (deterministic): the disk map of the past of a valid lift, continuous on the closed disk, and the future seen in the disk.
* `AccessStep` (deterministic): a disk map has one boundary value along the image of a half disk.
* `OrderStep` (deterministic): the visits of the sheets. Common points of the upper wall and the next lower wall come in the same order on both, and
  the strip path runs along both walls backwards; so the direction of the first step is the direction of all steps.
* `WallStep` (deterministic): the traced wall and the open half-neighborhood on the side of the later sheets.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N56_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_1 (upSet downSet)
open IGBlueprint.Lib.N55_1Fin (Bd wa wc)

/-- The statement of the node. -/
def Shared56_2 : Prop := ∀ (K : ℝ) (p : Seed), narrow K → p.sector K → p.r ∈ Ioo (period p.q/2) (2*lam K) →
  ∀ᵐ h ∂wpField p.r, orderedBands p (sectorWalls p h.rep) (lowStrip K p h.rep)

/-- The text of the frozen node. -/
theorem frozen (H : Shared56_2) : IGBlueprint.Lib.Stm.n56_2 := H

/-- **What is used of one field.** -/
structure Dat (a c : Passage) (X : Curve) : Prop where
  str : N48_4Fin.Str a c
  ends : N46_3Fin.Ends X
  val : (N46_3Fin.lin X).valid
  band : ∀ s ∈ Ioo (0:ℝ) 1, ∀ u, X.run s = packed u → u ∈ Bd a c
  once : ∀ (u : ℂ) (F : Finset ℤ), (∀ n, n ∈ F ↔ deck n u ∈ Bd a c) → 2 ≤ F.card → ∀ n ∈ F, X.visits (packed (deck n u)) = 1
  bka : BackwardsOn X a.packedLine
  bkc : BackwardsOn X c.packedLine
  off : ∀ s t : ℝ, 0 ≤ s → s < t → t ≤ 1 → ∃ q ∈ Ioo s t, ∃ u, X.run q = packed u ∧ u ∈ upSet a.pos ∩ downSet c.pos

/-- The sheets of the band at a point. -/
def Sh (a c : Passage) (z : ℂ) : Set ℤ := {i | deck (-i) z ∈ Bd a c}

/-- The first visit on the sheet `i`. -/
def Tm (X : Curve) (z : ℂ) (i : ℤ) : ℝ := X.firstTime {packed (deck (-i) z)}

/-- The projected path. -/
def Yp (X : Curve) : ℝ → Sph := expPacked ∘ X.run

/-- **Step 1.** -/
def DataStep : Prop := ∀ (K : ℝ) (p : Seed), narrow K → p.sector K → period p.q / 2 < p.r →
  ∀ᵐ h ∂wpField p.r, Dat (wa p h.rep) (wc p h.rep) (lowStrip K p h.rep)

/-- **Step 2. The disk map of the past, and the future in the disk.** -/
def DiskStep : Prop := ∀ X : Curve, N46_3Fin.Ends X → (N46_3Fin.lin X).valid → ∀ t ∈ Ioo (0:ℝ) 1,
  ∃ (f : SphereMap) (u : ℝ → Sph), Extended f disc (zeroComponent (Yp X '' Icc 0 t)) ∧ f (pt 0) = pt 0 ∧
    ContinuousOn u (Icc t 1) ∧ MapsTo u (Icc t 1) (closure disc) ∧ ∀ s ∈ Icc t 1, f (u s) = Yp X s

/-- **Step 3. One boundary value along a half disk.** -/
def AccessStep : Prop := ∀ (f : SphereMap) (U : Region) (x : Sph) (φ : ℂ → Sph) (ε : ℝ), 0 < ε → Extended f disc U →
  ContinuousOn φ (H ∩ Metric.ball 0 ε) → MapsTo φ (H ∩ Metric.ball 0 ε) U → Tendsto φ (𝓝[H] 0) (𝓝 x) → x ∉ U →
    ∃ v ∈ unitCircle, f v = x ∧ Tendsto (InverseOn f disc ∘ φ) (𝓝[H] 0) (𝓝 v)

/-- What is proved of the visits. -/
structure Ord (a c : Passage) (X : Curve) (z : ℂ) : Prop where
  fin : (Sh a c z).Finite
  con : OrdConnected (Sh a c z)
  one : ∀ i ∈ Sh a c z, X.times (packed (deck (-i) z)) = {Tm X z i}
  img : Tm X z '' Sh a c z = {q ∈ unitInterval | Yp X q = pt (Complex.exp z)}
  mono : StrictMonoOn (Tm X z) (Sh a c z) ∨ StrictAntiOn (Tm X z) (Sh a c z)

/-- **Step 4. The order of the visits.** -/
def OrderStep : Prop := ∀ (a c : Passage) (X : Curve) (z : ℂ), Dat a c X → (Sh a c z).Nontrivial → Ord a c X z

/-- **Step 5. The wall between two visits.** -/
def WallStep : Prop := DiskStep → AccessStep → ∀ (a c : Passage) (X : Curve) (z : ℂ), Dat a c X → (Sh a c z).Nontrivial → Ord a c X z →
  ∀ i ∈ Sh a c z, ∀ j ∈ Sh a c z, |j - i| = 1 → ∀ t ∈ Ioo (Tm X z i) (Tm X z j), pastWall X z (if i < j then c else a) i (decide (i < j)) t

theorem deck_neg_iff {i : ℤ} {z : ℂ} {A : Set ℂ} : z ∈ deck i '' A ↔ deck (-i) z ∈ A := by
  constructor
  · rintro ⟨u, hu, rfl⟩
    have : deck (-i) (deck i u) = u := by unfold deck; push_cast; ring
    rwa [this]
  · exact fun h => ⟨_, h, by unfold deck; push_cast; ring⟩

/-- The incident bands are the sheets. -/
theorem bands_eq {p : Seed} {g : PlaneField} (S : N48_4Fin.Str (wa p g) (wc p g)) (z : ℂ) :
    incidentBands p (sectorWalls p g) z = Sh (wa p g) (wc p g) z := by
  ext i
  show z ∈ deck i '' _ ↔ _
  rw [deck_neg_iff]
  exact and_congr (N29_5Fin.mem_closure_upSet S.la) (N29_5Fin.mem_closure_downSet S.lc)

/-- **The assembly.** -/
theorem n56_2_of_steps (s1 : DataStep) (s2 : DiskStep) (s3 : AccessStep) (s4 : OrderStep) (s5 : WallStep) : Shared56_2 := by
  intro K p hK hp hr
  filter_upwards [s1 K p hK hp hr.1] with h D z I Z T Y hI
  have e : I = Sh (wa p h.rep) (wc p h.rep) z := bands_eq D.str z
  rw [e] at hI ⊢
  have O := s4 _ _ _ z D hI
  exact ⟨O.fin, O.con, O.one, O.img, O.mono, s5 s2 s3 _ _ _ z D hI O⟩

end IGBlueprint.Lib.N56_2Fin
