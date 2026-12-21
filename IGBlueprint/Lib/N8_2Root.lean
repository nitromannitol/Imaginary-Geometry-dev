import IGBlueprint.Lib.N8_2Wall
import IGBlueprint.Lib.N8_2Shield
import IGBlueprint.Lib.N8_2Pocket
import IGBlueprint.Lib.N8_2Half
import IGBlueprint.Lib.N8_2PocketTop
import IGBlueprint.Lib.N8_2Couple
import IGBlueprint.Lib.N8_2Prox

/-!
# Node 8.2: root assembly (C1 board draft, not compiled; precise interfaces of the open parts)

The conclusion of the frozen `n8_2` follows from the parts below.

* `TopCore k`: the analytic core (IG.tex 3263-3374, paragraphs C1-C6 of PLAN.md). For a valid wall
  `w` with `w.top < 0` and positions `c n → ∞` beyond its steps, the downward marginals of the
  directed walk laws of `w.changeTop (c n)` converge weakly in `Curve.fd` to that of `w`. Open; to
  be proven in N8_2Core* from the exact 7.3 / 8.1 premises, 9.2 via N10_1MarkedTail, 6.1 via
  N6_1Final/Koebe, and N8_2Kernel.
* `PocketTop M`: geometry of the incident left pocket of a middle arc. Wall positions read in it stay
  ordered and positive, and the top goes to the top: `r ↦ |p.realInv (-r)|` is strictly monotone,
  positive on `(0, ∞)` and tends to `∞`. Proved: `pocketTop` below (N8_2PocketTop.pocketTop_of_middle).
* `WalksInHalf k`: the directed walks of every valid wall lie in `closure half` almost surely. Derived
  from the exact 7.3 premise in N8_2Half (`walksInHalf_of_n73`); `n8_2_of_core` uses it.
* `ContinuousOn` of the incident chart: proved in N8_2Pocket, through the approved N6_6PocketSpec
  extraction.
* `CoupledTop k`: the coupling form of `TopCore k` (`topCore_of_coupled`, via N8_2Couple).
* `NearTop k`: the one-sided Lévy–Prokhorov form of `TopCore k` (`topCore_of_near`, via N8_2Prox,
  given the exact 7.3 premise for the probability of the laws). It is stable under mixtures over a
  common record, so it fits the proof's "resume by each conditional law given its matched record".
  Either `CoupledTop k` or `NearTop k` is the remaining analytic content.
* `PassesMeasurable k`: a.e. measurability of the pass pair. Lead 08:05Z (LEAD-MEASURABILITY-0805.md):
  it is discharged by N1's board draft `N7_3OnePass.aemeasurable_bothPasses hk hw`, as
  `fun _ hw => N7_3OnePass.aemeasurable_bothPasses hk hw`, once that draft is verified. Until then it
  stays an explicit premise.

`n8_2_of_parts` is the assembly. Its proof is complete relative to these named parts, with no other holes.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N8_2Root
open IGBlueprint IGBlueprint.Lib

/-- **The analytic core of 8.2** in pocket coordinates (open). -/
def TopCore (k : ℝ) : Prop :=
  ∀ (w : Wall) (c : ℕ → ℝ), w.valid → w.top < 0 → (∀ n, 0 < c n ∧ ∀ i, w.pos i < c n) →
    Tendsto c atTop atTop →
    WeakFor Curve.fd atTop (fun n => (directWalkLaw k .left (w.changeTop (c n))).map Prod.snd)
      ((directWalkLaw k .left w).map Prod.snd)

/-- **The coupling form of the analytic core** (open; IG.tex 3263-3374, C1-C6 of PLAN.md). For every
valid wall with negative top and positions tending to infinity beyond its steps, and every `δ > 0`,
the downward walks of the changed and the original wall admit, eventually in `n`, probability
couplings that are within `ρ + η₁ δ` in `Curve.fd` except with probability `η + η₀ δ`, where
`η₀, η₁ → 0` at `0⁺`. The errors in `δ` are the Girsanov cost of dropping drifts to width `δ`, the
discarded hulls and the inverse displacement; they are removed after `n → ∞`. -/
def CoupledTop (k : ℝ) : Prop :=
  ∀ (w : Wall) (c : ℕ → ℝ), w.valid → w.top < 0 → (∀ n, 0 < c n ∧ ∀ i, w.pos i < c n) →
    Tendsto c atTop atTop → ∃ η₀ η₁ : ℝ → ℝ, Tendsto η₀ (𝓝[>] 0) (𝓝 0) ∧
      Tendsto η₁ (𝓝[>] 0) (𝓝 0) ∧
      ∀ δ : ℝ, 0 < δ → ∀ ρ : ℝ, 0 < ρ → ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop,
        ∃ π : Measure (Curve × Curve), IsProbabilityMeasure π ∧
          π.map Prod.fst = (directWalkLaw k .left (w.changeTop (c n))).map Prod.snd ∧
          π.map Prod.snd = (directWalkLaw k .left w).map Prod.snd ∧
          π.real {p | ρ + η₁ δ ≤ Curve.fd p.1 p.2} ≤ η + η₀ δ

/-- The analytic core follows from its coupling form (N8_2Couple). -/
theorem topCore_of_coupled {k : ℝ} (h : CoupledTop k) : TopCore k := by
  intro w c hw ht hc hcl
  obtain ⟨η₀, η₁, h0, h1, hcp⟩ := h w c hw ht hc hcl
  exact N8_2Couple.weakFor_fd_of_coupling_approx η₀ η₁ h0 h1 hcp

/-- **The proximity form of the analytic core** (open): for every scale `ε > 0`, eventually in `n`,
the downward marginal of the changed wall is within `ε` of that of `w` in the one-sided
Lévy–Prokhorov sense. -/
def NearTop (k : ℝ) : Prop :=
  ∀ (w : Wall) (c : ℕ → ℝ), w.valid → w.top < 0 → (∀ n, 0 < c n ∧ ∀ i, w.pos i < c n) →
    Tendsto c atTop atTop → ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      N8_2Prox.Near ε (ENNReal.ofReal ε)
        ((directWalkLaw k .left (w.changeTop (c n))).map Prod.snd)
        ((directWalkLaw k .left w).map Prod.snd)

/-- The downward marginal of the directed walk law of a valid wall is a probability law (7.3). -/
theorem isProb_down (h73 : N8_2Half.N73) {k : ℝ} (hk : ordinary k) {v : Wall} (hv : v.valid) :
    IsProbabilityMeasure ((directWalkLaw k .left v).map Prod.snd) := by
  haveI : IsProbabilityMeasure ((passWord k .left v).field k) := (h73 k .left v hk hv).2.1
  unfold directWalkLaw
  infer_instance

/-- The analytic core follows from its proximity form (N8_2Prox). -/
theorem topCore_of_near (h73 : N8_2Half.N73) {k : ℝ} (hk : ordinary k) (h : NearTop k) :
    TopCore k := by
  intro w c hw ht hc hcl
  haveI := isProb_down h73 hk hw
  exact N8_2Prox.weakFor_of_near
    (fun n => isProb_down h73 hk (N8_2Wall.changeTop_valid hw (hc n).1 (hc n).2))
    (h w c hw ht hc hcl)

/-- **Top geometry of the incident left pocket** of a middle arc (proved below: `pocketTop`). -/
def PocketTop (M : Curve) : Prop :=
  StrictMonoOn (fun r : ℝ => |(incident M (Side.left.sign)).realInv (-r)|) (Ioi 0) ∧
    (∀ r, 0 < r → 0 < |(incident M (Side.left.sign)).realInv (-r)|) ∧
    Tendsto (fun r : ℝ => |(incident M (Side.left.sign)).realInv (-r)|) atTop atTop

/-- **Measurability of the pass pair** (open). Needed because `Measure.map` of a function that is
not a.e. measurable is a Dirac mass at an arbitrary point in the pinned Mathlib. The frozen 7.3
does not supply it: its `IsProbabilityMeasure (bufferedWalks …)` clause holds automatically. See
MATH-QUESTION-MEASURABILITY.md. -/
def PassesMeasurable (k : ℝ) : Prop :=
  ∀ w : Wall, w.valid → AEMeasurable (bothPasses k .left w) ((passWord k .left w).field k)

/-- **Walks in the closed upper half** (from 7.3: `N8_2Half.walksInHalf_of_n73`). -/
def WalksInHalf (k : ℝ) : Prop :=
  ∀ w : Wall, w.valid → ∀ᵐ ab ∂directWalkLaw k .left w, N8_2Shield.InHalf ab

/-- The positions of a wall read in a pocket. -/
theorem pos_inSide (p : Pocket) (u : Wall) (i : (u.inSide p).Idx) (hj : i.1 < u.steps.length) :
    (u.inSide p).pos i = |p.realInv (p.side.sign * u.pos ⟨i.1, hj⟩)| := by
  have hi : i.1 < (u.steps.map fun m => (|p.realInv (p.side.sign * m.1)|, m.2)).length := by
    rw [List.length_map]
    exact hj
  show ((u.steps.map fun m => (|p.realInv (p.side.sign * m.1)|, m.2)).get ⟨i.1, hi⟩).1 =
    |p.realInv (p.side.sign * (u.steps.get ⟨i.1, hj⟩).1)|
  simp only [List.get_eq_getElem, List.getElem_map]

/-- Reading a valid wall in the incident left pocket keeps it valid. -/
theorem inSide_valid {M : Curve} (hm : Middle M) (hP : PocketTop M) {u : Wall} (hu : u.valid) :
    (u.inSide (incident M Side.left.sign)).valid := by
  have hsg : (incident M Side.left.sign).side.sign = -1 := by
    rw [N8_2Pocket.incident_side_left hm]
    rfl
  have hpos : ∀ i : (u.inSide (incident M Side.left.sign)).Idx,
      ∃ j : u.Idx, j.1 = i.1 ∧ (u.inSide (incident M Side.left.sign)).pos i =
        |(incident M Side.left.sign).realInv (-u.pos j)| := by
    intro i
    have hj : i.1 < u.steps.length := by simpa [Wall.inSide] using i.2
    refine ⟨⟨i.1, hj⟩, rfl, ?_⟩
    rw [pos_inSide _ u i hj, hsg, neg_one_mul]
  refine ⟨fun i j hij => ?_, fun i => ?_⟩
  · obtain ⟨i', hi', hi⟩ := hpos i
    obtain ⟨j', hj', hj⟩ := hpos j
    rw [hi, hj]
    have hlt : u.pos i' < u.pos j' := hu.1 (show i'.1 < j'.1 by rw [hi', hj']; exact hij)
    exact hP.1 (hu.2 i') (hu.2 j') hlt
  · obtain ⟨i', -, hi⟩ := hpos i
    rw [hi]
    exact hP.2.1 _ (hu.2 i')

/-- **8.2 from its parts.** -/
theorem n8_2_of_parts (k : ℝ) (hcore : TopCore k) (hin : WalksInHalf k) (M : Curve) (hm : Middle M)
    (hP : PocketTop M) (u : Wall) (hu : u.valid) (h : u.top < 0) (b : ℕ → ℝ)
    (hc : ∀ n, 0 < b n ∧ ∀ i, u.pos i < b n) (hb : Tendsto b atTop atTop) :
    WeakFor Curve.fd atTop (fun n => shieldLaw k .left (u.changeTop (b n)) M)
      (shieldLaw k .left u M) := by
  have hsg : (incident M Side.left.sign).side.sign = -1 := by
    rw [N8_2Pocket.incident_side_left hm]
    rfl
  have hch := N8_2Pocket.continuousOn_incident hm .left
  have hvn : ∀ n, (u.changeTop (b n)).valid := fun n =>
    N8_2Wall.changeTop_valid hu (hc n).1 (hc n).2
  refine N8_2Shield.shieldLimit_of_walks hch (hin _ (inSide_valid hm hP hu))
    (fun n => hin _ (inSide_valid hm hP (hvn n))) ?_
  have hcn : ∀ n, |(incident M Side.left.sign).realInv
      ((incident M Side.left.sign).side.sign * b n)| =
      |(incident M Side.left.sign).realInv (-b n)| := fun n => by
    rw [hsg, neg_one_mul]
  simp only [N8_2Wall.inSide_changeTop, hcn]
  refine hcore _ (fun n => |(incident M Side.left.sign).realInv (-b n)|)
    (inSide_valid hm hP hu) (by rw [N8_2Wall.top_inSide]; exact h) (fun n => ⟨hP.2.1 _ (hc n).1,
      fun i => ?_⟩) (hP.2.2.comp hb)
  have hj : i.1 < u.steps.length := by simpa [Wall.inSide] using i.2
  have hi : (u.inSide (incident M Side.left.sign)).pos i =
      |(incident M Side.left.sign).realInv (-u.pos ⟨i.1, hj⟩)| := by
    rw [pos_inSide _ u i hj, hsg, neg_one_mul]
  rw [hi]
  exact hP.1 (hu.2 _) (hc n).1 ((hc n).2 _)

/-- **The pocket geometry of a middle arc.** -/
theorem pocketTop {M : Curve} (hm : Middle M) : PocketTop M :=
  N8_2PocketTop.pocketTop_of_middle hm (N8_2Pocket.incident_ispec hm)

/-- **8.2 from the analytic core, the measurability of the passes and the exact 7.3 premise.** -/
theorem n8_2_of_core (h73 : N8_2Half.N73) (k : ℝ) (hk : ordinary k) (hmeas : PassesMeasurable k)
    (hcore : TopCore k) (M : Curve) (hm : Middle M) (u : Wall) (hu : u.valid) (h : u.top < 0)
    (b : ℕ → ℝ) (hc : ∀ n, 0 < b n ∧ ∀ i, u.pos i < b n) (hb : Tendsto b atTop atTop) :
    WeakFor Curve.fd atTop (fun n => shieldLaw k .left (u.changeTop (b n)) M)
      (shieldLaw k .left u M) :=
  n8_2_of_parts k hcore (fun _ hw => N8_2Half.walksInHalf_of_n73 h73 hk .left hw (hmeas _ hw)) M
    hm (pocketTop hm) u hu h b hc hb

end IGBlueprint.Lib.N8_2Root
