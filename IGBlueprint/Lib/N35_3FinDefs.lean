import IGBlueprint.Lib.N35_3MenuTurn
import IGBlueprint.Lib.N35_3Cuts
import IGBlueprint.Lib.N35_3Small
import IGBlueprint.S21Radial
import IGBlueprint.S24Window
import IGBlueprint.Lib.RadialFlow
import IGBlueprint.Lib.N20_2ColD

/-!
# Node 35.3: the open pieces of `DiskDisk35` and `ChordDisk35`

Each piece stands alone. `N35_3FinRoot.lean` derives `DiskDisk35` and `ChordDisk35` from them.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N35_3

open IGBlueprint.Lib IGBlueprint.Lib.N20_2

/-- Deterministic, about curves. Cuts of one radial branch which lie on a curve `c` lie on it in
the order of their times.
The same for every `K`: the trace grows strictly with the radial time, and the constant-clock
representative of a curve has no pauses, so a prefix which is not constant fixes its parameter. -/
def CutOrder35 : Prop :=
  ∀ (r : Radial) (hr : r.life = ⊤ ∧ r.valid ∧ Tendsto r.tip atTop (𝓝 0))
    (v : ℂ) (hv : v ∈ H) (c : Curve) (τ : ℝ≥0) (s : ℝ) (hs : s ∈ unitInterval)
    (he : c.part 0 s = radialCut35 r v τ),
    (∀ p ≤ τ, ∃ s0 ∈ Icc 0 s, c.part 0 s0 = radialCut35 r v p) ∧
    (∀ (τ' : ℝ≥0) (s1 : ℝ), τ ≤ τ' → s1 ∈ unitInterval → c.part 0 s1 = radialCut35 r v τ' →
      ∃ s' ∈ Icc s 1, c.part 0 s' = radialCut35 r v τ')

/-- `capFollow35` from a fixed time `p` at which the branch to `u` has passed,
and only as long as the branch to `v` stays in a cap whose radius is small against the distance of the
other target from the circle.

Test. 4<K<6, 6≤K<8, K≥8: the other target is not separated while the removed set is in the cap, and the
branches agree until separation (IG.tex, prop:finiteinterior); merged partial sums stay above -2, so a
mark at the tip or in the cap gives no threshold. `p = 0`: this is the launch. A pocket which closes
inside the cap contains neither target. -/
def Step35 : Prop :=
  ∀ (K : ℝ) (w : Word) (hK : 4 < K) (hw : w.branching K)
    (v u : ℂ) (hv : v ∈ H) (hu : u ∈ H) (hne : u ≠ v)
    (hiv : interiorGraph K w v) (hiu : interiorGraph K w u) (p : ℝ≥0),
    ∀ᵐ h ∂w.field K, let r := radialTarget K w v h
      (u-v)/(u-star v) ∈ r.dom p →
      ∀ s ∈ unitInterval, (interiorTarget K w u h).part 0 s = radialCut35 r v p →
      ∀ q' : ℝ≥0, p ≤ q' →
        (∀ y ∈ r.dom p, y ∉ r.dom q' →
          ‖r.g p y - cis (r.W p)‖ < (1 - ‖r.g p ((u-v)/(u-star v))‖)/100) →
        ∃ s' ∈ unitInterval, s ≤ s' ∧
          (interiorTarget K w u h).part 0 s' = radialCut35 r v q'

/-- An automorphism of the disk. -/
def DiskAut35 (T : ℂ → ℂ) :=
  ∃ θ : ℝ, ∃ c ∈ D, T = fun d => cis θ * ((d + c)/(1 + star c * d))

/-- `a'`, `C'` are the boundary data of `a`, `C` seen through the automorphism `T`, with `L` the branch
of `arg T'`. The harmonic identity fixes the marks, their lifts and the constant. -/
def Partner35 (K : ℝ) (a : CircleWord) (C : ℝ) (a' : CircleWord) (C' : ℝ) (T : ℂ → ℂ) (L : ℂ → ℝ) :=
  DiskAut35 T ∧ a'.legal ∧ a'.total = K-6 ∧ a'.strength K = 0 ∧ cis a.w = T (cis a'.w) ∧
  ContinuousOn L D ∧ (∀ d ∈ D, cis (L d) * (‖deriv T d‖ : ℂ) = deriv T d) ∧
  ∀ d ∈ D, a'.harmonic K C' d = a.harmonic K C (T d) - chi K * L d

/-- A map of the disk on the sphere. -/
def sphT35 (T : ℂ → ℂ) (x : Sph) : Sph := x.elim x (fun d => pt (T d))


/-- Two radial branches of one field agree near the start. `a` is seen from the target `0`, `a'`
from the target `T 0`.

Test. 4<K<6, 6≤K<8, K≥8: the other target `T 0` is outside the cap, so not separated; target invariance.
Proof: `n24_1` for the openings `⟨a, i, R, x⟩` and `⟨a', z, R, x⟩`, `z` the image of `T 0` in the chart
of the first, `R` small against `1 - ‖T 0‖`: the two words and the two local fields are equal. A mark at
the antipode of the tip is avoided by moving `i`. -/
def Zero35 : Prop :=
  ∀ (K : ℝ) (hK : 4 < K) (a : CircleWord) (C : ℝ) (a' : CircleWord) (C' : ℝ)
    (T : ℂ → ℂ) (L : ℂ → ℝ) (ha : a.legal) (hat : a.total = K-6) (has : a.strength K = 0)
    (hp : Partner35 K a C a' C' T L) (F : DiskField → Radial) (hF : DiskVersion K 0 C' a' F),
    ∀ᵐ x ∂diskK K 0 C a, let r' := F (coordField dWin T L (chi K) x.2)
      ∀ q' : ℝ≥0, (∀ y ∈ D, y ∉ x.1.dom q' → ‖y - cis a.w‖ < (1 - ‖T 0‖)/100) →
        ∃ s' ∈ unitInterval, (r'.path.map (sphT35 T)).part 0 s' =
          Curve.ofFun fun s => pt (x.1.tip ((q':ℝ)*s).toNNReal)

/-- The radial time at which the branch to `u` has covered the cut `p` of the branch to `v` is a
record stop of its own law (one of countably many bounded ones).
The same for every `K`: the conformal radius at `v` of the complement of the curve so far is read from
the record of the branch to `u`. -/
def Stop35 : Prop :=
  ∀ (K : ℝ) (w : Word) (hK : 4 < K) (hw : w.branching K)
    (v u : ℂ) (hv : v ∈ H) (hu : u ∈ H) (hne : u ≠ v)
    (hiv : interiorGraph K w v) (hiu : interiorGraph K w u) (p : ℝ≥0),
    ∃ σ : ℕ → Radial → ℝ≥0,
      (∀ n, RecordStop (radial K (0/Real.sqrt K) (w.circular K u)) Radial.past (σ n)) ∧
      ∀ᵐ h ∂w.field K, let r := radialTarget K w v h
        let r2 := radialTarget K w u h
        (u-v)/(u-star v) ∈ r.dom p →
        (∃ s ∈ unitInterval, (interiorTarget K w u h).part 0 s = radialCut35 r v p) →
        ∃ n, radialCut35 r2 u (σ n r2) = radialCut35 r v p

/-- the change of target at a common cut. The two new charts differ by an automorphism of the disk
which carries boundary data, field and inverse maps.
The same for every `K`: a force point is the image of a point of the boundary of the cut domain, and both
charts see the same domain. -/
def Rebase35 : Prop :=
  ∀ (K : ℝ) (w : Word) (hK : 4 < K) (hw : w.branching K)
    (v u : ℂ) (hv : v ∈ H) (hu : u ∈ H) (hne : u ≠ v)
    (hiv : interiorGraph K w v) (hiu : interiorGraph K w u),
    ∀ᵐ h ∂w.field K, let r := radialTarget K w v h
      let r2 := radialTarget K w u h
      ∀ p σ : ℝ≥0, (u-v)/(u-star v) ∈ r.dom p → radialCut35 r2 u σ = radialCut35 r v p →
      ∃ (T : ℂ → ℂ) (L : ℂ → ℝ),
        Partner35 K (r.atCut (w.circular K v) p) (w.diskConstant K v)
          (r2.atCut (w.circular K u) σ) (w.diskConstant K u) T L ∧
        T 0 = r.g p ((u-v)/(u-star v)) ∧
        r2.rechart ((w.circular K u).strength K) (chi K) 0 σ (diskTargetField K u h) =
          coordField dWin T L (chi K)
            (r.rechart ((w.circular K v).strength K) (chi K) 0 p (diskTargetField K v h)) ∧
        ∀ d ∈ closure D, diskToHalf u (pt (r2.inv σ d)) = diskToHalf v (pt (r.inv p (T d)))

/-- Fix a radial time `q` and a radius `ρ < 1`. If at time `q` the other target
is outside the cap of radius `ρ` at the tip, then as long as the branch to `v` only removes points of
that cap, a branch to `u` which has passed through a cut of it at a time `τ ≥ q` passes through the
later cut too.

Test. 4<K<6, 6≤K<8, K≥8: the cap does not contain `0` or the other target, its complement in the disc
is connected, so the two targets are not separated up to `q'`, and target invariance says the branches
agree; for K≥8 the paths fill the cap, which changes nothing. Marks inside the cap stay force points of
the chordal graph. `q = 0`: the launch. A pocket closing inside the cap does not contain the other
target. The target is neither swallowed nor hit while it is outside the cap. -/
def CapFollow35 : Prop :=
  ∀ (K : ℝ) (w : Word) (hK : 4 < K) (hw : w.branching K)
    (v u : ℂ) (hv : v ∈ H) (hu : u ∈ H) (hne : u ≠ v)
    (hiv : interiorGraph K w v) (hiu : interiorGraph K w u)
    (q : ℝ≥0) (ρ : ℝ) (hρ : 0 < ρ) (hρ1 : ρ < 1),
    ∀ᵐ h ∂w.field K, let r := radialTarget K w v h
      (u-v)/(u-star v) ∈ r.dom q → ρ < ‖r.g q ((u-v)/(u-star v)) - cis (r.W q)‖ →
      ∀ τ q' : ℝ≥0, q ≤ τ → τ ≤ q' →
        (∀ z ∈ r.dom q, z ∉ r.dom q' → ‖r.g q z - cis (r.W q)‖ < ρ) →
        ∀ s ∈ unitInterval, (interiorTarget K w u h).part 0 s = radialCut35 r v τ →
          ∃ s' ∈ unitInterval, s ≤ s' ∧
            (interiorTarget K w u h).part 0 s' = radialCut35 r v q'

/-- Deterministic. A cut at which `∞` and `u` are still together is a cut at a finite radial
time, and a half disc at the point `1`, which stands for `∞` in the chart of `u`, has not been removed.
The same for every `K`: `1` is not on the closed initial piece of the trace and is a limit of the domain,
so a whole half disc at `1` is in the component which contains the centre (`diskGenerated`). -/
def CutParamPole35 : Prop :=
  ∀ (r : Radial) (hr : r.life = ⊤ ∧ r.valid ∧ Tendsto r.tip atTop (𝓝 0))
    (u : ℂ) (hu : u ∈ H) (t : ℝ) (ht : t ∈ unitInterval)
    (hav : availableTogether half pole (pt u) (r.path.map (diskToHalf u)) t),
    ∃ τ : ℝ≥0, (r.path.map (diskToHalf u)).part 0 t = radialCut35 r u τ ∧
      ∃ η : ℝ, 0 < η ∧ Metric.ball (1:ℂ) η ∩ D ⊆ r.dom τ

/-- Deterministic radial Loewner, the boundary form of `clearance35`. A half disc at `1` which is in
the domain at time `τ` has a smaller half disc which stays in it a little longer, uniformly away from the
driver point. No `K`: every continuous driver which does not start at `1` (needed: at `τ = 0` nothing has
been removed, whatever the driver). The boundary points near `1` have not been swallowed by time `τ`. -/
def ClearancePole35 : Prop :=
  ∀ (W : Angle) (hW : Continuous W) (h1 : cis (W 0) ≠ 1) (τ : ℝ≥0)
    (η : ℝ) (hη : 0 < η) (hdom : Metric.ball (1:ℂ) η ∩ D ⊆ radialDomain W τ),
    ∃ c > 0, ∃ η' > 0, ∃ δ > 0, ∀ x : ℝ≥0, (x:ℝ) ≤ τ+δ → ∀ z ∈ Metric.ball (1:ℂ) η' ∩ D,
      z ∈ radialDomain W x ∧ c ≤ ‖radialMap W x z - cis (W x)‖

/-- Fix a radial time `q`, a radius `ρ < 1` and a half disc at `1`. If at time `q`
that half disc is in the domain and outside the cap of radius `ρ` at the tip, then as long as the radial
branch to `u` only removes points of that cap, a chordal branch which has passed through a cut of it at a
time `τ ≥ q` passes through the later cut too.

Test. 4<K<6, 6≤K<8, K≥8: the cap does not contain `0` or the half disc, its complement in the disc is
connected, so `u` and `∞` are not separated up to `q'`, and target invariance (the circular word of
`interiorGraph` has total `K-6`) says the chordal and the radial branch agree; for K≥8 the paths fill the
cap, which changes nothing. Marks inside the cap stay force points of the chordal graph. `q = 0`: the
launch. A pocket closing inside the cap contains neither `u` nor the far end. Neither target is swallowed
or hit while it is outside the cap. -/
def ChordCapFollow35 : Prop :=
  ∀ (K : ℝ) (w : Word) (hK : 4 < K) (hw : w.legal)
    (hg : FieldGraph K w (graphPath K w)) (u : ℂ) (hu : u ∈ H) (hiu : interiorGraph K w u)
    (q : ℝ≥0) (ρ η : ℝ) (hρ : 0 < ρ) (hρ1 : ρ < 1) (hη : 0 < η),
    ∀ᵐ h ∂w.field K, let r := radialTarget K w u h
      (∀ z ∈ Metric.ball (1:ℂ) η ∩ D, z ∈ r.dom q ∧ ρ < ‖r.g q z - cis (r.W q)‖) →
      ∀ τ q' : ℝ≥0, q ≤ τ → τ ≤ q' →
        (∀ z ∈ r.dom q, z ∉ r.dom q' → ‖r.g q z - cis (r.W q)‖ < ρ) →
        ∀ t ∈ unitInterval, (graphPath K w h).part 0 t = radialCut35 r u τ →
          ∃ t' ∈ unitInterval, t ≤ t' ∧
            (graphPath K w h).part 0 t' = radialCut35 r u q'

end IGBlueprint.Lib.N35_3
