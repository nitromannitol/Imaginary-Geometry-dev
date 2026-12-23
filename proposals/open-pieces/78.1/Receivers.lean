import IGBlueprint.S81Ends
import IGBlueprint.S78Annulus
import IGBlueprint.S79Gaussian
import IGBlueprint.S80Clock
import IGBlueprint.S80Entrance
import IGBlueprint.S77Ordered
import IGBlueprint.S77Support
import IGBlueprint.Lib.N1_1Join
import IGBlueprint.RayFamilies
import IGBlueprint.Lib.N11_1FinFinA
import IGBlueprint.Lib.N15_1Simple
import IGBlueprint.Lib.N78_ObsChart

section
/-! `experiments` of node 78.1 (lem:annobserver, IG.tex 35486-35720), parts E3-E6: the auxiliaries, the trial map, the open
statements and, without further gaps, `ExperimentsEndWell` (`Root81_2.lean, ebb5942ff60c). over BlockQ2
(`BlockQ2.lean, 9d92dccf5652).

Auxiliaries. Given both paths, the complement is a chain of lenses between neighbouring lines of the two colours. In the chart
`H` of a lens the residual field is the field with two constant boundary values, and the auxiliary of a colour is the flow ray
of that field from the seed, at the angle of its own colour (`RaySample`, `maximal`). Nothing is chosen path by path. They are
sampled independently given the paths, which is the law of two rays of the one residual field only because `Base` asks the two
lens types to differ (two distinct components). With both seeds in one lens the product would be false: the field on two
disjoint disks is correlated. E6 loses nothing, both lens types touch the region of 0.

Trial. `trialMap` is a definition: the observation joins each auxiliary to the tail of its path; the cut is at capacity
`u - cutLevel u D o`, a level read from the observation `o` alone (the stub of that capacity lies in a disk so small against
the region that the modulus exceeds `D`); a failed trial has modulus 0. The level must not look at the paths: "the first
level with a deep stub" would ask the longer stub to fail, which conditions the moving path beyond the stub of the cut and
makes the coupling clause false (IG.tex 35522: capacity cuts, or stopping cuts with the observation held). So the full law,
the success bit, deeper cuts and `EndsBeforePole` are consequences (proved below), not pieces.

E1 and E2. The assembly uses of them only the block Q words for a cut: `marked`, `separated`, `stubMark`, `crossing`,
`logCrossing` and the append identity (`cutProp`, `crossProp`). They are the tools for `Observed.cuts`. The crossing pieces
may touch the stub and each other (lem:singlestub: the CLOSED exterior; `AnnularCut.ordered` asks B in `closure I.strip`):
they do for small `d` (the second line bounces off the first) and for 8/3 < kappa < 4 (a line returns to its own stub). So no
statement here asks a crossing to avoid the stub or the other crossing.

Open pieces and suppliers.
* `geometry_ae`, `retained_measurable`: 77.2 (on main) and `OrderedResampling`. the author (`PairRoot).
* `ends_ae`: from `SingleTips`, `geometry_ae` and Lib/N78_Ends (proof of the author, `EndsAe.lean; not imported
  here: N78_Ends brings S77OrderedData, which repeats names of BlockQ2).
* H(u) = `SingleTips P u`: every piece takes it; the retained levels are `u + s`, `u + t`, the cuts are at `u - k`. Nothing
  here needs single tips at `u = 0`; that is supplied after 77.1, when `n78_1_at` at `u = 0` is `n78_1` by `zero_add`.
* `source_exists` (E3a): the flow rays exist and the lens data is measurable in the paths. 4.x, 22.x, 24.x.
  A member: the paths and two independent fields, each ray a measurable function of paths and field (24.x).
* `trial_measurable` (E3m): the trial is measurable in the source. The cut is unique: the map is normalised, the driver is
  the tip on the lift at which the first crossing lands in the lifted receiver (no normalisation to one turn: the offsets
  are read from the two lines, the winding of a crossing is not), the force is the last contact `O`. 43.5, 77.x.
* `observed_exists` (E4): the jumps, receivers and offsets as one measurable function of the outer paths; local observation
  for either held path; matched receivers. 26.2, 26.6, 29.5-29.8, 30.1, 37.3. A member of `δ`: the disk angles of the ends
  of the receiver arc on their lifts, the jumps of the outer datum read from the two lines, the offsets of the two lifts.
  `Observed.good` is `DecorGood`, which is what the cuts may use of `δ`; `Base` asks a free receiver arc so that it can hold.
  `Observed.cuts`: our E1 (Lib/N78_StubHull) gives the cut, our E2 (Lib/N78_CrossPath.crossing_of_lifts) the crossing from
  the two lifts; the lifts and their order are lem:singlestub and IG.tex 35760-35785.
* `rules` (E5): the two rules and the held-path kernels. 27.1, 27.3-27.5, 28.3, 4.1, 4.5, 4.6.
* `positive` (E6): positive success on every set of data. 27.1, 2.2, 2.3, 77.4, 77.5.

Ranges of kappa. kappa <= 2 and 2 < kappa <= 8/3: the lines are simple. 8/3 < kappa < 4: a whole line may touch itself; only
its lift in a lens or in the strip is simple. Nothing here asks a full path, a crossing piece in the plane or an observed path
to be simple; of the observed path only that the pole is met once (`Base`). A tip is visited twice with probability 0 at a
fixed capacity only: the cut asks `singleTip` at countably many.
Degenerate cases. No lens at a seed, no landing, no stub inside the region: the trial fails (modulus 0, `test = false`). Tip
on an old bank: excluded by `singleTip`. No lens: `auxLaw` is a Dirac mass, so the source still exists. Equal lens types: no
success. All open statements about samples are almost sure; `geometry_ae` too. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.E3

/-! ### The list of experiments -/

/-- Seeds, spot radii, lens type, log branch and receiver arc, for the two colours. `false` is the colour of `x.1`. -/
abbrev Exp := (Bool → ℚ × ℚ) × (Bool → ℚ) × (Bool → Bool) × (Bool → ℤ) × (Bool → ℚ × ℚ)

namespace Exp

def seed (e : Exp) (j : Bool) : ℂ := ((e.1 j).1 : ℝ) + ((e.1 j).2 : ℝ) * Complex.I
def radius (e : Exp) (j : Bool) : ℝ := (e.2.1 j : ℝ)
/-- `true`: the lens between the first path and the second; `false`: between the second and the next copy of the first. -/
def side (e : Exp) (j : Bool) : Bool := e.2.2.1 j
def logSeed (e : Exp) (j : Bool) : ℂ := Complex.log (e.seed j) + (e.2.2.2.1 j : ℝ) * (fullTurn : ℝ) * Complex.I
def arc (e : Exp) (j : Bool) : Set ℝ := Ioo ((e.2.2.2.2 j).1 : ℝ) ((e.2.2.2.2 j).2 : ℝ)

end Exp

def pr (x : DirectedPair) (j : Bool) : Curve := if j then x.2 else x.1

/-! ### Auxiliaries -/

def liftA (x : DirectedPair) : Passage := heldLift x.1
def liftB (x : DirectedPair) : Passage := relativeLift (liftA x) x.2

/-- The lens between the two lines which holds the point of logarithm `e.logSeed j`, in the chart where that point has
height 1. So the seed of the ray has height 1 and its window is one window for all `x` (the exhauster of a window is a
choice, so a height which varies with `x` would not give a measurable law). -/
def lensProp (e : Exp) (x : DirectedPair) (j : Bool) (l : Lens) : Prop :=
  (if e.side j then l.incident (liftA x) (liftB x) else l.incident (liftB x) ((liftA x).translate 1)) ∧
    (∃ u ∈ H, u.im = 1 ∧ l.liftMap u = e.logSeed j) ∧ e.logSeed j ∈ points l.dom

def lensOf (e : Exp) (x : DirectedPair) (j : Bool) : Lens := Classical.epsilon (lensProp e x j)

/-- The seed in the chart of its lens. -/
def chartSeed (e : Exp) (x : DirectedPair) (j : Bool) : ℂ :=
  Classical.epsilon fun u => u ∈ H ∧ (lensOf e x j).liftMap u = e.logSeed j

/-- Boundary values of the residual field in the chart, normalised to the angle of the second colour: `L` on the negative
half line, `R` on the positive one. -/
def bankL (p : PairParameters) (t : Bool) : ℝ := if t then lam p.q else lam p.q - p.r + p.d
def bankR (p : PairParameters) (t : Bool) : ℝ := if t then -lam p.q + p.d else -lam p.q

def lensMean (L R : ℝ) (u : ℂ) : ℝ := R + (L - R) * (u.arg / π)

/-- Angle of the colour `j` in that normalisation. -/
def rayAngle (p : PairParameters) (t j : Bool) : ℝ :=
  if j then 0 else if t then -p.d / chi p.q else (p.r - p.d) / chi p.q

/-- Law of the flow ray from the chart seed, as in the bounded case of `RaySample`. -/
def flowRayLaw (p : PairParameters) (e : Exp) (x : DirectedPair) (j : Bool) : Measure Ray :=
  let u := chartSeed e x j
  (maximal (Seed.flow p.q 0 0) (around hWin u)
    (fun w => lensMean (bankL p (e.side j)) (bankR p (e.side j)) (w + u) +
      rayAngle p (e.side j) j * (Seed.flow p.q 0 0).σ)).map Prod.fst

def auxLaw (p : PairParameters) (e : Exp) (x : DirectedPair) (j : Bool) : Measure Ray :=
  if (∃ l, lensProp e x j l) ∧ IsProbabilityMeasure (flowRayLaw p e x j) then flowRayLaw p e x j
  else Measure.dirac default

/-- Positive real half line of the chart for the lines `(first, side true)` and `(second, side false)`. -/
def landsAt (e : Exp) (x : DirectedPair) (j : Bool) (γ : Ray) (y : ℝ) : Prop :=
  (if e.side j ≠ j then 0 < y else y < 0) ∧ Ray.lands hWin (chartSeed e x j) γ (realPt y)

/-- The auxiliary in the sphere, from its seed to the point where it meets its line. -/
def auxPath (e : Exp) (x : DirectedPair) (j : Bool) (γ : Ray) : Curve :=
  (Ray.limitPath hWin (chartSeed e x j) γ).map (atInfinity (lensOf e x j).project)

def rayOf (γ : Ray × Ray) (j : Bool) : Ray := if j then γ.2 else γ.1

def aux (e : Exp) (x : DirectedPair) (γ : Ray × Ray) (j : Bool) : Curve := auxPath e x j (rayOf γ j)

/-- Time on its path at which the auxiliary arrives. -/
def arrive (e : Exp) (x : DirectedPair) (γ : Ray × Ray) (j : Bool) : ℝ :=
  (pr x j).firstTime {(aux e x γ j).finish}

/-- The observed line: the auxiliary and then the tail of its path. -/
def line (e : Exp) (x : DirectedPair) (γ : Ray × Ray) (j : Bool) : Curve :=
  (aux e x γ j).join ((pr x j).part (arrive e x γ j) 1)

/-! ### The simple end of an auxiliary -/

/-- `c` is simple from the time `σ` on and does not come back to its initial piece. -/
def simpleFrom (c : Curve) (σ : ℝ) : Prop :=
  σ ∈ Ioo (0 : ℝ) 1 ∧ InjOn c.run (Icc σ 1) ∧ Disjoint (c.run '' Ico 0 σ) (c.run '' Icc σ 1)

/-- What is asked of an auxiliary ray. For `8/3 < kappa < 4` a flow line from an interior point touches itself at every
scale at its start, so the whole path is not asked to be simple (IG.tex, after the initial exit: a slit or a Jordan loop
with attached simple arc). -/
def simpleEnd (c : Curve) : Prop := ∃ σ, simpleFrom c σ

lemma simpleFrom.mono {c : Curve} {σ τ : ℝ} (h : simpleFrom c σ) (hστ : σ ≤ τ) (hτ : τ < 1) : simpleFrom c τ := by
  obtain ⟨hσ, hinj, hd⟩ := h
  refine ⟨⟨hσ.1.trans_le hστ, hτ⟩, hinj.mono (Icc_subset_Icc_left hστ), Set.disjoint_left.2 ?_⟩
  rintro _ ⟨t, ht, rfl⟩ ⟨s, hs, e⟩
  have hs' : s ∈ Icc σ 1 := ⟨hστ.trans hs.1, hs.2⟩
  by_cases hts : σ ≤ t
  · have := hinj hs' ⟨hts, ht.2.le.trans hτ.le⟩ e
    exact absurd (this ▸ hs.1) (not_le.2 ht.2)
  · exact Set.disjoint_left.1 hd ⟨t, ⟨ht.1, not_le.1 hts⟩, rfl⟩ ⟨s, hs', e⟩

/-- The form in which `simpleFrom` is used: a time of the end is met by no other time. -/
lemma simpleFrom.inj {c : Curve} {σ : ℝ} (h : simpleFrom c σ) :
    ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc σ 1, c.run t = c.run s → t = s := by
  intro t ht s hs e
  by_cases hts : σ ≤ t
  · exact h.2.1 ⟨hts, ht.2⟩ hs e
  · exact (Set.disjoint_left.1 h.2.2 ⟨t, ⟨ht.1, not_le.1 hts⟩, rfl⟩ ⟨s, hs, e.symm⟩).elim

/-- The time from which the trial takes its auxiliary: the first rational of a fixed enumeration from which the curve is
simple. A countable choice, so it is measurable in the curve. -/
def endTime (c : Curve) : ℝ :=
  if h : ∃ n : ℕ, simpleFrom c (Denumerable.ofNat ℚ n : ℚ) then ((Denumerable.ofNat ℚ (Nat.find h) : ℚ) : ℝ) else 1 / 2

lemma endTime_spec {c : Curve} (h : simpleEnd c) : simpleFrom c (endTime c) := by
  obtain ⟨σ, hσ⟩ := h
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hσ.1.2
  have hn : ∃ n : ℕ, simpleFrom c (Denumerable.ofNat ℚ n : ℚ) :=
    ⟨@Encodable.encode ℚ Denumerable.toEncodable q,
      by rw [Denumerable.ofNat_encode]; exact hσ.mono hq1.le hq2⟩
  unfold endTime
  rw [dif_pos hn]
  exact Nat.find_spec hn

lemma simple_of_injOn {F : ℝ → Sph} (hF : ContinuousOn F unitInterval) (hi : InjOn F unitInterval) :
    (Curve.ofFun F).Simple := by
  obtain ⟨φ, -, -, -, -, -, h5, h6⟩ := Lib.N11_1FinFin.clock_exists hF
  intro t ht t' ht' e
  obtain ⟨s, hs, rfl⟩ := h5 t ht
  obtain ⟨s', hs', rfl⟩ := h5 t' ht'
  rw [h6 s hs, h6 s' hs'] at e
  rw [hi hs hs' e]

/-! ### The auxiliary of the trial

`OuterTrial.success` asks a simple curve from the seed of the observation to the receiver path. The ray need not be simple
near the seed, and the seed of the observation must not depend on the ray (`OuterTrial.gaussianAfter` conditions on the
observation). So the trial takes a curve made of segments with rational vertices from the seed, joined to the simple end
of the ray. -/

/-- The first time at which `c` is on the arc `F`. -/
def meetTime (c F : ℝ → Sph) : ℝ := sInf (unitInterval ∩ c ⁻¹' (F '' unitInterval))

/-- The parameter of `F` at that point. -/
def meetPar (c F : ℝ → Sph) : ℝ := Function.invFunOn F unitInterval (c (meetTime c F))

/-- `c` up to its first meeting with `F`, then `F` from that point on. -/
def splice (c F : ℝ → Sph) (s : ℝ) : Sph :=
  if s * (meetTime c F + (1 - meetPar c F)) ≤ meetTime c F then c (s * (meetTime c F + (1 - meetPar c F)))
  else F (meetPar c F + (s * (meetTime c F + (1 - meetPar c F)) - meetTime c F))

lemma splice_spec {c F : ℝ → Sph} (hc : ContinuousOn c unitInterval) (hci : InjOn c unitInterval)
    (hF : ContinuousOn F unitInterval) (hFi : InjOn F unitInterval)
    (hm : ∃ t ∈ unitInterval, c t ∈ F '' unitInterval) (hne : c 0 ≠ F 1) :
    ContinuousOn (splice c F) unitInterval ∧ InjOn (splice c F) unitInterval ∧ splice c F 0 = c 0 ∧
      splice c F 1 = F 1 ∧ ∀ s ∈ unitInterval, splice c F s ∈ c '' unitInterval ∨ splice c F s ∈ F '' unitInterval := by
  set a := meetTime c F with had
  set b := meetPar c F with hbd
  have hS : IsClosed (unitInterval ∩ c ⁻¹' (F '' unitInterval)) :=
    hc.preimage_isClosed_of_isClosed isClosed_Icc (isCompact_Icc.image_of_continuousOn hF).isClosed
  have hbdd : BddBelow (unitInterval ∩ c ⁻¹' (F '' unitInterval)) := ⟨0, fun t ht => ht.1.1⟩
  have ha : a ∈ unitInterval ∩ c ⁻¹' (F '' unitInterval) := by
    obtain ⟨t, ht, h⟩ := hm
    exact hS.csInf_mem ⟨t, ht, h⟩ hbdd
  have hex : ∃ t ∈ unitInterval, F t = c a := ha.2
  have hbI : b ∈ unitInterval := Function.invFunOn_mem hex
  have hFb : F b = c a := Function.invFunOn_eq hex
  have hfirst : ∀ t ∈ unitInterval, t < a → c t ∉ F '' unitInterval :=
    fun t ht hlt h => not_le.2 hlt (csInf_le hbdd ⟨ht, h⟩)
  obtain ⟨⟨ha0, ha1⟩, -⟩ := ha
  obtain ⟨hb0, hb1⟩ := hbI
  set L := a + (1 - b) with hLd
  have hL : 0 < L := by
    refine lt_of_le_of_ne (by linarith) fun h => hne ?_
    have e1 : a = 0 := by linarith
    have e2 : b = 1 := by linarith
    rw [e2, e1] at hFb
    exact hFb.symm
  set G : ℝ → Sph := fun u => if u ≤ a then c u else F (b + (u - a)) with hGd
  have hsp : splice c F = fun s => G (s * L) := rfl
  have hshift : ∀ u, a ≤ u → u ≤ L → b + (u - a) ∈ unitInterval :=
    fun u h1 h2 => ⟨by linarith, by linarith⟩
  have hcI : ∀ u, 0 ≤ u → u ≤ a → u ∈ unitInterval := fun u h1 h2 => ⟨h1, h2.trans ha1⟩
  have haL : a ≤ L := by linarith
  have hG2 : ∀ u, a ≤ u → G u = F (b + (u - a)) := by
    intro u hu
    rcases hu.eq_or_lt with h | h
    · subst h
      simp only [hGd, le_refl, if_true, sub_self, add_zero]
      exact hFb.symm
    · exact if_neg (not_le.2 h)
  have hGc : ContinuousOn G (Icc 0 L) := by
    rw [← Icc_union_Icc_eq_Icc ha0 haL]
    refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
    · exact (hc.mono (Icc_subset_Icc_right ha1)).congr fun u hu => if_pos hu.2
    · refine ContinuousOn.congr (hF.comp (by fun_prop) fun u hu => hshift u hu.1 hu.2) fun u hu => ?_
      exact hG2 u hu.1
  have hmix : ∀ u v, 0 ≤ u → u ≤ a → a < v → v ≤ L → G u ≠ G v := by
    intro u v hu0 hua hav hvL h
    rw [hG2 v hav.le, show G u = c u from if_pos hua] at h
    have hmem : c u ∈ F '' unitInterval := ⟨_, hshift v hav.le hvL, h.symm⟩
    have hua' : u = a := le_antisymm hua (not_lt.1 fun hlt => hfirst u (hcI u hu0 hua) hlt hmem)
    rw [hua', ← hFb] at h
    have := hFi ⟨hb0, hb1⟩ (hshift v hav.le hvL) h
    linarith
  have hGi : InjOn G (Icc 0 L) := by
    intro u hu v hv h
    rcases le_or_gt u a with h1 | h1 <;> rcases le_or_gt v a with h2 | h2
    · rw [show G u = c u from if_pos h1, show G v = c v from if_pos h2] at h
      exact hci (hcI u hu.1 h1) (hcI v hv.1 h2) h
    · exact absurd h (hmix u v hu.1 h1 h2 hv.2)
    · exact absurd h.symm (hmix v u hv.1 h2 h1 hu.2)
    · rw [hG2 u h1.le, hG2 v h2.le] at h
      have := hFi (hshift u h1.le hu.2) (hshift v h2.le hv.2) h
      linarith
  have hmaps : MapsTo (fun s : ℝ => s * L) unitInterval (Icc 0 L) :=
    fun s hs => ⟨mul_nonneg hs.1 hL.le, mul_le_of_le_one_left hL.le hs.2⟩
  rw [hsp]
  refine ⟨hGc.comp (by fun_prop) hmaps, ?_, ?_, ?_, ?_⟩
  · exact hGi.comp (fun s _ t _ h => mul_right_cancel₀ hL.ne' h) hmaps
  · show G (0 * L) = c 0
    rw [zero_mul]
    exact if_pos ha0
  · show G (1 * L) = F 1
    rw [one_mul, hG2 L haL]
    congr 1
    linarith
  · intro s hs
    have hu := hmaps hs
    rcases le_or_gt (s * L) a with h | h
    · exact Or.inl ⟨_, hcI _ hu.1 h, (if_pos h).symm⟩
    · exact Or.inr ⟨_, hshift _ h.le hu.2, (hG2 _ h.le).symm⟩

/-- The segment from `p` to `q`. -/
def seg (p q : ℂ) (t : ℝ) : Sph := pt (p + (t : ℂ) * (q - p))

lemma continuous_seg (p q : ℂ) : Continuous (seg p q) := by
  unfold seg
  exact (show Continuous pt from OnePoint.continuous_coe).comp (by fun_prop)

lemma injective_seg {p q : ℂ} (h : p ≠ q) : Function.Injective (seg p q) := by
  intro s t e
  have e' : p + (s : ℂ) * (q - p) = p + (t : ℂ) * (q - p) := OnePoint.coe_injective e
  exact_mod_cast mul_right_cancel₀ (sub_ne_zero.2 h.symm) (add_left_cancel e')

lemma seg_mem {p q : ℂ} {t : ℝ} (ht : t ∈ unitInterval) : seg p q t ∈ pt '' segment ℝ p q := by
  refine ⟨_, ?_, rfl⟩
  rw [segment_eq_image']
  exact ⟨t, ht, show p + t • (q - p) = p + (t : ℂ) * (q - p) by rw [Complex.real_smul]⟩

/-- The vertices: the seed `a`, the rational points of `l`, then `z`. -/
def vert (a z : ℂ) (l : List (ℚ × ℚ)) : ℕ → ℂ
  | 0 => a
  | i + 1 => (l[i]?).elim z fun q => ((q.1 : ℝ) : ℂ) + ((q.2 : ℝ) : ℂ) * Complex.I

/-- The simple curve in the union of the first `n + 1` segments. -/
def chain (w : ℕ → ℂ) : ℕ → ℝ → Sph
  | 0 => seg (w 0) (w 1)
  | n + 1 => if w (n + 1) = w (n + 2) then chain w n else splice (chain w n) (seg (w (n + 1)) (w (n + 2)))

lemma chain_spec (w : ℕ → ℂ) (U : Set ℂ) (n : ℕ) (hne : ∀ i ≤ n, w (i + 1) ≠ w 0)
    (hU : ∀ i ≤ n, segment ℝ (w i) (w (i + 1)) ⊆ U) :
    ContinuousOn (chain w n) unitInterval ∧ InjOn (chain w n) unitInterval ∧ chain w n 0 = pt (w 0) ∧
      chain w n 1 = pt (w (n + 1)) ∧ ∀ s ∈ unitInterval, chain w n s ∈ pt '' U := by
  induction n with
  | zero =>
    refine ⟨(continuous_seg _ _).continuousOn, (injective_seg (hne 0 le_rfl).symm).injOn, ?_, ?_,
      fun s hs => image_mono (hU 0 le_rfl) (seg_mem hs)⟩
    · simp [chain, seg]
    · simp [chain, seg]
  | succ n ih =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := ih (fun i hi => hne i (hi.trans n.le_succ))
      (fun i hi => hU i (hi.trans n.le_succ))
    by_cases hw : w (n + 1) = w (n + 2)
    · have e : chain w (n + 1) = chain w n := if_pos hw
      rw [e]
      exact ⟨h1, h2, h3, h4.trans (by rw [hw]), h5⟩
    · have e : chain w (n + 1) = splice (chain w n) (seg (w (n + 1)) (w (n + 2))) := if_neg hw
      have hm : ∃ t ∈ unitInterval, chain w n t ∈ seg (w (n + 1)) (w (n + 2)) '' unitInterval :=
        ⟨1, ⟨zero_le_one, le_rfl⟩, 0, ⟨le_rfl, zero_le_one⟩, by rw [h4]; simp [seg]⟩
      have h0 : chain w n 0 ≠ seg (w (n + 1)) (w (n + 2)) 1 := by
        rw [h3]
        intro h
        exact hne (n + 1) le_rfl (by
          have h' : w 0 = w (n + 1) + ((1 : ℝ) : ℂ) * (w (n + 2) - w (n + 1)) := OnePoint.coe_injective h
          rw [h']; push_cast; ring)
      obtain ⟨a1, a2, a3, a4, a5⟩ := splice_spec h1 h2 (continuous_seg _ _).continuousOn
        (injective_seg hw).injOn hm h0
      rw [e]
      refine ⟨a1, a2, a3.trans h3, a4.trans (by simp [seg]), fun s hs => ?_⟩
      rcases a5 s hs with ⟨t, ht, h⟩ | ⟨t, ht, h⟩
      · rw [← h]; exact h5 t ht
      · rw [← h]; exact image_mono (hU (n + 1) le_rfl) (seg_mem ht)

/-- Where the auxiliary of the trial may go: the window, off the two paths. -/
def auxRoom (e : Exp) (x : DirectedPair) (j : Bool) : Set ℂ :=
  Metric.ball (e.seed j) (e.radius j) ∩ pt ⁻¹' (x.1.trace ∪ x.2.trace)ᶜ

/-- The list `l` gives segments which stay in the room. -/
def admissible (e : Exp) (x : DirectedPair) (j : Bool) (z : ℂ) (l : List (ℚ × ℚ)) : Prop :=
  (∀ i ≤ l.length, vert (e.seed j) z l (i + 1) ≠ e.seed j) ∧
    ∀ i ≤ l.length, segment ℝ (vert (e.seed j) z l i) (vert (e.seed j) z l (i + 1)) ⊆ auxRoom e x j

/-- The simple end of the ray, from its point at `endTime`. -/
def endPath (r : Curve) (t : ℝ) : Sph := r.run (endTime r + (1 - endTime r) * t)

/-- The auxiliary of the trial: the first admissible list of rational vertices, then the simple end of the ray. -/
def auxTrial (e : Exp) (x : DirectedPair) (γ : Ray × Ray) (j : Bool) : Curve :=
  let r := aux e x γ j
  let z := value (r.run (endTime r))
  if h : ∃ n : ℕ, admissible e x j z (Denumerable.ofNat (List (ℚ × ℚ)) n) then
    let l := Denumerable.ofNat (List (ℚ × ℚ)) (Nat.find h)
    Curve.ofFun (splice (chain (vert (e.seed j) z l) l.length) (endPath r))
  else r

lemma dense_gaussian : DenseRange fun q : ℚ × ℚ => ((q.1 : ℝ) : ℂ) + ((q.2 : ℝ) : ℂ) * Complex.I := by
  have h : DenseRange (Prod.map (fun q : ℚ => (q : ℝ)) (fun q : ℚ => (q : ℝ))) :=
    (Rat.denseRange_cast (𝕜 := ℝ)).prodMap (Rat.denseRange_cast (𝕜 := ℝ))
  have h' := Complex.equivRealProdCLM.symm.surjective.denseRange.comp h Complex.equivRealProdCLM.symm.continuous
  convert h' using 1
  funext q
  apply Complex.ext <;> simp [Complex.equivRealProdCLM_symm_apply]

/-- A rational point near `p` which is not `a`. -/
lemma exists_gaussian_near (p a : ℂ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ q : ℚ × ℚ, dist (((q.1 : ℝ) : ℂ) + ((q.2 : ℝ) : ℂ) * Complex.I) p < δ ∧
      ((q.1 : ℝ) : ℂ) + ((q.2 : ℝ) : ℂ) * Complex.I ≠ a := by
  have hne : (Metric.ball p δ \ {a}).Nonempty := by
    by_cases h : a = p
    · refine ⟨p + (δ / 2 : ℝ), ?_, ?_⟩
      · rw [Metric.mem_ball, dist_self_add_left, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
        linarith
      · rw [h, mem_singleton_iff, add_eq_left, Complex.ofReal_eq_zero]
        exact (by linarith : δ / 2 ≠ 0)
    · exact ⟨p, Metric.mem_ball_self hδ, fun e => h e.symm⟩
  obtain ⟨q, hq⟩ := dense_gaussian.exists_mem_open (Metric.isOpen_ball.sdiff isClosed_singleton) hne
  exact ⟨q, hq.1, hq.2⟩

/-- A path in an open set, from `a`, is followed by segments with rational vertices inside the set. -/
lemma exists_vertices {U : Set ℂ} (hU : IsOpen U) {f : ℝ → ℂ} {σ : ℝ} (hσ : 0 < σ) (hf : ContinuousOn f (Icc 0 σ))
    (hfU : MapsTo f (Icc 0 σ) U) (hne : f σ ≠ f 0) :
    ∃ l : List (ℚ × ℚ), (∀ i ≤ l.length, vert (f 0) (f σ) l (i + 1) ≠ f 0) ∧
      ∀ i ≤ l.length, segment ℝ (vert (f 0) (f σ) l i) (vert (f 0) (f σ) l (i + 1)) ⊆ U := by
  obtain ⟨δ, hδ, hsub⟩ := (isCompact_Icc.image_of_continuousOn hf).exists_thickening_subset_open hU hfU.image_subset
  obtain ⟨η, hη, huc⟩ := Metric.uniformContinuousOn_iff.1 (isCompact_Icc.uniformContinuousOn_of_continuous hf)
    (δ / 4) (by linarith)
  obtain ⟨n, hn⟩ := exists_nat_gt (σ / η)
  set t : ℕ → ℝ := fun i => σ * i / (n + 1 : ℕ) with ht
  have hN : (0 : ℝ) < (n + 1 : ℕ) := by exact_mod_cast n.succ_pos
  have htI : ∀ i ≤ n + 1, t i ∈ Icc 0 σ := by
    intro i hi
    refine ⟨by positivity, ?_⟩
    simp only [ht]
    rw [div_le_iff₀ hN]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hi) hσ.le
  have hstep : ∀ i ≤ n, dist (f (t (i + 1))) (f (t i)) < δ / 4 := by
    intro i hi
    refine huc _ (htI _ (by omega)) _ (htI _ (by omega)) ?_
    have e : t (i + 1) - t i = σ / (n + 1 : ℕ) := by simp only [ht]; push_cast; ring
    rw [Real.dist_eq, e, abs_of_pos (div_pos hσ hN), div_lt_iff₀ hN]
    rw [div_lt_iff₀ hη] at hn
    push_cast
    nlinarith
  choose q hq hqa using fun i : ℕ => exists_gaussian_near (f (t (i + 1))) (f 0) (show 0 < δ / 4 by linarith)
  set l : List (ℚ × ℚ) := (List.range n).map q with hl
  have hlen : l.length = n := by simp [hl]
  have hmid : ∀ i < n, vert (f 0) (f σ) l (i + 1)
      = (((q i).1 : ℝ) : ℂ) + (((q i).2 : ℝ) : ℂ) * Complex.I := by
    intro i hi
    have : l[i]? = some (q i) := by simp [hl, hi]
    simp only [vert, this, Option.elim_some]
  have hlast : vert (f 0) (f σ) l (n + 1) = f σ := by
    have : l[n]? = none := by simp [hl]
    simp only [vert, this, Option.elim_none]
  have htlast : t (n + 1) = σ := by simp only [ht]; field_simp
  have ht0 : t 0 = 0 := by simp [ht]
  have hnear : ∀ i ≤ n + 1, dist (vert (f 0) (f σ) l i) (f (t i)) < δ / 2 := by
    intro i hi
    rcases i with - | i
    · rw [ht0]; show dist (f 0) (f 0) < δ / 2; rw [dist_self]; linarith
    · rcases (Nat.succ_le_succ_iff.1 hi).eq_or_lt with h | h
      · rw [h, hlast, htlast, dist_self]; linarith
      · rw [hmid i h]; exact (hq i).trans (by linarith)
  refine ⟨l, fun i hi => ?_, fun i hi => ?_⟩
  · rw [hlen] at hi
    rcases hi.eq_or_lt with h | h
    · rw [h, hlast]; exact hne
    · rw [hmid i h]; exact hqa i
  · rw [hlen] at hi
    have h1 : vert (f 0) (f σ) l i ∈ Metric.ball (f (t i)) δ :=
      Metric.mem_ball.2 ((hnear i (by omega)).trans (by linarith))
    have h2 : vert (f 0) (f σ) l (i + 1) ∈ Metric.ball (f (t i)) δ := by
      refine Metric.mem_ball.2 ?_
      have a1 := hnear (i + 1) (by omega)
      have a2 := hstep i hi
      have a3 := dist_triangle (vert (f 0) (f σ) l (i + 1)) (f (t (i + 1))) (f (t i))
      linarith
    refine ((convex_ball _ _).segment_subset h1 h2).trans (Subset.trans (fun y hy => ?_) hsub)
    exact Metric.mem_thickening_iff.2 ⟨_, ⟨_, htI i (by omega), rfl⟩, hy⟩

lemma auxTrial_spec {e : Exp} {x : DirectedPair} {γ : Ray × Ray} {j : Bool} (h1 : simpleEnd (aux e x γ j))
    (h2 : (aux e x γ j).start = pt (e.seed j))
    (h3 : (aux e x γ j).openTrace ⊆ onSphere (win (Metric.ball (e.seed j) (e.radius j))))
    (h6 : e.seed j ∈ points (win (Metric.ball (e.seed j) (e.radius j))))
    (h4 : (aux e x γ j).finish ∈ (pr x j).trace)
    (h5 : Disjoint ((aux e x γ j).trace \ {(aux e x γ j).finish}) (x.1.trace ∪ x.2.trace)) :
    (auxTrial e x γ j).Simple ∧
      (auxTrial e x γ j).openTrace ⊆ onSphere (win (Metric.ball (e.seed j) (e.radius j))) ∧
      (auxTrial e x γ j).start = pt (e.seed j) ∧ (auxTrial e x γ j).finish ∈ (pr x j).trace ∧
      Disjoint ((auxTrial e x γ j).trace \ {(auxTrial e x γ j).finish}) (x.1.trace ∪ x.2.trace) := by
  obtain ⟨hσ, hinj, hd⟩ := endTime_spec h1
  set r := aux e x γ j with hr
  set σ := endTime r with hσd
  set z := value (r.run σ) with hzd
  have hwin : points (win (Metric.ball (e.seed j) (e.radius j))) = Metric.ball (e.seed j) (e.radius j) :=
    Metric.isOpen_ball.interior_eq
  unfold onSphere at h3 ⊢
  rw [hwin] at h3 h6 ⊢
  have hrc : Continuous r.run := Lib.N17_2Window.continuous_run r
  have hcl : IsClosed (x.1.trace ∪ x.2.trace) :=
    (isCompact_Icc.image (Lib.N17_2Window.continuous_run x.1)).isClosed.union
      (isCompact_Icc.image (Lib.N17_2Window.continuous_run x.2)).isClosed
  have hRo : IsOpen (auxRoom e x j) :=
    Metric.isOpen_ball.inter (hcl.isOpen_compl.preimage (show Continuous pt from OnePoint.continuous_coe))
  have h0σ : r.run 0 ≠ r.run σ := fun h =>
    Set.disjoint_left.1 hd ⟨0, ⟨le_rfl, hσ.1⟩, rfl⟩ ⟨σ, ⟨le_rfl, hσ.2.le⟩, h.symm⟩
  -- every time before 1 is in the room
  have hroom : ∀ u ∈ Ico (0 : ℝ) 1, r.run u ∈ pt '' auxRoom e x j := by
    intro u hu
    have hne : r.run u ≠ r.finish := by
      intro h
      by_cases huσ : σ ≤ u
      · exact hu.2.ne (hinj ⟨huσ, hu.2.le⟩ ⟨hσ.2.le, le_rfl⟩ h)
      · exact Set.disjoint_left.1 hd ⟨u, ⟨hu.1, not_le.1 huσ⟩, rfl⟩ ⟨1, ⟨hσ.2.le, le_rfl⟩, h.symm⟩
    have hoff : r.run u ∉ x.1.trace ∪ x.2.trace :=
      Set.disjoint_left.1 h5 ⟨⟨u, ⟨hu.1, hu.2.le⟩, rfl⟩, hne⟩
    have hball : r.run u ∈ pt '' Metric.ball (e.seed j) (e.radius j) := by
      rcases hu.1.eq_or_lt with h | h
      · rw [← h]; exact ⟨_, h6, h2.symm⟩
      · exact h3 ⟨u, ⟨h, hu.2⟩, rfl⟩
    obtain ⟨y, hy, hyu⟩ := hball
    exact ⟨y, ⟨hy, show pt y ∉ _ from hyu ▸ hoff⟩, hyu⟩
  have hval : ∀ u ∈ Ico (0 : ℝ) 1, pt (value (r.run u)) = r.run u ∧ value (r.run u) ∈ auxRoom e x j := by
    intro u hu
    obtain ⟨y, hy, h⟩ := hroom u hu
    rw [← h]
    exact ⟨rfl, hy⟩
  have h00 : value (r.run 0) = e.seed j := by
    rw [show r.run 0 = pt (e.seed j) from h2]
    rfl
  have hzpt : pt z = r.run σ := (hval σ ⟨hσ.1.le, hσ.2⟩).1
  have hex : ∃ n : ℕ, admissible e x j z (Denumerable.ofNat (List (ℚ × ℚ)) n) := by
    set f : ℝ → ℂ := fun u => value (r.run u) with hfd
    have hsub : Icc (0 : ℝ) σ ⊆ Ico 0 1 := fun u hu => ⟨hu.1, hu.2.trans_lt hσ.2⟩
    have hf : ContinuousOn f (Icc 0 σ) := by
      rw [(show Topology.IsOpenEmbedding (fun w : ℂ => pt w) from
        OnePoint.isOpenEmbedding_coe).isEmbedding.isInducing.continuousOn_iff]
      exact hrc.continuousOn.congr fun u hu => (hval u (hsub hu)).1
    have hfne : f σ ≠ f 0 := by
      intro h
      refine h0σ ?_
      rw [← (hval 0 ⟨le_rfl, one_pos⟩).1, ← hzpt]
      exact congrArg pt h.symm
    obtain ⟨l, hl1, hl2⟩ := exists_vertices hRo hσ.1 hf (fun u hu => (hval u (hsub hu)).2) hfne
    rw [show f 0 = e.seed j from h00] at hl1 hl2
    refine ⟨@Encodable.encode _ Denumerable.toEncodable l, ?_⟩
    rw [Denumerable.ofNat_encode]
    exact ⟨hl1, hl2⟩
  set l := Denumerable.ofNat (List (ℚ × ℚ)) (Nat.find hex) with hld
  have hT : auxTrial e x γ j = Curve.ofFun (splice (chain (vert (e.seed j) z l) l.length) (endPath r)) := by
    unfold auxTrial
    exact dif_pos hex
  obtain ⟨hl1, hl2⟩ : admissible e x j z l := Nat.find_spec hex
  obtain ⟨c1, c2, c3, c4, c5⟩ := chain_spec (vert (e.seed j) z l) (auxRoom e x j) l.length hl1 hl2
  have hlast : vert (e.seed j) z l (l.length + 1) = z := by
    simp [vert]
  rw [hlast] at c4
  have hmaps : MapsTo (fun t : ℝ => σ + (1 - σ) * t) unitInterval (Icc σ 1) := by
    intro t ht
    have a1 : 0 ≤ (1 - σ) * t := mul_nonneg (by linarith [hσ.2]) ht.1
    have a2 : (1 - σ) * t ≤ 1 - σ := mul_le_of_le_one_right (by linarith [hσ.2]) ht.2
    exact ⟨by linarith, by linarith⟩
  have hEc : ContinuousOn (endPath r) unitInterval :=
    (hrc.comp (continuous_const.add (continuous_const.mul continuous_id))).continuousOn
  have hEi : InjOn (endPath r) unitInterval :=
    hinj.comp (fun a _ b _ h => mul_left_cancel₀ (by linarith [hσ.2] : (1 - σ) ≠ 0) (add_left_cancel h)) hmaps
  have hE0 : endPath r 0 = pt z := by
    rw [hzpt]
    exact congrArg r.run (show σ + (1 - σ) * 0 = σ by ring)
  have hE1 : endPath r 1 = r.finish := congrArg r.run (show σ + (1 - σ) * 1 = 1 by ring)
  have hmeet : ∃ t ∈ unitInterval, chain (vert (e.seed j) z l) l.length t ∈ endPath r '' unitInterval :=
    ⟨1, ⟨zero_le_one, le_rfl⟩, 0, ⟨le_rfl, zero_le_one⟩, by rw [c4, hE0]⟩
  have hne : chain (vert (e.seed j) z l) l.length 0 ≠ endPath r 1 := by
    rw [c3, hE1]
    intro h
    exact Set.disjoint_left.1 hd ⟨0, ⟨le_rfl, hσ.1⟩, show r.run 0 = r.finish from h2.trans h⟩
      ⟨1, ⟨hσ.2.le, le_rfl⟩, rfl⟩
  obtain ⟨a1, a2, a3, a4, a5⟩ := splice_spec c1 c2 hEc hEi hmeet hne
  set G := splice (chain (vert (e.seed j) z l) l.length) (endPath r) with hGd
  have hGroom : ∀ s ∈ unitInterval, s ≠ 1 → G s ∈ pt '' auxRoom e x j := by
    intro s hs hs1
    rcases a5 s hs with ⟨t, ht, h⟩ | ⟨t, ht, h⟩
    · rw [← h]; exact c5 t ht
    · have ht1 : t ≠ 1 := by
        intro h'
        refine hs1 (a2 hs ⟨zero_le_one, le_rfl⟩ ?_)
        rw [← h, h', a4]
      rw [← h]
      refine hroom _ ⟨le_trans hσ.1.le (hmaps ht).1, lt_of_le_of_ne (hmaps ht).2 fun h' => ht1 ?_⟩
      have : (1 - σ) * t = (1 - σ) * 1 := by linarith
      exact mul_left_cancel₀ (by linarith [hσ.2] : (1 - σ) ≠ 0) this
  obtain ⟨φ, -, -, -, p0, p1, p5, p6⟩ := Lib.N11_1FinFin.clock_exists a1
  have hstart : (Curve.ofFun G).start = pt (e.seed j) := by
    have := p6 0 ⟨le_rfl, zero_le_one⟩
    rw [p0] at this
    exact this.trans (a3.trans c3)
  have hfin : (Curve.ofFun G).finish = r.finish := by
    have := p6 1 ⟨zero_le_one, le_rfl⟩
    rw [p1] at this
    exact this.trans (a4.trans hE1)
  have hrun : ∀ t ∈ unitInterval, t ≠ 1 → (Curve.ofFun G).run t ∈ pt '' auxRoom e x j := by
    intro t ht ht1
    obtain ⟨s, hs, hst⟩ := p5 t ht
    rw [← hst, p6 s hs]
    refine hGroom s hs fun h => ht1 ?_
    rw [← hst, h, p1]
  rw [hT]
  refine ⟨simple_of_injOn a1 a2, ?_, hstart, hfin ▸ h4, ?_⟩
  · rintro y ⟨t, ht, rfl⟩
    exact image_mono (fun w hw => hw.1) (hrun t ⟨ht.1.le, ht.2.le⟩ ht.2.ne)
  · refine Set.disjoint_left.2 ?_
    rintro y ⟨⟨t, ht, rfl⟩, hy⟩
    have ht1 : t ≠ 1 := fun h => hy (by rw [h]; rfl)
    obtain ⟨w, hw, h⟩ := hrun t ht ht1
    rw [← h]
    exact hw.2

/-! ### The observation -/

/-- What is not read off directly: receiver ends, jumps of the outer datum, offsets. -/
abbrev Dec := (Bool → ℝ × ℝ) × Marks × (Bool → ℤ)

abbrev Marking := Exp → Curve × Curve → Dec

/-- What E4 supplies. `dec`: the marks of the outer paths. `field`: a sampler of the regular disk field of the cut
region, from the cut, the two paths and one uniform number. It is read on success only. A member: the Borel
isomorphism turns the number into independent Gaussians, and the sampler is the Gaussian field in the complement of the
two paths in the region, with the boundary values of the flow lines (26.2, 26.6). -/
structure Decor where
  dec : Marking
  field : AnnularCut × DirectedPair × ℝ → PlaneField

instance : CoeFun Decor (fun _ => Marking) := ⟨Decor.dec⟩

def obs (e : Exp) (δ : Decor) (x : DirectedPair) (γ : Ray × Ray) : OuterObservation :=
  let m := (line e x γ false, line e x γ true)
  ⟨m, (δ e m).1, (δ e m).2.1, (δ e m).2.2, e.seed, fun j => (e.seed j, e.radius j)⟩

/-- The success conditions which do not concern the cut and do not depend on `δ` (IG.tex 35393-35484). The region of the
observation depends on the two lines only. The order of the two observed lines is not asked apart: their tails are tails of
`x.1` and `x.2`, ordered by the third clause. An observed line starts at its seed, so it has no lift in the sense of
`Passage.lifts` (a line from 0 to infinity). -/
def Base (e : Exp) (x : DirectedPair) (γ : Ray × Ray) : Prop :=
  let U := connectedComponentIn (((line e x γ false).trace ∪ (line e x γ true).trace)ᶜ) (pt 0)
  x.1 ∈ properCurves ∧ x.2 ∈ properCurves ∧ orderedLifts (liftA x) (liftB x) x ∧
  e.side false ≠ e.side true ∧
  Disjoint (aux e x γ false).trace (aux e x γ true).trace ∧
  Disjoint (points (win (Metric.ball (e.seed false) (e.radius false))))
    (points (win (Metric.ball (e.seed true) (e.radius true)))) ∧
  ∀ j : Bool, (∃ l, lensProp e x j l) ∧ (∃ u ∈ H, (lensOf e x j).liftMap u = e.logSeed j) ∧
    (∃ y, landsAt e x j (rayOf γ j) y ∧ (aux e x γ j).finish = pt ((lensOf e x j).project (y : ℂ))) ∧
    simpleEnd (aux e x γ j) ∧ (aux e x γ j).start = pt (e.seed j) ∧
    (aux e x γ j).openTrace ⊆ onSphere (win (Metric.ball (e.seed j) (e.radius j))) ∧
    e.seed j ∈ points (win (Metric.ball (e.seed j) (e.radius j))) ∧
    (aux e x γ j).finish ∈ (pr x j).trace ∧
    Disjoint ((aux e x γ j).trace \ {(aux e x γ j).finish}) (x.1.trace ∪ x.2.trace) ∧
    (line e x γ j).finish = pole ∧ (line e x γ j).times pole = {1} ∧
    (pr x j).run '' Ico 0 (arrive e x γ j) ⊆ U ∧
    (aux e x γ j).finish ∈ (line e x γ j).run '' e.arc j ∧
    (∀ τ ∈ unitInterval, (pr x j).run τ ∈ (line e x γ j).run '' e.arc j → ∀ i : Bool,
      ((pr x j).part τ 1).trace ∩ (aux e x γ i).trace ⊆ {(aux e x γ i).finish}) ∧
    -- the receiver arc is a free arc of the boundary of the region
    Icc ((e.2.2.2.2 j).1 : ℝ) ((e.2.2.2.2 j).2 : ℝ) ⊆ Ioo 0 1 ∧
    Disjoint ((line e x γ j).run '' e.arc j) (line e x γ (!j)).trace ∧
    (∀ τ ∈ e.arc j, (line e x γ j).times ((line e x γ j).run τ) = {τ}) ∧
    (line e x γ j).run '' e.arc j ⊆ frontier U ∧
    -- the whole initial portion of the line, up to the end of the arc, is in the disk of the seed (IG.tex, before
    -- lem:annobserver)
    (line e x γ j).run '' Icc 0 ((e.2.2.2.2 j).2 : ℝ) ⊆ onSphere (win (Metric.ball (e.seed j) (e.radius j)))

/-! ### The cut -/

def crossProp (I : AnnularCut) (x : DirectedPair) (B : DirectedPair) : Prop :=
  I.crossing B ∧ pole ∉ B.1.trace ∧ pole ∉ B.2.trace ∧ logCrossing I false x.1 B.1 ∧ logCrossing I true x.2 B.2 ∧
    (let A := B.1.map (I.logPoint ∘ value)
     let A' := B.2.map (I.logPoint ∘ value)
     let C := I.outer.append (A, A')
     C.1 = x.1.after (x.1.through {A.start}) ∧ C.2 = x.2.after (x.2.through {A'.start}))

instance : Nonempty AnnularCut :=
  ⟨⟨⟨(default, default), fun _ => (0, 0), [], fun _ => 0, fun _ => 0, fun _ => (0, 0)⟩, default, 0, 0, 0, 0⟩⟩

/-- What the cut at capacity `s` must be. The driver has no prescribed turn: the offsets of
the observation are given, and `crossing` (the first path lands in the lifted receiver) fixes the lift of the tip. -/
def cutProp (o : OuterObservation) (x : DirectedPair) (s : ℝ) (I : AnnularCut) : Prop :=
  I.outer = o ∧ I.stub = orderedPrefix x.1 s ∧ I.time = s ∧ I.marked ∧ I.separated ∧ I.stubMark ∧
    ∃ B, crossProp I x B

def cut (o : OuterObservation) (x : DirectedPair) (s : ℝ) : AnnularCut :=
  Classical.epsilon (cutProp o x s)

def stubHull (A : Curve) : Set Sph := (connectedComponentIn A.traceᶜ pole)ᶜ

def CutGood (o : OuterObservation) (x : DirectedPair) (s : ℝ) : Prop :=
  singleTip x.1 s ∧ (orderedPrefix x.1 s).finish ∉ x.2.trace ∧ (∃ I, cutProp o x s I) ∧
    x.1.run (x.1.firstTime (frontier o.region)) ∈ o.paths.1.trace ∧
    x.1.run (x.1.firstTime (frontier o.region)) ≠ pole

/-- A good cut with stub in the region and modulus above `D`. -/
def DeepCut (u D : ℝ) (o : OuterObservation) (x : DirectedPair) (k : ℕ) : Prop :=
  stubHull (orderedPrefix x.1 (u - (k : ℝ))) ⊆ o.region ∧ CutGood o x (u - (k : ℝ)) ∧
    D < (cut o x (u - (k : ℝ))).modulus

/-- The radius of the largest open disk about 0 inside the region of the observation and the unit disk. -/
def rootRadius (o : OuterObservation) : ℝ := Metric.infDist (0 : ℂ) (pt ⁻¹' o.region ∩ Metric.ball 0 1)ᶜ

/-- The level of the cut, read from the observation alone. At this level `4 e^(u-k)`, the radius of a disk which holds the
stub (Koebe), is at most `rootRadius o / 128` and at most `rootRadius o * e^(-2D) / 8192`. -/
def cutLevel (u D : ℝ) (o : OuterObservation) : ℕ :=
  ⌈u - Real.log (rootRadius o) + max (Real.log 128) (2 * D + Real.log 8192)⌉₊

/-! ### The trial -/

def goodTrial (e : Exp) (δ : Decor) (I : AnnularCut) (x : DirectedPair) (γ : Ray × Ray) (v : ℝ) :
    OuterTrial :=
  ⟨obs e δ x γ, I, (auxTrial e x γ false, auxTrial e x γ true), Classical.epsilon (crossProp I x), x,
    δ.field (I, x, v), true⟩

def badTrial (e : Exp) (δ : Decor) (x : DirectedPair) (γ : Ray × Ray) : OuterTrial :=
  ⟨obs e δ x γ, ⟨obs e δ x γ, default, 0, 0, 0, 0⟩, (aux e x γ false, aux e x γ true), default, x,
    Classical.ofNonempty, false⟩

def Succeeds (e : Exp) (δ : Decor) (u D : ℝ) (x : DirectedPair) (γ : Ray × Ray) : Prop :=
  Base e x γ ∧ DeepCut u D (obs e δ x γ) x (cutLevel u D (obs e δ x γ))

def trialMap (e : Exp) (δ : Decor) (u D : ℝ) (x : DirectedPair) (γ : Ray × Ray) (v : ℝ) : OuterTrial :=
  if h : Succeeds e δ u D x γ then
    goodTrial e δ (cut (obs e δ x γ) x (u - (cutLevel u D (obs e δ x γ) : ℝ))) x γ v
  else badTrial e δ x γ

/-! ### The source of one experiment -/

structure Source (p : PairParameters) (J : Measure DirectedPair) (e : Exp) where
  Ω : Type
  [ms : MeasurableSpace Ω]
  [sb : StandardBorelSpace Ω]
  [ne : Nonempty Ω]
  μ : Measure Ω
  [fin : IsFiniteMeasure μ]
  X : Ω → DirectedPair
  Γ : Ω → Ray × Ray
  hX : AEMeasurable X μ
  hΓ : AEMeasurable Γ μ
  law : μ.map X = J
  auxiliaries : ∀ (B : Set DirectedPair) (C : Set (Ray × Ray)), MeasurableSet B → MeasurableSet C →
    μ {ω | X ω ∈ B ∧ Γ ω ∈ C} = ∫⁻ x in B, ((auxLaw p e x false).prod (auxLaw p e x true)) C ∂ J
  /-- The number for the field: uniform, independent of the paths and the rays. -/
  U : Ω → ℝ
  hU : AEMeasurable U μ
  noise : μ.map (fun ω => ((X ω, Γ ω), U ω)) =
    (μ.map (fun ω => (X ω, Γ ω))).prod (volume.restrict (Ioo (0 : ℝ) 1))

attribute [instance] Source.ms Source.sb Source.ne Source.fin

variable {p : PairParameters} {J : Measure DirectedPair} {e : Exp}

def Source.trial (S : Source p J e) (δ : Decor) (u D : ℝ) (ω : S.Ω) : OuterTrial :=
  trialMap e δ u D (S.X ω) (S.Γ ω) (S.U ω)

/-- A member of `Source`: any sample `(X, Γ)` with the two laws, times the unit interval. -/
def Source.ofPairs {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (X : Ω → DirectedPair) (Γ : Ω → Ray × Ray) (hX : AEMeasurable X μ)
    (hΓ : AEMeasurable Γ μ) (law : μ.map X = J)
    (aux : ∀ (B : Set DirectedPair) (C : Set (Ray × Ray)), MeasurableSet B → MeasurableSet C →
      μ {ω | X ω ∈ B ∧ Γ ω ∈ C} = ∫⁻ x in B, ((auxLaw p e x false).prod (auxLaw p e x true)) C ∂ J) :
    Source p J e := by
  let ν : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  have hν : IsProbabilityMeasure ν := ⟨by simp [ν]⟩
  have hfst : (μ.prod ν).map Prod.fst = μ := by
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  have hXf : AEMeasurable (fun ω : Ω × ℝ => X ω.1) (μ.prod ν) := hX.comp_fst
  have hΓf : AEMeasurable (fun ω : Ω × ℝ => Γ ω.1) (μ.prod ν) := hΓ.comp_fst
  have hpair : AEMeasurable (fun ω => (X ω, Γ ω)) μ := hX.prodMk hΓ
  refine
    { Ω := Ω × ℝ
      μ := μ.prod ν
      X := fun ω => X ω.1
      Γ := fun ω => Γ ω.1
      hX := hXf
      hΓ := hΓf
      law := ?_
      auxiliaries := fun B C hB hC => ?_
      U := Prod.snd
      hU := measurable_snd.aemeasurable
      noise := ?_ }
  · have h : AEMeasurable X ((μ.prod ν).map Prod.fst) := by rw [hfst]; exact hX
    rw [show (fun ω : Ω × ℝ => X ω.1) = X ∘ Prod.fst from rfl,
      ← AEMeasurable.map_map_of_aemeasurable h measurable_fst.aemeasurable, hfst, law]
  · have h : {ω : Ω × ℝ | X ω.1 ∈ B ∧ Γ ω.1 ∈ C} = {ω | X ω ∈ B ∧ Γ ω ∈ C} ×ˢ univ := by
      ext ω; simp
    rw [h, Measure.prod_prod, measure_univ, mul_one, aux B C hB hC]
  · have h : AEMeasurable (fun ω => (X ω, Γ ω)) ((μ.prod ν).map Prod.fst) := by rw [hfst]; exact hpair
    have h1 : (μ.prod ν).map (fun ω : Ω × ℝ => (X ω.1, Γ ω.1)) = μ.map (fun ω => (X ω, Γ ω)) := by
      rw [show (fun ω : Ω × ℝ => (X ω.1, Γ ω.1)) = (fun ω => (X ω, Γ ω)) ∘ Prod.fst from rfl,
        ← AEMeasurable.map_map_of_aemeasurable h measurable_fst.aemeasurable, hfst]
    have hm := hpair.measurable_mk
    have e1 : (fun ω : Ω × ℝ => ((X ω.1, Γ ω.1), ω.2)) =ᵐ[μ.prod ν]
        Prod.map (hpair.mk _) id := by
      have := (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := ν)).ae_eq_comp hpair.ae_eq_mk
      filter_upwards [this] with ω hω
      exact Prod.ext hω rfl
    rw [h1, Measure.map_congr e1, Measure.map_congr hpair.ae_eq_mk,
      ← Measure.map_prod_map μ ν hm measurable_id, Measure.map_id]

def Source.R (S : Source p J e) (δ : Decor) (u D : ℝ) : Measure OuterTrial :=
  S.μ.map (S.trial δ u D)

/-! ### The words of 81.2 (copied from `Root81_2.lean) -/

def onSuccess (R : Measure OuterTrial) : Measure OuterTrial := R.restrict {x | x.test = true}

def EndsBeforePole (R : Measure OuterTrial) : Prop :=
  ∀ᵐ x ∂onSuccess R,
    x.observation.paths.1.firstTime {(x.crossing.1.map (x.data.logPoint ∘ value)).finish} <
      x.observation.paths.1.firstTime {pole}

/-- **H(u)**: almost surely both paths, the second read from its other end, have single tips at all levels `u + r`,
`r` rational. Every piece takes it; the retained levels are `u + s`, `u + t` and the cuts are at `u - k`. At `u = 0`
it is supplied only at the very end, after 77.1. -/
def SingleTips (P : Measure DirectedPair) (u : ℝ) : Prop :=
  ∀ᵐ x ∂ P, ∀ r : ℚ, singleTip x.1 (u + r) ∧ singleTip (invertedReverse x.1) (u + r)

def ExperimentsEndWell : Prop := ∀ (p : PairParameters) (P : Measure DirectedPair),
    p.good → OrderedResampling p P → ∀ u : ℝ, SingleTips P u →
    ∃ N : ℕ,
      (∃ s t : ℚ, s ≤ -(N : ℚ) ∧ t ≤ -(N : ℚ) ∧ 0 < P {x | singleEnds x.1 (u + s) (u + t)}) ∧
      ∀ s t : ℚ, s ≤ -(N : ℚ) → t ≤ -(N : ℚ) →
      let F := fun x : DirectedPair => retainedPair x.1 (u + s) (u + t)
      let J := P.restrict {x | singleEnds x.1 (u + s) (u + t)}
      ∃ (R : ℕ → Measure OuterTrial) (L : ℕ → (Curve × Curve × ℤ) → Measure OuterTrial),
        (∀ n, (R n).map OuterTrial.full = J ∧ OuterTrial.observationKernel p (R n) ∧
          Given (R n) (fun x => F x.full) id (L n) ∧ (∀ D : ℝ, ∃ R', OuterTrial.deeper p (R n) R' D) ∧
          EndsBeforePole (R n)) ∧
        ∀ᵐ z ∂ J.map F, ∃ n, 0 < L n z {x | x.test = true}

/-! ### Open pieces -/

theorem geometry_ae (p : PairParameters) (P : Measure DirectedPair) (hp : p.good)
    (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) :
    ∀ᵐ x ∂ P, x.1 ∈ properCurves ∧ stubGeometry x.1 ∧ stubGeometry (invertedReverse x.1) := by
  sorry

/-- For levels `u + s, u + t ≤ -2` the two retained stubs are in order and end in single tips, almost surely:
`singleTip` from `SingleTips` and `capTime (u + s) < outerTime (u + t)` by the Koebe bounds (the prefix is in
`|z| ≤ 4e^(u+s)`, the end in `|z| ≥ e^(-(u+t))/4`). So the restriction of `P` to `singleEnds` is `P`, and every piece
below takes `J = P`. For larger levels the event is a condition on the crossing and the pieces would be false. Writer:
the author. -/
theorem ends_ae (p : PairParameters) (P : Measure DirectedPair) (hp : p.good) (hP : OrderedResampling p P)
    (u : ℝ) (hu : SingleTips P u) (s t : ℚ) (hs : u + s ≤ -2) (ht : u + t ≤ -2) :
    ∀ᵐ x ∂ P, singleEnds x.1 (u + s) (u + t) := by
  sorry

theorem retained_measurable (p : PairParameters) (P : Measure DirectedPair) (hp : p.good)
    (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (s t : ℚ) :
    NullMeasurableSet {x : DirectedPair | singleEnds x.1 (u + s) (u + t)} P ∧
      AEMeasurable (fun x : DirectedPair => retainedPair x.1 (u + s) (u + t))
        (P.restrict {x | singleEnds x.1 (u + s) (u + t)}) := by
  sorry

/-- E3a. The experiment can be sampled. A member: the paths and one uniform variable, the two rays a measurable
function of them with the laws `auxLaw` (the flow rays of 24.x in the two lens charts, independent). -/
theorem source_exists (p : PairParameters) (P J : Measure DirectedPair) (hp : p.good)
    (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (hJ : J = P) (e : Exp) : Nonempty (Source p J e) := by
  sorry

/-- E3m. Measurability of the trial. -/
theorem trial_measurable (p : PairParameters) (P J : Measure DirectedPair) (hp : p.good)
    (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (hJ : J = P) (e : Exp) (S : Source p J e)
    (δ : Decor) (hδ : ∀ e, Measurable (δ e)) (hf : Measurable δ.field) (D : ℝ) :
    AEMeasurable (S.trial δ u D) S.μ := by
  sorry

/-! ### The coupling clause of the two crossings (lem:annobserver (2)) -/

/-- The tests of the moving path: first match in a chamber, and crossing together with the held path. -/
def Tests (I : AnnularCut) (A : Curve) (second : Bool) : Set Curve :=
  {B | (∃ D ∈ I.disks A second, I.firstMatch D second B) ∧ I.crossing (if second then (A,B) else (B,A))}

/-- The chamber clauses with the moving pieces given as flow lines of fields: in each chamber `D` which does not reach
the other edge, a field `G D` with the law of the word of `D` (the banks are those of the held path, the stub and the
outer observation), and the piece of the moving path in the chart of `D` is its flow line `graphPath`. The other four
clauses are those of `ChamberPart`. -/
def FlowPart (I : AnnularCut) (p : PairParameters) (A : Curve) (second : Bool) (ν : Measure Curve) : Prop :=
  let L := I.disks A second
  let S := {D ∈ L | Disjoint (closure D.U) I.oneEdge}
  (∃ G : Chamber → Curve → HField,
    (∀ D ∈ S, (I.word p second A D).ordered ∧
      HasLawOn ν (G D) ((I.word p second A D).field p.q) ∧
      ∀ᵐ B ∂ν, (D.piece B).map (InverseOn D.chart (closure half)) =
        graphPath p.q (I.word p second A D) (G D B)) ∧
    iIndepFun (fun D : S => fun B => (D.val.piece B,G D.val B)) ν) ∧
  (∃ D ∈ L, (closure D.U ∩ I.oneEdge).Nonempty ∧
    ∃ w : Word, I.terminalWord p second A D w ∧
      let F := (inChart D.chart (chordal p.q w)).map (fun B => B.through I.oneEdge)
      Given ν (fun B => B.through {D.enter}) (fun B => B.after (B.through {D.enter}))
        (fun _ => F)) ∧
  (∀ᵐ B ∂ν, ∀ D ∈ S, ∀ C ∈ S, D ≠ C → D.prior C B ∨ C.prior D B) ∧
  (∀ᵐ B ∂ν, I.ordered (if second then (A,B) else (B,A)))

/-- THE CLAUSE proposed for `Observed.local_obs`, on the same `Q`; `j` is the held path. The success part of `Q` is a
law `ρ` of (cut data, held crossing), then the moving crossing drawn by `κ` from the fields left by the held path, with
the tests imposed. -/
def FlowClause (p : PairParameters) (Q : Measure OuterTrial) (j : Bool) : Prop :=
  ∃ (ρ : Measure (AnnularCut × Curve)) (κ : AnnularCut × Curve → Measure Curve),
    (∀ z, IsProbabilityMeasure (κ z)) ∧
    AEMeasurable (fun z => (κ z).restrict (Tests z.1 z.2 (!j))) ρ ∧
    (∀ (A : Set (AnnularCut × Curve)) (B : Set Curve), MeasurableSet A → MeasurableSet B →
      Q {x | ((x.data, pr x.crossing j) ∈ A ∧ pr x.crossing (!j) ∈ B) ∧ x.test = true} =
        ∫⁻ z in A, κ z (B ∩ Tests z.1 z.2 (!j)) ∂ρ) ∧
    ∀ᵐ z ∂ρ, 0 < κ z (Tests z.1 z.2 (!j)) → FlowPart z.1 p z.2 (!j) (κ z)

/-- What the cuts may use of `δ` on `Base`: a good observation, matched receivers (so the offsets order them), and each
path, read in the disk chart, arrives at its receiver. -/
def DecorGood (p : PairParameters) (e : Exp) (δ : Decor) (x : DirectedPair) (γ : Ray × Ray) : Prop :=
  let M := obs e δ x γ
  M.good ∧ M.matched p ∧ ∀ j : Bool, ∃ θ ∈ M.receivers j,
    Tendsto (fun t => InverseOn M.diskChart disc ((pr x j).run t)) (𝓝[<] (arrive e x γ j)) (𝓝 (pt (cis θ)))

/-- What E4 gives about the decoration `δ`. -/
structure Observed (p : PairParameters) (P : Measure DirectedPair) (u : ℝ) (δ : Decor) : Prop where
  measurable : ∀ e, Measurable (δ e)
  field_measurable : Measurable δ.field
  /-- `DecorGood`. -/
  good : ∀ (J : Measure DirectedPair), (J = P) → ∀ (e : Exp) (S : Source p J e),
    ∀ᵐ ω ∂ S.μ, Base e (S.X ω) (S.Γ ω) → DecorGood p e δ (S.X ω) (S.Γ ω)
  /-- The cuts. On `Base` every stub inside the region gives a good cut (E1, E2, lem:singlestub and the receivers), and at
  the level `cutLevel u D` of the observation the stub lies in the region and the cut is deeper than `D`. -/
  cuts : ∀ (J : Measure DirectedPair), (J = P) → ∀ (e : Exp) (S : Source p J e),
    ∀ᵐ ω ∂ S.μ, Base e (S.X ω) (S.Γ ω) →
      (∀ k : ℕ, stubHull (orderedPrefix (S.X ω).1 (u - (k : ℝ))) ⊆ (obs e δ (S.X ω) (S.Γ ω)).region →
        CutGood (obs e δ (S.X ω) (S.Γ ω)) (S.X ω) (u - (k : ℝ))) ∧
      ∀ D : ℝ, stubHull (orderedPrefix (S.X ω).1 (u - (cutLevel u D (obs e δ (S.X ω) (S.Γ ω)) : ℝ))) ⊆
          (obs e δ (S.X ω) (S.Γ ω)).region ∧
        D < (cut (obs e δ (S.X ω) (S.Γ ω)) (S.X ω) (u - (cutLevel u D (obs e δ (S.X ω) (S.Γ ω)) : ℝ))).modulus
  /-- For either held path the success law comes from a local observation, and the receivers are compatible. -/
  local_obs : ∀ (J : Measure DirectedPair), (J = P) → ∀ (e : Exp) (S : Source p J e) (D : ℝ),
    (∀ s, ∃ Q : Measure OuterTrial, OuterTrial.gaussianAfter Q p s ∧ OuterTrial.tested Q ∧
      Q.restrict {x | x.test = true} = onSuccess (S.R δ u D) ∧ FlowClause p Q s) ∧
    ∀ᵐ x ∂onSuccess (S.R δ u D), x.observation.matched p

/-- The two events read on the law of the trial are null measurable. Proved from `trial_measurable` in
`EndsBeforePole.lean` 71fe5d48d2c2 (`success_nullMeasurable`, `ends_nullMeasurable`), to be joined over the
real modules. -/
theorem trial_events (p : PairParameters) (P J : Measure DirectedPair) (hp : p.good)
    (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (hJ : J = P) (e : Exp) (S : Source p J e)
    (δ : Decor) (hδ : Observed p P u δ) (D : ℝ) :
    NullMeasurableSet {x : OuterTrial | x.success} (S.R δ u D) ∧
      NullMeasurableSet {x : OuterTrial | x.observation.paths.1.firstTime
          {(x.crossing.1.map (x.data.logPoint ∘ value)).finish} <
        x.observation.paths.1.firstTime {pole}} (onSuccess (S.R δ u D)) := by
  sorry

/-- E4. -/
theorem observed_exists (p : PairParameters) (P : Measure DirectedPair) (hp : p.good)
    (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) : ∃ δ, Observed p P u δ := by
  sorry

/-- E5. -/
theorem rules (p : PairParameters) (P J : Measure DirectedPair) (hp : p.good)
    (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (hJ : J = P) (δ : Decor) (hδ : Observed p P u δ)
    (e : Exp) (S : Source p J e) (D : ℝ) :
    let M := normalize (onSuccess (S.R δ u D))
    Conditional M (fun x => x.data) OuterTrial.crossing (fun I => I.twoRules p) ∧
    Conditional M (fun x => (x.data, x.full.1)) (fun x => x.crossing.2)
      (fun z N => ∃ A : Curve, logCrossing z.1 false z.2 A ∧ z.1.crossingKernel p A true N) ∧
    Conditional M (fun x => (x.data, x.full.2)) (fun x => x.crossing.1)
      (fun z N => ∃ A : Curve, logCrossing z.1 true z.2 A ∧ z.1.crossingKernel p A false N) := by
  sorry

/-- E6. Every set of retained data of positive mass is reached with success by some experiment. -/
theorem positive (p : PairParameters) (P : Measure DirectedPair) (hp : p.good)
    (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) :
    ∃ N : ℕ, ∀ s t : ℚ, s ≤ -(N : ℚ) → t ≤ -(N : ℚ) →
      ∀ B : Set (Curve × Curve × ℤ), MeasurableSet B →
        0 < (P.restrict {x | singleEnds x.1 (u + s) (u + t)}).map (fun x => retainedPair x.1 (u + s) (u + t)) B →
        ∃ e : Exp, ∀ S : Source p (P.restrict {x | singleEnds x.1 (u + s) (u + t)}) e,
          0 < S.μ {ω | Base e (S.X ω) (S.Γ ω) ∧ retainedPair (S.X ω).1 (u + s) (u + t) ∈ B} := by
  sorry

/-! ### Glue (proved) -/

theorem given_of_standardBorel {Ω Z X : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [Nonempty Ω] [MeasurableSpace Z] [MeasurableSpace X] (μ : Measure Ω) [IsFiniteMeasure μ]
    (T : Ω → X) (hT : Measurable T) (G : X → Z) (hG : AEMeasurable G (μ.map T)) :
    ∃ L : Z → Measure X, Given (μ.map T) G id L := by
  set G' := hG.mk G with hG'
  have hm : Measurable G' := hG.measurable_mk
  have hae : G =ᵐ[μ.map T] G' := hG.ae_eq_mk
  set κ := condDistrib (id : Ω → Ω) (G' ∘ T) μ with hκ
  have hmap : (μ.map T).map G = μ.map (G' ∘ T) := by
    rw [Measure.map_congr hae, Measure.map_map hm hT]
  have hL : Measurable fun z => (κ z).map T :=
    (Measure.measurable_map T hT).comp κ.measurable
  refine ⟨fun z => (κ z).map T, hG, aemeasurable_id, hL.aemeasurable,
    Eventually.of_forall fun z => (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).2 inferInstance, ?_⟩
  intro A B hA hB
  set A' := G' ⁻¹' A with hA'
  have hA'm : MeasurableSet A' := hm hA
  have e1 : (G ⁻¹' A : Set X) =ᵐ[μ.map T] (A' : Set X) := by
    filter_upwards [hae] with x hx
    show (G x ∈ A) = (G' x ∈ A)
    rw [hx]
  have e2 : (μ.map T) {ω | G ω ∈ A ∧ id ω ∈ B} = (μ.map T) (A' ∩ B) :=
    measure_congr (e1.inter (ae_eq_refl B))
  have hk : Measurable fun x => (κ (G' x)).map T B :=
    (Measure.measurable_coe hB).comp (hL.comp hm)
  have e3 : ∫⁻ ω in G ⁻¹' A, (κ (G ω)).map T B ∂(μ.map T)
      = ∫⁻ ω in A', (κ (G' ω)).map T B ∂(μ.map T) := by
    rw [Measure.restrict_congr_set e1]
    refine lintegral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [hae] with x hx
    rw [hx]
  rw [e2, e3, setLIntegral_map hA'm hk hT, Measure.map_apply hT (hA'm.inter hB)]
  have hd : (μ.map (G' ∘ T)) ⊗ₘ κ = μ.map (fun a => ((G' ∘ T) a, a)) :=
    compProd_map_condDistrib (hm.comp hT).aemeasurable aemeasurable_id
  have h1 := congrArg (fun m : Measure (Z × Ω) => m (A ×ˢ (T ⁻¹' B))) hd
  rw [Measure.compProd_apply_prod hA (hT hB), setLIntegral_map hA
    (Kernel.measurable_coe _ (hT hB)) (hm.comp hT)] at h1
  have h2 : (μ.map (fun a => ((G' ∘ T) a, a))) (A ×ˢ (T ⁻¹' B))
      = μ ((G' ∘ T) ⁻¹' A ∩ T ⁻¹' B) :=
    Measure.map_apply ((hm.comp hT).prodMk measurable_id) (hA.prod (hT hB))
  refine (show μ ((G' ∘ T) ⁻¹' A ∩ T ⁻¹' B) = _ from (h1.trans h2).symm).trans ?_
  refine lintegral_congr fun ω => ?_
  exact (Measure.map_apply hT hB).symm

theorem ae_exists_pos {X Z : Type} [MeasurableSpace X] [MeasurableSpace Z]
    (R : ℕ → Measure X) (G : X → Z) (L : ℕ → Z → Measure X) (ν : Measure Z)
    (hL : ∀ n, Given (R n) G id (L n)) (hν : ∀ n, (R n).map G = ν) (C : Set X)
    (hC : MeasurableSet C)
    (hpos : ∀ B : Set Z, MeasurableSet B → 0 < ν B → ∃ n, 0 < R n {x | x ∈ C ∧ G x ∈ B}) :
    ∀ᵐ z ∂ν, ∃ n, 0 < L n z C := by
  have hk (n : ℕ) : AEMeasurable (fun z => L n z C) ν := by
    have h := (hL n).2.2.1
    rw [hν n] at h
    exact (Measure.measurable_coe hC).comp_aemeasurable h
  set f := fun n => (hk n).mk _ with hf
  have hfm (n : ℕ) : Measurable (f n) := (hk n).measurable_mk
  have hfe : ∀ᵐ z ∂ν, ∀ n, L n z C = f n z := ae_all_iff.2 fun n => (hk n).ae_eq_mk
  set B := ⋂ n, f n ⁻¹' {0} with hB
  have hBm : MeasurableSet B :=
    MeasurableSet.iInter fun n => hfm n (measurableSet_singleton 0)
  have hB0 : ν B = 0 := by
    by_contra h
    obtain ⟨n, hn⟩ := hpos B hBm (pos_iff_ne_zero.2 h)
    have h1 := (hL n).2.2.2.2 B C hBm hC
    have e : {x | x ∈ C ∧ G x ∈ B} = {ω | G ω ∈ B ∧ id ω ∈ C} := by
      ext x
      exact and_comm
    have hG : AEMeasurable G (R n) := (hL n).1
    have h2 : ∫⁻ ω in G ⁻¹' B, L n (G ω) C ∂(R n) = 0 := by
      have hz : ∀ᵐ z ∂(R n).map G, z ∈ B → L n z C = 0 := by
        rw [hν n]
        filter_upwards [hfe] with z hz hzB
        rw [hz n]
        exact mem_iInter.1 hzB n
      have h3 := ae_of_ae_map hG hz
      have h4 : NullMeasurableSet (G ⁻¹' B) (R n) := hG.nullMeasurableSet_preimage hBm
      refine lintegral_eq_zero_of_ae_eq_zero ?_
      refine (ae_restrict_iff'₀ h4).2 ?_
      filter_upwards [h3] with x hx hxB
      exact hx hxB
    rw [e, h1, h2] at hn
    exact lt_irrefl _ hn
  have hBae : ∀ᵐ z ∂ν, z ∉ B := measure_eq_zero_iff_ae_notMem.1 hB0
  filter_upwards [hBae, hfe] with z hz he
  by_contra! h
  refine hz (mem_iInter.2 fun n => ?_)
  show f n z = 0
  rw [← he n]
  exact nonpos_iff_eq_zero.1 (h n)

theorem ends_positive (p : PairParameters) (P : Measure DirectedPair) (hp : p.good)
    (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (N : ℕ) :
    ∃ s t : ℚ, s ≤ -(N : ℚ) ∧ t ≤ -(N : ℚ) ∧ 0 < P {x | singleEnds x.1 (u + s) (u + t)} := by
  have : IsProbabilityMeasure P := hP.1
  set M := max N ⌈u + 2⌉₊ with hM
  have hq : (-(M : ℚ)) ≤ -(N : ℚ) := neg_le_neg (by exact_mod_cast le_max_left N ⌈u + 2⌉₊)
  have hq2 : u + ((-(M : ℚ) : ℚ) : ℝ) ≤ -2 := by
    have h : u + 2 ≤ (M : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast le_max_right N ⌈u + 2⌉₊)
    push_cast
    linarith
  have h : P.restrict {x | singleEnds x.1 (u + ((-(M : ℚ) : ℚ) : ℝ)) (u + ((-(M : ℚ) : ℚ) : ℝ))} = P :=
    Measure.restrict_eq_self_of_ae_mem (ends_ae p P hp hP u hu _ _ hq2 hq2)
  refine ⟨-(M : ℚ), -(M : ℚ), hq, hq, ?_⟩
  rw [← Measure.restrict_apply_univ, h]
  simp

/-! ### The trial map (proved) -/

section TrialFacts
variable (δ : Decor) (u D : ℝ) (x : DirectedPair) (γ : Ray × Ray)

theorem trial_full (v : ℝ) : (trialMap e δ u D x γ v).full = x := by
  unfold trialMap; split_ifs <;> rfl

theorem trial_observation (v : ℝ) : (trialMap e δ u D x γ v).observation = obs e δ x γ := by
  unfold trialMap; split_ifs <;> rfl

theorem trial_test (v : ℝ) : (trialMap e δ u D x γ v).test = true ↔ Succeeds e δ u D x γ := by
  unfold trialMap; split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false Bool.false_ne_true h

/-- What a successful trial is, given a good observation. -/
theorem trial_success_spec (v : ℝ) (hM : (obs e δ x γ).good) (h : Succeeds e δ u D x γ) :
    (trialMap e δ u D x γ v).success ∧ D < (trialMap e δ u D x γ v).data.modulus ∧
      (trialMap e δ u D x γ v).observation.paths.1.firstTime
          {((trialMap e δ u D x γ v).crossing.1.map
            ((trialMap e δ u D x γ v).data.logPoint ∘ value)).finish} <
        (trialMap e δ u D x γ v).observation.paths.1.firstTime {pole} := by
  set k := cutLevel u D (obs e δ x γ) with hk
  have hT : trialMap e δ u D x γ v = goodTrial e δ (cut (obs e δ x γ) x (u - (k : ℝ))) x γ v := by
    unfold trialMap; rw [dif_pos h]
  have hdeep : DeepCut u D (obs e δ x γ) x k := h.2
  obtain ⟨-, ⟨hs, hfin, hex, hon, hne⟩, hD⟩ := hdeep
  set I := cut (obs e δ x γ) x (u - (k : ℝ)) with hI
  obtain ⟨hIo, hIs, hIt, hmk, hsep, hstub, hB₀⟩ : cutProp (obs e δ x γ) x (u - (k : ℝ)) I :=
    Classical.epsilon_spec hex
  have hB : crossProp I x (Classical.epsilon (crossProp I x)) := Classical.epsilon_spec hB₀
  obtain ⟨hc, -, -, hl1, hl2, happ⟩ := hB
  have hbase := h.1
  obtain ⟨-, -, -, -, -, -, hj⟩ := hbase
  rw [hT]
  refine ⟨?_, hD, ?_⟩
  · refine ⟨hIo.symm, hmk, hsep, hstub, ?_, ?_, hc, hl1, hl2, ?_, ?_⟩
    · show I.stub = orderedPrefix x.1 I.time ∧ singleTip x.1 I.time
      rw [hIt]; exact ⟨hIs, hs⟩
    · show I.stub.finish ∉ x.2.trace
      rw [hIs]; exact hfin
    · intro j
      obtain ⟨-, -, -, h1, h2, h3, h6, h4, h5, -⟩ := hj j
      have key := auxTrial_spec h1 h2 h3 h6 h4 h5
      cases j <;> exact key
    · rw [hIo] at happ
      exact happ
  · show (line e x γ false).firstTime
        {((Classical.epsilon (crossProp I x)).1.map (I.logPoint ∘ value)).finish} <
      (line e x γ false).firstTime {pole}
    have hfinish : ((Classical.epsilon (crossProp I x)).1.map (I.logPoint ∘ value)).finish =
        x.1.run (x.1.firstTime (frontier (obs e δ x γ).region)) := by
      rw [hl1.1, hIo]
      exact IGBlueprint.Lib.N1_1J.part_finish _ _ _
    rw [hfinish]
    obtain ⟨-, -, -, -, -, -, -, -, -, hfinL, hpole, -⟩ := hj false
    obtain ⟨u, hu, hue⟩ := hon
    have hu1 : u < 1 := by
      refine lt_of_le_of_ne hu.2 fun h1 => hne ?_
      rw [← hue, h1]
      exact hfinL
    have hfirst : (line e x γ false).firstTime {pole} = 1 := by
      have hset : {t ∈ unitInterval | (line e x γ false).run t ∈ ({pole} : Set Sph)} = {1} := hpole
      unfold Curve.firstTime
      rw [hset, insert_eq_of_mem (mem_singleton _), csInf_singleton]
    rw [hfirst]
    refine lt_of_le_of_lt (csInf_le ⟨0, ?_⟩ (mem_insert_of_mem _ ⟨hu, hue⟩)) hu1
    rintro v (rfl | hv)
    · exact zero_le_one
    · exact hv.1.1

end TrialFacts

/-! ### The node -/

theorem experimentsEndWell_of_pieces : ExperimentsEndWell := by
  intro p P hp hP u hu
  have : IsProbabilityMeasure P := hP.1
  obtain ⟨δ, hδ⟩ := observed_exists p P hp hP u hu
  obtain ⟨N, hN⟩ := positive p P hp hP u hu
  obtain ⟨en, hen⟩ := exists_surjective_nat Exp
  set M := max N ⌈u + 2⌉₊ with hM
  have hN1 : (N : ℚ) ≤ (M : ℚ) := by exact_mod_cast le_max_left N ⌈u + 2⌉₊
  have hN2 (q : ℚ) (hq : q ≤ -(M : ℚ)) : u + (q : ℝ) ≤ -2 := by
    have h1 : (q : ℝ) ≤ -(M : ℝ) := by exact_mod_cast hq
    have h2 : u + 2 ≤ (M : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast le_max_right N ⌈u + 2⌉₊)
    linarith
  refine ⟨M, ends_positive p P hp hP u hu M, fun s t hs' ht' => ?_⟩
  have hs : s ≤ -(N : ℚ) := hs'.trans (neg_le_neg hN1)
  have ht : t ≤ -(N : ℚ) := ht'.trans (neg_le_neg hN1)
  intro F J
  have hJ : J = P := Measure.restrict_eq_self_of_ae_mem
    (ends_ae p P hp hP u hu s t (hN2 s hs') (hN2 t ht'))
  have S := fun n => Classical.choice (source_exists p P J hp hP u hu hJ (en n))
  have hFJ : AEMeasurable F J := (retained_measurable p P hp hP u hu s t).2
  have hfull : Measurable OuterTrial.full := by
    have h : Measurable fun T : OuterTrial =>
        (T.observation,T.data,T.auxiliary,T.crossing,T.full,T.field,T.test) := comap_measurable _
    exact h.snd.snd.snd.snd.fst
  have hobsm : Measurable OuterTrial.observation := by
    have h : Measurable fun T : OuterTrial =>
        (T.observation,T.data,T.auxiliary,T.crossing,T.full,T.field,T.test) := comap_measurable _
    exact h.fst
  have htest : MeasurableSet {x : OuterTrial | x.test = true} := by
    have h : Measurable fun T : OuterTrial =>
        (T.observation,T.data,T.auxiliary,T.crossing,T.full,T.field,T.test) := comap_measurable _
    exact h.snd.snd.snd.snd.snd.snd (measurableSet_singleton true)
  have hmod : Measurable fun x : OuterTrial => x.data.modulus := by
    have h : Measurable fun T : OuterTrial =>
        (T.observation,T.data,T.auxiliary,T.crossing,T.full,T.field,T.test) := comap_measurable _
    have h' : Measurable fun I : AnnularCut => (I.outer,I.stub,I.time,I.modulus,I.driver,I.force) :=
      comap_measurable _
    exact h'.snd.snd.snd.fst.comp h.snd.fst
  have hTm (n : ℕ) (D : ℝ) : AEMeasurable ((S n).trial δ u D) (S n).μ :=
    trial_measurable p P J hp hP u hu hJ _ (S n) δ hδ.measurable hδ.field_measurable D
  -- on the source: success of the trial, the bit and `Base` agree
  have hsrc (n : ℕ) (D : ℝ) : ∀ᵐ ω ∂(S n).μ,
      (((S n).trial δ u D ω).test = true ↔ Base (en n) ((S n).X ω) ((S n).Γ ω)) ∧
      (((S n).trial δ u D ω).test = true ↔ ((S n).trial δ u D ω).success) ∧
      (((S n).trial δ u D ω).test = true → D < ((S n).trial δ u D ω).data.modulus ∧
        ((S n).trial δ u D ω).observation.paths.1.firstTime
            {(((S n).trial δ u D ω).crossing.1.map
              (((S n).trial δ u D ω).data.logPoint ∘ value)).finish} <
          ((S n).trial δ u D ω).observation.paths.1.firstTime {pole}) := by
    filter_upwards [hδ.good J hJ _ (S n), hδ.cuts J hJ _ (S n)] with ω hgood hcut
    have ht : ((S n).trial δ u D ω).test = true ↔ Succeeds (en n) δ u D ((S n).X ω) ((S n).Γ ω) :=
      trial_test _ _ _ _ _ _
    have hsp := fun h : Succeeds (en n) δ u D ((S n).X ω) ((S n).Γ ω) =>
      trial_success_spec δ u D _ _ ((S n).U ω) (hgood h.1).1 h
    have hdeepcut : Base (en n) ((S n).X ω) ((S n).Γ ω) →
        DeepCut u D (obs (en n) δ ((S n).X ω) ((S n).Γ ω)) ((S n).X ω)
          (cutLevel u D (obs (en n) δ ((S n).X ω) ((S n).Γ ω))) := by
      intro hbase
      obtain ⟨hall, hdep⟩ := hcut hbase
      obtain ⟨hk, hkD⟩ := hdep D
      exact ⟨hk, hall _ hk, hkD⟩
    refine ⟨ht.trans ⟨fun h => h.1, fun h => ⟨h, hdeepcut h⟩⟩, ⟨fun h => (hsp (ht.1 h)).1, fun h => ?_⟩,
      fun h => (hsp (ht.1 h)).2⟩
    rw [ht]
    by_contra hn
    have hbad : (S n).trial δ u D ω = badTrial (en n) δ ((S n).X ω) ((S n).Γ ω) := by
      unfold Source.trial trialMap; rw [dif_neg hn]
    rw [hbad] at h
    exact lt_irrefl (0 : ℝ) h.2.1.2.2.2.1
  have hfullmap (n : ℕ) (D : ℝ) : ((S n).R δ u D).map OuterTrial.full = J := by
    unfold Source.R
    rw [AEMeasurable.map_map_of_aemeasurable hfull.aemeasurable (hTm n D)]
    have e : OuterTrial.full ∘ (S n).trial δ u D = (S n).X := by
      funext ω
      exact trial_full _ _ _ _ _ _
    rw [e, (S n).law]
  have hfin (n : ℕ) (D : ℝ) : IsFiniteMeasure ((S n).R δ u D) := by
    unfold Source.R; infer_instance
  have hkernel (n : ℕ) (D : ℝ) : OuterTrial.observationKernel p ((S n).R δ u D) := by
    obtain ⟨hQ, hm⟩ := hδ.local_obs J hJ _ (S n) D
    obtain ⟨h1, h2, h3⟩ := rules p P J hp hP u hu hJ δ hδ _ (S n) D
    refine ⟨fun s => (hQ s).imp fun _ h => ⟨h.1, h.2.1, h.2.2.1⟩, ?_, hm, h1, h2, h3⟩
    have hsm := (trial_events p P J hp hP u hu hJ _ (S n) δ hδ D).1
    have hbad : (S n).R δ u D {x | ¬(x.test = true ↔ x.success)} = 0 := by
      have hn : NullMeasurableSet {x : OuterTrial | ¬(x.test = true ↔ x.success)}
          ((S n).R δ u D) := by
        have : {x : OuterTrial | ¬(x.test = true ↔ x.success)} =
            (({x | x.test = true} ∩ {x | x.success}) ∪ ({x | x.test = true}ᶜ ∩ {x | x.success}ᶜ))ᶜ := by
          ext x
          simp only [mem_setOf_eq, mem_compl_iff, mem_union, mem_inter_iff]
          tauto
        rw [this]
        exact ((htest.nullMeasurableSet.inter hsm).union
          (htest.nullMeasurableSet.compl.inter hsm.compl)).compl
      unfold Source.R at hn ⊢
      rw [Measure.map_apply₀ (hTm n D) hn]
      exact ae_iff.1 ((hsrc n D).mono fun ω h => h.2.1)
    exact ae_iff.2 hbad
  have hdeep (n : ℕ) (D : ℝ) :
      OuterTrial.deeper p ((S n).R δ u 0) ((S n).R δ u D) D := by
    refine ⟨hfin n D, hkernel n D, ?_, ?_⟩
    · have hm : MeasurableSet {x : OuterTrial | x.test = true → D < x.data.modulus} := by
        have : {x : OuterTrial | x.test = true → D < x.data.modulus} =
            {x | x.test = true}ᶜ ∪ {x | D < x.data.modulus} := by
          ext x
          simp only [mem_setOf_eq, mem_union, mem_compl_iff]
          tauto
        rw [this]
        exact htest.compl.union (measurableSet_lt measurable_const hmod)
      exact (ae_map_iff (hTm n D) hm).2 ((hsrc n D).mono fun ω h ht => (h.2.2 ht).1)
    · have hg : Measurable fun x : OuterTrial => (x.observation, x.full) := hobsm.prodMk hfull
      have key (D' : ℝ) : (((S n).R δ u D').restrict {x | x.test = true}).map
            (fun x => (x.observation, x.full)) =
          ((S n).μ.restrict {ω | Base (en n) ((S n).X ω) ((S n).Γ ω)}).map
            (fun ω => (obs (en n) δ ((S n).X ω) ((S n).Γ ω), (S n).X ω)) := by
        unfold Source.R
        rw [Measure.restrict_map_of_aemeasurable (hTm n D') htest,
          AEMeasurable.map_map_of_aemeasurable hg.aemeasurable (hTm n D').restrict]
        have e : (fun x : OuterTrial => (x.observation, x.full)) ∘ (S n).trial δ u D' =
            fun ω => (obs (en n) δ ((S n).X ω) ((S n).Γ ω), (S n).X ω) := by
          funext ω
          exact Prod.ext (trial_observation _ _ _ _ _ _) (trial_full _ _ _ _ _ _)
        rw [e]
        congr 1
        refine Measure.restrict_congr_set ?_
        filter_upwards [hsrc n D'] with ω h
        exact propext h.1
      rw [key D, key 0]
  have hEnds (n : ℕ) : EndsBeforePole ((S n).R δ u 0) := by
    have hn := (trial_events p P J hp hP u hu hJ _ (S n) δ hδ 0).2
    unfold EndsBeforePole onSuccess
    unfold onSuccess at hn
    refine ae_iff.2 ?_
    rw [← compl_setOf, Measure.restrict_apply₀ hn.compl]
    have hn' := hn.compl.inter htest.nullMeasurableSet
    have hn'' : NullMeasurableSet ({x : OuterTrial | x.observation.paths.1.firstTime
          {(x.crossing.1.map (x.data.logPoint ∘ value)).finish} <
        x.observation.paths.1.firstTime {pole}}ᶜ ∩ {x | x.test = true}) ((S n).R δ u 0) := by
      obtain ⟨t, hts, htm, hte⟩ := hn.compl.exists_measurable_superset_ae_eq
      refine (htm.inter htest).nullMeasurableSet.congr ?_
      exact (ae_restrict_iff'₀ htest.nullMeasurableSet).1 hte |>.mono fun x hx =>
        propext ⟨fun h => ⟨(hx h.2).mp h.1, h.2⟩, fun h => ⟨(hx h.2).mpr h.1, h.2⟩⟩
    unfold Source.R at hn'' ⊢
    rw [Measure.map_apply₀ (hTm n 0) hn'']
    refine measure_eq_zero_iff_ae_notMem.2 ((hsrc n 0).mono fun ω h hmem => ?_)
    exact hmem.1 (h.2.2 hmem.2).2
  have hGm (n : ℕ) : AEMeasurable (fun x : OuterTrial => F x.full) ((S n).R δ u 0) := by
    have h2 : AEMeasurable F (((S n).R δ u 0).map OuterTrial.full) := by
      rw [hfullmap]; exact hFJ
    exact h2.comp_measurable hfull
  have hmap (n : ℕ) : ((S n).R δ u 0).map (fun x => F x.full) = J.map F := by
    have h2 : AEMeasurable F (((S n).R δ u 0).map OuterTrial.full) := by
      rw [hfullmap]; exact hFJ
    rw [show (fun x : OuterTrial => F x.full) = F ∘ OuterTrial.full from rfl,
      ← AEMeasurable.map_map_of_aemeasurable h2 hfull.aemeasurable, hfullmap]
  have hL (n : ℕ) : ∃ L, Given ((S n).R δ u 0) (fun x => F x.full) id L := by
    have hR : (S n).R δ u 0 = (S n).μ.map ((hTm n 0).mk _) := Measure.map_congr (hTm n 0).ae_eq_mk
    have hG := hGm n
    rw [hR] at hG ⊢
    exact given_of_standardBorel (S n).μ _ (hTm n 0).measurable_mk _ hG
  choose L hL using hL
  refine ⟨fun n => (S n).R δ u 0, L, fun n => ⟨hfullmap n 0, hkernel n 0, hL n,
    fun D => ⟨_, hdeep n D⟩, hEnds n⟩, ?_⟩
  refine ae_exists_pos _ _ L (J.map F) hL hmap _ htest fun B hB hpos => ?_
  obtain ⟨e, he⟩ := hN s t hs ht B hB hpos
  obtain ⟨n, rfl⟩ := hen e
  refine ⟨n, lt_of_lt_of_le (he (S n)) ?_⟩
  refine le_trans (measure_mono_ae ?_) (Measure.le_map_apply (hTm n 0) _)
  filter_upwards [hsrc n 0] with ω h hω
  refine ⟨h.1.2 hω.1, ?_⟩
  show F ((S n).trial δ u 0 ω).full ∈ B
  rw [show ((S n).trial δ u 0 ω).full = (S n).X ω from trial_full _ _ _ _ _ _]
  exact hω.2

/-- The node in the words of `n78_1` with the retained levels `u + s`, `u + t`: at `u = 0` it is the frozen text by
`zero_add`. -/
theorem n78_1_at (p : PairParameters) (P : Measure DirectedPair) (hp : p.good) (hP : OrderedResampling p P)
    (u : ℝ) (hu : SingleTips P u) :
    ∃ N : ℕ, ∀ s t : ℚ, s ≤ -(N : ℚ) → t ≤ -(N : ℚ) →
      let F := fun x : DirectedPair => retainedPair x.1 (u + s) (u + t)
      let J := P.restrict {x | singleEnds x.1 (u + s) (u + t)}
      ∃ R : ℕ → Measure OuterTrial,
        (∀ n, (R n).map OuterTrial.full = J ∧ OuterTrial.observationKernel p (R n)) ∧
        ∀ᵐ z ∂ J.map F, ∃ n, ∃ L : (Curve × Curve × ℤ) → Measure OuterTrial,
          Given (R n) (fun x => F x.full) id L ∧ 0 < L z {x | x.success} := by
  obtain ⟨N, -, h⟩ := experimentsEndWell_of_pieces p P hp hP u hu
  refine ⟨N, fun s t hs ht => ?_⟩
  intro F J
  obtain ⟨R, L, hR, hpos⟩ := h s t hs ht
  refine ⟨R, fun n => ⟨(hR n).1, (hR n).2.1⟩, ?_⟩
  have hFJ : AEMeasurable F J := (retained_measurable p P hp hP u hu s t).2
  have hfull : Measurable OuterTrial.full := by
    have h : Measurable fun T : OuterTrial =>
        (T.observation,T.data,T.auxiliary,T.crossing,T.full,T.field,T.test) := comap_measurable _
    exact h.snd.snd.snd.snd.fst
  have key : ∀ n, ∀ᵐ z ∂ J.map F, L n z {x | x.test = true} ≤ L n z {x | x.success} := by
    intro n
    obtain ⟨hmapfull, hK, hL, -⟩ := hR n
    have h2 : AEMeasurable F ((R n).map OuterTrial.full) := by rw [hmapfull]; exact hFJ
    have hmap : (R n).map (fun x => F x.full) = J.map F := by
      rw [show (fun x : OuterTrial => F x.full) = F ∘ OuterTrial.full from rfl,
        ← AEMeasurable.map_map_of_aemeasurable h2 hfull.aemeasurable, hmapfull]
    obtain ⟨C, hsub, hCm, hC0⟩ := exists_measurable_superset_of_null
      (show R n {x | ¬(x.test = true ↔ x.success)} = 0 from ae_iff.1 hK.2.1)
    have h1 := hL.2.2.2.2 univ C MeasurableSet.univ hCm
    have e : {ω : OuterTrial | F ω.full ∈ (univ : Set (Curve × Curve × ℤ)) ∧ id ω ∈ C} = C := by
      ext; simp
    rw [preimage_univ, Measure.restrict_univ, e, hC0] at h1
    have hk : AEMeasurable (fun z => L n z C) ((R n).map fun x => F x.full) :=
      (Measure.measurable_coe hCm).comp_aemeasurable hL.2.2.1
    have h3 : ∫⁻ z, L n z C ∂((R n).map fun x => F x.full) = 0 := by
      rw [lintegral_map' hk hL.1]; exact h1.symm
    rw [hmap] at hk h3
    filter_upwards [(lintegral_eq_zero_iff' hk).1 h3] with z hz
    have hsubset : {x : OuterTrial | x.test = true} ⊆ {x | x.success} ∪ C := by
      intro x hx
      by_cases hc : x ∈ C
      · exact Or.inr hc
      · exact Or.inl ((not_not.1 fun hn => hc (hsub hn) : x.test = true ↔ x.success).1 hx)
    refine (measure_mono hsubset).trans ((measure_union_le _ _).trans ?_)
    rw [show L n z C = 0 from hz, add_zero]
  filter_upwards [hpos, ae_all_iff.2 key] with z hz hk
  obtain ⟨n, hn⟩ := hz
  exact ⟨n, L n, (hR n).2.2.1, lt_of_lt_of_le hn (hk n)⟩

end IGBlueprint.E3
end

section
/-! Root of E4 (`IGBlueprint.E3.observed_exists`) of node 78.1 in two open pieces.

* `decor_law` : the decoration `δ` of the outer datum: measurable, `DecorGood` and matched on `Base`, and the local
  observation. A member: receiver ends = disk angles of the ends of the receiver arc on the side of the line's colour,
  jumps of the outer datum read from the two lines, offsets fixed by the heights; `δ.field` = the field sampler (the GFF of
  the cut region with the boundary values of the two paths, a measurable function of the cut, the paths and one number). 26.2, 26.6, 29.5-29.8, 30.1, 37.3.
* `cuts` : for EVERY such `δ` the cuts. E1, E2, lem:singlestub. Only `DecorGood` is used: adding a multiple of `r` to
  the jumps and a turn to the offsets keeps the heights, and the cut follows by moving the driver a turn. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.E3

variable (p : PairParameters) (P : Measure DirectedPair)

/-- The field `good` of `Observed`. -/
def GoodOn (δ : Decor) : Prop :=
  ∀ (J : Measure DirectedPair), (J = P) → ∀ (e : Exp) (S : Source p J e),
    ∀ᵐ ω ∂ S.μ, Base e (S.X ω) (S.Γ ω) → DecorGood p e δ (S.X ω) (S.Γ ω)

/-- E4, existence of the decoration and the local observation. -/
theorem decor_law (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) :
    ∃ δ : Decor, (∀ e, Measurable (δ e)) ∧ Measurable δ.field ∧ GoodOn p P δ ∧
      ∀ (J : Measure DirectedPair), (J = P) → ∀ (e : Exp) (S : Source p J e) (D : ℝ),
        (∀ s, ∃ Q : Measure OuterTrial, OuterTrial.gaussianAfter Q p s ∧ OuterTrial.tested Q ∧
          Q.restrict {x | x.test = true} = onSuccess (S.R δ u D) ∧ FlowClause p Q s) ∧
        ∀ᵐ x ∂onSuccess (S.R δ u D), x.observation.matched p := by
  sorry

/-- E4, the cuts. -/
theorem cuts (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (δ : Decor) (hm : ∀ e, Measurable (δ e))
    (hg : GoodOn p P δ) (J : Measure DirectedPair) (hJ : J = P) (e : Exp) (S : Source p J e) :
    ∀ᵐ ω ∂ S.μ, Base e (S.X ω) (S.Γ ω) →
      (∀ k : ℕ, stubHull (orderedPrefix (S.X ω).1 (u - (k : ℝ))) ⊆ (obs e δ (S.X ω) (S.Γ ω)).region →
        CutGood (obs e δ (S.X ω) (S.Γ ω)) (S.X ω) (u - (k : ℝ))) ∧
      ∀ D : ℝ, stubHull (orderedPrefix (S.X ω).1 (u - (cutLevel u D (obs e δ (S.X ω) (S.Γ ω)) : ℝ))) ⊆
          (obs e δ (S.X ω) (S.Γ ω)).region ∧
        D < (cut (obs e δ (S.X ω) (S.Γ ω)) (S.X ω) (u - (cutLevel u D (obs e δ (S.X ω) (S.Γ ω)) : ℝ))).modulus := by
  sorry

/-- The statement of `observed_exists`. -/
theorem observed_of_pieces (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) : ∃ δ, Observed p P u δ := by
  obtain ⟨δ, hm, hf, hg, hl⟩ := decor_law p P hp hP u hu
  exact ⟨δ, hm, hf, hg, fun J hJ e S => cuts p P hp hP u hu δ hm hg J hJ e S, hl⟩


end IGBlueprint.E3
end

section
/-! C1 of the root of `decor_cross` (node 78.1): the marks of the two observed lines, read in the disk chart.
NOT to be used before the author has read it.

`trueDec p e m` is a function of the experiment and of the two observed lines `m` alone.

* `F` = the disk chart of the region (`diskChart`, unit disk to the component of 0 off the two lines).
* `G = log ∘ F ∘ exp` on the closed left half plane (off the pole), `G ζ - ζ → log F'(0)` at `-∞`. The angle `y` of the
  disk is the point `i y`; going up, the region is on the left.
* Receiver of `j`: the angles where the boundary runs along the arc `e.arc j` of line `j`, from the side from which path
  `j` arrives. The seed of `j` lies above path `j` (in logarithmic coordinates) iff `e.side j ≠ j`, so on `Base` (where
  `e.side false ≠ e.side true`) iff `e.side false`, for both `j`. Seed above: the path arrives from the right of the line,
  the boundary runs against the line (`RunsDown`). Seed below: from the left, `RunsUp`.
* Offsets: 0 for the first line; for the second, the turn which puts its receiver between the first one and its next copy.
* Lift of line `j`: the continuous logarithm which passes through `G` at the middle of its receiver, moved by the offset.
* Height at `y`: if near `y` the boundary `G` runs along the `k`-th turn of the lift of line `j`, forward in time,
  `πχ/2 - λ - (j ? d : 0) - k r`; backward, `λ - 3πχ/2 - (j ? d : 0) - k r`. Self-contacts and contacts of the two
  lines change nothing unless `j`, `k` or the direction changes, so there are finitely many jumps.

Why these numbers: a flow line has `-λ' + χ·winding` on its left and `λ' + χ·winding` on its right, `λ' = λ - πχ/2`, and
the coordinate change subtracts `χ arg F'`. Along a side the winding of the line and of the boundary differ by 0 (same
direction) or `-π` (opposite), whatever the line does elsewhere. The same numbers in the half plane chart are
`coneHeights` of `LensFields` (node 29.7). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.E3

namespace Datum

/-- The two lines with no marks. `region` and `diskChart` read `paths` only. -/
def bare (e : Exp) (m : Curve × Curve) : OuterObservation :=
  ⟨m, fun _ => (0, 0), [], fun _ => 0, e.seed, fun j => (e.seed j, e.radius j)⟩

def lineOf (m : Curve × Curve) (j : Bool) : Curve := if j then m.2 else m.1

/-- The boundary point of the region at disk angle `y`. -/
def edge (e : Exp) (m : Curve × Curve) (y : ℝ) : Sph := (bare e m).diskChart (pt (cis y))

/-- Near `x` the boundary of the region runs along line `j` forward in time. -/
def RunsUp (e : Exp) (m : Curve × Curve) (j : Bool) (x : ℝ) : Prop :=
  ∃ ε > 0, ∃ τ : ℝ → ℝ, StrictMonoOn τ (Ioo (x - ε) (x + ε)) ∧
    ∀ y ∈ Ioo (x - ε) (x + ε), τ y ∈ Ico (0 : ℝ) 1 ∧ (lineOf m j).run (τ y) = edge e m y

/-- Near `x` the boundary of the region runs along line `j` backward in time. -/
def RunsDown (e : Exp) (m : Curve × Curve) (j : Bool) (x : ℝ) : Prop :=
  ∃ ε > 0, ∃ τ : ℝ → ℝ, StrictAntiOn τ (Ioo (x - ε) (x + ε)) ∧
    ∀ y ∈ Ioo (x - ε) (x + ε), τ y ∈ Ico (0 : ℝ) 1 ∧ (lineOf m j).run (τ y) = edge e m y

/-- All disk angles (all turns) at which the receiver of `j` is seen from the side of the arriving path. -/
def receiverSet (e : Exp) (m : Curve × Curve) (j : Bool) : Set ℝ :=
  {x | edge e m x ∈ (lineOf m j).run '' e.arc j ∧
    (if e.side false then RunsDown e m j x else RunsUp e m j x)}

def midTime (e : Exp) (j : Bool) : ℝ := (((e.2.2.2.2 j).1 : ℝ) + ((e.2.2.2.2 j).2 : ℝ)) / 2

/-- The angle in one turn at which the middle of the receiver arc is seen. -/
def midAngle (e : Exp) (m : Curve × Curve) (j : Bool) : ℝ :=
  Classical.epsilon fun x => x ∈ Ico (0 : ℝ) fullTurn ∧ x ∈ receiverSet e m j ∧
    (lineOf m j).run (midTime e j) = edge e m x

/-- The interval of `receiverSet` which holds `midAngle`. -/
def receiverEnds (e : Exp) (m : Curve × Curve) (j : Bool) : ℝ × ℝ :=
  (sInf {y | y ≤ midAngle e m j ∧ Icc y (midAngle e m j) ⊆ receiverSet e m j},
    sSup {y | midAngle e m j ≤ y ∧ Icc (midAngle e m j) y ⊆ receiverSet e m j})

def offsets (e : Exp) (m : Curve × Curve) (j : Bool) : ℤ :=
  if j then ⌊(midAngle e m false - midAngle e m true) / fullTurn⌋ + 1 else 0

/-- Where `G` is taken: the closed left half plane off the preimages of the pole. -/
def logDom (e : Exp) (m : Curve × Curve) : Set ℂ :=
  {ζ | ζ.re ≤ 0 ∧ (bare e m).diskChart (pt (Complex.exp ζ)) ≠ pole}

def IsLogChart (e : Exp) (m : Curve × Curve) (G : ℂ → ℂ) : Prop :=
  ContinuousOn G (logDom e m) ∧
    (∀ ζ ∈ logDom e m, Complex.exp (G ζ) = value ((bare e m).diskChart (pt (Complex.exp ζ)))) ∧
    Tendsto (fun ζ => G ζ - ζ) (comap Complex.re atBot ⊓ 𝓟 (logDom e m))
      (𝓝 ((Real.log (deriv (localCoord (bare e m).diskChart) 0).re : ℝ) : ℂ))

def logChart (e : Exp) (m : Curve × Curve) : ℂ → ℂ := Classical.epsilon (IsLogChart e m)

/-- `log` of the boundary point at disk angle `y`, continuous along the circle; one turn of `y` adds `2πi`. -/
def edgeLog (e : Exp) (m : Curve × Curve) (y : ℝ) : ℂ := logChart e m ((y : ℂ) * Complex.I)

def IsLineLift (e : Exp) (m : Curve × Curve) (j : Bool) (Λ : ℝ → ℂ) : Prop :=
  ContinuousOn Λ (Ico (0 : ℝ) 1) ∧ (∀ t ∈ Ico (0 : ℝ) 1, Complex.exp (Λ t) = value ((lineOf m j).run t)) ∧
    Λ (midTime e j) = edgeLog e m (midAngle e m j + fullTurn * (offsets e m j : ℝ))

def lineLift (e : Exp) (m : Curve × Curve) (j : Bool) : ℝ → ℂ := Classical.epsilon (IsLineLift e m j)

/-- The left side of a line that goes up. -/
def leftValue (p : PairParameters) : ℝ := π * chi p.q / 2 - lam p.q

/-- The right side of a line that goes down. -/
def rightValue (p : PairParameters) : ℝ := lam p.q - 3 * π * chi p.q / 2

def colour (p : PairParameters) (j : Bool) : ℝ := if j then p.d else 0

/-- Near `x` the datum is `v`. -/
def HeightAt (p : PairParameters) (e : Exp) (m : Curve × Curve) (x v : ℝ) : Prop :=
  ∃ j : Bool, ∃ k : ℤ, ∃ ε > 0, ∃ τ : ℝ → ℝ,
    (∀ y ∈ Ioo (x - ε) (x + ε), τ y ∈ Ico (0 : ℝ) 1 ∧
      edgeLog e m y = lineLift e m j (τ y) + (k : ℂ) * (fullTurn : ℂ) * Complex.I) ∧
    (StrictMonoOn τ (Ioo (x - ε) (x + ε)) ∧ v = leftValue p - colour p j - (k : ℝ) * p.r ∨
      StrictAntiOn τ (Ioo (x - ε) (x + ε)) ∧ v = rightValue p - colour p j - (k : ℝ) * p.r)

/-- The datum just above `x` (the step function is continuous from the right). -/
def heightFrom (p : PairParameters) (e : Exp) (m : Curve × Curve) (x : ℝ) : ℝ :=
  Classical.epsilon fun v => ∃ ε > 0, ∀ y ∈ Ioo x (x + ε), HeightAt p e m y v

def breaks (p : PairParameters) (e : Exp) (m : Curve × Curve) : Set ℝ :=
  {x ∈ Ioo (0 : ℝ) fullTurn | ¬ ∃ ε > 0, ∀ y ∈ Ioo (x - ε) (x + ε), heightFrom p e m y = heightFrom p e m x}

/-- The first value at 0, then the differences at the breaks in order. `[]` if there are infinitely many breaks. -/
def jumps (p : PairParameters) (e : Exp) (m : Curve × Curve) : Marks :=
  if h : (breaks p e m).Finite then
    let l := h.toFinset.sort (· ≤ ·)
    (0, heightFrom p e m 0) ::
      List.zipWith (fun a b => (b, heightFrom p e m b - heightFrom p e m a)) (0 :: l) l
  else []

/-- The marks of the two lines. -/
def trueDec (p : PairParameters) (e : Exp) (m : Curve × Curve) : Dec :=
  (receiverEnds e m, jumps p e m, offsets e m)

end Datum

variable (p : PairParameters) (P : Measure DirectedPair)

/-- The chart of the observation is the chart of the two lines. -/
theorem diskChart_obs (e : Exp) (δ : Decor) (x : DirectedPair) (γ : Ray × Ray) :
    (obs e δ x γ).diskChart = (Datum.bare e (line e x γ false, line e x γ true)).diskChart := rfl

/-- On `Base`, a.e., `δ` is the marks of the two observed lines. -/
def TrueData (δ : Decor) : Prop :=
  ∀ (J : Measure DirectedPair), (J = P) → ∀ (e : Exp) (S : Source p J e),
    ∀ᵐ ω ∂ S.μ, Base e (S.X ω) (S.Γ ω) →
      δ e (line e (S.X ω) (S.Γ ω) false, line e (S.X ω) (S.Γ ω) true) =
        Datum.trueDec p e (line e (S.X ω) (S.Γ ω) false, line e (S.X ω) (S.Γ ω) true)

/-- Piece: a measurable marking with the true marks. -/
theorem decor_exists (hp : p.good) (hP : OrderedResampling p P) :
    ∃ δ : Decor, (∀ e, Measurable (δ e)) ∧ Measurable δ.field ∧ TrueData p P δ := by
  sorry

/-- Piece: the true marks are a good observation, matched, and the paths arrive at the receivers. -/
theorem goodOn_of_trueData (hp : p.good) (hP : OrderedResampling p P) (δ : Decor) (h : TrueData p P δ) :
    GoodOn p P δ := by
  sorry


end IGBlueprint.E3
end

section
/-!
Part of the piece `goodOn_of_trueData` (PiecesData): the clauses of `OuterObservation.good` which need no geometry of the
receivers. On `Base` the two observed lines end at the pole, the disk chart exists, and the seed disks are as required; the
marks `jumps` are sorted in one turn whatever the lines are.
-/

set_option autoImplicit false

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.E3

/-- On `Base` a path starts off the pole and `0` lies off the two observed lines. -/
theorem base_off (e : Exp) (x : DirectedPair) (γ : Ray × Ray) (h : Base e x γ) :
    (line e x γ false).start ≠ pole ∧
      pt 0 ∉ (line e x γ false).trace ∪ (line e x γ true).trace := by
  obtain ⟨-, -, -, -, -, -, hj⟩ := h
  obtain ⟨-, -, -, -, -, -, -, -, -, -, htimes, -, hfin, -, -, -, -, hfront, -⟩ := hj false
  constructor
  · intro hs
    have h0 : (0 : ℝ) ∈ (line e x γ false).times pole := ⟨⟨le_rfl, zero_le_one⟩, hs⟩
    rw [htimes] at h0
    exact zero_ne_one (mem_singleton_iff.1 h0)
  · intro h0
    have h1 := hfront hfin
    rw [connectedComponentIn_eq_empty (show pt 0 ∉ ((line e x γ false).trace ∪ (line e x γ true).trace)ᶜ from
      fun hc => hc h0), frontier_empty] at h1
    exact h1

/-- **The chart clauses of `good`** on `Base`, for any decoration. -/
theorem chart_of_base (e : Exp) (δ : Decor) (x : DirectedPair) (γ : Ray × Ray) (h : Base e x γ) :
    let M := obs e δ x γ
    M.paths.1.finish = pole ∧ M.paths.2.finish = pole ∧
      M.diskChart (pt 0) = pt 0 ∧ Extended M.diskChart disc M.region ∧
      0 < (deriv (localCoord M.diskChart) 0).re ∧ (deriv (localCoord M.diskChart) 0).im = 0 ∧
      (∀ z ∉ closure disc, M.diskChart z = pole) ∧
      (∀ j, M.seeds j ∈ points (M.auxiliary j)) ∧
      Disjoint (points (M.auxiliary false)) (points (M.auxiliary true)) := by
  intro M
  obtain ⟨hs, h0⟩ := base_off e x γ h
  obtain ⟨-, -, -, -, -, hdis, hj⟩ := h
  have hF : (line e x γ false).finish = pole := by
    obtain ⟨-, -, -, -, -, -, -, -, -, hf, -⟩ := hj false
    exact hf
  have hT : (line e x γ true).finish = pole := by
    obtain ⟨-, -, -, -, -, -, -, -, -, hf, -⟩ := hj true
    exact hf
  have hchart := Classical.epsilon_spec (p := fun f : SphereMap => f (pt 0) = pt 0 ∧ Extended f disc M.region ∧
    0 < (deriv (localCoord f) 0).re ∧ (deriv (localCoord f) 0).im = 0 ∧ ∀ z ∉ closure disc, f z = pole)
    (Lib.N78_ObsChart.exists_obs_chart _ _ hF hT hs h0)
  obtain ⟨h1, h2, h3, h4, h5⟩ := hchart
  refine ⟨hF, hT, h1, h2, h3, h4, h5, fun j => ?_, hdis⟩
  obtain ⟨-, -, -, -, -, -, hseed, -⟩ := hj j
  exact hseed

namespace Datum

/-- **The jump clause of `good`**: the marks are in increasing order in one turn. -/
theorem jumps_sorted (p : PairParameters) (e : Exp) (m : Curve × Curve) :
    ((jumps p e m).map Prod.fst).Pairwise (· < ·) ∧ ∀ a ∈ jumps p e m, a.1 ∈ Ico 0 fullTurn := by
  have hT : (0 : ℝ) < fullTurn := by
    unfold fullTurn
    positivity
  unfold jumps
  split_ifs with h
  · set l := h.toFinset.sort (· ≤ ·) with hl
    have hmem : ∀ b ∈ l, b ∈ Ioo (0 : ℝ) fullTurn := fun b hb => by
      have hb' : b ∈ breaks p e m := by
        rw [hl, Finset.mem_sort, Set.Finite.mem_toFinset] at hb
        exact hb
      exact hb'.1
    have hmap : ∀ (f : ℝ → ℝ → ℝ),
        (List.zipWith (fun a b => (b, f a b)) (0 :: l) l).map Prod.fst = l := by
      intro f
      have key : ∀ (s t : List ℝ), t.length ≤ s.length →
          (List.zipWith (fun a b => (b, f a b)) s t).map Prod.fst = t := by
        intro s t
        induction t generalizing s with
        | nil => simp
        | cons b t ih =>
          intro hlen
          cases s with
          | nil => simp at hlen
          | cons a s => simpa using ih s (by simpa using hlen)
      exact key _ _ (by simp)
    constructor
    · rw [List.map_cons, hmap, List.pairwise_cons]
      exact ⟨fun b hb => (hmem b hb).1, (h.toFinset.sortedLT_sort).pairwise⟩
    · intro a ha
      rcases List.mem_cons.1 ha with rfl | ha
      · exact ⟨le_rfl, hT⟩
      · have h1 : a.1 ∈ l := by
          rw [← hmap (fun a b => heightFrom p e m b - heightFrom p e m a)]
          exact List.mem_map_of_mem ha
        exact ⟨(hmem _ h1).1.le, (hmem _ h1).2⟩
  · exact ⟨by simp, by simp⟩

/-- The receiver interval consists of angles of `receiverSet`, whether or not it is bounded or the middle angle is
defined. -/
theorem ends_subset (e : Exp) (m : Curve × Curve) (j : Bool) :
    Ioo (receiverEnds e m j).1 (receiverEnds e m j).2 ⊆ receiverSet e m j := by
  intro y hy
  set μ := midAngle e m j with hμ
  set R := receiverSet e m j with hR
  set S1 := {y | y ≤ μ ∧ Icc y μ ⊆ R} with hS1
  set S2 := {y | μ ≤ y ∧ Icc μ y ⊆ R} with hS2
  have h1 : sInf S1 < y := hy.1
  have h2 : y < sSup S2 := hy.2
  by_cases hm : μ ∈ R
  · have n1 : S1.Nonempty := ⟨μ, le_rfl, by simpa using hm⟩
    have n2 : S2.Nonempty := ⟨μ, le_rfl, by simpa using hm⟩
    rcases le_total y μ with hle | hle
    · obtain ⟨z, hz, hzy⟩ := exists_lt_of_csInf_lt n1 h1
      exact hz.2 ⟨hzy.le, hle⟩
    · obtain ⟨z, hz, hyz⟩ := exists_lt_of_lt_csSup n2 h2
      exact hz.2 ⟨hle, hyz.le⟩
  · have e1 : S1 = ∅ := eq_empty_of_forall_notMem fun z hz => hm (hz.2 ⟨hz.1, le_rfl⟩)
    have e2 : S2 = ∅ := eq_empty_of_forall_notMem fun z hz => hm (hz.2 ⟨le_rfl, hz.1⟩)
    rw [e1, Real.sInf_empty] at h1
    rw [e2, Real.sSup_empty] at h2
    exact absurd (h1.trans h2) (lt_irrefl _)

/-- The two receivers do not meet on the circle, when the arc of one line misses the other line. -/
theorem receivers_disjoint (e : Exp) (m : Curve × Curve) (hsub : ∀ j, e.arc j ⊆ unitInterval)
    (hoff : Disjoint ((lineOf m false).run '' e.arc false) (lineOf m true).trace) :
    Disjoint (cis '' Ioo (receiverEnds e m false).1 (receiverEnds e m false).2)
      (cis '' Ioo (receiverEnds e m true).1 (receiverEnds e m true).2) := by
  rw [disjoint_left]
  rintro w ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
  have h1 := (ends_subset e m false ha).1
  have h2 := (ends_subset e m true hb).1
  have he : edge e m b = edge e m a := by
    simp only [edge, hab]
  rw [he] at h2
  exact disjoint_left.1 hoff h1 (image_mono (hsub true) h2)

end Datum

/-- **Disjoint receivers** on `Base`, for the true marks. -/
theorem receivers_disjoint_of_base (p : PairParameters) (e : Exp) (δ : Decor) (x : DirectedPair) (γ : Ray × Ray)
    (h : Base e x γ)
    (hδ : δ e (line e x γ false, line e x γ true) = Datum.trueDec p e (line e x γ false, line e x γ true)) :
    let M := obs e δ x γ
    Disjoint (cis '' M.receivers false) (cis '' M.receivers true) := by
  intro M
  have hE : M.receiverEnds = Datum.receiverEnds e (line e x γ false, line e x γ true) :=
    show (δ e (line e x γ false, line e x γ true)).1 = _ by rw [hδ]; rfl
  unfold OuterObservation.receivers
  rw [hE]
  obtain ⟨-, -, -, -, -, -, hj⟩ := h
  refine Datum.receivers_disjoint e _ (fun j => ?_) ?_
  · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, harc, -⟩ := hj j
    exact Ioo_subset_Icc_self.trans (harc.trans Ioo_subset_Icc_self)
  · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hoff, -⟩ := hj false
    exact hoff


end IGBlueprint.E3
end

section
/-!
`goodOn_of_trueData` (PiecesData) from geometric statements, sorried here:

* `receiver_arc`: the receiver of line `j` is one open arc of the circle (and its turns): the side of the free arc from
  which path `j` arrives. It runs over the middle of the arc, and path `j`, read in the disk chart, lands in it.
* `boundary_steps` (almost surely, the ray fact): the outer datum is a finite step function.
* `heights_of_stepped`: then on the receivers the marks show the height of a line of the right colour.

Proved from them: the receivers are not empty, their order with the offsets, the arrival, and `GoodOn`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.E3

/-- **The receiver is one arc.** On `Base` there is an arc `(a, b)` of angles, shorter than a turn, whose turns are the
whole `receiverSet` of line `j`; it shows the point of the line at the middle of the free arc; and path `j`, read in the
disk chart, lands at a point of it. -/
theorem receiver_arc (e : Exp) (x : DirectedPair) (γ : Ray × Ray) (h : Base e x γ) (j : Bool) :
    let m := (line e x γ false, line e x γ true)
    ∃ a b : ℝ, a < b ∧ b - a < fullTurn ∧
      Datum.receiverSet e m j = ⋃ k : ℤ, Ioo (a + fullTurn * k) (b + fullTurn * k) ∧
      (∃ y ∈ Ioo a b, Datum.edge e m y = (Datum.lineOf m j).run (Datum.midTime e j)) ∧
      ∃ θ ∈ Ioo a b, Tendsto (fun t => InverseOn (Datum.bare e m).diskChart disc ((pr x j).run t))
        (𝓝[<] (arrive e x γ j)) (𝓝 (pt (cis θ))) := by
  sorry

/-- The observation with the true marks. -/
def trueObs (p : PairParameters) (e : Exp) (m : Curve × Curve) : OuterObservation :=
  ⟨m, Datum.receiverEnds e m, Datum.jumps p e m, Datum.offsets e m, e.seed, fun j => (e.seed j, e.radius j)⟩

/-- The outer datum of two lines is a finite step function: finitely many breaks, continuous from the right at 0 and at
each of them. -/
def Stepped (p : PairParameters) (e : Exp) (m : Curve × Curve) : Prop :=
  (Datum.breaks p e m).Finite ∧ ∀ b ∈ insert (0 : ℝ) (Datum.breaks p e m),
    ∃ ε > 0, ∀ y ∈ Ioo b (b + ε), Datum.heightFrom p e m y = Datum.heightFrom p e m b

/-- **The ray fact**, almost surely. It is not a property of `Base`: `simpleEnd` says nothing about the initial piece of
an auxiliary, a flow line from an interior point. Seen from outside it has two banks which follow its time forward from
one force point to the tip, and it retraces no arc (IG.tex lem:exteriorword, l.13143). No supplier in Lean. -/
theorem boundary_steps (p : PairParameters) (P : Measure DirectedPair) (hp : p.good) (hP : OrderedResampling p P)
    (J : Measure DirectedPair) (hJ : J = P) (e : Exp) (S : Source p J e) :
    ∀ᵐ ω ∂ S.μ, Base e (S.X ω) (S.Γ ω) →
      Stepped p e (line e (S.X ω) (S.Γ ω) false, line e (S.X ω) (S.Γ ω) true) := by
  sorry

/-- **The heights on the receivers**, when the datum is a finite step function: the second clause of `matched`. -/
theorem heights_of_stepped (p : PairParameters) (hp : p.good) (e : Exp) (x : DirectedPair) (γ : Ray × Ray)
    (h : Base e x γ) (hs : Stepped p e (line e x γ false, line e x γ true)) :
    let M := trueObs p e (line e x γ false, line e x γ true)
    ∀ s : Bool, ∃ c : ℝ, (c = π * chi p.q / 2 - lam p.q ∨ c = lam p.q - 3 * π * chi p.q / 2) ∧
      ∀ a ∈ M.receivers s,
        let x := a + fullTurn * M.offsets s
        let u := x - fullTurn * (⌊x / fullTurn⌋ : ℤ)
        u ∈ Ioo 0 fullTurn → u ∉ M.boundary.changes → M.height p x + (if s then p.d else 0) = c := by
  sorry

/-- The second clause of `matched` for the true marks, almost surely. -/
theorem receiver_heights (p : PairParameters) (P : Measure DirectedPair) (hp : p.good) (hP : OrderedResampling p P)
    (J : Measure DirectedPair) (hJ : J = P) (e : Exp) (S : Source p J e) :
    ∀ᵐ ω ∂ S.μ, Base e (S.X ω) (S.Γ ω) →
      let M := trueObs p e (line e (S.X ω) (S.Γ ω) false, line e (S.X ω) (S.Γ ω) true)
      ∀ s : Bool, ∃ c : ℝ, (c = π * chi p.q / 2 - lam p.q ∨ c = lam p.q - 3 * π * chi p.q / 2) ∧
        ∀ a ∈ M.receivers s,
          let x := a + fullTurn * M.offsets s
          let u := x - fullTurn * (⌊x / fullTurn⌋ : ℤ)
          u ∈ Ioo 0 fullTurn → u ∉ M.boundary.changes → M.height p x + (if s then p.d else 0) = c := by
  filter_upwards [boundary_steps p P hp hP J hJ e S] with ω hω hb
  exact heights_of_stepped p hp e _ _ hb (hω hb)

theorem fullTurn_pos' : (0 : ℝ) < fullTurn := by
  unfold fullTurn
  positivity

theorem cis_turn (y : ℝ) (k : ℤ) : cis (y + fullTurn * k) = cis y := by
  unfold cis fullTurn
  have h : (((y + 2 * π * (k : ℝ) : ℝ)) : ℂ) * Complex.I
      = (y : ℂ) * Complex.I + (k : ℂ) * (2 * (π : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- A turn of an arc shorter than a turn holds no end of another turn of it. -/
theorem turns_apart {a b : ℝ} (hb : b - a < fullTurn) {k k' : ℤ} {t : ℝ}
    (ht : t = a + fullTurn * k ∨ t = b + fullTurn * k) :
    t ∉ Ioo (a + fullTurn * k') (b + fullTurn * k') := by
  intro h
  have hT := fullTurn_pos'
  rcases ht with rfl | rfl
  · have h1 : (0 : ℝ) < fullTurn * ((k : ℝ) - k') := by
      have := h.1
      linarith
    have h2 : fullTurn * ((k : ℝ) - k') < fullTurn * 1 := by
      have := h.2
      linarith
    have h3 : (0 : ℝ) < ((k - k' : ℤ) : ℝ) := by
      push_cast
      exact pos_of_mul_pos_right h1 hT.le
    have h4 : ((k - k' : ℤ) : ℝ) < 1 := by
      push_cast
      exact lt_of_mul_lt_mul_left h2 hT.le
    have h5 : (0 : ℤ) < k - k' := by exact_mod_cast h3
    have h6 : k - k' < (1 : ℤ) := by exact_mod_cast h4
    omega
  · have h1 : fullTurn * ((k : ℝ) - k') < fullTurn * 0 := by
      have := h.2
      linarith
    have h2 : fullTurn * (-1) < fullTurn * ((k : ℝ) - k') := by
      have := h.1
      linarith
    have h3 : ((k - k' : ℤ) : ℝ) < 0 := by
      push_cast
      exact lt_of_mul_lt_mul_left h1 hT.le
    have h4 : (-1 : ℝ) < ((k - k' : ℤ) : ℝ) := by
      push_cast
      exact lt_of_mul_lt_mul_left h2 hT.le
    have h5 : k - k' < (0 : ℤ) := by exact_mod_cast h3
    have h6 : (-1 : ℤ) < k - k' := by exact_mod_cast h4
    omega

/-- **The receiver is the arc which holds the middle angle.** -/
theorem receiverEnds_of_arc (e : Exp) (x : DirectedPair) (γ : Ray × Ray) (h : Base e x γ) (j : Bool) :
    let m := (line e x γ false, line e x γ true)
    ∃ A B : ℝ, Datum.receiverEnds e m j = (A, B) ∧ B - A < fullTurn ∧ Datum.midAngle e m j ∈ Ioo A B ∧
      ∃ θ ∈ Ioo A B, Tendsto (fun t => InverseOn (Datum.bare e m).diskChart disc ((pr x j).run t))
        (𝓝[<] (arrive e x γ j)) (𝓝 (pt (cis θ))) := by
  intro m
  have hT := fullTurn_pos'
  obtain ⟨a, b, hab, hlen, hR, ⟨y, hy, hye⟩, θ, hθ, hlim⟩ := receiver_arc e x γ h j
  have hmemR : ∀ (z : ℝ) (k : ℤ), z ∈ Ioo (a + fullTurn * k) (b + fullTurn * k) →
      z ∈ Datum.receiverSet e m j := fun z k hz => by
    rw [hR]
    exact mem_iUnion.2 ⟨k, hz⟩
  -- the middle angle exists
  have hex : ∃ z, z ∈ Ico (0 : ℝ) fullTurn ∧ z ∈ Datum.receiverSet e m j ∧
      (Datum.lineOf m j).run (Datum.midTime e j) = Datum.edge e m z := by
    set n : ℤ := ⌊y / fullTurn⌋ with hn
    refine ⟨y + fullTurn * ((-n : ℤ) : ℝ), ⟨?_, ?_⟩, hmemR _ (-n) ⟨?_, ?_⟩, ?_⟩
    · have h1 : (n : ℝ) * fullTurn ≤ y := (le_div_iff₀ hT).1 (Int.floor_le _)
      push_cast
      linarith
    · have h1 : y < ((n : ℝ) + 1) * fullTurn := (div_lt_iff₀ hT).1 (Int.lt_floor_add_one _)
      push_cast
      linarith
    · linarith [hy.1]
    · linarith [hy.2]
    · rw [← hye]
      simp only [Datum.edge, cis_turn]
      rfl
  have hmid := Classical.epsilon_spec hex
  set μ := Datum.midAngle e m j with hμdef
  have hμR : μ ∈ Datum.receiverSet e m j := hmid.2.1
  rw [hR, mem_iUnion] at hμR
  obtain ⟨k, hk⟩ := hμR
  set A := a + fullTurn * (k : ℝ) with hA
  set B := b + fullTurn * (k : ℝ) with hB
  have hsub : Ioo A B ⊆ Datum.receiverSet e m j := fun z hz => hmemR z k hz
  have hnot : ∀ t, t = A ∨ t = B → t ∉ Datum.receiverSet e m j := by
    intro t ht hmem
    rw [hR, mem_iUnion] at hmem
    obtain ⟨k', hk'⟩ := hmem
    exact turns_apart hlen ht hk'
  have h1 : {z | z ≤ μ ∧ Icc z μ ⊆ Datum.receiverSet e m j} = Ioc A μ := by
    ext z
    constructor
    · rintro ⟨hz, hzs⟩
      refine ⟨?_, hz⟩
      by_contra hc
      exact hnot A (Or.inl rfl) (hzs ⟨not_lt.1 hc, hk.1.le⟩)
    · rintro ⟨hz, hz'⟩
      exact ⟨hz', fun w hw => hsub ⟨hz.trans_le hw.1, hw.2.trans_lt hk.2⟩⟩
  have h2 : {z | μ ≤ z ∧ Icc μ z ⊆ Datum.receiverSet e m j} = Ico μ B := by
    ext z
    constructor
    · rintro ⟨hz, hzs⟩
      refine ⟨hz, ?_⟩
      by_contra hc
      exact hnot B (Or.inr rfl) (hzs ⟨hk.2.le, not_lt.1 hc⟩)
    · rintro ⟨hz, hz'⟩
      exact ⟨hz, fun w hw => hsub ⟨hk.1.trans_le hw.1, hw.2.trans_lt hz'⟩⟩
  refine ⟨A, B, ?_, by rw [hA, hB]; linarith, hk, θ + fullTurn * (k : ℝ),
    ⟨by rw [hA]; linarith [hθ.1], by rw [hB]; linarith [hθ.2]⟩, ?_⟩
  · unfold Datum.receiverEnds
    rw [← hμdef, h1, h2, csInf_Ioc hk.1, csSup_Ico hk.2]
  · rw [cis_turn]
    exact hlim

/-- **The order of the receivers**: with the offsets the second one lies above the first and below its next copy. -/
theorem receivers_order (e : Exp) (x : DirectedPair) (γ : Ray × Ray) (h : Base e x γ)
    (hdis : Disjoint (cis '' Ioo (Datum.receiverEnds e (line e x γ false, line e x γ true) false).1
        (Datum.receiverEnds e (line e x γ false, line e x γ true) false).2)
      (cis '' Ioo (Datum.receiverEnds e (line e x γ false, line e x γ true) true).1
        (Datum.receiverEnds e (line e x γ false, line e x γ true) true).2)) :
    let m := (line e x γ false, line e x γ true)
    ∀ s ∈ Ioo (Datum.receiverEnds e m false).1 (Datum.receiverEnds e m false).2,
    ∀ t ∈ Ioo (Datum.receiverEnds e m true).1 (Datum.receiverEnds e m true).2,
      (t + fullTurn * Datum.offsets e m true) - (s + fullTurn * Datum.offsets e m false) ∈ Ioo 0 fullTurn := by
  intro m s hs t ht
  have hT := fullTurn_pos'
  obtain ⟨A, B, hAB, hlen, hμ, -⟩ := receiverEnds_of_arc e x γ h false
  obtain ⟨C, E, hCE, hlen', hμ', -⟩ := receiverEnds_of_arc e x γ h true
  rw [hAB] at hs hdis
  rw [hCE] at ht hdis
  change s ∈ Ioo A B at hs
  change t ∈ Ioo C E at ht
  change Disjoint (cis '' Ioo A B) (cis '' Ioo C E) at hdis
  set μ := Datum.midAngle e m false with hμdef
  set ν := Datum.midAngle e m true with hνdef
  have ho0 : Datum.offsets e m false = 0 := rfl
  have ho1 : Datum.offsets e m true = ⌊(μ - ν) / fullTurn⌋ + 1 := rfl
  set o : ℤ := Datum.offsets e m true with ho
  have hlow : μ < ν + fullTurn * (o : ℝ) := by
    have h1 : μ - ν < ((⌊(μ - ν) / fullTurn⌋ : ℝ) + 1) * fullTurn :=
      (div_lt_iff₀ hT).1 (Int.lt_floor_add_one _)
    rw [ho1]
    push_cast
    linarith
  have hhigh : ν + fullTurn * (o : ℝ) ≤ μ + fullTurn := by
    have h1 : (⌊(μ - ν) / fullTurn⌋ : ℝ) * fullTurn ≤ μ - ν := (le_div_iff₀ hT).1 (Int.floor_le _)
    rw [ho1]
    push_cast
    linarith
  have hapart : ∀ (w : ℝ) (k : ℤ), w ∈ Ioo A B → w + fullTurn * k ∈ Ioo (C + fullTurn * o) (E + fullTurn * o) →
      False := by
    intro w k hw hw'
    have h1 : w + fullTurn * ((k - o : ℤ) : ℝ) ∈ Ioo C E := by
      push_cast
      exact ⟨by linarith [hw'.1], by linarith [hw'.2]⟩
    exact disjoint_left.1 hdis ⟨w, hw, rfl⟩ ⟨_, h1, cis_turn _ _⟩
  have hν' : ν + fullTurn * (o : ℝ) ∈ Ioo (C + fullTurn * o) (E + fullTurn * o) :=
    ⟨by linarith [hμ'.1], by linarith [hμ'.2]⟩
  have hne : ν + fullTurn * (o : ℝ) < μ + fullTurn := by
    refine lt_of_le_of_ne hhigh fun he => hapart μ 1 hμ ?_
    rw [Int.cast_one, mul_one, ← he]
    exact hν'
  have hBC : B ≤ C + fullTurn * (o : ℝ) := by
    by_contra hc
    rw [not_le] at hc
    have h1 : max μ (C + fullTurn * o) < min B (ν + fullTurn * o) :=
      max_lt (lt_min hμ.2 hlow) (lt_min hc hν'.1)
    obtain ⟨w, hw1, hw2⟩ := exists_between h1
    rw [max_lt_iff] at hw1
    rw [lt_min_iff] at hw2
    refine hapart w 0 ⟨hμ.1.trans hw1.1, hw2.1⟩ ?_
    rw [Int.cast_zero, mul_zero, add_zero]
    exact ⟨hw1.2, hw2.2.trans hν'.2⟩
  have hEA : E + fullTurn * (o : ℝ) ≤ A + fullTurn := by
    by_contra hc
    rw [not_le] at hc
    have h1 : max (A + fullTurn) (ν + fullTurn * o) < min (E + fullTurn * o) (μ + fullTurn) :=
      max_lt (lt_min hc (by linarith [hμ.1])) (lt_min hν'.2 hne)
    obtain ⟨w, hw1, hw2⟩ := exists_between h1
    rw [max_lt_iff] at hw1
    rw [lt_min_iff] at hw2
    refine hapart (w - fullTurn) 1 ⟨by linarith [hw1.1], by linarith [hw2.2, hμ.2]⟩ ?_
    rw [Int.cast_one, mul_one, sub_add_cancel]
    exact ⟨hν'.1.trans hw1.2, hw2.1⟩
  rw [ho0, Int.cast_zero, mul_zero, add_zero]
  exact ⟨by linarith [hs.2, ht.1], by linarith [hs.1, ht.2]⟩

/-- **The true marks are a good observation**, from `receiver_arc` and `receiver_heights`. The statement is that of
`goodOn_of_trueData` (E4Data). -/
theorem goodOn_of_pieces (p : PairParameters) (P : Measure DirectedPair) (hp : p.good)
    (hP : OrderedResampling p P) (δ : Decor) (h : TrueData p P δ) : GoodOn p P δ := by
  intro J hJ e S
  filter_upwards [h J hJ e S, receiver_heights p P hp hP J hJ e S] with ω hω hh hb
  have hδ := hω hb
  set x := S.X ω with hx
  set γ := S.Γ ω with hγ
  set m := (line e x γ false, line e x γ true) with hm
  have hdis := receivers_disjoint_of_base p e δ x γ hb hδ
  have hchart := chart_of_base e δ x γ hb
  have hheights := hh hb
  have hM : obs e δ x γ = trueObs p e m := by
    unfold obs trueObs
    simp only [← hm, hδ]
    rfl
  unfold DecorGood
  simp only
  rw [hM] at hdis hchart ⊢
  change Disjoint (cis '' Ioo (Datum.receiverEnds e m false).1 (Datum.receiverEnds e m false).2)
    (cis '' Ioo (Datum.receiverEnds e m true).1 (Datum.receiverEnds e m true).2) at hdis
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9⟩ := hchart
  have hne : ∀ j, (Datum.receiverEnds e m j).1 < (Datum.receiverEnds e m j).2 := fun j => by
    obtain ⟨A, B, hAB, -, hμ, -⟩ := receiverEnds_of_arc e x γ hb j
    rw [hAB]
    exact hμ.1.trans hμ.2
  obtain ⟨j1, j2⟩ := Datum.jumps_sorted p e m
  refine ⟨⟨c1, c2, c3, c4, c5, c6, c7, hne, hdis, c8, c9, j1, j2⟩,
    ⟨receivers_order e x γ hb hdis, hheights⟩, fun j => ?_⟩
  obtain ⟨A, B, hAB, -, -, θ, hθ, hlim⟩ := receiverEnds_of_arc e x γ hb j
  refine ⟨θ, ?_, hlim⟩
  show θ ∈ Ioo (Datum.receiverEnds e m j).1 (Datum.receiverEnds e m j).2
  rw [hAB]
  exact hθ


end IGBlueprint.E3
end
