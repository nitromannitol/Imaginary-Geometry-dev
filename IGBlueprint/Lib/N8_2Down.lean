import IGBlueprint.Lib.N8_2Root
import IGBlueprint.Lib.RMkGiven

/-!
# Node 8.2: the downward arc given the upward end data (C1 board draft, not compiled)

`NearTop` compares the downward arcs of the original and the changed wall. This file reduces it to
an exact measurability interface and one analytic comparison.

* `downRead k r noise` reads the downward arc from the upward end data
  `r = ((), end history, side, remaining wall)` of 7.3's second fresh clause and the upward noise.
  `downArc_eq` shows that the downward arc of a pass is exactly this reading (definitional).
* `downKernel k r` is the law of that reading under the fresh field `(passWord k side remaining).field k`.
* `DownGiven k u` (open measurability input): the downward arc has conditional law `downKernel k`
  given the upward end data. It follows from the second fresh clause of 7.3 by
  `N8_2Prox.given_comp_pair` once `downRead k` is jointly measurable.
* `downGiven_of_measurable`: `DownGiven k u` from the exact 7.3 premise and joint measurability of
  `downRead k` (via `given_comp_pair_ae`, the a.e. form of `N8_2Prox.given_comp_pair`, and
  `given_congr_kernel`).
* `RecordNear k` (open analytic input, C1-C6 of NEARTOP-DECOMPOSITION.md): for the original and
  changed walls the upward end data couple, outside a set of small mass, into pairs whose downward
  kernels are near. The kernel is the same function `downKernel k` for both walls.
* `nearTop_of_records`: `PassesMeasurable`, `DownGiven` and `RecordNear` give `N8_2Root.NearTop`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N8_2Down

open IGBlueprint IGBlueprint.Lib

/-- A cursor record: trace so far, word, done flag, chart on the closed half-plane. -/
abbrev Record := Curve × Word × Bool × (Sph → Sph)

/-- The upward end data of 7.3's second fresh clause, with its trivial prior. -/
abbrev UpData := Unit × (ℕ → Record) × Side × Wall

/-- The upward arc read from the end history: the trace at the first finished cursor. -/
def arcOf (e : ℕ → Record) : Curve := (e (sInf {n | (e n).2.2.1 = true})).1

/-- The downward arc read from the upward end data and the upward noise (`Pass.downArc`). -/
def downRead (k : ℝ) (r : UpData) (noise : HField) : Curve :=
  (Pass.arc ⟨k, r.2.2.1.opp, r.2.2.2.flip, pullAdd hWin (fun y => -y⁻¹)
      (fun y => chi k * (2 * y.arg - Real.pi) + r.2.2.1.sign * 2 * lp k) noise⟩).map
    ((incident (arcOf r.2.1) r.2.2.1.opp.sign).chart ∘ exchange)

/-- **The downward arc is the reading of the upward end data and noise.** -/
theorem downArc_eq (p : Pass) :
    p.downArc = downRead p.k ((), p.endHistory, p.side, p.remaining) p.noise := rfl

/-- The conditional law of the downward arc given the upward end data. -/
def downKernel (k : ℝ) (r : UpData) : Measure Curve :=
  ((passWord k r.2.2.1 r.2.2.2).field k).map (downRead k r)

/-- The upward end data of the left pass along `u`. -/
def upData (k : ℝ) (u : Wall) (h : HField) : UpData :=
  ((), (upPass k .left u h).endHistory, (upPass k .left u h).side, (upPass k .left u h).remaining)

/-- **The downward arc given the upward end data (open measurability input).** -/
def DownGiven (k : ℝ) (u : Wall) : Prop :=
  Given ((passWord k .left u).field k) (upData k u) (fun h => (bothPasses k .left u h).2)
    (downKernel k)

/-- A conditional law may be changed on a null set of the record law. -/
theorem given_congr_kernel {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace Y] {P : Measure Ω} {F : Ω → X} {G : Ω → Y} {K K' : X → Measure Y}
    (h : Given P F G K) (he : ∀ᵐ x ∂P.map F, K x = K' x) : Given P F G K' := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨h1, h2, h3.congr he, ?_, fun A B hA hB => ?_⟩
  · filter_upwards [h4, he] with x hx hxe
    rw [← hxe]
    exact hx
  · rw [h5 A B hA hB]
    refine lintegral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [ae_of_ae_map h1 he] with ω hω
    rw [hω]

/-- `N8_2Prox.given_comp_pair` for an a.e. measurable record. The metric on the observation space is
only carried because `N8_2Prox` declares it for its whole file. -/
theorem given_comp_pair_ae {Ω H X Y : Type} [MeasurableSpace Ω] [MeasurableSpace H]
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [Nonempty Y]
    {P : Measure Ω} [IsFiniteMeasure P] {F : Ω → H} {N : Ω → Y} {K : H → Measure Y}
    (h : Given P F N K) {Φ : H × Y → X} (hΦ : Measurable Φ) :
    ∃ κ : ProbabilityTheory.Kernel H Y, ProbabilityTheory.IsMarkovKernel κ ∧
      (∀ᵐ x ∂P.map F, κ x = K x) ∧
      Given P F (fun ω => Φ (F ω, N ω)) (fun x => (κ x).map fun y => Φ (x, y)) := by
  have he : F =ᵐ[P] h.1.mk F := h.1.ae_eq_mk
  have h' : Given P (h.1.mk F) N K := RMk.given_congr h he (EventuallyEq.refl _ _)
  obtain ⟨κ, hκ, hκK, hg⟩ := N8_2Prox.given_comp_pair h' h.1.measurable_mk hΦ
  have hmap : P.map (h.1.mk F) = P.map F := (Measure.map_congr he).symm
  refine ⟨κ, hκ, hmap ▸ hκK, RMk.given_congr hg he.symm ?_⟩
  filter_upwards [he] with ω hω
  rw [hω]

/-- **The downward arc given the upward end data, with any kernel `K`.** -/
def DownGivenK (k : ℝ) (u : Wall) (K : UpData → Measure Curve) : Prop :=
  Given ((passWord k .left u).field k) (upData k u) (fun h => (bothPasses k .left u h).2) K

/-- The kernel of a reading `Φ` of the end data and fresh noise. -/
def readKernel (k : ℝ) (Φ : UpData × HField → Curve) (r : UpData) : Measure Curve :=
  ((passWord k r.2.2.1 r.2.2.2).field k).map fun y => Φ (r, y)

/-- **DownGiven from 7.3 and an a.e. measurable reading.** If a jointly measurable `Φ` reads the
downward arc from the end data and the upward noise almost surely, the downward arc has conditional
law `readKernel k Φ`. This is the form N1's `N7_3OnePass` machinery supplies: there the retained
chart is replaced, on the good event, by the measurable wall chart code. -/
theorem downGivenK_of_ae (h73 : N8_2Half.N73) {k : ℝ} (hk : ordinary k) {u : Wall}
    (hu : u.valid) {Φ : UpData × HField → Curve} (hΦ : Measurable Φ)
    (hae : ∀ᵐ h ∂(passWord k .left u).field k,
      (bothPasses k .left u h).2 = Φ (upData k u h, (upPass k .left u h).noise)) :
    DownGivenK k u (readKernel k Φ) := by
  haveI hP : IsProbabilityMeasure ((passWord k .left u).field k) := (h73 k .left u hk hu).2.1
  haveI : Nonempty HField := nonempty_of_isProbabilityMeasure ((passWord k .left u).field k)
  have h2 := (h73 k .left u hk hu).2.2.2.1.2
  obtain ⟨κ, -, hκK, hg⟩ := given_comp_pair_ae h2 hΦ
  have hg' : Given ((passWord k .left u).field k) (upData k u)
      (fun h => (bothPasses k .left u h).2) (fun x => (κ x).map fun y => Φ (x, y)) := by
    refine RMk.given_congr hg (Eventually.of_forall fun _ => rfl) ?_
    filter_upwards [hae] with h hh
    exact hh.symm
  refine given_congr_kernel hg' ?_
  filter_upwards [hκK] with x hx
  rw [hx]
  rfl

/-- **DownGiven from 7.3 and joint measurability of the reading.** -/
theorem downGiven_of_measurable (h73 : N8_2Half.N73) {k : ℝ} (hk : ordinary k) {u : Wall}
    (hu : u.valid) (hΦ : Measurable fun z : UpData × HField => downRead k z.1 z.2) :
    DownGiven k u := by
  haveI hP : IsProbabilityMeasure ((passWord k .left u).field k) := (h73 k .left u hk hu).2.1
  haveI : Nonempty HField := nonempty_of_isProbabilityMeasure ((passWord k .left u).field k)
  have h2 := (h73 k .left u hk hu).2.2.2.1.2
  obtain ⟨κ, -, hκK, hg⟩ := given_comp_pair_ae h2 hΦ
  have hg' : Given ((passWord k .left u).field k) (upData k u)
      (fun h => (bothPasses k .left u h).2) (fun x => (κ x).map fun y => downRead k x y) :=
    RMk.given_congr hg (Eventually.of_forall fun _ => rfl) (Eventually.of_forall fun _ => rfl)
  refine given_congr_kernel hg' ?_
  filter_upwards [hκK] with x hx
  rw [hx]
  rfl

/-- **Matched upward end data (open analytic input, C1-C6)**, for a kernel `K` of the downward arc
given the end data. -/
def RecordNearK (k : ℝ) (K : UpData → Measure Curve) : Prop :=
  ∀ (w : Wall) (c : ℕ → ℝ), w.valid → w.top < 0 → (∀ n, 0 < c n ∧ ∀ i, w.pos i < c n) →
    Tendsto c atTop atTop → ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      ∃ (J : Measure (UpData × UpData)) (G : Set (UpData × UpData)),
        IsProbabilityMeasure J ∧ MeasurableSet G ∧
        J.map Prod.fst =
          ((passWord k .left (w.changeTop (c n))).field k).map (upData k (w.changeTop (c n))) ∧
        J.map Prod.snd = ((passWord k .left w).field k).map (upData k w) ∧
        J Gᶜ ≤ ENNReal.ofReal (ε / 2) ∧
        ∀ l ∈ G, N8_2Prox.Near ε (ENNReal.ofReal (ε / 2)) (K l.1) (K l.2)

/-- `RecordNearK` for the literal downward reading. -/
def RecordNear (k : ℝ) : Prop := RecordNearK k (downKernel k)

/-- The downward marginal of the directed walk law is the law of the downward arc. -/
theorem map_snd_directWalkLaw {k : ℝ} (hmeas : N8_2Root.PassesMeasurable k) {u : Wall}
    (hu : u.valid) :
    (directWalkLaw k .left u).map Prod.snd =
      ((passWord k .left u).field k).map (fun h => (bothPasses k .left u h).2) := by
  unfold directWalkLaw
  exact AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable (hmeas u hu)

/-- **NearTop from the downward conditional laws and matched end data.** -/
theorem nearTop_of_recordsK {k : ℝ} (hmeas : N8_2Root.PassesMeasurable k)
    {K : UpData → Measure Curve} (hdown : ∀ u : Wall, u.valid → DownGivenK k u K)
    (hrec : RecordNearK k K) : N8_2Root.NearTop k := by
  intro w c hw ht hc hcl ε hε
  filter_upwards [hrec w c hw ht hc hcl ε hε] with n hn
  obtain ⟨J, G, hJ, hG, hJ1, hJ2, hGc, hnear⟩ := hn
  haveI := hJ
  have hw' : (w.changeTop (c n)).valid := N8_2Wall.changeTop_valid hw (hc n).1 (hc n).2
  rw [map_snd_directWalkLaw hmeas hw', map_snd_directWalkLaw hmeas hw]
  have h := N8_2Prox.near_of_given (hdown w hw) (hdown _ hw') hJ1 hJ2 hG hnear
  refine N8_2Prox.near_mono le_rfl ?_ h
  have hε2 : 0 ≤ ε / 2 := by linarith
  have h2 : ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) = ENNReal.ofReal ε := by
    rw [← ENNReal.ofReal_add hε2 hε2]
    congr 1
    ring
  calc ENNReal.ofReal (ε / 2) + J Gᶜ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := by
        gcongr
    _ = ENNReal.ofReal ε := h2

/-- `nearTop_of_recordsK` for the literal downward reading. -/
theorem nearTop_of_records {k : ℝ} (hmeas : N8_2Root.PassesMeasurable k)
    (hdown : ∀ u : Wall, u.valid → DownGiven k u) (hrec : RecordNear k) :
    N8_2Root.NearTop k :=
  nearTop_of_recordsK (K := downKernel k) hmeas hdown hrec

/-- **NearTop from 7.3, an a.e. reading and matched end data.** -/
theorem nearTop_of_reading (h73 : N8_2Half.N73) {k : ℝ} (hk : ordinary k)
    (hmeas : N8_2Root.PassesMeasurable k) {Φ : UpData × HField → Curve} (hΦ : Measurable Φ)
    (hae : ∀ u : Wall, u.valid → ∀ᵐ h ∂(passWord k .left u).field k,
      (bothPasses k .left u h).2 = Φ (upData k u h, (upPass k .left u h).noise))
    (hrec : RecordNearK k (readKernel k Φ)) : N8_2Root.NearTop k :=
  nearTop_of_recordsK hmeas (fun u hu => downGivenK_of_ae h73 hk hu hΦ (hae u hu)) hrec

end IGBlueprint.Lib.N8_2Down
