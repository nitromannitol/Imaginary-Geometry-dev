import IGBlueprint.Lib.N76_5Side
import IGBlueprint.Lib.N76_1Readings
import IGBlueprint.Lib.N76_5SeamLimit

/-!
# Lemma 76.5, far field: measurable readings of the reference surface

The seam clock, the two shore points of the overlap loop and the radius of the loop, written so
that they are measurable in the bead sequence, with the proofs that they are the right quantities
on welded surfaces.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.N765

open IGBlueprint
open IGBlueprint.Lib.N76_4Rigid
open IGBlueprint.Lib.N76_5Tail
open IGBlueprint.Lib.CurveBorel
attribute [local instance] IGBlueprint.Lib.CurveBorel.sphMetric

/-! ### Measurability of the fields of a bead -/

theorem measurable_beadOf (n : ℕ) : Measurable fun D : BeadSequence => (D n).2 :=
  (measurable_pi_apply n).snd

theorem measurable_beadTriple :
    Measurable fun B : QuantumBead => (B.strip, B.field, B.bank) :=
  Measurable.of_comap_le le_rfl

theorem measurable_beadStrip (p : Sph) : Measurable fun B : QuantumBead => B.strip p :=
  (measurable_pi_apply p).comp measurable_beadTriple.fst

theorem measurable_beadField : Measurable fun B : QuantumBead => B.field :=
  measurable_beadTriple.snd.fst

theorem measurable_beadBank (s : Side) (y : ℝ) : Measurable fun B : QuantumBead => B.bank s y :=
  (measurable_pi_apply y).comp ((measurable_pi_apply s).comp measurable_beadTriple.snd.snd)

theorem measurable_beadShore (γ : ℝ) (s : Side) :
    Measurable fun B : QuantumBead => B.length γ s := by
  have h : Measurable fun g : Fld quantumStrip => stripLengthLimit γ (stripShore g s) := by
    have hs : Measurable fun g : Fld quantumStrip => stripShore g s := by
      unfold stripShore
      exact IGBlueprint.Lib.N76_1Readings.measurable_stripShore s
    exact (IGBlueprint.Lib.N76_1Readings.measurable_stripLengthLimit γ).comp hs
  exact h.comp measurable_beadField

theorem measurable_beadShore_apply (γ : ℝ) (s : Side) {S : Set ℝ} (hS : MeasurableSet S) :
    Measurable fun B : QuantumBead => B.length γ s S :=
  (Measure.measurable_coe hS).comp (measurable_beadShore γ s)

/-! ### The seam clock -/

/-- The left limit of the seam clock, read on the rationals. -/
def farClockE (γ t : ℝ) (D : BeadSequence) : ℝ≥0∞ :=
  ∑' n, ⨆ q : ℚ, if (D n).2.bank .left (q : ℝ) < t then
    (D n).2.length γ .left (Ici (q : ℝ)) else 0

def farClock (γ t : ℝ) (D : BeadSequence) : ℝ := (farClockE γ t D).toReal

theorem measurable_farClock (γ t : ℝ) : Measurable (farClock γ t) := by
  refine (Measurable.ennreal_tsum fun n => Measurable.iSup fun q => ?_).ennreal_toReal
  refine Measurable.ite ?_ ?_ measurable_const
  · exact ((measurable_beadBank .left (q : ℝ)).comp (measurable_beadOf n)) measurableSet_Iio
  · exact (measurable_beadShore_apply γ .left measurableSet_Ici).comp (measurable_beadOf n)

variable {γ : ℝ} {D : BeadSequence} {A : Curve}

theorem farBank_anti (M : Maps D A) (n : ℕ) : Antitone ((D n).2.bank .left) := by
  intro x y hxy
  rw [M.bank, M.bank]
  exact (M.umono n .left).monotone (by simpa [sgn] using neg_le_neg hxy)

theorem farClock_term (M : Maps D A) (n : ℕ) (t : ℝ) :
    (⨆ q : ℚ, if (D n).2.bank .left (q : ℝ) < t then
      (D n).2.length γ .left (Ici (q : ℝ)) else 0) =
      (D n).2.length γ .left ((D n).2.bank .left ⁻¹' Iio t) := by
  have ha := farBank_anti M n
  have hc := bank_cont M n .left
  have e : (D n).2.bank .left ⁻¹' Iio t =
      ⋃ q : {q : ℚ // (D n).2.bank .left (q : ℝ) < t}, Ici ((q : ℚ) : ℝ) := by
    ext y
    simp only [mem_preimage, mem_Iio, mem_iUnion, mem_Ici, Subtype.exists, exists_prop]
    constructor
    · intro hy
      have ho : IsOpen ((D n).2.bank .left ⁻¹' Iio t) := isOpen_Iio.preimage hc
      obtain ⟨l, u, hlu, hs⟩ := mem_nhds_iff_exists_Ioo_subset.1 (ho.mem_nhds hy)
      obtain ⟨q, h1, h2⟩ := exists_rat_btwn hlu.1
      exact ⟨q, hs ⟨h1, h2.trans hlu.2⟩, h2.le⟩
    · rintro ⟨q, hq, hqy⟩
      exact lt_of_le_of_lt (ha hqy) hq
  have hd : Directed (· ⊆ ·)
      fun q : {q : ℚ // (D n).2.bank .left (q : ℝ) < t} => Ici ((q : ℚ) : ℝ) := by
    refine Antitone.directed_le (fun a b hab => ?_)
    exact Ici_subset_Ici.2 (Rat.cast_le.2 hab)
  rw [e, hd.measure_iUnion]
  refine le_antisymm (iSup_le fun q => ?_) (iSup_le fun q => ?_)
  · split
    · rename_i h
      exact le_iSup (fun q : {q : ℚ // (D n).2.bank .left (q : ℝ) < t} =>
        (D n).2.length γ .left (Ici ((q : ℚ) : ℝ))) ⟨q, h⟩
    · exact zero_le
  · exact le_iSup_of_le (q : ℚ) (by rw [if_pos q.2])

/-- On a welded surface the reading is the seam clock. -/
theorem farClock_eq (C : IGBlueprint.Lib.N76_5Tail.Chain γ D A) (M : Maps D A) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    farClock γ t D = clk γ D t := by
  set μ := alongShore γ (fun n => (D n).2) .left with hμ
  have hE : farClockE γ t D = μ (Ico 0 t) := by
    rw [hμ, along_apply M .left measurableSet_Ico]
    refine tsum_congr fun n => ?_
    rw [farClock_term M n t]
    congr 1
    ext y
    have h := M.bank n .left y
    have h0 := (u_mem01 M n .left (sgn .left y)).1
    rw [← h] at h0
    simp only [mem_preimage, mem_Iio, mem_Ico]
    exact ⟨fun hy => ⟨h0.le, hy⟩, fun hy => hy.2⟩
  have htm : t ∈ Ico (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
  have hfin : μ (Icc 0 t) < ⊤ := (C.seam.1 .left).2.2.2.1 t htm
  have hle : μ (Ico 0 t) ≤ μ (Icc 0 t) := measure_mono Ico_subset_Icc_self
  have h1 : farClock γ t D ≤ clk γ D t := by
    unfold farClock
    rw [hE]
    exact ENNReal.toReal_mono hfin.ne hle
  have h2 : ∀ s ∈ Ioo 0 t, clk γ D s ≤ farClock γ t D := by
    intro s hs
    unfold farClock
    rw [hE]
    exact ENNReal.toReal_mono (lt_of_le_of_lt hle hfin).ne
      (measure_mono fun x hx => ⟨hx.1, lt_of_le_of_lt hx.2 hs.2⟩)
  refine le_antisymm h1 ?_
  have hc : ContinuousAt (clk γ D) t :=
    (clk_cont C).continuousAt (Ico_mem_nhds ht.1 ht.2)
  refine le_of_tendsto (x := 𝓝[<] t) (hc.tendsto.mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [Ioo_mem_nhdsLT ht.1] with s hs
  exact h2 s hs

/-! ### The shore points of the loop -/

/-- The point of the left shore with length `u` above it. -/
def farYL (γ u : ℝ) (B : QuantumBead) : ℝ :=
  (⨆ q : ℚ, if ENNReal.ofReal u < B.length γ .left (Ioi (q : ℝ)) then
    ((q : ℝ) : EReal) else ⊥).toReal

/-- The point of the right shore with length `u` below it. -/
def farYR (γ u : ℝ) (B : QuantumBead) : ℝ :=
  (⨅ q : ℚ, if ENNReal.ofReal u < B.length γ .right (Iio (q : ℝ)) then
    ((q : ℝ) : EReal) else ⊤).toReal

theorem measurable_farYL (γ : ℝ) {u : QuantumBead → ℝ} (hu : Measurable u) :
    Measurable fun B => farYL γ (u B) B := by
  refine (Measurable.iSup fun q => ?_).ereal_toReal
  refine Measurable.ite ?_ measurable_const measurable_const
  exact measurableSet_lt hu.ennreal_ofReal (measurable_beadShore_apply γ .left measurableSet_Ioi)

theorem measurable_farYR (γ : ℝ) {u : QuantumBead → ℝ} (hu : Measurable u) :
    Measurable fun B => farYR γ (u B) B := by
  refine (Measurable.iInf fun q => ?_).ereal_toReal
  refine Measurable.ite ?_ measurable_const measurable_const
  exact measurableSet_lt hu.ennreal_ofReal (measurable_beadShore_apply γ .right measurableSet_Iio)

private theorem sSup_rat_lt (y : ℝ) :
    (⨆ q : ℚ, if (q : ℝ) < y then ((q : ℝ) : EReal) else ⊥) = (y : EReal) := by
  refine le_antisymm (iSup_le fun q => ?_) (le_of_forall_lt fun c hc => ?_)
  · split
    · rename_i h; exact EReal.coe_le_coe_iff.2 h.le
    · exact bot_le
  · obtain ⟨q, h1, h2⟩ := EReal.lt_iff_exists_rat_btwn.1 hc
    have h3 : (q : ℝ) < y := EReal.coe_lt_coe_iff.1 h2
    exact lt_of_lt_of_le h1 (le_iSup_of_le q (by rw [if_pos h3]))

private theorem sInf_rat_gt (y : ℝ) :
    (⨅ q : ℚ, if y < (q : ℝ) then ((q : ℝ) : EReal) else ⊤) = (y : EReal) := by
  refine le_antisymm (le_of_forall_gt fun c hc => ?_) (le_iInf fun q => ?_)
  · obtain ⟨q, h1, h2⟩ := EReal.lt_iff_exists_rat_btwn.1 hc
    have h3 : y < (q : ℝ) := EReal.coe_lt_coe_iff.1 h1
    exact lt_of_le_of_lt (iInf_le_of_le q (by rw [if_pos h3])) h2
  · split
    · rename_i h; exact EReal.coe_le_coe_iff.2 h.le
    · exact le_top

theorem farYL_eq {u y : ℝ} {B : QuantumBead} (hu : 0 ≤ u)
    (hlt : ∀ q : ℝ, ENNReal.ofReal u < B.length γ .left (Ioi q) ↔ q < y) :
    farYL γ u B = y := by
  unfold farYL
  have e : (fun q : ℚ => if ENNReal.ofReal u < B.length γ .left (Ioi (q : ℝ)) then
      ((q : ℝ) : EReal) else ⊥) = fun q : ℚ => if (q : ℝ) < y then ((q : ℝ) : EReal) else ⊥ :=
    funext fun q => by simp only [hlt]
  rw [e, sSup_rat_lt, EReal.toReal_coe]

theorem farYR_eq {u y : ℝ} {B : QuantumBead} (hu : 0 ≤ u)
    (hlt : ∀ q : ℝ, ENNReal.ofReal u < B.length γ .right (Iio q) ↔ y < q) :
    farYR γ u B = y := by
  unfold farYR
  have e : (fun q : ℚ => if ENNReal.ofReal u < B.length γ .right (Iio (q : ℝ)) then
      ((q : ℝ) : EReal) else ⊤) = fun q : ℚ => if y < (q : ℝ) then ((q : ℝ) : EReal) else ⊤ :=
    funext fun q => by simp only [hlt]
  rw [e, sInf_rat_gt, EReal.toReal_coe]

/-! ### The radius of the loop -/

/-- The point of the crosscut between the two shore points. -/
def farSeg (yL yR r : ℝ) : ℂ := (1 - (r : ℂ)) * (yR : ℂ) + (r : ℂ) * (-(yL : ℂ) + π * Complex.I)

/-- The largest modulus on the image of the crosscut, read on rational points of the strip. -/
def farRad (B : QuantumBead) (yL yR : ℝ) : ℝ≥0∞ :=
  ⨅ m : ℕ, ⨆ z : ℚ × ℚ, ⨆ r : ℚ,
    if 0 ≤ (z.2 : ℝ) ∧ (z.2 : ℝ) ≤ π ∧ (r : ℝ) ∈ Icc (0 : ℝ) 1 ∧
      ‖((z.1 : ℝ) : ℂ) + ((z.2 : ℝ) : ℂ) * Complex.I - farSeg yL yR r‖ < 1 / (m + 1)
    then ‖value (B.strip (pt (((z.1 : ℝ) : ℂ) + ((z.2 : ℝ) : ℂ) * Complex.I)))‖ₑ else 0

theorem measurable_farRad {Ω : Type*} [MeasurableSpace Ω] {B : Ω → QuantumBead} {a b : Ω → ℝ}
    (hB : Measurable B) (ha : Measurable a) (hb : Measurable b) :
    Measurable fun ω => farRad (B ω) (a ω) (b ω) := by
  refine Measurable.iInf fun m => Measurable.iSup fun z => Measurable.iSup fun r => ?_
  refine Measurable.ite ?_ ?_ measurable_const
  · have hs : Measurable fun ω => ‖((z.1 : ℝ) : ℂ) + ((z.2 : ℝ) : ℂ) * Complex.I
        - farSeg (a ω) (b ω) r‖ := by
      unfold farSeg
      fun_prop
    exact (MeasurableSet.const _).inter ((MeasurableSet.const _).inter
      ((MeasurableSet.const _).inter (measurableSet_lt hs measurable_const)))
  · exact (((IGBlueprint.Lib.N76_5Seam.measurable_value_sph).comp
      (measurable_beadStrip _)).comp hB).enorm

theorem farSeg_im (yL yR r : ℝ) : (farSeg yL yR r).im = r * π := by
  simp [farSeg]

theorem farSeg_continuous (yL yR : ℝ) : Continuous (farSeg yL yR) := by
  unfold farSeg; fun_prop

/-- On a strip that is continuous up to the boundary the reading is the largest modulus. -/
theorem farRad_eq {B : QuantumBead} {yL yR R : ℝ}
    (hc : ContinuousOn (fun z => B.strip (pt z)) (closure stripArea))
    (hp : ∀ r ∈ Icc (0 : ℝ) 1, B.strip (pt (farSeg yL yR r)) ≠ pole)
    (hle : ∀ r ∈ Icc (0 : ℝ) 1, ‖value (B.strip (pt (farSeg yL yR r)))‖ ≤ R)
    (hmax : ∃ r ∈ Icc (0 : ℝ) 1, ‖value (B.strip (pt (farSeg yL yR r)))‖ = R) :
    farRad B yL yR = ENNReal.ofReal R := by
  have hcl : closure stripArea = {z : ℂ | 0 ≤ z.im ∧ z.im ≤ π} := by
    have e : stripArea = univ ×ℂ Ioo 0 π := by
      ext z; simp [stripArea, Complex.mem_reProdIm]
    rw [e, Complex.closure_reProdIm, closure_univ, closure_Ioo Real.pi_pos.ne]
    ext z; simp [Complex.mem_reProdIm]
  have hmem : ∀ r ∈ Icc (0 : ℝ) 1, farSeg yL yR r ∈ closure stripArea := by
    intro r hr
    rw [hcl]
    refine ⟨?_, ?_⟩ <;> rw [farSeg_im]
    · exact mul_nonneg hr.1 Real.pi_pos.le
    · exact mul_le_of_le_one_left Real.pi_pos.le hr.2
  set g : ℂ → ℝ := fun z => ‖value (B.strip (pt z))‖ with hg
  have hgc : ∀ r ∈ Icc (0 : ℝ) 1, ContinuousWithinAt g (closure stripArea) (farSeg yL yR r) := by
    intro r hr
    have h1 : ContinuousAt value (B.strip (pt (farSeg yL yR r))) := by
      obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.1 (hp r hr)
      rw [← hw, OnePoint.continuousAt_coe]
      exact continuousAt_id
    exact (ContinuousAt.comp_continuousWithinAt (f := fun z => B.strip (pt z)) h1
      (hc _ (hmem r hr))).norm
  have hR : 0 ≤ R := by
    obtain ⟨r, _, h⟩ := hmax
    rw [← h]; exact norm_nonneg _
  refine le_antisymm ?_ ?_
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    have hK : IsCompact (farSeg yL yR '' Icc 0 1) := isCompact_Icc.image (farSeg_continuous _ _)
    have hnear : ∃ δ > 0, ∀ r ∈ Icc (0 : ℝ) 1, ∀ z ∈ closure stripArea,
        ‖z - farSeg yL yR r‖ < δ → g z ≤ R + ε := by
      by_contra h
      push_neg at h
      have h' : ∀ m : ℕ, ∃ r ∈ Icc (0 : ℝ) 1, ∃ z ∈ closure stripArea,
          ‖z - farSeg yL yR r‖ < 1 / (m + 1) ∧ R + ε < g z := fun m => h _ Nat.one_div_pos_of_nat
      choose r hr z hz hd hgz using h'
      obtain ⟨r₀, hr₀, φ, hφ, hlim⟩ := isCompact_Icc.tendsto_subseq hr
      have hz₀ : Tendsto (z ∘ φ) atTop (𝓝[closure stripArea] (farSeg yL yR r₀)) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun k => hz _⟩
        have h0 : Tendsto (fun k => z (φ k) - farSeg yL yR (r (φ k))) atTop (𝓝 0) :=
          squeeze_zero_norm (fun k => (hd (φ k)).le)
            (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop)
        have h1 := h0.add ((farSeg_continuous yL yR).continuousAt.tendsto.comp hlim)
        rw [zero_add] at h1
        refine h1.congr fun k => ?_
        simp [Function.comp]
      have h2 := (hgc r₀ hr₀).tendsto.comp hz₀
      have h3 : R + ε ≤ g (farSeg yL yR r₀) :=
        ge_of_tendsto' h2 fun k => (hgz (φ k)).le
      have h4 : g (farSeg yL yR r₀) ≤ R := hle r₀ hr₀
      have h5 : (0 : ℝ) < ε := hε
      linarith
    obtain ⟨δ, hδ, hnear⟩ := hnear
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
    refine iInf_le_of_le m (iSup_le fun z => iSup_le fun r => ?_)
    split
    · rename_i h
      obtain ⟨h1, h2, h3, h4⟩ := h
      have hz : ((z.1 : ℝ) : ℂ) + ((z.2 : ℝ) : ℂ) * Complex.I ∈ closure stripArea := by
        have e : (((z.1 : ℝ) : ℂ) + ((z.2 : ℝ) : ℂ) * Complex.I).im = (z.2 : ℝ) := by simp
        rw [hcl, mem_setOf_eq, e]; exact ⟨h1, h2⟩
      have h5 := hnear r h3 _ hz (h4.trans hm)
      rw [← ofReal_norm_eq_enorm]
      refine (ENNReal.ofReal_le_ofReal h5).trans ?_
      rw [ENNReal.ofReal_add hR ε.coe_nonneg, ENNReal.ofReal_coe_nnreal]
    · exact zero_le
  · obtain ⟨r, hr, he⟩ := hmax
    refine le_iInf fun m => ?_
    have hm : (0 : ℝ) < 1 / (m + 1) := Nat.one_div_pos_of_nat
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    have h1 := Metric.continuousWithinAt_iff.1 (hgc r hr) ε hε
    obtain ⟨δ, hδ, h1⟩ := h1
    have hex : ∃ (a b q : ℚ), 0 ≤ (b : ℝ) ∧ (b : ℝ) ≤ π ∧ (q : ℝ) ∈ Icc (0 : ℝ) 1 ∧
        ‖((a : ℝ) : ℂ) + ((b : ℝ) : ℂ) * Complex.I - farSeg yL yR q‖ < 1 / (m + 1) ∧
        ‖((a : ℝ) : ℂ) + ((b : ℝ) : ℂ) * Complex.I - farSeg yL yR r‖ < δ := by
      set U : Set (ℝ × ℝ × ℝ) := {p | ‖((p.1 : ℝ) : ℂ) + ((p.2.1 : ℝ) : ℂ) * Complex.I
          - farSeg yL yR p.2.2‖ < 1 / (m + 1) ∧ ‖((p.1 : ℝ) : ℂ) + ((p.2.1 : ℝ) : ℂ) * Complex.I
          - farSeg yL yR r‖ < δ} ∩ (univ ×ˢ (Ioo 0 π ×ˢ Ioo 0 1)) with hU
      have hUo : IsOpen U := by
        refine IsOpen.inter (IsOpen.and ?_ ?_) (isOpen_univ.prod (isOpen_Ioo.prod isOpen_Ioo))
        · have hs := farSeg_continuous yL yR
          exact isOpen_lt (by fun_prop) continuous_const
        · exact isOpen_lt (by fun_prop) continuous_const
      have hUne : U.Nonempty := by
        have hF : Continuous fun t : ℝ =>
            (((farSeg yL yR r).re + t * ((farSeg yL yR (1/2)).re - (farSeg yL yR r).re)),
              (r + t * (1/2 - r)) * π, r + t * (1/2 - r)) := by
          have hs := farSeg_continuous yL yR
          fun_prop
        have hsegaff : ∀ t : ℝ, farSeg yL yR (r + t * (1/2 - r))
            = (((farSeg yL yR r).re + t * ((farSeg yL yR (1/2)).re - (farSeg yL yR r).re) : ℝ) : ℂ)
              + (((r + t * (1/2 - r)) * π : ℝ) : ℂ) * Complex.I := by
          intro t
          apply Complex.ext
          · simp [farSeg]; ring
          · rw [farSeg_im]; simp
        have h0 : ∀ᶠ t in 𝓝 (0 : ℝ),
            ‖farSeg yL yR (r + t * (1/2 - r)) - farSeg yL yR r‖ < min δ (1 / (m + 1)) := by
          have hcont : Continuous fun t : ℝ =>
              ‖farSeg yL yR (r + t * (1/2 - r)) - farSeg yL yR r‖ := by
            have hs := farSeg_continuous yL yR
            fun_prop
          refine hcont.continuousAt.eventually_lt_const ?_
          simp only [zero_mul, add_zero, sub_self, norm_zero]; exact lt_min hδ hm
        have h2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT one_pos
        obtain ⟨t, ht1, ht2⟩ := ((h0.filter_mono nhdsWithin_le_nhds).and h2).exists
        have hr' : r + t * (1/2 - r) ∈ Ioo (0 : ℝ) 1 := by
          have e : r + t * (1/2 - r) = (1 - t) * r + t * (1/2) := by ring
          rw [e]
          constructor
          · have := mul_nonneg (sub_nonneg.2 ht2.2.le) hr.1
            nlinarith [ht2.1]
          · have := mul_le_of_le_one_right (sub_nonneg.2 ht2.2.le) hr.2
            nlinarith [ht2.1]
        refine ⟨(((farSeg yL yR r).re + t * ((farSeg yL yR (1/2)).re - (farSeg yL yR r).re)),
          (r + t * (1/2 - r)) * π, r + t * (1/2 - r)), ⟨?_, ?_⟩, mem_univ _, ?_, hr'⟩
        · dsimp only
          rw [← hsegaff, sub_self, norm_zero]; exact hm
        · dsimp only
          rw [← hsegaff]; exact ht1.trans_le (min_le_left _ _)
        · exact ⟨mul_pos hr'.1 Real.pi_pos, mul_lt_of_lt_one_left Real.pi_pos hr'.2⟩
      have hd : DenseRange fun p : ℚ × ℚ × ℚ => ((p.1 : ℝ), (p.2.1 : ℝ), (p.2.2 : ℝ)) :=
        (Rat.denseRange_cast (𝕜 := ℝ)).prodMap
          ((Rat.denseRange_cast (𝕜 := ℝ)).prodMap (Rat.denseRange_cast (𝕜 := ℝ)))
      obtain ⟨p, hpU⟩ := hd.exists_mem_open hUo hUne
      obtain ⟨⟨h3, h4⟩, -, h5, h6⟩ := hpU
      exact ⟨p.1, p.2.1, p.2.2, h5.1.le, h5.2.le, ⟨h6.1.le, h6.2.le⟩, h3, h4⟩
    obtain ⟨a, b, q, h2, h3, h4, h5, h6⟩ := hex
    have hz : ((a : ℝ) : ℂ) + ((b : ℝ) : ℂ) * Complex.I ∈ closure stripArea := by
      have e : (((a : ℝ) : ℂ) + ((b : ℝ) : ℂ) * Complex.I).im = (b : ℝ) := by simp
      rw [hcl, mem_setOf_eq, e]; exact ⟨h2, h3⟩
    have h7 := h1 hz (by rwa [dist_eq_norm])
    rw [Real.dist_eq, abs_lt] at h7
    have h8 : R ≤ g (((a : ℝ) : ℂ) + ((b : ℝ) : ℂ) * Complex.I) + ε := by
      have : g (farSeg yL yR r) = R := he
      linarith [h7.1]
    have h9 : ENNReal.ofReal R ≤
        ‖value (B.strip (pt (((a : ℝ) : ℂ) + ((b : ℝ) : ℂ) * Complex.I)))‖ₑ + ε := by
      rw [← ofReal_norm_eq_enorm, ← ENNReal.ofReal_coe_nnreal (p := ε),
        ← ENNReal.ofReal_add (norm_nonneg _) ε.coe_nonneg]
      exact ENNReal.ofReal_le_ofReal h8
    refine h9.trans (add_le_add ?_ le_rfl)
    refine le_iSup_of_le (a, b) (le_iSup_of_le q ?_)
    rw [if_pos ⟨h2, h3, h4, h5⟩]

end IGBlueprint.N765
