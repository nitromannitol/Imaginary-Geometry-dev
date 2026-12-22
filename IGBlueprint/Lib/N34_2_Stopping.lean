import IGBlueprint.S34InwardData
import IGBlueprint.Lib.N34_2_TimeLimits
import IGBlueprint.Lib.N34_2_SelectedProjection
import IGBlueprint.Lib.N21_1DiskCoordRead
import IGBlueprint.Lib.N4_1Proj
import IGBlueprint.Lib.N24_2_StopProjection

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint.Lib.N21_1Pair (RadialCode encodeRadial decodeRadial measurable_encodeRadial
  decodeRadial_encode measurable_record_eval measurableSet_diskSurvives diskMapRead
  measurable_diskMapRead diskMapRead_past encodePast decodeRadial_encodePast)
namespace IGBlueprint.Lib.N34_2
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.RadSew

/-! ## The record with a coded path -/

/-- The word record of the coded path. It is jointly measurable. -/
def codedRecord (w : CircleWord) (x : DiskPair) (t : ℝ≥0) : RMk.Rec :=
  (decodeRadial (encodeRadial x.1)).record w t

theorem measurable_codedRecord (w : CircleWord) :
    Measurable fun z : DiskPair × ℝ≥0 => codedRecord w z.1 z.2 :=
  (measurable_record_eval w).comp
    ((measurable_encodeRadial.comp (measurable_fst.comp measurable_fst)).prodMk measurable_snd)

theorem codedRecord_eq (w : CircleWord) {x : DiskPair}
    (hc : Continuous x.1.W ∧ ∀ i, Continuous (x.1.V i)) (t : ℝ≥0) :
    codedRecord w x t = x.1.record w t := by
  unfold codedRecord
  rw [decodeRadial_encode hc]

/-- The code of the path stored in a record. -/
def recordPathCode (z : RMk.Rec) : RadialCode :=
  (InteractingSLE.Sec2.Assembly.enc z.2.1.1,
    (fun i => InteractingSLE.Sec2.Assembly.enc (z.2.1.2.1 i)), z.2.1.2.2)

theorem measurable_recordPathCode : Measurable recordPathCode :=
  (IGBlueprint.Lib.OneStrong.measurable_enc.comp measurable_snd.fst.fst).prodMk
    ((Measurable.of_eval fun i => IGBlueprint.Lib.OneStrong.measurable_enc.comp
      ((measurable_pi_apply i).comp measurable_snd.fst.snd.fst)).prodMk measurable_snd.fst.snd.snd)

/-- The record at time `s` computed from a later record. -/
def earlierRecord (w : CircleWord) (z : RMk.Rec) (s : ℝ≥0) : RMk.Rec :=
  (decodeRadial (recordPathCode z)).record w s

theorem measurable_earlierRecord (w : CircleWord) :
    Measurable fun z : RMk.Rec × ℝ≥0 => earlierRecord w z.1 z.2 :=
  (measurable_record_eval w).comp
    ((measurable_recordPathCode.comp measurable_fst).prodMk measurable_snd)

theorem earlierRecord_record (w : CircleWord) {r : Radial}
    (hc : Continuous r.W ∧ ∀ i, Continuous (r.V i)) {s t : ℝ≥0} (hst : s ≤ t) :
    earlierRecord w (r.record w t) s = r.record w s := by
  have e : recordPathCode (r.record w t) = encodePast r t := rfl
  unfold earlierRecord
  rw [e, decodeRadial_encodePast hc]
  have hmin : ∀ u : ℝ≥0, min t (min s u) = min s u :=
    fun u => min_eq_right ((min_le_left _ _).trans hst)
  refine Prod.ext rfl (Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) ?_)
  · funext u
    change r.W (min t (min s u)) = r.W (min s u)
    rw [hmin]
  · funext i u
    change r.V i (min t (min s u)) = r.V i (min s u)
    rw [hmin]
  · change (if (if r.life ≤ (t : ℝ≥0∞) then r.life else ⊤) ≤ (s : ℝ≥0∞) then
        (if r.life ≤ (t : ℝ≥0∞) then r.life else ⊤) else ⊤) =
      (if r.life ≤ (s : ℝ≥0∞) then r.life else ⊤)
    have hst' : (s : ℝ≥0∞) ≤ t := by exact_mod_cast hst
    by_cases h : r.life ≤ (t : ℝ≥0∞)
    · simp only [if_pos h]
    · have h' : ¬ r.life ≤ (s : ℝ≥0∞) := fun hs => h (hs.trans hst')
      simp only [if_neg h, if_neg h', top_le_iff, ENNReal.coe_ne_top, if_false]
  · change (⟨r.W (min t s), List.ofFn fun i : w.Idx => (r.V i.val (min t s), w.ρ i, w.turns i)⟩ :
        CircleWord) = ⟨r.W s, List.ofFn fun i : w.Idx => (r.V i.val s, w.ρ i, w.turns i)⟩
    rw [min_eq_right hst]

/-! ## The survival set of a compact, read from a record -/

/-- Records whose disk contains the closure of the countable set `Q`. -/
def survivingRecords (Q : Set ℂ) : Set RMk.Rec :=
  ⋃ m : ℕ, ⋂ z ∈ Q,
    {y | z ∈ radialDomain (N21_1Pair.decodeAngle (recordPathCode y).1) y.1 ∧
      ‖diskMapRead ((recordPathCode y).1, y.1, z)‖ ≤ 1 - 1 / ((m : ℝ) + 1)}

theorem measurableSet_survivingRecords {Q : Set ℂ} (hQ : Q.Countable) :
    MeasurableSet (survivingRecords Q) := by
  refine MeasurableSet.iUnion fun m => MeasurableSet.biInter hQ fun z _ => ?_
  have h : Measurable fun y : RMk.Rec =>
      (((recordPathCode y).1, y.1, z) : N21_1Pair.DiskFlowInput) :=
    measurable_recordPathCode.fst.prodMk (measurable_fst.prodMk measurable_const)
  exact (h measurableSet_diskSurvives).inter
    (measurableSet_le (measurable_diskMapRead.comp h).norm measurable_const)

theorem record_mem_survivingRecords (w : CircleWord) {r : Radial}
    (hc : Continuous r.W ∧ ∀ i, Continuous (r.V i)) (t : ℝ≥0) {K Q : Set ℂ}
    (hK : IsCompact K) (hQK : Q ⊆ K) (hKQ : K ⊆ closure Q) :
    r.record w t ∈ survivingRecords Q ↔ K ⊆ r.dom t := by
  have e : recordPathCode (r.record w t) = encodePast r t := rfl
  have e1 : (r.record w t).1 = t := rfl
  have hp := fun z => diskMapRead_past (r := r) hc (le_refl t) z
  have hW := contW hc.1 t
  unfold survivingRecords
  simp only [mem_iUnion, mem_iInter, mem_setOf_eq, e, e1]
  constructor
  · rintro ⟨m, hm⟩
    set ρ : ℝ := 1 - 1 / ((m : ℝ) + 1) with hρ
    have hρ1 : ρ < 1 := by
      have : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
      linarith
    have hsub : Metric.closedBall (0 : ℂ) ρ ⊆ D := Metric.closedBall_subset_ball hρ1
    have hC : IsCompact (radialInv r.W t '' Metric.closedBall 0 ρ) :=
      (isCompact_closedBall (0 : ℂ) ρ).image_of_continuousOn
        ((radialInv_differentiableOn hW).continuousOn.mono hsub)
    have hQC : Q ⊆ radialInv r.W t '' Metric.closedBall 0 ρ := by
      intro z hz
      obtain ⟨h1, h2⟩ := hm z hz
      have hd : z ∈ r.dom t := (hp z).1.1 h1
      rw [(hp z).2 hd] at h2
      exact ⟨radialMap r.W t z, mem_closedBall_zero_iff.2 h2, radialInv_radialMap hd⟩
    intro z hz
    obtain ⟨u, hu, rfl⟩ := closure_minimal hQC hC.isClosed (hKQ hz)
    exact (RadGen.bijOn_radialInv hW).mapsTo (hsub hu)
  · intro h
    have hb : ∃ m : ℕ, ∀ z ∈ K, ‖radialMap r.W t z‖ ≤ 1 - 1 / ((m : ℝ) + 1) := by
      rcases K.eq_empty_or_nonempty with h0 | h0
      · exact ⟨0, by simp [h0]⟩
      have hcont : ContinuousOn (fun z => ‖radialMap r.W t z‖) K :=
        ((RadGen.continuousOn_radialMap hW).mono h).norm
      obtain ⟨z₀, hz₀, hmax⟩ := hK.exists_isMaxOn h0 hcont
      have h1 : ‖radialMap r.W t z₀‖ < 1 := mem_ball_zero_iff.1 (radialMap_mem (h hz₀))
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.2 h1)
      refine ⟨m, fun z hz => ?_⟩
      have h2 : ‖radialMap r.W t z‖ ≤ ‖radialMap r.W t z₀‖ := hmax hz
      linarith
    obtain ⟨m, hm⟩ := hb
    refine ⟨m, fun z hz => ?_⟩
    have hd : z ∈ r.dom t := h (hQK hz)
    refine ⟨(hp z).1.2 hd, ?_⟩
    rw [(hp z).2 hd]
    exact hm z (hQK hz)

/-! ## Events known from a record -/

section Known
variable {Ω' : Type} [MeasurableSpace Ω'] {ν : Measure Ω'}

theorem known_compl {H : Type} [MeasurableSpace H] {F : Ω' → H} {A : Set Ω'}
    (h : Known ν (observed F) A) : Known ν (observed F) Aᶜ := by
  obtain ⟨_, ⟨S, hS, rfl⟩, h⟩ := h
  refine ⟨F ⁻¹' Sᶜ, ⟨Sᶜ, hS.compl, rfl⟩, ?_⟩
  filter_upwards [h] with x hx
  exact not_congr hx

theorem known_inter {H : Type} [MeasurableSpace H] {F : Ω' → H} {A A' : Set Ω'}
    (h : Known ν (observed F) A) (h' : Known ν (observed F) A') :
    Known ν (observed F) (A ∩ A') := by
  obtain ⟨_, ⟨S, hS, rfl⟩, h⟩ := h
  obtain ⟨_, ⟨S', hS', rfl⟩, h'⟩ := h'
  refine ⟨F ⁻¹' (S ∩ S'), ⟨S ∩ S', hS.inter hS', rfl⟩, ?_⟩
  filter_upwards [h, h'] with x hx hx'
  exact and_congr hx hx'

theorem known_iUnion {ι : Type*} [Countable ι] {H : Type} [MeasurableSpace H] {F : Ω' → H}
    {A : ι → Set Ω'} (h : ∀ i, Known ν (observed F) (A i)) :
    Known ν (observed F) (⋃ i, A i) := by
  have h' : ∀ i, ∃ S : Set H, MeasurableSet S ∧ ∀ᵐ x ∂ν, (x ∈ A i ↔ x ∈ F ⁻¹' S) := by
    intro i
    obtain ⟨_, ⟨S, hS, rfl⟩, hx⟩ := h i
    exact ⟨S, hS, hx⟩
  choose S hS h using h'
  refine ⟨F ⁻¹' (⋃ i, S i), ⟨⋃ i, S i, MeasurableSet.iUnion hS, rfl⟩, ?_⟩
  filter_upwards [ae_all_iff.2 h] with x hx
  simp only [preimage_iUnion, mem_iUnion]
  exact exists_congr hx

theorem readSigma_congr_ae {H : Type} [MeasurableSpace H] {F F' : Ω' → H} (h : F =ᵐ[ν] F') :
    readSigma ν F = readSigma ν F' := by
  have key : ∀ {F F' : Ω' → H}, F =ᵐ[ν] F' → ∀ A, Known ν (observed F) A →
      Known ν (observed F') A := by
    rintro F F' h A ⟨B, ⟨S, hS, rfl⟩, hB⟩
    refine ⟨F' ⁻¹' S, ⟨S, hS, rfl⟩, ?_⟩
    filter_upwards [h, hB] with x hx hBx
    rw [hBx, mem_preimage, mem_preimage, hx]
  unfold readSigma
  congr 1
  ext A
  exact and_congr_right fun _ => ⟨key h A, key h.symm A⟩

/-- A set of the read field of `F` is a set of the read field of `F'` on an event where
`F` is a measurable function of `F'`. -/
theorem inter_mem_readSigma {H H' : Type} [MeasurableSpace H] [MeasurableSpace H']
    {F : Ω' → H} {F' : Ω' → H'} {Φ : H' → H} (hΦ : Measurable Φ) {C : Set Ω'}
    (hCm : MeasurableSet C) (hC : Known ν (observed F') C)
    (h : ∀ᵐ x ∂ν, x ∈ C → F x = Φ (F' x)) {A : Set Ω'}
    (hA : MeasurableSet[readSigma ν F] A) :
    MeasurableSet[readSigma ν F'] (A ∩ C) := by
  have mem : ∀ E : Set Ω', MeasurableSet E → Known ν (observed F') E →
      MeasurableSet[readSigma ν F'] E := fun E h1 h2 =>
    MeasurableSpace.measurableSet_generateFrom ⟨h1, h2⟩
  have hCG := mem C hCm hC
  induction hA with
  | basic u hu =>
    obtain ⟨hum, B, ⟨S, hS, rfl⟩, hB⟩ := hu
    refine mem _ (hum.inter hCm) ?_
    obtain ⟨B', hB', hC'⟩ := hC
    refine ⟨F' ⁻¹' (Φ ⁻¹' S) ∩ B', MeasurableSet.inter ⟨Φ ⁻¹' S, hΦ hS, rfl⟩ hB', ?_⟩
    filter_upwards [hB, hC', h] with x h1 h2 h3
    constructor
    · rintro ⟨hu, hc⟩
      refine ⟨?_, h2.1 hc⟩
      change Φ (F' x) ∈ S
      rw [← h3 hc]
      exact h1.1 hu
    · rintro ⟨hs, hb⟩
      have hc := h2.2 hb
      refine ⟨h1.2 ?_, hc⟩
      change F x ∈ S
      rw [h3 hc]
      exact hs
  | empty =>
    rw [empty_inter]
    exact @MeasurableSet.empty _ (readSigma ν F')
  | compl t _ ih =>
    have e : tᶜ ∩ C = C \ (t ∩ C) := by
      ext x
      simp only [mem_inter_iff, mem_compl_iff, mem_diff, not_and]
      tauto
    rw [e]
    exact hCG.diff ih
  | iUnion f _ ih =>
    rw [iUnion_inter]
    exact MeasurableSet.iUnion ih

end Known

/-! ## Grid times -/

/-- The grid time of index `m` with mesh `1/(n+1)`. -/
def gridTime (n m : ℕ) : ℝ≥0 := (m : ℝ≥0) / ((n : ℝ≥0) + 1)

/-- The index of the grid time just below `s`. -/
def gridFloor (n : ℕ) (s : ℝ≥0) : ℕ := ⌊s * ((n : ℝ≥0) + 1)⌋₊

theorem measurable_gridFloor (n : ℕ) : Measurable (gridFloor n) :=
  Nat.measurable_floor.comp (measurable_id.mul_const _)

theorem gridFloor_le (n : ℕ) (s : ℝ≥0) : gridTime n (gridFloor n s) ≤ s := by
  unfold gridTime gridFloor
  exact div_le_of_le_mul₀ bot_le bot_le (Nat.floor_le bot_le)

theorem lt_gridFloor_succ (n : ℕ) (s : ℝ≥0) : s < gridTime n (gridFloor n s + 1) := by
  unfold gridTime gridFloor
  rw [lt_div_iff₀ (by positivity)]
  push_cast
  exact Nat.lt_floor_add_one _

theorem gridFloor_succ_le (n : ℕ) (s : ℝ≥0) :
    gridTime n (gridFloor n s + 1) ≤ s + 1 / ((n : ℝ≥0) + 1) := by
  have e : gridTime n (gridFloor n s + 1) = gridTime n (gridFloor n s) + 1 / ((n : ℝ≥0) + 1) := by
    unfold gridTime
    push_cast
    rw [add_div]
  rw [e]
  exact add_le_add (gridFloor_le n s) le_rfl

theorem le_gridFloor_add (n : ℕ) (s : ℝ≥0) :
    s ≤ gridTime n (gridFloor n s) + 1 / ((n : ℝ≥0) + 1) := by
  have e : gridTime n (gridFloor n s + 1) = gridTime n (gridFloor n s) + 1 / ((n : ℝ≥0) + 1) := by
    unfold gridTime
    push_cast
    rw [add_div]
  exact e ▸ (lt_gridFloor_succ n s).le

theorem tendsto_gridAbove (s : ℝ≥0) :
    Tendsto (fun n => gridTime n (gridFloor n s + 1)) atTop (𝓝 s) := by
  have h : Tendsto (fun n : ℕ => s + 1 / ((n : ℝ≥0) + 1)) atTop (𝓝 (s + 0)) :=
    tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
  rw [add_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun n => (lt_gridFloor_succ n s).le) (fun n => gridFloor_succ_le n s)

theorem tendsto_gridBelow (s : ℝ≥0) :
    Tendsto (fun n => gridTime n (gridFloor n s)) atTop (𝓝 s) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun n : ℕ => s - 1 / ((n : ℝ≥0) + 1))
    ?_ tendsto_const_nhds (fun n => tsub_le_iff_right.2 (le_gridFloor_add n s))
    (fun n => gridFloor_le n s)
  have h : Tendsto (fun n : ℕ => s - 1 / ((n : ℝ≥0) + 1)) atTop (𝓝 (s - 0)) :=
    tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat
  rwa [tsub_zero] at h

/-- Sum an identity of integrals over a countable partition. -/
theorem integral_eq_of_partition {Ω' : Type*} [MeasurableSpace Ω'] {ν : Measure Ω'}
    {f g : Ω' → ℂ} (hf : Integrable f ν) (hg : Integrable g ν) {A : Set Ω'} (D : ℕ → Set Ω')
    (hD : ∀ m, MeasurableSet (D m)) (hd : Pairwise (Function.onFun Disjoint D))
    (hA : A = ⋃ m, D m) (h : ∀ m, ∫ x in D m, f x ∂ν = ∫ x in D m, g x ∂ν) :
    ∫ x in A, f x ∂ν = ∫ x in A, g x ∂ν := by
  rw [hA, integral_iUnion hD hd hf.integrableOn, integral_iUnion hD hd hg.integrableOn]
  exact tsum_congr h

/-- A countable selection of measurable functions is measurable. -/
theorem measurable_select {Ω' : Type*} [MeasurableSpace Ω'] {N : Ω' → ℕ} (hN : Measurable N)
    (f : ℕ → Ω' → ℂ) (hf : ∀ m, Measurable (f m)) : Measurable fun x => f (N x) x := by
  have h : Measurable fun z : ℕ × Ω' => f z.1 z.2 := measurable_from_prod_countable_right hf
  exact h.comp (hN.prodMk measurable_id)

/-! ## Stopping -/

/-- The read field of the coded record at a fixed time. -/
abbrev recordField (M : Measure DiskPair) (w : CircleWord) (t : ℝ≥0) : MeasurableSpace DiskPair :=
  readSigma M (fun x => codedRecord w x t)

set_option maxHeartbeats 1000000 in
/-- Card 19: the conditional transforms at dyadic times hold at every record stop. -/
theorem Stopping {p : Seed} (w : CircleWord) (M : Measure DiskPair) [IsProbabilityMeasure M]
    (hcont : ∀ᵐ x ∂M, Continuous x.1.W ∧ ∀ i, Continuous (x.1.V i))
    (ht : ∀ m n : ℕ, let t := (m:ℝ≥0)/(n+1)
      ProjectionTest M (readSigma M (fun x : DiskPair => x.1.record w t)) (fun x : DiskPair => x.2)
        0 (fun x : DiskPair => x.1.dom t) ∧
      ∀ φ : DiskTest, ∀ᵐ x ∂M, tsupport φ ⊆ x.1.dom t →
        condExp (readSigma M (fun x : DiskPair => x.1.record w t)) M (fun y => cis (y.2 φ)) x =
          charGaussian (against (x.1.survivorMean w p.q p.b (p.C+p.P) t) φ)
            (greenCov (x.1.dom t) φ φ))
    (τ : Radial → ℝ≥0) (hτ : RecordStop (M.map Prod.fst) Radial.past τ) :
    ProjectionTest M (readSigma M (fun x : DiskPair => x.1.record w (τ x.1)))
        (fun x : DiskPair => x.2) 0 (fun x : DiskPair => x.1.dom (τ x.1)) ∧
      ∀ φ : DiskTest, ∀ᵐ x ∂M, tsupport φ ⊆ x.1.dom (τ x.1) →
        condExp (readSigma M (fun x : DiskPair => x.1.record w (τ x.1))) M
            (fun y => cis (y.2 φ)) x =
          charGaussian (against (x.1.survivorMean w p.q p.b (p.C+p.P) (τ x.1)) φ)
            (greenCov (x.1.dom (τ x.1)) φ φ) := by
  -- measurable version of the stopping time
  set T : DiskPair → ℝ≥0 := fun x => hτ.1.mk τ x.1 with hTdef
  have hTm : Measurable T := hτ.1.measurable_mk.comp measurable_fst
  have hTτ : ∀ᵐ x ∂M, T x = τ x.1 := by
    filter_upwards [ae_of_ae_map (μ := M) measurable_fst.aemeasurable hτ.1.ae_eq_mk] with x hx
    exact hx.symm
  set H : DiskPair → RMk.Rec := fun x => codedRecord w x (T x) with hHdef
  have hHm : Measurable H := (measurable_codedRecord w).comp (measurable_id.prodMk hTm)
  have hcm : ∀ t, Measurable fun x => codedRecord w x t := fun t =>
    (measurable_codedRecord w).comp (measurable_id.prodMk measurable_const)
  have hGτ : readSigma M (fun x : DiskPair => x.1.record w (τ x.1)) = readSigma M H := by
    refine readSigma_congr_ae ?_
    filter_upwards [hcont, hTτ] with x hx hx'
    change x.1.record w (τ x.1) = codedRecord w x (T x)
    rw [codedRecord_eq w hx, hx']
  have hGt : ∀ t, readSigma M (fun x : DiskPair => x.1.record w t)
      = readSigma M (fun x => codedRecord w x t) := by
    intro t
    refine readSigma_congr_ae ?_
    filter_upwards [hcont] with x hx
    exact (codedRecord_eq w hx t).symm
  have hGle : readSigma M H ≤ (inferInstance : MeasurableSpace DiskPair) := readSigma_le M H
  have hGtle : ∀ t, recordField M w t ≤ (inferInstance : MeasurableSpace DiskPair) := fun t =>
    readSigma_le M _
  -- the events of the stopping time seen by the fixed records
  have hpast : ∀ q : ℝ≥0, ∃ S, MeasurableSet S ∧
      ∀ᵐ x ∂M, (T x ≤ q ↔ x.1.past q ∈ S) := by
    intro q
    obtain ⟨B, ⟨S, hSm, rfl⟩, hB⟩ := hτ.2 q
    refine ⟨S, hSm, ?_⟩
    filter_upwards [ae_of_ae_map (μ := M) measurable_fst.aemeasurable hB, hTτ] with x hx hx'
    rw [hx']
    exact hx
  choose Sp hSpm hSp using hpast
  have hsp : ∀ᵐ x ∂M, ∀ q : ℚ, (T x ≤ Real.toNNReal q ↔ x.1.past (Real.toNNReal q)
      ∈ Sp (Real.toNNReal q)) := ae_all_iff.2 fun q => hSp _
  have hle : ∀ (q : ℚ) (t : ℝ≥0), Real.toNNReal q ≤ t →
      Known M (observed (fun x => codedRecord w x t)) {x | T x ≤ Real.toNNReal q} := by
    intro q t hq
    have hm : Measurable fun z : RMk.Rec => (earlierRecord w z (Real.toNNReal q)).2.1 :=
      ((measurable_earlierRecord w).comp (measurable_id.prodMk measurable_const)).snd.fst
    refine ⟨(fun x => codedRecord w x t) ⁻¹'
      ((fun z => (earlierRecord w z (Real.toNNReal q)).2.1) ⁻¹' Sp (Real.toNNReal q)),
      ⟨_, hm (hSpm _), rfl⟩, ?_⟩
    filter_upwards [hsp, hcont] with x hx hc
    have e : (earlierRecord w (codedRecord w x t) (Real.toNNReal q)).2.1
        = x.1.past (Real.toNNReal q) := by
      rw [codedRecord_eq w hc, earlierRecord_record w hc hq]
      rfl
    change T x ≤ Real.toNNReal q ↔
      (earlierRecord w (codedRecord w x t) (Real.toNNReal q)).2.1 ∈ Sp (Real.toNNReal q)
    rw [e]
    exact hx q
  have hlt : ∀ (s t : ℝ≥0), s ≤ t →
      Known M (observed (fun x => codedRecord w x t)) {x | T x < s} := by
    intro s t hst
    have e : {x | T x < s} = ⋃ q : ℚ, ⋃ _ : Real.toNNReal q < s, {x | T x ≤ Real.toNNReal q} := by
      ext x
      simp only [mem_setOf_eq, mem_iUnion, exists_prop]
      constructor
      · intro h
        obtain ⟨q, -, h1, h2⟩ := (NNReal.lt_iff_exists_rat_btwn _ _).1 h
        exact ⟨q, h2, h1.le⟩
      · rintro ⟨q, h1, h2⟩
        exact h2.trans_lt h1
    rw [e]
    refine known_iUnion fun q => ?_
    by_cases hq : Real.toNNReal q < s
    · simp only [hq, iUnion_true]
      exact hle q t (hq.le.trans hst)
    · simp only [hq, iUnion_false]
      exact ⟨∅, @MeasurableSet.empty _ (observed (fun x => codedRecord w x t)),
        ae_of_all _ fun _ => Iff.rfl⟩
  -- the time read from a later record
  set σ : RMk.Rec → ℝ≥0 := fun z => (⨅ q : ℚ,
    if Real.toNNReal q ≤ z.1 ∧ (earlierRecord w z (Real.toNNReal q)).2.1 ∈ Sp (Real.toNNReal q)
    then (Real.toNNReal q : ℝ≥0∞) else (z.1 : ℝ≥0∞)).toNNReal with hσdef
  have hσm : Measurable σ := by
    refine ENNReal.measurable_toNNReal.comp (Measurable.iInf fun q => ?_)
    have h1 : Measurable fun z : RMk.Rec => (earlierRecord w z (Real.toNNReal q)).2.1 :=
      ((measurable_earlierRecord w).comp (measurable_id.prodMk measurable_const)).snd.fst
    refine Measurable.ite (MeasurableSet.inter ?_ (h1 (hSpm _))) measurable_const
      measurable_fst.coe_nnreal_ennreal
    exact measurableSet_le (by fun_prop) (by fun_prop)
  have hσ : ∀ᵐ x ∂M, ∀ t : ℝ≥0, T x < t → σ (codedRecord w x t) = T x := by
    filter_upwards [hsp, hcont] with x hx hc t htx
    have e1 : (codedRecord w x t).1 = t := rfl
    have key : ∀ q : ℚ, Real.toNNReal q ≤ t →
        ((earlierRecord w (codedRecord w x t) (Real.toNNReal q)).2.1 ∈ Sp (Real.toNNReal q)
          ↔ T x ≤ Real.toNNReal q) := by
      intro q hq
      rw [codedRecord_eq w hc, earlierRecord_record w hc hq]
      exact (hx q).symm
    have hinf : (⨅ q : ℚ, if Real.toNNReal q ≤ t ∧
          (earlierRecord w (codedRecord w x t) (Real.toNNReal q)).2.1 ∈ Sp (Real.toNNReal q)
        then (Real.toNNReal q : ℝ≥0∞) else (t : ℝ≥0∞)) = (T x : ℝ≥0∞) := by
      refine le_antisymm ?_ (le_iInf fun q => ?_)
      · by_contra hcon
        rw [not_le] at hcon
        have h2 := lt_min hcon (ENNReal.coe_lt_coe.2 htx)
        obtain ⟨q, -, h3, h4⟩ := ENNReal.lt_iff_exists_rat_btwn.1 h2
        have hq : Real.toNNReal q ≤ t :=
          (ENNReal.coe_lt_coe.1 (h4.trans_le (min_le_right _ _))).le
        have hT : T x ≤ Real.toNNReal q := (ENNReal.coe_lt_coe.1 h3).le
        have h5 := (h4.trans_le (min_le_left _ _)).trans_le (iInf_le _ q)
        rw [if_pos ⟨hq, (key q hq).2 hT⟩] at h5
        exact lt_irrefl _ h5
      · split_ifs with h
        · exact ENNReal.coe_le_coe.2 ((key q h.1).1 h.2)
        · exact ENNReal.coe_le_coe.2 htx.le
    change ENNReal.toNNReal _ = _
    simp only [e1]
    rw [hinf, ENNReal.toNNReal_coe]
  -- cells of the grid time above the stop
  set N : ℕ → DiskPair → ℕ := fun n x => gridFloor n (T x) + 1 with hNdef
  have hNm : ∀ n, Measurable (N n) := fun n =>
    ((measurable_gridFloor n).comp hTm).add_const 1
  set C : ℕ → ℕ → Set DiskPair := fun n m => {x | N n x = m} with hCdef
  have hCm : ∀ n m, MeasurableSet (C n m) := fun n m => hNm n (measurableSet_singleton m)
  have hCd : ∀ n, Pairwise (Function.onFun Disjoint (C n)) := by
    intro n i j hij
    exact Set.disjoint_left.2 fun x hi hj => hij (hi.symm.trans hj)
  have hClt : ∀ n m x, x ∈ C n m → T x < gridTime n m := by
    intro n m x hx
    rw [← (show N n x = m from hx)]
    exact lt_gridFloor_succ n (T x)
  have hCK : ∀ n m, Known M (observed (fun x => codedRecord w x (gridTime n m))) (C n m) := by
    intro n m
    cases m with
    | zero =>
      have e : C n 0 = ∅ := by
        ext x
        simp [hCdef, hNdef]
      rw [e]
      exact ⟨∅, @MeasurableSet.empty _ (observed (fun x => codedRecord w x (gridTime n 0))),
        ae_of_all _ fun _ => Iff.rfl⟩
    | succ k =>
      have e : C n (k+1) = {x | T x < gridTime n (k+1)} ∩ {x | T x < gridTime n k}ᶜ := by
        ext x
        have hn : (0:ℝ≥0) < (n:ℝ≥0) + 1 := by positivity
        have h1 : gridFloor n (T x) = k ↔
            (T x < gridTime n (k+1) ∧ ¬ T x < gridTime n k) := by
          unfold gridFloor gridTime
          rw [Nat.floor_eq_iff bot_le, lt_div_iff₀ hn, lt_div_iff₀ hn, not_lt, and_comm]
          push_cast
          rfl
        change gridFloor n (T x) + 1 = k + 1 ↔ _
        rw [add_left_inj]
        exact h1
      rw [e]
      have hmono : gridTime n k ≤ gridTime n (k+1) := by
        unfold gridTime
        gcongr
        exact Nat.le_succ k
      exact known_inter (hlt _ _ le_rfl) (known_compl (hlt _ _ hmono))
  have htrace : ∀ n m (A : Set DiskPair), MeasurableSet[(readSigma M H)] A →
      MeasurableSet[(recordField M w (gridTime n m))] (A ∩ C n m) := by
    intro n m A hA
    have hΦ : Measurable fun z => earlierRecord w z (σ z) :=
      (measurable_earlierRecord w).comp (measurable_id.prodMk hσm)
    refine inter_mem_readSigma hΦ (hCm n m) (hCK n m) ?_ hA
    filter_upwards [hσ, hcont] with x hx hc hmem
    have h := hClt n m x hmem
    change codedRecord w x (T x) = earlierRecord w (codedRecord w x (gridTime n m))
      (σ (codedRecord w x (gridTime n m)))
    rw [hx _ h, codedRecord_eq w hc, codedRecord_eq w hc, earlierRecord_record w hc h.le]
  -- survival of a compact
  have hsurv : ∀ K : Set ℂ, IsCompact K → ∃ E : Set RMk.Rec, MeasurableSet E ∧
      ∀ᵐ x ∂M, ∀ t, codedRecord w x t ∈ E ↔ K ⊆ x.1.dom t := by
    intro K hK
    obtain ⟨Q, hQK, hQc, hKQ⟩ :=
      (TopologicalSpace.IsSeparable.of_separableSpace K).exists_countable_dense_subset
    refine ⟨survivingRecords Q, measurableSet_survivingRecords hQc, ?_⟩
    filter_upwards [hcont] with x hx t
    rw [codedRecord_eq w hx]
    exact record_mem_survivingRecords w hx t hK hQK hKQ
  have hsurvG : ∀ E : Set RMk.Rec, MeasurableSet E →
      MeasurableSet[(readSigma M H)] (H ⁻¹' E) := by
    intro E hE
    exact MeasurableSpace.measurableSet_generateFrom
      ⟨hHm hE, H ⁻¹' E, ⟨E, hE, rfl⟩, ae_of_all _ fun _ => Iff.rfl⟩
  have hsurvt : ∀ t, ∀ E : Set RMk.Rec, MeasurableSet E →
      MeasurableSet[(recordField M w t)] ((fun x => codedRecord w x t) ⁻¹' E) := by
    intro t E hE
    exact MeasurableSpace.measurableSet_generateFrom
      ⟨hcm t hE, (fun x => codedRecord w x t) ⁻¹' E, ⟨E, hE, rfl⟩, ae_of_all _ fun _ => Iff.rfl⟩
  -- passage to the limit in the cells
  have hlimit : ∀ (K : Set ℂ), IsCompact K → ∀ E : Set RMk.Rec, MeasurableSet E →
      (∀ᵐ x ∂M, ∀ t, codedRecord w x t ∈ E ↔ K ⊆ x.1.dom t) →
      ∀ᵐ x ∂M, (∀ n, codedRecord w x (gridTime n (N n x)) ∈ E → H x ∈ E) ∧
        (H x ∈ E → ∀ᶠ n in atTop, codedRecord w x (gridTime n (N n x)) ∈ E) := by
    intro K hK E _ hE
    filter_upwards [hE, hcont] with x hx hc
    have hH : H x ∈ E ↔ K ⊆ x.1.dom (T x) := hx (T x)
    refine ⟨fun n h => ?_, fun h => ?_⟩
    · exact hH.2 (((hx _).1 h).trans
        (N21_1Pair.radial_dom_subset_before (lt_gridFloor_succ n (T x)).le))
    · obtain ⟨T', hT', hsub⟩ := radial_persist hc.1 hK (hH.1 h)
      filter_upwards [(tendsto_gridAbove (T x)).eventually (eventually_le_nhds hT')] with n hn
      exact (hx _).2 (hsub.trans (N21_1Pair.radial_dom_subset_before hn))
  -- the dyadic sets
  have hcells : ∀ n (E : Set RMk.Rec), MeasurableSet E →
      MeasurableSet {x | codedRecord w x (gridTime n (N n x)) ∈ E} := by
    intro n E hE
    have h : Measurable fun x => gridTime n (N n x) :=
      (measurable_from_nat (f := gridTime n)).comp (hNm n)
    exact ((measurable_codedRecord w).comp (measurable_id.prodMk h)) hE
  have hpart : ∀ n (B : Set DiskPair) (E : Set RMk.Rec),
      B ∩ {x | codedRecord w x (gridTime n (N n x)) ∈ E}
        = ⋃ m, (B ∩ C n m) ∩ (fun x => codedRecord w x (gridTime n m)) ⁻¹' E := by
    intro n B E
    ext x
    simp only [mem_inter_iff, mem_setOf_eq, mem_iUnion, mem_preimage]
    constructor
    · rintro ⟨hB, hE⟩
      exact ⟨N n x, ⟨hB, rfl⟩, hE⟩
    · rintro ⟨m, ⟨hB, hm⟩, hE⟩
      have hm' : N n x = m := hm
      exact ⟨hB, hm' ▸ hE⟩
  have hpartd : ∀ n (B : Set DiskPair) (E : Set RMk.Rec),
      Pairwise (Function.onFun Disjoint
        fun m => (B ∩ C n m) ∩ (fun x => codedRecord w x (gridTime n m)) ⁻¹' E) := by
    intro n B E i j hij
    exact (hCd n hij).mono (inter_subset_left.trans inter_subset_right)
      (inter_subset_left.trans inter_subset_right)
  rw [hGτ]
  refine ⟨?_, fun φ => ?_⟩
  · -- the projection test
    intro n v hv u
    set K : Set ℂ := ⋃ i, tsupport (v i) with hKdef
    have hK : IsCompact K := isCompact_iUnion fun i => (v i).hasCompactSupport
    obtain ⟨E, hEm, hE⟩ := hsurv K hK
    set R : DiskPair → DiskField := fun x => remainder v 0 x.2 with hRdef
    have hRm : Measurable R := (N4_1.measurable_remainder v 0).comp measurable_snd
    set Y : DiskPair → ℂ := fun x => cis (∑ i, u i * coefficients v 0 x.2 i) with hYdef
    have hYm : Measurable Y := by
      have h : Measurable fun x : DiskPair => ∑ i, u i * coefficients v 0 x.2 i := by
        refine Finset.measurable_sum _ fun i _ => Measurable.const_mul ?_ _
        exact (measurable_pi_apply i).comp ((N4_1.measurable_coefficients v 0).comp measurable_snd)
      exact (Complex.continuous_exp.measurable.comp
        ((Complex.measurable_ofReal.comp h).mul_const Complex.I))
    have hYi : Integrable Y M := Integrable.of_bound hYm.aestronglyMeasurable 1
      (ae_of_all _ fun x => by
        simp only [hYdef, cis, Complex.norm_exp_ofReal_mul_I, le_refl])
    set c : ℂ := charGaussian 0 (∑ i, (u i)^2) with hcdef
    have hci : Integrable (fun _ : DiskPair => c) M := integrable_const c
    have key := N24_2.condExp_of_rectangles (J := M) (G := readSigma M H) hGle hRm hYi
      (hsurvG E hEm) c (fun B hB Tt hTt => by
        have hB0 : MeasurableSet B := hGle B hB
        have hR0 : MeasurableSet (R ⁻¹' Tt) := hRm hTt
        have hmain : ∀ n', (∫ x in (B ∩ R ⁻¹' Tt) ∩
              {x | codedRecord w x (gridTime n' (N n' x)) ∈ E}, Y x ∂M)
            = ∫ _ in (B ∩ R ⁻¹' Tt) ∩ {x | codedRecord w x (gridTime n' (N n' x)) ∈ E}, c ∂M := by
          intro n'
          have e : (B ∩ R ⁻¹' Tt) ∩ {x | codedRecord w x (gridTime n' (N n' x)) ∈ E}
              = ⋃ m, ((B ∩ C n' m) ∩ (fun x => codedRecord w x (gridTime n' m)) ⁻¹' E)
                  ∩ R ⁻¹' Tt := by
            rw [inter_right_comm, hpart n' B E, iUnion_inter]
          refine integral_eq_of_partition hYi hci
            (fun m => ((B ∩ C n' m) ∩ (fun x => codedRecord w x (gridTime n' m)) ⁻¹' E)
              ∩ R ⁻¹' Tt)
            (fun m => ((hB0.inter (hCm n' m)).inter (hcm _ hEm)).inter hR0)
            (fun i j hij => ((hpartd n' B E) hij).mono inter_subset_left inter_subset_left)
            e (fun m => ?_)
          set t := gridTime n' m with htdef
          have hJle : (recordField M w t ⊔ MeasurableSpace.comap R inferInstance) ≤ (inferInstance : MeasurableSpace DiskPair) :=
            sup_le (hGtle t) hRm.comap_le
          have hA : MeasurableSet[(recordField M w t ⊔ MeasurableSpace.comap R inferInstance)]
              (((B ∩ C n' m) ∩ (fun x => codedRecord w x t) ⁻¹' E) ∩ R ⁻¹' Tt) := by
            refine MeasurableSet.inter (le_sup_left (a := (recordField M w t)) _
              ((htrace n' m B hB).inter (hsurvt t E hEm))) ?_
            exact le_sup_right (a := (recordField M w t)) _ ⟨Tt, hTt, rfl⟩
          have hP := (ht m n').1 n v hv u
          have hP' : ∀ᵐ x ∂M, (∀ i, tsupport (v i) ⊆ x.1.dom t) →
              condExp (recordField M w t ⊔ MeasurableSpace.comap R inferInstance) M Y x = c := by
            have e2 : readSigma M (fun x : DiskPair => x.1.record w t) = (recordField M w t) := hGt t
            have hP2 : ∀ᵐ x ∂M, (∀ i, tsupport (v i) ⊆ x.1.dom t) →
                condExp (readSigma M (fun x : DiskPair => x.1.record w t)
                  ⊔ MeasurableSpace.comap R inferInstance) M Y x = c := hP
            rwa [e2] at hP2
          rw [← setIntegral_condExp hJle hYi hA]
          refine setIntegral_congr_ae (hJle _ hA) ?_
          filter_upwards [hP', hE] with x h1 h2 hx
          refine h1 fun i => ?_
          exact (subset_iUnion (fun i => tsupport (v i)) i).trans ((h2 t).1 hx.1.2)
        have hSm : MeasurableSet (H ⁻¹' E) := hHm hEm
        have hlim : ∀ (F : DiskPair → ℂ), Integrable F M →
            Tendsto (fun n' => ∫ x in (B ∩ R ⁻¹' Tt) ∩
              {x | codedRecord w x (gridTime n' (N n' x)) ∈ E}, F x ∂M) atTop
              (𝓝 (∫ x in (B ∩ R ⁻¹' Tt) ∩ H ⁻¹' E, F x ∂M)) := by
          intro F hF
          have hm : ∀ n', MeasurableSet ((B ∩ R ⁻¹' Tt) ∩
              {x | codedRecord w x (gridTime n' (N n' x)) ∈ E}) := fun n' =>
            (hB0.inter hR0).inter (hcells n' E hEm)
          simp only [← integral_indicator (hm _), ← integral_indicator ((hB0.inter hR0).inter hSm)]
          refine tendsto_integral_of_dominated_convergence (fun x => ‖F x‖)
            (fun n' => hF.aestronglyMeasurable.indicator (hm n')) hF.norm
            (fun n' => ae_of_all _ fun x => norm_indicator_le_norm_self F x) ?_
          filter_upwards [hlimit K hK E hEm hE] with x hx
          refine tendsto_const_nhds.congr' ?_
          by_cases h : H x ∈ E
          · filter_upwards [hx.2 h] with n' hn'
            simp only [indicator_apply, mem_inter_iff, mem_setOf_eq, mem_preimage, hn', h]
          · filter_upwards with n'
            have hn' : ¬ codedRecord w x (gridTime n' (N n' x)) ∈ E := fun hc => h (hx.1 n' hc)
            simp only [indicator_apply, mem_inter_iff, mem_setOf_eq, mem_preimage, hn', h]
        have hfin : (∫ x in (B ∩ R ⁻¹' Tt) ∩ H ⁻¹' E, Y x ∂M)
            = ∫ _ in (B ∩ R ⁻¹' Tt) ∩ H ⁻¹' E, c ∂M :=
          tendsto_nhds_unique (hlim Y hYi) (by simpa only [hmain] using hlim _ hci)
        rw [show (B ∩ H ⁻¹' E) ∩ R ⁻¹' Tt = (B ∩ R ⁻¹' Tt) ∩ H ⁻¹' E from
          inter_right_comm _ _ _, hfin, setIntegral_const, Complex.real_smul, mul_comm])
    change ∀ᵐ x ∂M, (∀ i, tsupport (v i) ⊆ x.1.dom (τ x.1)) →
      condExp ((readSigma M H) ⊔ MeasurableSpace.comap R inferInstance) M Y x = c
    filter_upwards [key, hE, hTτ] with x h1 h2 h3 hsub
    refine h1 ((h2 (T x)).2 ?_)
    rw [h3]
    exact iUnion_subset hsub
  · -- the transform
    set K : Set ℂ := tsupport φ with hKdef
    have hK : IsCompact K := φ.hasCompactSupport
    obtain ⟨E, hEm, hE⟩ := hsurv K hK
    set Y : DiskPair → ℂ := fun x => cis (x.2 φ) with hYdef
    have hYm : Measurable Y := by
      have h : Measurable fun x : DiskPair => x.2 φ :=
        (LQGMetric.measurable_distOn_apply φ).comp measurable_snd
      exact (Complex.continuous_exp.measurable.comp
        ((Complex.measurable_ofReal.comp h).mul_const Complex.I))
    have hYb : ∀ x, ‖Y x‖ ≤ 1 := fun x => by
      simp only [hYdef, cis, Complex.norm_exp_ofReal_mul_I, le_refl]
    have hYi : Integrable Y M :=
      Integrable.of_bound hYm.aestronglyMeasurable 1 (ae_of_all _ hYb)
    set g : ℝ≥0 → DiskPair → ℂ := fun t x =>
      charGaussian (against (x.1.survivorMean w p.q p.b (p.C+p.P) t) φ)
        (greenCov (x.1.dom t) φ φ) with hgdef
    have hfix : ∀ n m : ℕ, ∀ᵐ x ∂M, codedRecord w x (gridTime n m) ∈ E →
        condExp ((recordField M w (gridTime n m))) M Y x = g (gridTime n m) x := by
      intro n m
      have h := (ht m n).2 φ
      have e2 : readSigma M (fun x : DiskPair => x.1.record w (gridTime n m))
          = (recordField M w (gridTime n m)) := hGt _
      have h' : ∀ᵐ x ∂M, tsupport φ ⊆ x.1.dom (gridTime n m) →
          condExp (readSigma M (fun x : DiskPair => x.1.record w (gridTime n m))) M Y x
            = g (gridTime n m) x := h
      rw [e2] at h'
      filter_upwards [h', hE] with x h1 h2 hx
      exact h1 ((h2 _).1 hx)
    -- the targets at the grid times above the stop
    set h : ℕ → DiskPair → ℂ := fun n x => condExp ((recordField M w (gridTime n (N n x)))) M Y x with hhdef
    have hhm : ∀ n, Measurable (h n) := by
      intro n
      have h1 : ∀ m, Measurable (condExp ((recordField M w (gridTime n m))) M Y) := fun m =>
        (stronglyMeasurable_condExp.mono (hGtle _)).measurable
      exact measurable_select (hNm n) (fun m => condExp (recordField M w (gridTime n m)) M Y) h1
    have hhb : ∀ᵐ x ∂M, ∀ n, ‖h n x‖ ≤ 1 := by
      have h1 : ∀ n m, ∀ᵐ x ∂M, ‖condExp ((recordField M w (gridTime n m))) M Y x‖ ≤ 1 := fun n m =>
        ae_bdd_norm_condExp_of_ae_bdd_norm (ae_of_all _ hYb)
      filter_upwards [ae_all_iff.2 fun n => ae_all_iff.2 (h1 n)] with x hx n
      exact hx n _
    have hhi : ∀ n, Integrable (h n) M := fun n =>
      Integrable.of_bound (hhm n).aestronglyMeasurable 1 (hhb.mono fun x hx => hx n)
    have hfix' : ∀ᵐ x ∂M, ∀ n, codedRecord w x (gridTime n (N n x)) ∈ E →
        h n x = g (gridTime n (N n x)) x := by
      filter_upwards [ae_all_iff.2 fun n => ae_all_iff.2 (hfix n)] with x hx n
      exact hx n _
    have hSm : MeasurableSet (H ⁻¹' E) := hHm hEm
    have hright : ∀ᵐ x ∂M, H x ∈ E →
        Tendsto (fun n => g (gridTime n (N n x)) x) atTop (𝓝 (g (T x) x)) := by
      filter_upwards [hE, hcont] with x h2 hc hx
      have hsub : tsupport φ ⊆ x.1.dom (T x) := (h2 (T x)).1 hx
      obtain ⟨-, ha, hv⟩ := radial_right_limits x.1 w p.q p.b (p.C+p.P) hc φ hsub
        (tendsto_gridAbove (T x)) (fun n => (lt_gridFloor_succ n (T x)).le)
      have hcg : Continuous fun z : ℝ × ℝ => charGaussian z.1 z.2 := by
        unfold charGaussian
        exact Complex.continuous_exp.comp (by fun_prop)
      exact (hcg.tendsto _).comp (ha.prodMk_nhds hv)
    have hgS : ∀ B : Set DiskPair, MeasurableSet[(readSigma M H)] B →
        (∫ x in B ∩ H ⁻¹' E, Y x ∂M) = ∫ x in B ∩ H ⁻¹' E, g (T x) x ∂M := by
      intro B hB
      have hB0 : MeasurableSet B := hGle B hB
      have hmain : ∀ n, (∫ x in B ∩ {x | codedRecord w x (gridTime n (N n x)) ∈ E}, Y x ∂M)
          = ∫ x in B ∩ {x | codedRecord w x (gridTime n (N n x)) ∈ E}, h n x ∂M := by
        intro n
        refine integral_eq_of_partition hYi (hhi n)
          (fun m => (B ∩ C n m) ∩ (fun x => codedRecord w x (gridTime n m)) ⁻¹' E)
          (fun m => (hB0.inter (hCm n m)).inter (hcm _ hEm)) (hpartd n B E) (hpart n B E)
          (fun m => ?_)
        have hA : MeasurableSet[(recordField M w (gridTime n m))]
            ((B ∩ C n m) ∩ (fun x => codedRecord w x (gridTime n m)) ⁻¹' E) :=
          (htrace n m B hB).inter (hsurvt _ E hEm)
        rw [← setIntegral_condExp (hGtle _) hYi hA]
        refine setIntegral_congr_fun (hGtle _ _ hA) fun x hx => ?_
        have hm : N n x = m := hx.1.2
        change _ = condExp ((recordField M w (gridTime n (N n x)))) M Y x
        rw [hm]
      have hm : ∀ n, MeasurableSet (B ∩ {x | codedRecord w x (gridTime n (N n x)) ∈ E}) :=
        fun n => hB0.inter (hcells n E hEm)
      have l1 : Tendsto (fun n => ∫ x in B ∩ {x | codedRecord w x (gridTime n (N n x)) ∈ E},
          Y x ∂M) atTop (𝓝 (∫ x in B ∩ H ⁻¹' E, Y x ∂M)) := by
        simp only [← integral_indicator (hm _), ← integral_indicator (hB0.inter hSm)]
        refine tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
          (fun n => hYm.aestronglyMeasurable.indicator (hm n)) (integrable_const _)
          (fun n => ae_of_all _ fun x => (norm_indicator_le_norm_self Y x).trans (hYb x)) ?_
        filter_upwards [hlimit K hK E hEm hE] with x hx
        refine tendsto_const_nhds.congr' ?_
        by_cases hs : H x ∈ E
        · filter_upwards [hx.2 hs] with n hn
          simp only [indicator_apply, mem_inter_iff, mem_setOf_eq, mem_preimage, hn, hs]
        · filter_upwards with n
          have hn : ¬ codedRecord w x (gridTime n (N n x)) ∈ E := fun hc => hs (hx.1 n hc)
          simp only [indicator_apply, mem_inter_iff, mem_setOf_eq, mem_preimage, hn, hs]
      have l2 : Tendsto (fun n => ∫ x in B ∩ {x | codedRecord w x (gridTime n (N n x)) ∈ E},
          h n x ∂M) atTop (𝓝 (∫ x in B ∩ H ⁻¹' E, g (T x) x ∂M)) := by
        simp only [← integral_indicator (hm _), ← integral_indicator (hB0.inter hSm)]
        refine tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
          (fun n => (hhm n).aestronglyMeasurable.indicator (hm n)) (integrable_const _)
          (fun n => hhb.mono fun x hx => (norm_indicator_le_norm_self (h n) x).trans (hx n)) ?_
        filter_upwards [hlimit K hK E hEm hE, hfix', hright] with x hx hf hr
        by_cases hs : H x ∈ E
        · by_cases hxB : x ∈ B
          · rw [indicator_of_mem (show x ∈ B ∩ H ⁻¹' E from ⟨hxB, hs⟩)]
            refine (hr hs).congr' ?_
            filter_upwards [hx.2 hs] with n hn
            rw [indicator_of_mem (show x ∈ B ∩ {x | codedRecord w x (gridTime n (N n x)) ∈ E}
              from ⟨hxB, hn⟩), hf n hn]
          · rw [indicator_of_notMem (fun hc => hxB hc.1)]
            refine tendsto_const_nhds.congr fun n => ?_
            rw [indicator_of_notMem (fun hc => hxB hc.1)]
        · rw [indicator_of_notMem (show x ∉ B ∩ H ⁻¹' E from fun hc => hs hc.2)]
          refine tendsto_const_nhds.congr fun n => ?_
          rw [indicator_of_notMem (show x ∉ B ∩ {x | codedRecord w x (gridTime n (N n x)) ∈ E}
            from fun hc => hs (hx.1 n hc.2))]
      exact tendsto_nhds_unique l1 (by simpa only [hmain] using l2)
    -- a representative of the target measurable for the stopped record
    have hrep : ∃ g' : DiskPair → ℂ, Measurable[(readSigma M H)] g' ∧
        g' =ᵐ[M] (H ⁻¹' E).indicator (fun x => g (T x) x) := by
      set L : ℕ → DiskPair → ℕ := fun n x => gridFloor n (T x) with hLdef
      set l : ℕ → DiskPair → ℂ := fun n x => condExp ((recordField M w (gridTime n (L n x)))) M Y x with hldef
      have hTG : Measurable[(readSigma M H)] T := by
        intro U hU
        have e : T ⁻¹' U = H ⁻¹' (Prod.fst ⁻¹' U) := rfl
        rw [e]
        exact hsurvG _ (measurable_fst hU)
      have hLG : ∀ n, Measurable[(readSigma M H)] (L n) := fun n => (measurable_gridFloor n).comp hTG
      have hlG : ∀ n, Measurable[(readSigma M H)] (l n) := by
        intro n U hU
        have e : l n ⁻¹' U = ⋃ j, ((condExp ((recordField M w (gridTime n j))) M Y ⁻¹' U)
            ∩ {x | gridTime n j ≤ T x}) ∩ L n ⁻¹' {j} := by
          ext x
          simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_setOf_eq, mem_singleton_iff]
          constructor
          · intro hx
            exact ⟨L n x, ⟨hx, gridFloor_le n (T x)⟩, rfl⟩
          · rintro ⟨j, ⟨hx, -⟩, hj⟩
            change condExp ((recordField M w (gridTime n (L n x)))) M Y x ∈ U
            rw [hj]
            exact hx
        rw [e]
        refine MeasurableSet.iUnion fun j => MeasurableSet.inter ?_
          (hLG n (measurableSet_singleton j))
        set t := gridTime n j with htdef
        have hΦ : Measurable fun z => earlierRecord w z t :=
          (measurable_earlierRecord w).comp (measurable_id.prodMk measurable_const)
        have hC0 : MeasurableSet {x | t ≤ T x} := measurableSet_le measurable_const hTm
        have hCH : Known M (observed H) {x | t ≤ T x} :=
          ⟨H ⁻¹' (Prod.fst ⁻¹' Ici t), ⟨_, measurable_fst measurableSet_Ici, rfl⟩,
            ae_of_all _ fun _ => Iff.rfl⟩
        refine inter_mem_readSigma (F := fun x => codedRecord w x t) (F' := H) hΦ hC0 hCH ?_
          (stronglyMeasurable_condExp.measurable hU)
        filter_upwards [hcont] with x hc (hx : t ≤ T x)
        change codedRecord w x t = earlierRecord w (codedRecord w x (T x)) t
        rw [codedRecord_eq w hc, codedRecord_eq w hc, earlierRecord_record w hc hx]
      have hleft : ∀ᵐ x ∂M, H x ∈ E →
          Tendsto (fun n => l n x) atTop (𝓝 (g (T x) x)) := by
        filter_upwards [hE, hcont, ae_all_iff.2 fun n => ae_all_iff.2 (hfix n)]
          with x h2 hc hf hx
        have hsub : tsupport φ ⊆ x.1.dom (T x) := (h2 (T x)).1 hx
        have e : ∀ n, l n x = g (gridTime n (L n x)) x := by
          intro n
          refine hf n _ ((h2 _).2 ?_)
          exact hsub.trans (N21_1Pair.radial_dom_subset_before (gridFloor_le n (T x)))
        have hs : Tendsto (fun n => gridTime n (L n x)) atTop (𝓝[Icc 0 (T x)] (T x)) :=
          tendsto_nhdsWithin_iff.2 ⟨tendsto_gridBelow (T x),
            Eventually.of_forall fun n => ⟨bot_le, gridFloor_le n (T x)⟩⟩
        have hmem : T x ∈ Icc 0 (T x) := ⟨bot_le, le_rfl⟩
        have ha := (continuousOn_against_survivorMean x.1 w p.q p.b (p.C+p.P) hc φ hsub
          (T x) hmem).tendsto.comp hs
        have hv := (continuousOn_greenCov_dom (r := x.1) hc.1 φ hsub (T x) hmem).tendsto.comp hs
        have hcg : Continuous fun z : ℝ × ℝ => charGaussian z.1 z.2 := by
          unfold charGaussian
          exact Complex.continuous_exp.comp (by fun_prop)
        have h3 := (hcg.tendsto _).comp (ha.prodMk_nhds hv)
        exact h3.congr fun n => (e n).symm
      have hSG := hsurvG E hEm
      set F : ℕ → DiskPair → ℂ := fun n => (H ⁻¹' E).indicator (l n) with hFdef
      have hFG : ∀ n, Measurable[(readSigma M H)] (F n) := fun n => (hlG n).indicator hSG
      refine ⟨fun x => ((liminf (fun n => (F n x).re) atTop : ℝ) : ℂ)
        + ((liminf (fun n => (F n x).im) atTop : ℝ) : ℂ) * Complex.I, ?_, ?_⟩
      · have h1 : Measurable[(readSigma M H)] fun x => liminf (fun n => (F n x).re) atTop :=
          Measurable.liminf fun n => Complex.measurable_re.comp (hFG n)
        have h2 : Measurable[(readSigma M H)] fun x => liminf (fun n => (F n x).im) atTop :=
          Measurable.liminf fun n => Complex.measurable_im.comp (hFG n)
        exact (Complex.measurable_ofReal.comp h1).add
          ((Complex.measurable_ofReal.comp h2).mul_const Complex.I)
      · filter_upwards [hleft] with x hx
        have ht' : Tendsto (fun n => F n x) atTop
            (𝓝 ((H ⁻¹' E).indicator (fun x => g (T x) x) x)) := by
          by_cases hs : H x ∈ E
          · have hs' : x ∈ H ⁻¹' E := hs
            simp only [hFdef, indicator_of_mem hs']
            exact hx hs
          · have hs' : x ∉ H ⁻¹' E := hs
            simp only [hFdef, indicator_of_notMem hs']
            exact tendsto_const_nhds
        have h1 := (Complex.continuous_re.tendsto _).comp ht'
        have h2 := (Complex.continuous_im.tendsto _).comp ht'
        change ((liminf (fun n => (F n x).re) atTop : ℝ) : ℂ)
          + ((liminf (fun n => (F n x).im) atTop : ℝ) : ℂ) * Complex.I = _
        rw [show liminf (fun n => (F n x).re) atTop = _ from h1.liminf_eq,
          show liminf (fun n => (F n x).im) atTop = _ from h2.liminf_eq,
          Complex.re_add_im]
    obtain ⟨g', hg'm, hg'⟩ := hrep
    have hSG := hsurvG E hEm
    have hg'b : ∀ᵐ x ∂M, ‖g' x‖ ≤ 1 := by
      filter_upwards [hg', hright, hlimit K hK E hEm hE, hfix', hhb] with x h1 h2 h3 h4 h5
      rw [h1]
      by_cases hs : H x ∈ E
      · rw [indicator_of_mem (show x ∈ H ⁻¹' E from hs)]
        refine le_of_tendsto (h2 hs).norm ?_
        filter_upwards [h3.2 hs] with n hn
        rw [← h4 n hn]
        exact h5 n
      · rw [indicator_of_notMem (show x ∉ H ⁻¹' E from hs), norm_zero]
        exact zero_le_one
    have hg'i : Integrable g' M := Integrable.of_bound
      (hg'm.mono hGle le_rfl).aestronglyMeasurable 1 hg'b
    have hce : g' =ᵐ[M] condExp (readSigma M H) M ((H ⁻¹' E).indicator Y) := by
      refine ae_eq_condExp_of_forall_setIntegral_eq hGle (hYi.indicator (hGle _ hSG))
        (fun _ _ _ => hg'i.integrableOn) (fun B hB _ => ?_) hg'm.stronglyMeasurable.aestronglyMeasurable
      rw [setIntegral_congr_ae (hGle B hB) (hg'.mono fun x hx _ => hx),
        setIntegral_indicator (hGle _ hSG), setIntegral_indicator (hGle _ hSG)]
      exact (hgS B hB).symm
    have hind := condExp_indicator (m := (readSigma M H)) hYi hSG
    filter_upwards [hce, hind, hg', hE, hTτ] with x h1 h2 h3 h4 h5 hsub
    have hs : x ∈ H ⁻¹' E := (h4 (T x)).2 (by rw [h5]; exact hsub)
    rw [indicator_of_mem hs] at h2 h3
    rw [← h2, ← h1, h3]
    simp only [hgdef, h5]

end IGBlueprint.Lib.N34_2
