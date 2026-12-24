import IGBlueprint.Lib.N79_1FstGen
import IGBlueprint.Lib.N40_2RepStaD

/-!
# Node 79.1, second line: the constant of the field at the time 1

`ae_noise`: the field in the chart at a later time, without its mean, is a free field (as `N40_2Rep.ae_noise`, for every good seed).
`level_one`: for the lift `i` of an entrance ray which is aligned with the field at the time 0, the field in the chart at the time 1 has the constant of the
word of the lift `i` at the time 1.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N79_1Fst

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N40_2Rep
open IGBlueprint.Lib.N29_1 (ExteriorRecord cutExteriorField)
open IGBlueprint.Lib.N21_2Fin (radC radC_of_mem)

variable {p : Seed} {E : Set DiskField}

/-- Every free field is almost surely in `E`. -/
def Full (E : Set DiskField) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {g : Ω → DiskField}, LQGMetric.IsZeroBoundaryGFF dWin g P → ∀ᵐ x ∂P, g x ∈ E

/-- The path is regular at the time `v`. -/
def RegS (v : ℝ≥0) : Set Radial := {d | d ∈ N21_3.Cset ∧ d.life = ⊤ ∧ d.W v - d.V 0 v ∈ Icc 0 fullTurn}

theorem measurableSet_RegS (v : ℝ≥0) : MeasurableSet (RegS v) :=
  N21_3.measurableSet_Cset.inter ((N21_2Fin.measurable_radlife (measurableSet_singleton _)).inter
    (((N21_2Fin.measurable_radW v).sub (N21_2Fin.measurable_radV 0 v)) measurableSet_Icc))

theorem ae_noise (hq : 0 < p.q) {a : CircleWord} (hS : N40_2Rep.shape a = [(p.ρ, 1)]) (ho : a.ordered) (hE : MeasurableSet E) (hEa : Full E) (v : ℝ≥0)
    (hfr : ∀ᵐ x ∂dlaw p a, x.1 ∈ RegS v) : ∀ᵐ x ∂dlaw p a, noise p v x ∈ E := by
  have hs := stage_one (p := p) (θ := π) ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have := isProb_dlaw (p := p) hq ho
  obtain ⟨-, -, M, -, hM⟩ := (RepDisk.diskKernels_diskK (b := p.b) (C := p.C) hq).2 a ho
  have hG := (hM _ (N21_2Fin.recordStop_const v)).2.2
  have hu : (dlaw p a).restrict {x | (v : ℝ≥0∞) < x.1.life} = dlaw p a := by
    rw [Measure.restrict_congr_set (t := univ) (eventuallyEqSet_univ.2 ?_), Measure.restrict_univ]
    filter_upwards [hfr] with x hx
    show _ < x.1.life
    rw [hx.2.1]; exact ENNReal.coe_lt_top
  simp only [hu] at hG
  let Q : Set ((ℝ≥0 × N40_2Rep.PastR × CircleWord) × DiskPair) := {x | x.2.2 - regular dWin (x.1.2.2.harmonic p.q p.C) ∈ E}
  have hQ : MeasurableSet Q := (measurable_subD.comp (measurable_snd.snd.prodMk ((measurable_harm p).comp measurable_fst.snd.snd))) hE
  have h1 := ae_given hG hQ (by
    filter_upwards [hfr] with x hx
    have ho' : (x.1.atCut a v).ordered := by
      rw [atCut_reciprocal hS]; exact N34_2.reciprocal_ordered_of hx.2.2
    have hm : LocallyIntegrableOn ((x.1.atCut a v).harmonic p.q p.C) (points dWin) :=
      (contOn_harmonic _ p.q p.C).locallyIntegrableOn dWin.isOpen.measurableSet
    have := N25_2.isProbabilityMeasure_gffLaw N21_1Pair.diskWin_admissible hm
    have h2 := hEa (N25_2.isZeroBoundaryGFF_gffLaw N21_1Pair.diskWin_admissible hm)
    have h3 : (dlaw p (x.1.atCut a v)).map Prod.snd = gffLaw dWin ((x.1.atCut a v).harmonic p.q p.C) := (dlaw_coupling hq ho').2
    rw [← h3] at h2
    exact ae_of_ae_map measurable_snd.aemeasurable h2)
  filter_upwards [h1, hfr] with x hx hx'
  have h2 : x.1.rechart (a.strength p.q) (chi p.q) p.b v x.2 - regular dWin ((x.1.atCut a v).harmonic p.q p.C) ∈ E := hx
  unfold noise wdV
  rw [radC_of_mem hx'.1, ← atCut_reciprocal hS]
  rwa [hs.strength hS] at h2

/-- The inward path of a ray is regular. -/
theorem inward_reg {e : PlaneRay} (he : e.generated) (hc : e ∈ N20_0.planeCont) (s : ℝ) (v : ℝ≥0) : e.inward s ∈ RegS v := by
  refine ⟨N21_2Fin.inward_mem_Cset hc s, rfl, ?_⟩
  show (e.inward s).W v - ((e.inward s).W v - e.X (s + v)) ∈ _
  rw [sub_sub_cancel]
  exact N73_1Fin.mem_Icc_of_generated he _

/-- **The constant at the time 1.** -/
theorem level_one (hp : p.good) (hE : MeasurableSet E) (hEa : Full E) :
    ∀ᵐ x ∂entrance p, ∀ i : ℤ, (x.1.addIndex i).aligned p x.2.rep →
      ∃ b : DiskField, cutExteriorField p x.1 1 x.2.rep = restrictField punctured b ∧
        b - regular dWin (((x.1.addIndex i).lifted p.ρ 1).harmonic p.q p.C) ∈ E := by
  have hr := N21_2.seed_r_pos hp
  have := N24_5.Closed.isProb_entrance hp
  obtain ⟨B, hB, hBa, hBg⟩ := N28_3.exists_uniform_absolute_bank_event
  obtain ⟨L, hG, hLm, hLp, hL⟩ := exists_restart hp 0
  have : StandardBorelSpace DiskField := LQGMetric.standardBorelSpace_distOn dWin
  have hgen : ∀ᵐ x ∂entrance p, x.1.generated ∧ x.1 ∈ N20_0.planeCont := by
    have h := N21_2Fin.ae_cont hp
    rw [← N24_5.Closed.map_fst_entrance hp] at h
    exact (ae_generated hp).and (ae_of_ae_map measurable_fst.aemeasurable h)
  let S : Set (ExteriorRecord × DiskPair) := {x | noise p 0 x.2 ∈ B ∧ noise p 1 x.2 ∈ E}
  have hS : MeasurableSet S := (((measurable_noise p 0).comp measurable_snd) hB).inter (((measurable_noise p 1).comp measurable_snd) hE)
  have hreg : ∀ v : ℝ≥0, ∀ᵐ x ∂entrance p, ∀ᵐ y ∂L (x.1.record p.ρ 0), y.1 ∈ RegS v := fun v => by
    have hR : MeasurableSet {z : ExteriorRecord × (Radial × ModField punctured p.r) | z.2.1 ∈ RegS v} := measurable_snd.fst (measurableSet_RegS v)
    have h := ae_give hG hR (hgen.mono fun x hx => inward_reg hx.1 hx.2 0 v)
    have hT : Measurable fun x : DiskPair => (x.1, redD p x.2) := measurable_fst.prodMk ((measurable_redD p).comp measurable_snd)
    exact h.mono fun x hx => ae_of_ae_map hT.aemeasurable hx
  have h1 := ae_exists_lift (measurable_redD p) (measurableSet_redD hr) hG hLm hLp hS (by
    filter_upwards [hL, hgen, hreg 0, hreg 1] with x h2 ⟨he, _⟩ h3 h4
    obtain ⟨h5, h6⟩ := record_word hp he 0
    rw [h2] at h3 h4 ⊢
    have hsh : shape (x.1.record p.ρ 0).2.2 = [(p.ρ, 1)] := by rw [h5]; rfl
    exact (ae_noise hp.1 hsh h6.1 hB hBa 0 h3).and (ae_noise hp.1 hsh h6.1 hE hEa 1 h4))
  filter_upwards [h1, hgen] with x ⟨b₀, hb₀, hn0, hn1⟩ ⟨he, hec⟩ i hi
  set e := x.1
  obtain ⟨j, hj⟩ := N25_2Pin.reduce_eq_iff.1 (show reduceField p.r (restrictField punctured b₀) = reduceField p.r (cutExteriorField p e 0 x.2.rep) from hb₀)
  set H : PlaneField := shift x.2.rep (((-j : ℤ) : ℝ) * p.r) with hH
  have hcut : cutExteriorField p e 0 H = restrictField punctured b₀ := by
    rw [hH, cut_shift he, hj, N25_2Pin.shift_shift, show (j : ℝ) * p.r + ((-j : ℤ) : ℝ) * p.r = 0 by push_cast; ring, N25_2Pin.shift_zero]
  have hback : shift H ((j : ℝ) * p.r) = x.2.rep := by
    rw [hH, N25_2Pin.shift_shift, show ((-j : ℤ) : ℝ) * p.r + (j : ℝ) * p.r = 0 by push_cast; ring, N25_2Pin.shift_zero]
  have hcs : e.inward 0 ∈ N21_3.Cset := (inward_reg he hec 0 0).1
  obtain ⟨k, hk⟩ : ∃ k : ℤ, e.U 0 = -e.w 0 + k * fullTurn := by
    obtain ⟨n, hn⟩ := N22_1Fin.exists_turn (e.U 0)
    exact ⟨n, by unfold PlaneRay.w; linarith⟩
  have ha : (e.addIndex (-k)).aligned p H := aligned_of_noise hp he (v := 0) (by simp) hk hcut hcs hn0 hBg
  have hij : i = -k + j := N29_1.aligned_index_add (N24_5Ray.atTip_of_generated he 0).1 hr ha (by rw [hback]; exact hi)
  have h5 := cut_rechart he p 0 1 H hcut (d := e.inward 0) fun _ => rfl
  rw [show (0 : ℝ) + ((1 : ℝ≥0) : ℝ) = 1 by simp] at h5
  set b₁ : DiskField := (e.inward 0).rechart p.a p.σ p.b 1 b₀ with hb₁
  refine ⟨shift b₁ (j * p.r), ?_, ?_⟩
  · rw [← hback, cut_shift he, h5, restrict_shift']
  have hw : wdV p.ρ 1 (e.inward 0) = CircleWord.reciprocal (-e.U 1 + k * (2 * π)) (-e.U 1 - e.X 1 + k * (2 * π)) p.ρ := by
    have e1 : (e.inward 0).W 1 = -e.U 1 + k * (2 * π) := by
      show e.w 0 - (e.U (0 + ((1 : ℝ≥0) : ℝ)) - e.U 0) = _
      unfold fullTurn at hk
      rw [NNReal.coe_one, zero_add]; linarith
    have e2 : (e.inward 0).V 0 1 = -e.U 1 - e.X 1 + k * (2 * π) := by
      have : (e.inward 0).V 0 1 = (e.inward 0).W 1 - e.X (0 + ((1 : ℝ≥0) : ℝ)) := rfl
      rw [this, e1, NNReal.coe_one, zero_add]; ring
    unfold wdV
    rw [radC_of_mem hcs, e1, e2]
  have hl : (e.addIndex i).lifted p.ρ 1 = CircleWord.reciprocal (-e.U 1 + k * (2 * π) + ((-j : ℤ) : ℝ) * (2 * π)) (-e.U 1 - e.X 1 + k * (2 * π) + ((-j : ℤ) : ℝ) * (2 * π)) p.ρ := by
    show CircleWord.reciprocal (-(e.U 1 + i * fullTurn)) (-(e.U 1 + i * fullTurn + e.X 1)) p.ρ = _
    unfold fullTurn
    rw [hij]
    congr 1 <;> · push_cast; ring
  have hm : ((e.addIndex i).lifted p.ρ 1).harmonic p.q p.C = fun z => (wdV p.ρ 1 (e.inward 0)).harmonic p.q p.C z + j * p.r := by
    funext z
    rw [hl, N79_1Fob.harm_period, hw]
    have : p.r = (p.ρ + 2) * lam p.q := rfl
    rw [this]; push_cast; ring
  have h6 : shift b₁ (j * p.r) - regular dWin (((e.addIndex i).lifted p.ρ 1).harmonic p.q p.C) = noise p 1 (e.inward 0, b₀) := by
    rw [hm, regular_sum (contOn_harmonic _ _ _) continuousOn_const]
    unfold noise
    rw [radC_of_mem hcs]
    show b₁ + regular dWin (fun _ => (j : ℝ) * p.r) - _ = b₁ - _
    abel
  rw [h6]
  exact hn1

end IGBlueprint.Lib.N79_1Fst
