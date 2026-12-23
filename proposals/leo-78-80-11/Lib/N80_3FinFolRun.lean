import IGBlueprint.Lib.N80_3FinFolCol
import IGBlueprint.Lib.N80_3FinFolTip
import IGBlueprint.Lib.N11_1FinFinA

/-!
# Node 80.3, `FollowStep`: from the lifted tip of the other group to `Runs`

`Lifted` is what `TipLine` gives for one path: a lift `Pt` of the tip up to a time `τ` at which the level `x` is reached. When the level is above
the ring, `τ` is after time 1 (`Lifted.late`). `runs_of` proves the clauses of `Runs`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N80_3Fin.Fol

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N79_2 (strip)
open IGBlueprint.Lib.N23_1Fin (AllGen)
open Clk Edg Cfd
open Col (Wide hole)

/-- The lifted tip up to the level `x`, with its lines. -/
structure Lifted (p : PairParameters) (I : AnnularCut) (h : Fld I.window) (W : Angle) (x : ℝ) (τ : ℝ≥0) (P : ℝ≥0 → ℂ) : Prop where
  pos : 0 < τ
  cont : ContinuousOn P (Icc 0 τ)
  lift : ∀ u ≤ τ, (P u).re ∈ Icc 0 x ∧ (0 < (P u).re → P u ∈ I.openStrip ∧ QLines.stubMap I (P u) = radialTip W u)
  inside : ∀ u ≤ τ, ‖radialTip W u‖ < 1 → 0 < (P u).re
  top : (P τ).re = x
  line : ∀ u ≤ τ, 0 < u → 0 < (P u).re → I.lineBefore p h false (Curve.ofFun fun s => pt (P (s.toNNReal * u)))

variable {I : AnnularCut} {e : PlaneRay} {p : PairParameters} {x x₀ : ℝ} {h : Fld I.window} {W : Angle} {τ : ℝ≥0} {P : ℝ≥0 → ℂ}

theorem Lifted.late (L : Lifted p I h W x τ P) (hA : AllGen W) (hI : I.marked) (he : e.generated) (hst : I.stub = e.prefixTo I.time)
    (h0 : 0 < x₀) (hx : x₀ < x) (hl : ∀ w ∈ strip I.modulus, hole ≤ ‖armDisk I e w‖ → w.re ≤ x₀) : 1 < τ := by
  by_contra hn
  have h1 := tip_far hA (not_lt.1 hn)
  obtain ⟨h2, h3⟩ := (L.lift τ le_rfl).2 (by rw [L.top]; linarith)
  rw [stub_arm hI he hst h2] at h3
  have h4 := hl _ h2 (by rw [h3]; exact h1.le)
  rw [L.top] at h4
  linarith

/-- The curve of the lift, with its clock. -/
theorem Lifted.clock (L : Lifted p I h W x τ P) : ∃ φ : ℝ → ℝ, MonotoneOn φ unitInterval ∧ MapsTo φ unitInterval unitInterval ∧ φ 0 = 0 ∧
    ∀ s ∈ unitInterval, (Curve.ofFun fun s => pt (P (s.toNNReal * τ))).run (φ s) = pt (P (s.toNNReal * τ)) := by
  have hF : ContinuousOn (fun s : ℝ => pt (P (s.toNNReal * τ))) unitInterval :=
    OnePoint.continuous_coe.comp_continuousOn (L.cont.comp (continuous_real_toNNReal.mul continuous_const).continuousOn
      fun v hv => ⟨zero_le, mul_le_of_le_one_left zero_le (Real.toNNReal_le_one.2 hv.2)⟩)
  obtain ⟨φ, h1, -, h3, h4, -, -, h7⟩ := N11_1FinFin.clock_exists hF
  exact ⟨φ, h1, h3, h4, h7⟩

theorem Lifted.last (L : Lifted p I h W x τ P) (hx : 0 < x) : I.lineBefore p h false (Curve.ofFun fun s => pt (P (s.toNNReal * τ))) :=
  L.line τ le_rfl L.pos (by rw [L.top]; exact hx)

theorem Lifted.zero (L : Lifted p I h W x τ P) (hx : 0 < x) : P 0 = I.driver * Complex.I := by
  obtain ⟨φ, -, -, h0, hrun⟩ := L.clock
  have h1 := hrun 0 ⟨le_rfl, zero_le_one⟩
  rw [h0] at h1
  have h2 : (Curve.ofFun fun s => pt (P (s.toNNReal * τ))).run 0 = I.start false := (L.last hx).2.1
  rw [h2, Real.toNNReal_zero, zero_mul] at h1
  have h3 := OnePoint.coe_injective h1
  rw [← h3]; simp

theorem Lifted.inj (L : Lifted p I h W x τ P) (hx : 0 < x) (hA : AllGen W) : InjOn P (Icc 0 τ) := by
  have key : ∀ a b : ℝ≥0, a < b → b ≤ τ → P a ≠ P b := by
    intro a b hab hb he
    obtain ⟨φ, hm, hI', -, hrun⟩ := L.clock
    have hτ : (0 : ℝ) < τ := L.pos
    have hmem : ∀ u ≤ τ, (u : ℝ) / τ ∈ unitInterval := fun u hu => ⟨div_nonneg u.2 hτ.le, (div_le_one hτ).2 hu⟩
    have hval : ∀ u : ℝ≥0, ((u : ℝ) / τ).toNNReal * τ = u := fun u => by
      apply NNReal.coe_injective
      rw [NNReal.coe_mul, Real.coe_toNNReal ((u : ℝ) / τ) (div_nonneg u.2 hτ.le), div_mul_cancel₀ _ hτ.ne']
    have hr : ∀ u ≤ τ, (Curve.ofFun fun s => pt (P (s.toNNReal * τ))).run (φ (u / τ)) = pt (P u) := fun u hu => by
      rw [hrun _ (hmem u hu), hval]
    have ha : a ≤ τ := hab.le.trans hb
    have h1 : φ (a / τ) = φ (b / τ) := (L.last hx).1 (hI' (hmem a ha)) (hI' (hmem b hb)) (by rw [hr a ha, hr b hb, he])
    have hconst : ∀ u ∈ Icc a b, P u = P a := fun u hu => by
      have hu' : u ≤ τ := hu.2.trans hb
      have h2 := hm (hmem a ha) (hmem u hu') (div_le_div_of_nonneg_right (NNReal.coe_le_coe.2 hu.1) hτ.le)
      have h3 := hm (hmem u hu') (hmem b hb) (div_le_div_of_nonneg_right (NNReal.coe_le_coe.2 hu.2) hτ.le)
      have h4 : φ (u / τ) = φ (a / τ) := le_antisymm (h3.trans_eq h1.symm) h2
      have h5 := hr u hu'
      rw [h4, hr a ha] at h5
      exact (OnePoint.coe_injective h5).symm
    obtain ⟨u, hu, hin⟩ := tip_inside hA hab
    have h2 := L.inside u (hu.2.le.trans hb) hin
    rw [hconst u ⟨hu.1.le, hu.2.le⟩] at h2
    obtain ⟨v, hv, hne⟩ := tip_moves hA hab
    refine hne ?_
    have h3 := ((L.lift v (hv.2.trans hb)).2 (by rw [hconst v hv]; exact h2)).2
    rw [← h3, ← ((L.lift a ha).2 h2).2, hconst v hv]
  intro a ha b hb he
  rcases lt_trichotomy a b with h1 | h1 | h1
  · exact absurd he (key a b h1 hb.2)
  · exact h1
  · exact absurd he.symm (key b a h1 ha.2)

/-- Also on the edge the lift reads the point of the tip. -/
theorem Lifted.read (L : Lifted p I h W x τ P) (hA : AllGen W) (hI : I.marked) (he : e.generated) (hst : I.stub = e.prefixTo I.time)
    (hx : x < I.modulus) {u : ℝ≥0} (hu : u < τ) : I.logPoint (P u) = e.inv I.time (pt (radialTip W u)) := by
  have hc1 : ContinuousOn (fun u => I.logPoint (P u)) (Icc 0 τ) := (QLines.logPoint_cont I hI).comp L.cont fun v hv =>
    ⟨(L.lift v hv.2).1.1, (L.lift v hv.2).1.2.trans hx.le⟩
  have hc2 : Continuous fun u => e.inv I.time (pt (radialTip W u)) := by
    refine (rec_disk he I.time).1.2.comp_continuous (OnePoint.continuous_coe.comp hA.tip0) fun v => ?_
    exact image_closure_subset_closure_image OnePoint.continuous_coe ⟨_, Grw.tip_closure hA.cont (hA.gen0 v), rfl⟩
  set S : Set ℝ≥0 := {v | v < τ ∧ u < v ∧ ‖radialTip W v‖ < 1}
  have hS : S ⊆ Icc 0 τ := fun v hv => ⟨zero_le, hv.1.le⟩
  have hne : (𝓝[S] u).NeBot := by
    refine mem_closure_iff_nhdsWithin_neBot.1 (Metric.mem_closure_iff.2 fun ε hε => ?_)
    have h1 : u < min τ (u + ⟨ε, hε.le⟩) := lt_min hu (lt_add_of_pos_right u (show (0 : ℝ≥0) < ⟨ε, hε.le⟩ from hε))
    obtain ⟨v, hv, h2⟩ := tip_inside hA h1
    refine ⟨v, ⟨hv.2.trans_le (min_le_left _ _), hv.1, h2⟩, ?_⟩
    have h3 : (u : ℝ) < v := hv.1
    have h4 : (v : ℝ) < u + ε := by
      have := hv.2.trans_le (min_le_right _ _)
      exact_mod_cast this
    rw [NNReal.dist_eq, abs_sub_comm, abs_of_pos (by linarith)]
    linarith
  refine tendsto_nhds_unique ((hc1 u ⟨zero_le, hu.le⟩).mono_left (nhdsWithin_mono _ hS)) ((hc2.tendsto u).mono_left nhdsWithin_le_nhds |>.congr' ?_)
  refine eventually_nhdsWithin_of_forall fun v hv => ?_
  obtain ⟨h1, h2⟩ := (L.lift v hv.1.le).2 (L.inside v hv.1.le hv.2.2)
  show e.inv I.time (pt (radialTip W v)) = I.logPoint (P v)
  rw [← h2, stub_arm hI he hst h1, ← (pt_Pl hI h1).1]
  exact (gq_spec he _ (Pl_ext hI he hst h1)).2.1

/-- **The clauses of `Runs`.** -/
theorem runs_of {r : Radial} (hc : Continuous r.W ∧ ∀ i, Continuous (r.V i)) (hA : AllGen r.W) (hw0 : r.W 0 = e.w I.time) (hI : I.marked)
    (he : e.generated) (hst : I.stub = e.prefixTo I.time) (h0 : 0 < x₀) (hx : x₀ < x) (hxm : x < I.modulus)
    (hl : ∀ w ∈ strip I.modulus, hole ≤ ‖armDisk I e w‖ → w.re ≤ x₀) (L : Lifted p I h r.W x τ P) : Col.Runs p I e h (Col.freeze r) := by
  have hτ := L.late hA hI he hst h0 hx hl
  have hx0 : 0 < x := h0.trans hx
  have hsub : Icc (0 : ℝ≥0) 1 ⊆ Icc 0 τ := Icc_subset_Icc le_rfl hτ.le
  refine ⟨?_, fun u hu => gen_freeze hc hA hu, P, ⟨L.cont.mono hsub, (L.inj hx0 hA).mono hsub, L.zero hx0, fun u hu => ?_, fun a b hab hb => ?_⟩,
    fun u hu hp => L.line u (hu.2.trans hτ.le) hu.1 hp⟩
  · rw [← freeze_W hc zero_le_one (mem_Iic.2 zero_le), hw0]
  · have h1 := (L.lift u (hu.trans hτ.le)).1
    refine ⟨⟨h1.1, h1.2.trans_lt hxm⟩, ?_⟩
    rw [tip_freeze hc hu]
    exact L.read hA hI he hst hxm (hu.trans_lt hτ)
  · obtain ⟨u, hu, hin⟩ := tip_inside hA hab
    exact ⟨u, hu, L.inside u ((hu.2.le.trans hb).trans hτ.le) hin⟩

end IGBlueprint.Lib.N80_3Fin.Fol
