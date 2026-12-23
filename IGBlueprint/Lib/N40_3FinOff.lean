import IGBlueprint.Lib.N40_3FinWall

/-!
# Node 40.3: a conic ray shares no arc with a wall

`wall_off`: two origin rays whose angles differ by less than the period share no arc (29.1 for all pairs of angles).
`exists_off`: hence a path which obeys the contact rule, or a conic ray, is off both walls at times in every interval.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N40_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N29_12Fin
open IGBlueprint.Lib.N40_2Rep (planeVersion_spec originRay_spec sector_q_lt)
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)

variable {p : Seed}

/-- **Origin rays of close angles share no arc.** -/
theorem wall_off (hp : p.good) (hk : p.q < 4) {α β : ℝ} (hαβ : β - α ∈ Ioo 0 (p.r / p.σ)) :
    ∀ᵐ h ∂wpField p.r, (∀ u v, u < v → ¬ wl p α h.rep '' Icc u v ⊆ range (wl p β h.rep)) ∧
      ∀ u v, u < v → ¬ wl p β h.rep '' Icc u v ⊆ range (wl p α h.rep) := by
  have hΦ := planeVersion_spec hp hk
  have hσ := σ_pos hp hk
  choose S hS using fun α => exists_wall hp hk α
  have := isProb_plaw hp
  have hγ : Measurable fun h : PlaneField => (![S α h, S β h] : Fin 2 → Ray) :=
    measurable_pi_iff.2 fun i => by
      fin_cases i
      · exact (hS α).1.meas
      · exact (hS β).1.meas
  have hg : RayFamily (.plane p.r) p (plaw p) (fun _ => 0) ![α, β] id fun h => ![S α h, S β h] :=
    ⟨fits_conic hp, inferInstance, ⟨aemeasurable_id, Measure.map_id⟩, fun i => by
      fin_cases i
      · exact (hS α).1.sample
      · exact (hS β).1.sample, indep_graph measurable_id hγ⟩
  have h1 := N29_2Closed.ae_no_sharedAny_of_all_contacts hp hk hg hΦ (N24_5.Closed.n24_4 p hp).1
    (mul_pos hαβ.1 hσ) ((lt_div_iff₀ hσ).1 hαβ.2)
    (N28_4Fin.Rk.ae_localRule_all_contacts frozen27_5 @N28_2Proof.n28_2 hp hk hg)
  filter_upwards [of_plaw hp h1, of_plaw hp (N28_4Fin.Rk.ae_isLine' hp hk hg), ae_wl hp hk hS α, ae_wl hp hk hS β]
    with h a1 a2 a3 a4
  have b1 := a2 0 α 0
  have b2 := a2 1 β 0
  rw [a3.1, a4.1]
  refine ⟨fun u v huv => ?_, fun u v huv => ?_⟩
  · exact N29_1.no_runAlong_of_no_sharedAny (N29_1.properLine_of_isLine b1) (N29_1.properLine_of_isLine b2) b1.1 b2.1 a1 huv
  · exact N29_1.no_runAlong_reverse_of_no_sharedAny (N29_1.properLine_of_isLine b1) (N29_1.properLine_of_isLine b2) b1.1 b2.1
      a1 huv

theorem isClosed_line {f : ℝ → ℂ} (hf : ProperLine f) : IsClosed (range f) := by
  obtain ⟨hU, hD, -, hcov, -⟩ := hf.sides
  rw [← isOpen_compl_iff, ← hcov]
  exact hU.union hD

/-- A path which shares no arc with two walls is off both at some time in every interval, also at a time in a dense set. -/
theorem exists_off {f f' x : ℝ → ℂ} {a : ℝ} (hf : ProperLine f) (hf' : ProperLine f') (hx : ContinuousOn x (Ioi a))
    (h : ∀ u v, a < u → u < v → ¬ x '' Icc u v ⊆ range f) (h' : ∀ u v, a < u → u < v → ¬ x '' Icc u v ⊆ range f')
    {u v : ℝ} (hu : a < u) (huv : u < v) : ∃ t : ℚ, (t : ℝ) ∈ Ioo u v ∧ x t ∉ range f ∧ x t ∉ range f' := by
  have key : ∀ g : ℝ → ℂ, ProperLine g → (∀ u v, a < u → u < v → ¬ x '' Icc u v ⊆ range g) →
      ∀ u v, a < u → u < v → ∃ u' v', u < u' ∧ u' < v' ∧ v' < v ∧ ∀ t ∈ Icc u' v', x t ∉ range g := fun g hg hng u v hu huv => by
    obtain ⟨_, ⟨t, ht, rfl⟩, h1⟩ := not_subset.1 (hng (u + (v-u)/3) (u + (v-u)/2) (by linarith) (by linarith))
    have hta : t ∈ Ioi a := by show a < t; linarith [ht.1]
    have h2 : ∀ᶠ r in 𝓝 t, x r ∉ range g :=
      (hx.continuousAt (Ioi_mem_nhds hta)).eventually ((isClosed_line hg).isOpen_compl.mem_nhds h1)
    obtain ⟨e, he, h3⟩ := Metric.eventually_nhds_iff.1 h2
    have hm : 0 < min (e/2) ((v-u)/4) := lt_min (by linarith) (by linarith)
    refine ⟨t - min (e/2) ((v-u)/4), t + min (e/2) ((v-u)/4), ?_, by linarith, ?_, fun r hr => h3 ?_⟩
    · linarith [min_le_right (e/2) ((v-u)/4), ht.1]
    · linarith [min_le_right (e/2) ((v-u)/4), ht.2]
    · rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [min_le_left (e/2) ((v-u)/4), hr.1, hr.2]
  obtain ⟨u1, v1, a1, a2, a3, a4⟩ := key f hf h u v hu huv
  obtain ⟨u2, v2, b1, b2, b3, b4⟩ := key f' hf' h' u1 v1 (hu.trans a1) a2
  obtain ⟨t, ht1, ht2⟩ := exists_rat_btwn b2
  exact ⟨t, ⟨by linarith, by linarith⟩, a4 _ ⟨by linarith, by linarith⟩, b4 _ ⟨ht1.le, ht2.le⟩⟩

end IGBlueprint.Lib.N40_3Fin
