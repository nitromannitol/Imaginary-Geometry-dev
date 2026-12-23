import IGBlueprint.Lib.N47_3FinMea
import IGBlueprint.Lib.N15_8FinGlue

/-!
# Node 47.3: the first visit of a tip

`First q a c`: the curve `q` visits the end of `a`, runs up to the first visit along `c`, and does not meet `a` before. This is a measurable
condition (`measurable_first`). `through_map`: the part of a curve up to a point which is seen once goes over to the image.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N47_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N47_2Fin

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

local notation "𝕀" => unitInterval

/-- The first visit of the end of `a` along `c`. -/
def First (q a c : Curve) : Prop :=
  a.finish ∈ q.trace ∧ q.through {a.finish} = c ∧ ∀ s ∈ Ico 0 (q.firstTime {a.finish}), Disjoint (q.part 0 s).trace a.trace

/-! ### Measurability -/

/-- Two images are disjoint if they have a positive distance along the rational times. -/
theorem disjoint_aux {X : Type*} [MetricSpace X] {f g : ℝ → X} (ha : Continuous f) (hb : Continuous g) :
    Disjoint (f '' 𝕀) (g '' 𝕀) ↔ ∃ n : ℕ, ∀ s t : ℚ, (s : ℝ) ∈ 𝕀 → (t : ℝ) ∈ 𝕀 → 1 / ((n : ℝ) + 1) ≤ dist (f s) (g t) := by
  constructor
  · intro h
    have hK : IsCompact ((f '' 𝕀) ×ˢ (g '' 𝕀)) := (isCompact_Icc.image ha).prod (isCompact_Icc.image hb)
    have hne : ((f '' 𝕀) ×ˢ (g '' 𝕀)).Nonempty :=
      ⟨(f 0, g 0), ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩, ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩⟩
    obtain ⟨⟨x, y⟩, ⟨hx, hy⟩, hm⟩ := hK.exists_isMinOn hne continuous_dist.continuousOn
    have h0 : 0 < dist x y := dist_pos.2 fun e => disjoint_left.1 h hx (e ▸ hy)
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt h0
    refine ⟨n, fun s t hs ht => hn.le.trans ?_⟩
    have h1 : (f s, g t) ∈ (f '' 𝕀) ×ˢ (g '' 𝕀) := ⟨⟨_, hs, rfl⟩, ⟨_, ht, rfl⟩⟩
    exact hm h1
  · rintro ⟨n, hn⟩
    refine disjoint_left.2 ?_
    rintro _ ⟨s, hs, rfl⟩ ⟨t, ht, e⟩
    have hd : ∀ s t : ℝ, s ∈ 𝕀 → t ∈ 𝕀 → 1 / ((n : ℝ) + 1) ≤ dist (f s) (g t) := by
      have hcl : IsClosed {p : ℝ × ℝ | 1 / ((n : ℝ) + 1) ≤ dist (f p.1) (g p.2)} :=
        isClosed_le continuous_const ((ha.comp continuous_fst).dist (hb.comp continuous_snd))
      have hq : closure (Ioo (0 : ℝ) 1 ∩ range ((↑) : ℚ → ℝ)) = 𝕀 := by
        refine Subset.antisymm (closure_minimal (fun x hx => Ioo_subset_Icc_self hx.1) isClosed_Icc) ?_
        show Icc (0 : ℝ) 1 ⊆ _
        rw [← closure_Ioo (zero_ne_one' ℝ)]
        exact closure_minimal ((show Dense (range ((↑) : ℚ → ℝ)) from Rat.denseRange_cast).open_subset_closure_inter isOpen_Ioo)
          isClosed_closure
      have h1 : (Ioo (0 : ℝ) 1 ∩ range ((↑) : ℚ → ℝ)) ×ˢ (Ioo (0 : ℝ) 1 ∩ range ((↑) : ℚ → ℝ)) ⊆
          {p : ℝ × ℝ | 1 / ((n : ℝ) + 1) ≤ dist (f p.1) (g p.2)} := by
        rintro ⟨_, _⟩ ⟨⟨h1, ⟨x, rfl⟩⟩, ⟨h2, ⟨y, rfl⟩⟩⟩
        exact hn x y ⟨h1.1.le, h1.2.le⟩ ⟨h2.1.le, h2.2.le⟩
      have h2 := closure_minimal h1 hcl
      rw [closure_prod_eq, hq] at h2
      exact fun s t hs ht => h2 (show (s, t) ∈ _ from ⟨hs, ht⟩)
    have h1 := hd s t hs ht
    rw [e, dist_self] at h1
    exact absurd h1 (not_le.2 (by positivity))

theorem disjoint_iff (a b : Curve) : Disjoint a.trace b.trace ↔ ∃ n : ℕ, ∀ s t : ℚ, (s : ℝ) ∈ 𝕀 → (t : ℝ) ∈ 𝕀 →
    1 / ((n : ℝ) + 1) ≤ dist (a.run s) (b.run t) :=
  disjoint_aux (N17_2Window.continuous_run a) (N17_2Window.continuous_run b)

theorem measurable_disjoint : MeasurableSet {x : Curve × Curve | Disjoint x.1.trace x.2.trace} := by
  have h1 : {x : Curve × Curve | Disjoint x.1.trace x.2.trace} = ⋃ n : ℕ, ⋂ s : ℚ, ⋂ t : ℚ, ⋂ (_ : (s : ℝ) ∈ 𝕀), ⋂ (_ : (t : ℝ) ∈ 𝕀),
      {x : Curve × Curve | 1 / ((n : ℝ) + 1) ≤ dist (x.1.run s) (x.2.run t)} := by
    ext x
    simp only [mem_ofPred_eq, mem_iUnion, mem_iInter]
    exact disjoint_iff _ _
  rw [h1]
  refine MeasurableSet.iUnion fun n => MeasurableSet.iInter fun s => MeasurableSet.iInter fun t => MeasurableSet.iInter fun _ =>
    MeasurableSet.iInter fun _ => measurableSet_le measurable_const ?_
  exact ((N1_1.measurable_run _).comp measurable_fst).dist ((N1_1.measurable_run _).comp measurable_snd)

/-- The first visit, tested at rational fractions of the time. -/
theorem first_iff (q a c : Curve) : First q a c ↔ q.run (q.firstTime {a.finish}) = a.finish ∧ q.part 0 (q.firstTime {a.finish}) = c ∧
    ∀ r : ℚ, (r : ℝ) ∈ Ico (0 : ℝ) 1 → 0 < q.firstTime {a.finish} → Disjoint (q.part 0 (r * q.firstTime {a.finish})).trace a.trace := by
  have hm := N4_1.firstTime_mem q {a.finish}
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨first_run h1, h2, fun r hr h0 => h3 _ ⟨mul_nonneg hr.1 h0.le, by nlinarith [hr.2]⟩⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨_, hm, h1⟩, h2, fun s hs => ?_⟩
    have h0 : 0 < q.firstTime {a.finish} := hs.1.trans_lt hs.2
    obtain ⟨r, h4, h5⟩ := exists_rat_btwn (show s / q.firstTime {a.finish} < 1 by rw [div_lt_one h0]; exact hs.2)
    have h6 : s < r * q.firstTime {a.finish} := (div_lt_iff₀ h0).1 h4
    have hr : (r : ℝ) ∈ Ico (0 : ℝ) 1 := ⟨(div_nonneg hs.1 h0.le).trans h4.le, h5⟩
    refine (h3 r hr h0).mono_left ?_
    rw [N15_1.trace_part q le_rfl hs.1 (hs.2.le.trans hm.2), N15_1.trace_part q le_rfl (hs.1.trans h6.le) (by nlinarith [hm.2, hr.2, hr.1])]
    exact image_mono (Icc_subset_Icc_right h6.le)

theorem meas_ft : Measurable fun x : Curve × Curve × Curve => x.1.firstTime {x.2.1.finish} := by
  have h1 : Measurable fun x : Curve × Curve × Curve => x.2.1 := measurable_fst.comp measurable_snd
  have h2 : Measurable fun x : Curve × Curve × Curve => (x.2.1, x.1) := h1.prodMk measurable_fst
  have h3 := N15_8Fin.measurable_end.comp h2
  exact h3

theorem meas_rt : Measurable fun x : Curve × ℝ => x.1.run x.2 :=
  (measurable_uncurry_of_continuous_of_measurable (u := fun (t : ℝ) (c : Curve) => c.run t) (fun c => N17_2Window.continuous_run c)
      (fun t => N1_1.measurable_run t)).comp measurable_swap

theorem meas_a1 : MeasurableSet {x : Curve × Curve × Curve | x.1.run (x.1.firstTime {x.2.1.finish}) = x.2.1.finish} := by
  have hf : Measurable fun x : Curve × Curve × Curve => x.2.1.finish := (N1_1.measurable_run 1).comp (measurable_fst.comp measurable_snd)
  have hr' : Measurable fun x : Curve × Curve × Curve => x.1.run (x.1.firstTime {x.2.1.finish}) := meas_rt.comp (measurable_fst.prodMk meas_ft)
  exact measurableSet_eq_fun hr' hf

theorem meas_a2 : MeasurableSet {x : Curve × Curve × Curve | x.1.part 0 (x.1.firstTime {x.2.1.finish}) = x.2.2} := by
  have hp : Measurable fun x : Curve × Curve × Curve => x.1.part 0 (x.1.firstTime {x.2.1.finish}) :=
    CurveMeas.measurable_part.comp (measurable_fst.prodMk (measurable_const.prodMk meas_ft))
  have hs : Measurable fun x : Curve × Curve × Curve => x.2.2 := measurable_snd.comp measurable_snd
  exact measurableSet_eq_fun hp hs

theorem meas_a3 (r : ℝ) : MeasurableSet {x : Curve × Curve × Curve |
    Disjoint (x.1.part 0 (r * x.1.firstTime {x.2.1.finish})).trace x.2.1.trace} := by
  have h1 : Measurable fun x : Curve × Curve × Curve => x.1.part 0 (r * x.1.firstTime {x.2.1.finish}) :=
    CurveMeas.measurable_part.comp (measurable_fst.prodMk (measurable_const.prodMk (meas_ft.const_mul r)))
  have h2 : Measurable fun x : Curve × Curve × Curve => x.2.1 := measurable_fst.comp measurable_snd
  exact measurable_disjoint.preimage (h1.prodMk h2)

theorem measurable_first : MeasurableSet {x : Curve × Curve × Curve | First x.1 x.2.1 x.2.2} := by
  have h0 : MeasurableSet {x : Curve × Curve × Curve | 0 < x.1.firstTime {x.2.1.finish}} := measurableSet_lt measurable_const meas_ft
  have e : {x : Curve × Curve × Curve | First x.1 x.2.1 x.2.2} =
      {x | x.1.run (x.1.firstTime {x.2.1.finish}) = x.2.1.finish} ∩ ({x | x.1.part 0 (x.1.firstTime {x.2.1.finish}) = x.2.2} ∩
        ⋂ r : ℚ, ⋂ (_ : (r : ℝ) ∈ Ico (0 : ℝ) 1), ({x | 0 < x.1.firstTime {x.2.1.finish}}ᶜ ∪
            {x | Disjoint (x.1.part 0 (r * x.1.firstTime {x.2.1.finish})).trace x.2.1.trace})) := by
    ext x
    rw [mem_ofPred_eq, first_iff]
    simp only [mem_inter_iff, mem_ofPred_eq, mem_iInter, mem_union, mem_compl_iff, imp_iff_not_or]
  rw [e]
  exact meas_a1.inter (meas_a2.inter (MeasurableSet.iInter fun r => MeasurableSet.iInter fun _ => h0.compl.union (meas_a3 r)))

/-! ### Images -/

/-- **The part up to a point which is seen once goes over to the image.** -/
theorem through_map {c : Curve} {Φ : SphereMap} (hc : ContinuousOn Φ c.trace) {z : Sph} (hz : z ∈ c.trace)
    (hu : ∀ y ∈ c.trace, Φ y = Φ z → y = z) : ∃ σ : ℝ → ℝ, (Continuous σ ∧ σ 0 = 0 ∧ σ 1 = 1) ∧ Monotone σ ∧ (∀ t ∈ 𝕀, (c.map Φ).run (σ t) = Φ (c.run t)) ∧
      (c.map Φ).firstTime {Φ z} = σ (c.firstTime {z}) ∧ (c.map Φ).through {Φ z} = (c.through {z}).map Φ := by
  have hF : ContinuousOn (Φ ∘ c.run) 𝕀 := hc.comp (N17_2Window.continuous_run c).continuousOn fun t ht => run_mem c ht
  have hm := N4_1.firstTime_mem c {z}
  have hfr := first_run hz
  obtain ⟨σ, h1, h2, h3, h4, h5⟩ : ∃ σ : ℝ → ℝ, Continuous σ ∧ Monotone σ ∧ σ 0 = 0 ∧ σ 1 = 1 ∧ ∀ t ∈ 𝕀, (c.map Φ).run (σ t) = Φ (c.run t) := by
    by_cases h : ∃ x ∈ 𝕀, ∃ y ∈ 𝕀, (Φ ∘ c.run) x ≠ (Φ ∘ c.run) y
    · obtain ⟨σ, hσ⟩ := N43_4Fin.exists_clock hF h
      exact ⟨σ, hσ.cont, hσ.mono, hσ.zero, hσ.one, hσ.run⟩
    · push Not at h
      refine ⟨id, continuous_id, monotone_id, rfl, rfl, fun t ht => ?_⟩
      have h1 : (Curve.ofFun (Φ ∘ c.run)).run t ∈ (Curve.ofFun (Φ ∘ c.run)).trace := ⟨t, ht, rfl⟩
      rw [N5_2.trace_ofFun hF] at h1
      obtain ⟨s, hs, he⟩ := h1
      show (Curve.ofFun (Φ ∘ c.run)).run t = _
      rw [← he]
      exact h s hs t ht
  have hσm : ∀ t ∈ 𝕀, σ t ∈ 𝕀 := fun t ht => ⟨h3 ▸ h2 ht.1, h4 ▸ h2 ht.2⟩
  have hft : (c.map Φ).firstTime {Φ z} = σ (c.firstTime {z}) := by
    refine le_antisymm (N4_1.firstTime_le (hσm _ hm) (by rw [h5 _ hm, hfr]; rfl)) (not_lt.1 fun hlt => ?_)
    have h6 := N4_1.firstTime_mem (c.map Φ) {Φ z}
    obtain ⟨x, hx, hxe⟩ := intermediate_value_Icc zero_le_one h1.continuousOn (show _ ∈ Icc (σ 0) (σ 1) by rw [h3, h4]; exact h6)
    have h7 : Φ z ∈ (c.map Φ).trace := ⟨_, hσm _ hm, by rw [h5 _ hm, hfr]⟩
    have h8 := first_run h7
    rw [← hxe, h5 x hx] at h8
    have h9 := N4_1.firstTime_le hx (show c.run x ∈ ({z} : Set Sph) from hu _ (run_mem c hx) h8)
    exact absurd (h2 h9) (not_le.2 (by rw [hxe]; exact hlt))
  refine ⟨σ, ⟨h1, h3, h4⟩, h2, h5, hft, ?_⟩
  have hsub : Icc 0 (c.firstTime {z}) ⊆ 𝕀 := Icc_subset_Icc le_rfl hm.2
  have h6 : ContinuousOn (fun s => c.run (0 + (c.firstTime {z} - 0) * s)) 𝕀 := ((N17_2Window.continuous_run c).comp (by fun_prop)).continuousOn
  have h7 := part_of (d := c.map Φ) (G := fun t => Φ (c.run t)) hm.1 h1.continuousOn (h2.monotoneOn _) fun t ht => h5 t (hsub ht)
  unfold Curve.through
  rw [hft, ← h3, h7, h3]
  refine (map_ofFun h6 (hc.mono ?_)).symm
  rintro _ ⟨s, hs, rfl⟩
  exact run_mem c (hsub (aff_mem hm.1 hs))

end IGBlueprint.Lib.N47_3Fin
