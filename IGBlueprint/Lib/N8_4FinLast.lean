import IGBlueprint.Lib.N8_4FinFst
import IGBlueprint.Lib.N8_1FinWeak

/-!
# Node 8.4: the first piece costs one step

`fst_low`: the values of the double pass along the wall with changed bottom displacement at `a j` bound,
in the limit `a j → 0`, those along the wall itself. `bottom_lower`: the same for the means.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N8_4Fin

open IGBlueprint IGBlueprint.Lib.N8_1Fin

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

variable {k : ℝ} {s : Side} {u : Wall} {g : Curve → ℝ≥0∞} {a : ℕ → ℝ}

theorem fst_low (hk : ordinary k) (hF : ∀ s, AeFit k s) (hg : Continuous g) (hβ : u.bottom < 0)
    (ha : ∀ j, 0 < a j ∧ ∀ m ∈ u.steps, a j < m.1) (ha0 : Tendsto a atTop (𝓝 0)) (hD : Dbl k s u)
    (hDv : ∀ j, Dbl k s (u.changeBottom (a j))) (n m : ℕ) :
    W k s g n m u ≤ liminf (fun j => W k s g (n + 1) (1 + m) (u.changeBottom (a j))) atTop := by
  have hu := hD.valid
  have hv := fun j => (hDv j).valid
  have hr : ∀ j, (passWord k s (u.changeBottom (a j))).ready := fun j =>
    (pw_ready hk s (hv j)).2 (by show 0 < -u.bottom; linarith)
  have hP : IsProbabilityMeasure (chordal k (tw k s u.bottom 1)) :=
    StageLaw.isProbabilityMeasure_chordal hk.1 (tw_ready hk s hβ one_pos).1
  have e1 : W k s g n m u = ∫⁻ _, W k s g n m u ∂chordal k (tw k s u.bottom 1) := by
    rw [lintegral_const, measure_univ, mul_one]
  have e2 : ∀ j, W k s g (n + 1) (1 + m) (u.changeBottom (a j)) =
      ∫⁻ c, outS (Ψ k s g (1 + m) (u.changeBottom (a j)))
        (val k s (Ψ k s g (1 + m) (u.changeBottom (a j))) n) (ini k s (u.changeBottom (a j)))
        (rdr k (passWord k s (u.changeBottom (a j))) c) ∂chordal k (passWord k s (u.changeBottom (a j))) :=
    fun j => by
      show val k s _ (n + 1) _ = _
      rw [val, ite_eq_left (show (ini k s (u.changeBottom (a j))).2.1.ready from hr j)]
      rfl
  obtain ⟨J, hJ, hJl⟩ := one_cp hk s hu hβ ha ha0
  have hgv := fun j => (up_value hk (hDv j) hg (n + 1) (1 + m)).2
  have hgj := fun j => (hgv j).2.1 (hr j)
  have hfj := fun j => ae_fit (hF s) hk (inv_ini (k := k) (s := s) (hv j)) (hr j)
  rw [e1]
  simp only [e2]
  refine coupled_low hJ (B := fun _ j => {p | p.1.map (dilation (a j)) ≠ p.2}) (fun _ => hJl)
    (fun j => (hgj j).1) (fun j => (hfj j).and (hgj j).2) ?_
  filter_upwards [die_fit hk s hβ] with c hc ms hms c' hgs hBs
  obtain ⟨hcp, hcF, hcf, hl⟩ := hc
  obtain ⟨M, hM⟩ := eventually_atTop.1 (hBs 0)
  have hMt : Tendsto (fun i => ms (i + M)) atTop atTop := hms.comp (tendsto_add_atTop_nat M)
  rw [← liminf_nat_add _ M]
  set b : ℕ → Stage := fun i => rdr k (passWord k s (u.changeBottom (a (ms (i + M))))) (c' (i + M)) with hb
  set d : ℕ → ℝ≥0 := fun i => ⟨a (ms (i + M)), (ha _).1.le⟩ with hd
  have hd0 : ∀ i, 0 < d i := fun i => (ha (ms (i + M))).1
  have hbp : ∀ i, (b i).path = (rdr k (tw k s u.bottom 1) c).path.map (dilation (d i)) := fun i => by
    rw [show (b i).path = c' (i + M) from (hgs (i + M)).1.1, hcp]
    exact (not_not.1 (hM (i + M) (Nat.le_add_left _ _))).symm
  have hbf : ∀ i, N7_3Fin.Fit s (passWord k s (u.changeBottom (d i))) (b i) := fun i => (hgs (i + M)).1.2.2
  have hbs : ∀ i, Scaled (d i) (rdr k (tw k s u.bottom 1) c) (b i) := fun i =>
    scaled_of_path hcF (hgs (i + M)).1.2.1 (hd0 i) (hbp i)
  have hbl : ∀ i, (b i).life ≠ ⊤ := fun i => scaled_life hl (hbs i)
  have h1 := fst_ur hk hu hβ hcf hl hd0 (ha0.comp hMt) (fun i => (ha _).2) hbf hbs hbp
  have h2 := up_low hk hF hg m (us := fun i => u.changeBottom (d i)) hβ n h1
    (fun i => inv_act (inv_ini (hv _)) (hbf i) (hbl i)) (inv_ini hu)
    (fun i => (hgs (i + M)).2.2 (hbl i)) (up_value hk hD hg n m).2
  refine h2.trans (le_of_eq (congrArg (fun f => liminf f atTop) (funext fun i => ?_)))
  show _ = outS _ _ _ (b i)
  unfold outS
  rw [ite_eq_right (hbl i)]
  rfl

/-- **The means are lower semicontinuous under the change of the bottom displacement.** -/
theorem bottom_lower (hk : ordinary k) (hF : ∀ s, AeFit k s) (hg : Continuous g) (hβ : u.bottom < 0)
    (ha : ∀ j, 0 < a j ∧ ∀ m ∈ u.steps, a j < m.1) (ha0 : Tendsto a atTop (𝓝 0)) (hD : Dbl k s u)
    (hDv : ∀ j, Dbl k s (u.changeBottom (a j))) {c : ℝ≥0∞} (hc : c < E k s g u) :
    ∀ᶠ j in atTop, c < E k s g (u.changeBottom (a j)) := by
  obtain ⟨n, m, h1⟩ := reach hk hD hg hc
  filter_upwards [eventually_lt_of_lt_liminf (h1.trans_le (fst_low hk hF hg hβ ha ha0 hD hDv n m))]
    with j hj
  exact hj.trans_le (N8_1Fin.low hk (hDv j) hg _ _)

/-- **The direct laws converge.** -/
theorem bottom_tendsto (H : ∀ u : Wall, u.valid → Base k s u) (hk : ordinary k) (hu : u.valid)
    (hβ : u.bottom < 0) (ha : ∀ j, 0 < a j ∧ ∀ m ∈ u.steps, a j < m.1) (ha0 : Tendsto a atTop (𝓝 0))
    {f : Curve → ℝ} (hf : Continuous f) {C : ℝ} (hC : ∀ c, |f c| ≤ C) :
    Tendsto (fun j => ∫ c, f c ∂dirLaw k s (u.changeBottom (a j))) atTop
      (𝓝 (∫ c, f c ∂dirLaw k s u)) := by
  have hD : Dbl k s u := dbl_of (H u hu)
  have hDv : ∀ j, Dbl k s (u.changeBottom (a j)) := fun j =>
    dbl_of (H _ (cb_valid hu (ha j).1 (ha j).2))
  have := dirLaw_prob hD
  have := fun j => dirLaw_prob (hDv j)
  refine weak_of_lower (fun g hg M hM hgM c hc => ?_) hf hC
  rw [dirLaw_test hD hg] at hc
  filter_upwards [bottom_lower hk (fun s => aeFit hk s) hg hβ ha ha0 hD hDv hc] with j hj
  rwa [dirLaw_test (hDv j) hg]

theorem mv_bottom (T : ℝ → ℝ) (u : Wall) (b : ℝ) :
    mvU T (u.changeBottom b) = (mvU T u).changeBottom (T b) := rfl

/-- **Changing the bottom displacement**, on either side. -/
theorem shield_bottom (H : ∀ u : Wall, u.valid → Base k s u) (hk : ordinary k) {M : Curve} (hM : Middle M)
    (hu : u.valid) (hβ : u.bottom < 0) (ha : ∀ j, 0 < a j ∧ ∀ m ∈ u.steps, a j < m.1)
    (ha0 : Tendsto a atTop (𝓝 0)) : u.shieldLimit (fun j => u.changeBottom (a j)) k s M := by
  intro f hf ⟨C, hC⟩
  obtain ⟨T, h0, hT⟩ := inSide_eq_mv hM s
  have h1 := N9_3Fin.middle_side1 hM s.opp
  have e : s.opp.opp = s := by cases s <;> rfl
  rw [e] at h1
  have hcc := h1.emb.cont
  have hfc : Continuous ((incident M s.sign).chart ∘ fold) :=
    hcc.comp_continuous continuous_fold fold_mem
  have hh : Continuous fun d : Curve => (d.rev.map ((incident M s.sign).chart ∘ fold)).rev :=
    continuous_shield.comp ((N17_2Chart.continuous_mapCurve hfc).comp continuous_shield)
  have hf' := cont_of_fd hf
  have key : ∀ w : Wall, w.valid → ∫ d, f d ∂shieldLaw k s w M =
      ∫ d, f ((d.rev.map ((incident M s.sign).chart ∘ fold)).rev) ∂dirLaw k s (mvU T w) := fun w hw => by
    rw [shieldLaw_eq H h0 hT hcc hw, integral_map hh.measurable.aemeasurable
      hf'.measurable.aestronglyMeasurable]
  simp only [key _ (cb_valid hu (ha _).1 (ha _).2), key u hu, mv_bottom]
  refine bottom_tendsto H hk (mvU_valid h0 hu) hβ (fun j => ⟨?_, fun m hm => ?_⟩) ?_ (hf'.comp hh)
    fun d => hC _
  · rw [← h0]
    exact T.lt_iff_lt.2 (ha j).1
  · obtain ⟨m', hm', rfl⟩ := List.mem_map.1 hm
    exact T.lt_iff_lt.2 ((ha j).2 m' hm')
  · have := (T.continuous.tendsto 0).comp ha0
    rwa [h0] at this

end IGBlueprint.Lib.N8_4Fin
