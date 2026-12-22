import IGBlueprint.Lib.N9_4FinMix
import IGBlueprint.Lib.N9_4FinBn
import IGBlueprint.Lib.N9_4FinMnd
import IGBlueprint.Lib.N6_5FinGerm

/-!
# Node 9.4: the weights at the changed ends are asymptotically independent of the path

`eW_ratio`: paths with the same end stubs have asymptotically equal weights. `mix_ends`: under a law with
trivial end germ the weights are asymptotically independent of every bounded function of the path.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N9_4Fin

open IGBlueprint IGBlueprint.Lib.N7_3Fin

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

/-- The stubs at both ends. -/
def ends (j : ℕ) (c : Curve) : Curve × Curve := stubs (1 / ((j : ℝ) + 1)) (c, c.rev)

theorem ends_pos (j : ℕ) : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity

theorem measurable_ends (j : ℕ) : Measurable (ends j) :=
  ((N6_3.measurable_stub _).comp measurable_id).prodMk
    ((N6_3.measurable_stub _).comp N17_2Rev.continuous_rev.measurable)

theorem ends_anti : Antitone fun j => MeasurableSpace.comap (ends j) inferInstance := by
  intro i j hij
  have h1 : (1 : ℝ) / ((j : ℝ) + 1) ≤ 1 / ((i : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hij)
  have h2 : ends j = stubs (1 / ((j : ℝ) + 1)) ∘ ends i := by
    funext c
    exact Prod.ext (N6_3.stub_stub _ (ends_pos j) h1).symm (N6_3.stub_stub _ (ends_pos j) h1).symm
  have hm : Measurable (stubs (1 / ((j : ℝ) + 1))) :=
    ((N6_3.measurable_stub _).comp measurable_fst).prodMk ((N6_3.measurable_stub _).comp measurable_snd)
  show MeasurableSpace.comap (ends j) inferInstance ≤ MeasurableSpace.comap (ends i) inferInstance
  rw [h2, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono hm.comap_le

/-- Trivial end germs give a zero-one law. -/
theorem zero_one {P : Measure Curve} (h : EndTrivial P) {A : Set Curve}
    (hA : ∀ j, MeasurableSet[MeasurableSpace.comap (ends j) inferInstance] A) : P A = 0 ∨ P A = 1 := by
  have hAm : MeasurableSet A := (measurable_ends 0).comap_le A (hA 0)
  have hT : Measurable fun c : Curve => (c, c.rev) := measurable_id.prodMk N17_2Rev.continuous_rev.measurable
  have hA' : MeasurableSet {q : Curve × Curve | q.1 ∈ A} := hAm.preimage measurable_fst
  have h1 : twoEnds P {q : Curve × Curve | q.1 ∈ A} = P A := Measure.map_apply hT hA'
  rw [← h1]
  refine h _ fun r hr => ?_
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt hr
  obtain ⟨B, hB, hBA⟩ := hA j
  have hm : Measurable (stubs (1 / ((j : ℝ) + 1))) :=
    ((N6_3.measurable_stub _).comp measurable_fst).prodMk ((N6_3.measurable_stub _).comp measurable_snd)
  have h2 : stubs (1 / ((j : ℝ) + 1)) = stubs (1 / ((j : ℝ) + 1)) ∘ stubs r := by
    funext q
    exact Prod.ext (N6_3.stub_stub _ (ends_pos j) hj.le).symm (N6_3.stub_stub _ (ends_pos j) hj.le).symm
  refine ⟨stubs (1 / ((j : ℝ) + 1)) ⁻¹' B, ?_, ?_⟩
  · rw [h2, preimage_comp]
    exact ⟨_, hm hB, rfl⟩
  · refine (ae_map_iff hT.aemeasurable ?_).2 (.of_forall fun c => ?_)
    · exact (hA'.inter (hm hB)).union (hA'.compl.inter (hm hB).compl) |>.congr (by
        ext q; simp only [mem_union, mem_inter_iff, mem_compl_iff, mem_ofPred_eq, mem_preimage]; tauto)
    · show c ∈ A ↔ ends j c ∈ B
      rw [← hBA]; rfl

/-! ### Paths with the same stubs -/

/-- Quotients which tend to one. -/
def R1 (f g : ℕ → ℝ) : Prop := (∀ n, 0 < f n ∧ 0 < g n) ∧ Tendsto (fun n => f n / g n) atTop (𝓝 1)

theorem R1.one : R1 (fun _ => 1) fun _ => 1 := ⟨fun _ => ⟨one_pos, one_pos⟩, by simp⟩

theorem R1.mul {f g f' g' : ℕ → ℝ} (h : R1 f g) (h' : R1 f' g') :
    R1 (fun n => f n * f' n) fun n => g n * g' n := by
  refine ⟨fun n => ⟨mul_pos (h.1 n).1 (h'.1 n).1, mul_pos (h.1 n).2 (h'.1 n).2⟩, ?_⟩
  have := h.2.mul h'.2
  rw [one_mul] at this
  exact this.congr fun n => div_mul_div_comm _ _ _ _

theorem R1.rpow {f g : ℕ → ℝ} (h : R1 f g) (e : ℝ) : R1 (fun n => f n ^ e) fun n => g n ^ e := by
  refine ⟨fun n => ⟨Real.rpow_pos_of_pos (h.1 n).1 _, Real.rpow_pos_of_pos (h.1 n).2 _⟩, ?_⟩
  have := h.2.rpow_const (p := e) (Or.inl one_ne_zero)
  rw [Real.one_rpow] at this
  exact this.congr fun n => Real.div_rpow (h.1 n).1.le (h.1 n).2.le _

theorem R1.cut {f g : ℕ → ℝ} (h : R1 f g) {M : ℝ} (hM : 0 < M) :
    Tendsto (fun n => min (f n) M - min (g n) M) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n => M * |f n / g n - 1|) atTop (𝓝 0) := by
    have := ((h.2.sub_const 1).abs).const_mul M
    simpa using this
  refine squeeze_zero_norm (fun n => ?_) h1
  obtain ⟨hf, hg⟩ := h.1 n
  set r := f n / g n with hr
  have hr0 : 0 < r := div_pos hf hg
  have e : f n = r * g n := (div_mul_cancel₀ _ hg.ne').symm
  have hm0 : 0 < min (g n) M := lt_min hg hM
  have hm1 : min (g n) M ≤ M := min_le_right _ _
  rw [Real.norm_eq_abs, e]
  rcases le_total 1 r with h2 | h2
  · have a1 : min (r * g n) M ≤ r * min (g n) M := by
      rw [mul_min_of_nonneg _ _ hr0.le]
      exact min_le_min_left _ (le_mul_of_one_le_left hM.le h2)
    have a2 : min (g n) M ≤ min (r * g n) M := min_le_min_right _ (le_mul_of_one_le_left hg.le h2)
    rw [abs_of_nonneg (sub_nonneg.2 a2), abs_of_nonneg (sub_nonneg.2 h2)]
    nlinarith
  · have a1 : r * min (g n) M ≤ min (r * g n) M := by
      rw [mul_min_of_nonneg _ _ hr0.le]
      exact min_le_min_left _ (mul_le_of_le_one_left hM.le h2)
    have a2 : min (r * g n) M ≤ min (g n) M := min_le_min_right _ (mul_le_of_le_one_left hg.le h2)
    rw [abs_of_nonpos (sub_nonpos.2 a2), abs_of_nonpos (sub_nonpos.2 h2)]
    nlinarith

theorem same_start {j : ℕ} {c c' : Curve} (hM : Middle c) (hM' : Middle c') (h : ends j c = ends j c') :
    ∀ᶠ p in 𝓝 (pt 0), (p ∈ c.trace → p ∈ c'.trace) ∧ (p ∈ c'.trace → p ∈ c.trace) :=
  (near_same hM.2.1 hM.1.1 (ends_pos j) (congrArg Prod.fst h)).and
    (near_same hM'.2.1 hM'.1.1 (ends_pos j) (congrArg Prod.fst h).symm)

theorem same_end {j : ℕ} {c c' : Curve} (hM : Middle c) (hM' : Middle c') (h : ends j c = ends j c') :
    ∀ᶠ p in 𝓝 pole, (p ∈ c.trace → p ∈ c'.trace) ∧ (p ∈ c'.trace → p ∈ c.trace) := by
  have hs : ∀ {c : Curve}, Middle c → c.rev.start = pole := fun hc => (N6_3.start_rev _).trans hc.1.2.1
  have h1 := near_same (N14_1.simple_rev hM.2.1) (hs hM) (ends_pos j) (congrArg Prod.snd h)
  have h2 := near_same (N14_1.simple_rev hM'.2.1) (hs hM') (ends_pos j) (congrArg Prod.snd h).symm
  simp only [N14_1.trace_rev_eq] at h1 h2
  exact h1.and h2

/-- **Paths with the same end stubs have asymptotically equal weights.** -/
theorem eW_ratio {j : ℕ} {c c' : Curve} (hc : Good c) (hc' : Good c') (h : ends j c = ends j c') (k : ℝ)
    (fb ft : Bool) (s : Side) (u : Wall) {a b : ℕ → ℝ} (ha : ∀ n, 0 < a n) (hb : ∀ n, 0 < b n)
    (la : Tendsto a atTop (𝓝 0)) (lb : Tendsto b atTop atTop) :
    R1 (fun n => eW k fb ft (a n) (b n) s u c) fun n => eW k fb ft (a n) (b n) s u c' := by
  have p1 : ∀ {c : Curve}, Good c → ∀ {t : ℝ}, 0 < t → 0 < sideD c (s.sign * t) := fun hc t ht =>
    (hc.2 s).sideD_pos (ray_mul ht)
  have r1 : R1 (fun n => sideD c (s.sign * a n)) fun n => sideD c' (s.sign * a n) :=
    ⟨fun n => ⟨p1 hc (ha n), p1 hc' (ha n)⟩, ratio_bot hc.1 hc'.1 (hc.2 s) (hc'.2 s) (same_start hc.1 hc'.1 h)
      (fun n => ray_mul (ha n)) (by simpa using la.const_mul s.sign)⟩
  have r2 : R1 (fun n => sideD c (s.sign * b n)) fun n => sideD c' (s.sign * b n) :=
    ⟨fun n => ⟨p1 hc (hb n), p1 hc' (hb n)⟩, ratio_top hc.1 hc'.1 (hc.2 s) (hc'.2 s) (same_end hc.1 hc'.1 h)
      (fun n => ray_mul (hb n)) (lb.congr fun n => by
        rw [abs_mul, N6_5Fin.abs_sign, one_mul, abs_of_pos (hb n)])⟩
  cases fb <;> cases ft <;> simp only [eW, ite_true, ite_false, Bool.false_eq_true]
  · exact R1.one.mul R1.one
  · exact R1.one.mul (r2.rpow _)
  · exact (r1.rpow _).mul R1.one
  · exact (r1.rpow _).mul (r2.rpow _)

/-! ### Asymptotic independence -/

/-- Cut a number at `C` in absolute value. -/
def clp (C x : ℝ) : ℝ := max (-C) (min x C)

theorem clp_le {C : ℝ} (hC : 0 ≤ C) (x : ℝ) : |clp C x| ≤ C :=
  abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩

theorem clp_eq {C x : ℝ} (h : |x| ≤ C) : clp C x = x := by
  rw [abs_le] at h; unfold clp; rw [min_eq_left h.2, max_eq_right h.1]

/-- **Under trivial end germs**, bounded functions determined by the stubs in the limit are asymptotically
independent of the path. -/
theorem mix_ends {P : Measure Curve} [IsProbabilityMeasure P] (hP : EndTrivial P) (hG : ∀ᵐ c ∂P, Good c)
    {F : ℕ → Curve → ℝ} (hF : ∀ n, AEMeasurable (F n) P) {C : ℝ} (hC : ∀ n, ∀ᵐ c ∂P, |F n c| ≤ C)
    (h : ∀ j c c', Good c → Good c' → ends j c = ends j c' →
      Tendsto (fun n => F n c - F n c') atTop (𝓝 0))
    {g : Curve → ℝ} (hg : AEMeasurable g P) {D : ℝ} (hD : ∀ᵐ c ∂P, |g c| ≤ D) :
    Tendsto (fun n => ∫ c, g c * F n c ∂P - (∫ c, g c ∂P) * ∫ c, F n c ∂P) atTop (𝓝 0) := by
  have hC0 : 0 ≤ C := by obtain ⟨c, hc⟩ := (hC 0).exists; exact (abs_nonneg _).trans hc
  have hD0 : 0 ≤ D := by obtain ⟨c, hc⟩ := hD.exists; exact (abs_nonneg _).trans hc
  have hcm : ∀ C : ℝ, Measurable (clp C) := fun C => measurable_const.max (measurable_id.min measurable_const)
  set F' : ℕ → Curve → ℝ := fun n c => clp C ((hF n).mk _ c) with hF'
  set g' : Curve → ℝ := fun c => clp D (hg.mk _ c) with hg'
  have e1 : ∀ᵐ c ∂P, ∀ n, F n c = F' n c := ae_all_iff.2 fun n => by
    filter_upwards [(hF n).ae_eq_mk, hC n] with c h1 h2
    show _ = clp C _
    rw [← h1, clp_eq h2]
  have e2 : ∀ᵐ c ∂P, g c = g' c := by
    filter_upwards [hg.ae_eq_mk, hD] with c h1 h2
    show _ = clp D _
    rw [← h1, clp_eq h2]
  have key := mixing (P := P) (S := ends) measurable_ends ends_anti (fun A hA => zero_one hP hA)
    (F := F') (fun n => (hcm C).comp (hF n).measurable_mk) (C := C) (fun n c => clp_le hC0 _)
    (G := {c | Good c ∧ ∀ n, F n c = F' n c}) (hG.and e1)
    (fun j c hc c' hc' hj => (h j c c' hc.1 hc'.1 hj).congr fun n => by rw [hc.2 n, hc'.2 n])
    (g := g') ((hcm D).comp hg.measurable_mk) (D := D) (fun c => clp_le hD0 _)
  refine key.congr fun n => ?_
  rw [integral_congr_ae (e2.mono fun c hc => hc), integral_congr_ae (e1.mono fun c hc => hc n)]
  congr 1
  exact integral_congr_ae ((e1.and e2).mono fun c hc => by
    show g' c * F' n c = g c * F n c
    rw [hc.1 n, hc.2])

end IGBlueprint.Lib.N9_4Fin
