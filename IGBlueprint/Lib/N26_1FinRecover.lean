import IGBlueprint.Lib.N26_1FinDecide

/-!
# Node 26.1, part 2: divergent capacity recovers the lift

On the event that the capacities of the stopped traces diverge, every index is a measurable function
of the sequence of stopped traces (`recover`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N26_1Fin

open IGBlueprint IGBlueprint.Lib.N22_1Fin LQGMetric LQGMetric.MarkovHarm LQGMetric.MarkovZB

variable {U : Window} {V : ℕ → Window} {p : Seed} {m : ℂ → ℝ}

theorem exists_plateau {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ points U) :
    ∃ g, plateau K U g 1 := by
  obtain ⟨ε, hε, hεU⟩ := hK.exists_cthickening_subset_open U.isOpen hKU
  obtain ⟨χ, -, hχ⟩ := InteractingSLE.Sobolev.exists_cutoff_testOn (D := U) hK.cthickening hεU
  exact ⟨χ, χ.contDiff, χ.hasCompactSupport, χ.tsupport_subset, Metric.thickening ε K,
    Metric.isOpen_thickening, Metric.self_subset_thickening hε K,
    fun z hz => hχ (Metric.thickening_subset_cthickening ε K hz)⟩

/-- The weights of opposite turns at two labels are inverse to each other. -/
theorem wt_flip (hU : properData U m) {K : Set ℂ} {g : ℂ → ℝ} (hK : IsClosed K)
    (hg : plateau K U g 1) (t : ℝ) (M : Fld U) :
    wt U m g (-t) (M + (-t) • plateU U K g) K * wt U m g t M K = 1 := by
  have h1 : plateB m g (M + (-t) • plateU U K g) = plateB m g M + (-t) * capacity U K := by
    set f : zsSub (U : Set ℂ) := ⟨g, zs_plateau hg⟩
    unfold plateB
    rw [show negLap g = negLap f.1 from rfl, asTest_negLap f, capacity_eq hU.1.2 hK hg,
      show plateQ U K g = plateQ U K f.1 from rfl, ← plateU_plate hU.1.1 hU.1.2 hK f]
    show M (cmTestOn f) + (-t) * plateU U K g (cmTestOn f) - regular U m (cmTestOn f) =
      M (cmTestOn f) - regular U m (cmTestOn f) + (-t) * plateU U K g (cmTestOn f)
    ring
  unfold wt
  rw [h1, ← Real.exp_add, ← Real.exp_zero]
  congr 1; ring

theorem wt_pos (g : ℂ → ℝ) (t : ℝ) (M : Fld U) (K : Set ℂ) : 0 < wt U m g t M K := Real.exp_pos _

/-- the pair on one level -/
def level (n : ℕ) (x : MaxPair U) : ExitPair U := (x.1 n, x.2)

theorem stdAe_max {J : Measure (MaxPair U)} (h : ∀ᵐ x ∂J, ∀ n, x.1 n ∈ Good) : StdAe J := by
  have : StandardBorelSpace (Fld U) := LQGMetric.standardBorelSpace_distOn U
  refine ⟨(ℕ → RayPath) × Fld U, inferInstance, inferInstance,
    fun x => (fun n => rayCode (x.1 n), x.2), fun s => (fun n => rayDecode (s.1 n), s.2), ?_, ?_, ?_⟩
  · exact (measurable_pi_iff.2 fun n =>
      measurable_rayCode.comp ((measurable_pi_apply n).comp measurable_fst)).prodMk measurable_snd
  · exact (measurable_pi_iff.2 fun n =>
      measurable_rayDecode.comp ((measurable_pi_apply n).comp measurable_fst)).prodMk measurable_snd
  · filter_upwards [h] with x hx
    exact Prod.ext (funext fun n => rayDecode_rayCode (hx n)) rfl

/-- **One index is read from the traces.** -/
theorem recover_one (hU : properData U m) (hq : 0 < p.q) (hr : 0 < p.r) (hV : Exhausts U V)
    (hE : ∀ i, ExitPrescription p m (V i) (exitJoint p m (V i) U))
    (hQ : ∀ i, UniqueExit p U m (V i))
    (hP : ∀ i, ∀ᵐ x ∂exitJoint p m (V i) U, x.1.passiveTo (x.1.exitTime (V i)))
    {J : Measure (MaxPair U)} (hJ : Maximal p U m V J) (i : ℕ) :
    ∃ f : OpenPath → ℤ, Measurable f ∧
      ∀ᵐ y ∂J.restrict {y | divergent U fun n => (y.1 n).exitPath (V n)},
        (y.1 i).index ((y.1 i).exitTime (V i)) = f fun n => (y.1 n).exitPath (V n) := by
  have hprob := hJ.1
  have hlev : ∀ n, AEMeasurable (level (U := U) n) J := fun n => (hJ.2.2 n).1
  have hmap : ∀ n, J.map (level n) = exitJoint p m (V n) U := fun n => (hJ.2.2 n).2
  have lift : ∀ n {q : ExitPair U → Prop}, (∀ᵐ x ∂exitJoint p m (V n) U, q x) →
      ∀ᵐ y ∂J, q (level n y) := fun n q h => by
    rw [← hmap n] at h; exact ae_of_ae_map (hlev n) h
  have hmono := exhausts_mono hV
  have h0 : ∀ n, (0 : ℂ) ∈ points (V n) := fun n => (hV.1 n).1.1
  have hadm : ∀ᵐ y ∂J, ∀ n, Adm p (V n) (y.1 n) :=
    ae_all_iff.2 fun n => lift n (q := fun x => Adm p (V n) x.1) (ae_adm (hE n))
  -- the plateaus and the conditional means
  choose g hg using fun n => exists_plateau (U := U) (hV.1 n).1.2.2.1 (hV.1 n).1.2.2.2
  have hlab : ∀ n, i ≤ n → Label (V n) (exitJoint p m (V n) U) (fun e => e.exitTime (V n))
      fun e => e.index (e.exitTime (V i)) := fun n hn =>
    label_exit (hV.1 n).1 (hE n) (h0 i) (hmono hn)
  have hbase : ∀ n, ∃ gM : Curve × ℤ → Fld U, i ≤ n → (Measurable gM ∧
      GreenGiven (exitJoint p m (V n) U) (readSigma (exitJoint p m (V n) U)
        fun x => (x.1.exitPath (V n), x.1.index (x.1.exitTime (V i)))) Prod.snd
        (fun x => gM (x.1.exitPath (V n), x.1.index (x.1.exitTime (V i))))
        (fun x => points U \ (x.1.exitPath (V n)).finiteTrace) ∧
      ∀ d : ℤ, ∀ᵐ x ∂exitJoint p m (V n) U,
        gM (x.1.exitPath (V n), x.1.index (x.1.exitTime (V i)) + d) =
          gM (x.1.exitPath (V n), x.1.index (x.1.exitTime (V i))) +
            (d * p.r) • plateU U (x.1.exitPath (V n)).finiteTrace (g n)) := fun n => by
    by_cases hn : i ≤ n
    · obtain ⟨gM, a1, a2, a3⟩ := base hU (hV.1 n).1 hq (hE n) (hQ n) (hP n) (hlab n hn)
      exact ⟨gM, fun _ => ⟨a1, a2, a3 (g n) (hg n)⟩⟩
    · exact ⟨fun _ => 0, fun h => absurd h hn⟩
  choose gM hgM using hbase
  -- the capacities and weights
  set c : ℕ → MaxPair U → ℝ := fun n y => capacity U ((y.1 n).exitPath (V n)).finiteTrace with hc
  set W : ℤ → ℕ → MaxPair U → ℝ := fun d n y => wt U m (g n) (-(d * p.r))
    (gM n ((y.1 n).exitPath (V n), (y.1 n).index ((y.1 n).exitTime (V i))))
    ((y.1 n).exitPath (V n)).finiteTrace with hW
  have hplate : ∀ n, i ≤ n → ∀ᵐ x ∂exitJoint p m (V n) U,
      IsClosed (x.1.exitPath (V n)).finiteTrace ∧
        plateau (x.1.exitPath (V n)).finiteTrace U (g n) 1 := fun n hn =>
    ae_plate (hV.1 n).1 (hE n) (hlab n hn) (hg n)
  have hcm : ∀ n, i ≤ n → AEMeasurable (c n) J := fun n hn => by
    have h1 := aemeasurable_capacity hU (hE n).1 (N21_3.readSigma_le _ _)
      (⟨g n, zs_plateau (hg n)⟩ : zsSub (U : Set ℂ)) (hplate n hn) (hgM n hn).2.1
    rw [← hmap n] at h1
    exact h1.comp_aemeasurable (hlev n)
  have htail : ∀ d : ℤ, d ≠ 0 → ∀ n, i ≤ n → ∀ C : ℝ, 0 ≤ C →
      J {y | 1 ≤ W d n y ∧ C ≤ c n y} ≤ ENNReal.ofReal (Real.exp (-((d * p.r) ^ 2 / 8 * C))) := by
    intro d _ n hn C _
    have h1 := tail_bound hU (hE n).1 (N21_3.readSigma_le _ _)
      (⟨g n, zs_plateau (hg n)⟩ : zsSub (U : Set ℂ)) (hplate n hn) (hgM n hn).2.1
      (-(d * p.r) / 2) C
    rw [show 2 * (-(d * p.r) / 2) = -(d * p.r) by ring,
      show (-(d * p.r) / 2) ^ 2 / 2 = (d * p.r) ^ 2 / 8 by ring, ← hmap n] at h1
    exact (Measure.le_map_apply (hlev n) _).trans h1
  obtain ⟨hDn, φ, hφ, hdec⟩ := decide i hcm (W := W) (δ := fun d => (d * p.r) ^ 2 / 8)
    (fun d hd => by
      have : (d : ℝ) * p.r ≠ 0 := mul_ne_zero (Int.cast_ne_zero.2 hd) hr.ne'
      positivity) htail
  -- the labels on all levels agree
  have hsame : ∀ᵐ y ∂J, ∀ n, i ≤ n → (y.1 n).index ((y.1 n).exitTime (V i)) =
      (y.1 i).index ((y.1 i).exitTime (V i)) := by
    filter_upwards [hJ.2.1, hadm] with y h1 h2 n hn
    have h3 := consistent_read hV h1 h2 hn
    have h4 := (h2 n).exitTime_restrict (h0 i) (hmono hn)
    rw [← h3, h4]
    exact index_congr ((SamePast.absolute (y.1 n) _).U (mem_Iic.2 le_rfl))
  set D : Set (MaxPair U) := {y | divergent U fun n => (y.1 n).exitPath (V n)} with hD
  have hDn' : NullMeasurableSet D J := hDn
  set Z : MaxPair U → OpenPath := fun y n => (y.1 n).exitPath (V n) with hZ
  have hZm : AEMeasurable Z J := by
    refine aemeasurable_pi_iff.2 fun n => ?_
    have hn : Label (V n) (exitJoint p m (V n) U) (fun e => e.exitTime (V n))
        fun e => e.index (e.exitTime (V n)) := label_exit (hV.1 n).1 (hE n) (h0 n) Subset.rfl
    have h1 := aemeasurable_prefix (hE n) hn
    rw [← hmap n] at h1
    exact h1.comp_aemeasurable (hlev n)
  have hNm : AEMeasurable (fun y : MaxPair U => (y.1 i).index ((y.1 i).exitTime (V i))) J := by
    have h1 := aemeasurable_label (hlab i le_rfl)
    rw [← hmap i] at h1
    exact h1.comp_aemeasurable (hlev i)
  set E : Set (MaxPair U) := {y | (∀ n, i ≤ n → (y.1 n).index ((y.1 n).exitTime (V i)) =
      (y.1 i).index ((y.1 i).exitTime (V i))) ∧
    (∀ n, i ≤ n → IsClosed ((y.1 n).exitPath (V n)).finiteTrace ∧
      plateau ((y.1 n).exitPath (V n)).finiteTrace U (g n) 1) ∧
    (∀ n, i ≤ n → ∀ d : ℤ,
      gM n ((y.1 n).exitPath (V n), (y.1 n).index ((y.1 n).exitTime (V i)) + d) =
        gM n ((y.1 n).exitPath (V n), (y.1 n).index ((y.1 n).exitTime (V i))) +
          (d * p.r) • plateU U ((y.1 n).exitPath (V n)).finiteTrace (g n)) ∧
    ∀ d, d ≠ 0 → ∀ᶠ k in atTop, W d (φ k) y < 1} with hEdef
  have hEae : ∀ᵐ y ∂J.restrict D, y ∈ E := by
    refine (ae_restrict_iff'₀ hDn').2 ?_
    have e1 : ∀ᵐ y ∂J, ∀ n, i ≤ n → IsClosed ((y.1 n).exitPath (V n)).finiteTrace ∧
        plateau ((y.1 n).exitPath (V n)).finiteTrace U (g n) 1 := ae_all_iff.2 fun n => by
      by_cases hn : i ≤ n
      · exact (lift n (hplate n hn)).mono fun y hy _ => hy
      · exact ae_of_all _ fun _ h => absurd h hn
    have e2 : ∀ᵐ y ∂J, ∀ n, i ≤ n → ∀ d : ℤ,
        gM n ((y.1 n).exitPath (V n), (y.1 n).index ((y.1 n).exitTime (V i)) + d) =
          gM n ((y.1 n).exitPath (V n), (y.1 n).index ((y.1 n).exitTime (V i))) +
            (d * p.r) • plateU U ((y.1 n).exitPath (V n)).finiteTrace (g n) :=
      ae_all_iff.2 fun n => by
        by_cases hn : i ≤ n
        · exact (lift n (ae_all_iff.2 (hgM n hn).2.2)).mono fun y hy _ => hy
        · exact ae_of_all _ fun _ h => absurd h hn
    filter_upwards [hsame, e1, e2, hdec] with y a1 a2 a3 a4 hy
    exact ⟨a1, a2, a3, a4 hy⟩
  have hstd : StdAe (J.restrict D) :=
    stdAe_max (ae_restrict_of_ae (hadm.mono fun y hy n => (hy n).good))
  obtain ⟨f, hf, hfE⟩ := inj_factor hstd hZm.restrict hNm.restrict (c := id) (d := id)
    measurable_id measurable_id (ae_of_all _ fun _ => rfl) hEae (by
      intro x hx y hy hxy
      by_contra hne
      set k := (x.1 i).index ((x.1 i).exitTime (V i)) with hk
      set l := (y.1 i).index ((y.1 i).exitTime (V i)) with hl
      have hd : l - k ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
      obtain ⟨a, h1, h2⟩ := ((hx.2.2.2 (l - k) hd).and
        (hy.2.2.2 (-(l - k)) (neg_ne_zero.2 hd))).exists
      have hn := hφ a
      set n := φ a
      have hz : (x.1 n).exitPath (V n) = (y.1 n).exitPath (V n) := congrFun hxy n
      have h3 := hy.2.2.1 n hn (-(l - k))
      have h4 := hy.2.1 n hn
      simp only [hW] at h1 h2
      rw [hx.1 n hn, ← hk, hz] at h1
      rw [hy.1 n hn, ← hl] at h2 h3
      rw [show l + -(l - k) = k by ring] at h3
      rw [h3] at h1
      have h5 := wt_flip hU h4.1 h4.2 (((l - k : ℤ) : ℝ) * p.r)
        (gM n ((y.1 n).exitPath (V n), l))
      have e1 : ((-(l - k) : ℤ) : ℝ) * p.r = -(((l - k : ℤ) : ℝ) * p.r) := by push_cast; ring
      rw [e1] at h1
      rw [e1, neg_neg] at h2
      have p1 := wt_pos (m := m) (g n) (-(((l - k : ℤ) : ℝ) * p.r))
        (gM n ((y.1 n).exitPath (V n), l) + (-(((l - k : ℤ) : ℝ) * p.r)) •
          plateU U ((y.1 n).exitPath (V n)).finiteTrace (g n)) ((y.1 n).exitPath (V n)).finiteTrace
      have p2 := wt_pos (m := m) (g n) (((l - k : ℤ) : ℝ) * p.r)
        (gM n ((y.1 n).exitPath (V n), l)) ((y.1 n).exitPath (V n)).finiteTrace
      have := mul_lt_mul'' h1 h2 p1.le p2.le
      rw [h5, one_mul] at this
      exact lt_irrefl _ this)
  exact ⟨f, hf, hfE⟩

/-- **Divergent capacity recovers all indices.** -/
theorem recover (hU : properData U m) (hq : 0 < p.q) (hr : 0 < p.r) (hV : Exhausts U V)
    (hE : ∀ i, ExitPrescription p m (V i) (exitJoint p m (V i) U))
    (hQ : ∀ i, UniqueExit p U m (V i))
    (hP : ∀ i, ∀ᵐ x ∂exitJoint p m (V i) U, x.1.passiveTo (x.1.exitTime (V i)))
    {J : Measure (MaxPair U)} (hJ : Maximal p U m V J) :
    Recovers (J.restrict {y | divergent U fun n => (y.1 n).exitPath (V n)})
      (fun y n => (y.1 n).exitPath (V n)) fun y i => (y.1 i).index ((y.1 i).exitTime (V i)) := by
  choose f hf hfe using recover_one hU hq hr hV hE hQ hP hJ
  refine ⟨?_, fun z i => f i z, measurable_pi_iff.2 hf, ?_⟩
  · refine (aemeasurable_pi_iff.2 fun n => ?_ : AEMeasurable _ J).restrict
    have hn : Label (V n) (exitJoint p m (V n) U) (fun e => e.exitTime (V n))
        fun e => e.index (e.exitTime (V n)) :=
      label_exit (hV.1 n).1 (hE n) (hV.1 n).1.1 Subset.rfl
    have h1 := aemeasurable_prefix (hE n) hn
    rw [← (hJ.2.2 n).2] at h1
    exact h1.comp_aemeasurable (hJ.2.2 n).1
  · filter_upwards [ae_all_iff.2 hfe] with y hy
    exact funext fun i => (hy i).symm

end IGBlueprint.Lib.N26_1Fin
