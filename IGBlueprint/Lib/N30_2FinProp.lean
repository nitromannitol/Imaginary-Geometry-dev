import IGBlueprint.Lib.N30_2FinAeFine
import IGBlueprint.Lib.N30_2FinCode
import IGBlueprint.Lib.N30_2PairRecovery
import IGBlueprint.Lib.N30_2ProperGermRecovery

/-!
# Node 30.2: the read-off of the mean in a proper window
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace
open scoped Real ENNReal

namespace IGBlueprint.Lib.N30_2Fin

open IGBlueprint N22_1Fin N25_1Fin LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm

/-- A harmonic distribution vanishes on Laplacians of tests in the domain. -/
theorem HD.lap {U : Window} {T : Fld U} {A : Set ℂ} (hA : IsOpen A) (hT : HarmonicDist T A)
    (f : zsSub (U : Set ℂ)) (hf : tsupport f.1 ⊆ A) : T (cmTestOn f) = 0 := by
  obtain ⟨g, hg, hr⟩ := hT
  rw [hr _ ((tsupport_cmTest_subset f.2).trans hf)]
  exact LQGMetric.HarmLoc.integral_mul_cmTest_of_harmonic hA hg (zsTest f.2) hf

theorem HD.regular {U : Window} {m : ℂ → ℝ} (hm : Harmonic (points U) m) : HarmonicDist (regular U m) (points U) :=
  ⟨m, hm, fun φ _ => N25_2.regular_apply ((show ContinuousOn m (points U) from
    fun w hw => (hm w hw).1.continuousAt.continuousWithinAt).locallyIntegrableOn U.isOpen.measurableSet) φ⟩

/-- A record has a version measurable for its σ-algebra. -/
theorem meas_mk {Ω H S : Type} [MeasurableSpace Ω] [MeasurableSpace H] [MeasurableSpace S] {P : Measure Ω} {R : Ω → H}
    (hR : AEMeasurable R P) {c : H → S} (hc : Measurable c) : Measurable[readSigma P R] fun x => c (hR.mk R x) := by
  intro B hB
  refine meas_read (hR.measurable_mk (hc hB)) (hc hB) ?_
  filter_upwards [hR.ae_eq_mk] with x hx
  simp only [mem_preimage, hx]

variable {n m : ℕ} [NeZero n] {d : Survey n} {Ω : Type}

/-- **The mean is read from the record, proper window.** -/
theorem read_proper {G : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (hP : StdAe P) (hb : d.b.gauge = .absolute) (hU : Greenian d.b.U) (hUt : d.b.U ≠ ⊤)
    (hm : Harmonic (points d.b.U) d.b.m) (hUc : IsConnected (points d.b.U)) {h M : Ω → Fld d.b.U}
    {γ : Ω → Fin n → Ray} {s : Ω → Schedule n m} {A : Ω → Window} (hh : HasLawOn P h d.b.law) (hG : G ≤ mΩ)
    (hR : AEMeasurable (fun x => Schedule.record d.b.U d.z (γ x) (s x) .all) P)
    (hRG : (letI := mΩ; readSigma P fun x => Schedule.record d.b.U d.z (γ x) (s x) .all) ≤ G)
    (hSM : letI := mΩ; SplitMean d.b P G h A M) (hA : ∀ᵐ x ∂P, A x ≤ d.b.U)
    {f : Fin n → ℚ → ℕ → Reports n → Fld d.b.U} {μ : Ω → Fin n → ℚ → ℕ → Fld d.b.U}
    (hF : ∀ᵐ x ∂P, Fine d f (μ x) (γ x) (s x) (M x)) :
    letI := mΩ; Recovers P (fun x => Schedule.record d.b.U d.z (γ x) (s x) .all) M := by
  set R := fun x => Schedule.record d.b.U d.z (γ x) (s x) .all with hRdef
  obtain ⟨S, _, _, c, dc, hc, hdc, hcd⟩ := std_rec (n := n) (m := m)
  have : StandardBorelSpace (Fld d.b.U) := LQGMetric.standardBorelSpace_distOn d.b.U
  have : Nonempty (Fld d.b.U) := ⟨0⟩
  -- the centred field and mean
  have hh' : HasLawOn P h (gffLaw d.b.U d.b.m) := by
    have e : d.b.law = gffLaw d.b.U d.b.m := ite_eq_right hUt
    exact e ▸ hh
  have hg := gff_mk hU hm hh'
  set h₀ := hh'.1.mk h
  have hSM' : letI := mΩ; SplitMean d.b P G h₀ A M := splitMean_congr (mΩ := mΩ) (G := G) hh'.1.ae_eq_mk.symm hSM
  have hml : LocallyIntegrableOn d.b.m (points d.b.U) :=
    (show ContinuousOn d.b.m (points d.b.U) from
      fun w hw => (hm w hw).1.continuousAt.continuousWithinAt).locallyIntegrableOn d.b.U.isOpen.measurableSet
  have hz₀ := ((N25_2.gff_iff hml).1 hg).2.2
  obtain ⟨Mc, hMc, hMe⟩ := N30_2ProperGermRecovery.exists_centered_mean_version hb hSM'
  have hmean := N30_2ProperGermRecovery.centered_split_mean_eval hb hU.2 hm hG hA hg hSM' hMe
  -- the coded record
  let R' : Ω → S := fun x => c (hR.mk R x)
  have hR' : Measurable[G] R' := fun B hB => hRG _ (meas_mk hR hc hB)
  let K : S → Set ℂ := fun σ => recK d.b.U d.z m (dc σ)
  let good : Ω → Prop := fun x => Fine d f (μ x) (γ x) (s x) (M x) ∧ hR.mk R x = R x ∧ Mc x = M x - regular d.b.U d.b.m
  have hgood : ∀ᵐ x ∂P, good x := by
    filter_upwards [hF, hR.ae_eq_mk, hMe] with x h1 h2 h3 using ⟨h1, h2.symm, h3⟩
  have hdR : ∀ x, good x → dc (R' x) = R x := fun x hx => by
    show dc (c (hR.mk R x)) = R x
    rw [hx.2.1]; exact hcd _ hx.1.rec_mem
  have hKx : ∀ x, good x → K (R' x) = cutSet d (γ x) (s x) := fun x hx => by
    show recK d.b.U d.z m (dc (R' x)) = _
    rw [hdR x hx]; exact hx.1.recK_eq
  -- two histories with the same record
  let H : Ω → Fld d.b.U × Fld d.b.U := fun x => (h₀ x - regular d.b.U d.b.m, Mc x)
  have hh₀ : Measurable fun x => h₀ x - regular d.b.U d.b.m := by
    simp only [sub_eq_add_neg]
    exact (N4_1.measurable_add_const (-regular d.b.U d.b.m)).comp hg.2.1
  have hHm : AEMeasurable H P := (hh₀.prodMk (hMc.mono hG le_rfl)).aemeasurable
  have hRm : AEMeasurable R' P := (hR'.mono hG le_rfl).aemeasurable
  let q : S × (Fld d.b.U × Fld d.b.U) → Prop := fun t => ∃ x, good x ∧ (R' x, H x) = t
  have hq : ∀ᵐ t ∂P.map (fun x => (R' x, H x)), q t :=
    N26_1Fin.ae_push hP (hRm.prodMk hHm) (hgood.mono fun x hx => ⟨x, hx, rfl⟩)
  have hq1 : ∀ᵐ p ∂N30_2PairLaw.pairedLaw P R' H, q (p.1, p.2.1) := by
    refine ae_of_ae_map (f := fun p : S × ((Fld d.b.U × Fld d.b.U) × (Fld d.b.U × Fld d.b.U)) => (p.1, p.2.1))
      (by fun_prop) ?_
    rw [N30_2PairLaw.pairedLaw_fst hRm hHm]
    exact hq
  have hq2 : ∀ᵐ p ∂N30_2PairLaw.pairedLaw P R' H, q (p.1, p.2.2) := by
    refine ae_of_ae_map (f := fun p : S × ((Fld d.b.U × Fld d.b.U) × (Fld d.b.U × Fld d.b.U)) => (p.1, p.2.2))
      (by fun_prop) ?_
    rw [N30_2PairLaw.pairedLaw_snd hRm hHm]
    exact hq
  have hpair : ∀ᵐ p ∂N30_2PairLaw.pairedLaw P R' H, ∃ x₁ x₂, good x₁ ∧ good x₂ ∧ R' x₁ = p.1 ∧ R x₁ = R x₂ ∧
      p.2.1.2 - p.2.2.2 = M x₁ - M x₂ ∧ K p.1 = cutSet d (γ x₁) (s x₁) := by
    filter_upwards [hq1, hq2] with p ⟨x₁, g1, e1⟩ ⟨x₂, g2, e2⟩
    have a1 : R' x₁ = p.1 := congrArg Prod.fst e1
    have a2 : R' x₂ = p.1 := congrArg Prod.fst e2
    have b1 : Mc x₁ = p.2.1.2 := congrArg (fun t => t.2.2) e1
    have b2 : Mc x₂ = p.2.2.2 := congrArg (fun t => t.2.2) e2
    refine ⟨x₁, x₂, g1, g2, a1, ?_, ?_, ?_⟩
    · rw [← hdR x₁ g1, ← hdR x₂ g2, a1, a2]
    · rw [← b1, ← b2, g1.2.2, g2.2.2, sub_sub_sub_cancel_right]
    · rw [← a1]; exact hKx x₁ g1
  have hrel : ∀ (γ : Fin n → Ray) (s : Schedule n m) (N : Fld d.b.U), rel d γ s N = N := fun γ s N => by
    have : ref d γ s = 0 := by simp only [ref, Request.origin, hUt, ite_false]
    simp only [rel, this, Int.cast_zero, neg_zero, zero_mul, N30_2Ker.shift_zero]
  have hdiff : ∀ x₁ x₂, good x₁ → good x₂ → R x₁ = R x₂ →
      HarmonicDist (M x₁ - M x₂) (points d.b.U \ cutSet d (γ x₁) (s x₁)) := fun x₁ x₂ g1 g2 e =>
    HD.sub g1.1.harm (cutSet_eq g1.1 g2.1 e ▸ g2.1.harm)
  have key := N30_2PairRecovery.recovers_mean_of_component_pair_inputs (mΩ := mΩ) (P := P) (U := d.b.U)
    (R := R') (h := fun x => h₀ x - regular d.b.U d.b.m) (M := Mc) (K := K) (q := fun p => hvalue (p.2.1.2 - p.2.2.2))
    hUc.nonempty hU.2 hz₀ hG hR' hMc hmean ?_ ?_ ?_ ?_ ?_ ?_
  · obtain ⟨-, g, hg1, hg2⟩ := key
    refine ⟨hR, fun L => g (c L) + regular d.b.U d.b.m, (N4_1.measurable_add_const _).comp (hg1.comp hc), ?_⟩
    filter_upwards [hg2, hgood] with x h1 h2
    have h3 : g (c (R x)) = Mc x := by rw [← h2.2.1]; exact h1
    show g (c (R x)) + regular d.b.U d.b.m = M x
    rw [h3, h2.2.2, sub_add_cancel]
  · filter_upwards [hpair] with p ⟨x₁, x₂, g1, g2, a1, a2, a3, a4⟩
    rw [a4]; exact g1.1.cut_basic.1
  · filter_upwards [hpair] with p ⟨x₁, x₂, g1, g2, a1, a2, a3, a4⟩
    rw [a4, a3]
    exact HD.value (isOpen_off g1.1.cut_basic.1.isClosed) sdiff_subset (hdiff x₁ x₂ g1 g2 a2)
  · filter_upwards [hpair] with p ⟨x₁, x₂, g1, g2, a1, a2, a3, a4⟩ x _ a ha
    rw [a4, a3]
    have := pair_near g1.1 g2.1 hUc a2 x ha
    rwa [hrel, hrel] at this
  · filter_upwards [hpair] with p ⟨x₁, x₂, g1, g2, a1, a2, a3, a4⟩ C _ _
    rw [a4]
    exact (dimH_mono inter_subset_left).trans_lt g1.1.cut_basic.2.2.1
  · intro i
    exact hdc (measurableSet_recK d.b.U d.z m ⟨interior (N30_2CountableCutoffs.fixedCutoff i).F, isOpen_interior⟩)
  · intro i f _ hf
    have h0 : (fun ω => Mc ω (cmTestOn f)) =ᵐ[P.restrict {x | K (R' x) ⊆ interior (N30_2CountableCutoffs.fixedCutoff i).F}]
        condExp G P (fun ω => (h₀ ω - regular d.b.U d.b.m) (cmTestOn f)) := ae_restrict_of_ae (hmean (cmTestOn f))
    refine Filter.EventuallyEq.trans h0.symm ?_
    have hE : MeasurableSet {x | K (R' x) ⊆ interior (N30_2CountableCutoffs.fixedCutoff i).F} :=
      (hR'.mono hG le_rfl) (hdc (measurableSet_recK d.b.U d.z m
        ⟨interior (N30_2CountableCutoffs.fixedCutoff i).F, isOpen_interior⟩))
    filter_upwards [ae_restrict_mem hE, ae_restrict_of_ae hgood] with x h1 h2
    have h3 : cutSet d (γ x) (s x) ⊆ interior (N30_2CountableCutoffs.fixedCutoff i).F := hKx x h2 ▸ h1
    have h4 : HarmonicDist (Mc x) (points d.b.U \ cutSet d (γ x) (s x)) := by
      rw [h2.2.2]; exact HD.sub h2.1.harm (HD.mono (HD.regular hm) sdiff_subset)
    exact HD.lap (isOpen_off h2.1.cut_basic.1.isClosed) h4 f fun w hw =>
      ⟨f.2.2.2 hw, fun h => hf hw (interior_subset (h3 h))⟩

end IGBlueprint.Lib.N30_2Fin
