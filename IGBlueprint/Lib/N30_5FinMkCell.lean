import IGBlueprint.Lib.N30_5FinMkCut
import IGBlueprint.Lib.N30_5FinMkMesh

/-!
# Node 30.5, `MarkedOn`: a cut at a random time

`nor_cut`: the property of the runs whose request `j` is a constant cut passes to the event that the request `j` is a cut
at a time in `[-M, M)`, before the exit from a stage, on which the covariance at the time `-M` is at most `Λ`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N30_5FinMk

open IGBlueprint IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N25_1Fin IGBlueprint.Lib.N30_2Rec
  IGBlueprint.Lib.N30_2Meas IGBlueprint.Lib.N30_3FinAdv IGBlueprint.Lib.N30_2FinG IGBlueprint.Lib.N30_5FinHel
  IGBlueprint.Lib.N30_5Fin

variable {n m : ℕ} {d : Survey n} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {r : SurveyRun d m Ω}

/-- **A cut at a random time.** -/
theorem nor_cut (hV : CutCov d) (hs : d.samples P r.h r.γ) (ha : Schedule.adapted d.b.U d.z P r.γ r.s .all)
    {j : Fin m} (hf : Fixed d.b.U d.z r.γ r.s (j.val + 1)) (hS : Stage P d m r.h r.γ j.val) (i : Fin n) (l M Λ : ℕ)
    (φ : Test d.b.U) : ∃ A, MeasurableSet[readSigma P r.R] A ∧
      Nor P (readSigma P r.R) (A ∩ good r) (Ys r φ) (Vs r φ) ∧
      ∀ᵐ x ∂P, x ∈ good r → (∃ σ, Tru r j i l (-M) M x σ) → Vs (tr r j i l (-M)) φ x ≤ Λ → x ∈ A := by
  have hP : IsProbabilityMeasure P := hs.2.2.2.2.1
  have : NeZero n := ⟨fun h => by subst h; exact i.elim0⟩
  obtain ⟨hγ, hrg⟩ := N30_2FinG.ae_rays hs
  obtain ⟨f, Cq, hfm, hCq, hat⟩ := exists_at hrg ha j
  set T : ℝ → SurveyRun d m Ω := tr r j i l with hTdef
  have hT : ∀ t, Schedule.adapted d.b.U d.z P r.γ (T t).s .all ∧ Fixed d.b.U d.z r.γ (T t).s j.val := fun t =>
    adapted_chg hs ha hf (Or.inr ⟨t, l, fun _ => rfl⟩)
  have hNT : ∀ t, NorAll P (T t) := fun t => hS _ (hT t).1 (hT t).2
  have hRT : ∀ t, AEMeasurable (T t).R P := fun t => N30_2Rec.aemeasurable_record_all (hT t).1
  have hR : AEMeasurable r.R P := N30_2Rec.aemeasurable_record_all ha
  choose vT hvm hve using fun t => exists_cov (r := T t) hs (hT t).1 φ
  obtain ⟨v0, hv0m, hv0e⟩ := exists_cov hs ha φ
  have hle : ∀ t, readSigma P (T t).R ≤ _ := fun t => N30_2Ker.readSigma_le _
  have hmono : ∀ t t', t ≤ t' → readSigma P (T t).R ≤ readSigma P (T t').R := fun t t' htt =>
    N30_2Ker.readSigma_mono (f := fun L => recut d.b.U d.z j (low j t L)) ((measurable_recut j).comp (measurable_low j t))
      (hrg.mono fun x hx => (low_eq hx htt).1)
  -- the events
  let C : Set Ω := ((hRT (-M)).mk _) ⁻¹' escR d.b.U d.z m ∩ {x | vT (-M) x ≤ Λ}
  have hC0 : MeasurableSet[readSigma P (T (-M)).R] C :=
    MeasurableSet.inter (N30_2Ker.measurable_mk_readSigma (hRT _) measurableSet_escR)
      ((hvm (-M)) measurableSet_Iic)
  let D : ℝ → ℝ → Set Ω := fun t t' => (hR.mk _) ⁻¹' DrR d.b.U d.z j i l t t'
  have hDm : ∀ t t', MeasurableSet[readSigma P r.R] (D t t') := fun t t' =>
    N30_2Ker.measurable_mk_readSigma hR (measurableSet_DrR _ _ _ _ _ _ _)
  have hD : ∀ t t', ∀ᵐ x ∂P, x ∈ D t t' ↔ ∃ σ, Tru r j i l t t' x σ := fun t t' => by
    filter_upwards [hrg, hR.ae_eq_mk] with x h1 h2
    show hR.mk _ x ∈ DrR d.b.U d.z j i l t t' ↔ _
    rw [← h2]; exact mem_DrR h1
  have hCe : ∀ᵐ x ∂P, x ∈ C ↔ x ∈ esc (T (-M)) ∧ Vs (T (-M)) φ x ≤ Λ := by
    filter_upwards [hrg, (hRT (-M)).ae_eq_mk, hve (-M)] with x h1 h2 h3
    show (hRT (-M)).mk _ x ∈ escR d.b.U d.z m ∧ vT (-M) x ≤ Λ ↔ _
    rw [← h2, h3]
    exact and_congr_left' (mem_escR h1 _)
  have low_sub : ∀ u t t', u ≤ t → ∀ S, MeasurableSet[readSigma P (T u).R] S →
      MeasurableSet[readSigma P r.R] (S ∩ D t t') := by
    intro u t t' hu S hS'
    obtain ⟨h1, B, hB, h2⟩ := N22_1Fin.mem_readSigma.1 hS'
    refine N22_1Fin.mem_readSigma.2 ⟨h1.inter (N30_2Ker.readSigma_le _ _ (hDm t t')),
      {L | recut d.b.U d.z j (u, L) ∈ B} ∩ DrR d.b.U d.z j i l t t',
      (((measurable_recut j).comp (measurable_const.prodMk measurable_id)) hB).inter (measurableSet_DrR _ _ _ _ _ _ _), ?_⟩
    filter_upwards [h2, hD t t', hrg] with x a1 a2 a3
    rw [mem_inter_iff, mem_inter_iff, a1, a2, mem_DrR a3, mem_ofPred_eq]
    refine and_congr_left fun ⟨σ, hσ⟩ => ?_
    rw [(low_run a3 hσ hu).1]
  have high_sub : ∀ t t', ∀ S, MeasurableSet[readSigma P r.R] S →
      MeasurableSet[readSigma P (T t').R] (S ∩ D t t') := by
    intro t t' S hS'
    obtain ⟨h1, B, hB, h2⟩ := N22_1Fin.mem_readSigma.1 hS'
    refine N22_1Fin.mem_readSigma.2 ⟨h1.inter (N30_2Ker.readSigma_le _ _ (hDm t t')),
      {L | recut d.b.U d.z j (seeT d.b.U d.z j Cq L) ∈ B} ∩ CelR d.b.U d.z j i f Cq t,
      (((measurable_recut j).comp (measurable_seeT hCq)) hB).inter (measurableSet_CelR hfm hCq), ?_⟩
    filter_upwards [h2, hD t t', hat] with x a1 a2 a3
    rw [mem_inter_iff, mem_inter_iff, a1, a2, mem_CelR a3, mem_ofPred_eq]
    refine and_congr_left fun ⟨σ, hσ⟩ => ?_
    rw [high_run a3 hσ]
  have hCG : ∀ t t', -(M : ℝ) ≤ t → MeasurableSet[readSigma P r.R] (D t t' ∩ C) := fun t t' ht => by
    rw [inter_comm]; exact low_sub _ _ _ ht _ hC0
  have hcov := cov_facts (r := r) (j := j) (i := i) (l := l) hV hs (ae_all_iff.2 fun k => (ha.2 k).1) φ (-M)
  have hveq : ∀ᵐ x ∂P, ∀ q k : ℕ, vT (lo M q k) x = Vs (T (lo M q k)) φ x :=
    ae_all_iff.2 fun q => ae_all_iff.2 fun k => hve _
  have hvS : ∀ q k, ∀ᵐ x ∂P, x ∈ C → x ∈ good (T (lo M q k)) := fun q k => hCe.mono fun x hx hxC =>
    good_tr _ x (esc_tr _ _ x (hx.1 hxC).1)
  have hdel : ∀ (t u : ℝ) (x : Ω), (T t).R x = (T t).R x → Ys (T u) φ x - Ys (T t) φ x =
      (((T t).origin x - (T u).origin x : ℤ) : ℝ) * (d.p.r * mass φ) := fun t u x _ => by
    rw [Ys_eq, Ys_eq]
    show r.h x φ - _ - (r.h x φ - _) = _
    push_cast; ring
  have hN : Nor P (readSigma P r.R) (D (-M) M ∩ C) (Ys r φ) v0 := by
    refine meshNor (readSigma P r.R) P (fun q => 2 * M * 2 ^ q) (fun q k => readSigma P (T (lo M q k)).R)
      (fun q k => readSigma P (T (lo M q (k + 1))).R) (D (-M) M ∩ C) C (fun q k => D (lo M q k) (lo M q (k + 1)) ∩ C)
      (Ys r φ) v0 (fun q k => Ys (T (lo M q k)) φ) (fun q k => vT (lo M q k)) (fun q k => vT (lo M q (k + 1))) Λ
      (N30_2Ker.readSigma_le _) (fun q k => hmono _ _ (lo_mono M q k.le_succ)) (fun q k => N30_2Ker.readSigma_le _)
      (hCG _ _ le_rfl) (fun q k => hmono _ _ (lo_ge M q k) _ hC0) (fun q k => hCG _ _ (lo_ge M q k)) ?_ ?_
      (fun q k => inter_subset_right) ?_ ?_ (aemeasurable_Ys hs ha.1 φ) (fun q k => aemeasurable_Ys (r := T _) hs (hT _).1.1 φ)
      ?_ ?_ ?_ hv0m (fun q k => hvm _) (fun q k => hvm _) ?_ ?_ ?_ ?_
    · intro q
      rw [← iUnion₂_inter]
      congr 1
      ext x
      simp only [mem_iUnion, exists_prop]
      show hR.mk _ x ∈ DrR _ _ _ _ _ _ _ ↔ ∃ k ∈ _, hR.mk _ x ∈ DrR _ _ _ _ _ _ _
      unfold DrR Lab
      simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage, mesh_cover M q]
      constructor
      · rintro ⟨⟨h1, h2, k, hk, h3⟩, h4⟩; exact ⟨k, hk, ⟨h1, h2, h3⟩, h4⟩
      · rintro ⟨k, hk, ⟨h1, h2, h3⟩, h4⟩; exact ⟨⟨h1, h2, k, hk, h3⟩, h4⟩
    · intro q k k' hkk
      have h1 := (lo_mono M q).pairwise_disjoint_on_Ico_succ hkk
      refine disjoint_left.2 fun x hx hx' => ?_
      have a1 : tcv (entry (hR.mk _ x) j).2.1 ∈ Ico (lo M q k) (lo M q (k + 1)) := hx.1.1.2.2
      have a2 : tcv (entry (hR.mk _ x) j).2.1 ∈ Ico (lo M q k') (lo M q (k' + 1)) := hx'.1.1.2.2
      exact disjoint_left.1 h1 a1 a2
    · intro q k S hS'
      rw [← inter_assoc]
      exact MeasurableSet.inter (high_sub _ _ S hS') (hmono _ _ (lo_ge M q (k + 1)) _ hC0)
    · intro q k S hS'
      rw [inter_comm (D _ _), ← inter_assoc]
      exact low_sub _ _ _ le_rfl _ (MeasurableSet.inter hS' (hmono _ _ (lo_ge M q k) _ hC0))
    · intro q k
      refine ⟨fun x => (del d.b.U d.z j (lo M q k, hR.mk _ x) : ℝ) * (d.p.r * mass φ), ?_, ?_⟩
      · exact ((measurable_from_top (f := fun a : ℤ => (a : ℝ))).comp ((measurable_del j).comp
          (measurable_const.prodMk (N30_2Ker.measurable_mk_readSigma hR)))).mul_const _
      · filter_upwards [hD (lo M q k) (lo M q (k + 1)), hrg, hR.ae_eq_mk] with x a1 a2 a3 hx
        obtain ⟨σ, hσ⟩ := a1.1 hx.1
        rw [← a3, (low_run a2 hσ le_rfl).2, Ys_eq, Ys_eq]
        show r.h x φ - _ = r.h x φ - _ + _
        push_cast; ring
    · intro q k
      refine nor_mono (hNT (lo M q k) φ) ?_
      filter_upwards [hvS q k, hve (lo M q k)] with x a1 a2 hx
      exact ⟨a1 hx, a2.symm⟩
    · intro q k
      have h1 : Nor P (readSigma P (T (lo M q (k + 1))).R) C (Ys (T (lo M q (k + 1))) φ) (vT (lo M q (k + 1))) := by
        refine nor_mono (hNT (lo M q (k + 1)) φ) ?_
        filter_upwards [hvS q (k + 1), hve (lo M q (k + 1))] with x a1 a2 hx
        exact ⟨a1 hx, a2.symm⟩
      refine nor_sub h1 (aemeasurable_Ys (r := T _) hs (hT _).1.1 φ) (aemeasurable_Ys (r := T _) hs (hT _).1.1 φ)
        (κ := fun x => (del d.b.U d.z j (low j (lo M q k) ((hRT (lo M q (k + 1))).mk _ x)) : ℝ) * (d.p.r * mass φ)) ?_ ?_
      · exact ((measurable_from_top (f := fun a : ℤ => (a : ℝ))).comp ((measurable_del j).comp
          ((measurable_low j _).comp (N30_2Ker.measurable_mk_readSigma (hRT _))))).mul_const _
      · filter_upwards [hrg, (hRT (lo M q (k + 1))).ae_eq_mk] with x a2 a3
        rw [← a3, (low_eq a2 (lo_mono M q k.le_succ)).2]
        have := hdel (lo M q k) (lo M q (k + 1)) x rfl
        linarith
    · intro q k
      filter_upwards [hCe, hcov, hveq] with x a1 a2 a3 hx
      obtain ⟨-, b2, -⟩ := a2 (a1.1 hx).1
      rw [a3, a3]
      refine ⟨(b2 _ _ (lo_mono M q k.le_succ)).1, (b2 _ _ (lo_mono M q k.le_succ)).2, ?_⟩
      exact (b2 _ _ (lo_ge M q k)).2.trans (a1.1 hx).2
    · intro q k
      filter_upwards [hCe, hcov, hveq, hD (lo M q k) (lo M q (k + 1)), hv0e] with x a1 a2 a3 a4 a5 hx
      obtain ⟨-, b2, b3⟩ := a2 (a1.1 hx.2).1
      obtain ⟨σ, hσ⟩ := a4.1 hx.1
      rw [a3, a3, a5, b3 _ _ σ hσ]
      exact ⟨(b2 _ _ hσ.2.2.2.1.le).2, (b2 _ _ hσ.2.2.1).2⟩
    · intro q
      filter_upwards [hCe, hcov, hveq] with x a1 a2 a3 hx
      obtain ⟨-, b2, -⟩ := a2 (a1.1 hx).1
      simp only [a3]
      refine (mesh_bound (v := fun t => Vs (T t) φ x) (fun t t' h => (b2 t t' h).2) M q).trans ?_
      have h1 := b2 (-M) M (by linarith [(Nat.cast_nonneg M : (0 : ℝ) ≤ M)])
      exact pow_le_pow_left₀ (sub_nonneg.2 h1.2) (by linarith [(a1.1 hx).2, h1.1]) 2
    · filter_upwards [hCe, hcov, hveq] with x a1 a2 a3 hx
      obtain ⟨b1, b2, -⟩ := a2 (a1.1 hx).1
      simp only [a3]
      exact mesh_tendsto (v := fun t => Vs (T t) φ x) b1 (fun t t' h => (b2 t t' h).2) M
  refine ⟨D (-M) M ∩ C, hCG _ _ le_rfl, nor_mono hN (hv0e.mono fun x hx hxA => ⟨hxA.1, hx⟩), ?_⟩
  filter_upwards [hD (-M) M, hCe] with x a1 a2 hx hσ hΛ
  exact ⟨a1.2 hσ, a2.2 ⟨esc_run _ x hx.2, hΛ⟩⟩

end IGBlueprint.Lib.N30_5FinMk
