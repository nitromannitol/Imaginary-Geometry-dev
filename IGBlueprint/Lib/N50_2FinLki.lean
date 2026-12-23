import IGBlueprint.Lib.N50_2FinLkh

/-!
# Node 50.2, `KerStep`: one sample

`Pt`: what is known of a sample `h₀` and the law `μ` of the samples with the same record. `fib_of`: then `μ` has all properties of `Fib`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N50_2Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_4Fin
open IGBlueprint (jointGraph)
open IGBlueprint.Lib.N47_2Fin (gaps)
open IGBlueprint.Lib.N47_2FinLaw (GoodAt Cod Rel Btw Drn out)
open IGBlueprint.Lib.N57_2Fin (Jc Gc)
open IGBlueprint.Lib.N63_1Fin (wd Dep outC outer chd)

/-- **A sample `d` and the law `μ` of the samples `D h` with the same record.** -/
structure Pt {RQ : Type} [MeasurableSpace RQ] (d : Host) (D : PlaneField → Host) (μ : Measure PlaneField) (f : PlaneField → HField)
    (Q : ℕ → PlaneField → RQ) (p : ℕ → ℂ) : Prop where
  mf : Measurable f
  same : ∀ᵐ h ∂μ, Same d (D h)
  fld : ∀ᵐ h ∂μ, f h = field (D h)
  fct : Fct d.K (depth d) (field d)
  fcts : ∀ᵐ h ∂μ, Fct d.K (depth d) (field (D h))
  good : GoodAt d.K (bas d) (bnk d .left) (bnk d .right) ((μ.map f).map (centeredOut (dual d.K)))
  dns : ∀ l, Lwa d l → ∃ n, p n ∈ points (l.window d.u)
  len : ∀ n l, Lwa d l → onSphere (l.window d.u) ⊆ onSphere (d.C.window d.z) → p n ∈ points (l.window d.u) →
    Given μ (Q n) (fun h => low (D h) l) (fun _ => Jc d.K) ∧ Recovers μ (Q n) f ∧
      ∀ l', Lwa d l' → l'.window d.u ≠ l.window d.u → Recovers μ (Q n) fun h => low (D h) l'

variable {RQ : Type} [MeasurableSpace RQ] {d : Host} {D : PlaneField → Host} {μ : Measure PlaneField} {f : PlaneField → HField}
  {Q : ℕ → PlaneField → RQ} {p : ℕ → ℂ}

theorem bnk_eq (h : Fct d.K (depth d) (field d)) (s : Side) : outC d.K (depth d, field d) s = bnk d s :=
  N63_1Fin.outC_eq h.pre.dep (h.pre.start s)

namespace Pt
variable (P : Pt d D μ f Q p)
include P

theorem order : frontierOrder (bnk d .left) (bnk d .right) ((chd d.K (depth d) (field d)).map exchange) := P.fct.pre.band

theorem crit {n : ℕ} {e : Cod} (he : Cde d n e) (hK : narrow d.K) : e.v.field d.K = Jc d.K ∧ ∀ᵐ h ∂Jc d.K, jointGraph ((d.K, e.v), h) = Gc d.K h := by
  have h := he.2
  rw [← bnk_eq P.fct, ← bnk_eq P.fct] at h
  exact code_crit hK P.fct h

/-- The field of a code, almost surely. -/
theorem act_eq (e : Cod) : ∀ᵐ h ∂μ, e.act d.K (centeredOut (dual d.K) (f h)) = e.act d.K (ofl (D h)) := by
  filter_upwards [P.fld, P.same] with h h1 h2
  rw [h1]; unfold ofl; rw [h2.K]

theorem law_code (hK : narrow d.K) {n : ℕ} {e : Cod} (he : Cde d n e) : HasLawOn μ (fun h => e.act d.K (ofl (D h))) (Jc d.K) := by
  have h1 := (P.good.law n he.1 e he.2).1
  rw [(P.crit he hK).1] at h1
  have hm := he.2.meas_act
  refine ⟨((hm.comp (N56_9Fin.meas_out (dual d.K))).comp P.mf).aemeasurable.congr (P.act_eq e), ?_⟩
  rw [← h1.2, Measure.map_map (N56_9Fin.meas_out (dual d.K)) P.mf, Measure.map_map hm ((N56_9Fin.meas_out (dual d.K)).comp P.mf)]
  exact (Measure.map_congr (P.act_eq e)).symm

theorem code {B : Chamber} (hB : B ∈ gaps (bnk d)) : ∃ n e, Cde d n e ∧ e.cham = B := by
  have hI := P.fct.into
  rw [bnk_eq P.fct, bnk_eq P.fct] at hI
  obtain ⟨n, c, h1, h2, h3⟩ := exists_code (Z := bnk d) P.order hI P.good hB
  exact ⟨n, c, ⟨h1, h2⟩, h3⟩

theorem drn (hK : narrow d.K) {n : ℕ} {e : Cod} (he : Cde d n e) : ∀ᵐ h ∂μ,
    e.cham.piece ((closing (D h)).map exchange) = (Gc d.K (e.act d.K (ofl (D h)))).map (e.sp ∘ exchange) := by
  have h1 := (P.good.law n he.1 e he.2).2
  have h2 := ae_of_ae_map P.mf.aemeasurable (ae_of_ae_map (N56_9Fin.meas_out (dual d.K)).aemeasurable h1)
  have h3 := (P.crit he hK).2
  rw [← (P.law_code hK he).2] at h3
  filter_upwards [h2, ae_of_ae_map (P.law_code hK he).1 h3, P.fld, P.same, P.fcts, P.act_eq e] with h a1 a2 a3 a4 a5 a6
  have a7 : e.cham.piece (out d.K (bas d) (centeredOut (dual d.K) (f h))) =
    (jointGraph ((d.K, e.v), e.act d.K (centeredOut (dual d.K) (f h)))).map (e.sp ∘ exchange) := a1
  have a8 : out d.K (bas d) (centeredOut (dual d.K) (f h)) = (closing (D h)).map exchange := by
    rw [a3, N63_1Fin.closing_eq, a4.dep, a4.K]; exact a5.out
  rw [a8, a6, a2] at a7
  exact a7

/-- **The sources are independent.** -/
theorem ind [IsProbabilityMeasure μ] (hK : narrow d.K) (hlaw : ∀ x : Src, x.ok d → HasLawOn μ (fun h => x.fld (D h)) (Jc d.K)) {ι : Type} [Finite ι] (x : ι → Src)
    (hx : ∀ i, (x i).ok d) (ha : Pairwise fun i j => (x i).apart d (x j)) : iIndepFun (fun i h => (x i).fld (D h)) μ := by
  have hJ : IsProbabilityMeasure (Jc d.K) := N15_8Fin.isProb_field _ _
  refine iIndepFun_iff_measure_inter_preimage_eq_mul.2 fun S B hB => ?_
  set X : ι → PlaneField → HField := fun i h => (x i).fld (D h) with hX
  set SL := S.filter fun i => (x i).isLeft with hSL
  set SR := S.filter fun i => ¬ (x i).isLeft with hSR
  have e0 : ∀ i ∈ S, μ (X i ⁻¹' B i) = Jc d.K (B i) := fun i hi => by
    have h1 := hlaw (x i) (hx i)
    rw [← h1.2, Measure.map_apply_of_aemeasurable h1.1 (hB i hi)]
  -- the codes
  have hR : ∀ i : SR, ∃ y : ℕ × Cod, x i = .inr y := fun i => by
    have h1 := (Finset.mem_filter.1 i.2).2
    rcases h : x i with l | y
    · rw [h] at h1; exact absurd rfl h1
    · exact ⟨y, rfl⟩
  choose y hy using hR
  have hyok : ∀ i, Cde d (y i).1 (y i).2 := fun i => by have h1 := hx i; rw [hy i] at h1; exact h1
  have hQ : IsProbabilityMeasure ((μ.map f).map (centeredOut (dual d.K))) := by
    have : IsProbabilityMeasure (μ.map f) := (Measure.isProbabilityMeasure_map_iff P.mf.aemeasurable).2 inferInstance
    exact (Measure.isProbabilityMeasure_map_iff (N56_9Fin.meas_out (dual d.K)).aemeasurable).2 inferInstance
  have i1 := act_ind P.order P.good y (fun i => hyok i) fun i j hij => by
    have h1 := ha (fun e => hij (Subtype.ext e) : (i : ι) ≠ j)
    simp only [hy] at h1; exact h1
  set A : Set HField := ⋂ i : SR, centeredOut (dual d.K) ⁻¹' ((y i).2.act d.K ⁻¹' B i) with hA
  have hAm : MeasurableSet A := MeasurableSet.iInter fun i => (N56_9Fin.meas_out (dual d.K)) ((hyok i).2.meas_act (hB i (Finset.mem_filter.1 i.2).1))
  have e1 : μ (f ⁻¹' A) = ∏ i ∈ SR, Jc d.K (B i) := by
    have h1 := i1.meas_iInter (s := fun i : SR => (y i).2.act d.K ⁻¹' B i) fun i => ⟨B i, hB i (Finset.mem_filter.1 i.2).1, rfl⟩
    have h2 : MeasurableSet (⋂ i : SR, (y i).2.act d.K ⁻¹' B i) := MeasurableSet.iInter fun i => (hyok i).2.meas_act (hB i (Finset.mem_filter.1 i.2).1)
    rw [Measure.map_apply (N56_9Fin.meas_out (dual d.K)) h2, Measure.map_apply P.mf ((N56_9Fin.meas_out (dual d.K)) h2), preimage_iInter] at h1
    rw [h1, ← Finset.prod_coe_sort SR]
    refine Finset.prod_congr rfl fun i _ => ?_
    have h3 := P.good.law _ (hyok i).1 _ (hyok i).2
    rw [(P.crit (hyok i) hK).1] at h3
    rw [← h3.1.2, Measure.map_apply_of_aemeasurable h3.1.1 (hB i (Finset.mem_filter.1 i.2).1)]
  -- the lenses
  have hL : ∀ i ∈ SL, ∃ l : Lens, x i = .inl l := fun i hi => by
    have h1 := (Finset.mem_filter.1 hi).2
    rcases h : x i with l | y
    · exact ⟨l, rfl⟩
    · rw [h] at h1; exact absurd h1 (by simp)
  have hn : ∀ i ∈ SL, ∃ n, Given μ (Q n) (X i) (fun _ => Jc d.K) ∧ Recovers μ (Q n) f ∧ ∀ j ∈ SL, j ≠ i → Recovers μ (Q n) (X j) := fun i hi => by
    obtain ⟨l, hl⟩ := hL i hi
    have h1 := hx i
    rw [hl] at h1
    obtain ⟨n, hn⟩ := P.dns l h1.1
    obtain ⟨g1, g2, g3⟩ := P.len n l h1.1 h1.2 hn
    refine ⟨n, by simp only [hX, hl]; exact g1, g2, fun j hj hji => ?_⟩
    obtain ⟨l', hl'⟩ := hL j hj
    have h2 := hx j
    have h3 := ha hji
    rw [hl'] at h2 h3
    rw [hl] at h3
    simp only [hX, hl']
    exact g3 l' h2.1 fun e => h3 (congrArg onSphere e)
  choose! n hn1 hn2 hn3 using hn
  have h1 := peel (f := f) (X := X) (Q := fun i => Q (n i)) SL hn1 hn2 hn3 hAm (B := B) fun i hi => hB i (Finset.mem_filter.1 hi).1
  have h2 : (⋂ i ∈ S, X i ⁻¹' B i : Set PlaneField) =ᵐ[μ] (f ⁻¹' A ∩ ⋂ i ∈ SL, X i ⁻¹' B i : Set PlaneField) := by
    filter_upwards [ae_all_iff.2 fun i : SR => P.act_eq (y i).2, P.same] with h h3 hs
    refine propext ?_
    show h ∈ (⋂ i ∈ S, X i ⁻¹' B i) ↔ h ∈ (f ⁻¹' A ∩ ⋂ i ∈ SL, X i ⁻¹' B i)
    have h4 : ∀ i : SR, X i h = (y i).2.act d.K (centeredOut (dual d.K) (f h)) := fun i => by
      rw [h3 i]; simp only [hX, hy]
      show (y i).2.act (D h).K (ofl (D h)) = _
      rw [hs.K]
    simp only [mem_inter_iff, mem_iInter, mem_preimage, hA]
    refine ⟨fun h5 => ⟨fun i => by rw [← h4]; exact h5 i (Finset.mem_filter.1 i.2).1, fun i hi => h5 i (Finset.mem_filter.1 hi).1⟩, fun h5 i hi => ?_⟩
    by_cases h6 : (x i).isLeft
    · exact h5.2 i (Finset.mem_filter.2 ⟨hi, h6⟩)
    · have h7 := h5.1 ⟨i, Finset.mem_filter.2 ⟨hi, h6⟩⟩
      rw [← h4] at h7; exact h7
  rw [measure_congr h2, h1, e1, Finset.prod_congr rfl e0, mul_comm]
  exact Finset.prod_filter_mul_prod_filter_not S (fun i => (x i).isLeft) fun i => Jc d.K (B i)

/-- **All properties of the law.** -/
theorem fib [IsProbabilityMeasure μ] (hK : narrow d.K) : Fib d D μ := by
  have hJ : IsProbabilityMeasure (Jc d.K) := N15_8Fin.isProb_field _ _
  have hlaw : ∀ x : Src, x.ok d → HasLawOn μ (fun h => x.fld (D h)) (Jc d.K) := by
    rintro (l | y) h
    · obtain ⟨n, hn⟩ := P.dns l h.1
      have h1 := (P.len n l h.1 h.2 hn).1
      exact ⟨h1.2.1, N48_2Fin.Prj.law_const h1⟩
    · have h1 := P.law_code hK (n := y.1) (e := y.2) h
      have e : ∀ᵐ h ∂μ, y.2.act d.K (ofl (D h)) = Src.fld (D h) (.inr y) := P.same.mono fun h hs => by
        show _ = y.2.act (D h).K (ofl (D h))
        rw [hs.K]
      exact ⟨h1.1.congr e, by rw [← Measure.map_congr e]; exact h1.2⟩
  exact ⟨P.same, fun B hB => P.code hB, hlaw, fun ι _ x hx ha => P.ind hK hlaw x hx ha, fun n e he => P.drn hK he⟩

end Pt

end IGBlueprint.Lib.N50_2Fin
