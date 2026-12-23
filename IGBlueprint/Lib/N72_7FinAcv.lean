import IGBlueprint.Lib.N72_7FinAcvRnd
import IGBlueprint.Lib.N72_7FinAcvSee
import IGBlueprint.Lib.N72_7FinAcvCov

/-!
# Node 72.7: `WinStep`

The windows are the polygons with corners in a countable dense set and rational sizes, one far angle for each rational number. `rnd`: a relation which holds almost surely for each
word holds for a random word. `winStep`: for each allowed time one window works (`cover_live`); there the path is an initial part of the chord (`rl_fib`, `sees_of`) and near `y`
the field is the field of the disc (`fldAt_of`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_7Fin.Acn

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (Whole)
open IGBlueprint.Lib.N72_3Fin (Fit)
open IGBlueprint.Lib.N72_5Fin (opb)
open IGBlueprint.Lib.N72_2Fin.Fo (chS ze ze_im Vp Np Pw XF)

/-- **From each word to a random word.** -/
theorem rnd {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X] {ν : Measure Ω} [IsProbabilityMeasure ν] {F : Ω → X} {G : Ω → DiskPair} {β : X → CircleWord} {K B C : ℝ}
    (hK : 0 < K) (mβ : Measurable β) (hG : Given ν F G (fun z => diskK K B C (β z))) {V : Set CircleWord} (mV : MeasurableSet V) (hV : ∀ b ∈ V, b.legal)
    {Q : Set (CircleWord × DiskPair)} (hQ : ∀ m : Measure (CircleWord × DiskPair), (∀ᵐ q ∂m, Gd q.1 q.2.1) → NullMeasurableSet Q m)
    (hf : ∀ b ∈ V, ∀ᵐ r ∂diskK K B C b, (b, r) ∈ Q) : ∀ᵐ x ∂ν, β (F x) ∈ V → (β (F x), G x) ∈ Q := by
  have hne : Nonempty DiskPair := ⟨(default, 0)⟩
  obtain ⟨⟨L, mL, hL⟩, hPr⟩ := (N35_2Fin.diskK_spec K B C hK).1
  have mO : MeasurableSet {b : CircleWord | b.ordered} := N21_1Parts.measurableSet_ordered
  set η : Kernel CircleWord DiskPair := ⟨fun b => if b.ordered then L b else Measure.dirac (Classical.arbitrary _), Measurable.ite mO mL measurable_const⟩ with hη
  have he : ∀ b : CircleWord, b.ordered → η b = diskK K B C b := fun b hb => by
    show (if b.ordered then L b else _) = _
    rw [ite_eq_left hb]; exact hL hb
  have hM : IsMarkovKernel η := ⟨fun b => by
    by_cases hb : b.ordered
    · rw [he b hb]; exact hPr b hb
    · show IsProbabilityMeasure (if b.ordered then L b else _)
      rw [ite_eq_right hb]; infer_instance⟩
  have hD : MeasurableSet {z | β z ∈ V} := mβ mV
  have hP : IsProbabilityMeasure (ν.map F) := (Measure.isProbabilityMeasure_map_iff hG.1).2 inferInstance
  refine mix_full hG mβ (φ := Prod.snd) measurable_snd η hD (hQ _ ?_) (fun z hz => ?_) (fun z hz => ?_)
  · refine (Measure.ae_compProd_iff gd_meas).2 ?_
    refine (ae_map_iff mβ.aemeasurable ((Kernel.measurable_kernel_prodMk_left (κ := η) gd_meas.compl) (measurableSet_singleton 0))).2 ?_
    filter_upwards [ae_restrict_mem hD] with z hz
    have h1 := gd_ae (β := B) (C := C) hK (hV _ hz)
    rw [← he _ (hV _ hz).1] at h1
    exact h1
  · rw [he _ (hV _ hz).1]; exact hf _ hz
  · rw [he _ (hV _ hz).1]
    show (diskK K B C (β z)).map id ≪ _
    rw [Measure.map_id]

/-- The code of a window. -/
abbrev Cd : Type := ℚ × List ℕ × ℚ × ℚ

/-- The corners. -/
def lc (l : List ℕ) : List ℂ := l.map (TopologicalSpace.denseSeq ℂ)

theorem lc_surj (l : List ℂ) (h : ∀ q ∈ l, q ∈ range (TopologicalSpace.denseSeq ℂ)) : ∃ k, lc k = l := by
  induction l with
  | nil => exact ⟨[], rfl⟩
  | cons a l ih =>
    obtain ⟨k, hk⟩ := ih fun q hq => h q (List.mem_cons_of_mem _ hq)
    obtain ⟨n, hn⟩ := h a List.mem_cons_self
    exact ⟨n :: k, by rw [← hk, ← hn]; rfl⟩

/-- The code gives a window. -/
def Ok (i : Cd) : Prop := (i.1 : ℝ) ∈ Ioo 0 (2 * π) ∧ Pw (ze i.1) (lc i.2.1) i.2.2.1 i.2.2.2

/-- **`WinStep`.** -/
theorem winStep : WinStep := by
  intro p hp hc y ρ r0 r1
  have h0 : (0 : ℝ) < ρ := by exact_mod_cast r0
  have h1 : (ρ : ℝ) < 1 := by exact_mod_cast r1
  have hK : 0 < p.K := by linarith [hp.1.1]
  obtain ⟨u, hu⟩ := exists_surjective_nat Cd
  set Φ : Cd → CircleWord × DiskField → HField := fun i => if Ok i then mpF p i.1 (lc i.2.1) i.2.2.1 i.2.2.2 else fun _ => 0 with hΦ
  set V : Cd → Set CircleWord := fun i => {b | Ok i ∧ Far p y ρ i.1 b} with hV
  have e1 : ∀ i, Ok i → Φ i = mpF p i.1 (lc i.2.1) i.2.2.1 i.2.2.2 := fun i hi => ite_eq_left hi
  have mV : ∀ i, MeasurableSet (V i) := fun i => (MeasurableSet.const _).inter (far_meas p y ρ i.1)
  refine ⟨fun n => (u n).1, fun n => Φ (u n), fun n => V (u n), fun n => ?_, fun n => mV _, fun n b hb => ⟨hb.2, ?_⟩, ?_⟩
  · by_cases hi : Ok (u n)
    · show Measurable (Φ (u n)); rw [e1 _ hi]; exact mpF_meas hi.1
    · show Measurable (Φ (u n)); rw [hΦ]; simp only [ite_eq_right hi]; exact measurable_const
  · obtain ⟨F, hF, hFe⟩ := exists_mb hb.1.1
    show (diskK p.K (-p.b) p.C b).map (fun r => Φ (u n) (b, r.2)) ≪ _
    rw [e1 _ hb.1]
    exact (rl_fib hp hc h0 hb.2 hb.1.2 hF hFe).1
  intro Ω X _ _ ν F G β hP mβ hG
  have a1 : ∀ᵐ x ∂ν, β (F x) ∈ {b : CircleWord | b.legal} → (β (F x), G x) ∈ {q : CircleWord × DiskPair | Gd q.1 q.2.1} :=
    rnd hK mβ hG legal_meas (fun _ h => h) (fun m _ => gd_meas.nullMeasurableSet) fun b hb => gd_ae hK hb
  have a2 : ∀ᵐ x ∂ν, ∀ i : Cd, β (F x) ∈ V i → ∃ H : Sph → Sph, Continuous H ∧ (∀ q ∈ closure half, H q = chS (opb b0 i.1) q) ∧
      Rl p y i.1 (lc i.2.1) i.2.2.1 i.2.2.2 H (β (F x), G x) := by
    refine ae_all_iff.2 fun i => ?_
    by_cases hi : Ok i
    · obtain ⟨H, hH, hHe⟩ := exists_mb hi.1
      filter_upwards [rnd hK mβ hG (mV i) (fun b hb => hb.2.wd.legal) (Q := {q | Rl p y i.1 (lc i.2.1) i.2.2.1 i.2.2.2 H q}) (fun m hm => rl_null hi.1 hH hm)
        fun b hb => (rl_fib hp hc h0 hb.2 hi.2 hH hHe).2] with x hx hb
      exact ⟨H, hH, hHe, hx hb⟩
    · exact Eventually.of_forall fun x hx => absurd hx.1 hi
  filter_upwards [a1, a2] with x k1 k2 hb s hl
  obtain ⟨w1, w2, w3⟩ := gd_good (k1 hb.legal)
  obtain ⟨e, l, M, c, hlQ, hFar, hPw, hin, hcl⟩ := cover_live h0 w1 hb hl (TopologicalSpace.denseRange_denseSeq ℂ)
  obtain ⟨k, rfl⟩ := lc_surj l hlQ
  obtain ⟨n, hn⟩ := hu (e, k, M, c)
  have hi : Ok (u n) := by rw [hn]; exact ⟨hFar.ioo h0, hPw⟩
  have hm : β (F x) ∈ V (u n) := ⟨hi, by rw [hn]; exact hFar⟩
  have g := hFar.geo h0 hPw
  have e2 : Φ (u n) (β (F x), (G x).2) = XF g p.K (-p.b) p.C (G x).2 := by
    rw [e1 _ hi, hn]; exact mpF_eq h0 hFar g _
  have e3 : ((u n).1 : ℝ) = e := by rw [hn]
  refine ⟨n, hm, ?_, ?_⟩
  · obtain ⟨H, hH, hHe, r1, r2, r3, r4⟩ := k2 _ hm
    rw [hn] at hHe r2 r3 r4
    show Sees p.K y ((u n).1 : ℝ) (β (F x)) (G x).1 s (Φ (u n) (β (F x), (G x).2))
    rw [e1 _ hi, hn]
    refine sees_of h0 hFar w1 w2 w3 hl.1 hcl r2 r3 tm_dense tm_zero fun t ht hts => ?_
    refine (turn_iff w1 (hFar.ioo h0) hH hHe t (G x).2 r2).1 (r4 t ht ((ke_iff w1 t (G x).2).2 fun v hv => ?_))
    have hv' : v ∈ (G x).1.trace s := image_mono (Icc_subset_Icc_right hts) hv
    refine ⟨fun h => ?_, hin v (Or.inl hv')⟩
    rw [pole_opb] at h
    exact hcl.2 (h ▸ hv')
  · show FldAt p y ρ ((u n).1 : ℝ) (β (F x)) (G x).2 (Φ (u n) (β (F x), (G x).2))
    rw [e2, e3]
    refine fldAt_of h0 h1 hFar g (fun v hv => ?_) _
    obtain ⟨q1, q2⟩ := hin v (Or.inr hv)
    exact ⟨by linarith [hPw.M_pos], by linarith [hPw.c_pos]⟩

end IGBlueprint.Lib.N72_7Fin.Acn
