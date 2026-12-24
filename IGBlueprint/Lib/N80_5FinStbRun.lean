import IGBlueprint.Lib.N80_5FinStbMea
import IGBlueprint.Lib.N80_5FinStbRay
import IGBlueprint.Lib.N64_3FinMea
import IGBlueprint.Lib.N1_1Cond

/-!
# Node 80.5, `LevelStubs`: the level cuts of neighbouring listed cuts

`Fib`: what is used of one fibre of the entrance law.
`next_eq`: the growth of the listed cut `n + 1` to a level below `s n` is the growth of the listed cut `n`.
`same_order`, `step_order`, `own_facts`: the order of the stubs over one listed cut.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal Real Classical

namespace IGBlueprint.Lib.N80_5FinStb

open IGBlueprint IGBlueprint.Lib IGBlueprint.Root80_5

/-- The window of the field of a history. -/
abbrev big (M : OuterObservation) : Window := win (pt ⁻¹' (M.region \ {pt 0}))

/-- What is used of one fibre of the entrance law. -/
structure Fib (p : PairParameters) (M : OuterObservation) (s : ℕ → ℝ) (P : Measure (markedHistory M)) : Prop where
  prob : IsProbabilityMeasure P
  mono : StrictMono s
  top : Tendsto s atTop atTop
  good : ∀ᵐ x ∂P, ∀ n, Good p (x.1 n) ∧ (x.1 n).outer = M ∧ (x.1 n).modulus = s n ∧ (x.1 n).window ≤ big M
  nest : ∀ᵐ x ∂P, ∀ i n, i < n → (x.1 n).stub.StrictPrefix (x.1 i).stub
  field : ∀ n, Conditional P (fun x => x.1 n) id (fun I J => HasLawOn J (fun x => restrictField I.window x.2) (I.gaussian p))
  tail : TailCoupled p M s P

variable {p : PairParameters} {M : OuterObservation} {s : ℕ → ℝ} {P : Measure (markedHistory M)}

instance : StandardBorelSpace (markedHistory M) :=
  have : StandardBorelSpace (Fld (big M)) := window_std _
  inferInstance

theorem meas_cut (n : ℕ) : Measurable fun x : markedHistory M => x.1 n := (measurable_pi_apply n).comp measurable_fst

theorem meas_stub : Measurable fun J : AnnularCut => J.stub := QMeas.measurable_cut.snd.fst

theorem meas_outer : Measurable fun J : AnnularCut => J.outer := QMeas.measurable_cut.fst

/-- The coded field of the listed cut `n`. -/
abbrev cd (n : ℕ) (x : markedHistory M) : FieldCode := code (x.1 n).window (restrictField (x.1 n).window x.2)

theorem Fib.cd_ae (F : Fib p M s P) (n : ℕ) : AEMeasurable (cd (M := M) n) P := by
  have := F.prob
  exact code_ae p (meas_cut n).aemeasurable (F.good.mono fun x h => ⟨(h n).1.1, (h n).2.2.2⟩) measurable_snd

/-- The law of the listed cut `n` is carried by good cuts. -/
theorem Fib.law (F : Fib p M s P) (n : ℕ) : ∀ᵐ J ∂P.map (fun x => x.1 n), Good p J ∧ J.outer = M ∧ J.modulus = s n ∧ J.window ≤ big M := by
  have := F.prob
  exact QMeas.cut_ae_of_law (P := fun J => Good p J ∧ J.outer = M ∧ J.modulus = s n ∧ J.window ≤ big M) (meas_cut n).aemeasurable
    (F.good.mono fun x h => h n)

theorem Fib.version (F : Fib p M s P) (hV : GrowthVersion p) (n : ℕ) {u : ℝ} (hu : 0 < u) (h : u < s n) :
    ∃ G : AnnularCut × FieldCode → AnnularCut, Measurable G ∧ ∀ᵐ J ∂P.map (fun x => x.1 n), Reads p u G J := by
  have := F.prob
  exact N80_5FinStb.version hV _ hu ((F.law n).mono fun J hJ => ⟨hJ.1, hJ.2.2.1 ▸ h⟩)

/-- What holds for almost every field of almost every cut holds on the fibres. -/
theorem lift {n : ℕ} {κ : AnnularCut → Measure (markedHistory M)} {R : (J : AnnularCut) → Fld J.window → Prop}
    (hκ : ∀ᵐ J ∂P.map (fun x => x.1 n), HasLawOn (κ J) (fun x => restrictField J.window x.2) (J.gaussian p))
    (h : ∀ᵐ J ∂P.map (fun x => x.1 n), ∀ᵐ h ∂J.gaussian p, R J h) :
    ∀ᵐ J ∂P.map (fun x => x.1 n), ∀ᵐ x ∂κ J, R J (restrictField J.window x.2) := by
  filter_upwards [hκ, h] with J h1 h2
  rw [← h1.2] at h2
  exact ae_of_ae_map h1.1 h2

/-- **The listed cut `n` is the growth of the listed cut `n + 1`**, read through the version. -/
theorem Fib.tail_read (F : Fib p M s P) (hp : p.good) (h79 : N79_1) (hs : ∀ n, 0 < s n) (n : ℕ) {G : AnnularCut × FieldCode → AnnularCut} (hG : Measurable G)
    (hR : ∀ᵐ J ∂P.map (fun x => x.1 (n + 1)), Reads p (s n) G J) : ∀ᵐ x ∂P, x.1 n = G (x.1 (n + 1), cd (n + 1) x) := by
  have := F.prob
  obtain ⟨Q, hQ, hlaw⟩ := F.tail n
  obtain ⟨W, hW, hWe⟩ := exists_window p (P.map (fun x => x.1 (n + 1))) ((F.law (n + 1)).mono fun _ h => h.1.1)
  set tl : markedHistory M → ℕ → AnnularCut := fun x k => x.1 (n + 1 + k) with htl
  have hT : Measurable tl := measurable_pi_iff.2 fun k => meas_cut (n + 1 + k)
  have key : ∀ {R : AnnularCut → Prop}, (∀ᵐ J ∂P.map (fun x => x.1 (n + 1)), R J) → ∀ᵐ T ∂P.map tl, R (T 0) := fun {R} h => by
    have e : P.map (fun x => x.1 (n + 1)) = (P.map tl).map fun T => T 0 := by
      rw [Measure.map_map (measurable_pi_apply 0) hT]; rfl
    rw [e] at h
    exact ae_of_ae_map (measurable_pi_apply 0).aemeasurable h
  have hE : MeasurableSet {q : (ℕ → AnnularCut) × (AnnularCut × Fld (big M)) | q.2.1 = G (q.1 0, codeOf (big M) (W (q.1 0)) q.2.2)} := by
    have h0 : Measurable fun q : (ℕ → AnnularCut) × (AnnularCut × Fld (big M)) => q.1 0 := (measurable_pi_apply 0).comp measurable_fst
    exact measurableSet_eq_fun measurable_snd.fst (hG.comp (h0.prodMk ((measurable_codeOf _).comp ((hW.comp h0).prodMk measurable_snd.snd))))
  have : Nonempty (AnnularCut × Fld (big M)) := by
    have : Nonempty (markedHistory M) := (inferInstance : NeZero P) |> fun _ => Measure.nonempty_of_neZero P
    exact this.map fun x => (x.1 0, x.2)
  have h1 := N1_1.ae_of_given hQ hE (by
    filter_upwards [hlaw, key hWe, key (F.law (n + 1)), key hR] with T h1 h2 h3 h4
    have hgr := ((h79 p (T 0) hp h3.1.1 h3.1.2.1 h3.1.2.2).2.2.2.2.2.2.2 (s n) ⟨hs n, h3.2.2.1 ▸ F.mono (Nat.lt_succ_self n)⟩).1
    have hmc : Measurable (code (T 0).window) := by
      have e : code (T 0).window = fun f => codeOf (T 0).window (T 0).window f := by
        funext f; rw [codeOf_eq le_rfl, N21_2.restrictField_self]
      rw [e]
      exact (measurable_codeOf _).comp (measurable_const.prodMk measurable_id)
    have h5 : ∀ᵐ q ∂((T 0).gaussian p).map (fun h => ((T 0).unselectedGrowth p (s n) h, h)), q.1 = G (T 0, code (T 0).window q.2) := by
      have a1 : AEMeasurable (fun h => ((T 0).unselectedGrowth p (s n) h, h)) ((T 0).gaussian p) := hgr.1.prodMk aemeasurable_id
      have a2 : Measurable fun q : AnnularCut × Fld (T 0).window => G (T 0, code (T 0).window q.2) :=
        hG.comp (measurable_const.prodMk (hmc.comp measurable_snd))
      refine (ae_map_iff a1 (measurableSet_eq_fun measurable_fst a2)).2 ?_
      exact h4.mono fun h hh => hh.symm
    rw [← h1.2] at h5
    refine (ae_of_ae_map h1.1 h5).mono fun y hy => ?_
    show y.1 = G (T 0, codeOf (big M) (W (T 0)) y.2)
    rw [h2, codeOf_eq h3.2.2.2]
    exact hy)
  filter_upwards [h1, ae_of_ae_map (meas_cut (n + 1)).aemeasurable hWe, F.good] with x h1 h2 h3
  have h4 : x.1 n = G (x.1 (n + 1), codeOf (big M) (W (x.1 (n + 1))) x.2) := h1
  rwa [h2, codeOf_eq (h3 (n + 1)).2.2.2] at h4

/-- On the fibres over the listed cut `n + 1`, the listed cut `n` is its growth. -/
theorem Fib.tail_fib (F : Fib p M s P) (hp : p.good) (h79 : N79_1) (hV : GrowthVersion p) (hs : ∀ n, 0 < s n) (n : ℕ)
    {κ : AnnularCut → Measure (markedHistory M)} (hκ : Given P (fun x => x.1 (n + 1)) id κ)
    (hl : ∀ᵐ J ∂P.map (fun x => x.1 (n + 1)), HasLawOn (κ J) (fun x => restrictField J.window x.2) (J.gaussian p)) :
    ∀ᵐ J ∂P.map (fun x => x.1 (n + 1)), ∀ᵐ x ∂κ J, x.1 (n + 1) = J ∧ x.1 n = J.unselectedGrowth p (s n) (restrictField J.window x.2) := by
  obtain ⟨G, hG, hR⟩ := F.version hV (n + 1) (hs n) (F.mono (Nat.lt_succ_self n))
  have : Nonempty AnnularCut := by
    have := F.prob
    exact (Measure.nonempty_of_neZero P).map fun x => x.1 0
  filter_upwards [Root79Transport.fiber_given hκ, Root79Transport.ae_given hκ (F.tail_read hp h79 hs n hG hR),
    lift (R := fun J h => G (J, code J.window h) = J.unselectedGrowth p (s n) h) hl hR] with J h1 h2 h3
  filter_upwards [h1, h2, h3] with x h1 h2 h3
  refine ⟨h1, h2.trans ?_⟩
  rw [← h3, ← h1]

end IGBlueprint.Lib.N80_5FinStb
