import IGBlueprint.Lib.N50_2FinLkk

/-!
# Node 50.2, `KerStep`: the assembly

`recStep_of : InnStep → LenStep → SiteStep → RecStep`, and `kerStep_of' : InnStep → LenStep → SiteStep → KerStep`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N50_2Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_4Fin
open IGBlueprint.Lib.N34_5Fin (wls)
open IGBlueprint.Lib.N36_2Fin (flw inR lawR inR_null enc dcd meas_enc meas_dcd dcd_enc Codd given_less)
open IGBlueprint.Lib.N57_2Fin (cond_ae cond_fibre Jc)
open IGBlueprint.Lib.N48_2Fin.Prj (slice_ker)
open IGBlueprint.Lib.N63_1Fin (wd Dep outC)

theorem given_congrG {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y] {P : Measure Ω} {F : Ω → X} {G G' : Ω → Y}
    {κ : X → Measure Y} (h : Given P F G κ) (e : G =ᵐ[P] G') : Given P F G' κ := by
  refine ⟨h.1, h.2.1.congr e, h.2.2.1, h.2.2.2.1, fun A B hA hB => ?_⟩
  rw [← h.2.2.2.2 A B hA hB]
  exact measure_congr (e.mono fun ω h1 => propext (by
    show (_ ∧ G' ω ∈ B) ↔ (_ ∧ G ω ∈ B)
    rw [h1]))

/-- **A conditional law given a finer condition, on an event, in the slices of the coarser condition.** -/
theorem slice_on {Ω S R T : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω] [MeasurableSpace S] [StandardBorelSpace S] [Nonempty S]
    [MeasurableSpace R] [StandardBorelSpace R] [MeasurableSpace T] [StandardBorelSpace T] [Nonempty T] {ν : Measure Ω} [IsFiniteMeasure ν]
    {V : Ω → S} (hV : Measurable V) {E : Set Ω} (hE : NullMeasurableSet E ν) {a : S → Prop} (ha : ∀ᵐ ω ∂ν, ω ∈ E ↔ a (V ω)) {F : Ω → R} {G : Ω → T}
    {J : Measure T} [IsProbabilityMeasure J] (hG : Given (ν.restrict E) F G fun _ => J) (hr : Recovers (ν.restrict E) F V) :
    ∀ᵐ ω ∂ν, ω ∈ E → Given (condDistrib id V ν (V ω)) F G fun _ => J := by
  obtain ⟨t, -, ht, hte⟩ := hE.exists_measurable_superset_ae_eq
  obtain ⟨g, hg, -, hgV⟩ := AeFactor.ae_factor (P := ν) hV (φ := fun ω => if ω ∈ t then (1 : ℝ) else 0) (Measurable.ite ht measurable_const measurable_const)
    (ψ := fun s => if a s then (1 : ℝ) else 0) (by
      filter_upwards [hte.mem_iff, ha] with ω h1 h2
      show (if ω ∈ t then (1 : ℝ) else 0) = if a (V ω) then 1 else 0
      by_cases h : ω ∈ t
      · rw [ite_eq_left h, ite_eq_left (h2.1 (h1.1 h))]
      · rw [ite_eq_right h, ite_eq_right fun h3 => h (h1.2 (h2.2 h3))])
  have hD : MeasurableSet (g ⁻¹' {1}) := hg (measurableSet_singleton 1)
  have e : E =ᵐ[ν] V ⁻¹' (g ⁻¹' {1}) := by
    filter_upwards [hte.mem_iff, hgV] with ω h1 h2
    refine propext ?_
    show ω ∈ E ↔ g (V ω) = 1
    rw [← h1, ← h2]
    by_cases h : ω ∈ t <;> simp [h]
  have gV : Given (ν.restrict E) V id (condDistrib id V ν) := by
    rw [Measure.restrict_congr_set e]
    exact given_restr (given_cond hV.aemeasurable aemeasurable_id) hD
  have h1 := ae_of_ae_map hV.aemeasurable (slice_ker gV (N26_1Fin.stdAe_std _) (K := Kernel.const _ J) hG hr)
  exact (ae_restrict_iff'₀ hE).1 h1

/-- **The record of a host**, from the law of the common disk and the laws of the lenses. -/
theorem recStep_of (h1 : InnStep) (h2 : LenStep) (hs : SiteStep) : RecStep := by
  intro I K z L R hK hR i j hij
  have hk := flw hK.1
  have := fin_R hK (z i) (z j)
  have i1 : StandardBorelSpace PlaneField := LQGMetric.standardBorelSpace_distOn (⊤ : Window)
  have i2 : Nonempty PlaneField := ⟨0⟩
  have i3 : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have i4 : Nonempty HField := ⟨0⟩
  have hJ : IsProbabilityMeasure (Jc K) := N15_8Fin.isProb_field _ _
  have hnull := inR_null hk (hR.two i) (z j)
  obtain ⟨e, f, κ, g1, ⟨-, q, hq, hqe⟩, g3⟩ := h1 I K z L R hK hR i j hij
  set ν := lawR (dual K) (z i) (z j) with hν
  -- measurable versions
  set A := g1.1.mk _ with hAd
  have hA : Measurable A := g1.1.measurable_mk
  have eA : ∀ᵐ h ∂ν, (wal2 L R i j h, e h) = A h := g1.1.ae_eq_mk
  set f' := g1.2.1.mk f with hfd
  have hf : Measurable f' := g1.2.1.measurable_mk
  have ef : f =ᵐ[ν] f' := g1.2.1.ae_eq_mk
  let c : (Walls × Walls) × (Side → ℝ) → RS2 × (Side → ℝ) := fun a => ((enc a.1.1, enc a.1.2), a.2)
  have hc : Measurable c := ((meas_enc.comp (measurable_fst.comp measurable_fst)).prodMk (meas_enc.comp (measurable_snd.comp measurable_fst))).prodMk measurable_snd
  let X : PlaneField → RS2 × (Side → ℝ) := fun h => c (A h)
  have hX : Measurable X := hc.comp hA
  have hcd1 := codd_ae I hK (hR.two i)
  have hcd2 := codd_ae I hK (hR.two j)
  have i5 : Nonempty (RS2 × (Side → ℝ)) := ⟨X 0⟩
  let V : PlaneField → (RS2 × (Side → ℝ)) × (Curve × Curve) := fun h => (X h, bks K ((X h).2, f' h))
  have hV : Measurable V := hX.prodMk ((meas_bks hK).comp ((measurable_snd.comp hX).prodMk hf))
  have i6 : Nonempty ((RS2 × (Side → ℝ)) × (Curve × Curve)) := ⟨V 0⟩
  -- the almost sure facts
  have hG : ∀ᵐ h ∂ν, Gsm K z L R i j X f' q h := by
    filter_upwards [ae_restrict_mem₀ hnull, ae_restrict_of_ae (lk_ae I hK hR hij), ae_restrict_of_ae (hs I K z L R hK hR), eA, ef,
      ae_restrict_of_ae hcd1, ae_restrict_of_ae hcd2, hqe, g3, ae_restrict_of_ae (fct_host I hK hR), ae_restrict_of_ae (low_uni I hK (hR.two j))]
      with h b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11
    have x1 : (X h).1.1 = enc (wls (L i h) (R i h)) := by show enc (A h).1.1 = _; rw [← b4]; rfl
    have x2 : (X h).1.2 = enc (wls (L j h) (R j h)) := by show enc (A h).1.2 = _; rw [← b4]; rfl
    have x3 : (X h).2 = e h := by show (A h).2 = _; rw [← b4]
    refine ⟨b1, b2, b3 i j, by rw [x1]; exact dcd_enc b6, by rw [x2]; exact dcd_enc b7, x1, x2, ?_, fun h => ?_, b10 i j, b11⟩
    · rw [x3, ← b5]; exact b8
    · rw [x3, ← b5]; exact ⟨(b9 h).1, (b9 h).2.1⟩
  -- the law of the field given the walls and the depths
  have hlive : ∀ᵐ h ∂ν, κ (A h) = condDistrib f' X ν (X h) := by
    have k1 : Given ν A f' κ := given_congrG (N27_1Fin.given_congr g1 eA) ef
    have k2 : Given ν A f' fun a => condDistrib f' X ν (c a) :=
      given_more (given_cond hX.aemeasurable hf.aemeasurable) hc (d := fun x => ((dcd x.1.1, dcd x.1.2), x.2))
        (((meas_dcd.comp (measurable_fst.comp measurable_fst)).prodMk (meas_dcd.comp (measurable_snd.comp measurable_fst))).prodMk measurable_snd)
        (ae_of_all _ fun _ => rfl) (by
          filter_upwards [eA, ae_restrict_of_ae hcd1, ae_restrict_of_ae hcd2] with h b1 b2 b3
          show A h = ((dcd (enc (A h).1.1), dcd (enc (A h).1.2)), (A h).2)
          rw [← b1]
          show _ = ((dcd (enc (wls (L i h) (R i h))), dcd (enc (wls (L j h) (R j h)))), e h)
          rw [dcd_enc b2, dcd_enc b3]; rfl)
    exact N27_1Fin.given_unique k1 k2 (N26_1Fin.stdAe_std _)
  have hgd := good_ran (P := ν) hK hX (e := Prod.snd) measurable_snd hf
  refine ⟨(RS2 × (Side → ℝ)) × (Curve × Curve), inferInstance, inferInstance, V, hV, ⟨fun s => dcd s.1.1.1, hG.mono fun h G => G.c1⟩, fun η hη hηe => ?_⟩
  have b1 : ∀ᵐ h ∂ν, condDistrib id V ν (V h) = η (V h) :=
    ae_of_ae_map hV.aemeasurable (condDistrib_ae_eq_of_measure_eq_compProd hV.aemeasurable aemeasurable_id hηe)
  have b2 : ∀ᵐ h ∂ν, condDistrib f' V ν (V h) = (condDistrib id V ν (V h)).map f' := by
    filter_upwards [ae_of_ae_map hV.aemeasurable (condDistrib_comp (μ := ν) hV.aemeasurable aemeasurable_id hf)] with h h3
    simp only [Function.comp_id] at h3
    rw [h3, Kernel.map_apply _ hf]
  have b3 : ∀ᵐ h ∂ν, ∀ n, InU (dual K) (z i) (z j) (wal2 L R i j h) (dn n) →
      Given (condDistrib id V ν (V h)) (cnd K z L R i j n) (lwn K z L R i j n) fun _ => Jc K := by
    refine ae_all_iff.2 fun n => ?_
    obtain ⟨m1, m2⟩ := h2 I K z L R hK hR i j hij dn n
    have m3 := given_less m2 (g := fun x => (((enc x.1.1.1, enc x.1.1.2), x.1.2), x.2))
      (((meas_enc.comp (measurable_fst.comp (measurable_fst.comp measurable_fst))).prodMk
        (meas_enc.comp (measurable_snd.comp (measurable_fst.comp measurable_fst)))).prodMk (measurable_snd.comp measurable_fst) |>.prodMk measurable_snd)
    refine slice_on hV m1 (a := fun s => InU (dual K) (z i) (z j) (dcd s.1.1.1, dcd s.1.1.2) (dn n)) ?_ (F := cnd K z L R i j n) (G := lwn K z L R i j n) m3 ?_
    · filter_upwards [hG] with h G
      show InU _ _ _ (wls (L i h) (R i h), wls (L j h) (R j h)) _ ↔ InU _ _ _ (dcd (X h).1.1, dcd (X h).1.2) _
      rw [G.c1, G.c2]
    · have mq : Measurable fun x : (RS2 × HField) × (ℕ → HField) => q ((dcd x.1.1.1, dcd x.1.1.2), x.1.2) :=
        hq.comp (((meas_dcd.comp (measurable_fst.comp (measurable_fst.comp measurable_fst))).prodMk
          (meas_dcd.comp (measurable_snd.comp (measurable_fst.comp measurable_fst)))).prodMk (measurable_snd.comp measurable_fst))
      refine ⟨m3.1, fun x => ((x.1.1, (q ((dcd x.1.1.1, dcd x.1.1.2), x.1.2)).1), bks K (q ((dcd x.1.1.1, dcd x.1.1.2), x.1.2))),
        ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp mq)).prodMk ((meas_bks hK).comp mq), ?_⟩
      filter_upwards [ae_restrict_of_ae hG] with h G
      have r1 : q ((dcd (cnd K z L R i j n h).1.1.1, dcd (cnd K z L R i j n h).1.1.2), (cnd K z L R i j n h).1.2) = ((X h).2, f' h) := by
        show q ((dcd (enc _), dcd (enc _)), _) = _
        rw [← G.e1, ← G.e2, G.c1, G.c2]; exact G.rd
      have r2 : (cnd K z L R i j n h).1.1 = (X h).1 := Prod.ext G.e1.symm G.e2.symm
      show ((_, _), bks K _) = V h
      rw [r1, r2]
  filter_upwards [hG, hlive, hgd, b1, b2, b3, cond_ae (P := ν) hV hG, cond_fibre (P := ν) hV, eA, g3] with h₀ G₀ c1 c2 c3 c4 c5 c6 c7 c8 c9 hcl
  rw [← c3]
  obtain ⟨d1, -, d3⟩ := c9 hcl
  have hlv : Dep (X h₀).2 ∧ condDistrib f' X ν (X h₀) = (wd K (X h₀).2).field K := by
    rw [(G₀.dep hcl).1]
    refine ⟨(G₀.fct hcl).pre.dep, ?_⟩
    rw [← c1, ← c8, d3]; rfl
  have hgood := c2 hlv
  rw [show condDistrib f' (fun ω => (X ω, bks K ((X ω).2, f' ω))) ν (X h₀, bks K ((X h₀).2, f' h₀)) = (condDistrib id V ν (V h₀)).map f' from c4] at hgood
  have hP := pt_of (μ := condDistrib id V ν (V h₀)) hf hq G₀ hcl (by
    filter_upwards [c6, c7] with h t1 t2
    exact ⟨t1, congrArg Prod.fst t2, congrArg Prod.snd t2⟩) hgood c5
  exact hP.fib hK

/-- **The kernel part**, from the law of the common disk and the laws of the lenses. -/
theorem kerStep_of' (h1 : InnStep) (h2 : LenStep) (hs : SiteStep) : KerStep := kerStep_of (recStep_of h1 h2 hs) hs

end IGBlueprint.Lib.N50_2Fin
