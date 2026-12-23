import IGBlueprint.Lib.N40_4FinArn
import IGBlueprint.Lib.N40_4FinLva
import IGBlueprint.Lib.N40_4FinSlc

/-!
# Node 40.4: one fibre of the entry history

`Lb`: all almost sure properties of the law of the field given the walls and the entry history. `lb_ae`: almost every fibre has them.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N40_4Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.StrictPlan (run)
open IGBlueprint.Lib.N29_7Fin (Fine)
open IGBlueprint.Lib.N29_8Plane (Hol)
open IGBlueprint.Lib.N42_4Fin (aem_sector ae_fib prob_wp)

variable {p : Seed} {u : StrictPlan} {K : ℝ} {l : Lens} {d : Walls} {n : ℕ} {μ : Measure PlaneField}

abbrev Eh : Type := Option (ℝ × ℤ × PlaneRay × Instructions × (ℝ → N40_2Rep.WL))

/-- The law of the field, given the walls `d` and the entry history `b`. -/
structure Lb (u : StrictPlan) (p : Seed) (d : Walls) (l : Lens) (μ : Measure PlaneField) (n : ℕ) (b : Eh)
    (D : ℕ → ℚ → PlaneField → PlaneField) : Prop where
  good : p.good
  prob : IsProbabilityMeasure μ
  fb : Fb u p d l μ n
  bg : ∀ᵐ h ∂μ, beforeGap u p l h = b
  fine : ∀ᵐ h ∂μ, ∀ N, Fine (run (cut u N) p h).e
  wl : ∃ a a', Wl d a a'
  occ : l.occupied p d
  mD : ∀ N q, AEMeasurable (D N q) μ
  mc : ∀ N q, AEMeasurable (codL (cut u N) p (q : ℚ)) μ
  green : ∀ N (q : ℚ), Erl N q b → GreenGiven μ (readSigma μ fun h => (codL (cut u N) p q h, h - D N q h)) (D N q) (fun _ => 0) (offH (cut u N) p d q)
  harm : ∀ N (q : ℚ), ∀ᵐ h ∂μ, HarmonicDist (h - D N q h) (offH (cut u N) p d q h)
  side : ∀ N (q : ℚ), ∀ᵐ h ∂μ, Sides (cut u N) p q d (D N q) h
  ofd : ∀ N (q : ℚ), ∀ᵐ h ∂μ, ∃ a b, Ofd (cut u N) p q d h a b

theorem Ofd.hol {q : ℝ} {h : PlaneField} {a b : PlaneRay} (O : Ofd u p q d h a b) : Hol (offH u p d q h) :=
  ⟨O.pit.closed, O.pit.conn, O.pit.zero, O.pit.pt⟩

theorem fib_aem {X Z : Type} [MeasurableSpace X] [MeasurableSpace Z] {J : Measure PlaneField} [IsFiniteMeasure J] {F : PlaneField → X}
    {κ : X → Measure PlaneField} (h : Given J F id κ) {f : PlaneField → Z} (hf : AEMeasurable f J) : ∀ᵐ x ∂J.map F, AEMeasurable f (κ x) :=
  (fib_ae h hf.ae_eq_mk).mono fun _ hx => ⟨_, hf.measurable_mk, hx⟩

/-- **The fibres of the entry history.** -/
theorem lb_ae (hp : p.sector K) (hu : u.valid) : ∃ J : Walls → Measure PlaneField, Given (wpField p.r) (walls p) (sectorField p) J ∧
    ∀ᵐ d ∂(wpField p.r).map (walls p), ∀ l : Lens, l.occupied p d → ∃ κ, Given (J d) (beforeGap u p l) id κ ∧
      ∀ᵐ b ∂(J d).map (beforeGap u p l), ∃ n D b', Lb u p d l (κ b) n b' D := by
  have := prob_wp hp
  have h403 := N40_3Fin.n40_3_rep
  have hk : flowing p.q := by rw [show p.q = dual K from hp.2.1]; exact N19_1Cor.dual_flow hp.1
  have hc := fun N => cut_valid hu N
  obtain ⟨J, hJ, hent⟩ := entryStep h403 K p u hp hu
  refine ⟨J, hJ, ?_⟩
  have hbm := Bm.fib (bm_law h403 hp hu) (κ := J) (Q := (wpField p.r).map (walls p)) fun q hq =>
    ae_fib hp hJ (q := fun _ y => q y) (ae_of_ae_map (aem_sector hp) hq)
  have hnic := ae_fib hp hJ (q := fun d y => (∀ l : Lens, l.occupied p d → Nic u p d l y) ∧ Dcd u p y) (nic_ae h403 hp hu)
  have hmf := ae_fib hp hJ (q := fun _ y => Mf u p y) (mf_ae hp hu)
  have hfi := ae_fib hp hJ (q := fun _ y => ∀ N, Fine (run (cut u N) p y).e) (ae_all_iff.2 fun N => (run_mk hp (hc N)).mono fun _ h => h.1)
  have hwl := ae_fib hp hJ (q := fun d _ => ∃ a a', Wl d a a') (wl_ae hp)
  choose D hD using fun N : ℕ => fun q : ℚ => exists_gapRes hp (hc N) hJ q
  have hD' := ae_all_iff.2 fun N => ae_all_iff.2 fun q => hD N q
  filter_upwards [hent, hbm, hnic, hJ.2.2.2.1, hmf, hfi, hwl, hD'] with d a1 a2 a3 a4 a5 a6 a7 a8 l hl
  obtain ⟨κ, hκ, b1⟩ := a1 l hl
  refine ⟨κ, hκ, ?_⟩
  classical
  have g1 := ae_all_iff.2 fun N => ae_all_iff.2 fun q : ℚ => gap_green hu hl.1.1 hκ (n := N) (q := q) (D := D N q)
    (by filter_upwards [a3, a5] with y b1 b2 using ⟨b1.1 l hl, b2, b1.2⟩) (a8 N q).1 ((a8 N q).2.mono fun y ⟨a, b, O⟩ => O.hol)
  have g2 := ae_all_iff.2 fun N => ae_all_iff.2 fun q : ℚ => fib_aem hκ (a8 N q).1.mD
  have g3 := ae_all_iff.2 fun N => ae_all_iff.2 fun q : ℚ => fib_aem hκ (a8 N q).1.mc
  have g4 := ae_all_iff.2 fun N => ae_all_iff.2 fun q : ℚ => fib_ae hκ (a8 N q).1.harm
  have g5 := ae_all_iff.2 fun N => ae_all_iff.2 fun q : ℚ => fib_ae hκ (a8 N q).1.side
  have g6 := ae_all_iff.2 fun N => ae_all_iff.2 fun q : ℚ => fib_ae hκ (a8 N q).2
  have hd := fib_ae hκ (a3.mono fun y hy => (⟨hy.1 l hl, hy.2⟩ : Nic u p d l y ∧ Dcd u p y))
  have hcg := fib_code hκ measurable_cg
  have her := ae_all_iff.2 fun N : ℕ => ae_all_iff.2 fun q : ℚ => fib_code hκ (c := fun b => decide (Erl N q b)) (measurable_to_bool (by
    have : (fun b => decide (Erl N q b)) ⁻¹' {true} = {b | Erl N q b} := by ext b; simp
    rw [this]; exact meas_erl N q))
  filter_upwards [b1, Bm.fib a2 (κ := κ) (Q := (J d).map (beforeGap u p l)) fun q hq => fib_ae hκ hq,
    hd, hcg, hκ.2.2.2.1, g1, g2, g3, g4, g5, g6, fib_ae hκ a6, her] with b c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13
  obtain ⟨n, F⟩ := fb_of hu hk hl.1.1 c1 c2 c3 c4
  have hbg : ∀ᵐ y ∂κ b, beforeGap u p l y = dg l (cg b) := by
    filter_upwards [c3, c4] with y e1 e2
    rw [← dg_cg e1.2, e2]
  refine ⟨n, D, dg l (cg b), hp.2.2.1, c5, F, hbg, c12, a7.exists.choose_spec, hl, c7, c8, fun N q hE => c6 N q ?_, c9, c10, c11⟩
  obtain ⟨y, e1, e2⟩ := (hbg.and (c13 N q)).exists
  rw [e1] at e2
  exact of_decide_eq_true (e2.symm.trans (decide_eq_true hE))

end IGBlueprint.Lib.N40_4Fin
