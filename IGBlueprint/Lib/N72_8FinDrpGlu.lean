import IGBlueprint.Lib.N72_8FinDry

/-!
# Node 72.8, `PlaneToDisk`: gluing two spaces, and the turned pair

`glue`: two random elements with the same law of one reading live on one space; the second space need not be standard, only almost surely coded (`StdAe`). `bk p w`: the pair of the
disk with driver `0`, turned to the start `w`, with the constant of the plane. `rec_law`: its law is the law at the first full turn of the plane ray. The constant is
`lat p 0 (-1)`, that is minus the period, for every start (`dfl_bk`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_8Fin.Drp

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N22_1Fin (StdAe)
open IGBlueprint.Lib.N72_3Fin (Fit hK0)
open IGBlueprint.Lib.N72_4Fin (one dfl srcP pth crc)
open IGBlueprint.Lib.N72_8Fin.Dry (lat xs)
open IGBlueprint.Lib.N72_8Fin.Lst (cst)
open IGBlueprint.Lib.N36_2Fin.Rad (rot)
open IGBlueprint.Lib.N40_2Rep (turnA measurable_turnA turnA_turnA)

/-! ### The gluing -/

theorem stdAe_ac {Ω : Type} [MeasurableSpace Ω] {P Q : Measure Ω} (h : StdAe P) (hQ : Q ≪ P) : StdAe Q := by
  obtain ⟨S, i1, i2, c, d, hc, hd, hdc⟩ := h
  exact ⟨S, i1, i2, c, d, hc, hd, hQ.ae_le hdc⟩

/-- **The gluing.** -/
theorem glue {X M D : Type} [MeasurableSpace X] [MeasurableSpace M] [MeasurableSpace D] {μ : Measure X} [IsProbabilityMeasure μ] {P : Measure D} [IsProbabilityMeasure P]
    (hμ : StdAe μ) (hP : StdAe P) {F : X → M} (hF : AEMeasurable F μ) {G : D → M} (hG : Measurable G) (hM : StdAe (P.map G)) (e : μ.map F = P.map G) :
    ∃ (S : Type) (_ : MeasurableSpace S) (Q : Measure (X × S)) (d : S → D), IsProbabilityMeasure Q ∧ Measurable d ∧ Q.map Prod.fst = μ ∧ Q.map (fun y => d y.2) = P ∧
      (∀ᵐ y ∂Q, G (d y.2) = F y.1) ∧ ∀ C : D → Prop, (∀ᵐ y ∂Q, C (d y.2)) → ∀ᵐ z ∂P, C z := by
  have hP' := hP
  obtain ⟨S, _, _, c, d, hc, hd, hdc⟩ := hP
  obtain ⟨T, _, _, cM, dM, hcM, hdM, hdcM⟩ := hM
  have : Nonempty D := P.nonempty_of_neZero
  have : Nonempty S := ⟨c (Classical.arbitrary D)⟩
  have hm : Measurable fun z => (G z, c z) := hG.prodMk hc
  have : IsProbabilityMeasure (P.map fun z => (G z, c z)) := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  set Λ := P.map fun z => (G z, c z) with hΛ
  set κ : Kernel M S := Λ.condKernel with hκd
  have hκ : Λ = (P.map G) ⊗ₘ κ := by
    have h := Λ.disintegrate κ
    have e1 : Λ.fst = P.map G := by rw [Measure.fst, hΛ, Measure.map_map measurable_fst hm]; rfl
    rw [e1] at h; exact h.symm
  set F' := hF.mk F with hF'
  have mF' : Measurable F' := hF.measurable_mk
  have eF : F =ᵐ[μ] F' := hF.ae_eq_mk
  have e' : μ.map F' = P.map G := by rw [← e, Measure.map_congr eF]
  set Q : Measure (X × S) := μ ⊗ₘ κ.comap F' mF' with hQ
  have q1 : Q.map Prod.fst = μ := Measure.fst_compProd μ _
  have mm : Measurable fun y : X × S => (F' y.1, y.2) := (mF'.comp measurable_fst).prodMk measurable_snd
  have q2 : Q.map (fun y => (F' y.1, y.2)) = Λ := by
    refine Measure.ext fun N hN => ?_
    rw [Measure.map_apply mm hN, hQ, Measure.compProd_apply (mm hN), hκ, Measure.compProd_apply hN, ← e', lintegral_map (Kernel.measurable_kernel_prodMk_left hN) mF']
    rfl
  have q3 : Q.map (fun y => d y.2) = P := by
    have h1 : Q.map (fun y => d y.2) = (Q.map fun y => (F' y.1, y.2)).map fun z => d z.2 := by
      rw [Measure.map_map (g := fun z : M × S => d z.2) (hd.comp measurable_snd) mm]; rfl
    rw [h1, q2, hΛ, Measure.map_map (g := fun z : M × S => d z.2) (hd.comp measurable_snd) hm]
    exact (Measure.map_congr hdc).trans Measure.map_id
  have md : Measurable fun y : X × S => d y.2 := hd.comp measurable_snd
  have a1 : ∀ᵐ z ∂Λ, cM (G (d z.2)) = cM z.1 := by
    refine (ae_map_iff hm.aemeasurable (measurableSet_eq_fun (hcM.comp (hG.comp (hd.comp measurable_snd))) (hcM.comp measurable_fst))).2 ?_
    filter_upwards [hdc] with z hz
    show cM (G (d (c z))) = cM (G z)
    rw [hz]
  have a2 : ∀ᵐ y ∂Q, cM (G (d y.2)) = cM (F' y.1) := by
    rw [← q2] at a1; exact ae_of_ae_map mm.aemeasurable a1
  have a3 : ∀ᵐ y ∂Q, dM (cM (F' y.1)) = F' y.1 := by
    have h := hdcM
    rw [← e'] at h
    have h := ae_of_ae_map mF'.aemeasurable h
    rw [← q1] at h
    exact ae_of_ae_map measurable_fst.aemeasurable h
  have a4 : ∀ᵐ y ∂Q, dM (cM (G (d y.2))) = G (d y.2) := by
    have h := ae_of_ae_map hG.aemeasurable hdcM
    rw [← q3] at h
    exact ae_of_ae_map md.aemeasurable h
  have a5 : ∀ᵐ y ∂Q, F y.1 = F' y.1 := by
    have h := eF
    rw [← q1] at h
    exact ae_of_ae_map measurable_fst.aemeasurable h
  have hQs : StdAe Q := by
    obtain ⟨X', _, _, c', d', hc', hd', hdc'⟩ := hμ
    refine ⟨X' × S, inferInstance, inferInstance, Prod.map c' id, Prod.map d' id, hc'.prodMap measurable_id, hd'.prodMap measurable_id, ?_⟩
    rw [← q1] at hdc'
    filter_upwards [ae_of_ae_map measurable_fst.aemeasurable hdc'] with y hy using Prod.ext hy rfl
  refine ⟨S, inferInstance, Q, d, inferInstance, hd, q1, q3, ?_, fun C hC => ?_⟩
  · filter_upwards [a2, a3, a4, a5] with y b2 b3 b4 b5
    rw [← b4, b2, b3, b5]
  · have := N27_3Fin.ae_map_std' (p := C) hQs md.aemeasurable (by rw [q3]; exact hP') hC
    rwa [q3] at this

/-! ### The turned pair -/

variable {p : ConeProfile}

/-- The path with driver `0`, turned to the start `w`, the mark one turn below. -/
def bkr (w : ℝ) (r : Radial) : Radial := turnA 1 w (N20_1R.Sh (-(2 * π)) r)

/-- **The pair with driver `0`, turned to the start `w`**, with the constant of the plane. -/
def bk (p : ConeProfile) (w : ℝ) (u : DiskPair) : DiskPair := (bkr w u.1, rot (-w) (-(cst p * w) + lat p 0 (-1)) u.2)

theorem bk_W (w : ℝ) (u : DiskPair) : (bk p w u).1.W = fun t => w + u.1.W t := funext fun _ => add_comm _ _

/-- The joint measurability in the start and the path. -/
theorem meas_bkr : Measurable fun z : ℝ × Radial => bkr z.1 z.2 := by
  have h1 : Measurable fun z : ℝ × Radial => turnA 1 z.1 z.2 := by
    have hobs := RadTransfer.measurable_obs
    have hm : Measurable fun z : ℝ × Radial => ((turnA 1 z.1 z.2).W, (turnA 1 z.1 z.2).V, (turnA 1 z.1 z.2).life,
        decide (Continuous (turnA 1 z.1 z.2).W ∧ ∀ i, Continuous ((turnA 1 z.1 z.2).V i))) := by
      have e : (fun z : ℝ × Radial => ((turnA 1 z.1 z.2).W, (turnA 1 z.1 z.2).V, (turnA 1 z.1 z.2).life,
          decide (Continuous (turnA 1 z.1 z.2).W ∧ ∀ i, Continuous ((turnA 1 z.1 z.2).V i)))) =
          (fun y : ℝ × (ℝ≥0 → ℝ) × (ℕ → ℝ≥0 → ℝ) × ℝ≥0∞ × Bool =>
            ((fun s => y.2.1 s + y.1, fun i s => if i < 1 then y.2.2.1 i s + y.1 else y.2.2.1 i s, y.2.2.2.1, y.2.2.2.2) :
              (ℝ≥0 → ℝ) × (ℕ → ℝ≥0 → ℝ) × ℝ≥0∞ × Bool)) ∘
          (fun z : ℝ × Radial => (z.1, z.2.W, z.2.V, z.2.life, decide (Continuous z.2.W ∧ ∀ i, Continuous (z.2.V i)))) := by
        funext z
        simp only [Function.comp_apply, Prod.mk.injEq]
        exact ⟨rfl, rfl, rfl, decide_eq_decide.2 N40_2Rep.continuous_turnA_iff⟩
      rw [e]
      refine Measurable.comp ?_ (measurable_fst.prodMk (hobs.comp measurable_snd))
      refine (Measurable.of_eval fun s => by fun_prop).prodMk (Measurable.prodMk ?_ measurable_snd.snd.snd)
      refine Measurable.of_eval fun i => Measurable.of_eval fun s => ?_
      have h1 : Measurable fun y : ℝ × (ℝ≥0 → ℝ) × (ℕ → ℝ≥0 → ℝ) × ℝ≥0∞ × Bool => y.2.2.1 i s :=
        (measurable_pi_apply s).comp ((measurable_pi_apply i).comp measurable_snd.snd.fst)
      by_cases hi : i < 1
      · simp only [hi, ite_true]; exact h1.add measurable_fst
      · simp only [hi, ite_false]; exact h1
    intro S hS
    obtain ⟨T, hT, rfl⟩ := hS
    exact hm hT
  exact h1.comp (measurable_fst.prodMk ((N20_1R.measurable_Sh _).comp measurable_snd))

/-- The turn of the field. -/
def rrc (p : ConeProfile) (w : ℝ) (g : DiskField) : DiskField := rot (-w) (-(cst p * w) + lat p 0 (-1)) g

/-- The turn of the field, in the field and the start. -/
def rrb (p : ConeProfile) (q : DiskField × ℝ) : DiskField := rrc p q.2 q.1

theorem meas_rrb (p : ConeProfile) : Measurable (rrb p) := by
  exact N29_2.measurable_pullAdd_chartFamily (Ω := ℝ) (U := dWin) (V := dWin) (fun c w => cis (-c) * w) (fun c _ => -(cst p * c) + lat p 0 (-1))
    (fun c => (N36_2Fin.Rad.bij_turn (-c)).1) (fun c => (N36_2Fin.Rad.bij_turn (-c)).2.injOn) (fun c => (N36_2Fin.Rad.bij_turn (-c)).2.mapsTo)
    (fun w _ => by unfold cis; fun_prop) (fun c => continuousOn_const) (fun w _ => by fun_prop)

theorem meas_bk₂ (p : ConeProfile) : Measurable fun z : ℝ × DiskPair => rrb p (z.2.2, z.1) := by
  have h : Measurable fun z : ℝ × DiskPair => ((z.2.2, z.1) : DiskField × ℝ) := Measurable.prodMk measurable_snd.snd measurable_fst
  exact Measurable.comp (g := rrb p) (f := fun z : ℝ × DiskPair => ((z.2.2, z.1) : DiskField × ℝ)) (meas_rrb p) h

theorem meas_bk₁ : Measurable fun z : ℝ × DiskPair => bkr z.1 z.2.1 := by
  have h : Measurable fun z : ℝ × DiskPair => ((z.1, z.2.1) : ℝ × Radial) := Measurable.prodMk measurable_fst measurable_snd.fst
  exact Measurable.comp (g := fun z : ℝ × Radial => bkr z.1 z.2) (f := fun z : ℝ × DiskPair => ((z.1, z.2.1) : ℝ × Radial)) meas_bkr h

theorem meas_bk (p : ConeProfile) : Measurable fun z : ℝ × DiskPair => bk p z.1 z.2 := Measurable.prodMk meas_bk₁ (meas_bk₂ p)

/-- The constant between the plane and the disk. -/
theorem cst_eq (hp : Fit p) (w : ℝ) : (xs p).C - (w + p.c * (w - 2 * π) / 2) / Real.sqrt p.K - p.C = -(cst p * w) + lat p 0 (-1) := by
  obtain ⟨h1, h2, -, -, -⟩ := N72_4Fin.src_facts hp
  have h1 : (xs p).q = p.K := h1
  have h2 : (xs p).ρ = p.c := h2
  have hs := Real.sqrt_pos.2 (hK0 hp)
  have e1 : (xs p).C = π * chi p.K / 2 - p.c * π / (2 * Real.sqrt p.K) := by
    unfold Seed.C Seed.σ; rw [h1, h2]
  have e2 := N72_5Fin.chi_dual' (hK0 hp)
  have e3 : lam p.K = π / Real.sqrt p.K := rfl
  rw [e1]; unfold ConeProfile.C cst lat period
  rw [e2, e3]; push_cast; field_simp; ring

/-- **The law at the start `w`** is the law of the turned pair. -/
theorem rec_law (hp : Fit p) (w : ℝ) : diskK p.K (-p.b) (xs p).C (.reciprocal w (w - 2 * π) p.c) = (one p 0).map (bk p w) := by
  have hK := hK0 hp
  have hc := N72_3Fin.low hp
  have ha := N72_4Fin.rec_legal hc w
  have hb := N72_4Fin.one_legal' hc 0
  have e : one p 0 = (diskK p.K (-p.b) (xs p).C (.reciprocal w (w - 2 * π) p.c)).map fun x => (pth (0 - w) x.1, rot (-(0 - w)) (cst p * w - lat p 0 (-1)) x.2) := by
    refine N36_2Fin.Rad.kernel_image hK ha.1 (N24_2Fin.not_killed_of_legal ha) hb.1 (N24_2Fin.not_killed_of_legal hb) (N72_4Fin.turns_pth hK hc) fun z _ => ?_
    have h1 : (CircleWord.one 0 0 p.c).harmonic p.K p.C z =
        p.C - (0 + p.c * 0 / 2) / Real.sqrt p.K - 2 / Real.sqrt p.K * (1 - z * cis (-0)).arg - p.c / Real.sqrt p.K * (1 - z * cis (-0)).arg :=
      N34_5FinDsk.harm_rec p.K p.C 0 0 p.c z
    have e1 : ∀ x y : ℝ, cis (x + y) = cis x * cis y := fun x y => by unfold cis; rw [← Complex.exp_add]; congr 1; push_cast; ring
    have e2 : cis (2 * π) = 1 := by unfold cis; push_cast; exact Complex.exp_two_pi_mul_I
    have e3 : cis (-(0 - w)) * z * cis (-w) = z * cis (-0) := by
      rw [mul_comm (cis _) z, mul_assoc, ← e1]; congr 2; ring
    have e4 : cis (-(w - 2 * π)) = cis (-w) := by rw [neg_sub, sub_eq_add_neg, e1, e2, one_mul]
    rw [h1, N34_5FinDsk.harm_rec, e4, e3]
    linear_combination -cst_eq hp w
  set μ₀ := diskK p.K (-p.b) (xs p).C (.reciprocal w (w - 2 * π) p.c)
  have m1 : Measurable fun x : DiskPair => (pth (0 - w) x.1, rot (-(0 - w)) (cst p * w - lat p 0 (-1)) x.2) :=
    (((N20_1R.measurable_Sh _).comp (measurable_turnA 1 _)).comp measurable_fst).prodMk ((N36_2Fin.Rad.meas_rot _ _).comp measurable_snd)
  have m2 : Measurable (bk p w) := Measurable.comp (g := fun z : ℝ × DiskPair => bk p z.1 z.2) (f := fun u => (w, u)) (meas_bk p) measurable_prodMk_left
  rw [e, Measure.map_map m2 m1]
  refine (Measure.map_congr (ae_of_all _ fun x => ?_)).trans Measure.map_id |>.symm
  refine Prod.ext ?_ ?_
  · show turnA 1 w (N20_1R.Sh (-(2 * π)) (N20_1R.Sh (2 * π) (turnA 1 (0 - w) x.1))) = x.1
    rw [N20_1R.Sh_Sh, turnA_turnA, sub_add_cancel]
    exact N40_2Rep.turnA_zero _
  · show rot (-w) (-(cst p * w) + lat p 0 (-1)) (rot (-(0 - w)) (cst p * w - lat p 0 (-1)) x.2) = x.2
    rw [Lst.rot_comp, show -w + -(0 - w) = 0 by ring, show -(cst p * w) + lat p 0 (-1) + (cst p * w - lat p 0 (-1)) = 0 by ring, Lst.rot_zero]

/-- **The field in turns does not see the turn**, up to the period. -/
theorem dfl_bk (hp : Fit p) (w : ℝ) (u : DiskPair) (s : Side) {B : Window} (hB : points B ⊆ H) (hi : InjOn (crc 0) (points B)) :
    dfl p 0 u.2 s B = shift (dfl p w (bk p w u).2 s B) (lat p 0 (-1)) := by
  have h := Slr.dfl_turn p 0 w (-(cst p * w) + lat p 0 (-1)) u.2 s hB hi
  rw [zero_add] at h
  have e : -(chi (dual p.K) + p.circular.strength p.K) * w - (-(cst p * w) + lat p 0 (-1)) = -lat p 0 (-1) := by
    have h1 : p.circular.strength p.K = chi p.K + (2 + p.c) / (2 * Real.sqrt p.K) := by
      unfold CircleWord.strength; rw [N72_4Fin.circular_total]
    have hs := Real.sqrt_pos.2 (hK0 hp)
    rw [h1, N72_5Fin.chi_dual' (hK0 hp)]; unfold cst; field_simp; ring
  show _ = shift (dfl p w (rot (-w) (-(cst p * w) + lat p 0 (-1)) u.2) s B) _
  rw [h, e, N21_2Fin.shift_shift, neg_add_cancel, N21_2Fin.shift_zero]

end IGBlueprint.Lib.N72_8Fin.Drp
