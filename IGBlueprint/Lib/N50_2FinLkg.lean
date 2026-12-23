import IGBlueprint.Lib.N50_2FinLkf
import IGBlueprint.Lib.N47_2FinLawTwr
import IGBlueprint.Lib.N47_2FinLawFit

/-!
# Node 50.2, `KerStep`: the cells of the closing chord for random depths

`good_ran`: if the conditional law of the field, given an observation which determines the depths, is the law of the word of the depths, then the cells between
the two sides are as in 47.2 under the conditional law given the observation and the two sides. `exists_code`: each disk between the sides has a code.
`act_ind`: the fields of codes with different disks are independent.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N50_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint (jointGraph)
open IGBlueprint.Lib.N47_2Fin (gaps gap_sub)
open IGBlueprint.Lib.N47_2FinLaw (GoodAt Cod Rel Btw Into tower pair_fibre cham_eq first_mem)
open IGBlueprint.Lib.N63_1Fin (wd Dep ft outC chd meas_wd)

variable {K : ℝ}

/-- **The cells for random depths.** -/
theorem good_ran {Ω C : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω] [MeasurableSpace C] [StandardBorelSpace C] [Nonempty C]
    [StandardBorelSpace HField] {P : Measure Ω} [IsFiniteMeasure P] (hK : narrow K) {X : Ω → C} (hX : Measurable X) {e : C → Side → ℝ}
    (he : Measurable e) {f : Ω → HField} (hf : Measurable f) :
    ∀ᵐ ω ∂P, Dep (e (X ω)) ∧ condDistrib f X P (X ω) = (wd K (e (X ω))).field K →
      GoodAt K (N64_2Fin.base K (wd K (e (X ω)))) (bks K (e (X ω), f ω)).1 (bks K (e (X ω), f ω)).2
        ((condDistrib f (fun ω => (X ω, bks K (e (X ω), f ω))) P (X ω, bks K (e (X ω), f ω))).map (centeredOut (dual K))) := by
  have hm : Measurable (centeredOut (dual K)) := N56_9Fin.meas_out (dual K)
  set W : Ω → Curve × Curve := fun ω => bks K (e (X ω), f ω) with hWd
  have hW : Measurable W := (meas_bks hK).comp ((he.comp hX).prodMk hf)
  refine tower (P := P) (d := X) (W := W) (y := f)
    (p := fun x : C × (Curve × Curve) => Dep (e x.1) ∧ condDistrib f X P x.1 = (wd K (e x.1)).field K →
      GoodAt K (N64_2Fin.base K (wd K (e x.1))) x.2.1 x.2.2 ((condDistrib f (fun ω => (X ω, W ω)) P x).map (centeredOut (dual K)))) hX hW hf ?_ ?_
  · have hl : MeasurableSet {x : C × (Curve × Curve) | Dep (e x.1) ∧ condDistrib f X P x.1 = (wd K (e x.1)).field K} := by
      have h1 : MeasurableSet {c : C | (condDistrib f X P c).map (fun g => g) = (wd K (e c)).field K} :=
        N47_2FinLaw.meas_law (condDistrib f X P) (A := fun _ g => g) measurable_snd
          ((N42_1Fin.measurable_wfield K).comp ((meas_wd K).comp he))
      have h2 : MeasurableSet {c : C | Dep (e c)} := he N63_1Fin.meas_dep
      have h3 : MeasurableSet {c : C | Dep (e c) ∧ condDistrib f X P c = (wd K (e c)).field K} := by
        refine (h2.inter h1).congr (Set.ext fun c => and_congr_right fun _ => ?_)
        show (condDistrib f X P c).map id = _ ↔ _
        rw [Measure.map_id]
      exact measurable_fst h3
    have hg := meaStep K hK.1 (fun x : C × (Curve × Curve) => N64_2Fin.base K (wd K (e x.1))) (fun x => x.2.1) (fun x => x.2.2)
      ((meas_base hK).comp (he.comp measurable_fst)) (measurable_fst.comp measurable_snd) (measurable_snd.comp measurable_snd)
      ((condDistrib f (fun ω => (X ω, W ω)) P).map (centeredOut (dual K))) (Kernel.IsMarkovKernel.map _ hm) (P.map fun ω => (X ω, W ω)) inferInstance
    refine (hl.compl.nullMeasurableSet.union hg).congr (ae_of_all _ fun x => propext ?_)
    show (x ∈ _ ∨ GoodAt _ _ _ _ _) ↔ (_ → GoodAt _ _ _ _ _)
    rw [Kernel.map_apply _ hm]
    exact ⟨fun h h1 => h.resolve_left fun h2 => h2 h1, fun h => (em _).elim (fun h1 => Or.inr (h h1)) Or.inl⟩
  · filter_upwards [pair_fibre (P := P) hX hW hf (live := fun _ => True) (f := fun c g => bks K (e c, g)) (ae_of_all _ fun _ _ => rfl)]
      with c a1 θ hθ hθe hpr
    by_cases hl : Dep (e c) ∧ condDistrib f X P c = (wd K (e c)).field K
    · obtain ⟨b1, b2⟩ := a1 trivial ((meas_bks hK).comp measurable_prodMk_left).aemeasurable
      rw [b1, b2, hl.2] at hpr
      rw [b2, hl.2]
      filter_upwards [good_fix hK hl.1 hpr] with b h1 _
      rw [hθe] at h1; exact h1
    · exact ae_of_all _ fun b h => absurd h hl

/-! ### The disks between the two sides -/

variable {e : Side → ℝ} {g : HField}

/-- One of the sides enters the open half-plane. -/
theorem Fct.into (F : Fct K e g) : Into (outC K (e, g) .left) (outC K (e, g) .right) := by
  obtain ⟨s, hs⟩ := N63_1Fin.some_active F.pre.dep
  have h1 : e s.opp ≠ 0 := fun h1 => hs ((N63_1Fin.ft_pole s).2 h1)
  have h2 : 0 < |e s.opp| := abs_pos.2 h1
  have h3 : s.opp.sign * s.opp.sign = 1 := by cases s <;> simp [Side.opp, Side.sign]
  obtain ⟨x, hx0, hx1⟩ := exists_rat_btwn h2
  obtain ⟨y, hy⟩ : ∃ y : ℚ, s.opp.sign * (y : ℝ) = x := by
    cases s
    · exact ⟨x, by show (1 : ℝ) * (x : ℝ) = x; ring⟩
    · exact ⟨-x, by show (-1 : ℝ) * ((-x : ℚ) : ℝ) = x; push_cast; ring⟩
  have h4 := F.mis s.opp y (by rw [hy]; exact hx0) (by rw [hy]; exact hx1)
  refine N64_2Fin.into_of F.pre.tri (z := (y : ℝ)) (fun h5 => ?_) h4
  rw [h5, mul_zero] at hy
  rw [← hy] at hx0; exact lt_irrefl _ hx0

/-- **A disk between two curves has a code.** -/
theorem exists_code {Z : BankPair} {Y : Curve} {p : Word × ℝ} {ν : Measure HField} (ho : frontierOrder (Z .left) (Z .right) Y) (hI : Into (Z .left) (Z .right))
    (hG : GoodAt K p (Z .left) (Z .right) ν) {D : Chamber} (hD : D ∈ gaps Z) :
    ∃ n c, Btw (Z .left) (Z .right) n ∧ Rel K p (Z .left) (Z .right) n c ∧ c.cham = D := by
  have hD' := hD
  obtain ⟨⟨f₀, hf₀⟩, ⟨V, hV, hU⟩, -⟩ := hD'
  have hDo : IsOpen D.U := hf₀.1.1.1.2.1.1
  have hDn : D.U.Nonempty := hf₀.1.1.1.2.1.2.nonempty
  have hm := first_mem hDo hDn fun h1 => N17_2Comp.pole_not_mem_half ((gap_sub hD).1 h1)
  set j := sInf {i | pt (planeList i) ∈ D.U} with hj
  have hjV : planeList j ∈ V := by
    rw [hU] at hm; obtain ⟨w, hw, e⟩ := hm
    rw [← OnePoint.coe_injective e]; exact hw
  have hB : Btw (Z .left) (Z .right) j := ⟨V, hV, hjV⟩
  obtain ⟨i, hi, c, hc, z, hz, e⟩ := hG.ex hI j hB
  have e2 : c.f '' H = V := by
    obtain ⟨z', -, -, -, rfl⟩ := hV
    rw [hc.geom.comp hz, e, connectedComponentIn_eq hjV]
  have h1 : pt (planeList i) ∈ D.U := by
    obtain ⟨w, hw, e1⟩ := hc.base
    rw [hU, ← e1]; exact ⟨_, e2 ▸ mem_image_of_mem _ hw, rfl⟩
  have h2 : i = j := le_antisymm hi (Nat.sInf_le h1)
  subst h2
  exact ⟨_, c, hB, hc, cham_eq ho hc hD hm⟩

/-- Two codes of one number have the same disk. -/
theorem cham_uni {L R Y : Curve} {p : Word × ℝ} {n : ℕ} {c c' : Cod} (ho : frontierOrder L R Y) (hB : Btw L R n) (hc : Rel K p L R n c)
    (hc' : Rel K p L R n c') : c.cham = c'.cham := by
  obtain ⟨V, hV, hn⟩ := hB
  obtain ⟨A, ⟨hA, hU⟩, -⟩ := ho.2.2.2.2.2.2.1 V hV
  have h1 : pt (planeList n) ∈ A.U := by rw [hU]; exact ⟨_, hn, rfl⟩
  rw [cham_eq ho hc hA h1, cham_eq ho hc' hA h1]

/-- **The fields of codes with different disks are independent.** -/
theorem act_ind {L R Y : Curve} {p : Word × ℝ} {ν : Measure HField} (ho : frontierOrder L R Y) (hG : GoodAt K p L R ν) [IsProbabilityMeasure ν] {ι : Type} [Finite ι]
    (x : ι → ℕ × Cod) (hx : ∀ i, Btw L R (x i).1 ∧ Rel K p L R (x i).1 (x i).2) (hne : Pairwise fun i j => (x i).2.cham ≠ (x j).2.cham) :
    iIndepFun (fun i => (x i).2.act K) ν := by
  have := Fintype.ofFinite ι
  have hN : Function.Injective fun i => (x i).1 := fun i j hij => by
    by_contra h
    have hij' : (x i).1 = (x j).1 := hij
    exact hne h (cham_uni ho (hx i).1 (hx i).2 (by rw [hij']; exact (hx j).2))
  rcases isEmpty_or_nonempty ι with h0 | ⟨⟨i₀⟩⟩
  · exact iIndepFun_iff_measure_inter_preimage_eq_mul.2 fun S sets _ => by
      rw [Finset.eq_empty_of_isEmpty S]; simp
  set c : ℕ → Cod := Function.extend (fun i => (x i).1) (fun i => (x i).2) fun _ => (x i₀).2 with hc
  have hci : ∀ i, c (x i).1 = (x i).2 := fun i => hN.extend_apply _ _ i
  have h1 := hG.ind (Finset.univ.image fun i => (x i).1) (fun n hn => by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hn; exact (hx i).1) c (fun n hn => by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hn; rw [hci]; exact (hx i).2)
  have h2 := h1.precomp (g := fun i : ι => (⟨(x i).1, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩ : (Finset.univ.image fun i => (x i).1 : Finset ℕ)))
    fun i j hij => hN (congrArg Subtype.val hij)
  have e : (fun i => (x i).2.act K) = fun i => (c (x i).1).act K := funext fun i => by rw [hci]
  rw [e]; exact h2

end IGBlueprint.Lib.N50_2Fin
