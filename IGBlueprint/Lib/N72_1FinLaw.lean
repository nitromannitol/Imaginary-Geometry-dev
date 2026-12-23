import IGBlueprint.Lib.N72_1FinGra
import IGBlueprint.Lib.N72_6FinFib
import IGBlueprint.Lib.N72_6FinReaDefs

/-!
# Node 72.1: the law of the disks given the banks, for one profile

ADAPTED COPY of `comp_of` and `law_of` of `N72_6FinPtB`, for one good profile with `p.a₀ ≤ p.r` and without `p.c < avoid p.K`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_1Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N72_6Fin
open IGBlueprint.Lib.N66_1Fin (Heights)

attribute [-instance] curveTopology

variable {p : ConeProfile} {Z : BankPair}

/-- **From the fields and the graphs to the law of the disks.** -/
theorem comp_one (hK : 0 < p.K) {d : Chamber → RoundCell} {J : Measure DiskPair} (hd : ∀ C ∈ Z.disks, Cell p Z C (d C)) (hF : FieldLaw p Z d J)
    (hG : ∀ C ∈ Z.disks, ∀ᵐ x ∂J, C.piece (p.lift x) = (graphPath p.K ((d C).b.innerWord p.K) (cellField p (d C) x)).map ((d C).f ∘ exchange)) :
    (∀ C ∈ Z.disks, HasLawOn J (fun x => ((C.piece (p.lift x)).map (exchange ∘ InverseOn (d C).f (closure half)), cellField p (d C) x))
      (paired p.K ((d C).b.innerWord p.K))) ∧
    iIndepFun (fun C : Z.disks => fun x => ((C.val.piece (p.lift x)).map (exchange ∘ InverseOn (d C.val).f (closure half)), cellField p (d C.val) x)) J := by
  have hq : ∀ C ∈ Z.disks, ∀ᵐ x ∂J, ((C.piece (p.lift x)).map (exchange ∘ InverseOn (d C).f (closure half)), cellField p (d C) x) =
      (graphPath p.K ((d C).b.innerWord p.K) (cellField p (d C) x), cellField p (d C) x) := fun C hC => by
    have h1 : ∀ᵐ g ∂((d C).b.innerWord p.K).field p.K, (graphPath p.K ((d C).b.innerWord p.K) g).trace ⊆ closure half := by
      filter_upwards [N66_3Fin.graph_joint hK (hd C hC).legal, N47_2FinLaw.graph_half hK (hd C hC).legal] with g a1 a2
      rw [a1]; exact a2
    rw [← (hF.1 C hC).2] at h1
    filter_upwards [ae_of_ae_map (hF.1 C hC).1 h1, hG C hC] with x a1 a2
    refine Prod.ext ?_ rfl
    show (C.piece (p.lift x)).map _ = _
    rw [a2]
    exact N57_2Fin.undo (hd C hC).fits.1.1.1.2 (hd C hC).fits.1.2 a1
  refine ⟨fun C hC => ?_, ?_⟩
  · have h1 := paired_path hK (hd C hC).legal.1
    exact N57_2Fin.law_comp (hF.1 C hC) h1.1 h1.2 (hq C hC)
  · exact (hF.2.comp (fun C => fun g : HField => (graphPath p.K ((d C.1).b.innerWord p.K) g, g)) fun C =>
      (paired_path hK (hd C.1 C.2).legal.1).1).congr fun C => (hq C.1 C.2).mono fun x hx => hx.symm

/-- **The law of the disks given the banks**, with what holds almost surely for the pair. -/
theorem law_one (hp : p.good) (hr : p.a₀ ≤ p.r) (hK : N72_8Fin.KnownClause p) (hS : ∀ᵐ x ∂markedLaw p, shape p x (banks p x))
    (hZ : AEMeasurable (banks p) (markedLaw p)) (hL : ∃ T, Around p T) (hC : ∀ᵐ x ∂markedLaw p, ∀ C ∈ (banks p x).disks, ∃ d, Cell p (banks p x) C d)
    (hR : ReadAt p) : Conditional (markedLaw p) (banks p) id (componentLaw p) := by
  have hc := N72_8Fin.low hp hr
  have hK0 : 0 < p.K := by linarith [hp.1]
  have hprob := N72_8Fin.prob hp hc
  have hne : Nonempty (N21_1Pair.RadialCode × DiskField) := ⟨N24_2Fin.pc (default, 0)⟩
  have hbp : Nonempty BankPair := ⟨banks p (default, 0)⟩
  have hdf : Nonempty DiskField := ⟨0⟩
  have hnd : Nonempty DiskPair := ⟨(default, 0)⟩
  set P := markedLaw p with hP
  have hcode : ∀ᵐ x ∂P, N24_2Fin.pd (N24_2Fin.pc x) = x := Bnk.pd_pc_ae hp hc
  obtain ⟨T, hT⟩ := hL
  obtain ⟨κ, ν, g1, g2, pκ, pν, tow⟩ := two_level N24_2Fin.measurable_pc N24_2Fin.measurable_pd hcode hZ hT.green.1
  have hchar : ∀ᵐ x ∂P, ∀ φ : DiskTest, ∫ y, cis (y.2 φ) ∂ν (banks p x, T x) = charGaussian (T x φ) (greenCov (D \ ctr (banks p x)) φ φ) := by
    have hopen : ∀ᵐ x ∂P, IsOpen (D \ ctr (banks p x)) ∧ D \ ctr (banks p x) ⊆ points dWin := by
      filter_upwards [hS] with x hx
      exact ⟨ctr_open hx, by rw [pts_disc]; exact sdiff_subset⟩
    filter_upwards [N27_3K1.fib_char (U := dWin) N31_1Fin.dwin_adm (given_snd g2) hopen hT.green] with x hx φ
    rw [← hx φ]
    exact (integral_map (μ := ν (banks p x, T x)) measurable_snd.aemeasurable
      ((show Continuous cis by unfold cis; fun_prop).measurable.comp (LQGMetric.measurable_distOn_apply φ)).aestronglyMeasurable).symm
  have hfib : ∀ᵐ x ∂P, ∀ d : Chamber → RoundCell, (∀ C ∈ (banks p x).disks, Cell p (banks p x) C (d C)) →
      FieldLaw p (banks p x) d (ν (banks p x, T x)) := by
    have h1 := ae_of_ae_map g2.1 (N72_4Fin.fibre_map g2 (hR))
    have h2 := ae_of_ae_map g2.1 (N72_4Fin.fibre_code g2 (measurable_fst (α := BankPair) (β := DiskField)))
    filter_upwards [hS, hchar, hT.harm, hT.grows, h1, h2] with x a1 a2 a3 a4 a5 a6 d hd
    refine Fib.fieldLaw_of hK0 d (pν _) a1 a3 a4 a2 (fun C hC => ⟨(hd C hC).fits, (hd C hC).ground.2.1, (hd C hC).valid⟩) ?_
    filter_upwards [a5, a6] with y b1 b2 C hC
    have e : banks p y = banks p x := b2
    rw [e] at b1
    exact b1 C hC _ (hd C hC)
  refine ⟨κ, g1, ?_⟩
  filter_upwards [N72_4Fin.fibre_map g1 (hS), N72_4Fin.fibre_map g1 (hC), N72_4Fin.fibre_map g1 hfib,
    N72_4Fin.fibre_code g1 (measurable_id (α := BankPair)), tow, graph_one hp hr hK hS ⟨T, hT⟩ g1] with z a1 a2 a3 a4 a5 a6
  have := pκ z
  have a4' : ∀ᵐ y ∂κ z, banks p y = z := a4
  obtain ⟨y, ⟨b1, b2⟩, b3⟩ := ((a1.and a2).and a4').exists
  rw [b3] at b1 b2
  have hnr : Nonempty RoundCell := ⟨⟨fun _ => pole, fun _ _ => 0, ⟨fun _ => 0, ∅⟩⟩⟩
  choose! d hd using b2
  have hFL : FieldLaw p z d (κ z) := by
    refine mix (ρ := κ z) (N := fun y => ν (banks p y, T y)) (fun C hC => meas_cell b1 hC (hd C hC).fits (hd C hC).ground) ?_ a5
    filter_upwards [a3, a4'] with y c1 c2
    have := c1 d (by rw [c2]; exact hd)
    rwa [show FieldLaw p (banks p y) d = FieldLaw p z d by rw [c2]] at this
  have hGr := fun C hC => a6 C hC (d C) (hd C hC) (hFL.1 C hC)
  have h9 := comp_one hK0 hd hFL hGr
  exact ⟨d, fun C hC => ⟨(hd C hC).fits, (hd C hC).ground, (hd C hC).genuine, (hd C hC).critical, h9.1 C hC, hGr C hC⟩, h9.2⟩

end IGBlueprint.Lib.N72_1Fin
