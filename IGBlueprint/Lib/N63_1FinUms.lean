import IGBlueprint.Lib.N63_1FinRds
import IGBlueprint.Lib.N63_1FinArs
import IGBlueprint.Lib.N63_1FinHst
import IGBlueprint.Lib.N47_2FinWalUmt
import IGBlueprint.Lib.N47_2FinLawMix
import IGBlueprint.Lib.N63_1FinTri

/-!
# Node 63.1: the arcs of the closing chord of a clean host

`Pre`: the measurable form of `Arcs`; `pre_arcs`: it gives `Arcs`; `um_pre`: it is measurable for the completion of each finite measure; `pre_ae`: it
holds for almost every field, for each pair of depths. `arcsStep`: the step `ArcsStep`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N63_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N19_1Cor (outS outS_valid)
open IGBlueprint (jointGraph)
open IGBlueprint.Lib.N47_2Fin.Wal (UM Tri meas_on meas_run meas_simple)

variable {K : ℝ} {e : Side → ℝ}

/-- The set of readings. -/
def Rd (k : ℝ) : Set (Word × HField) := (exists_reads k).choose

/-- **The measurable form of `Arcs`.** -/
structure Pre (K : ℝ) (e : Side → ℝ) (g : HField) : Prop where
  dep : Dep e
  start : ∀ s, (arc K e g s).run 0 = ft e s
  finish : ∀ s, (arc K e g s).run 1 = pole
  tri : Tri (outC K (e, g) .left) (outC K (e, g) .right) (chd K e g)
  simple : ∀ s, ft e s ≠ pole → (arc K e g s).Simple
  sub : ∀ s, ft e s ≠ pole → (arc K e g s).trace ⊆ closure half
  miss : ∀ s, ft e s ≠ pole → ∀ s', ft e s' ∈ (arc K e g s).trace → ft e s' = ft e s ∨ ft e s' = pole
  order : ∀ s, ft e s ≠ pole → ∀ s', ft e s' ≠ pole → ∀ q : (ℝ × ℝ) × (ℝ × ℝ), q.1.1 ∈ Ioo (0 : ℝ) 1 →
    (arc K e g s).run q.1.1 = realPt q.1.2 → s'.sign * pos e s' < s'.sign * q.1.2 → q.2.1 ∈ Ico (0 : ℝ) q.1.1 →
      (arc K e g s).run q.2.1 = realPt q.2.2 → s'.sign * pos e s' < s'.sign * q.2.2 → s'.sign * q.2.2 < s'.sign * q.1.2
  read : (out0 K e, centeredOut (dual K) g) ∈ Rd (dual K)

theorem olS_finish {s : Side} (he : Dep e) (hs : ft e s ≠ pole) : (olS e s).finish = ft e s := by
  unfold olS; rw [ft_eq hs]; exact (old_facts (pos_ray he hs)).2.2.1

theorem olS_fin (he : Dep e) (s : Side) : (olS e s).finish = ft e s := by
  by_cases hs : ft e s = pole
  · unfold olS; rw [hs, through_pole, N14_1.alongRay_finish]
  · exact olS_finish he hs

theorem outC_eq (he : Dep e) {g : HField} {s : Side} (h : (arc K e g s).start = ft e s) : outC K (e, g) s = outer K e g s :=
  N1_1J.joinC_eq_join ((olS_fin he s).trans h.symm)

theorem rd_reads {k : ℝ} {w : Word} {g : HField} (h : (w, g) ∈ Rd k) : N62_8Fin.Reads k w g := (exists_reads k).choose_spec.2.2 (w, g) h
theorem rd_meas (k : ℝ) : MeasurableSet (Rd k) := (exists_reads k).choose_spec.1
theorem rd_ae {k : ℝ} {w : Word} (hw : w.ordered) : ∀ᵐ g ∂w.field k, (w, g) ∈ Rd k := (exists_reads k).choose_spec.2.1 w hw

section Conv
variable {g : HField}

theorem Pre.st (h : Pre K e g) (s : Side) : (arc K e g s).start = ft e s := h.start s
theorem Pre.fi (h : Pre K e g) (s : Side) : (arc K e g s).finish = pole := h.finish s

theorem Pre.band (h : Pre K e g) : frontierOrder (outer K e g .left) (outer K e g .right) ((chd K e g).map exchange) := by
  have h1 := h.tri.order
  rw [outC_eq h.dep (h.st .left), outC_eq h.dep (h.st .right)] at h1
  exact h1

theorem Pre.rd0 (h : Pre K e g) : N62_8Fin.Reads (dual K) (out0 K e) (centeredOut (dual K) g) := rd_reads h.read

theorem nat_def (s : Side) : nat K g s = shift (centeredOut (dual K) g) (s.θ*chi (dual K)) := rfl

theorem Pre.rd (hK : narrow K) (h : Pre K e g) (s s' : Side) :
    boundaryValue (nat K g s) (realPt ⁻¹' fr e s') (nativeHeight (dual K) (s.θ+π) s') := by
  have h1 := h.rd0
  have h2 := h.dep
  rw [nat_def]
  generalize centeredOut (dual K) g = f at h1 ⊢
  exact read_of hK h2 h1 s s'

theorem Pre.nt (h : Pre K e g) {s : Side} (hs : ft e s ≠ pole) : (arc K e g s).Nontrivial := by
  refine ⟨_, N15_8Fin.start_mem _, _, N15_8Fin.finish_mem _, ?_⟩
  rw [h.st, h.fi]; exact hs

theorem Pre.mi (h : Pre K e g) {s : Side} (hs : ft e s ≠ pole) (s' : Side) : ft e s' ∉ (arc K e g s).openTrace := fun hm => by
  obtain ⟨m1, m2⟩ := ends_not (h.simple s hs)
  rcases h.miss s hs s' (image_mono Ioo_subset_Icc_self hm) with h3 | h3
  · exact m1 (by rw [h.st, ← h3]; exact hm)
  · exact m2 (by rw [h.fi, ← h3]; exact hm)

theorem Pre.rec' (h : Pre K e g) {s : Side} (hs : ft e s ≠ pole) (s' : Side) : Rec e (arc K e g s) s' := by
  intro t ht x hx hxf p hp y hy hyf
  obtain ⟨f1, f2⟩ := (fr_iff h.dep).1 hxf
  obtain ⟨-, f3⟩ := (fr_iff h.dep).1 hyf
  exact h.order s hs s' f1 ((t, x), (p, y)) ht hx f2 hp hy f3

/-- **The measurable form gives the arcs.** -/
theorem pre_arcs (hK : narrow K) (h : Pre K e g) : Arcs K e g where
  band := h.band
  start := h.st
  finish := h.fi
  non := fun _ hs => h.nt hs
  simple := h.simple
  sub := h.sub
  miss := fun _ hs => h.mi hs
  order := fun _ hs => h.rec' hs
  read := h.rd hK

/-- The measurable form, from the arcs. -/
theorem arcs_pre (he : Dep e) (hA : Arcs K e g) (ht : Tri (outer K e g .left) (outer K e g .right) (chd K e g))
    (hr : (out0 K e, centeredOut (dual K) g) ∈ Rd (dual K)) : Pre K e g where
  dep := he
  start := hA.start
  finish := hA.finish
  tri := by rw [outC_eq he (hA.start .left), outC_eq he (hA.start .right)]; exact ht
  simple := hA.simple
  sub := hA.sub
  miss := fun s hs s' hm => by
    obtain ⟨t, ht, e1⟩ := hm
    rcases ht.1.eq_or_lt with h0 | h0
    · left; rw [← e1, ← h0]; exact hA.start s
    rcases ht.2.eq_or_lt with h3 | h3
    · right; rw [← e1, h3]; exact hA.finish s
    · exact absurd ⟨t, ⟨h0, h3⟩, e1⟩ (hA.miss s hs s')
  order := fun s hs s' hs' q hq hx hxf hp hy hyf =>
    hA.order s hs s' q.1.1 hq q.1.2 hx ((fr_iff he).2 ⟨hs', hxf⟩) q.2.1 hp q.2.2 hy ((fr_iff he).2 ⟨hs', hyf⟩)
  read := hr

end Conv

/-- **The measurable form holds** for almost every field, for each pair of depths. -/
theorem pre_ae (hK : narrow K) (he : Dep e) : ∀ᵐ g ∂(wd K e).field K, Pre K e g := by
  have hlaw := N47_2Fin.Pie.out_law K (wd K e)
  rw [← N47_2Fin.outS_eq] at hlaw
  have h1 := bands_tri hK he
  have h2 := rd_ae (k := dual K) (w := out0 K e) (N5_2.word_ordered _ _ _ _)
  rw [show (out0 K e).field (dual K) = (outS K (wd K e)).law from (N40_1Fin.law_eq (dual_flow hK).1 outS_valid).symm] at h2
  rw [← hlaw.2] at h1 h2
  filter_upwards [ae_of_ae_map hlaw.1 h1, ae_of_ae_map hlaw.1 h2, chd_ae hK he, arcStep K e hK he] with g ht hr hc hA
  rw [N42_3Fin.signedIn_eq, show QuantumZipper.chiC (dual K) = chi (dual K) from rfl, N47_2Fin.ret_out, hc] at ht
  exact arcs_pre he hA ht hr

/-! ### Measurability -/

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

theorem mft (s : Side) : Measurable fun p : EG => ft p.1 s := (meas_ft s).comp measurable_fst
theorem mpos (s : Side) : Measurable fun p : EG => pos p.1 s := (meas_pos s).comp measurable_fst

theorem um_order (hK : narrow K) (s s' : Side) : UM {p : EG | ∀ q : (ℝ × ℝ) × (ℝ × ℝ), q.1.1 ∈ Ioo (0 : ℝ) 1 →
    (arc K p.1 p.2 s).run q.1.1 = realPt q.1.2 → s'.sign * pos p.1 s' < s'.sign * q.1.2 → q.2.1 ∈ Ico (0 : ℝ) q.1.1 →
      (arc K p.1 p.2 s).run q.2.1 = realPt q.2.2 → s'.sign * pos p.1 s' < s'.sign * q.2.2 → s'.sign * q.2.2 < s'.sign * q.1.2} := by
  refine UM.all (S := {a : EG × ((ℝ × ℝ) × (ℝ × ℝ)) | a.2.1.1 ∈ Ioo (0 : ℝ) 1 → (arc K a.1.1 a.1.2 s).run a.2.1.1 = realPt a.2.1.2 →
    s'.sign * pos a.1.1 s' < s'.sign * a.2.1.2 → a.2.2.1 ∈ Ico (0 : ℝ) a.2.1.1 → (arc K a.1.1 a.1.2 s).run a.2.2.1 = realPt a.2.2.2 →
      s'.sign * pos a.1.1 s' < s'.sign * a.2.2.2 → s'.sign * a.2.2.2 < s'.sign * a.2.1.2}) (measurableSet_setOfPred.2 ?_)
  have hA : Measurable fun a : EG × ((ℝ × ℝ) × (ℝ × ℝ)) => arc K a.1.1 a.1.2 s := (meas_arc hK s).comp measurable_fst
  have hP : Measurable fun a : EG × ((ℝ × ℝ) × (ℝ × ℝ)) => s'.sign * pos a.1.1 s' := ((mpos s').comp measurable_fst).const_mul _
  have ht : Measurable fun a : EG × ((ℝ × ℝ) × (ℝ × ℝ)) => a.2.1.1 := measurable_fst.comp (measurable_fst.comp measurable_snd)
  have hx : Measurable fun a : EG × ((ℝ × ℝ) × (ℝ × ℝ)) => a.2.1.2 := measurable_snd.comp (measurable_fst.comp measurable_snd)
  have hq : Measurable fun a : EG × ((ℝ × ℝ) × (ℝ × ℝ)) => a.2.2.1 := measurable_fst.comp (measurable_snd.comp measurable_snd)
  have hy : Measurable fun a : EG × ((ℝ × ℝ) × (ℝ × ℝ)) => a.2.2.2 := measurable_snd.comp (measurable_snd.comp measurable_snd)
  have hr : Measurable realPt := (OnePoint.continuous_coe.comp Complex.continuous_ofReal).measurable
  refine (measurableSet_setOfPred.1 (ht measurableSet_Ioo)).imp ((measurableSet_setOfPred.1 (measurableSet_eq_fun (meas_run hA ht) (hr.comp hx))).imp
    ((measurableSet_setOfPred.1 (measurableSet_lt hP (hx.const_mul _))).imp (Measurable.imp ?_
      ((measurableSet_setOfPred.1 (measurableSet_eq_fun (meas_run hA hq) (hr.comp hy))).imp
        ((measurableSet_setOfPred.1 (measurableSet_lt hP (hy.const_mul _))).imp
          (measurableSet_setOfPred.1 (measurableSet_lt (hy.const_mul _) (hx.const_mul _))))))))
  exact (measurableSet_setOfPred.1 (measurableSet_le measurable_const hq)).and (measurableSet_setOfPred.1 (measurableSet_lt hq ht))

theorem um_side' {P : Side → EG → Prop} (h : ∀ s, UM {p | P s p}) : UM {p | ∀ s, P s p} := by
  have e : {p : EG | ∀ s, P s p} = ⋂ s, {p | P s p} := by ext p; simp
  rw [e]; exact UM.iInter h

theorem um_ne (s : Side) {P : EG → Prop} (h : UM {p | P p}) : UM {p : EG | ft p.1 s ≠ pole → P p} := by
  have h1 : MeasurableSet {p : EG | ft p.1 s = pole} := (mft s) (measurableSet_singleton pole)
  have e : {p : EG | ft p.1 s ≠ pole → P p} = ({p : EG | ft p.1 s = pole}ᶜ ∩ {p | P p}ᶜ)ᶜ := by
    ext p; simp only [mem_ofPred_eq, mem_compl_iff, mem_inter_iff]; tauto
  rw [e]; exact ((UM.of h1).compl.inter h.compl).compl

/-- **The measurable form is measurable for the completion of each finite measure.** -/
theorem um_pre (hK : narrow K) : UM {p : EG | Pre K p.1 p.2} := by
  have hA := fun s => meas_arc hK s
  have a1 : UM {p : EG | Dep p.1} := UM.of (measurable_fst meas_dep)
  have a2 : UM {p : EG | ∀ s, (arc K p.1 p.2 s).run 0 = ft p.1 s} := um_side' fun s =>
    UM.of (measurableSet_eq_fun (meas_run (hA s) measurable_const) (mft s))
  have a3 : UM {p : EG | ∀ s, (arc K p.1 p.2 s).run 1 = pole} := um_side' fun s =>
    UM.of (measurableSet_eq_fun (meas_run (hA s) measurable_const) measurable_const)
  have a4 : UM {p : EG | Tri (outC K p .left) (outC K p .right) (chd K p.1 p.2)} :=
    UM.sub_pre N47_2Fin.Wal.um_tri ((meas_outC hK .left).prodMk ((meas_outC hK .right).prodMk (meas_chd K)))
  have a5 : UM {p : EG | ∀ s, ft p.1 s ≠ pole → (arc K p.1 p.2 s).Simple} := um_side' fun s => um_ne s
    (UM.of (measurableSet_setOfPred.2 (meas_simple (hA s))))
  have a6 : UM {p : EG | ∀ s, ft p.1 s ≠ pole → (arc K p.1 p.2 s).trace ⊆ closure half} := um_side' fun s => um_ne s
    (UM.of ((hA s) N47_2FinLaw.meas_half))
  have a7 : UM {p : EG | ∀ s, ft p.1 s ≠ pole → ∀ s', ft p.1 s' ∈ (arc K p.1 p.2 s).trace → ft p.1 s' = ft p.1 s ∨ ft p.1 s' = pole} :=
    um_side' fun s => um_ne s (um_side' fun s' => UM.of (measurableSet_setOfPred.2 ((meas_on (hA s) (mft s')).imp
      ((measurableSet_setOfPred.1 (measurableSet_eq_fun (mft s') (mft s))).or (measurableSet_setOfPred.1 (measurableSet_eq_fun (mft s') measurable_const))))))
  have a8 := um_side' fun s => um_ne s (um_side' fun s' => um_ne s' (um_order hK s s'))
  have a9 : UM {p : EG | (out0 K p.1, centeredOut (dual K) p.2) ∈ Rd (dual K)} := UM.of
    ((((meas_out0 hK).comp measurable_fst).prodMk ((N56_9Fin.meas_out (dual K)).comp measurable_snd)) (exists_reads (dual K)).choose_spec.1)
  have h := a1.inter (a2.inter (a3.inter (a4.inter (a5.inter (a6.inter (a7.inter (a8.inter a9)))))))
  refine (congrArg UM (Set.ext fun p => ?_)).mpr h
  exact ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8, h.9⟩,
    fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2⟩⟩

/-- **Step `ArcsStep`.** -/
theorem arcsStep : ArcsStep := by
  intro I K z L R hK hR
  filter_upwards [hostStep I K z L R hK hR {p | Pre K p.1 p.2} (um_pre hK) fun e he => pre_ae hK he] with h H i j hc
  exact pre_arcs hK (H i j hc)

end IGBlueprint.Lib.N63_1Fin
