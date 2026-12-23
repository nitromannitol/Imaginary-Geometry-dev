import IGBlueprint.Lib.N80_3FinGrwRay
import IGBlueprint.Lib.N79_1Falls
import IGBlueprint.Lib.N80_3FinClkCmp
import IGBlueprint.Lib.N79_2CutMaps

/-!
# Node 80.3, `GrowStep`: two grown cuts on one ray

`cont_log`: the reading of a cut is continuous on the closed left side of the strip.
`fall`: of two cuts on one ray the later one has the smaller modulus.
`common`: two cuts grown along nested lines, and their first cut, lie on one ray.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal Real Classical

namespace IGBlueprint.Lib.N80_3Fin.Grw

open IGBlueprint IGBlueprint.Lib
open Clk Edg
open IGBlueprint.Lib.N30_1FinKoebe (Ann)
open IGBlueprint.Lib.RingGrowth
open Metric

/-- The half-open strip, with the inner edge. -/
def left (m : ℝ) : Set ℂ := {w | w.re ∈ Ico 0 m}

section One

variable {I : AnnularCut} (hI : I.marked)
include hI

theorem exp_closure {w : ℂ} (hw : w.re ∈ Icc 0 I.modulus) : pt (Complex.exp (w - (I.modulus : ℂ))) ∈ closure (pt '' AnnularCut.ring I.modulus) := by
  rw [show AnnularCut.ring I.modulus = N79_2.ringSet I.modulus from rfl, N79_2.closure_pt_ringSet]
  refine ⟨_, N79_2.mem_closure_ringSet hI.2.2.2.1 ?_, rfl⟩
  rw [Complex.norm_exp]
  constructor
  · exact Real.exp_le_exp.2 (by simp; linarith [hw.1])
  · rw [Real.exp_le_one_iff]; simp; linarith [hw.2]

/-- The reading of the closed strip is continuous. -/
theorem cont_log : ContinuousOn I.logPoint {w | w.re ∈ Icc 0 I.modulus} := by
  refine (ext_map hI).2.comp (OnePoint.continuous_coe.comp (by fun_prop)).continuousOn fun w hw => exp_closure hI hw

/-- The reading of the points of the sphere over the left side. -/
theorem cont_read {K : Set Sph} (hK : K ⊆ I.strip ∪ I.base) : ContinuousOn (I.logPoint ∘ value) K := by
  intro x hx
  obtain ⟨w, hw, rfl⟩ : ∃ w : ℂ, w.re ∈ Icc 0 I.modulus ∧ pt w = x := by
    rcases hK hx with ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩
    · exact ⟨w, Ioo_subset_Icc_self hw, rfl⟩
    · have h0 : w.re = 0 := hw
      exact ⟨w, ⟨h0.ge, h0 ▸ hI.2.2.2.1.le⟩, rfl⟩
  refine ContinuousWithinAt.comp (t := {w | w.re ∈ Icc 0 I.modulus}) (cont_log hI _ hw)
    (N74_1Full.continuousAt_value' w).continuousWithinAt fun y hy => ?_
  rcases hK hy with ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩
  · exact Ioo_subset_Icc_self hv
  · have h0 : v.re = 0 := hv
    exact ⟨h0.ge, h0 ▸ hI.2.2.2.1.le⟩

end One

/-! ### The fall of the modulus -/

/-- The disk coordinate of the outer region. -/
def dk (I : AnnularCut) (x : Sph) : ℂ := localCoord (InverseOn I.outer.diskChart disc) (value x)

section One

variable {I : AnnularCut} (hI : I.marked)
include hI

theorem dk_spec {x : Sph} (hx : x ∈ I.outer.region) : dk I x ∈ ball (0 : ℂ) 1 ∧ pt (Xm I.outer (dk I x)) = x := by
  have h := value_ne (region_ne_pole hI.1 hx)
  have h1 := disk_spec hI.1 (p := value x) (h ▸ hx)
  exact ⟨h1.1, (congrArg pt h1.2).trans h⟩

theorem dk_inj : InjOn (dk I) I.outer.region := fun x hx y hy h => by
  rw [← (dk_spec hI hx).2, ← (dk_spec hI hy).2, h]

theorem dk_cont : ContinuousOn (dk I) I.outer.region := fun x hx => by
  have h := value_ne (region_ne_pole hI.1 hx)
  have h1 : ContinuousWithinAt value I.outer.region x := by
    rw [← h]; exact (N74_1Full.continuousAt_value' _).continuousWithinAt
  have h2 : MapsTo value I.outer.region {p : ℂ | pt p ∈ I.outer.region} := fun y hy => by
    show pt (value y) ∈ I.outer.region
    rw [value_ne (region_ne_pole hI.1 hy)]; exact hy
  exact ContinuousWithinAt.comp (g := localCoord (InverseOn I.outer.diskChart disc)) (f := value)
    ((dif_disk hI.1).continuousOn (value x) (h2 hx)) h1 h2

theorem ring_map : RingMap (dk I '' I.fill) I.modulus (fun z => dk I (I.map (pt z))) := by
  have hb := (ext_map hI).1.2.2.1
  have hreg : ∀ z ∈ AnnularCut.ring I.modulus, I.map (pt z) ∈ I.region := fun z hz => hb.mapsTo ⟨z, hz, rfl⟩
  refine N79_1RingEdge.ringMap_of hI.2.2.2.1 (hI.2.2.1.image_of_continuousOn ((dk_cont hI).mono hI.2.1)) ?_ ?_ ⟨?_, ?_, ?_⟩ ?_
  · rintro _ ⟨x, hx, rfl⟩; exact (dk_spec hI (hI.2.1 hx)).1
  · have h1 : DifferentiableOn ℂ (localCoord I.map) (AnnularCut.ring I.modulus) := fun z hz =>
      ((ext_map hI).1.2.2.2.2 z ⟨z, hz, rfl⟩ (region_ne_pole hI.1 (hreg z hz).1)).differentiableWithinAt
    refine (dif_disk hI.1).comp h1 fun z hz => ?_
    show pt (value (I.map (pt z))) ∈ I.outer.region
    rw [value_ne (region_ne_pole hI.1 (hreg z hz).1)]; exact (hreg z hz).1
  · intro z hz
    refine ⟨(dk_spec hI (hreg z hz).1).1, ?_⟩
    rintro ⟨x, hx, h⟩
    exact (hreg z hz).2 (dk_inj hI (hI.2.1 hx) (hreg z hz).1 h ▸ hx)
  · intro z hz w hw h
    exact OnePoint.coe_injective (hb.injOn ⟨z, hz, rfl⟩ ⟨w, hw, rfl⟩ (dk_inj hI (hreg z hz).1 (hreg w hw).1 h))
  · intro w hw
    have h1 := pt_Xm hI.1 hw.1
    have h2 : dk I (pt (Xm I.outer w)) = w := disk_left hI.1 hw.1
    have h3 : pt (Xm I.outer w) ∈ I.region := ⟨h1.2, fun h => hw.2 ⟨_, h, h2⟩⟩
    obtain ⟨_, ⟨z, hz, rfl⟩, h4⟩ := hb.surjOn h3
    exact ⟨z, hz, by show dk I (I.map (pt z)) = w; rw [h4, h2]⟩
  · intro z hz
    have hz0 : z ≠ 0 := by rw [← norm_ne_zero_iff, hz]; exact (Real.exp_pos _).ne'
    have he : z = Complex.exp ((Complex.arg z : ℂ) * Complex.I - (I.modulus : ℂ)) := by
      have h1 := Complex.norm_mul_exp_arg_mul_I z
      rw [hz, Real.exp_neg] at h1
      push_cast at h1
      rw [Complex.exp_sub, div_eq_inv_mul]; exact h1.symm
    have h1 := edge_fill hI (Complex.arg z)
    have h1' : I.map (pt z) ∈ I.fill := by rw [he]; exact h1
    refine ⟨_, ⟨_, h1', rfl⟩, ?_⟩
    have h2 : ContinuousWithinAt (fun z => I.map (pt z)) (AnnularCut.ring I.modulus) z := by
      refine ((ext_map hI).2 _ ?_).comp OnePoint.continuous_coe.continuousWithinAt fun w hw => subset_closure ⟨w, hw, rfl⟩
      rw [he]; exact exp_closure hI (by simp [hI.2.2.2.1.le])
    exact (ContinuousWithinAt.comp (g := dk I) (f := fun z => I.map (pt z)) (t := I.outer.region) (dk_cont hI _ (hI.2.1 h1')) h2 fun w hw => (hreg w hw).1).tendsto

end One

/-- A larger hole has no larger modulus. -/
theorem modulus_mono {I J : AnnularCut} (hI : I.marked) (hJ : J.marked) (ho : I.outer = J.outer) (hK : I.fill ⊆ J.fill) :
    J.modulus ≤ I.modulus := by
  have hf := ring_map hI
  have hg := ring_map hJ
  have ed : dk J = dk I := by unfold dk; rw [ho]
  rw [ed] at hg
  have hAB : dk I '' I.fill ⊆ dk I '' J.fill := image_mono hK
  by_cases hne : dk I '' J.fill ⊆ dk I '' I.fill
  · have hE : dk I '' J.fill = dk I '' I.fill := subset_antisymm hne hAB
    rw [hE] at hg
    set A := dk I '' I.fill
    set f := fun z => dk I (I.map (pt z))
    set g := fun z => dk I (J.map (pt z))
    set U := Ann (Real.exp (-I.modulus)) 1
    set V := Ann (Real.exp (-J.modulus)) 1
    set h : ℂ → ℂ := Function.invFunOn f U ∘ g
    have hfh : ∀ z ∈ V, f (h z) = g z := fun z hz => hf.bij.surjOn.rightInvOn_invFunOn (hg.bij.mapsTo hz)
    have hmaps : MapsTo h V U := fun z hz => hf.bij.surjOn.mapsTo_invFunOn (hg.bij.mapsTo hz)
    have hdiff : DifferentiableOn ℂ h V := (differentiableOn_inv (isOpen_ann _ _) hf.diff hf.bij).comp hg.diff hg.bij.mapsTo
    have hout : ∀ ε > 0, ∃ ρ < 1, ∀ z ∈ V, ρ < ‖z‖ → 1 - ε < ‖h z‖ := by
      intro ε hε
      obtain ⟨r, hr, hr'⟩ := hf.back (1 - ε) (by linarith)
      obtain ⟨ρ, hρ, hρ'⟩ := hg.out (1 - r) (by linarith)
      refine ⟨ρ, hρ, fun z hz hzρ => hr' _ (hmaps hz) ?_⟩
      rw [hfh z hz]
      have := hρ' z hz hzρ
      linarith
    have hle := (goalGrow _ _ h (Real.exp_pos (-J.modulus)) (Real.exp_lt_one_iff.2 (by linarith [hg.pos])) (Real.exp_pos (-I.modulus))
      hdiff hmaps hout).1
    linarith [Real.exp_le_exp.1 hle]
  · refine (N79_1RingEdge.smaller_modulus hf hg hAB hne ?_).le
    rintro _ ⟨x, hx, rfl⟩
    exact (dk_spec hI (ho ▸ hJ.2.1 hx)).1

/-- **Of two cuts on one ray the later one has the smaller modulus.** -/
theorem fall {I J : AnnularCut} (hI : I.marked) (hJ : J.marked) (ho : I.outer = J.outer) {e : PlaneRay} (he : e.generated)
    (h1 : I.stub = e.prefixTo I.time) (h2 : J.stub = e.prefixTo J.time) (ht : I.time ≤ J.time) : J.modulus ≤ I.modulus := by
  refine modulus_mono hI hJ ho ?_
  rw [fill_eq he h1, fill_eq he h2]
  exact compl_subset_compl.2 (N21_3.unboundedComp_anti (trace_mono e ht))

/-! ### The common ray -/

/-- **Two cuts grown along nested lines lie on one ray**, with their first cut. The higher level comes first. -/
theorem common {I J J' : AnnularCut} (hI : I.marked) {A B : Curve} {s s' : ℝ} (hA : A.trace ⊆ I.strip ∪ I.base) (hB : B.trace ⊆ I.strip ∪ I.base)
    (hAs : A.start = I.start false) (hBs : B.start = I.start false) (hAB : A.Prefix B ∨ B.Prefix A)
    (hJ : I.growthCut A s J) (hJ' : I.growthCut B s' J') : ∃ e : PlaneRay, e.generated ∧ I.stub = e.prefixTo I.time ∧
      J.stub = e.prefixTo J.time ∧ J'.stub = e.prefixTo J'.time ∧ (J.modulus < J'.modulus → J'.time < J.time) := by
  obtain ⟨o1, m1, -, t1, p1, T, hT, st1, -⟩ := hJ
  obtain ⟨o2, m2, -, t2, p2, T', hT', st2, -⟩ := hJ'
  have hm1 := m1.2.2.2.2.2.2.2.1
  have hm2 := m2.2.2.2.2.2.2.2.1
  obtain ⟨e0, g0, s0, -⟩ := hI.2.2.2.2.2.2.2.1
  obtain ⟨e1, g1, s1, -⟩ := hm1
  obtain ⟨e2, g2, s2, -⟩ := hm2
  have hT1 := Ioo_subset_Icc_self hT
  have hT2 := Ioo_subset_Icc_self hT'
  have htr : ∀ {C : Curve} {a : ℝ}, C.trace ⊆ I.strip ∪ I.base → a ∈ Icc (0 : ℝ) 1 → (C.part 0 a).trace ⊆ I.strip ∪ I.base := fun {C a} hC ha => by
    rw [N60_4Fin.part_tr _ le_rfl ha.1 ha.2]
    exact (image_mono (Icc_subset_Icc_right ha.2)).trans hC
  have hst : ∀ {C : Curve} {a : ℝ}, C.start = I.start false → I.stub.finish = (I.logPoint ∘ value) (C.part 0 a).start := fun {C a} hC => by
    rw [N60_4Fin.part_start]
    show _ = I.logPoint (value C.start)
    rw [hC, ← hI.2.2.2.2.2.1]
    simp [AnnularCut.start]
  have fin : ∀ {e : PlaneRay}, e.generated → I.stub = e.prefixTo I.time → J.stub = e.prefixTo J.time → J'.stub = e.prefixTo J'.time →
      ∃ e : PlaneRay, e.generated ∧ I.stub = e.prefixTo I.time ∧
      J.stub = e.prefixTo J.time ∧ J'.stub = e.prefixTo J'.time ∧ (J.modulus < J'.modulus → J'.time < J.time) := fun {e} g a b c =>
    ⟨e, g, a, b, c, fun hlt => by
      by_contra h
      exact absurd hlt (not_lt.2 (fall m1 m2 (o1.trans o2.symm) g b c (not_lt.1 h)))⟩
  rcases parts_nested hAB hT1 hT2 with h | h
  · have h1 := join_nest h (cont_read hI (htr hB hT2)) (hst hBs)
    rw [← st1, ← st2, s1, s2] at h1
    have h3 := p2.1
    rw [s0, s2] at h3
    exact fin g2 (s0.trans (sub_ray g0 g2 h3).2) (s1.trans (sub_ray g1 g2 h1).2) s2
  · have h1 := join_nest h (cont_read hI (htr hA hT1)) (hst hAs)
    rw [← st1, ← st2, s1, s2] at h1
    have h3 := p1.1
    rw [s0, s1] at h3
    exact fin g1 (s0.trans (sub_ray g0 g1 h3).2) s1 (s2.trans (sub_ray g2 g1 h1).2)

end IGBlueprint.Lib.N80_3Fin.Grw
