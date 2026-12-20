import IGBlueprint.Lib.N14_1GraphAgreement
import IGBlueprint.Lib.N14_1Branch
import IGBlueprint.Lib.N15_1Simple
import IGBlueprint.Restart

set_option autoImplicit false
noncomputable section
open Set Filter Topology

namespace IGBlueprint.Lib.N14_1
open IGBlueprint

/-- The exact inverse-cap record stays on the closed cap. -/
theorem bankPiece_trace {A : BankView} {C : Cap} {v : ℝ} {s : Side} (hA : A.good C v s)
    {c : Curve} {u t : ℝ} (hu : 0 ≤ u) (hut : u ≤ t) (ht : t ≤ 1)
    (htr : c.run '' Icc u t ⊆ A.neighborhood C) :
    (A.piece C c u t).trace ⊆ closure (onSphere C.inside) := by
  let K := closure (onSphere C.inside)
  have hK : IsCompact K := isClosed_closure.isCompact
  have hf : ContinuousOn A.f K := hA.2.1
  have hi : InjOn A.f K := hA.2.2.1
  have ht' : (c.part u t).trace ⊆ A.f '' K := by
    rw [N15_1.trace_part c hu hut ht]
    exact htr
  have hKi : IsCompact (A.f '' K) := hK.image_of_continuousOn hf
  exact N17_2Comp.trace_map_subset hKi ht' (continuousOn_inverseOn hK hf hi)
    (fun _ hz => (inverseOn_spec hz).1) isClosed_closure

/-- Restoring an actual inverse-cap record is the original directed physical
piece, with no change of its endpoint times. -/
theorem bankPiece_restore {A : BankView} {C : Cap} {v : ℝ} {s : Side} (hA : A.good C v s)
    {c : Curve} {u t : ℝ} (hu : 0 ≤ u) (hut : u ≤ t) (ht : t ≤ 1)
    (htr : c.run '' Icc u t ⊆ A.neighborhood C) :
    (A.piece C c u t).map A.f = c.part u t := by
  let K := closure (onSphere C.inside)
  have hK : IsCompact K := isClosed_closure.isCompact
  have hf : ContinuousOn A.f K := hA.2.1
  have hi : InjOn A.f K := hA.2.2.1
  have ht' : (c.part u t).trace ⊆ A.f '' K := by
    rw [N15_1.trace_part c hu hut ht]
    exact htr
  have hKi : IsCompact (A.f '' K) := hK.image_of_continuousOn hf
  unfold BankView.piece
  rw [N17_2Chart.map_map hKi hK ht' (continuousOn_inverseOn hK hf hi)
    (fun _ hz => (inverseOn_spec hz).1) hf]
  rw [N17_2Chart.map_congr (f := A.f ∘ InverseOn A.f K) (g := id) ht'
    (fun z hz => (inverseOn_spec hz).2)]
  exact N1_1.map_id _

/-- Comparing cap records in two charts compares their actual physical pieces
when the two cap maps agree in the common physical coordinates. -/
theorem bankPiece_physical_agreement {A B : BankView} {C : Cap} {v : ℝ} {s : Side}
    (hA : A.good C v s) (hB : B.good C v s) {F : SphereMap}
    (hF : ContinuousOn F (B.neighborhood C))
    (hAB : EqOn A.f (F ∘ B.f) (closure (onSphere C.inside)))
    {c d : Curve} {u t r q : ℝ}
    (hu : 0 ≤ u) (hut : u ≤ t) (ht : t ≤ 1) (hr : 0 ≤ r) (hrq : r ≤ q) (hq : q ≤ 1)
    (hc : c.run '' Icc u t ⊆ A.neighborhood C) (hd : d.run '' Icc r q ⊆ B.neighborhood C)
    (he : A.piece C c u t = B.piece C d r q) :
    c.part u t = (d.part r q).map F := by
  let K := closure (onSphere C.inside)
  have hK : IsCompact K := isClosed_closure.isCompact
  have hf : ContinuousOn B.f K := hB.2.1
  have hKi : IsCompact (B.f '' K) := hK.image_of_continuousOn hf
  have htr := bankPiece_trace hB hr hrq hq hd
  rw [← bankPiece_restore hA hu hut ht hc,he,
    N17_2Chart.map_congr htr hAB,← bankPiece_restore hB hr hrq hq hd,
    N17_2Chart.map_map hK hKi htr hf (fun z hz => mem_image_of_mem _ hz) hF]

/-- A local bank restart comparison supplies an actual physical extension of
the two incoming arcs. -/
theorem physical_extension_of_bank_agreement {A B : BankView} {C : Cap} {v : ℝ} {side : Side}
    (hA : A.good C v side) (hB : B.good C v side) {F : SphereMap}
    (hF : ContinuousOn F (B.neighborhood C))
    (hAB : EqOn A.f (F ∘ B.f) (closure (onSphere C.inside)))
    {c d : Curve} (hagree : BankView.agreesPast C A B c d)
    {x u t r s : ℝ} (hx : x ∈ Ioo C.l C.r)
    (hc : A.clear C c u t x) (hd : B.clear C d r s x)
    (he : A.piece C c u t = B.piece C d r s) :
    ∃ b e, t < b ∧ b ≤ 1 ∧ s < e ∧ e ≤ 1 ∧ c.part t b = (d.part s e).map F := by
  obtain ⟨b,e,htb,hb,hse,he',hc',hd',hpiece,_⟩ := hagree x hx u t r s hc hd he
  exact ⟨b,e,htb,hb,hse,he',
    bankPiece_physical_agreement hA hB hF hAB (hc.1.trans hc.2.1.le) htb.le hb
      (hd.1.trans hd.2.1.le) hse.le he' hc' hd' hpiece⟩

end IGBlueprint.Lib.N14_1
