import IGBlueprint.Lib.N63_5FinSib

/-!
# Node 63.5: the labels of the common disk are before the target

`dsk_every`: the disks between the two banks are over lenses to the left of the rays from the second label (from 50.2). `bef_of`: the last clause for one host,
from the facts of this host and of the host of the label. `ordStep`: the step `OrdStep`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real Classical

namespace IGBlueprint.Lib.N63_5Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N28_4Fin (sd plaw)
open IGBlueprint.Lib.N50_2Fin (lst Rays)

variable {d : Host} {m : ℕ}

/-- **The disks between the two banks**, from 50.2. -/
theorem dsk_every (h50 : N63_1Fin.Open50_2) : Every Dsk := by
  intro K z L R hK hR
  have h1 := (h50 K Complex.I hK (by show 0 < Complex.I.im; simp)).2.1 (plaw (sd (dual K))) (lst z L R) (N63_1Fin.law_lst hK hR)
  filter_upwards [h1] with h a i j hc
  obtain ⟨A, hA, act⟩ := a i j hc
  obtain ⟨-, -, -, -, -, -, -, -, -, -, h10, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h26⟩ := act
  intro T hT
  rcases h26 T hT with ⟨h2, -⟩ | ⟨-, -, l, h3, -, -, -, f, -, -, h4, -⟩
  · refine Or.inl fun x hx => ?_
    have h5 := h10.mapsTo (h2 hx)
    rw [hA] at h5
    exact h5.2
  · rw [hA] at h3 h4
    exact Or.inr ⟨l, h3, h4.mapsTo⟩

/-- A label of the common disk in the coordinate of the upper disk. -/
theorem com_label (h : Hs d) (hm : pt (d.b.label m) ∈ d.D) : value (InverseOn d.inC half (pt (d.b.label m))) ∈ Com d := by
  obtain ⟨x, hx, e⟩ := h.R.2.2.2.2.1.1.1.2.2.1.surjOn hm
  refine ⟨exchange x, N63_1Fin.exch_up hx, ?_⟩
  have h1 : outD d (exchange x) = pt (d.b.label m) := by
    show inD d (exchange (exchange x)) = _
    rw [N63_1Fin.exch_exch]; exact e
  show value (exchange (common d (exchange x))) = _
  rw [N63_1Fin.com_eq h.X h.hc h.R (N63_1Fin.exch_up hx), N63_1Fin.exch_exch, h1]

/-- **The last clause for one host.** -/
theorem bef_of (h : Hs d) (R : ∀ s, Rd d s) (hh : ∀ s, Hit d s) (St : Stx d.K d.q d.g) (hL : ∀ n, Lab d.k d.b n)
    (hP : ∀ n n', d.b.label n ≠ d.b.label n' → Prs d.k d.b n n')
    (H : ∀ n, (Sib d n).clean → Hs (Sib d n) ∧ (∀ s, N63_1Fin.twoShores (Sib d n) s) ∧ (∀ s, Rd (Sib d n) s) ∧ Stx (Sib d n).K (Sib d n).q (Sib d n).g ∧ Dsk (Sib d n)) :
    Bef d := by
  intro n hn _
  refine ⟨prec_one h R hh St (com_label h hn), ?_⟩
  have hC := sib_same h.hc h.S (hL _) hn
  obtain ⟨a1, a2, a3, a4, a5⟩ := H n (sib_clean h.hc h.S (hL _) (hP _ _) hn)
  have h1 := prec_two a1 a2 a3 a4 a5 (sib_aft h.hc h.S a1.S (hL _) (hL _) (hL _) (hP _ _) hn)
  have eC : (Sib d n).inC = d.inC := by
    show (Sib d n).C.chartAt d.z = d.C.chartAt d.z
    rw [hC]
  have eg : (Sib d n).g = d.g := by
    show -(Sib d n).C.unsigned d.k d.z (d.b.actual d.k d.i) = _
    rw [hC]; rfl
  have eq : (Sib d n).q = value (InverseOn d.inC half (pt (d.b.label n))) := by
    show value (InverseOn (Sib d n).inC half (pt (d.b.label n))) = _
    rw [eC]
  rw [eg, eq] at h1
  exact h1

/-- **The labels of the common disk are before the target.** -/
theorem bef_every (I : Inp) (h50 : N63_1Fin.Open50_2) (h63 : N63_1Fin.Statement) (h66 : Used66_3) (h67 : Open67_1) (hh : Every fun d => ∀ s, Hit d s) :
    Every Bef := by
  intro K z L R hK hR
  have h1 := (h63 (plaw (sd (dual K))) K (lst z L R) hK (N63_1Fin.law_lst hK hR)).2
  filter_upwards [h1, N50_2Fin.siteStep I K z L R hK hR, N63_1Fin.sitStep I K z L R hK hR, ray_ae I K z L R hK hR, stx_every I h66 h67 K z L R hK hR,
    dsk_every h50 K z L R hK hR, lab_ae I hK hR, prs_ae I hK hR, hh K z L R hK hR] with h a b c e f g l p t i j hc
  have key : ∀ i j, (N50_2Fin.hst K z L R h i j).clean → Hs (N50_2Fin.hst K z L R h i j) ∧ ∀ s, N63_1Fin.twoShores (N50_2Fin.hst K z L R h i j) s := fun i j hc => by
    obtain ⟨g1, g2⟩ := a i j hc
    exact ⟨⟨hc, b i j hc, g1, c i j hc, fun e => ((g2 e).2.1 e).2.2.2.1⟩, g2⟩
  exact bef_of (key i j hc).1 (e i j hc) (t i j hc) (f i j hc) l p fun n hn => ⟨(key i n hn).1, (key i n hn).2, e i n hn, f i n hn, g i n hn⟩

/-- **Step `OrdStep`.** -/
theorem ordStep : OrdStep := bef_every

end IGBlueprint.Lib.N63_5Fin
