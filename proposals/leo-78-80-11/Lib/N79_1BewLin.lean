import IGBlueprint.Lib.N79_1TrwMis
import IGBlueprint.Lib.N79_1FedSnfCrv
import IGBlueprint.Lib.N79_1FedSndWin
import IGBlueprint.Lib.N79_1FedFib

/-!
# `LateEventAt` of node 79.1: the reference line of either side

`line_uniqueS`: the radial path determines the line `RefLineAt I x r s₀`. `line_ae`: this line is a measurable function of the path, almost surely, and the path has `Rg`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N79_1Bew

open IGBlueprint IGBlueprint.QLines IGBlueprint.Lib.N79_1Fed IGBlueprint.Lib.N79_1FedSnd
open IGBlueprint.Lib.N79_1Trw (Rg launch_force)
open IGBlueprint.Lib.N23_1Fin (AllGen)

variable {p : PairParameters} {s₀ : Bool} {I : AnnularCut} {x : ℝ} {r : Radial} {A A' : Curve} {τ τ' : ℝ≥0} {Pt Pt' : ℝ≥0 → ℂ}

theorem line_leS (hI : I.marked) (ht : TipRead I) (hA : AllGen r.W) (h : RefLineAt I x r s₀ A) (h' : RefLineAt I x r s₀ A')
    (hp : Rp I x r A τ Pt) (hp' : Rp I x r A' τ' Pt') (hl : τ ≤ τ') : A = A' := by
  have he := path_eq hI ht hA hp hp' hl
  rcases hl.eq_or_lt with e | hlt
  · rw [hp.eq, hp'.eq]
    refine IGBlueprint.Lib.N46_1.ofFun_congr fun v hv => ?_
    show pt (Pt (v.toNNReal * τ)) = pt (Pt' (v.toNNReal * τ'))
    rw [he (hp.mul_le hv), e]
  · exfalso
    obtain ⟨φ, hφ⟩ := hp.clock
    obtain ⟨ψ, hψ⟩ := hp'.clock
    have hq : (τ : ℝ) / τ' ∈ unitInterval := ⟨by positivity, (div_le_one (by exact_mod_cast hp'.pos)).2 (by exact_mod_cast hl)⟩
    set t := ψ.symm ⟨τ / τ', hq⟩ with ht0
    have h1 : A'.run t = pt (Pt τ) := by
      rw [hψ t, ht0, ψ.apply_symm_apply]
      show pt (Pt' (((τ : ℝ) / τ').toNNReal * τ')) = _
      rw [Real.toNNReal_div (by positivity), Real.toNNReal_coe, Real.toNNReal_coe, div_mul_cancel₀ _ hp'.pos.ne', he ⟨zero_le, le_rfl⟩]
    have h2 : A.finish = pt (Pt τ) := by
      have := hφ 1
      rw [show ((φ 1 : unitInterval) : ℝ) = 1 from IGBlueprint.Lib.N46_1.iso_one φ] at this
      simpa [Curve.finish] using this
    have h3 : A'.firstTime (QLines.level x) ≤ t := IGBlueprint.Lib.N6_3MeetEvent.firstTime_le t.2 (by rw [h1, ← h2]; exact h.2.2.2.2.1)
    rw [h'.2.2.2.2.2.1] at h3
    have h4 : t = 1 := le_antisymm t.2.2 h3
    have h5 : (ψ t : ℝ) = 1 := by rw [h4]; exact IGBlueprint.Lib.N46_1.iso_one ψ
    rw [ht0, ψ.apply_symm_apply] at h5
    have h6 : (τ : ℝ) / τ' < 1 := (div_lt_one (by exact_mod_cast hp'.pos)).2 (by exact_mod_cast hlt)
    exact h6.ne h5

/-- **The reference line is determined by the radial path.** -/
theorem line_uniqueS (hI : I.marked) (ht : TipRead I) (hA : AllGen r.W) (h : RefLineAt I x r s₀ A) (h' : RefLineAt I x r s₀ A') : A = A' := by
  obtain ⟨τ, Pt, hp⟩ := RefLineAt.path h
  obtain ⟨τ', Pt', hp'⟩ := RefLineAt.path h'
  rcases le_total τ τ' with hl | hl
  · exact line_leS hI ht hA h h' hp hp' hl
  · exact (line_leS hI ht hA h' h hp' hp hl).symm

/-- **The line is a measurable function of the path**, for the kernel at the word of either line. -/
theorem line_ae (hp : p.good) (hI : I.marked) (hs : I.separated) (ht : TipRead I) (hx : x ∈ Ioo 0 I.modulus) {L : CircleWord → Measure DiskPair}
    (hL : IGBlueprint.Lib.N21_1Parts.DiskKernelsBody p.q 0 (refC p) L) (s₀ : Bool) :
    ∃ G : Radial → Curve, Measurable G ∧ ∀ᵐ y ∂L (refWordAt p I s₀), Rg y.1 ∧ RefLineAt I x y.1 s₀ (G y.1) := by
  cases s₀
  · obtain ⟨G, hG, hGl⟩ := ref_line p I hp hI hs ht x hx
    exact ⟨G, hG, (nice_ae hp hI hs ht hL hGl).mono fun y hy => ⟨⟨hy.rn.run.gen, hy.rn.cont, hy.rn.exp⟩, refLineAt_false.2 hy.line⟩⟩
  · obtain ⟨G, hG, hGl⟩ := N79_1FedSnf.fore_line hp hI hs ht hx
    have h1 : ∀ᵐ y ∂L (refWordAt p I true), RefLineAt I x y.1 true (G y.1) := by
      refine ae_of_ae_map (f := Prod.fst) (p := fun r => RefLineAt I x r true (G r)) measurable_fst.aemeasurable ?_
      rw [(hL.2 _ (refWordAt_ordered p I hp hI hs ht true)).1.1, zero_div]; exact hGl
    refine ⟨G, hG, ?_⟩
    filter_upwards [h1, launch_force hp hI hs ht hL] with y a b using ⟨b.1, a⟩

end IGBlueprint.Lib.N79_1Bew
