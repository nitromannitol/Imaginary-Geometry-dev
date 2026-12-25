import MoTWeld.Defs

/-!
# Every bead of Section 76 is a component, and the lengths on the time line agree

`beadPiece`: a bead with the geometry of Section 76 comes from a component of the complement of the curve. `shoreSum`: the length of a shore of the whole
bead sequence, read on the time line, is the length of the shore of the slit in `MoT`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Weld.BeadPiece

open MoT.Anc

theorem value_cont {x : Sph} (h : x ≠ pole) : ContinuousAt value x := by
  obtain ⟨z, rfl⟩ := OnePoint.ne_infty_iff_exists.1 h
  exact (OnePoint.continuousAt_coe (f := value)).2 continuousAt_id

/-- A point of the closed half-plane is inside, on the line, or `∞`. -/
theorem closed_cases {x : Sph} (h : x ∈ closure half) : x ∈ half ∨ (∃ y : ℝ, x = realPt y) ∨ x = pole := by
  by_cases hx : x = pole
  · exact .inr (.inr hx)
  obtain ⟨z, rfl⟩ := OnePoint.ne_infty_iff_exists.1 hx
  have h1 : 0 ≤ z.im := by
    by_contra! hc
    have ho : IsOpen (pt '' {w : ℂ | w.im < 0}) :=
      OnePoint.isOpenEmbedding_coe.isOpenMap _ (isOpen_lt Complex.continuous_im continuous_const)
    obtain ⟨y, ⟨w, hw, rfl⟩, w', hw', e⟩ := mem_closure_iff.1 h _ ho ⟨z, hc, rfl⟩
    have e' : w' = w := OnePoint.coe_injective e
    subst e'
    exact lt_asymm (show w'.im < 0 from hw) (show 0 < w'.im from hw')
  rcases h1.eq_or_lt with h2 | h2
  · exact .inr (.inl ⟨z.re, congrArg pt (Complex.ext rfl h2.symm)⟩)
  · exact .inl ⟨z, h2, rfl⟩

/-- **Every bead with the geometry of Section 76 comes from a component** of the complement of the curve. -/
theorem beadPiece :
    ∀ (B : QuantumBead) (A : Curve), A.start = pt 0 → B.geometry A →
    ∃ p : Piece, IsPiece planeRegion (slitWalls fun _ => A) p ∧ p.U = B.openDisk ∧
      (∀ z ∈ closure stripArea, B.strip (pt z) = p.F (pt (Complex.exp z))) ∧
      ∀ s y, B.bank s y = p.u s (Real.exp (s.sign * y)) := by
  rintro B A hA ⟨hends, p, a, b, U, F, -, -, hp, hab, henter, hleave, -, hF, hbij, hcomp, hstrip, hbank⟩
  have hfin : A.finish = pole := by
    rcases hends with h | h
    · exact h.2
    · exact absurd (hA.symm.trans h.1) (OnePoint.coe_ne_infty 0)
  choose u hu using hbank
  obtain ⟨⟨⟨⟨hH, -, hFb, hFc, hFd⟩, hFcl⟩, hF0, hF1⟩, -⟩ := hF
  have hproj : beadProjection A = fun w => pt (Complex.exp w) := funext (beadProjection_zero hA)
  -- the real line
  have hline : ∀ s, ∀ x > 0, F (realPt (s.sign * x)) = pt (beadWall p s (u s (Real.log x))) := by
    intro s x hx
    rw [← (hu s).2.2.2.2 (Real.log x)]
    congr 2
    cases s
    · simp [realPt, Side.sign, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hx, Complex.exp_pi_mul_I]
    · simp [realPt, Side.sign, ← Complex.ofReal_exp, Real.exp_log hx]
  have hfinite : ∀ x ∈ closure half, F x ≠ pole := by
    intro x hx
    rcases closed_cases hx with h | ⟨y, rfl⟩ | rfl
    · obtain ⟨z, -, e⟩ := hFb.mapsTo h
      rw [← e]; exact OnePoint.coe_ne_infty z
    · rcases lt_trichotomy y 0 with h | rfl | h
      · have := hline .left (-y) (neg_pos.2 h)
        simp only [Side.sign, neg_mul, one_mul, neg_neg] at this
        rw [this]; exact OnePoint.coe_ne_infty _
      · have e : realPt 0 = pt 0 := by simp [realPt]
        rw [e, hF0]; exact OnePoint.coe_ne_infty _
      · have := hline .right y h
        simp only [Side.sign, one_mul] at this
        rw [this]; exact OnePoint.coe_ne_infty _
    · rw [hF1]; exact OnePoint.coe_ne_infty _
  set G : SphereMap := fun x => pt (Complex.exp (value (F x))) with hG
  have hGc : ContinuousOn G (closure half) := fun x hx =>
    (OnePoint.continuous_coe.comp Complex.continuous_exp).continuousAt.comp_continuousWithinAt
      ((value_cont (hfinite x hx)).comp_continuousWithinAt (hFcl x hx))
  have hGb : BijOn G half B.openDisk := by
    rw [hproj] at hbij
    have h1 : BijOn value (pt '' U) U := by
      refine ⟨?_, ?_, ?_⟩
      · rintro _ ⟨z, hz, rfl⟩; exact hz
      · rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ h; exact congrArg pt h
      · intro z hz; exact ⟨pt z, ⟨z, hz, rfl⟩, rfl⟩
    exact hbij.comp (h1.comp hFb)
  have hplane : planeRegion \ (A.trace ∪ A.trace) = A.traceᶜ := by
    rw [union_self]
    ext x
    refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    have : x ≠ pole := by
      rintro rfl
      exact h ⟨1, ⟨zero_le_one, le_rfl⟩, hfin⟩
    obtain ⟨z, rfl⟩ := OnePoint.ne_infty_iff_exists.1 this
    exact ⟨z, mem_univ _, rfl⟩
  have hreg : IsRegion B.openDisk := by
    obtain ⟨z, hz, e⟩ := hcomp
    rw [e]
    exact ⟨(Lib.N9_8.isClosed_trace A).isOpen_compl.connectedComponentIn, isConnected_connectedComponentIn_iff.2 hz⟩
  have hGd : ∀ z, pt z ∈ half → G (pt z) ≠ pole → DifferentiableAt ℂ (localCoord G) z := by
    intro z hz _
    have h1 := hFd z hz (hfinite _ (subset_closure hz))
    exact Complex.differentiableAt_exp.comp z h1
  have hext : Extended G half B.openDisk := ⟨⟨hH, hreg, hGb, hGc.mono subset_closure, hGd⟩, hGc⟩
  have hwall : ∀ s, ∀ t ∈ Ioo (0 : ℝ) 1, pt (Complex.exp (beadWall p s t)) = A.run t := fun s t ht => wall_run hA hp s ht
  have hG0 : ∀ s, G (pt 0) = A.run (a s) := by
    intro s
    rw [← hwall s _ ⟨(hab s).1, (hab s).2.1.trans (hab s).2.2⟩]
    show pt (Complex.exp (value (F (pt 0)))) = _
    rw [hF0]
    cases s
    · rw [← henter]; rfl
    · rfl
  have hG1 : ∀ s, G pole = A.run (b s) := by
    intro s
    rw [← hwall s _ ⟨(hab s).1.trans (hab s).2.1, (hab s).2.2⟩]
    show pt (Complex.exp (value (F pole))) = _
    rw [hF1]
    cases s
    · rw [← hleave]; rfl
    · rfl
  refine ⟨⟨B.openDisk, G, a, b, fun s x => u s (Real.log x)⟩, ⟨?_, fun s => ⟨⟨hext, hG0 s, hG1 s⟩, ?_⟩⟩, rfl, ?_, ?_⟩
  · show IsComp (planeRegion \ (A.trace ∪ A.trace)) B.openDisk
    rw [hplane]; exact hcomp
  · refine ⟨(hab s).1.le, (hab s).2.1, (hab s).2.2.le, ?_, ?_, ?_, ?_⟩
    · exact (hu s).1.comp_continuousOn (Real.continuousOn_log.mono fun x hx => (ne_of_gt hx : x ≠ 0))
    · exact fun x hx y _ hxy => (hu s).2.1 (Real.log_lt_log hx hxy)
    · rw [← (hu s).2.2.1]
      ext t
      constructor
      · rintro ⟨x, -, rfl⟩; exact ⟨_, rfl⟩
      · rintro ⟨y, rfl⟩; exact ⟨Real.exp y, Real.exp_pos y, by simp⟩
    · intro x hx
      have ht : u s (Real.log x) ∈ Ioo (0 : ℝ) 1 := by
        have h1 : u s (Real.log x) ∈ Ioo (a s) (b s) := by rw [← (hu s).2.2.1]; exact ⟨_, rfl⟩
        exact ⟨(hab s).1.trans h1.1, h1.2.trans (hab s).2.2⟩
      show pt (Complex.exp (value (F (realPt (s.sign * x))))) = A.run (u s (Real.log x))
      rw [hline s x hx, ← hwall s _ ht]; rfl
  · intro z hz
    rw [hstrip z hz, hproj]
  · intro s y
    show B.bank s y = u s (Real.log (Real.exp (s.sign * y)))
    rw [(hu s).2.2.2.1, Real.log_exp]
    cases s <;> simp [Side.sign]

/-- **The lengths on the time line** of the beads of Section 76 are those of the shores of the slit. -/
theorem shoreSum :
    ∀ (γ : ℝ) (q : Dec ⊤ 1) (d : CutData) (e : ℕ → ℕ) (τ l : ℕ → ℝ), SeamSample γ q d e τ l →
    ∀ s, alongShore γ (fun n => slitBead γ (d.piece (e n)) q.1 (τ n)) s = shoreLen γ d s := by
  intro γ q d e τ l H s
  have hterm : ∀ n, ((slitBead γ (d.piece (e n)) q.1 (τ n)).length γ s).map ((slitBead γ (d.piece (e n)) q.1 (τ n)).bank s) =
      (bankLen γ (fieldAt d.out (e n)) s).map ((d.piece (e n)).u s) := by
    intro n
    have hocc : (d.out (e n)).isSome := H.enum.mapsTo (mem_univ n)
    obtain ⟨⟨l', g⟩, hg⟩ := Option.isSome_iff_exists.1 hocc
    obtain ⟨_, _, c, -, hp, -⟩ := H.cut.1 _ _ _ hg
    have hc : ContinuousOn ((d.piece (e n)).u s) (Ioi 0) := (hp.2 s).2.2.2.2.1
    have hm : AEMeasurable ((d.piece (e n)).u s) (bankLen γ (fieldAt d.out (e n)) s) := hc.aemeasurable measurableSet_Ioi
    rw [← H.read n s] at hm ⊢
    rw [AEMeasurable.map_map_of_aemeasurable hm (by fun_prop)]
    rfl
  ext S hS
  unfold alongShore shoreLen
  rw [Measure.sum_apply _ hS, Measure.sum_apply _ hS]
  simp_rw [hterm]
  have hinj : Function.Injective e := injOn_univ.1 H.enum.injOn
  rw [← hinj.tsum_eq (f := fun m => (if (d.out m).isSome then (bankLen γ (fieldAt d.out m) s).map ((d.piece m).u s) else 0) S)]
  · refine tsum_congr fun n => ?_
    have hocc : (d.out (e n)).isSome := H.enum.mapsTo (mem_univ n)
    simp only [hocc, ite_true]
  · intro m hm
    by_contra hcon
    have h1 : ¬ (d.out m).isSome := fun h => by
      obtain ⟨n, -, hn⟩ := H.enum.surjOn h
      exact hcon ⟨n, hn⟩
    exact hm (by simp [h1])

end MoT.Weld.BeadPiece
