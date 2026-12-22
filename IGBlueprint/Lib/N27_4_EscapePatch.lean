import IGBlueprint.Lib.N27_4_DiskBase
import IGBlueprint.Lib.N27_4_ShoreCompact
import IGBlueprint.Lib.N27_4_ShoreMiss
import IGBlueprint.Lib.N27_4_CutVisible
import IGBlueprint.Lib.N27_4_DiskAtlas
import IGBlueprint.Lib.N27_4_RefSample

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE
open IGBlueprint.N27_4CapBoundary IGBlueprint.N27_4HeldCut
open QuantumZipper (Hbar)

theorem escape_patch {k δ_col : ℝ} {e : Side} {g : GatePair} {p : CorridorNestSpec g δ_col}
    {Ψ : Fld p.obsWin → Curve × Curve} {w : Fld p.obsWin} {sx sy : ℝ≥0}
    {f : ℂ → ℂ} {α : ℂ → ℝ} {A B : Stage}
    (hsx : 0 < sx) (hsy : 0 < sy) (hsam : RefSample k e g p sx sy f α A B (Ψ w))
    {Q : Stage} {P : ℂ → ℂ} {X : ℝ → ℝ} {φ : ℝ → ℝ≥0} {s₁ t₀ : ℝ}
    (hc : PocketCut e.opp.sign Q P f (fun v => value ((Ψ w).1.run v))
      (fun v => value ((Ψ w).2.run v)) X φ s₁ t₀)
    {s₀ t₁ : ℝ} {j : LocalRecSpec p}
    (h : HeldCut e.opp.sign Q P f j.D.cball Set.univ (fun v => value ((Ψ w).1.run v))
      (fun v => value ((Ψ w).2.run v)) X φ s₀ t₀ t₁)
    {K' : Set ℂ} {ε : ℝ} (heps : 0 < ε) (hsmall : K' ⊆ j.D.ball)
    (hmap : MapsTo h.shore (shoreDisk (2*ε)) (f '' K'))
    {t : ℝ} (ht : t ∈ Ico t₁ 1) (ht₁ : t₁ ∈ Ioo t₀ 1)
    (htr : localRec_tRec Ψ j w = t₁)
    {U : ℂ → ℂ} (hu : MapsTo U (shoreDisk (2*ε)) K')
    (heq : ∀ z ∈ shoreDisk (2*ε), f (U z) = h.shore z)
    (hlate : MapsTo (fun v => value ((Ψ w).2.run v)) (Icc t₁ t) K') :
    let a := fun v => value ((Ψ w).1.run v)
    let b := fun v => value ((Ψ w).2.run v)
    ∃ V : Set ℂ, IsPreconnected V ∧ V ⊆ j.D.ball ∧ MapsTo U (halfDisk (2*ε)) V ∧
      (∀ z ∈ V, z ∉ a '' Icc 0 1 ∪ b '' Icc 0 t₁) ∧
      ∃ y ∈ closure V, dist y j.D.center = (j.D.rad : ℝ) ∧
        y ∉ a '' Icc 0 1 ∪ b '' Icc 0 t := by
  intro a b
  subst htr
  have hx := RefSample.read_x hsam hsx
  have hy' := RefSample.read_y hsam hsy
  have hfa := finite_of_half _ hx.2.1 hx.2.2.1
  have hfb := finite_of_half _ hy'.2.1 hy'.2.2.1
  have hfd : DifferentiableOn ℂ f QuantumZipper.H := hsam.diff
  have hfi : InjOn f QuantumZipper.H := h.f_inj
  have hcH : j.D.cball ⊆ QuantumZipper.H := SepDisk.cball_subset_H j.hDv
  have hbH : j.D.ball ⊆ QuantumZipper.H := ball_subset_closedBall.trans hcH
  have hnt : QuantumZipper.H.Nontrivial := by
    refine ⟨I, show (0:ℝ) < I.im by simp, 2 * I, show (0:ℝ) < (2 * I : ℂ).im by simp, fun h => ?_⟩
    have h1 := congrArg Complex.im h
    norm_num at h1
  have hpc : IsPreconnected QuantumZipper.H := (convex_halfSpace_im_gt (0:ℝ)).isPreconnected
  have hic : ContinuousOn (Function.invFunOn f QuantumZipper.H) (f '' QuantumZipper.H) :=
    continuousOn_invFunOn_of_univalent QuantumZipper.isOpen_H hpc hnt hfd hfi
  have hinv : ∀ y ∈ QuantumZipper.H, Function.invFunOn f QuantumZipper.H (f y) = y :=
    fun y hy => hfi.leftInvOn_invFunOn hy
  have hop : IsOpen (f '' j.D.ball) := by
    rcases (hfd.analyticOnNhd QuantumZipper.isOpen_H).is_constant_or_isOpen hpc with ⟨c, hc'⟩ | ho
    · obtain ⟨x, hx, y, hy, hxy⟩ := hnt
      exact absurd (hfi hx hy ((hc' x hx).trans (hc' y hy).symm)) hxy
    · exact ho _ hbH Metric.isOpen_ball
  set O : Set ℂ := QuantumZipper.H ∩ h.shore ⁻¹' (f '' j.D.ball) with hO
  have hOo : IsOpen O :=
    (h.shore_cont.mono QuantumZipper.H_subset_Hbar).isOpen_inter_preimage
      QuantumZipper.isOpen_H hop
  set z₀ : ℂ := (ε : ℂ) * I with hz₀
  have hz₀h : z₀ ∈ halfDisk (2*ε) := by
    refine ⟨show 0 < z₀.im by simp [hz₀, heps], ?_⟩
    rw [mem_ball_zero_iff, hz₀, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
      Real.norm_of_nonneg heps.le]
    linarith
  have hsd : halfDisk (2*ε) ⊆ shoreDisk (2*ε) := fun z hz =>
    ⟨le_of_lt (show 0 < z.im from hz.1), by simpa using hz.2⟩
  have hhO : halfDisk (2*ε) ⊆ O := fun z hz =>
    ⟨hz.1, image_mono hsmall (hmap (hsd hz))⟩
  set C : Set ℂ := connectedComponentIn O z₀ with hC
  have hz₀C : z₀ ∈ C := mem_connectedComponentIn (hhO hz₀h)
  have hCO : C ⊆ O := connectedComponentIn_subset _ _
  have hhC : halfDisk (2*ε) ⊆ C :=
    (h.isPreconnected_halfDisk _).subset_connectedComponentIn hz₀h hhO
  have hCo : IsOpen C := hOo.connectedComponentIn
  have hcpt := shore_compact h
  have hCK : C ⊆ {z | z ∈ Hbar ∧ h.shore z ∈ f '' j.D.cball} := fun z hz =>
    ⟨QuantumZipper.H_subset_Hbar (hCO hz).1,
      image_mono ball_subset_closedBall (hCO hz).2⟩
  have hclK : closure C ⊆ {z | z ∈ Hbar ∧ h.shore z ∈ f '' j.D.cball} :=
    closure_minimal hCK hcpt.isClosed
  -- an exit point of the component inside the half plane
  have hexit : ∃ z ∈ closure C, z ∈ QuantumZipper.H ∧ z ∉ C := by
    by_contra hne
    push Not at hne
    have hsub : QuantumZipper.H ⊆ C :=
      hpc.subset_of_closure_inter_subset hCo ⟨z₀, (hCO hz₀C).1, hz₀C⟩
        fun z hz => hne z hz.1 hz.2
    obtain ⟨M, hM⟩ := (hcpt.isBounded.subset hCK).subset_closedBall 0
    have h1 : ((|M| + 1 : ℝ) : ℂ) * I ∈ QuantumZipper.H := by
      change 0 < (((|M| + 1 : ℝ) : ℂ) * I).im
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
        Complex.I_re, mul_zero, add_zero]
      positivity
    have h2 := hM (hsub h1)
    rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
      Real.norm_of_nonneg (by positivity)] at h2
    linarith [le_abs_self M]
  obtain ⟨z, hzcl, hzH, hzC⟩ := hexit
  have hzO : z ∉ O := by
    intro hz
    obtain ⟨r, hr, hrO⟩ := Metric.isOpen_iff.1 hOo z hz
    obtain ⟨c, hcb, hcC⟩ := mem_closure_iff.1 hzcl (ball z r) Metric.isOpen_ball
      (mem_ball_self hr)
    have h1 : IsPreconnected (C ∪ ball z r) :=
      IsPreconnected.union' ⟨c, hcC, hcb⟩ isPreconnected_connectedComponentIn
        (convex_ball z r).isPreconnected
    have h2 : C ∪ ball z r ⊆ C :=
      h1.subset_connectedComponentIn (Or.inl hz₀C) (union_subset hCO hrO)
    exact hzC (h2 (Or.inr (mem_ball_self hr)))
  set Φ : ℂ → ℂ := fun ζ => Function.invFunOn f QuantumZipper.H (h.shore ζ) with hΦ
  have hsh : MapsTo h.shore (closure C ∩ QuantumZipper.H) (f '' QuantumZipper.H) :=
    fun ζ hζ => image_mono hcH (hclK hζ.1).2
  have hΦc : ContinuousOn Φ (closure C ∩ QuantumZipper.H) :=
    hic.comp (h.shore_cont.mono fun ζ hζ => QuantumZipper.H_subset_Hbar hζ.2) hsh
  have hCH : C ⊆ closure C ∩ QuantumZipper.H := fun ζ hζ => ⟨subset_closure hζ, (hCO hζ).1⟩
  have hΦb : ∀ ζ ∈ C, Φ ζ ∈ j.D.ball ∧ f (Φ ζ) = h.shore ζ := by
    intro ζ hζ
    obtain ⟨y, hy, he⟩ := (hCO hζ).2
    have h1 : Φ ζ = y := by rw [hΦ]; simp only; rw [← he]; exact hinv y (hbH hy)
    rw [h1]; exact ⟨hy, he⟩
  set y : ℂ := Φ z with hyd
  have hyK : y ∈ j.D.cball ∧ f y = h.shore z := by
    obtain ⟨y', hy', he⟩ := (hclK hzcl).2
    have h1 : y = y' := by rw [hyd, hΦ]; simp only; rw [← he]; exact hinv y' (hcH hy')
    rw [h1]; exact ⟨hy', he⟩
  have hsph : dist y j.D.center = (j.D.rad : ℝ) := by
    refine le_antisymm hyK.1 (not_lt.1 fun hlt => hzO ⟨hzH, y, hlt, hyK.2⟩)
  have htm : localRec_tRec Ψ j w ∈ Ioo t₀ 1 := ht₁
  have hmiss : ∀ u ζ : ℂ, u ∈ QuantumZipper.H → ζ ∈ QuantumZipper.H → f u = h.shore ζ →
      u ∉ a '' Icc 0 1 ∪ b '' Icc 0 (localRec_tRec Ψ j w) := by
    intro u ζ huH hζH hue hmem
    refine shore_miss (Ψ := Ψ) (w := w) (j := j) hc htm h (u := u) (y := ζ) huH hζH hue ?_
    rcases hmem with ⟨v, hv, hve⟩ | ⟨v, hv, hve⟩
    · refine Or.inl ⟨v, hv, ?_⟩
      rw [← hve]; exact hfa v hv
    · refine Or.inr ⟨v, hv, ?_⟩
      rw [← hve]; exact hfb v ⟨hv.1, hv.2.trans htm.2.le⟩
  refine ⟨Φ '' C, ?_, ?_, ?_, ?_, y, ?_, hsph, ?_⟩
  · exact isPreconnected_connectedComponentIn.image _ (hΦc.mono hCH)
  · rintro _ ⟨ζ, hζ, rfl⟩
    exact (hΦb ζ hζ).1
  · intro ζ hζ
    refine ⟨ζ, hhC hζ, ?_⟩
    have h1 := heq ζ (hsd hζ)
    change Function.invFunOn f QuantumZipper.H (h.shore ζ) = U ζ
    rw [← h1]
    exact hinv _ (hbH (hsmall (hu (hsd hζ))))
  · rintro _ ⟨ζ, hζ, rfl⟩
    exact hmiss _ ζ (hbH (hΦb ζ hζ).1) (hCO hζ).1 (hΦb ζ hζ).2
  · exact ((hΦc z ⟨hzcl, hzH⟩).mono hCH).mem_closure_image hzcl
  · rintro (hm | ⟨v, hv, hve⟩)
    · exact hmiss y z (hcH hyK.1) hzH hyK.2 (Or.inl hm)
    · rcases le_or_gt v (localRec_tRec Ψ j w) with hle | hlt
      · exact hmiss y z (hcH hyK.1) hzH hyK.2 (Or.inr ⟨v, ⟨hv.1, hle⟩, hve⟩)
      · have h1 : b v ∈ j.D.ball := hsmall (hlate ⟨hlt.le, hv.2⟩)
        rw [hve] at h1
        have h2 : dist y j.D.center < (j.D.rad : ℝ) := h1
        exact h2.ne hsph

end IGBlueprint.Lib.N27_4
