import InteractingSLE.Spec.Sec4.SpecialSimple
import InteractingSLE.Foundations.Loewner.CapacityEstimates
import InteractingSLE.Foundations.Topology.JaniszewskiHalfPlane

/-!
# The planar data of one conformal change of coordinates, and fillings

For the image chain (`N4_1Chain`). `Side Ω C p L R q` is the planar picture of one launch: a bounded relatively open
region `Ω` of the closed upper half-plane with real part `(p, q)`, and a full compact connected set `C ⊆ Ω` whose real
points lie in `(L, R)`. `Duo` is a pair of such pictures joined by a homeomorphism that is holomorphic above the real
line.

* `fillH_eq_inter`: a compact subset of the closed half-plane that does not separate the plane and has a connected
  real part is full in the half-plane;
* `Duo.image_fillH`: the homeomorphism commutes with fillings of compact subsets of `C`.
-/

set_option autoImplicit false

noncomputable section

open Set Metric Filter Topology Complex
open scoped ComplexConjugate
open InteractingSLE
open QuantumZipper (H Hbar)

namespace IGBlueprint.Lib.N4_1Chain

/-- **A nonseparating compact set with connected real part is full in the half-plane.** -/
theorem fillH_eq_inter {C : Set ℂ} (hC : IsCompact C) (h0 : ∀ z ∈ C, 0 ≤ z.im)
    (hr : IsPreconnected {z ∈ C | z.im = 0}) (hc : IsPreconnected Cᶜ) : fillH C = C ∩ H := by
  refine Subset.antisymm (fun z hz => ?_) fun z hz => mem_fillH_of_mem_closure hz.2 (subset_closure hz.1)
  refine ⟨?_, hz.1⟩
  by_contra hzC
  have hzH : 0 < z.im := hz.1
  obtain ⟨S, hS, hCS⟩ := exists_closure_subset_ball hC.isBounded
  rw [hC.isClosed.closure_eq] at hCS
  set b : ℂ := ((S + 1 : ℝ) : ℂ) * I with hb
  have hbi : b.im = S + 1 := by simp [hb]
  have hbn : S < ‖b‖ := by
    have := Complex.abs_im_le_norm b
    rw [hbi, abs_of_pos (by linarith)] at this
    linarith
  have hbC : b ∉ C := fun h => by
    have := hCS h
    rw [mem_ball_zero_iff] at this
    linarith
  set B : Set ℂ := conj '' C with hB
  have hBc : IsCompact B := hC.image Complex.continuous_conj
  have hBi : ∀ w ∈ B, w.im ≤ 0 := by
    rintro w ⟨u, hu, rfl⟩
    simpa using h0 u hu
  have hinter : C ∩ B = {z ∈ C | z.im = 0} := by
    ext w
    constructor
    · rintro ⟨hw, hw'⟩
      exact ⟨hw, le_antisymm (hBi w hw') (h0 w hw)⟩
    · rintro ⟨hw, hw0⟩
      exact ⟨hw, w, hw, Complex.conj_eq_iff_im.2 hw0⟩
  have hBcompl : Bᶜ = conj '' Cᶜ := by
    exact (image_compl_eq (f := fun w : ℂ => conj w) (Function.Involutive.bijective Complex.conj_conj)).symm
  have hzB : z ∉ B := fun h => absurd (hBi z h) (not_le.2 hzH)
  have hbB : b ∉ B := fun h => absurd (hBi b h) (by rw [hbi]; linarith)
  have hJ := QuantumZipper.CA.Topo.janiszewski (a := z) (b := b) hC hBc (hinter ▸ hr)
    (fun h => h.elim hzC hzB) (fun h => h.elim hbC hbB)
    (hc.subset_connectedComponentIn hzC subset_rfl hbC)
    ((hBcompl ▸ hc.image _ Complex.continuous_conj.continuousOn : IsPreconnected Bᶜ).subset_connectedComponentIn
      hzB subset_rfl hbB)
  set D := connectedComponentIn (C ∪ B)ᶜ z with hD
  have hDsub : D ⊆ (C ∪ B)ᶜ := connectedComponentIn_subset _ _
  have hX : IsPreconnected (Sec4.foldH '' D) :=
    isPreconnected_connectedComponentIn.image _ Sec4.continuous_foldH.continuousOn
  have hXC : Sec4.foldH '' D ⊆ {w | 0 ≤ w.im} \ C := by
    rintro _ ⟨w, hw, rfl⟩
    refine ⟨by simp [Sec4.im_foldH], fun hwC => ?_⟩
    rcases le_or_gt 0 w.im with h | h
    · rw [Sec4.foldH_of_nonneg h] at hwC
      exact hDsub hw (Or.inl hwC)
    · rw [Sec4.foldH_of_neg h] at hwC
      exact hDsub hw (Or.inr ⟨conj w, hwC, by simp⟩)
  have hzX : z ∈ Sec4.foldH '' D :=
    ⟨z, mem_connectedComponentIn (fun h => h.elim hzC hzB), Sec4.foldH_of_nonneg hzH.le⟩
  have hbX : b ∈ Sec4.foldH '' D := ⟨b, hJ, Sec4.foldH_of_nonneg (by rw [hbi]; linarith)⟩
  have hbfree : HalfPlaneSep.IsFreeAt C b := by
    refine ⟨1, one_pos, fun u hu => HalfPlaneSep.mem_H_diff_fillH_of_le_norm hC.isClosed hS hCS hu.2 ?_⟩
    have h1 : dist u b < 1 := hu.1
    have h2 : |(u - b).im| < 1 := lt_of_le_of_lt (Complex.abs_im_le_norm _) (by rwa [← dist_eq_norm])
    rw [Complex.sub_im, hbi, abs_lt] at h2
    have h3 := Complex.abs_im_le_norm u
    have h4 := le_abs_self u.im
    linarith
  rcases HalfPlaneSep.isFreeAt_or_isTrappedAt_of_isPreconnected hC.isClosed hX hXC with h | h
  · obtain ⟨ε, hε, hs⟩ := h z hzX
    exact (hs ⟨mem_ball_self hε, hzH⟩).2 hz
  · exact hbfree.not_isTrappedAt (by rw [hbi]; linarith) (h b hbX)

/-- The planar picture of one launch. -/
structure Side (Ω C : Set ℂ) (p L R q : ℝ) : Prop where
  nonneg : ∀ z ∈ Ω, 0 ≤ z.im
  rel : ∀ z ∈ Ω, ∃ ε > 0, ∀ w ∈ ball z ε, 0 ≤ w.im → w ∈ Ω
  mem : ∀ x : ℝ, p < x → x < q → (x : ℂ) ∈ Ω
  real : ∀ x : ℝ, (x : ℂ) ∈ Ω → p < x ∧ x < q
  bdd : Bornology.IsBounded Ω
  comp : IsCompact C
  sub : C ⊆ Ω
  flat : ∀ x : ℝ, (x : ℂ) ∈ C → L < x ∧ x < R
  conn : IsPreconnected C
  zero : (0 : ℂ) ∈ C
  full : fillH C = C ∩ H
  pL : p < L
  Rq : R < q

/-- Two pictures of the same region, joined by a homeomorphism holomorphic above the real line. -/
structure Duo (Ω C : Set ℂ) (p L R q : ℝ) (Ω' C' : Set ℂ) (p' L' R' q' : ℝ) (ψ φ : ℂ → ℂ) : Prop where
  A : Side Ω C p L R q
  B : Side Ω' C' p' L' R' q'
  maps : MapsTo ψ Ω Ω'
  maps' : MapsTo φ Ω' Ω
  left : ∀ z ∈ Ω, φ (ψ z) = z
  right : ∀ z ∈ Ω', ψ (φ z) = z
  cont : ContinuousOn ψ Ω
  cont' : ContinuousOn φ Ω'
  diff : DifferentiableOn ℂ ψ (Ω ∩ H)
  diff' : DifferentiableOn ℂ φ (Ω' ∩ H)
  real : ∀ z ∈ Ω, (ψ z).im = 0 ↔ z.im = 0
  core : ∀ z ∈ Ω, ψ z ∈ C' ↔ z ∈ C
  atL : ψ L = L'
  atR : ψ R = R'
  atZero : ψ 0 = 0

namespace Side

variable {Ω C : Set ℂ} {p L R q : ℝ}

theorem L_neg (h : Side Ω C p L R q) : L < 0 := (h.flat 0 (by simpa using h.zero)).1
theorem R_pos (h : Side Ω C p L R q) : 0 < R := (h.flat 0 (by simpa using h.zero)).2
theorem LR (h : Side Ω C p L R q) : L < R := h.L_neg.trans h.R_pos

theorem seg (h : Side Ω C p L R q) {x : ℝ} (h1 : L ≤ x) (h2 : x ≤ R) : (x : ℂ) ∈ Ω :=
  h.mem x (h.pL.trans_le h1) (h2.trans_lt h.Rq)

theorem isOpen (h : Side Ω C p L R q) : IsOpen (Ω ∩ H) := by
  refine Metric.isOpen_iff.2 fun z hz => ?_
  obtain ⟨ε, hε, hs⟩ := h.rel z hz.1
  obtain ⟨δ, hδ, hs'⟩ := Metric.isOpen_iff.1 QuantumZipper.isOpen_H z hz.2
  exact ⟨min ε δ, lt_min hε hδ, fun w hw => ⟨hs w (ball_subset_ball (min_le_left _ _) hw)
    (show 0 < w.im from hs' (ball_subset_ball (min_le_right _ _) hw)).le,
      hs' (ball_subset_ball (min_le_right _ _) hw)⟩⟩

theorem mem_H (h : Side Ω C p L R q) {z : ℂ} (hz : z ∈ Ω) (h0 : z.im ≠ 0) : z ∈ H :=
  lt_of_le_of_ne (h.nonneg z hz) (Ne.symm h0)

/-- Fillings of subsets of `C` stay in `C`. -/
theorem fill_sub (h : Side Ω C p L R q) {X : Set ℂ} (hX : X ⊆ C) : fillH X ⊆ C ∩ H := by
  rw [← h.full]
  exact fillH_mono hX

theorem hull_fill (h : Side Ω C p L R q) {X : Set ℂ} (hX : X ⊆ C) (hXc : IsPreconnected X)
    (h0 : (0 : ℂ) ∈ X) : IsHPHull (fillH X) :=
  isHPHull_fillH_of_isPreconnected (h.comp.isBounded.subset hX)
    (hXc.union (0 : ℂ) h0 (by simp) isPreconnected_lowerHalf)

theorem hullC (h : Side Ω C p L R q) : IsHPHull (C ∩ H) := by
  rw [← h.full]
  exact h.hull_fill subset_rfl h.conn h.zero

end Side

namespace Duo

variable {Ω C Ω' C' : Set ℂ} {p L R q p' L' R' q' : ℝ} {ψ φ : ℂ → ℂ}

theorem symm (h : Duo Ω C p L R q Ω' C' p' L' R' q' ψ φ) : Duo Ω' C' p' L' R' q' Ω C p L R q φ ψ where
  A := h.B
  B := h.A
  maps := h.maps'
  maps' := h.maps
  left := h.right
  right := h.left
  cont := h.cont'
  cont' := h.cont
  diff := h.diff'
  diff' := h.diff
  real z hz := by rw [← h.real _ (h.maps' hz), h.right z hz]
  core z hz := by rw [← h.core _ (h.maps' hz), h.right z hz]
  atL := by
    have := h.left _ (h.A.seg le_rfl h.A.LR.le)
    rwa [h.atL] at this
  atR := by
    have := h.left _ (h.A.seg h.A.LR.le le_rfl)
    rwa [h.atR] at this
  atZero := by
    have := h.left _ (h.A.sub h.A.zero)
    rwa [h.atZero] at this

theorem injOn (h : Duo Ω C p L R q Ω' C' p' L' R' q' ψ φ) : InjOn ψ Ω := fun a ha b hb hab => by
  rw [← h.left a ha, ← h.left b hb, hab]

theorem mem_H (h : Duo Ω C p L R q Ω' C' p' L' R' q' ψ φ) {z : ℂ} (hz : z ∈ Ω) (hzH : z ∈ H) : ψ z ∈ H :=
  h.B.mem_H (h.maps hz) fun h0 => (ne_of_gt (show 0 < z.im from hzH)) ((h.real z hz).1 h0)

theorem image_core (h : Duo Ω C p L R q Ω' C' p' L' R' q' ψ φ) {X : Set ℂ} (hX : X ⊆ C) : ψ '' X ⊆ C' := by
  rintro _ ⟨z, hz, rfl⟩
  exact (h.core z (h.A.sub (hX hz))).2 (hX hz)

theorem image_image (h : Duo Ω C p L R q Ω' C' p' L' R' q' ψ φ) {X : Set ℂ} (hX : X ⊆ Ω) : φ '' (ψ '' X) = X := by
  rw [Set.image_image]
  exact (image_congr fun z hz => h.left z (hX hz)).trans (image_id' X)

/-- The homeomorphism is open on subsets above the real line. -/
theorem isOpen_image (h : Duo Ω C p L R q Ω' C' p' L' R' q' ψ φ) {D : Set ℂ} (hD : IsOpen D)
    (hDΩ : D ⊆ Ω ∩ H) : IsOpen (ψ '' D) := by
  have he : ψ '' D = (Ω' ∩ H) ∩ φ ⁻¹' D := by
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hz' := hDΩ hz
      exact ⟨⟨h.maps hz'.1, h.mem_H hz'.1 hz'.2⟩, by rw [mem_preimage, h.left z hz'.1]; exact hz⟩
    · rintro ⟨hw, hwD⟩
      exact ⟨φ w, hwD, h.right w hw.1⟩
  rw [he]
  exact (h.cont'.mono inter_subset_left).isOpen_inter_preimage h.B.isOpen hD

theorem image_fillH_subset (h : Duo Ω C p L R q Ω' C' p' L' R' q' ψ φ) {X : Set ℂ} (hX : X ⊆ C)
    (hXc : IsCompact X) : ψ '' fillH X ⊆ fillH (ψ '' X) := by
  rintro _ ⟨z, hz, rfl⟩
  have hzC := h.A.fill_sub hX hz
  have hzΩ := h.A.sub hzC.1
  have hYc : IsCompact (ψ '' X) := hXc.image_of_continuousOn (h.cont.mono (hX.trans h.A.sub))
  by_cases hzX : z ∈ X
  · exact mem_fillH_of_mem_closure (h.mem_H hzΩ hzC.2) (subset_closure ⟨z, hzX, rfl⟩)
  have hb : Bornology.IsBounded (connectedComponentIn (H \ X) z) := by
    have := hz.2
    rw [hXc.isClosed.closure_eq] at this
    exact this.resolve_left hzX
  set D := connectedComponentIn (H \ X) z with hD
  have hDX : D ⊆ H \ X := connectedComponentIn_subset _ _
  have hzD : z ∈ D := mem_connectedComponentIn ⟨hzC.2, hzX⟩
  have hDfill : D ⊆ C ∩ H := by
    refine fun w hw => h.A.fill_sub hX ⟨(hDX hw).1, Or.inr ?_⟩
    rw [hXc.isClosed.closure_eq, ← connectedComponentIn_eq hw]
    exact hb
  have hDo : IsOpen D := (QuantumZipper.isOpen_H.sdiff hXc.isClosed).connectedComponentIn
  have hEo : IsOpen (ψ '' D) := h.isOpen_image hDo fun w hw => ⟨h.A.sub (hDfill hw).1, (hDfill hw).2⟩
  have hEsub : ψ '' D ⊆ H \ ψ '' X := by
    rintro _ ⟨w, hw, rfl⟩
    refine ⟨h.mem_H (h.A.sub (hDfill hw).1) (hDfill hw).2, ?_⟩
    rintro ⟨u, hu, huw⟩
    exact (hDX hw).2 (h.injOn (h.A.sub (hX hu)) (h.A.sub (hDfill hw).1) huw ▸ hu)
  have hEcl : closure (ψ '' D) ∩ (H \ ψ '' X) ⊆ ψ '' D := by
    rintro v ⟨hv, hvH, hvX⟩
    have hclD : closure D ⊆ C := closure_minimal (fun w hw => (hDfill hw).1) h.A.comp.isClosed
    have hcomp : IsCompact (ψ '' closure D) :=
      (h.A.comp.of_isClosed_subset isClosed_closure hclD).image_of_continuousOn (h.cont.mono (hclD.trans h.A.sub))
    obtain ⟨w, hw, rfl⟩ := closure_minimal (image_mono subset_closure) hcomp.isClosed hv
    have hwΩ := h.A.sub (hclD hw)
    have hwH : w ∈ H := h.A.mem_H hwΩ fun h0 =>
      (ne_of_gt (show 0 < (ψ w).im from hvH)) ((h.real w hwΩ).2 h0)
    have hwX : w ∉ X := fun hwX => hvX ⟨w, hwX, rfl⟩
    refine ⟨w, ?_, rfl⟩
    obtain ⟨ε, hε, hs⟩ := Metric.isOpen_iff.1 (QuantumZipper.isOpen_H.sdiff hXc.isClosed) w ⟨hwH, hwX⟩
    obtain ⟨u, huD, hu⟩ := Metric.mem_closure_iff.1 hw ε hε
    have hub : u ∈ ball w ε := by rw [mem_ball, dist_comm]; exact hu
    have hsub := (convex_ball w ε).isPreconnected.subset_connectedComponentIn hub hs
    rw [← connectedComponentIn_eq huD] at hsub
    exact hsub (mem_ball_self hε)
  refine ⟨h.mem_H hzΩ hzC.2, Or.inr ?_⟩
  rw [hYc.isClosed.closure_eq]
  have hpre : IsPreconnected (connectedComponentIn (H \ ψ '' X) (ψ z)) := isPreconnected_connectedComponentIn
  have hsub : connectedComponentIn (H \ ψ '' X) (ψ z) ⊆ ψ '' D :=
    hpre.subset_of_closure_inter_subset hEo
      ⟨ψ z, mem_connectedComponentIn (hEsub ⟨z, hzD, rfl⟩), z, hzD, rfl⟩
      fun v hv => hEcl ⟨hv.1, connectedComponentIn_subset _ _ hv.2⟩
  exact (h.B.comp.isBounded.subset (h.image_core fun w hw => (hDfill hw).1)).subset hsub

/-- **The homeomorphism commutes with fillings.** -/
theorem image_fillH (h : Duo Ω C p L R q Ω' C' p' L' R' q' ψ φ) {X : Set ℂ} (hX : X ⊆ C)
    (hXc : IsCompact X) : ψ '' fillH X = fillH (ψ '' X) := by
  refine Subset.antisymm (h.image_fillH_subset hX hXc) ?_
  have hYc : IsCompact (ψ '' X) := hXc.image_of_continuousOn (h.cont.mono (hX.trans h.A.sub))
  have h1 := h.symm.image_fillH_subset (h.image_core hX) hYc
  rw [h.image_image (hX.trans h.A.sub)] at h1
  have h2 := image_mono (f := ψ) h1
  rwa [h.symm.image_image fun z hz => h.B.sub (h.B.fill_sub (h.image_core hX) hz).1] at h2

theorem hull_image (h : Duo Ω C p L R q Ω' C' p' L' R' q' ψ φ) {X : Set ℂ} (hX : X ⊆ C)
    (hXc : IsCompact X) (hXp : IsPreconnected X) (h0 : (0 : ℂ) ∈ X) : IsHPHull (ψ '' fillH X) := by
  rw [h.image_fillH hX hXc]
  exact h.B.hull_fill (h.image_core hX) (hXp.image _ (h.cont.mono (hX.trans h.A.sub))) ⟨0, h0, h.atZero⟩

end Duo

end IGBlueprint.Lib.N4_1Chain
