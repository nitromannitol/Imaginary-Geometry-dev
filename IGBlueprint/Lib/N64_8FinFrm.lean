import IGBlueprint.Lib.N64_8FinDen
import IGBlueprint.Lib.N64_8FinDefs
import IGBlueprint.Lib.N57_2FinSep
import IGBlueprint.Lib.N47_2FinCovCls
import IGBlueprint.Lib.N47_2FinEdgSid

/-!
# Node 64.8: the frame of a disk of the band

`Frame.box`: a disk of the ordered band, with its two visits, is a `Box`. The order of the visits of the two edges comes from the backwards order.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N64_8Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N9_4Fin (mem_shut)
open IGBlueprint.Lib.N57_2Fin (Kap liftC)

local notation "I" => unitInterval

/-- An open part of the closed half-plane is in the open one. -/
theorem open_in {U : Region} (hU : IsOpen U) (h : U ⊆ closure half) : U ⊆ half := by
  intro x hx
  by_contra hn
  have key : ∀ z : ℂ, pt z ∈ U → 0 < z.im := fun z hz => by
    have h1 : 0 ≤ z.im := mem_shut.1 (h hz)
    refine lt_of_le_of_ne h1 fun h2 => ?_
    have h3 : IsOpen (OnePoint.some ⁻¹' U : Set ℂ) := hU.preimage OnePoint.continuous_coe
    obtain ⟨ε, hε, h4⟩ := Metric.isOpen_iff.1 h3 z hz
    have h5 : z - (ε / 2 : ℝ) * Complex.I ∈ ball z ε := by
      rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hε)]
      exact half_lt_self hε
    have h6 := mem_shut.1 (h (h4 h5))
    simp [← h2] at h6; linarith
  induction x using OnePoint.rec with
  | coe z => exact hn ⟨z, key z hx, rfl⟩
  | infty =>
    have h1 : Tendsto (fun n : ℕ => pt (-(n:ℂ) * Complex.I)) atTop (𝓝 pole) := by
      refine OnePoint.tendsto_coe_infty.comp ?_
      rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
      refine tendsto_norm_atTop_iff_cobounded.1 ?_
      simpa using tendsto_natCast_atTop_atTop (R := ℝ)
    obtain ⟨n, hn⟩ := (h1.eventually (hU.mem_nhds hx)).exists
    have := key _ hn
    simp at this
    linarith [n.cast_nonneg (α := ℝ)]

/-- The edges of a disk are on its frontier. -/
theorem across_front {Z : BankPair} {C : Chamber} (hC : C ∈ Z.disks) (s : Side) : (Z.across C s).trace ⊆ frontier C.U := by
  obtain ⟨h1, h2, h3, k, hk, hkb⟩ := hC
  have hf := (N38_1Fin.frontier_strip hk).1
  have hx : ∀ y : ℝ, realPt y ∈ frontier half := fun y => by
    rw [N17_2Far.isOpen_half.frontier_eq]
    refine ⟨mem_shut.2 (by simp), fun ⟨z, hz, e⟩ => ?_⟩
    rw [OnePoint.coe_injective e] at hz; exact lt_irrefl _ (show (0:ℝ) < ((y:ℂ)).im from hz)
  have hp : pole ∈ frontier half := by
    rw [N17_2Far.isOpen_half.frontier_eq]
    exact ⟨N17_2Chart.pole_mem, fun ⟨z, _, e⟩ => OnePoint.coe_ne_infty _ e⟩
  have l : C.leave ∈ frontier C.U := by
    rw [hf]; exact ⟨pt 0, by simpa [realPt] using hx 0, hk.1.2.1⟩
  have e : C.enter ∈ frontier C.U := by rw [hf]; exact ⟨pole, hp, hk.1.2.2⟩
  rintro _ ⟨τ, hτ, rfl⟩
  rcases hτ.1.eq_or_lt with h4 | h4
  · rw [← h4]
    have : (Z.across C s).run 0 = C.leave := (N1_1J.part_start _ _ _).trans (N47_2Fin.first_run (N47_2Fin.contact_on s h2))
    rw [this]; exact l
  rcases hτ.2.eq_or_lt with h5 | h5
  · rw [h5]
    have : (Z.across C s).run 1 = C.enter := (N1_1J.part_finish _ _ _).trans (N47_2Fin.first_run (N47_2Fin.contact_on s h1))
    rw [this]; exact e
  · have h6 : (Z.across C s).run τ ∈ bank k s := by rw [hkb s]; exact ⟨τ, ⟨h4, h5⟩, rfl⟩
    rw [hf]
    obtain ⟨x, hx', e'⟩ := h6
    obtain ⟨y, -, rfl⟩ := hx'
    exact ⟨_, hx y, e'⟩

theorem closed_dom {X : Curve} : X.trace ⊆ coverFill X.trace := fun x hx hn => connectedComponentIn_subset _ _ hn hx

section
variable {u : ℂ} {r : Radial} {X : Curve} {Z : BankPair} (f : Frame u r X Z) {C : Chamber} (hC : C ∈ Z.disks)
include f hC

/-- **The visits of the frontier respect the order of the edges.** -/
theorem Frame.ord_at {t : ℝ} (ht : t ∈ Ico (C.first X) (C.last X)) : IsPreconnected (frontier C.U ∩ X.run '' Icc (C.first X) t) := by
  have hb := f.band
  have hcov := (hb.2.2.2.2.2.1.1 C hC).2
  have hbk := hb.2.2.2.2.2.2.1
  have hen : ∀ s, C.enter ∈ (Z s).trace := fun s => N47_2Fin.contact_on s hC.1
  have hE : C.enter ∈ frontier C.U ∩ X.run '' Icc (C.first X) t := by
    refine ⟨?_, C.first X, ⟨le_rfl, ht.1⟩, N47_2Fin.first_run hcov.1⟩
    exact across_front hC .left (((N47_2Fin.mem_arc (hb.1 _).1 (hC.2.2.1 .left)).2 ⟨hC.2.2.1 .left, (hen .left), (hen .left), le_rfl⟩))
  -- the arc from a visited point to the entrance
  have key : ∀ x ∈ frontier C.U ∩ X.run '' Icc (C.first X) t, ∃ A : Set Sph, IsPreconnected A ∧ x ∈ A ∧ C.enter ∈ A ∧
      A ⊆ frontier C.U ∩ X.run '' Icc (C.first X) t := by
    rintro x ⟨hx, τ, hτ, e⟩
    have hs : ∃ s, x ∈ (Z.across C s).trace := by
      rcases N47_2Fin.front_cases hC hx with h1 | h1 | ⟨s, h1⟩
      · exact ⟨.left, (N47_2Fin.mem_arc (hb.1 _).1 (hC.2.2.1 .left)).2 (by rw [h1]; exact ⟨⟨N47_2Fin.contact_on _ hC.2.1, N47_2Fin.contact_on _ hC.2.1, le_rfl⟩, hC.2.2.1 .left⟩)⟩
      · exact ⟨.left, (N47_2Fin.mem_arc (hb.1 _).1 (hC.2.2.1 .left)).2 (by rw [h1]; exact ⟨hC.2.2.1 .left, hen _, hen _, le_rfl⟩)⟩
      · exact ⟨s, N47_2Fin.open_sub _ h1⟩
    obtain ⟨s, hs⟩ := hs
    have hZ := (hb.1 s).1
    obtain ⟨p1, p2⟩ := (N47_2Fin.mem_arc hZ (hC.2.2.1 s)).1 hs
    have hτI : τ ∈ I := ⟨(N4_1.firstTime_mem X _).1.trans hτ.1, hτ.2.trans (ht.2.le.trans (N4_1.firstTime_mem X _).2)⟩
    refine ⟨((Z s).between x C.enter).trace, ?_, ?_, ?_, fun y hy => ?_⟩
    · exact isPreconnected_Icc.image _ (N17_2Window.continuous_run _).continuousOn
    · exact (N47_2Fin.mem_arc hZ p2).2 ⟨⟨p2.1, p2.1, le_rfl⟩, p2⟩
    · exact (N47_2Fin.mem_arc hZ p2).2 ⟨p2, hen s, hen s, le_rfl⟩
    · obtain ⟨q1, q2⟩ := (N47_2Fin.mem_arc hZ p2).1 hy
      refine ⟨across_front hC s ((N47_2Fin.mem_arc hZ (hC.2.2.1 s)).2 ⟨⟨p1.1, q1.2.1, p1.2.2.trans q1.2.2⟩, q2⟩), X.firstTime {y}, ⟨?_, ?_⟩, N47_2Fin.first_run ((hbk s).1 q1.2.1)⟩
      · exact (((hbk s).2 y q1.2.1 _ (hen s)).1 q2).2.2
      · exact (((hbk s).2 x p2.1 y q1.2.1).1 q1).2.2.trans ((N4_1.firstTime_le hτI e).trans hτ.2)
  refine isPreconnected_of_forall C.enter fun x hx => ?_
  obtain ⟨A, h1, h2, h3, h4⟩ := key x hx
  exact ⟨A, h4, h3, h2, h1⟩

/-- **A disk of the band is a box.** -/
theorem Frame.box {κ : ℝ≥0 → ℝ} (k : Kap r κ) {F : SphereMap} (hF : StripChart F C.U C.enter C.leave) :
    Box u r X.run C.U F (C.first X) (C.last X) := by
  have hb := f.band
  have hcov := (hb.2.2.2.2.2.1.1 C hC).2
  obtain ⟨c1, c2, c3, c4, c5⟩ := hcov
  have hUo := N57_2Fin.disk_open hC
  have hocc : C.U ⊆ Z.occupied := fun x hx => mem_iUnion₂.2 ⟨C, hC, hx⟩
  have hcl := N47_2Fin.disk_closed hC
  have hXa : X.run (C.first X) = C.enter := N47_2Fin.first_run c1
  have hXb : X.run (C.last X) = C.leave := N47_2Fin.first_run c2
  have hfI := N4_1.firstTime_mem X {C.enter}
  have hlI := N4_1.firstTime_mem X {C.leave}
  have hpt : (C.piece X).trace = X.run '' Icc (C.first X) (C.last X) := N15_1.trace_part X hfI.1 c3.le hlI.2
  rw [hpt] at c4 c5
  have honce : ∀ z ∈ Z.contacts, ∀ s ∈ I, ∀ t ∈ I, X.run s = z → X.run t = z → s = t := fun z hz s hs t ht e1 e2 => by
    have h1 : (X.times z).encard = 1 := hb.2.2.2.2.2.2.2.2.1 z hz
    obtain ⟨q, hq⟩ := encard_eq_one.1 h1
    have h2 : s ∈ X.times z := ⟨hs, e1⟩
    have h3 : t ∈ X.times z := ⟨ht, e2⟩
    rw [hq] at h2 h3; exact h2.trans h3.symm
  have hfc : ContinuousOn (coverIn u) (closure C.U) := by
    have h1 : ContinuousOn (coverDisk u) (closure C.U) := (cov_fill f.whole f.gen f.start).mono fun x hx => by
      rw [← f.lift, ← f.fill]; exact hcl hx
    exact (N59_2Fin.continuous_diskToHalf u f.hu).comp_continuousOn h1
  have hleave : ∀ t ∈ I, X.run t = X.run (C.last X) → t = C.last X := fun t ht e =>
    honce _ hC.2.1 t ht _ hlI (e.trans hXb) hXb
  have hmem : ∀ t ∈ Icc (C.first X) (C.last X), X.run t ∈ closure C.U := fun t ht => c4 ⟨t, ht, rfl⟩
  have hF' : StripChart F C.U (X.run (C.first X)) (X.run (C.last X)) := by rw [hXa, hXb]; exact hF
  have hfs := N38_1Fin.frontier_strip hF
  refine ⟨f.hu, f.whole, f.gen, f.start, by rw [f.lift], hfI.1, c3, hlI.2, hF', open_in hUo fun x hx => f.inH (Or.inl (hocc hx)),
    fun t ht e => honce _ hC.1 t ht _ hfI (e.trans hXa) hXa, hleave, hmem, c5, fun t ht hU => ?_, fun z hz t ht e => ?_,
    f.inj.mono hocc, hfc, fun t ht => ?_, ?_⟩
  · have h1 : X.run t ∉ Z.contacts := fun h2 => disjoint_left.1 (N57_2Fin.disk_rim hb hC) hU (Or.inl h2.1)
    obtain ⟨B, ⟨hB, h2, h3⟩, -⟩ := hb.2.2.2.2.2.2.2.2.2.1 _ ⟨⟨t, ht, rfl⟩, h1⟩
    have h4 : B = C := by
      by_contra hne
      obtain ⟨y, hy1, hy2⟩ := mem_closure_iff.1 h2 C.U hUo hU
      exact disjoint_left.1 (hb.2.2.2.2.1 B hB C hC hne) hy2 hy1
    rw [h4] at h3; exact h3 ⟨ht, rfl⟩
  · have h1 : X.run t ∈ Z.closed := by rw [f.fill]; exact closed_dom ⟨t, ht, rfl⟩
    rcases h1 with h1 | h1
    · exact (f.inj (hocc hz) h1 e).symm
    · exact absurd ⟨_, h1, e.symm⟩ (disjoint_left.1 f.off ⟨z, hocc hz, rfl⟩)
  · -- the visited part of the real line is connected
    have h1 := f.ord_at hC ht
    have hFc : ContinuousOn F (closure half) := hF.1.1.2
    have hGc : ContinuousOn (InverseOn F (closure half)) (closure C.U) := by
      rw [hfs.2.1]; exact N14_1.continuousOn_inverseOn isClosed_closure.isCompact hFc hF.2
    have hGs : ∀ x ∈ closure C.U, InverseOn F (closure half) x ∈ closure half ∧ F (InverseOn F (closure half) x) = x := fun x hx =>
      N14_1.inverseOn_spec (f := F) (K := closure half) (by rw [← hfs.2.1]; exact hx)
    have hGF : ∀ y : ℝ, InverseOn F (closure half) (F (realPt y)) = realPt y := fun y => by
      have h2 := hGs (F (realPt y)) (by rw [hfs.2.1]; exact ⟨_, mem_shut.2 (by simp), rfl⟩)
      exact hF.2 h2.1 (mem_shut.2 (by simp)) h2.2
    have hsub : frontier C.U ∩ X.run '' Icc (C.first X) t ⊆ closure C.U := fun x hx => frontier_subset_closure hx.1
    have hval : ∀ x ∈ frontier C.U ∩ X.run '' Icc (C.first X) t, ∃ y : ℝ, F (realPt y) = x := by
      rintro x ⟨hx, τ, hτ, e⟩
      rw [hfs.1] at hx
      obtain ⟨p, hp, rfl⟩ := hx
      rcases N17_2Far.frontier_half_cases hp with h2 | ⟨y, h2⟩
      · rw [h2, hF.1.2.2] at e
        exact absurd (hleave τ ⟨hfI.1.trans hτ.1, hτ.2.trans (ht.2.le.trans hlI.2)⟩ (e.trans hXb.symm)) (hτ.2.trans_lt ht.2).ne
      · exact ⟨y, by rw [h2]; rfl⟩
    have h3 : {x : ℝ | F (realPt x) ∈ X.run '' Icc (C.first X) t} =
        (fun x => (value (InverseOn F (closure half) x)).re) '' (frontier C.U ∩ X.run '' Icc (C.first X) t) := by
      ext y; constructor
      · intro hy
        refine ⟨F (realPt y), ⟨?_, hy⟩, by dsimp only; rw [hGF]; rfl⟩
        rw [hfs.1]; refine ⟨_, ?_, rfl⟩
        rw [N17_2Far.isOpen_half.frontier_eq]
        refine ⟨mem_shut.2 (by simp), fun ⟨z, hz, e⟩ => ?_⟩
        rw [OnePoint.coe_injective e] at hz; exact lt_irrefl _ (show (0:ℝ) < ((y:ℂ)).im from hz)
      · rintro ⟨x, hx, rfl⟩
        obtain ⟨y, rfl⟩ := hval x hx
        dsimp only
        rw [hGF]
        have : (value (realPt y)).re = y := rfl
        rw [this]; exact hx.2
    rw [h3]
    refine (h1.image _ fun x hx => ?_).ordConnected
    obtain ⟨y, hy⟩ := hval x hx
    have h4 : ContinuousAt value (InverseOn F (closure half) x) := by rw [← hy, hGF]; exact N59_2Fin.continuousAt_value
    have h5 : ContinuousWithinAt (fun x => value (InverseOn F (closure half) x)) (frontier C.U ∩ X.run '' Icc (C.first X) t) x :=
      ContinuousAt.comp_continuousWithinAt h4 ((hGc x (hsub hx)).mono hsub)
    exact Complex.continuous_re.continuousAt.comp_continuousWithinAt h5
  · have h1 := dense_of f.whole f.gen f.start k f.rough hfI.1 hlI.2 (U := C.U) (F := F) (p := C.enter) (q := C.leave)
    rw [← f.lift] at *
    exact h1 hF (N47_2Fin.first_run c2) (fun t ht e => honce _ hC.2.1 t ht _ hlI e hXb) hmem

end

end IGBlueprint.Lib.N64_8Fin
