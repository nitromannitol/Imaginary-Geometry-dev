import IGBlueprint.Lib.N57_2FinGen
import IGBlueprint.Lib.N57_2FinOcc

/-!
# Node 57.2: a late disk and its banks under the lifted chart

`fits_img`: a chart of a disk, followed by the lifted chart, is a chart of the image. `bank_clock`: the first part of a bank after the cut is, on
another clock, the first part of the bank of the whole path. `far_ends`: the closure of a late disk contains neither end of the path.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real Classical

namespace IGBlueprint.Lib.N57_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin
open IGBlueprint.Lib.N57_1Fin (Cut)
open IGBlueprint.Lib.N23_1Fin (AllGen)

local notation "I" => unitInterval

theorem fits_img {Φ : SphereMap} {X : Curve} {Z : BankPair} {G : Set Chamber} {C : Chamber} (h : Pre Z G X) (hΦ : Emb Φ Z G) (hC : C ∈ G) {f : SphereMap}
    (hf : Z.fits C f) : (Z.projected Φ).fits (C.image Φ) (Φ ∘ f) := by
  refine ⟨strip_img h hΦ hC hf.1, fun s => ?_⟩
  obtain ⟨σ, hσ⟩ := exists_seen (hΦ.cont.mono (walk_closed s)) (hΦ.inj.mono (walk_closed s))
  have h1 : ((Z.projected Φ).across (C.image Φ) s).openTrace = Φ '' (Z.across C s).openTrace := (hσ.between_trace ((h.fit hC).2.2.1 s)).2
  rw [h1, ← hf.2 s]
  exact image_comp _ _ _

theorem Rest.inv {c d : Curve} {a b : ℝ} {τ : ℝ → ℝ} (h : Rest c d a b τ) :
    ∃ σ : ℝ → ℝ, ContinuousOn σ I ∧ StrictMonoOn σ I ∧ σ 0 = a ∧ σ 1 = b ∧ (∀ y ∈ I, σ y ∈ Icc a b) ∧ ∀ y ∈ I, c.run (σ y) = d.run y := by
  have hs : ∀ y : I, ∃ x : Icc a b, τ x = y := fun y => by obtain ⟨x, hx, e⟩ := h.surj y.2; exact ⟨⟨x, hx⟩, e⟩
  let f : Icc a b → I := fun x => ⟨τ x, h.mem x.2⟩
  have hf : StrictMono f := fun x y hxy => h.mono x.2 y.2 hxy
  have hfs : Function.Surjective f := fun y => by obtain ⟨x, e⟩ := hs y; exact ⟨x, Subtype.ext e⟩
  let e := hf.orderIsoOfSurjective f hfs
  have he : ∀ x, e x = f x := fun x => rfl
  let σ : ℝ → ℝ := fun y => if hy : y ∈ I then (e.symm ⟨y, hy⟩ : ℝ) else 0
  have hσ : ∀ y (hy : y ∈ I), σ y = e.symm ⟨y, hy⟩ := fun y hy => dite_eq_left hy
  have hσm : ∀ y ∈ I, σ y ∈ Icc a b := fun y hy => by rw [hσ y hy]; exact (e.symm ⟨y, hy⟩).2
  have hτσ : ∀ y ∈ I, τ (σ y) = y := fun y hy => by
    have : f (e.symm ⟨y, hy⟩) = ⟨y, hy⟩ := by rw [← he, e.apply_symm_apply]
    rw [hσ y hy]; exact congrArg Subtype.val this
  refine ⟨σ, ?_, fun x hx y hy hxy => ?_, ?_, ?_, hσm, fun y hy => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp e.symm.continuous).congr fun y => (hσ y.1 y.2).symm
  · rw [hσ x hx, hσ y hy]; exact e.symm.strictMono hxy
  · exact h.mono.injOn (hσm 0 ⟨le_rfl, zero_le_one⟩) h.memA (by rw [hτσ 0 ⟨le_rfl, zero_le_one⟩, h.zero])
  · exact h.mono.injOn (hσm 1 ⟨zero_le_one, le_rfl⟩) h.memB (by rw [hτσ 1 ⟨zero_le_one, le_rfl⟩, h.one])
  · rw [← h.run _ (hσm y hy), hτσ y hy]

/-- **The clocks of a bank.** -/
theorem bank_clock {c c' e : Curve} {φ : SphereMap} {b b₂ : ℝ} (h1 : ∃ τ, Rest c' e 0 b τ) (h3 : ∃ τ, Rest c (e.map φ) 0 b₂ τ) (hb₂ : b₂ < 1)
    (hc : ContinuousOn φ e.trace) (hi : InjOn φ e.trace) :
    ∃ τ : ℝ → ℝ, ContinuousOn τ (Icc 0 b) ∧ StrictMonoOn τ (Icc 0 b) ∧ τ 0 = 0 ∧ (∀ u ∈ Icc 0 b, τ u ∈ Ico (0:ℝ) 1) ∧
      ∀ u ∈ Icc 0 b, c.run (τ u) = φ (c'.run u) := by
  obtain ⟨τ₁, r1⟩ := h1
  obtain ⟨τ₃, r3⟩ := h3
  obtain ⟨τ₂, r2⟩ := exists_seen hc hi
  obtain ⟨σ, s1, s2, s3, s4, s5, s6⟩ := r3.inv
  have m1 : ∀ u ∈ Icc 0 b, τ₁ u ∈ I := fun u hu => r1.mem hu
  have z1 : (0:ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
  have o1 : (1:ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩
  have m2 : ∀ u ∈ I, τ₂ u ∈ I := fun u hu =>
    ⟨r2.zero ▸ r2.mono.monotoneOn z1 hu hu.1, r2.one ▸ r2.mono.monotoneOn hu o1 hu.2⟩
  refine ⟨fun u => σ (τ₂ (τ₁ u)), s1.comp (r2.cont.comp_continuousOn r1.cont) fun u hu => m2 _ (m1 u hu),
    fun x hx y hy hxy => s2 (m2 _ (m1 x hx)) (m2 _ (m1 y hy)) (r2.mono (m1 x hx) (m1 y hy) (r1.mono hx hy hxy)), ?_, fun u hu => ?_, fun u hu => ?_⟩
  · simp only [r1.zero, r2.zero, s3]
  · have := s5 _ (m2 _ (m1 u hu)); exact ⟨this.1, this.2.trans_lt hb₂⟩
  · simp only
    rw [s6 _ (m2 _ (m1 u hu)), r2.run _ (m1 u hu), r1.run u hu]

/-- **The ends of the path are far from a late disk.** -/
theorem far_ends {Z : BankPair} {X : Curve} {C : Chamber} {a : ℝ} (hP : Pre Z Z.disks X) (hC : C ∈ late Z.disks X a) (ha : 0 < a)
    (hU : C.U ⊆ half) (h0 : X.finish = pt 0) (h1 : X.start = pole) (hO : ∀ t ∈ Ioo (0 : ℝ) 1, ((Z .left).run '' Ioo 0 t ∩ Z.contacts).Nonempty) :
    pt 0 ∉ closure C.U ∧ pole ∉ closure C.U := by
  obtain ⟨hCd, hf⟩ := hC
  have hs := fun s => (hP.walk s).1
  obtain ⟨l, hl, e, he, hle, e1, e2, e3⟩ := edge_times (hs .left) hCd
  have hr0 : (Z .left).run 0 = pt 0 := (hP.walk .left).2.1.trans h0
  have hr1 : (Z .left).run 1 = pole := (hP.walk .left).2.2.trans h1
  have z1 : (0:ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
  have o1 : (1:ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩
  have hX0 : X.firstTime {pole} = 0 := le_antisymm (N4_1.firstTime_le z1 h1) (N4_1.firstTime_mem _ _).1
  have hen : C.enter ≠ pole := fun h => by
    have : a ≤ X.firstTime {C.enter} := hf
    rw [h, hX0] at this; linarith
  have hen0 : C.enter ≠ pt 0 := fun h => by
    have := (hs .left) he z1 (by rw [e2, hr0, h]); linarith [hl.1]
  have hle1 : C.leave ≠ pole := fun h => by
    have := (hs .left) hl o1 (by rw [e1, hr1, h]); linarith [he.2]
  have hle0 : C.leave ≠ pt 0 := fun h => by
    have hl0 : l = 0 := (hs .left) hl z1 (by rw [e1, hr0, h])
    subst hl0
    rcases he.2.lt_or_eq with h2 | h2
    · obtain ⟨_, ⟨t, ht, rfl⟩, hc⟩ := hO e ⟨hle, h2⟩
      exact edge_free hs hP.order hCd (s := .left) (by rw [e3]; exact ⟨t, ht, rfl⟩) hc
    · rw [h2, hr1] at e2; exact hen e2.symm
  have hcon : ∀ s, ∀ w ∈ (Z.across C s).openTrace, w ≠ pt 0 ∧ w ≠ pole := fun s w hw => by
    have h2 := edge_free hs hP.order hCd hw
    have c0 : pt 0 ∈ Z.contacts := ⟨⟨0, z1, (hP.walk _).2.1.trans h0⟩, ⟨0, z1, (hP.walk _).2.1.trans h0⟩⟩
    have c1 : pole ∈ Z.contacts := ⟨⟨1, o1, (hP.walk _).2.2.trans h1⟩, ⟨1, o1, (hP.walk _).2.2.trans h1⟩⟩
    exact ⟨fun h => h2 (h ▸ c0), fun h => h2 (h ▸ c1)⟩
  obtain ⟨-, -, -, f, hf, hfb⟩ := hCd
  have key : ∀ p ∈ closure C.U, p ≠ pt 0 ∧ p ≠ pole := fun p hp => by
    rw [(N38_1Fin.frontier_strip hf).2.1] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    by_cases hqh : q ∈ half
    · have h2 := hU (hf.1.1.1.2.2.1.mapsTo hqh)
      exact ⟨half_ne h2, fun e => N17_2Comp.pole_not_mem_half (e ▸ h2)⟩
    · by_cases hq1 : q = pole
      · rw [hq1, hf.1.2.2]; exact ⟨hen0, hen⟩
      · have hqf : q ∈ frontier half := by rw [frontier, N1_2.isRegion_half.1.interior_eq]; exact ⟨hq, hqh⟩
        obtain ⟨y, rfl⟩ := front_half hqf hq1
        rcases lt_trichotomy y 0 with h | h | h
        · exact hcon .left _ (by rw [← hfb]; exact ⟨_, ⟨y, show 0 < (-1:ℝ) * y by linarith, rfl⟩, rfl⟩)
        · rw [h, show realPt 0 = pt 0 by unfold realPt; simp, hf.1.2.1]; exact ⟨hle0, hle1⟩
        · exact hcon .right _ (by rw [← hfb]; exact ⟨_, ⟨y, show 0 < (1:ℝ) * y by linarith, rfl⟩, rfl⟩)
  exact ⟨fun h => (key _ h).1 rfl, fun h => (key _ h).2 rfl⟩

end IGBlueprint.Lib.N57_2Fin
