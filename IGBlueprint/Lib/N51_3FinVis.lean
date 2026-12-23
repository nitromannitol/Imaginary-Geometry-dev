import IGBlueprint.Lib.N51_3FinFlt
import IGBlueprint.Lib.N51_3FinInd
import IGBlueprint.Lib.N49_2FinOrd

/-!
# Node 51.3: each insertion visits each seed once

`Flt.insd`: the clauses of `tourInsertions` give the clauses `Insd` of the insertion which was built. `visits_of_tour`: so each insertion visits each
seed once, at a dense set of times.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N51_3Fin

open IGBlueprint IGBlueprint.Lib

local notation "I" => unitInterval

section
variable {Z X : Curve} {t : ℕ → ℝ} {C : ℕ → Region} {b : ℕ → Curve} {T : ℝ → ℝ} (h : Flt Z t C b X T) (hB : Blk Z t C b)
include h hB

/-- The block has a strict clock. -/
theorem Flt.blockClock (hZ : Z.run 0 ≠ Z.run 1) (i : ℕ) : X.firstIn (C i) < X.lastIn (C i) ∧ ∃ e : I ≃o I, ∀ y : I,
    X.run (X.firstIn (C i) + (X.lastIn (C i) - X.firstIn (C i)) * y) = (b i).run (e y) := by
  obtain ⟨h1, h2, h3⟩ := h.rng i
  have i0 : (0:ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
  have i1 : (1:ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩
  have hlt : X.firstIn (C i) < X.lastIn (C i) := by
    refine lt_of_le_of_ne h2 fun e' => ?_
    have h4 := (h.block i).2.1
    unfold Curve.inBlock at h4
    have h5 : (b i).trace = {X.run (X.firstIn (C i))} := by
      rw [← h4, N15_1.trace_part X h1 h2 h3, ← e', Icc_self, image_singleton]
    obtain ⟨r, hr, hr', -⟩ := hB.once i 0 1 le_rfl zero_lt_one le_rfl
    have h6 : (b i).run r = X.run _ := h5.subset ⟨r, ⟨hr.1.le, hr.2.le⟩, rfl⟩
    have h7 : (b i).run 0 = X.run _ := h5.subset ⟨0, i0, rfl⟩
    rw [h6, ← h7, hB.beg i] at hr'
    exact (hB.sub i hr').2 ⟨t i, hB.dns ▸ subset_closure ⟨i, rfl⟩, rfl⟩
  refine ⟨hlt, ?_⟩
  have hd : 0 < X.lastIn (C i) - X.firstIn (C i) := sub_pos.2 hlt
  have hin : ∀ y ∈ I, X.firstIn (C i) + (X.lastIn (C i) - X.firstIn (C i)) * y ∈ I := fun y hy =>
    ⟨by nlinarith [hy.1], by nlinarith [hy.2]⟩
  have hX : N36_2Fin.NC X.run := by
    have e0 : X.run 0 = Z.run 0 := by
      rw [h.run 0 i0 (by rintro ⟨s, hs, _, _, h', _⟩; exact absurd hs.1 (not_le.2 h')), h.T01.1]
    have e1 : X.run 1 = Z.run 1 := by
      rw [h.run 1 i1 (by rintro ⟨_, _, u, hu, _, h', _⟩; exact absurd hu.2 (not_le.2 h')), h.T01.2]
    exact N49_2Fin.nc_of_ne (a := ⟨0, i0⟩) (b := ⟨1, i1⟩) (by rw [show X.run ((⟨0, i0⟩ : I) : ℝ) = _ from e0, show X.run ((⟨1, i1⟩ : I) : ℝ) = _ from e1]; exact hZ)
  have hF : N36_2Fin.NC fun y => X.run (X.firstIn (C i) + (X.lastIn (C i) - X.firstIn (C i)) * y) := fun y hy y' hy' hyy => by
    obtain ⟨s, hs, hne⟩ := hX _ (hin y hy) _ (hin y' hy') (by nlinarith)
    have e' : X.firstIn (C i) + (X.lastIn (C i) - X.firstIn (C i)) * ((s - X.firstIn (C i)) / (X.lastIn (C i) - X.firstIn (C i))) = s := by
      rw [mul_div_cancel₀ _ hd.ne']; ring
    refine ⟨(s - X.firstIn (C i)) / (X.lastIn (C i) - X.firstIn (C i)), ⟨(le_div_iff₀ hd).2 (by nlinarith [hs.1]), (div_le_iff₀ hd).2 (by nlinarith [hs.2])⟩, ?_⟩
    dsimp only
    rw [e']; exact hne
  obtain ⟨e, he⟩ := N36_2Fin.run_iso ((N17_2Window.continuous_run X).comp (by fun_prop)).continuousOn hF
  refine ⟨e, fun y => ?_⟩
  rw [← (h.block i).2.1]; exact (he y).symm

theorem Flt.insd (hZ : Z.run 0 ≠ Z.run 1) : Insd Z t C b X T := by
  have key := h.blockClock hB hZ
  refine ⟨h.clock, h.block, h.run, h.flat, fun i u hu hm ho => ?_, fun s hs s' hs' hss => ?_⟩
  · obtain ⟨hlt, e, he⟩ := key i
    obtain ⟨h1, h2, h3⟩ := h.rng i
    have hd : 0 < X.lastIn (C i) - X.firstIn (C i) := sub_pos.2 hlt
    set y := e.symm ⟨u, hu⟩ with hy
    have hey : ((e y : I) : ℝ) = u := by rw [hy, OrderIso.apply_symm_apply]
    refine ⟨X.firstIn (C i) + (X.lastIn (C i) - X.firstIn (C i)) * y, ⟨⟨by nlinarith [y.2.1], by nlinarith [y.2.2]⟩, by rw [he, hey]⟩, ?_⟩
    rintro s ⟨hs, hs'⟩
    have hr : s ∈ X.inRegion (C i) := ⟨hs, by rw [hs']; exact hm⟩
    have h4 : X.firstIn (C i) ≤ s := csInf_le ⟨0, fun _ h' => h'.1.1⟩ hr
    have h5 : s ≤ X.lastIn (C i) := le_csSup ⟨1, fun _ h' => h'.1.2⟩ hr
    have hyI : (s - X.firstIn (C i)) / (X.lastIn (C i) - X.firstIn (C i)) ∈ I := ⟨div_nonneg (by linarith) hd.le, (div_le_one hd).2 (by linarith)⟩
    have h6 : X.firstIn (C i) + (X.lastIn (C i) - X.firstIn (C i)) * ((s - X.firstIn (C i)) / (X.lastIn (C i) - X.firstIn (C i))) = s := by
      rw [mul_div_cancel₀ _ hd.ne']; ring
    have h7 := he ⟨_, hyI⟩
    rw [h6, hs'] at h7
    have h8 := ho _ (e ⟨_, hyI⟩).2 h7.symm
    have h9 : (⟨_, hyI⟩ : I) = y := e.injective (Subtype.ext (h8.trans hey.symm))
    rw [← h9]; exact h6.symm
  · rcases (h.clock.2.1 hs hs' hss.le).lt_or_eq with h1 | h1
    · -- a position between
      have hm := h.maps hs
      have hm' := h.maps hs'
      have h2 : (T s + T s') / 2 ∈ closure (range t) := by rw [hB.dns]; exact ⟨by linarith [hm.1, hm'.1], by linarith [hm.2, hm'.2]⟩
      obtain ⟨_, h3, i, rfl⟩ := mem_closure_iff.1 h2 (Ioo (T s) (T s')) isOpen_Ioo ⟨by linarith, by linarith⟩
      obtain ⟨hlt, e, he⟩ := key i
      obtain ⟨g1, g2, g3⟩ := h.rng i
      obtain ⟨r, hr, hr1, hr2⟩ := hB.once i 0 1 le_rfl zero_lt_one le_rfl
      have hrI : r ∈ I := ⟨hr.1.le, hr.2.le⟩
      refine ⟨i, r, hrI, hr1, hr2, _, ?_, by rw [he (e.symm ⟨r, hrI⟩), OrderIso.apply_symm_apply]⟩
      set y := e.symm ⟨r, hrI⟩
      have hv : X.firstIn (C i) + (X.lastIn (C i) - X.firstIn (C i)) * y ∈ Icc (X.firstIn (C i)) (X.lastIn (C i)) :=
        ⟨by nlinarith [y.2.1], by nlinarith [y.2.2]⟩
      have hvI : X.firstIn (C i) + (X.lastIn (C i) - X.firstIn (C i)) * y ∈ I := ⟨g1.trans hv.1, hv.2.trans g3⟩
      have hvT := ((h.block i).2.2 _ hvI).2 hv
      exact ⟨not_le.1 fun h' => absurd (h.clock.2.1 hvI hs h') (not_le.2 (hvT ▸ h3.1)),
        not_le.1 fun h' => absurd (h.clock.2.1 hs' hvI h') (not_le.2 (hvT ▸ h3.2))⟩
    · obtain ⟨i, hi⟩ := h.flat s hs s' hs' hss h1
      obtain ⟨hlt, e, he⟩ := key i
      have hd : 0 < X.lastIn (C i) - X.firstIn (C i) := sub_pos.2 hlt
      have b1 := ((h.block i).2.2 s hs).1 hi.symm
      have b2 := ((h.block i).2.2 s' hs').1 (h1 ▸ hi.symm)
      have m : ∀ x ∈ Icc (X.firstIn (C i)) (X.lastIn (C i)), (x - X.firstIn (C i)) / (X.lastIn (C i) - X.firstIn (C i)) ∈ I := fun x hx =>
        ⟨div_nonneg (by linarith [hx.1]) hd.le, (div_le_one hd).2 (by linarith [hx.2])⟩
      have h3 : e ⟨_, m s b1⟩ < e ⟨_, m s' b2⟩ := e.strictMono (show (s - _) / _ < (s' - _) / _ from (div_lt_div_iff_of_pos_right hd).2 (by linarith))
      obtain ⟨r, hr, hr1, hr2⟩ := hB.once i _ _ (e ⟨_, m s b1⟩).2.1 h3 (e ⟨_, m s' b2⟩).2.2
      have hrI : r ∈ I := ⟨(e ⟨_, m s b1⟩).2.1.trans hr.1.le, hr.2.le.trans (e ⟨_, m s' b2⟩).2.2⟩
      refine ⟨i, r, hrI, hr1, hr2, _, ?_, by rw [he (e.symm ⟨r, hrI⟩), OrderIso.apply_symm_apply]⟩
      have h4 : (⟨_, m s b1⟩ : I) < e.symm ⟨r, hrI⟩ := (e.lt_symm_apply).2 hr.1
      have h5 : e.symm ⟨r, hrI⟩ < (⟨_, m s' b2⟩ : I) := (e.symm_apply_lt).2 hr.2
      have h4' := (div_lt_iff₀ hd).1 (show (s - X.firstIn (C i)) / _ < ((e.symm ⟨r, hrI⟩ : I) : ℝ) from h4)
      have h5' := (lt_div_iff₀ hd).1 (show ((e.symm ⟨r, hrI⟩ : I) : ℝ) < (s' - X.firstIn (C i)) / _ from h5)
      constructor <;> nlinarith

end

variable {K : ℝ} {w : Word} {g : HField} {e : BoundaryList} {z : SeedList} {X : Curve}

/-- The insertion of the blocks visits each seed once, at a dense set of times. -/
theorem visits_insd (h : Lps K w g e z) (hz : inHalf z) {Z : Curve} {t : ℕ → ℝ} {T : ℝ → ℝ}
    (hB : Blk Z t (fun i => Fusion.cell (fusedAt K w g (z i))) fun i => Fusion.block (fusedAt K w g (z i)))
    (hX : Insd Z t (fun i => Fusion.cell (fusedAt K w g (z i))) (fun i => Fusion.block (fusedAt K w g (z i))) X T) : X.denseVisits z := by
  have hvis : ∀ i, ∃! s, s ∈ X.times (pt (z i)) := fun i => by
    obtain ⟨u, hu, a1, a2⟩ := h.seed hz i
    have := hX.once i u hu (by rw [a1]; exact h.mem i) a2
    rwa [a1] at this
  refine ⟨hvis, N44_1Fin.Cod.dense_of_between fun a b ha hab hb => ?_⟩
  obtain ⟨i, u, hu, hm, ho, r, hr, hr'⟩ := hX.dense a ⟨ha, hab.le.trans hb⟩ b ⟨ha.trans hab.le, hb⟩ hab
  have hK' : IsClosed (X.run '' (Icc 0 a ∪ Icc b 1)) :=
    ((isCompact_Icc.union isCompact_Icc).image (N17_2Window.continuous_run X)).isClosed
  have hrI : r ∈ I := ⟨ha.trans hr.1.le, hr.2.le.trans hb⟩
  have hn : (Fusion.block (fusedAt K w g (z i))).run u ∉ X.run '' (Icc 0 a ∪ Icc b 1) := by
    rintro ⟨s, hs, e'⟩
    have hsI : s ∈ I := by
      rcases hs with hs | hs
      · exact ⟨hs.1, hs.2.trans (hab.le.trans hb)⟩
      · exact ⟨ha.trans (hab.le.trans hs.1), hs.2⟩
    have := (hX.once i u hu hm ho).unique ⟨hsI, e'⟩ ⟨hrI, hr'⟩
    subst this
    rcases hs with hs | hs
    · linarith [hs.2, hr.1]
    · linarith [hs.1, hr.2]
  have hO : IsOpen (pt ⁻¹' (Fusion.cell (fusedAt K w g (z i)) \ X.run '' (Icc 0 a ∪ Icc b 1))) :=
    ((hB.isOpen i).sdiff hK').preimage OnePoint.continuous_coe
  obtain ⟨x, hx, e'⟩ := h.sub i hm
  rw [← e'] at hm hn
  obtain ⟨_, h5, k, rfl⟩ := mem_closure_iff.1 (hz.1.2 hx) _ hO ⟨hm, hn⟩
  refine ⟨k, ?_⟩
  have h6 : X.firstTime {pt (z k)} ∈ I := N44_1Fin.Cod.visit_mem X (z k)
  obtain ⟨s, hs, -⟩ := hvis k
  have h7 : X.run (X.firstTime {pt (z k)}) = pt (z k) := (N17_2Step.firstTime_spec (show pt (z k) ∈ X.trace from ⟨s, hs.1, hs.2⟩)).2
  by_contra hcon
  refine h5.2 ⟨_, ?_, h7⟩
  by_cases h8 : X.firstTime {pt (z k)} ≤ a
  · exact Or.inl ⟨h6.1, h8⟩
  · refine Or.inr ⟨?_, h6.2⟩
    by_contra h9
    exact hcon ⟨not_le.1 h8, not_le.1 h9⟩

/-- **Each insertion visits each seed once**, at a dense set of times. -/
theorem visits_of_tour (h : Lps K w g e z) (hz : inHalf z)
    (hP : ∀ Z v, (boundaryTree K w e g).tours e Z v → ∀ i, position (boundaryTree K w e g) v (fusedAt K w g (z i)) ∈ unitInterval ∧
      Z.run (position (boundaryTree K w e g) v (fusedAt K w g (z i))) = (Fusion.past (fusedAt K w g (z i))).finish)
    (hT : tourInsertions K w g e z X) : X.denseVisits z := by
  obtain ⟨Z, v, T, h1, h2, h3, h4, h5, h6, h7⟩ := hT
  have hB := h.blk hz h1 (hP Z v h1) h4 h3
  have hF : Flt Z (position (boundaryTree K w e g) v ∘ fusedAt K w g ∘ z) (fun i => Fusion.cell (fusedAt K w g (z i)))
      (fun i => Fusion.block (fusedAt K w g (z i))) X T :=
    ⟨h2, fun i => ⟨(h5 i).2.1.2.1, (h5 i).2.1.2.2.1, (h5 i).2.2.2⟩, h6, h7,
      fun i => (h5 i).2.1.2.2.2.1.trans (h5 i).2.2.1.symm, fun i => (h5 i).2.1.2.2.2.2.trans (h5 i).2.2.1.symm⟩
  have hne : Z.run 0 ≠ Z.run 1 := by
    rw [show Z.run 0 = pt 0 from h1.1.1, show Z.run 1 = pole from h1.1.2.1]; exact OnePoint.coe_ne_infty _
  exact visits_insd h hz hB (hF.insd hB hne)

end IGBlueprint.Lib.N51_3Fin
