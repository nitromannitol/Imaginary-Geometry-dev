import IGBlueprint.Lib.N57_2FinTru

/-!
# Node 57.2: a band from its parts after early cuts

`Tb Z X a`: the banks `Z` up to the point `X a`. `Good Z X a`: these are the banks of the future of `X` after the separating time `a`.
`pre_glue`: if there are good times arbitrarily close to zero, then `Z` are banks of `X`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N57_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin
open IGBlueprint.Lib.N57_1Fin (Cut)

local notation "I" => unitInterval

variable {Z : BankPair} {X : Curve} {a a' : ℝ} {w z : Sph} {C : Chamber} {s : Side}

/-- The banks up to the point `X a`. -/
def Tb (Z : BankPair) (X : Curve) (a : ℝ) : BankPair := fun s => (Z s).part 0 ((Z s).firstTime {X.run a})

/-- After the time `a` the cut banks are banks. -/
structure Good (Z : BankPair) (X : Curve) (a : ℝ) : Prop where
  cut : Cut X.run a
  mem : ∀ s, X.run a ∈ (Z s).trace
  pre : Pre (Tb Z X a) (Tb Z X a).disks (X.part a 1)

/-- The ends of the banks. -/
structure Ends (Z : BankPair) (X : Curve) : Prop where
  walk : ∀ s, (Z s).Simple ∧ (Z s).start = X.finish ∧ (Z s).finish = X.start
  leave : X.times X.start = {0}

theorem cut_move (hc : Cut X.run a) : ∃ t ∈ I, X.run t ≠ X.run 0 :=
  ⟨a, cutI hc, fun e => hc.1.1.ne' (hc.2 0 ⟨le_rfl, hc.1.1.le⟩ a ⟨le_rfl, hc.1.2.le⟩ e.symm).1.symm⟩

/-- **The banks are cut at the point.** -/
theorem trunc_tb (h : Ends Z X) (hc : Cut X.run a) (hm : ∀ s, X.run a ∈ (Z s).trace) : Trunc Z (Tb Z X a) X (X.part a 1) a := by
  refine ⟨hc, exists_rest (cut_move hc) (cutI hc) ⟨zero_le_one, le_rfl⟩ hc.1.2, fun s => ⟨_, first_run (hm s), ?_⟩⟩
  refine exists_rest (simple_move (h.walk s).1) ⟨le_rfl, zero_le_one⟩ (fmem _ _) ((fmem _ _).1.lt_of_ne fun e => ?_)
  have h1 := first_run (hm s)
  rw [← e] at h1
  have h2 : X.run 1 = X.run a := (h.walk s).2.1.symm.trans h1
  exact hc.1.2.ne' (hc.2 a ⟨hc.1.1.le, le_rfl⟩ 1 ⟨hc.1.2.le, le_rfl⟩ h2.symm).2

section Main

variable (h : Ends Z X)
include h

theorem Good.tr (g : Good Z X a) : Trunc Z (Tb Z X a) X (X.part a 1) a := trunc_tb h g.cut g.mem

theorem tb_mem (g : Good Z X a) (hw : w ∈ (Z s).trace) :
    w ∈ (Tb Z X a s).trace ↔ (Z s).firstTime {w} ≤ (Z s).firstTime {X.run a} := by
  obtain ⟨b, hb, τ, hτ⟩ := (g.tr h).bank s
  have e : (Z s).firstTime {X.run a} = b := by rw [← hb, N15_1.firstTime_run (h.walk s).1 hτ.hb]
  rw [e]
  exact ⟨fun h1 => (hτ.first_mem (h.walk s).1 h1).2, fun h1 => hτ.mem_trace hw ⟨(fmem _ _).1, h1⟩⟩

theorem tb_sub (g : Good Z X a) : (Tb Z X a s).trace ⊆ (Z s).trace := by
  obtain ⟨b, hb, τ, hτ⟩ := (g.tr h).bank s
  exact hτ.trace_sub

theorem tb_prec (g : Good Z X a) (hw : w ∈ (Tb Z X a s).trace) (hz : z ∈ (Tb Z X a s).trace) :
    (Tb Z X a s).precedes w z ↔ (Z s).precedes w z := by
  obtain ⟨b, hb, τ, hτ⟩ := (g.tr h).bank s
  exact hτ.prec (hτ.trace_sub hw) (hτ.first_mem (h.walk s).1 hw) (hτ.trace_sub hz) (hτ.first_mem (h.walk s).1 hz)

theorem tb_contact (g : Good Z X a) (hw : w ∈ (Tb Z X a).contacts) : w ∈ Z.contacts := ⟨tb_sub h g hw.1, tb_sub h g hw.2⟩

theorem tb_across (g : Good Z X a) (hC : C ∈ (Tb Z X a).disks) (s : Side) : (Tb Z X a).across C s = Z.across C s := by
  obtain ⟨b, hb, τ, hτ⟩ := (g.tr h).bank s
  have h1 := contact_on s hC.1
  have h2 := contact_on s hC.2.1
  exact hτ.between (hτ.trace_sub h2) (hτ.first_mem (h.walk s).1 h2) (hτ.trace_sub h1) (hτ.first_mem (h.walk s).1 h1)
    ((tb_prec h g h2 h1).1 (hC.2.2.1 s)).2.2

/-- **Disks of the cut banks are disks.** -/
theorem tb_disk (g : Good Z X a) (hC : C ∈ (Tb Z X a).disks) : C ∈ Z.disks := by
  obtain ⟨h1, h2, h3, f, hf, hfb⟩ := hC
  refine ⟨tb_contact h g h1, tb_contact h g h2, fun s => (tb_prec h g (contact_on s h2) (contact_on s h1)).1 (h3 s), f, hf, fun s => ?_⟩
  rw [← tb_across h g ⟨h1, h2, h3, f, hf, hfb⟩]; exact hfb s

/-- **The good times are nested.** -/
theorem nest (g : Good Z X a) (g' : Good Z X a') (hle : a' ≤ a) : (Tb Z X a).disks ⊆ (Tb Z X a').disks := by
  rcases hle.eq_or_lt with rfl | hlt
  · exact Subset.rfl
  obtain ⟨τ, hτ⟩ := (g'.tr h).tail
  have ha : a ∈ Icc a' 1 := ⟨hle, g.cut.1.2.le⟩
  have hcut : Cut (X.part a' 1).run (τ a) := by
    refine ⟨⟨?_, ?_⟩, fun x hx y hy e => ?_⟩
    · rw [← hτ.zero]; exact hτ.mono hτ.memA ha hlt
    · rw [← hτ.one]; exact hτ.mono ha hτ.memB g.cut.1.2
    · have hx' : x ∈ I := ⟨hx.1, hx.2.trans (hτ.mem ha).2⟩
      have hy' : y ∈ I := ⟨(hτ.mem ha).1.trans hy.1, hy.2⟩
      obtain ⟨u, hu, rfl⟩ := hτ.surj hx'
      obtain ⟨v, hv, rfl⟩ := hτ.surj hy'
      rw [hτ.run u hu, hτ.run v hv] at e
      obtain ⟨e1, e2⟩ := g.cut.2 u ⟨(hτ.sub hu).1, (hτ.le_iff hu ha).1 hx.2⟩ v ⟨(hτ.le_iff ha hv).1 hy.1, hv.2⟩ e
      exact ⟨by rw [e1], by rw [e2]⟩
  have hrun : (X.part a' 1).run (τ a) = X.run a := hτ.run a ha
  have hle' : ∀ s, (Z s).firstTime {X.run a} ≤ (Z s).firstTime {X.run a'} := fun s => by
    -- the point of the larger time lies on the cut banks of the smaller time
    have hm : IsPreconnected (Tb Z X a' s).trace := isPreconnected_Icc.image _ (N17_2Window.continuous_run _).continuousOn
    have h0 : (Tb Z X a' s).start = X.finish := by
      obtain ⟨b, hb, σ, hσ⟩ := (g'.tr h).bank s; rw [hσ.start]; exact (h.walk s).2.1
    have h1 : (Tb Z X a' s).finish = X.run a' := by
      obtain ⟨b, hb, σ, hσ⟩ := (g'.tr h).bank s; rw [hσ.finish, hb]
    have hcl : ∀ {p q : ℝ}, IsClosed (X.run '' Icc p q) := (isCompact_Icc.image (N17_2Window.continuous_run X)).isClosed
    have hcov : (Tb Z X a' s).trace ⊆ X.run '' Icc 0 a ∪ X.run '' Icc a 1 := fun w hw => by
      have h2 := (g'.pre.back s).1 hw
      rw [hτ.trace] at h2
      obtain ⟨u, hu, rfl⟩ := h2
      rcases le_total u a with h3 | h3
      · exact Or.inl ⟨u, ⟨(hτ.sub hu).1, h3⟩, rfl⟩
      · exact Or.inr ⟨u, ⟨h3, hu.2⟩, rfl⟩
    obtain ⟨w, hw, ⟨u, hu, e1⟩, v, hv, e2⟩ := isPreconnected_closed_iff.1 hm _ _ hcl hcl hcov
      ⟨X.run a', h1 ▸ ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩, a', ⟨g'.cut.1.1.le, hle⟩, rfl⟩
      ⟨X.finish, h0 ▸ ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩, 1, ⟨g.cut.1.2.le, le_rfl⟩, rfl⟩
    have e3 := (g.cut.2 u hu v hv (e1.trans e2.symm)).1
    rw [← e1, e3] at hw
    exact (tb_mem h g' (g.mem s)).1 hw
  have tr : Trunc (Tb Z X a') (Tb Z X a) (X.part a' 1) (X.part a 1) (τ a) := by
    refine ⟨hcut, ?_, fun s => ?_⟩
    · have h1 := exists_rest (cut_move hcut) (hτ.mem ha) ⟨zero_le_one, le_rfl⟩ hcut.1.2
      have h2 := hτ.part ha hτ.memB ha.2
      rw [hτ.one] at h2
      rwa [h2] at h1
    · obtain ⟨b, hb, σ, hσ⟩ := (g'.tr h).bank s
      have eb : (Z s).firstTime {X.run a'} = b := by rw [← hb, N15_1.firstTime_run (h.walk s).1 hσ.hb]
      have hm : (Z s).firstTime {X.run a} ∈ Icc 0 b := ⟨(fmem _ _).1, eb ▸ hle' s⟩
      obtain ⟨b', hb', σ', hσ'⟩ := (g.tr h).bank s
      have eb' : (Z s).firstTime {X.run a} = b' := by rw [← hb', N15_1.firstTime_run (h.walk s).1 hσ'.hb]
      rw [eb'] at hm
      refine ⟨σ b', by rw [hσ.run _ hm, hb', hrun], ?_⟩
      have h1 := hσ.part hσ.memA hm hm.1
      rw [hσ.zero] at h1
      have h2 : Tb Z X a s = (Tb Z X a' s).part 0 (σ b') := by rw [h1]; show (Z s).part 0 _ = _; rw [eb']
      rw [h2]
      refine exists_rest (simple_move (g'.pre.walk s).1) ⟨le_rfl, zero_le_one⟩ (hσ.mem hm) ?_
      rw [← hσ.zero]; exact hσ.mono hσ.memA hm hσ'.lt
  have h1 := pre_trunc g'.pre tr
  rw [disks_eq h1]
  exact fun C hC => hC.1

end Main

end IGBlueprint.Lib.N57_2Fin
