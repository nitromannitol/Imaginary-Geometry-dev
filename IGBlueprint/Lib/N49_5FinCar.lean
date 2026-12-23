import IGBlueprint.Lib.N49_5FinGlu
import IGBlueprint.Lib.N49_5FinLog

/-!
# Node 49.5: outer parts of two bands correspond

`B` is a band of `X'` for the target `v`, `c'` one of its contacts. `out_reg`: if the walks behind `c'` stay in `Reg μ`, so does the whole part
behind `c'`. `carry`: if `mv v u` takes the walks behind `c'` to the walks `Z s` and the path up to `c'` to `X`, then it takes the band behind `c'`
to the part of `Z` behind `mv v u c'`, and this is a band.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N49_5Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N47_2Fin
open IGBlueprint.Lib.N57_2Fin (band_closed disk_open of_rim rim_of prec_trans)

local notation "I" => unitInterval

variable {Z B : BankPair} {X X' : Curve} {c c' w : Sph} {u v : ℂ} {μ : ℝ}

/-- A band in the half-plane, from the target to the opening. -/
structure Bd (B : BankPair) (X' : Curve) : Prop where
  ord : B.ordered X'
  sub : B.closed ⊆ closure half
  disk : ∀ C ∈ B.disks, C.U ⊆ half
  start : X'.start = pole
  finish : X'.finish = pt 0

namespace Bd

variable (h : Bd B X') (hc : c' ∈ B.contacts) (h0 : c' ≠ pt 0) (h1 : c' ≠ pole)
include h hc h0 h1

omit hc h0 in
theorem hf (s : Side) : c' ≠ (B s).finish := by rw [(h.ord.1 s).2.2, h.start]; exact h1

omit h0 in
theorem pre : Pre (Zo B c') (Zo B c').disks (Xo X' c') := pre_out (pre_of_ordered h.ord) hc (by rw [h.start]; exact h1)

omit h0 in
theorem out_reg (hm : 0 < μ) (hm1 : μ ≤ 1) (hr : ∀ s, ∀ t ∈ Icc ((B s).firstTime {c'}) 1, (B s).run t ∈ Reg μ) :
    (Zo B c').closed ⊆ Reg μ ∧ ∀ t ∈ Icc 0 (X'.firstTime {c'}), X'.run t ∈ Reg μ := by
  have T := two_of (pre_of_ordered h.ord)
  have hf := h.hf h1
  have hrim : (Zo B c').rim ⊆ Reg μ := fun w hw => by
    obtain ⟨s, h2⟩ := (out_rim T hc hf).1 hw
    rw [← first_run h2.2.1]; exact hr s _ ⟨h2.2.2, (first_mem _ _).2⟩
  have hcl : (Zo B c').closed ⊆ Reg μ := by
    refine union_subset (iUnion₂_subset fun C hC w hw => ?_) hrim
    have hU := h.disk C ((T.disk_out hc hf).1 hC).1
    exact (reg_iff hm).2 ⟨subset_closure (hU hw), dom_ge (disk_open hC) hU hm hm1 (fun x hx => ((reg_iff hm).1 (hrim (front_rim hC hx))).2) w (subset_closure hw)⟩
  refine ⟨hcl, fun t ht => hcl (trace_closed (h.pre hc h1) ?_)⟩
  rw [show (Xo X' c').trace = _ from N15_1.trace_part X' le_rfl (first_mem _ _).1 (first_mem _ _).2]
  exact ⟨t, ht, rfl⟩

/-- What is carried over. -/
structure _root_.IGBlueprint.Lib.N49_5Fin.Carried (u v : ℂ) (μ : ℝ) (Z : BankPair) (X : Curve) (B : BankPair) (X' : Curve) (c' : Sph) : Prop where
  fine : Fine Z X (mv v u c')
  pre : Pre (Zo B c') (Zo B c').disks (Xo X' c')
  bank : ∀ s, (Zo B c' s).map (mv v u) = Zo Z (mv v u c') s
  path : (Xo X' c').map (mv v u) = Xo X (mv v u c')
  disks : (Zo Z (mv v u c')).disks = (fun C => C.image (mv v u)) '' (Zo B c').disks
  closed : (Zo Z (mv v u c')).closed = mv v u '' (Zo B c').closed
  reg : (Zo B c').closed ⊆ Reg μ
  emb : Emb (mv v u) (Zo B c') (Zo B c').disks

theorem carry (hu : u ∈ H) (hv : v ∈ H) (hm : 0 < μ) (hm1 : μ ≤ 1) (hr : ∀ s, ∀ t ∈ Icc ((B s).firstTime {c'}) 1, (B s).run t ∈ Reg μ)
    (hN : Near u v (μ / 8)) (hN' : Near v u (μ / 8)) (hX : X.start = pole) (hX1 : X.finish = pt 0) (hZ : ∀ s, (Z s).Simple)
    (hw : ∀ s, ∃ r, Fol (mv v u) (B s) (Z s) r ((B s).firstTime {c'}) 1 ∧ r 1 = 1)
    (hp : ∃ r, Fol (mv v u) X' X r 0 (X'.firstTime {c'}) ∧ r 0 = 0) : Carried u v μ Z X B X' c' := by
  have hO := pre_of_ordered h.ord
  have T := two_of hO
  have hf := h.hf h1
  have hP := h.pre hc h1
  obtain ⟨hcl, hpt⟩ := h.out_reg hc h1 hm hm1 hr
  have n1 := hN'.mono hv (show μ / 8 ≤ μ by linarith) hm1
  have hcR : c' ∈ Reg μ := hcl (Or.inr ((out_rim T hc hf).2 ⟨.left, hc.1, hc.1, le_rfl⟩))
  have hcont := mv_cont hv n1
  have hinj := mv_inj hv hu n1
  have hdh : ∀ C ∈ (Zo B c').disks, C.U ⊆ half := fun C hC => h.disk C ((T.disk_out hc hf).1 hC).1
  have hE : Emb (mv v u) (Zo B c') (Zo B c').disks := by
    refine ⟨hcont.mono hcl, hinj.mono hcl, fun C hC hpC => N17_2Comp.pole_not_mem_half (hdh C hC hpC), fun C hC z hz => ?_⟩
    obtain ⟨z', hz', e⟩ := hdh C hC hz
    obtain rfl := OnePoint.coe_injective e
    exact mv_diff hv hu n1 (hcl (Or.inl (mem_iUnion₂.2 ⟨C, hC, hz⟩))) hz'
  have hcv : c' ∈ X'.trace := rim_trace hO (Or.inl hc.1)
  set c := mv v u c' with hcd
  -- the walks
  have hbank : ∀ s, (Zo B c' s).map (mv v u) = Zo Z c s ∧ c ∈ (Z s).trace := fun s => by
    obtain ⟨r, hr', hr1⟩ := hw s
    have hlt : (B s).firstTime {c'} < 1 := lt_of_le_of_ne (first_mem _ _).2 fun e => hf s (by
      rw [← first_run (contact_on s hc), e]; rfl)
    have m0 : (B s).firstTime {c'} ∈ Icc ((B s).firstTime {c'}) 1 := ⟨le_rfl, hlt.le⟩
    have h2 := hr'.run _ m0
    rw [first_run (contact_on s hc), ← hcd] at h2
    have h3 : (Z s).firstTime {c} = r ((B s).firstTime {c'}) := by
      rw [← h2]; exact N15_1.firstTime_run (hZ s) (hr'.maps _ m0)
    refine ⟨?_, ⟨_, hr'.maps _ m0, h2⟩⟩
    show ((B s).part _ 1).map _ = (Z s).part _ 1
    rw [h3, hr'.part hlt (hcont.mono (by rintro _ ⟨t, ht, rfl⟩; exact hr s t ht)), hr1]
  -- the path
  have hτ : 0 < X'.firstTime {c'} := lt_of_le_of_ne (first_mem _ _).1 fun e => h1 (by
    rw [← first_run hcv, ← e]; exact h.start)
  have hpath : (Xo X' c').map (mv v u) = Xo X c ∧ c ∈ X.trace := by
    obtain ⟨r, hr', hr0⟩ := hp
    have m1 : X'.firstTime {c'} ∈ Icc 0 (X'.firstTime {c'}) := ⟨hτ.le, le_rfl⟩
    have h2 := hr'.run _ m1
    rw [first_run hcv, ← hcd] at h2
    have h4 : c ∈ X.trace := ⟨_, hr'.maps _ m1, h2⟩
    have h3 : X.firstTime {c} = r (X'.firstTime {c'}) := by
      refine le_antisymm (first_le (hr'.maps _ m1) h2) (not_lt.1 fun hlt => ?_)
      have h5 : X.firstTime {c} ∈ Icc (r 0) (r (X'.firstTime {c'})) := ⟨by rw [hr0]; exact (first_mem _ _).1, hlt.le⟩
      rw [← hr'.image hτ.le] at h5
      obtain ⟨y, hy, e⟩ := h5
      have h6 := hr'.run y hy
      rw [e, first_run h4] at h6
      have h7 := hinj (hpt y hy) hcR h6.symm
      have h8 := first_le (hr'.sub hy) h7
      rw [← e] at hlt
      exact absurd (hr'.mono.lt_iff_lt hy m1 |>.1 hlt) (not_lt.2 h8)
    refine ⟨?_, h4⟩
    show (X'.part 0 _).map _ = X.part 0 _
    rw [h3, hr'.part hτ (hcont.mono (by rintro _ ⟨t, ht, rfl⟩; exact hpt t ht)), hr0]
  have hproj : (Zo B c').projected (mv v u) = Zo Z c := funext fun s => (hbank s).1
  have h2 := pre_map hP hE
  rw [hproj, hpath.1] at h2
  have h3 := closed_map hP hE
  rw [hproj] at h3
  have h4 := disks_eq h2
  have hne : c ≠ pole := fun e => h1 (hinj hcR (pole_reg hm1) (e.trans (mv_pole hv hu n1).symm))
  refine ⟨⟨⟨⟨(hbank .left).2, (hbank .right).2⟩, by rw [hX1]; exact mv_ne h0, by rw [hX]; exact hne, by rw [h4]; exact h2, hpath.2⟩, ?_, ?_, ?_⟩,
    hP, fun s => (hbank s).1, hpath.1, h4, h3, hcl, hE⟩
  · rw [h3]
    exact mv_hole hu hv (band_closed _) hm hm1 hcl hN hN' (out_conn h.ord hc (by rw [h.finish]; exact h0) (by rw [h.start]; exact h1))
  · rw [h3]; rintro _ ⟨x, hx, rfl⟩; exact mv_mem hv hu n1 (hcl hx)
  · rw [h4]; rintro _ ⟨C, hC, rfl⟩ _ ⟨x, hx, rfl⟩
    exact (mv_half hv hu n1 (hcl (Or.inl (mem_iUnion₂.2 ⟨C, hC, hx⟩)))).2 (hdh C hC hx)

end Bd

end IGBlueprint.Lib.N49_5Fin
