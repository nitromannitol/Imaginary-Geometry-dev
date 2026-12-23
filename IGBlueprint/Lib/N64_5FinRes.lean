import IGBlueprint.Lib.N64_5FinSub

/-!
# Node 64.5: the plane theorem

`Setup.result`: the joined pair is a band; its closed band is the union of the changed one and the old one; these two meet in the image of the ray from the foot;
the image of the band in the half-plane is in the changed one.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N64_5Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (mem0 mem1 run_mem disk_closed)
open IGBlueprint.Lib.N57_2Fin (rim_of of_rim band_closed south_out)

local notation "I" => unitInterval

namespace Setup

variable {σ : Side} {A W P J : BankPair} {R : Curve} {F : SphereMap} {U : Region} {τ r₀ r₁ w₀ : ℝ} (h : Setup σ A W P J R F U τ r₀ r₁ w₀)
include h

theorem clU : closure U = F '' closure half := (N38_1Fin.frontier_strip h.chart).2.1
theorem clU' : closure U ⊆ closure half := closure_mono h.hU

/-- A point of the ray in the old band. -/
theorem ray_pt {t : ℝ} (ht : t ∈ I) (hW : F (R.run t) ∈ W.closed) : t ∈ Icc r₁ 1 := by
  have h1 : F (R.run t) ∈ W.closed ∩ F '' closure half := ⟨hW, _, h.Rh (run_mem _ ht), rfl⟩
  rw [h.lap] at h1
  obtain ⟨_, ⟨r, hr, rfl⟩, e⟩ := h1
  have hrI : r ∈ I := ⟨h.hr₁.1.le.trans hr.1, hr.2⟩
  have := h.rs hrI ht (h.Fi (h.Rh (run_mem _ hrI)) (h.Rh (run_mem _ ht)) e)
  rwa [← this]

/-- A point of the closed half-plane whose image is in the old band is on the ray. -/
theorem in_ray {x : Sph} (hx : x ∈ closure half) (hW : F x ∈ W.closed) : ∃ r ∈ Icc r₁ 1, R.run r = x := by
  have h1 : F x ∈ W.closed ∩ F '' closure half := ⟨hW, _, hx, rfl⟩
  rw [h.lap] at h1
  obtain ⟨_, ⟨r, hr, rfl⟩, e⟩ := h1
  exact ⟨r, hr, h.Fi (h.Rh (run_mem _ ⟨h.hr₁.1.le.trans hr.1, hr.2⟩)) hx e⟩

theorem result : Weak J ∧ J.closed = P.closed ∪ W.closed ∧ IsPreconnected J.closedᶜ ∧ J.closed ⊆ closure half ∧
    P.closed ∩ W.closed = F '' (R.run '' Icc r₀ 1) ∧ F '' A.closed ⊆ P.closed := by
  obtain ⟨C, m, χ₁, χ₂, hd, hm, hC, tC⟩ := h.exists_dome
  obtain ⟨l', o, D, hcut, hlm, hAC, hCh, hCc⟩ := hd.main
  have hmI : m ∈ I := ⟨hm.1.le, hm.2.le⟩
  have hCs : ∀ s, (C s).trace ⊆ closure half := fun s x hx => hCh (Or.inr (rim_of hx))
  have subP : ∀ s, F '' (C s).trace ⊆ (P s).trace := both σ (by rw [tC, h.tP, image_union]) (by rw [h.tP', hd.eqO])
  have hT : ∀ s, ∃ χ, Trk F (C s) 0 1 (P s) 0 1 χ := fun s => by
    have e1 : (C s).run '' Icc 0 1 = (C s).trace := rfl
    exact Trk.of_sub (hC s).1 (h.sP s).1 mem0 mem1 zero_lt_one mem0 mem1 zero_lt_one (h.Fc.mono (hCs s)) (h.Fi.mono (hCs s)) (subP s)
      (by rw [show (C s).run 0 = pt 0 from (hC s).2.1]; exact (h.sP s).2.1.symm) (by rw [show (C s).run 1 = pole from (hC s).2.2]; exact (h.sP s).2.2.symm)
  choose χ T using hT
  have southU : north (-1) ∉ closure U := fun h1 => south_out (h.clU' h1)
  obtain ⟨hlid, hPc, -⟩ := push_cut hcut h.chart southU (fun h1 => pole_not_half (h.hU h1)) hCh hCc (fun s => (hC s).2.1) (fun s => (hC s).2.2) T
  have hPh : P.closed ⊆ closure half := by
    rw [hPc]; exact (image_mono hCh).trans (h.clU ▸ h.clU')
  have hmC : (C σ).run m = R.run r₀ := by rw [← hd.t1.right, hd.runA hd.t1.mR, h.hq]
  have hCray : (C σ).run '' Icc m 1 = R.run '' Icc r₀ 1 := by have := hd.t2.imageC; rwa [image_id] at this
  have hPray : (P σ).run '' Icc (χ σ m) 1 = F '' (R.run '' Icc r₀ 1) := by
    have := ((T σ).sub hmI mem1 hm.2).imageC
    rwa [(T σ).right, hCray] at this
  -- the common points of the two bands
  have hinter : P.closed ∩ W.closed = F '' (R.run '' Icc r₀ 1) := by
    apply Subset.antisymm
    · rintro x ⟨h1, h2⟩
      rw [hPc] at h1
      obtain ⟨y, hy, rfl⟩ := h1
      obtain ⟨r, hr, rfl⟩ := h.in_ray (hCh hy) h2
      have hrI : r ∈ I := ⟨h.hr₁.1.le.trans hr.1, hr.2⟩
      have hyf := h.Rf (run_mem R hrI)
      have hyr : R.run r ∈ C.rim := hy.resolve_left fun h3 => by
        obtain ⟨B, hB, hyB⟩ := mem_iUnion₂.1 h3
        rw [N1_1.isOpen_half.frontier_eq] at hyf
        exact hyf.2 (hcut.half B hB hyB)
      refine ⟨_, ⟨r, ⟨?_, hr.2⟩, rfl⟩, rfl⟩
      rcases (rim_iff σ _).1 hyr with h3 | ⟨t, ht, e⟩
      · rw [tC] at h3
        rcases h3 with ⟨t, ht, e⟩ | ⟨r', hr', e⟩
        · rcases ht.1.eq_or_lt with h4 | h4
          · rw [← h4] at e
            have h5 := h.rs hrI mem0 (e.symm.trans ((h.st σ).trans h.rz.symm))
            linarith [hr.1, h.hr₁.1]
          rcases ht.2.eq_or_lt with h5 | h5
          · rw [h5, h.hq] at e; exact (h.rs h.r₀I hrI e).le
          · exact absurd (e ▸ run_mem R hrI) (h.freeA t ⟨h4, h5⟩)
        · rw [← h.rs ⟨h.hr₀.1.le.trans hr'.1, hr'.2⟩ hrI e]; exact hr'.1
      · rw [hd.runO] at e
        rcases ht.1.eq_or_lt with h4 | h4
        · rw [← h4] at e
          have h5 := h.rs hrI mem0 (e.symm.trans ((h.st _).trans h.rz.symm))
          linarith [hr.1, h.hr₁.1]
        rcases ht.2.eq_or_lt with h4 | h4
        · rw [h4] at e
          have h5 := h.rs hrI mem1 (e.symm.trans ((h.fi _).trans h.rp.symm))
          rw [h5]; exact h.hr₀.2.le
        · exact absurd (e ▸ run_mem R hrI) (h.freeO t ⟨by assumption, h4⟩)
    · rw [subset_inter_iff]
      constructor
      · rw [← hPray]
        rintro _ ⟨t, ht, rfl⟩
        exact Or.inr (rim_of (run_mem _ ⟨((T σ).mem hmI).1.trans ht.1, ht.2⟩))
      · rw [← h.piece]
        rintro _ ⟨t, ht, rfl⟩
        exact Or.inr (rim_of (run_mem _ ⟨ht.1, ht.2.trans h.hw₀.2.le⟩))
  -- the pieces of the joined walks
  have hsJ : ∀ s, (J s).Simple := fun s => (h.sJ s).1
  have χm0 : 0 < χ σ m := by have := (T σ).mono mem0 hmI hm.1; rwa [(T σ).left] at this
  have χm1 : χ σ m < 1 := by have := (T σ).mono hmI mem1 hm.2; rwa [(T σ).right] at this
  have hPm : (P σ).run (χ σ m) = F (R.run r₀) := by rw [(T σ).run _ hmI, hmC]
  have hWf : ∀ s, (W s).run 1 = pole := fun s => (h.wW.finish s).trans h.finW
  have hWs : ∀ s, (W s).run 0 = F pole := fun s => (h.wW.start s).trans h.staW
  -- the times of the two joints
  obtain ⟨a, ha, ea⟩ : F (R.run r₀) ∈ (J σ).trace := by rw [h.tJ]; exact Or.inr ⟨w₀, ⟨le_rfl, h.hw₀.2.le⟩, h.seam⟩
  obtain ⟨b, hb, eb⟩ : F pole ∈ (J σ.opp).trace := by rw [h.tJ']; exact Or.inr (hWs σ.opp ▸ run_mem _ mem0)
  have J0 : ∀ s, (J s).run 0 = F (pt 0) := fun s => (h.sJ s).2.1
  have J1 : ∀ s, (J s).run 1 = pole := fun s => (h.sJ s).2.2
  have P0 : ∀ s, (P s).run 0 = F (pt 0) := fun s => (h.sP s).2.1
  have P1 : ∀ s, (P s).run 1 = F pole := fun s => (h.sP s).2.2
  have a0 : 0 < a := ha.1.lt_of_ne fun e => by
    rw [← e, J0, ← P0 σ, ← hPm] at ea
    exact χm0.ne ((h.sP σ).1 mem0 ((T σ).mem hmI) ea)
  have a1 : a < 1 := ha.2.lt_of_ne fun e => by
    rw [e, J1, ← hWf σ, ← h.seam] at ea
    exact h.hw₀.2.ne' (h.wW.simple σ mem1 h.w₀I ea)
  have b0 : 0 < b := hb.1.lt_of_ne fun e => by
    rw [← e, J0, ← P0 σ, ← P1 σ] at eb
    exact zero_ne_one ((h.sP σ).1 mem0 mem1 eb)
  have b1 : b < 1 := hb.2.lt_of_ne fun e => by
    rw [e, J1] at eb
    exact one_ne_zero (h.wW.simple σ mem1 mem0 ((hWf σ).trans (eb.trans (hWs σ).symm)))
  have hPA : (P σ).run '' Icc 0 (χ σ m) = F '' ((A σ).run '' Icc 0 τ) := by
    have h1 := ((T σ).sub mem0 hmI hm.1).imageC
    have h2 := hd.t1.imageC
    rw [image_id] at h2
    rwa [(T σ).left, h2] at h1
  obtain ⟨φ₁, S₁⟩ := Trk.of_sub (F := id) (h.sP σ).1 (hsJ σ) mem0 ((T σ).mem hmI) χm0 mem0 ha a0 continuousOn_id (injOn_id _)
    (by rw [image_id, hPA, h.tJ]; exact subset_union_left) ((P0 σ).trans (J0 σ).symm) (hPm.trans ea.symm)
  obtain ⟨φ₂, S₂⟩ := Trk.of_sub (F := id) (h.wW.simple σ) (hsJ σ) h.w₀I mem1 h.hw₀.2 ha mem1 a1 continuousOn_id (injOn_id _)
    (by rw [image_id, h.tJ]; exact subset_union_right) (h.seam.trans ea.symm) ((hWf σ).trans (J1 σ).symm)
  obtain ⟨φ₃, S₃⟩ := Trk.of_sub (F := id) (h.sP σ.opp).1 (hsJ σ.opp) mem0 mem1 zero_lt_one mem0 hb b0 continuousOn_id (injOn_id _)
    (by rw [image_id, h.tJ', ← h.tP']; exact subset_union_left) ((P0 _).trans (J0 _).symm) ((P1 _).trans eb.symm)
  obtain ⟨φ₄, S₄⟩ := Trk.of_sub (F := id) (h.wW.simple σ.opp) (hsJ σ.opp) mem0 mem1 zero_lt_one hb mem1 b1 continuousOn_id (injOn_id _)
    (by rw [image_id, h.tJ']; exact subset_union_right) ((hWs _).trans eb.symm) ((hWf _).trans (J1 _).symm)
  have hT₁ : ∀ s, ∃ φ, Trk id (P s) 0 (pick σ (χ σ m) 1 s) (J s) 0 (pick σ a b s) φ :=
    both σ ⟨φ₁, by rw [pick_self, pick_self]; exact S₁⟩ ⟨φ₃, by rw [pick_opp, pick_opp]; exact S₃⟩
  have hT₂ : ∀ s, ∃ φ, Trk id (W s) (pick σ w₀ 0 s) 1 (J s) (pick σ a b s) 1 φ :=
    both σ ⟨φ₂, by rw [pick_self, pick_self]; exact S₂⟩ ⟨φ₄, by rw [pick_opp, pick_opp]; exact S₄⟩
  choose Φ₁ T₁ using hT₁
  choose Φ₂ T₂ using hT₂
  have hglu : Glu σ P W J (χ σ l') (χ σ.opp o) (D.image F) (pick σ (χ σ m) 1) (pick σ w₀ 0) (pick σ a b) Φ₁ Φ₂ := by
    refine ⟨hlid, h.wW, h.cW, hPh, h.subW, hWf σ, pick_opp _ _ _, pick_opp _ _ _, ?_, ?_, ?_, ?_, ?_, fun t ht h1 => ?_, hsJ, T₁, T₂⟩
    · rw [pick_self]; exact (T σ).mono ⟨hcut.hl.1, hcut.hl.2.le⟩ hmI hlm
    · rw [pick_self]; exact χm1
    · rw [pick_self]; exact h.hw₀.1
    · rw [pick_self, hPray, hinter]
    · rw [pick_self, h.piece, hinter]
    · obtain ⟨t', ht', rfl⟩ := (T σ.opp).surj ⟨ht.1, ht.2.le⟩
      have ht1 : t' < 1 := ((T σ.opp).lt_iff ht' mem1).1 (by rw [(T σ.opp).right]; exact ht.2)
      rw [(T σ.opp).run _ ht', hd.runO] at h1
      obtain ⟨r, hr, e⟩ := h.in_ray (h.Ah _ (run_mem _ ht')) h1
      have hrI : r ∈ I := ⟨h.hr₁.1.le.trans hr.1, hr.2⟩
      rcases ht'.1.eq_or_lt with h4 | h4
      · rw [← h4] at e
        have h5 := h.rs hrI mem0 (e.trans ((h.st _).trans h.rz.symm))
        linarith [hr.1, h.hr₁.1]
      · exact h.freeO t' ⟨h4, ht1⟩ (e ▸ run_mem R hrI)
  obtain ⟨g1, g2, g3⟩ := hglu.main
  exact ⟨g1, g2, g3, g2 ▸ union_subset hPh h.subW, hinter, by rw [hPc]; exact image_mono hAC⟩

end Setup

end IGBlueprint.Lib.N64_5Fin
