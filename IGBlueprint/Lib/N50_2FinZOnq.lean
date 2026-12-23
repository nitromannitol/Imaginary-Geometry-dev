import IGBlueprint.Lib.N50_2FinZTld
import IGBlueprint.Lib.N50_2FinSnd
import IGBlueprint.Lib.N50_2FinOcp

/-!
# Node 50.2, step `LastStep`: the two bands of a host with a band inside the common disk

`Onq`, `Bnq`: the structures `One`, `Bnp` without the explicit form of the first band. `bnq_det`, `bnq_of`: the proofs of `bnp_det'` and `bnd_of`
use only this. So any pair of banks of the closing chord can be taken inside the common disk.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N50_2Fin.LastZ

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N57_1Fin (Cut)
open IGBlueprint.Lib.N57_2Fin (Rest exists_rest liftC liftF trace_eq)
open IGBlueprint.Lib.N49_1Fin (RT)
open IGBlueprint.Lib.N62_7Fin (up up_half up_ne)
open IGBlueprint.Lib.N48_4Fin (exch_closure stp stp_sig i0 i1)
open IGBlueprint.Lib.N29_5Fin (lineArc)

local notation "I" => unitInterval

variable {d : Host} {F : SphereMap} {C : Chamber} {Λ : ℂ → ℂ} {j : ℤ}

/-- **A band inside the common disk.** -/
structure Onq (d : Host) (F : SphereMap) (C : Chamber) (Z : BankPair) (G : Set Chamber) : Prop where
  pre : N47_2Fin.Pre Z G ((closing d).map F)
  sub : Z.closed ⊆ closure C.U
  ins : ∀ T ∈ G, T.U ⊆ C.U

/-- **The two bands of a host**, the first one not explicit. -/
structure Bnq (d : Host) (F : SphereMap) (C : Chamber) (Z : BankPair) : Prop where
  jn : ∃ Z₁ Z₂ G₁ G₂ X₁ X₂ τ₁ τ₂ σ, Jn Z Z₁ Z₂ G₁ G₂ (pth d) X₁ X₂ (C.last (pth d)) τ₁ τ₂ σ ∧ Onq d F C Z₁ G₁ ∧ Z₂.closed ⊆ closure half ∧
    (∀ B ∈ G₂, B.U ⊆ half ∧ Disjoint B.U C.U ∧ Cell d B) ∧ (∀ B ∈ G₂, B.leave ≠ pt 0) ∧
    InjOn (d.inC ∘ coverIn d.q) (⋃ B ∈ G₁ ∪ G₂, B.U) ∧
    (∀ N : ℝ, ∃ O, IsOpen O ∧ pt 0 ∈ O ∧ ∀ x ∈ Z₂.closed, x ∈ O → x ≠ pt 0 → N < (N59_2Fin.wc x).im) ∧
    ∃ Φ, Lft d C Φ ∧ ∀ s, (Z₂ s).trace = Φ '' wallTo d s
  at_ : (pth d).run (C.last (pth d)) = C.leave
  start : (pth d).run 0 = pole
  finish : (pth d).run 1 = pt 0

/-- **The two bands**, for one host with a clock. -/
theorem bnq_det {α : ℝ → ℝ} {Γ : ℝ → ℂ} {T : Set Lens} {θ : Lens → I → ℝ} {Q : Lens → ℝ → ℝ} {Q₀ : ℝ → ℝ} {θ₀ : I → ℝ} {s₁ : I} {T₀ : ℝ≥0}
    {Z₁ : BankPair} {G₁ : Set Chamber} (hc : d.clean) (S : Site d) (R₀ : resolved d) (hF : Fra d F C) (Kc : Chd d F C)
    (Rr : Rgd d.q (RT d.K d.q d.g)) (R : Rzc d α Γ) (B : Blo d Q₀ θ₀) (Cg : Cfg d Q₀ θ₀ s₁) (W : Swi d Q₀ T₀) (L : Lns d T θ Q)
    (eθ : θ d.V = θ₀) (eQ : Q d.V = Q₀) (O : Onq d F C Z₁ G₁) : ∃ Z, Bnq d F C Z := by
  obtain ⟨E, E', D, U⟩ := R.rcu
  obtain ⟨φ, hφ, hQ⟩ := U.pre L.lnu
  obtain ⟨n, hn⟩ := hφ.exists_run
  have hn : N48_4Fin.Run (wA d) (wP d) T (chdL d) φ (dk Γ n) := hn
  obtain ⟨Z', u, w, P, H⟩ := exists_wls hn
  have hV := L.mem
  have h0 : ∀ l ∈ T, φ l 0 = α (θ l 0) := fun l hl => by
    have hp := (L.lnu.cho l hl).prj
    have hq : Q l 0 = 0 := by
      obtain ⟨t, ht, e⟩ := hp.img.superset (show (0:ℝ) ∈ I from i0)
      exact le_antisymm ((hp.mono i0 ht ht.1).trans e.le) (hp.mapsQ i0).1
    have := hQ l hl 0 i0
    rw [hq] at this; exact this
  set s₀ := α (d.c.through d.z) with hs₀
  obtain ⟨Λ, h⟩ := exists_lam (Mh_cont hc S) (Mh_inj hc S) (Mh_diff hc S) (Mh_zero hc S)
  obtain ⟨j, hj⟩ := late_deck (S := dk Γ n) (s₀ := s₀) Rr.gen h hn.cS fun t => tail_exp' hc S R Rr t
  obtain ⟨χ, hP, χ₀, X, hX, hχ⟩ := late_pm Rr.whole Rr.gen d.q Rr.start h hj
  obtain ⟨g1, g2, g3⟩ := end_det' (n := n) hc S R₀ hF Rr R B Cg W (hn.mono d.V hV) (hn.cont d.V hV) (L.lnu.chd _ hV).sub
    (fun v hv => congrArg Complex.exp (hn.path d.V hV v hv)) (fun r hr => by rw [← eQ, hQ d.V hV r hr, eθ]) X
  have ep : pth d = liftC (RT d.K d.q d.g) := trace_eq Rr.whole Rr.gen _ Rr.start
  rw [← ep] at hP
  have ht₁ : 0 ≤ φ d.V 1 - s₀ := sub_nonneg.2 g1.le
  have e1 : s₀ + ((⟨φ d.V 1 - s₀, ht₁⟩ : ℝ≥0) : ℝ) = φ d.V 1 := by show s₀ + (φ d.V 1 - s₀) = _; ring
  set ρ₁ := Real.sigmoid (φ d.V 1) with hρ₁
  have hρ : ρ₁ ∈ Icc (Real.sigmoid s₀) 1 := ⟨Real.sigmoid_monotone g1.le, (Real.sigmoid_lt_one _).le⟩
  have hχ1 : χ ρ₁ = C.last (pth d) := by
    rw [g3, hρ₁]
    exact (congrArg (fun y => χ (Real.sigmoid y)) e1).symm.trans (hχ _)
  have hleave : gs (lamMap h j) (dk Γ n) ρ₁ = C.leave := by
    rw [← g2, ← hP.run ρ₁ hρ, hχ1, g3, ep]
    exact X.run _ ⟨div_nonneg ht₁ (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩
  have hat : (pth d).run (C.last (pth d)) = C.leave := by rw [← hχ1, hP.run ρ₁ hρ, hleave]
  -- the map of the late band
  have hin : ∀ l ∈ lateT T φ d.V, ∀ w ∈ points l.dom, Complex.exp w ∈ Mh d '' ball 0 1 := fun l hl w hw =>
    late_in' hc S R Rr L Cg hn h0 hl.1 (g1.trans_le hl.2) hw
  have hO := late_over' hc S R Rr H hV g1 hin
  have M : Pct (lamMap h j) H d.V := pct_of h (Mh_zero hc S) H hV j hO hin
  have hen : d.V.entry = pt (stp (dk Γ n) ρ₁) := (hn.stp_entry hV).symm
  have hpole : lamMap h j (qV' d pole) = F pole := by
    obtain ⟨f, ψ, f1, f2, f3, f4, f5, f6, P1, P2⟩ := fut_run W.good W.pos
    obtain ⟨φ', Y, eY⟩ := W.clk
    have h1 : toV d pole = pole := by
      rw [W.chart N1_1.pole_mem_closure_half, ← f4, ← P2 1 i1, P1.right zero_le_one, ← Y.run 1 i1]
      have h2 : φ' 1 = 1 := by
        obtain ⟨y, hy, e⟩ := Y.surj i1
        exact le_antisymm (Y.maps i1).2 (e.ge.trans (Y.mono hy i1 hy.2))
      rw [h2, f4]; exact (L.lnu.chd _ hV).fn
    have h2 : qV' d pole = d.V.entry := by unfold qV'; rw [h1, N33_1Fin.exchange_pole]; rfl
    rw [h2, hen, hF.strip.1.2.2]; exact hleave
  have meet : ∀ {p}, p ∈ H.lateK d.V → lamMap h j p ∈ closure C.U → p = d.V.entry := fun hp hq => late_meet H hV hc S R₀ hF h hpole hO hp hq
  -- the path
  have r0 : (pth d).run 0 = pole := by rw [ep]; exact (N57_2Fin.lift_ok Rr.whole Rr.gen d.q Rr.start).2.2.2.1
  have r1 : (pth d).run 1 = pt 0 := by rw [ep]; exact (N57_2Fin.lift_ok Rr.whole Rr.gen d.q Rr.start).2.1
  have hmov : ∃ t ∈ I, (pth d).run t ≠ (pth d).run 0 := ⟨1, i1, by rw [r0, r1]; exact OnePoint.coe_ne_infty _⟩
  set a := C.last (pth d) with ha
  have haI : a ∈ I := ⟨Kc.pos.le, Kc.last.le⟩
  obtain ⟨τ₁, Q1⟩ := exists_rest hmov i0 haI Kc.pos
  obtain ⟨τ₂, Q2⟩ := exists_rest hmov haI i1 Kc.last
  have ep1 : (closing d).map F = (pth d).part 0 a := by
    rw [← Kc.piece]
    show (pth d).part ((pth d).firstTime {C.enter}) ((pth d).firstTime {C.leave}) = _
    rw [show (pth d).firstTime {C.enter} = 0 from Kc.first]; rfl
  have hP2 : Pm ((pth d).part a 1) (gs (lamMap h j) (dk Γ n)) ρ₁ 1 (τ₂ ∘ χ) := hP.part hρ.1 (Real.sigmoid_lt_one _) (by rw [hχ1]; exact Q2)
  obtain ⟨Z₂, ψ, N⟩ := exists_bbd M hP2
  have hclF : closure C.U = F '' closure half := (N38_1Fin.frontier_strip hF.strip).2.1
  have htr1 : ((pth d).part 0 a).trace ⊆ closure C.U := by
    rw [← ep1, hclF]
    exact N17_2Comp.trace_map_subset isClosed_closure.isCompact (clo_ends W).2.2 hF.strip.1.1.2 (mapsTo_image _ _) (hclF ▸ isClosed_closure)
  have hone : ∀ t ∈ Icc a 1, (pth d).run t ∈ closure C.U → t = a := fun t ht hq => by
    obtain ⟨r, hr, rfl⟩ := hP.surj ⟨haI.1.trans ht.1, ht.2⟩
    have hr' : r ∈ Icc ρ₁ 1 := ⟨(hP.mono.le_iff_le hρ hr).1 (by rw [hχ1]; exact ht.1), hr.2⟩
    rw [hP.run r hr] at hq
    have h2 := meet (H.late_path hV hr') hq
    have h3 : r = ρ₁ := M.once (s := .left) ⟨le_rfl, hρ.2⟩ hr' ((H.wal .left).uZ _ hV)
      (OnePoint.coe_injective (hen.symm.trans ((H.wal .left).en _ hV))) (by show lamMap h j _ = lamMap h j _; rw [h2, hen])
    rw [h3, hχ1]
  have hcut : Cut (pth d).run a := ⟨⟨Kc.pos, Kc.last⟩, fun t ht v hv e => by
    have h1 : (pth d).run t ∈ closure C.U := htr1 (by rw [Q1.trace]; exact ⟨t, ht, rfl⟩)
    have h2 := hone v hv (e ▸ h1)
    refine ⟨le_antisymm ht.2 ?_, h2⟩
    rw [h2, hat] at e
    exact N16_1Fin.firstTime_le ⟨ht.1, ht.2.trans haI.2⟩ e⟩
  have hm : Z₁.closed ∩ Z₂.closed ⊆ {(pth d).run a} := by
    rintro y ⟨h1, h2⟩
    rw [N.closed] at h2
    obtain ⟨p, hp, rfl⟩ := h2
    have h3 := meet hp (O.sub h1)
    rw [h3, hen, hat]; exact hleave
  have hpre : N47_2Fin.Pre Z₁ G₁ ((pth d).part 0 a) := ep1 ▸ O.pre
  obtain ⟨Zz, σ, J⟩ := exists_jn hpre N.pre Q1 Q2 hcut hm
  refine ⟨Zz, ⟨_, _, _, _, _, _, _, _, _, J, O, ?_, ?_, ?_, ?_, ?_, ?_⟩, hat, r0, r1⟩
  · rw [N.closed]; exact lam_clos hc S h j hO
  · rintro _ ⟨l, hl, rfl⟩
    have hsub : ∀ {p}, p ∈ l.room → lamMap h j p ∈ half := fun {p} hp => by
      obtain ⟨v, hv, rfl⟩ := hp
      rw [N29_5Fin.packed_eq]; exact lam_half hc S h j (hin l hl v hv)
    refine ⟨by rintro _ ⟨p, hp, rfl⟩; exact hsub hp, disjoint_left.2 ?_, ?_⟩
    · rintro _ ⟨p, hp, rfl⟩ h2
      have h3 := meet (H.late_cl hV hl.1 hl.2 (subset_closure hp)) (subset_closure h2)
      refine H.room_off' hl.1 hp ?_
      rw [h3, (H.wal .left).en _ hV]
      exact ((H.wal .left).kon _ (H.uI hV _)).2 ((H.wal .left).uZ _ hV)
    · refine late_cell hc S L h M hO hl ?_
      rw [← N.cell_piece hl]
      exact (J.two.piece ⟨l, hl, rfl⟩).symm
  · rintro _ ⟨l, hl, rfl⟩ e
    have h1 : l.entry ∈ closure l.room := by
      exact (L.fact l hl.1).walls.1.1.2.2.2.1.mapsTo (StrongMarkov.pt_mem_closure_half' le_rfl)
    rcases hO _ (H.late_cl hV hl.1 hl.2 h1) with h2 | ⟨w, h2, -⟩
    · obtain ⟨h3, -⟩ := N48_4Fin.lens_point (L.fact l hl.1).walls.1.1 (L.lnu.cpt l hl.1)
        (StrongMarkov.pt_mem_closure_half' le_rfl : pt 0 ∈ closure half)
      exact pk_ne _ (h3.trans h2)
    · have h4 : lamMap h j l.entry = pt 0 := e
      rw [h2, lamMap_pk] at h4; exact up_ne _ h4
  · have hD : ∀ x ∈ C.U, ∃ w ∈ points d.V.dom, (d.inC ∘ coverIn d.q) x = pt (Complex.exp w + d.u) := fun x hx => by
      obtain ⟨y, hy, e⟩ := (hF.bij.mapsTo hx).2
      rw [N34_5FinPrj.points_window] at hy
      obtain ⟨_, ⟨w, hw, rfl⟩, rfl⟩ := hy
      exact ⟨w, hw, e.symm⟩
    have hdj : ∀ l ∈ T, ∀ l' ∈ T, l ≠ l' → ∀ w ∈ points l.dom, ∀ w' ∈ points l'.dom, Complex.exp w ≠ Complex.exp w' :=
      fun l hl l' hl' hne w hw w' hw' e => disjoint_left.1 (U.disj L.lnu.inc L.lnu.one hl hl' hne) ⟨w, hw, rfl⟩ ⟨w', hw', e.symm⟩
    have hne : ∀ l ∈ lateT T φ d.V, d.V ≠ l := fun l hl e => by
      have h1 := hl.2; rw [← e] at h1
      exact absurd h1 (not_le.2 (hn.mono d.V hV i0 i1 one_pos))
    have hw : ∀ l ∈ lateT T φ d.V, ∀ x ∈ (cham (lamMap h j) l).U, ∃ w ∈ points l.dom, (d.inC ∘ coverIn d.q) x = pt (Complex.exp w + d.u) :=
      fun l hl x hx => lens_win hc S h j (hin l hl) hx
    have can : ∀ {a b : ℂ}, pt (a + d.u) = pt (b + d.u) → a = b := fun e => add_right_cancel (OnePoint.coe_injective e)
    intro x hx y hy e
    obtain ⟨B, hB, hx⟩ := mem_iUnion₂.1 hx
    obtain ⟨B', hB', hy⟩ := mem_iUnion₂.1 hy
    rcases hB with hB | ⟨l, hl, rfl⟩ <;> rcases hB' with hB' | ⟨l', hl', rfl⟩
    · exact hF.bij.injOn (O.ins _ hB hx) (O.ins _ hB' hy) e
    · obtain ⟨w, h1, h2⟩ := hD x (O.ins _ hB hx)
      obtain ⟨w', h3, h4⟩ := hw l' hl' y hy
      exact absurd (can (h2.symm.trans (e.trans h4))) (hdj _ hV _ hl'.1 (hne l' hl') w h1 w' h3)
    · obtain ⟨w, h1, h2⟩ := hD y (O.ins _ hB' hy)
      obtain ⟨w', h3, h4⟩ := hw l hl x hx
      exact absurd (can (h2.symm.trans (e.symm.trans h4))) (hdj _ hV _ hl.1 (hne l hl) w h1 w' h3)
    · obtain ⟨w, h1, h2⟩ := hw l hl x hx
      obtain ⟨w', h3, h4⟩ := hw l' hl' y hy
      by_cases hll : l = l'
      · subst hll
        obtain ⟨l₁, _, _, _, _, f, _, _, hb, _⟩ := late_cell hc S L h M hO hl (by
          rw [← N.cell_piece hl]; exact (J.two.piece ⟨l, hl, rfl⟩).symm)
        exact hb.injOn hx hy e
      · exact absurd (can (h2.symm.trans (e.trans h4))) (hdj _ hl.1 _ hl'.1 hll w h1 w' h3)
  · intro N'
    rw [N.closed]
    exact lam_deep hc S h j hO (lateK_cpt H hV) M.cont N'
  · refine ⟨lamMap h j, lft_of hc S h j H M hO (lam_clos hc S h j hO) (by rw [hen]; exact hleave), fun s => ?_⟩
    rw [(N.bank s).trace, wallTo_eq H hV, image_image]; rfl

section Banks

open IGBlueprint.Lib.N47_2Fin
open IGBlueprint.Lib.N57_2Fin (Is lift_ok lift_unique fmem)

/-- **The two bands are the banks of the lifted path.** -/
theorem bnq_of {d : Host} {F : SphereMap} {C : Chamber} {Z : BankPair} (hF : Fra d F C) (Rr : Rgd d.q (RT d.K d.q d.g)) (B : Bnq d F C Z) :
    Bnd d C Z := by
  obtain ⟨⟨Z₁, Z₂, G₁, G₂, X₁, X₂, τ₁, τ₂, σ, J, O, h2, hc, hl2, hin, hdp, -⟩, hat, r0, r1⟩ := B
  have hdis : Z.disks = G₁ ∪ G₂ := disks_eq J.pre
  have ep : pth d = liftC (RT d.K d.q d.g) := trace_eq Rr.whole Rr.gen _ Rr.start
  obtain ⟨k1, k2, k3, _k4, _k5⟩ := lift_ok Rr.whole Rr.gen d.q Rr.start
  rw [← ep] at k1 k2 k3
  have is : Is Z (pth d) := is_of J.pre (by rw [J.closed]; exact union_subset (O.sub.trans (closure_mono hF.sub)) h2) (by
    rintro T (hT | hT)
    · exact (O.ins T hT).trans hF.sub
    · exact (hc T hT).1)
  have h0 : pt 0 ∉ Z₁.closed := fun h => by
    have h3 : pt 0 ∈ X₂.trace := by
      rw [J.two.path.rest.trace]; exact ⟨1, ⟨J.cut.1.2.le, le_rfl⟩, r1⟩
    have h4 := J.only h (N47_2Fin.trace_closed J.two.pre h3)
    have h5 : C.last (pth d) ∈ (pth d).times (pt 0) := ⟨⟨J.cut.1.1.le, J.cut.1.2.le⟩, h4.symm⟩
    rw [k3] at h5
    exact J.cut.1.2.ne h5
  have hdeep : Deep Z.closed := fun N => by
    obtain ⟨V, hV, hV0, h⟩ := hdp N
    refine ⟨V ∩ Z₁.closedᶜ, hV.inter (N57_2Fin.band_closed Z₁).isOpen_compl, ⟨hV0, h0⟩, fun x hx hxV hx0 => ?_⟩
    rw [J.closed] at hx
    exact h x (hx.resolve_left hxV.2) hxV.1 hx0
  have hinj : InjOn (coverDisk d.q) Z.occupied := fun x hx y hy e => by
    unfold BankPair.occupied at hx hy
    rw [hdis] at hx hy
    exact hin hx hy (congrArg (fun p => d.inC (diskToHalf d.q p)) e)
  have hlv : ∀ T ∈ Z.disks, T.leave ≠ pt 0 := fun T hT e => by
    rw [hdis] at hT
    rcases hT with hT | hT
    · have h3 := (J.one.last hT).2.2
      have h4 : T.leave ∈ (pth d).trace := (J.pre.tiled.1 T (.inl hT)).2.2.1
      have h5 : T.last (pth d) ∈ (pth d).times (pt 0) := ⟨fmem _ _, (first_run h4).trans e⟩
      rw [k3] at h5
      have h6 : T.last (pth d) = 1 := h5
      linarith [J.cut.1.2]
    · exact hl2 T hT e
  refine ⟨⟨k1, k2, k3, fun Y hY => ?_, occ_band is k2 hinj hdeep hlv⟩, ?_, fun T hT => ?_⟩
  · show pth d = Y
    rw [ep]; exact (lift_unique Rr.whole Rr.gen d.q Rr.start hY).symm
  · rw [← hat]; exact J.one.csub J.con1
  · rw [hdis] at hT
    rcases hT with hT | hT
    · exact .inl ⟨O.ins T hT, (J.one.last hT).2.2⟩
    · exact .inr ⟨(hc T hT).2.1, (J.two.first hT).2.1, (hc T hT).2.2⟩

end Banks

end IGBlueprint.Lib.N50_2Fin.LastZ
