import IGBlueprint.Lib.N64_5FinGlu

/-!
# Node 64.5: the plane theorem

`Glu.main`: the walks of `J` form a band, its closed band is the union of the two closed bands, and the complement is connected.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N64_5Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (mem0 mem1 run_mem prec_iff edge_free edge_times edge_unique contact_of contact_on disk_closed across_open across_sub open_sub)
open IGBlueprint.Lib.N57_2Fin (disk_open disk_conn rim_of of_rim band_closed south_out)

local notation "I" => unitInterval

namespace Glu

variable {σ : Side} {P W J : BankPair} {l' o : ℝ} {D : Chamber} {M N a : Side → ℝ} {χ ψ : Side → ℝ → ℝ} (h : Glu σ P W J l' o D M N a χ ψ)
include h

/-- **The band of the joined walks.** -/
theorem main : Weak J ∧ J.closed = P.closed ∪ W.closed ∧ IsPreconnected J.closedᶜ := by
  have hsP := h.lid.weak.simple
  have hsW := h.wW.simple
  obtain ⟨y₁, hy₁, y₂, hy₂, hyy, hmin⟩ := h.first
  have hpairs := fun {t u : ℝ} => h.pairs hy₁ hy₂ hyy hmin (t := t) (u := u)
  have hlM : l' ∈ Icc 0 (M σ) := ⟨h.lid.hl.1, h.lM.le⟩
  have hoM : o ∈ Icc 0 (M σ.opp) := h.oM h.oI
  have hyN : y₂ ∈ Icc (N σ.opp) 1 := h.oN hy₂
  -- the two pieces of the closed curve
  have c1 : χ σ l' < a σ := by have := (h.T₁ σ).mono hlM (h.T₁ σ).mR h.lM; rwa [(h.T₁ σ).right] at this
  have c2 : a σ ≤ ψ σ y₁ := ((h.T₂ σ).maps hy₁).1
  have c3 : χ σ.opp o < a σ.opp := by
    have := (h.T₁ σ.opp).mono hoM (h.T₁ σ.opp).mR (by rw [h.M1]; exact h.lid.ho.2)
    rwa [(h.T₁ σ.opp).right] at this
  have y₂pos : 0 < y₂ := hy₂.1.lt_of_ne fun e => by
    rw [← e, h.startW] at hyy
    have := hsW σ ((h.T₂ σ).inI hy₁) mem0 hyy
    linarith [hy₁.1, h.N0']
  have c4 : a σ.opp < ψ σ.opp y₂ := by
    have := (h.T₂ σ.opp).mono (h.T₂ σ.opp).mL hyN (by rw [h.N0]; exact y₂pos)
    rwa [(h.T₂ σ.opp).left] at this
  have e1 : (J σ).run (χ σ l') = (J σ.opp).run (χ σ.opp o) := by rw [h.runP hlM, h.runP hoM, h.lid.meet]
  have e2 : (J σ).run (ψ σ y₁) = (J σ.opp).run (ψ σ.opp y₂) := by rw [h.runW hy₁, h.runW hyN, hyy]
  have m1 := (h.T₁ σ).mem hlM
  have m2 := (h.T₂ σ).mem hy₁
  have m3 := (h.T₁ σ.opp).mem hoM
  have m4 := (h.T₂ σ.opp).mem hyN
  have southJ : ∀ s, ∀ u v, u ∈ I → v ∈ I → north (-1) ∉ (J s).run '' Icc u v := fun s u v hu hv ⟨t, ht, e⟩ =>
    h.south_off ((h.trace_sub s (e ▸ run_mem _ ⟨hu.1.trans ht.1, ht.2.trans hv.2⟩)).imp Or.inr Or.inr)
  obtain ⟨U, V, f, hU, hV, hdd, hqV, hun, hfr, hf, hb⟩ := gap (h.sJ σ) (h.sJ σ.opp) m1 m2 m3 m4 (c1.trans_le c2) (c3.trans c4) e1 e2 (fun t ht u hu e => by
    rcases hpairs ⟨m1.1.trans ht.1.le, ht.2.le.trans m2.2⟩ ⟨m3.1.trans hu.1.le, hu.2.le.trans m4.2⟩ e with ⟨r, hr, -, -, rfl, -⟩ | ⟨r, hr, -, -, rfl, -⟩
    · exact hr.2.not_gt (((h.T₁ σ).lt_iff hlM ⟨hr.1, hr.2.trans hlM.2⟩).1 ht.1)
    · exact hr.1.not_gt (((h.T₂ σ).lt_iff ⟨hy₁.1.trans hr.1, hr.2⟩ hy₁).1 ht.2)) (southJ _ _ _ m1 m2) (southJ _ _ _ m3 m4)
  have hPc := h.lid.closed
  have hWc := band_closed W
  have hloopE : ∀ x, x ∉ U ∪ V → x ∈ P.rim ∪ W.rim := fun x hx => by
    rw [hun] at hx
    replace hx := not_not.1 hx
    rcases hx with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
    · exact h.trace_sub _ (run_mem _ ⟨m1.1.trans ht.1, ht.2.trans m2.2⟩)
    · exact h.trace_sub _ (run_mem _ ⟨m3.1.trans ht.1, ht.2.trans m4.2⟩)
  -- the region is in the union
  have hUE : U ⊆ P.closed ∪ W.closed := fun x hx => by
    by_contra hn
    have h1 : (P.closed ∪ W.closed)ᶜ ⊆ U := h.conn.subset_left_of_subset_union hU.1 hV.1 hdd
      (fun z hz => by_contra fun h2 => hz ((hloopE z h2).imp Or.inr Or.inr)) ⟨x, hn, hx⟩
    exact disjoint_left.1 hdd (h1 h.south_off) hqV
  have hUE' : U ⊆ W.closed ∪ P.closed := by rw [union_comm]; exact hUE
  have hinP : P.closed ∩ W.closed ⊆ P.rim := by rw [← h.interP]; rintro _ ⟨t, ht, rfl⟩; exact rim_of (run_mem _ ⟨(h.T₁ σ).hv.1.trans ht.1, ht.2⟩)
  have hinW : P.closed ∩ W.closed ⊆ W.rim := by rw [← h.interW]; rintro _ ⟨t, ht, rfl⟩; exact rim_of (run_mem _ ⟨ht.1, ht.2.trans (h.T₂ σ).hu.2⟩)
  have offP : ∀ B ∈ P.disks, B.U ⊆ U ∪ V := fun B hB x hx => by_contra fun hn => by
    have hxP : x ∈ P.closed := subset_closure.trans (disk_closed hB) hx
    refine h.lid.weak.off_rim hB ?_ hx
    exact (hloopE x hn).elim (fun h1 => h1) fun h1 => hinP ⟨hxP, Or.inr h1⟩
  have offW : ∀ B ∈ W.disks, B.U ⊆ U ∪ V := fun B hB x hx => by_contra fun hn => by
    have hxW : x ∈ W.closed := subset_closure.trans (disk_closed hB) hx
    refine h.wW.off_rim hB ?_ hx
    exact (hloopE x hn).elim (fun h1 => hinW ⟨Or.inr h1, hxW⟩) fun h1 => h1
  have hfU : ∀ t ∈ Icc (χ σ.opp o) (ψ σ.opp y₂), (J σ.opp).run t ∈ closure U := fun t ht =>
    frontier_subset_closure (hfr ▸ Or.inr ⟨t, ht, rfl⟩)
  -- the last disk of the first band
  have hDU : D.U ⊆ U := by
    refine absorb h.lid.disk hU.1 hV.1 hdd (offP D h.lid.disk) ?_
    have hmid : (o + 1) / 2 ∈ Ioo o 1 := ⟨by linarith [h.lid.ho.2], by linarith [h.lid.ho.2]⟩
    have hmI : (o + 1) / 2 ∈ I := ⟨h.lid.ho.1.trans hmid.1.le, hmid.2.le⟩
    refine touch h.lid.weak hWc h.lid.disk (s := σ.opp) (x := (P σ.opp).run ((o + 1) / 2)) (by rw [h.lid.edgeO]; exact ⟨_, hmid, rfl⟩)
      (h.offO _ ⟨hmI.1, hmid.2⟩) hU.1 ?_ hUE
    rw [← h.runP (h.oM hmI)]
    refine hfU _ ⟨((h.T₁ σ.opp).le_iff hoM (h.oM hmI)).2 hmid.1.le, ((h.T₁ σ.opp).maps (h.oM hmI)).2.trans c4.le⟩
  have hnearU : ∀ B ∈ W.disks, Near W B ((W σ).run y₁) → B.U ⊆ U := fun B hB hn => by
    refine absorb hB hU.1 hV.1 hdd (offW B hB) ?_
    obtain ⟨-, t', ht', e'⟩ := hn σ.opp y₂ hy₂ hyy.symm
    obtain ⟨l₀, hl₀, e₀, he₀, hle, ea, eb, ec⟩ := edge_times (hsW σ.opp) hB
    have h1 : e₀ = t' := hsW σ.opp he₀ ⟨ht'.1, ht'.2.trans hy₂.2⟩ (eb.trans e'.symm)
    obtain ⟨t, ht⟩ := exists_between hle
    have htI : t ∈ I := ⟨hl₀.1.trans ht.1.le, ht.2.le.trans he₀.2⟩
    have hx : (W σ.opp).run t ∈ (W.across B σ.opp).openTrace := ec ▸ ⟨t, ht, rfl⟩
    refine touch h.wW hPc hB hx (fun h2 => ?_) hU.1 ?_ hUE'
    · have h3 : (W σ.opp).run t ∈ P.closed ∩ W.closed := ⟨h2, Or.inr (rim_of (run_mem _ htI))⟩
      rw [← h.interW] at h3
      obtain ⟨r, hr, e⟩ := h3
      exact edge_free hsW h.wW.order hB hx ((con_iff σ _).2 ⟨e ▸ run_mem _ ⟨hr.1, hr.2.trans (h.T₂ σ).hu.2⟩, run_mem _ htI⟩)
    · rw [← h.runW (h.oN htI)]
      exact hfU _ ⟨c3.le.trans ((h.T₂ σ.opp).maps (h.oN htI)).1, ((h.T₂ σ.opp).le_iff (h.oN htI) hyN).2 (ht.2.le.trans (h1 ▸ ht'.2))⟩
  have poleU : pole ∉ U := rim_out h.wW h.univW hPc (h.fin ▸ rim_of (s := σ) (run_mem _ mem1)) h.poleP hU.1 hUE'
  have startP : (P .left).start ∉ W.closed := by
    rw [← h.lid.weak.start σ.opp]; exact h.offO 0 ⟨le_rfl, zero_lt_one⟩
  -- the side
  have hbank : ∀ s, bank f s = (J σ.opp).run '' Ioo (χ σ.opp o) (ψ σ.opp y₂) → σ.opp = s := fun s hs => by
    obtain ⟨-, -, -, fD, hfD, hbD⟩ := id h.lid.disk
    have T := (h.T₁ σ.opp).sub hoM (h.T₁ σ.opp).mR (by rw [h.M1]; exact h.lid.ho.2)
    have hed : (J σ.opp).run '' Ioo (χ σ.opp o) (a σ.opp) = (P σ.opp).run '' Ioo o 1 := by
      have := T.image
      rwa [(h.T₁ σ.opp).right, image_id, h.M1] at this
    have hend : (J σ.opp).run (a σ.opp) = D.enter := by
      rw [← (h.T₁ σ.opp).right, h.runP (h.T₁ σ.opp).mR, h.M1, h.lid.enter]
      exact (h.lid.weak.finish σ.opp).trans (h.lid.weak.finish σ).symm
    exact side_part (c := J σ.opp) (h.sJ _) (l := χ σ.opp o) (e := a σ.opp) (l' := χ σ.opp o) (e' := ψ σ.opp y₂) (u := (2 * χ σ.opp o + a σ.opp) / 3)
      (v := (χ σ.opp o + 2 * a σ.opp) / 3) m3 (h.T₁ σ.opp).hv' m3 m4 (by rw [h.runP hoM, ← h.lid.meet, ← h.lid.leave, hend]; exact hfD)
      ((hbD _).trans (h.lid.edgeO.trans hed.symm)) (by rw [← e1, ← e2]; exact hf) hs hDU poleU (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith)
  have hbb : bank f σ = (J σ).run '' Ioo (χ σ l') (ψ σ y₁) ∧ bank f σ.opp = (J σ.opp).run '' Ioo (χ σ.opp o) (ψ σ.opp y₂) := by
    rcases hb with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have := hbank _ h2
      have e : σ = .left := by cases σ; rfl; cases this
      subst e; exact ⟨h1, h2⟩
    · have := hbank _ h1
      have e : σ = .right := by cases σ; cases this; rfl
      subst e; exact ⟨h2, h1⟩
  have hseam : Seam P W J M N a (pick σ l' o) (pick σ y₁ y₂) χ ψ ((P σ).run l') ((W σ).run y₁) U f := by
    refine ⟨h.lid.weak, h.wW, h.sJ, h.T₁, h.T₂, both σ ?_ ?_, both σ ?_ ?_, both σ ?_ ?_, both σ ?_ ?_, both σ ?_ ?_, both σ ?_ ?_, both σ ?_ ?_,
      order_of σ h.sJ ?_, ?_, both σ ?_ ?_, ⟨?_, ?_⟩, ?_, ?_⟩
    · rw [pick_self]; exact ⟨h.lid.hl.1, h.lM⟩
    · rw [pick_opp, h.M1]; exact h.lid.ho
    · rw [pick_self]; exact hy₁
    · rw [pick_opp]; exact hyN
    · rw [pick_self]
    · rw [pick_opp]; exact h.lid.meet.symm
    · rw [pick_self]
    · rw [pick_opp]; exact hyy.symm
    · intro t ht hc
      obtain ⟨u, hu, e⟩ := ((con_iff σ _).1 hc).2
      rw [pick_self, pick_self]
      rcases hpairs ht hu e.symm with ⟨r, hr, r', hr', e3, -, e4⟩ | ⟨r, hr, r', hr', e3, -, e4⟩
      · exact Or.inl ⟨r, hr, e3, (con_iff σ _).2 ⟨run_mem _ ⟨hr.1, hr.2.trans h.lI.2⟩, e4 ▸ run_mem _ ⟨hr'.1, hr'.2.trans h.oI.2⟩⟩⟩
      · exact Or.inr ⟨r, hr, e3, (con_iff σ _).2 ⟨run_mem _ ⟨((h.T₂ σ).inI hy₁).1.trans hr.1, hr.2⟩, e4 ▸ run_mem _ ⟨hy₂.1.trans hr'.1, hr'.2⟩⟩⟩
    · intro u hu hc
      obtain ⟨t, ht, e⟩ := ((con_iff σ _).1 hc).1
      rw [pick_opp, pick_opp]
      rcases hpairs ht hu e with ⟨r, hr, r', hr', -, e3, e4⟩ | ⟨r, hr, r', hr', -, e3, e4⟩
      · exact Or.inl ⟨r', hr', e3, (con_iff σ _).2 ⟨e4 ▸ run_mem _ ⟨hr.1, hr.2.trans h.lI.2⟩, run_mem _ ⟨hr'.1, hr'.2.trans h.oI.2⟩⟩⟩
      · exact Or.inr ⟨r', hr', e3, (con_iff σ _).2 ⟨e4 ▸ run_mem _ ⟨((h.T₂ σ).inI hy₁).1.trans hr.1, hr.2⟩, run_mem _ ⟨hy₂.1.trans hr'.1, hr'.2⟩⟩⟩
    · intro r hr hc
      rw [pick_self] at hr
      have hrM : r ∈ Icc 0 (M σ) := ⟨hr.1, hr.2.trans hlM.2⟩
      obtain ⟨u, hu, e⟩ := ((con_iff σ _).1 hc).2
      refine (con_iff σ _).2 ⟨run_mem _ ((h.T₁ σ).mem hrM), ?_⟩
      rw [h.runP hrM, ← e, ← h.runP (h.oM hu)]; exact run_mem _ ((h.T₁ σ.opp).mem (h.oM hu))
    · intro r hr hc
      rw [pick_opp] at hr
      have hrI : r ∈ I := ⟨hr.1, hr.2.trans h.oI.2⟩
      obtain ⟨t, ht, e⟩ := ((con_iff σ _).1 hc).1
      have htl := (h.lid.weak.clock σ ht h.lI hrI h.oI e h.lid.meet).2 hr.2
      have htM : t ∈ Icc 0 (M σ) := ⟨ht.1, htl.trans hlM.2⟩
      refine (con_iff σ _).2 ⟨?_, run_mem _ ((h.T₁ σ.opp).mem (h.oM hrI))⟩
      rw [h.runP (h.oM hrI), ← e, ← h.runP htM]; exact run_mem _ ((h.T₁ σ).mem htM)
    · intro r hr hc
      rw [pick_self] at hr
      have hrN : r ∈ Icc (N σ) 1 := ⟨hy₁.1.trans hr.1, hr.2⟩
      obtain ⟨u, hu, e⟩ := ((con_iff σ _).1 hc).2
      refine (con_iff σ _).2 ⟨run_mem _ ((h.T₂ σ).mem hrN), ?_⟩
      rw [h.runW hrN, ← e, ← h.runW (h.oN hu)]; exact run_mem _ ((h.T₂ σ.opp).mem (h.oN hu))
    · intro r hr hc
      rw [pick_opp] at hr
      have hrI : r ∈ I := ⟨hy₂.1.trans hr.1, hr.2⟩
      obtain ⟨t, ht, e⟩ := ((con_iff σ _).1 hc).1
      have htl := (h.wW.clock σ ((h.T₂ σ).inI hy₁) ht hy₂ hrI hyy e).2 hr.1
      have htN : t ∈ Icc (N σ) 1 := ⟨hy₁.1.trans htl, ht.2⟩
      refine (con_iff σ _).2 ⟨?_, run_mem _ ((h.T₂ σ.opp).mem (h.oN hrI))⟩
      rw [h.runW (h.oN hrI), ← e, ← h.runW htN]; exact run_mem _ ((h.T₂ σ).mem htN)
    · intro t ht t' ht' u hu u' hu' e e' htt
      have hlt : ∀ {x}, x ∈ Icc 0 l' → x ∈ Icc 0 (M σ) := fun hx => ⟨hx.1, hx.2.trans hlM.2⟩
      have hgt : ∀ {x}, x ∈ Icc y₁ 1 → x ∈ Icc (N σ) 1 := fun hx => ⟨hy₁.1.trans hx.1, hx.2⟩
      have ho' : ∀ {x}, x ∈ Icc 0 o → x ∈ I := fun hx => ⟨hx.1, hx.2.trans h.oI.2⟩
      have hy' : ∀ {x}, x ∈ Icc y₂ 1 → x ∈ I := fun hx => ⟨hy₂.1.trans hx.1, hx.2⟩
      rcases hpairs ht hu e with ⟨r, hr, r', hr', rfl, rfl, e4⟩ | ⟨r, hr, r', hr', rfl, rfl, e4⟩ <;>
        rcases hpairs ht' hu' e' with ⟨q, hq, q', hq', rfl, rfl, e5⟩ | ⟨q, hq, q', hq', rfl, rfl, e5⟩
      · rw [(h.T₁ σ).lt_iff (hlt hr) (hlt hq)] at htt
        rw [(h.T₁ σ.opp).lt_iff (h.oM (ho' hr')) (h.oM (ho' hq'))]
        exact not_le.1 fun h1 => htt.not_ge ((h.lid.weak.clock σ ((h.T₁ σ).inI (hlt hq)) ((h.T₁ σ).inI (hlt hr)) (ho' hq') (ho' hr') e5 e4).2 h1)
      · exact (((h.T₁ σ.opp).le_iff (h.oM (ho' hr')) hoM).2 hr'.2).trans_lt ((c3.trans c4).trans_le (((h.T₂ σ.opp).le_iff hyN (h.oN (hy' hq'))).2 hq'.1))
      · have g1 := ((h.T₂ σ).le_iff hy₁ (hgt hr)).2 hr.1
        have g2 := ((h.T₁ σ).le_iff (hlt hq) hlM).2 hq.2
        linarith
      · rw [(h.T₂ σ).lt_iff (hgt hr) (hgt hq)] at htt
        rw [(h.T₂ σ.opp).lt_iff (h.oN (hy' hr')) (h.oN (hy' hq'))]
        exact not_le.1 fun h1 => htt.not_ge ((h.wW.clock σ ((h.T₂ σ).inI (hgt hq)) ((h.T₂ σ).inI (hgt hr)) (hy' hq') (hy' hr') e5 e4).2 h1)
    · rw [← h.runP hlM, ← h.runW hy₁]; exact hf
    · rw [pick_self, pick_self]; exact hbb.1
    · rw [pick_opp, pick_opp]; exact hbb.2
    · exact rim_out h.lid.weak h.univP hWc (rim_of (s := .left) (run_mem _ mem0)) startP hU.1 hUE
    · rw [← h.wW.finish σ, show (W σ).finish = pole from h.fin]; exact poleU
    · intro B hB
      rw [← h.wW.finish σ, show (W σ).finish = pole from h.fin]
      exact fun h1 => h.poleP (subset_closure.trans (disk_closed hB) h1)
    · exact fun B hB h1 => startP (subset_closure.trans (disk_closed hB) h1)
  obtain ⟨hw, hdisks⟩ := hseam.band
  have hUJ : closure U ⊆ J.closed := disk_closed hseam.mid_disk.1
  have hcl : J.closed = P.closed ∪ W.closed := by
    apply Subset.antisymm
    · rintro x (hx | hx)
      · obtain ⟨B, hB, hxB⟩ := mem_iUnion₂.1 hx
        rw [hdisks] at hB
        rcases hB with (hB | hB) | hB
        · exact Or.inl (subset_closure.trans (disk_closed hB.1) hxB)
        · rw [mem_singleton_iff.1 hB] at hxB; exact hUE hxB
        · exact Or.inr (subset_closure.trans (disk_closed hB.1) hxB)
      · obtain ⟨s, hs⟩ := of_rim hx
        exact (h.trace_sub s hs).imp Or.inr Or.inr
    · have hback : (P σ).run '' Icc (M σ) 1 ⊆ J.closed := by
        rintro _ ⟨t, ht, rfl⟩
        refine hUJ (closure_mono hDU ?_)
        have hcD : IsClosed (closure D.U) := isClosed_closure
        have hsub : (P σ).run '' Ioo l' 1 ⊆ closure D.U := by
          rw [← h.lid.edgeS]; exact fun z hz => frontier_subset_closure (across_open h.lid.disk hz)
        have ht' : t ∈ closure (Ioo l' 1) := by
          rw [closure_Ioo h.lid.hl.2.ne]; exact ⟨h.lM.le.trans ht.1, ht.2⟩
        exact hcD.closure_subset_iff.2 hsub (image_closure_subset_closure_image (N17_2Window.continuous_run _) ⟨t, ht', rfl⟩)
      have hJ : ∀ s, (J s).trace ⊆ J.closed := fun s x hx => Or.inr (rim_of hx)
      rintro x (hx | hx)
      · rcases hx with hx | hx
        · obtain ⟨B, hB, hxB⟩ := mem_iUnion₂.1 hx
          rcases near_or h.lid.weak hB hseam.p_con with hn | hn
          · exact subset_closure.trans (disk_closed (hseam.move₁ hB hn).1) hxB
          · obtain ⟨⟨t, ht, e⟩, -⟩ := hn σ l' h.lI rfl
            obtain ⟨l₀, hl₀, e₀, he₀, hle, ea, eb, ec⟩ := edge_times (hsP σ) hB
            have h1 : l₀ = t := hsP σ hl₀ ⟨h.lid.hl.1.trans ht.1, ht.2⟩ (ea.trans e.symm)
            obtain ⟨t', ht'⟩ := exists_between hle
            have hBD : B = D := edge_unique hsP h.lid.weak.order hB h.lid.disk (s := σ) (w := (P σ).run t') (ec ▸ ⟨t', ht', rfl⟩)
              (h.lid.edgeS ▸ ⟨t', ⟨ht.1.trans_lt (h1 ▸ ht'.1), ht'.2.trans_le he₀.2⟩, rfl⟩)
            exact hUJ (subset_closure (hDU (hBD ▸ hxB)))
        · rcases (rim_iff σ x).1 hx with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
          · rcases le_total t (M σ) with h1 | h1
            · rw [← h.runP ⟨ht.1, h1⟩]; exact hJ σ (run_mem _ ((h.T₁ σ).mem ⟨ht.1, h1⟩))
            · exact hback ⟨t, ⟨h1, ht.2⟩, rfl⟩
          · rw [← h.runP (h.oM ht)]; exact hJ _ (run_mem _ ((h.T₁ _).mem (h.oM ht)))
      · rcases hx with hx | hx
        · obtain ⟨B, hB, hxB⟩ := mem_iUnion₂.1 hx
          rcases near_or h.wW hB hseam.y_con with hn | hn
          · exact hUJ (subset_closure (hnearU B hB hn hxB))
          · exact subset_closure.trans (disk_closed (hseam.move₂ hB hn).1) hxB
        · rcases (rim_iff σ x).1 hx with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
          · rcases le_total (N σ) t with h1 | h1
            · rw [← h.runW ⟨h1, ht.2⟩]; exact hJ σ (run_mem _ ((h.T₂ σ).mem ⟨h1, ht.2⟩))
            · refine hback ?_
              rw [h.interP, ← h.interW]; exact ⟨t, ⟨ht.1, h1⟩, rfl⟩
          · rw [← h.runW (h.oN ht)]; exact hJ _ (run_mem _ ((h.T₂ _).mem (h.oN ht)))
  exact ⟨hw, hcl, hcl ▸ h.conn⟩

end Glu

end IGBlueprint.Lib.N64_5Fin
