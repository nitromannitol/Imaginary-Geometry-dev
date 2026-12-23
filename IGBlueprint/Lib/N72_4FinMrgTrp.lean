import IGBlueprint.Lib.N62_6FinPkt
import IGBlueprint.Lib.N67_2FinSep

/-!
# Node 72.4, `Merge`: the trap

`Joint A E …`: the curve `E` from the real point `y` meets the curve `A` for the first time at a time `v` of the open arc `(a, b)` of `A`, and then runs along `A`
to the time `t₁`, all in the open disc `B`. `trap`: a curve `C` from a point between two such points, which leaves the disc, meets `A` for the first time in the
same arc, and then runs along `A` to the time `t₁`, if it runs along the two curves after a contact with them.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N72_4Fin.Mg

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_6Fin (Lk run_c trace_compact)

/-- The open disc at the real point `x`. -/
def bl (x ε : ℝ) : Set Sph := pt '' Metric.ball (x:ℂ) ε

/-- `E` starts at `y`, meets `A` for the first time in the arc `(a, b)`, and runs along `A` until the time `t₁`. -/
structure Joint (A E : Curve) (B : Set Sph) (y a b t₁ s v s₁ : ℝ) : Prop where
  simple : E.Simple
  start : E.run 0 = realPt y
  pos : 0 ≤ s
  le : s ≤ s₁
  one : s₁ ≤ 1
  arc : v ∈ Ioo a b
  upper : E.run '' Icc 0 s₁ ⊆ closure half
  ins : E.run '' Icc 0 s₁ ⊆ B
  off : ∀ r ∈ Ico 0 s, E.run r ∉ A.run '' Icc 0 t₁
  lk : Lk E.run A.run s v s₁ t₁

/-- After a contact with `E` before the time `s₁` the curve `C` runs along `E` until this time. -/
def Along (C E : Curve) (s₁ : ℝ) : Prop := ∀ r ∈ Ico (0:ℝ) 1, ∀ q ∈ Icc (0:ℝ) s₁, C.run r = E.run q → ∃ r' ∈ Ico r 1, Lk C.run E.run r q r' s₁

/-- Each connected set at `w` which avoids `M` stays in the disc. -/
def Enc (M B : Set Sph) (w : Sph) : Prop := ∀ S : Set Sph, IsPreconnected S → S ⊆ closure half → pole ∉ S → w ∈ S → Disjoint S M → S ⊆ B

theorem Enc.move {M B S : Set Sph} {w w' : Sph} (h : Enc M B w) (hS : IsPreconnected S) (h1 : S ⊆ closure half) (h2 : pole ∉ S) (hw : w ∈ S) (hw' : w' ∈ S)
    (hd : Disjoint S M) : Enc M B w' := fun S' a1 a2 a3 a4 a5 => subset_union_right.trans
  (h (S ∪ S') (hS.union w' hw' a4 a1) (union_subset h1 a2) (fun h => h.elim h2 a3) (.inl hw) (disjoint_union_left.2 ⟨hd, a5⟩))

/-- **A point between two points of a connected set is enclosed.** -/
theorem enc_real {M : Set Sph} {x ε : ℝ} (hM : IsClosed M) (hc : IsPreconnected M) (hh : M ⊆ closure half) (hB : M ⊆ bl x ε) {y' z y : ℝ}
    (h' : realPt y' ∈ M) (h : realPt y ∈ M) (h1 : y' < z) (h2 : z < y) : Enc M (bl x ε) (realPt z) := by
  intro S hS hSh hSp hz hd
  have hMp : pole ∉ M := fun h => by obtain ⟨w, -, e⟩ := hB h; exact OnePoint.coe_ne_infty _ e
  have ht : Continuous fun w : ℂ => w - x := by fun_prop
  intro p hp
  obtain ⟨w, rfl⟩ := N67_2Fin.ne_pole hSp hp
  have hMc := (N67_2Fin.pre_comp hM hMp).image ht
  refine ⟨w, ?_, rfl⟩
  have := N51_3Fin.cross hMc ((N67_2Fin.pre_conn hc hMp).image _ ht.continuousOn) (a := y' - x) (u := z - x) (b := y - x) (by
      rintro _ ⟨v, hv, rfl⟩
      have h0 : 0 ≤ v.im := N1_1.mem_closure_half (hh hv)
      simpa using h0) ⟨y', h', by push_cast; rfl⟩ ⟨y, h, by push_cast; rfl⟩ (by linarith) (by linarith)
    ((N67_2Fin.pre_conn hS hSp).image _ ht.continuousOn) (by
      rintro _ ⟨v, hv, rfl⟩
      have h0 : 0 ≤ v.im := N1_1.mem_closure_half (hSh hv)
      simpa using h0) ⟨z, hz, by push_cast; rfl⟩
    (by
      refine disjoint_left.2 ?_
      rintro _ ⟨v, hv, rfl⟩ ⟨v', hv', e⟩
      have : v' = v := sub_left_injective e
      exact disjoint_left.1 hd hv (this ▸ hv')) (R := ε) (by
      rintro _ ⟨v, hv, rfl⟩
      obtain ⟨v', hv', e⟩ := hB hv
      rw [← OnePoint.coe_injective e]; simpa [dist_eq_norm] using hv') ⟨w, hp, rfl⟩
  simpa [dist_eq_norm] using this

theorem bl_open (x ε : ℝ) : IsOpen (bl x ε) := OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball

theorem bl_pole {x ε : ℝ} : pole ∉ bl x ε := by rintro ⟨w, -, e⟩; exact OnePoint.coe_ne_infty _ e

/-- A limit of points of the disc is not the pole. -/
theorem lim_pole {x ε : ℝ} {γ : ℝ → Sph} (hγ : Continuous γ) {u v : ℝ} (h : u < v) (hin : ∀ r ∈ Ico u v, γ r ∈ bl x ε) : γ v ≠ pole := by
  have hcl : IsClosed (pt '' Metric.closedBall (x:ℂ) ε) := ((isCompact_closedBall _ _).image OnePoint.continuous_coe).isClosed
  have h1 : γ v ∈ closure (γ '' Ico u v) := by
    refine image_closure_subset_closure_image hγ ⟨v, ?_, rfl⟩
    rw [closure_Ico h.ne]; exact ⟨h.le, le_rfl⟩
  obtain ⟨w, -, e⟩ := closure_minimal (t := pt '' Metric.closedBall (x:ℂ) ε) (by
    rintro _ ⟨r, hr, rfl⟩; exact image_mono Metric.ball_subset_closedBall (hin r hr)) hcl h1
  rw [← e]; exact OnePoint.coe_ne_infty _

/-- **A path from an enclosed point which avoids `M` stays in the disc.** -/
theorem Enc.path {M : Set Sph} {x ε : ℝ} {γ : ℝ → Sph} (hγ : Continuous γ) {u v : ℝ} (huv : u ≤ v) (h : Enc M (bl x ε) (γ u)) (h0 : γ u ≠ pole)
    (hh : ∀ r ∈ Icc u v, γ r ∈ closure half) (hd : ∀ r ∈ Icc u v, γ r ∉ M) : (∀ r ∈ Icc u v, γ r ∈ bl x ε) ∧ Enc M (bl x ε) (γ v) := by
  have hall : ∀ r ∈ Icc u v, γ r ∈ bl x ε := by
    by_contra hne
    push Not at hne
    obtain ⟨r₁, hr₁, h1⟩ := hne
    have hK : IsCompact (Icc u v ∩ γ ⁻¹' (bl x ε)ᶜ) := isCompact_Icc.inter_right ((bl_open x ε).isClosed_compl.preimage hγ)
    obtain ⟨r, hr, hmin⟩ := hK.exists_isLeast ⟨r₁, hr₁, h1⟩
    have hin : ∀ q ∈ Ico u r, γ q ∈ bl x ε := fun q hq => by
      by_contra h2; exact absurd (hmin ⟨⟨hq.1, hq.2.le.trans hr.1.2⟩, h2⟩) (not_le.2 hq.2)
    have hp : ∀ q ∈ Icc u r, γ q ≠ pole := fun q hq => by
      rcases hq.2.lt_or_eq with h2 | h2
      · intro e; exact bl_pole (e ▸ hin q ⟨hq.1, h2⟩)
      · rcases hr.1.1.lt_or_eq with h3 | h3
        · rw [h2]; exact lim_pole hγ h3 hin
        · rw [h2, ← h3]; exact h0
    exact hr.2 (h (γ '' Icc u r) (isPreconnected_Icc.image _ hγ.continuousOn) (by rintro _ ⟨q, hq, rfl⟩; exact hh q ⟨hq.1, hq.2.trans hr.1.2⟩)
      (by rintro ⟨q, hq, e⟩; exact hp q hq e) ⟨u, ⟨le_rfl, hr.1.1⟩, rfl⟩ (by
        refine disjoint_left.2 ?_; rintro _ ⟨q, hq, rfl⟩; exact hd q ⟨hq.1, hq.2.trans hr.1.2⟩) ⟨r, ⟨hr.1.1, le_rfl⟩, rfl⟩)
  refine ⟨hall, h.move (S := γ '' Icc u v) (isPreconnected_Icc.image _ hγ.continuousOn) ?_ ?_ ⟨u, ⟨le_rfl, huv⟩, rfl⟩ ⟨v, ⟨huv, le_rfl⟩, rfl⟩ ?_⟩
  · rintro _ ⟨q, hq, rfl⟩; exact hh q hq
  · rintro ⟨q, hq, e⟩; exact bl_pole (e ▸ hall q hq)
  · refine disjoint_left.2 ?_; rintro _ ⟨q, hq, rfl⟩; exact hd q hq

variable {A C E E' : Curve} {x ε y' z y a b t₁ s v s₁ s' v' s₁' : ℝ}

/-- The conclusion of the trap. -/
def Caug (A C : Curve) (B : Set Sph) (a b t₁ : ℝ) : Prop := ∃ σ v₀ σ₁, 0 < σ ∧ σ < σ₁ ∧ σ₁ < 1 ∧ v₀ ∈ Ioo a b ∧ (∀ r ∈ Ico 0 σ, C.run r ∉ A.run '' Icc 0 t₁) ∧
  Lk C.run A.run σ v₀ σ₁ t₁ ∧ C.run '' Icc 0 σ₁ ⊆ B

/-- After the first contact with one of the two curves. -/
theorem Joint.caug (J : Joint A E (bl x ε) y a b t₁ s v s₁) (hA : A.Simple) (hC : C.Simple) (ha : 0 ≤ a) (hbt : b ≤ t₁) (ht : t₁ < 1) (ag : Along C E s₁)
    (hz : C.run 0 ∉ A.run '' Icc 0 t₁) {r q : ℝ} (hr : r ∈ Ico (0:ℝ) 1) (hq : q ∈ Icc (0:ℝ) s₁) (e : C.run r = E.run q) (hoff : ∀ u ∈ Ico 0 r, C.run u ∉ A.run '' Icc 0 t₁)
    (hin : C.run '' Icc 0 r ⊆ bl x ε) (hv : s ≤ q → ∃ v₁ ∈ Ioo a b, A.run v₁ = E.run q) : Caug A C (bl x ε) a b t₁ := by
  obtain ⟨r', hr', hl⟩ := ag r hr q hq e
  have iC : InjOn C.run (Icc 0 1) := hC
  have iE : InjOn E.run (Icc 0 1) := J.simple
  have iA : InjOn A.run (Icc 0 1) := hA
  have I1 : Icc r r' ⊆ Icc 0 1 := Icc_subset_Icc hr.1 hr'.2.le
  have I2 : Icc q s₁ ⊆ Icc 0 1 := Icc_subset_Icc hq.1 J.one
  have I3 : Icc s s₁ ⊆ Icc 0 1 := Icc_subset_Icc J.pos J.one
  have I4 : Icc v t₁ ⊆ Icc 0 1 := Icc_subset_Icc (ha.trans J.arc.1.le) ht.le
  have hin' : C.run '' Icc 0 r' ⊆ bl x ε := by
    rintro _ ⟨u, hu, rfl⟩
    rcases le_or_gt u r with h | h
    · exact hin ⟨u, ⟨hu.1, h⟩, rfl⟩
    · obtain ⟨w, hw, e⟩ := (hl.image ▸ mem_image_of_mem C.run (⟨h.le, hu.2⟩ : u ∈ Icc r r') : C.run u ∈ E.run '' Icc q s₁)
      rw [← e]; exact J.ins ⟨w, ⟨hq.1.trans hw.1, hw.2⟩, rfl⟩
  -- the end
  have fin : ∀ σ v₀, σ ∈ Icc r r' → v₀ ∈ Ioo a b → (∀ u ∈ Ico 0 σ, C.run u ∉ A.run '' Icc 0 t₁) → Lk C.run A.run σ v₀ r' t₁ → Caug A C (bl x ε) a b t₁ := by
    intro σ v₀ hσ hv₀ h1 h2
    have hv0 : v₀ ∈ Icc (0:ℝ) 1 := ⟨ha.trans hv₀.1.le, (hv₀.2.le.trans hbt).trans ht.le⟩
    refine ⟨σ, v₀, r', lt_of_le_of_ne (hr.1.trans hσ.1) fun h => ?_, lt_of_le_of_ne hσ.2 fun h => ?_, hr'.2, hv₀, h1, h2, hin'⟩
    · have h3 := h2.bot; rw [← h] at h3
      exact hz (h3 ▸ ⟨v₀, ⟨hv0.1, hv₀.2.le.trans hbt⟩, rfl⟩)
    · have h3 := h2.bot.symm.trans (h ▸ h2.top)
      exact (hv₀.2.trans_le hbt).ne (iA hv0 ⟨ha.trans (J.arc.1.le.trans J.lk.let_), ht.le⟩ h3)
  rcases le_or_gt s q with h | h
  · obtain ⟨v₁, hv₁, e₁⟩ := hv h
    obtain ⟨w, hw, -, k⟩ := J.lk.cut (run_c E).continuousOn (iE.mono I3) (run_c A).continuousOn (iA.mono I4) ⟨h, hq.2⟩
    have hww : v₁ = w := iA ⟨ha.trans hv₁.1.le, (hv₁.2.le.trans hbt).trans ht.le⟩ (I4 hw) (e₁.trans k.bot)
    subst hww
    exact fin r v₁ ⟨le_rfl, hr'.1⟩ hv₁ hoff ⟨hl.les, k.let_, hl.bot.trans k.bot, hl.top.trans k.top, hl.image.trans k.image⟩
  · obtain ⟨σ, hσ, k1, k2⟩ := hl.symm.cut (run_c E).continuousOn (iE.mono I2) (run_c C).continuousOn (iC.mono I1) ⟨h.le, J.le⟩
    have k := J.lk
    refine fin σ v hσ J.arc (fun u hu => ?_) ⟨k2.let_, k.let_, k2.bot.symm.trans k.bot, k2.top.symm.trans k.top, k2.image.symm.trans k.image⟩
    rcases lt_or_ge u r with h1 | h1
    · exact hoff u ⟨hu.1, h1⟩
    · obtain ⟨w, hw, e⟩ := (k1.image ▸ mem_image_of_mem C.run (⟨h1, hu.2.le⟩ : u ∈ Icc r σ) : C.run u ∈ E.run '' Icc q s)
      rw [← e]
      refine J.off w ⟨hq.1.trans hw.1, lt_of_le_of_ne hw.2 fun h2 => ?_⟩
      rw [h2, k1.top] at e
      exact hu.2.ne (iC ⟨hu.1, hu.2.le.trans (hσ.2.trans hr'.2.le)⟩ (I1 hσ) e.symm)

/-- **The trap.** -/
theorem trap (hA : A.Simple) (hAh : A.trace ⊆ closure half) (h0 : A.run 0 ∉ bl x ε) (hC : C.Simple) (hCh : C.trace ⊆ closure half)
    (hCz : C.run 0 = realPt z) (hC1 : C.run 1 ∉ bl x ε) (hz : realPt z ∉ A.run '' Icc 0 t₁) (ha : 0 ≤ a) (hbt : b ≤ t₁) (ht : t₁ < 1)
    (J : Joint A E (bl x ε) y a b t₁ s v s₁) (J' : Joint A E' (bl x ε) y' a b t₁ s' v' s₁') (hy' : y' < z) (hy : z < y) (ag : Along C E s₁) (ag' : Along C E' s₁')
    {S : Set Sph} (hS : IsPreconnected S) (hSh : S ⊆ closure half) (hSp : pole ∉ S) (hSt : A.run t₁ ∈ S) (hSB : ¬ S ⊆ bl x ε) (hSE : Disjoint S (E.run '' Icc 0 s))
    (hSE' : Disjoint S (E'.run '' Icc 0 s')) (hSA : Disjoint S (A.run '' Ioo a b)) :
    Caug A C (bl x ε) a b t₁ := by
  have iA : InjOn A.run (Icc 0 1) := hA
  have hvI : ∀ w ∈ Ioo a b, w ∈ Icc (0:ℝ) 1 := fun w hw => ⟨ha.trans hw.1.le, (hw.2.le.trans hbt).trans ht.le⟩
  have hvv : ∀ w ∈ uIcc v v', w ∈ Ioo a b := fun w hw =>
    ⟨(lt_min J.arc.1 J'.arc.1).trans_le hw.1, hw.2.trans_lt (max_lt J.arc.2 J'.arc.2)⟩
  set M : Set Sph := (E.run '' Icc 0 s ∪ A.run '' uIcc v v') ∪ E'.run '' Icc 0 s' with hMdef
  have m1 : E.run s ∈ M := .inl (.inl ⟨s, ⟨J.pos, le_rfl⟩, rfl⟩)
  -- the arc is on one of the two curves
  have harc : ∀ w ∈ uIcc v v', (∃ q ∈ Icc s s₁, E.run q = A.run w) ∨ ∃ q ∈ Icc s' s₁', E'.run q = A.run w := fun w hw => by
    have hwt : w ≤ t₁ := (hvv w hw).2.le.trans hbt
    rcases le_total v v' with h | h
    · rw [uIcc_of_le h] at hw
      exact .inl (J.lk.image ▸ ⟨w, ⟨hw.1, hwt⟩, rfl⟩ : A.run w ∈ E.run '' Icc s s₁)
    · rw [uIcc_of_ge h] at hw
      exact .inr (J'.lk.image ▸ ⟨w, ⟨hw.1, hwt⟩, rfl⟩ : A.run w ∈ E'.run '' Icc s' s₁')
  have hsub : ∀ m ∈ M, (∃ q ∈ Icc 0 s₁, E.run q = m ∧ (s ≤ q → ∃ w ∈ Ioo a b, A.run w = E.run q)) ∨
      ∃ q ∈ Icc 0 s₁', E'.run q = m ∧ (s' ≤ q → ∃ w ∈ Ioo a b, A.run w = E'.run q) := by
    rintro m ((⟨q, hq, rfl⟩ | ⟨w, hw, rfl⟩) | ⟨q, hq, rfl⟩)
    · exact .inl ⟨q, ⟨hq.1, hq.2.trans J.le⟩, rfl, fun h => ⟨v, J.arc, by rw [le_antisymm hq.2 h]; exact J.lk.bot.symm⟩⟩
    · rcases harc w hw with ⟨q, hq, e⟩ | ⟨q, hq, e⟩
      · exact .inl ⟨q, ⟨J.pos.trans hq.1, hq.2⟩, e, fun _ => ⟨w, hvv w hw, e.symm⟩⟩
      · exact .inr ⟨q, ⟨J'.pos.trans hq.1, hq.2⟩, e, fun _ => ⟨w, hvv w hw, e.symm⟩⟩
    · exact .inr ⟨q, ⟨hq.1, hq.2.trans J'.le⟩, rfl, fun h => ⟨v', J'.arc, by rw [le_antisymm hq.2 h]; exact J'.lk.bot.symm⟩⟩
  have hMcp : IsCompact M := ((isCompact_Icc.image (run_c E)).union (isCompact_uIcc.image (run_c A))).union (isCompact_Icc.image (run_c E'))
  have hMc : IsPreconnected M := by
    refine IsPreconnected.union (A.run v') (.inr ⟨v', right_mem_uIcc, rfl⟩) ⟨s', ⟨J'.pos, le_rfl⟩, J'.lk.bot⟩ ?_ (isPreconnected_Icc.image _ (run_c E').continuousOn)
    exact IsPreconnected.union (A.run v) ⟨s, ⟨J.pos, le_rfl⟩, J.lk.bot⟩ ⟨v, left_mem_uIcc, rfl⟩ (isPreconnected_Icc.image _ (run_c E).continuousOn)
      (isPreconnected_uIcc.image _ (run_c A).continuousOn)
  have hMh : M ⊆ closure half := fun m hm => by
    rcases hsub m hm with ⟨q, hq, rfl, -⟩ | ⟨q, hq, rfl, -⟩
    · exact J.upper ⟨q, hq, rfl⟩
    · exact J'.upper ⟨q, hq, rfl⟩
  have hMB : M ⊆ bl x ε := fun m hm => by
    rcases hsub m hm with ⟨q, hq, rfl, -⟩ | ⟨q, hq, rfl, -⟩
    · exact J.ins ⟨q, hq, rfl⟩
    · exact J'.ins ⟨q, hq, rfl⟩
  have henc : Enc M (bl x ε) (C.run 0) := by
    rw [hCz]
    exact enc_real hMcp.isClosed hMc hMh hMB (.inr ⟨0, ⟨le_rfl, J'.pos⟩, J'.start⟩) (.inl (.inl ⟨0, ⟨le_rfl, J.pos⟩, J.start⟩)) hy' hy
  have hC0 : C.run 0 ≠ pole := by rw [hCz]; exact OnePoint.coe_ne_infty _
  have hCin : ∀ r ∈ Icc (0:ℝ) 1, C.run r ∈ closure half := fun r hr => hCh ⟨r, hr, rfl⟩
  -- the first contact with `M`
  have hex : ∃ r ∈ Icc (0:ℝ) 1, C.run r ∈ M := by
    by_contra hne
    push Not at hne
    exact hC1 ((henc.path (run_c C) zero_le_one hC0 hCin hne).1 1 ⟨zero_le_one, le_rfl⟩)
  obtain ⟨r₁, hr₁, e₁⟩ := hex
  have hK : IsCompact (Icc 0 1 ∩ C.run ⁻¹' M) := isCompact_Icc.inter_right (hMcp.isClosed.preimage (run_c C))
  obtain ⟨r, ⟨hrI, hrM⟩, hmin⟩ := hK.exists_isLeast ⟨r₁, hr₁, e₁⟩
  have hbef : ∀ u ∈ Ico 0 r, C.run u ∉ M := fun u hu h => absurd (hmin ⟨⟨hu.1, hu.2.le.trans hrI.2⟩, h⟩) (not_le.2 hu.2)
  have hpre : ∀ u ∈ Ico 0 r, C.run u ∈ bl x ε ∧ Enc M (bl x ε) (C.run u) := fun u hu => by
    have h2 := henc.path (run_c C) hu.1 hC0 (fun q hq => hCin q ⟨hq.1, hq.2.trans (hu.2.le.trans hrI.2)⟩) fun q hq => hbef q ⟨hq.1, hq.2.trans_lt hu.2⟩
    exact ⟨h2.1 u ⟨hu.1, le_rfl⟩, h2.2⟩
  have hrB : C.run '' Icc 0 r ⊆ bl x ε := by
    rintro _ ⟨u, hu, rfl⟩
    rcases hu.2.lt_or_eq with h | h
    · exact (hpre u ⟨hu.1, h⟩).1
    · rw [h]; exact hMB hrM
  have hr1 : r < 1 := lt_of_le_of_ne hrI.2 fun h => hC1 (h ▸ hrB ⟨r, ⟨hrI.1, le_rfl⟩, rfl⟩)
  -- before it `C` does not meet `A`
  have hoff : ∀ u ∈ Ico 0 r, C.run u ∉ A.run '' Icc 0 t₁ := by
    rintro u hu ⟨w, hw, e⟩
    obtain ⟨g1, g2⟩ := hpre u hu
    rw [← e] at g1 g2
    have hwp : A.run w ≠ pole := fun h => bl_pole (h ▸ g1)
    have hwM : ∀ w' ∈ Icc (0:ℝ) t₁, A.run w' ∈ M → w' ∈ uIcc v v' := by
      rintro w' hw₀' ((⟨q, hq, e'⟩ | ⟨w'', hw'', e'⟩) | ⟨q, hq, e'⟩)
      all_goals have hw' : w' ∈ Icc (0:ℝ) 1 := ⟨hw₀'.1, hw₀'.2.trans ht.le⟩
      · rcases hq.2.lt_or_eq with h | h
        · exact absurd ⟨w', hw₀', e'.symm⟩ (J.off q ⟨hq.1, h⟩)
        · rw [h, J.lk.bot] at e'; rw [← iA (hvI v J.arc) hw' e']; exact left_mem_uIcc
      · rw [← iA (hvI w'' (hvv w'' hw'')) hw' e']; exact hw''
      · rcases hq.2.lt_or_eq with h | h
        · exact absurd ⟨w', hw₀', e'.symm⟩ (J'.off q ⟨hq.1, h⟩)
        · rw [h, J'.lk.bot] at e'; rw [← iA (hvI v' J'.arc) hw' e']; exact right_mem_uIcc
    have hwn : w ∉ uIcc v v' := fun h => hbef u hu (e ▸ .inl (.inr ⟨w, h, rfl⟩))
    have hAin : ∀ q ∈ Icc (0:ℝ) 1, A.run q ∈ closure half := fun q hq => hAh ⟨q, hq, rfl⟩
    rcases lt_or_ge w (min v v') with h | h
    · -- back to the start of `A`
      have hγ : Continuous fun q => A.run (w - q) := (run_c A).comp (by fun_prop)
      have h2 := (Enc.path (γ := fun q => A.run (w - q)) hγ (u := 0) (v := w) hw.1 (by simpa using g2) (by simpa using hwp)
        (fun q hq => hAin _ ⟨by linarith [hq.2], by linarith [hq.1, hw.2, ht]⟩) fun q hq hm => ?_).1 w ⟨hw.1, le_rfl⟩
      · exact h0 (by simpa using h2)
      · have := (hwM _ ⟨by linarith [hq.2], by linarith [hq.1, hw.2]⟩ hm).1
        linarith [hq.1]
    · have h' : max v v' < w := not_le.1 fun h' => hwn ⟨h, h'⟩
      have h3 := (Enc.path (run_c A) hw.2 g2 hwp (fun q hq => hAin _ ⟨hw.1.trans hq.1, hq.2.trans ht.le⟩) fun q hq hm =>
        absurd (hwM _ ⟨hw.1.trans hq.1, hq.2⟩ hm).2 (not_le.2 (h'.trans_le hq.1))).2
      refine hSB (h3 S hS hSh hSp hSt (disjoint_union_right.2 ⟨disjoint_union_right.2 ⟨hSE, hSA.mono_right ?_⟩, hSE'⟩))
      exact image_mono hvv
  have hz' : C.run 0 ∉ A.run '' Icc 0 t₁ := hCz ▸ hz
  rcases hsub _ hrM with ⟨q, hq, e, hw⟩ | ⟨q, hq, e, hw⟩
  · exact J.caug hA hC ha hbt ht ag hz' ⟨hrI.1, hr1⟩ hq e.symm hoff hrB hw
  · exact J'.caug hA hC ha hbt ht ag' hz' ⟨hrI.1, hr1⟩ hq e.symm hoff hrB hw

end IGBlueprint.Lib.N72_4Fin.Mg
