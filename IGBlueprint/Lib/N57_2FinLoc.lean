import IGBlueprint.Lib.N57_2FinClk

/-!
# Node 57.2: the geometry of the disks after a separating time

`Loc c Z Z' B`: the band `Z` of the rooted path after the cut `c` is the image of the band `B`, the part of the band `Z'` of the later path after a cut.
`loc_of`: this holds at the times of `stp_ae`. `Loc.dom`: the chart is injective on the band.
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
open IGBlueprint.Lib.N49_1Fin (Cu)
open IGBlueprint.Lib.N59_2Fin (wc)

local notation "I" => unitInterval

structure Loc (c : OneCut) (Z Z' B : BankPair) : Prop where
  cu : Cu c
  gen : AllGen c.r.W
  start : c.r.W 0 = 2 * c.u.arg
  pre : ∃ Y, Pre B B.disks Y
  emb : Emb (Ph c.r.W c.t) B B.disks
  disk : ∀ C ∈ B.disks, C.U ⊆ half ∧ pt 0 ∉ closure C.U
  cl : B.closed ⊆ closure half
  np : pole ∉ B.closed
  np' : ∀ p ∈ B.closed, Ph c.r.W c.t p ≠ pole
  acr : ∀ C ∈ B.disks, ∀ s, Z.across (C.image (Ph c.r.W c.t)) s = (B.projected (Ph c.r.W c.t)).across (C.image (Ph c.r.W c.t)) s
  acr' : ∀ C ∈ B.disks, ∀ s, B.across C s = Z'.across C s
  arc : ∀ s, Arc0 (Z s)
  arc' : ∀ s, Arc0 (Z' s)
  clk : ∀ s, ∃ b ∈ Ioo (0:ℝ) 1, (B s).trace = (Z' s).run '' Icc 0 b ∧ ∃ τ : ℝ → ℝ, ContinuousOn τ (Icc 0 b) ∧ StrictMonoOn τ (Icc 0 b) ∧ τ 0 = 0 ∧
    (∀ u ∈ Icc 0 b, τ u ∈ Ico (0:ℝ) 1) ∧ ∀ u ∈ Icc 0 b, (Z s).run (τ u) = Ph c.r.W c.t ((Z' s).run u)
  inj : ∀ C ∈ B.disks, InjOn (coverDisk c.v) C.U

theorem arc_of {Z : BankPair} {X : Curve} (h : Is Z X) (h0 : X.finish = pt 0) (h1 : X.start = pole) (s : Side) : Arc0 (Z s) := by
  have hP := pre_of_ordered h.ord
  have hr1 : (Z s).run 1 = pole := (hP.walk s).2.2.trans h1
  refine ⟨(hP.walk s).1, (hP.walk s).2.1.trans h0, (walk_closed s).trans h.sub, fun t ht e => ?_⟩
  exact ht.2.ne ((hP.walk s).1 ⟨ht.1, ht.2.le⟩ ⟨zero_le_one, le_rfl⟩ (e.trans hr1.symm))

/-- After a cut the start is not on the band. -/
theorem pole_free {Z : BankPair} {X : Curve} {a : ℝ} (h : Is Z X) (hc : Cut X.run a) (h1 : X.start = pole) : pole ∉ (Tb Z X a).closed := by
  obtain ⟨h5, -, -⟩ := h.tb hc
  have hP := pre_of_ordered h5.ord
  rintro (hx | hx)
  · obtain ⟨C, hC, hxC⟩ := mem_iUnion₂.1 hx
    exact N17_2Comp.pole_not_mem_half (h5.disk C hC hxC)
  · have h2 := rim_trace hP hx
    rw [N15_1.trace_part X hc.1.1.le hc.1.2.le le_rfl] at h2
    obtain ⟨u, hu, e⟩ := h2
    have := (hc.2 0 ⟨le_rfl, hc.1.1.le⟩ u hu (h1.trans e.symm)).1
    exact hc.1.1.ne this

variable {c : OneCut} {t : ℝ≥0} {r' : Radial} {Z Z' : BankPair} {κ κ' : ℝ≥0 → ℝ}

theorem loc_of (hc : Cu c) (hA : AllGen c.r.W) (h0 : c.r.W 0 = 2 * c.u.arg) (hw : Whole c.r) (hZ : Is Z (liftC c.r)) (k : Kap c.r κ)
    (L : Lo c.r c.t t r' c.v Z' κ') : Loc c Z Z' (Tb Z' (liftC r') (κ' t)) := by
  have G := img hw hA hZ k L
  have hcut := L.k'.cut_later hA L.S.gen L.S.later L.S.whole L.pos L.cut
  have hcut2 := G.cut
  obtain ⟨h5, h6, h7⟩ := L.S.is.tb hcut
  obtain ⟨g5, g6, g7⟩ := hZ.tb hcut2
  have hf : (liftC r').finish = pt 0 := lift_end L.S.gen L.S.whole
  have hf2 : (liftC c.r).finish = pt 0 := lift_end hA hw
  have hs : (liftC r').start = pole := (lift_ok L.S.whole L.S.gen c.v L.S.start).1.2.1
  have hs2 : (liftC c.r).start = pole := (lift_ok hw hA c.u h0).1.2.1
  have hP := pre_of_ordered L.S.is.ord
  have hP2 := pre_of_ordered hZ.ord
  have t1 := trunc_tb (ends_of L.S.is.ord) hcut (bank_through hP hcut)
  have t2 := trunc_tb (ends_of hZ.ord) hcut2 (bank_through hP2 hcut2)
  have hPB := pre_of_ordered h5.ord
  have eB : Tb Z (liftC c.r) (κ (c.t + t)) = (Tb Z' (liftC r') (κ' t)).projected (Ph c.r.W c.t) := funext G.eq
  have hocc := L.S.occ
  have hnp := pole_free L.S.is hcut hs
  have hnp2 := pole_free hZ hcut2 hs2
  refine ⟨hc, hA, h0, ⟨_, hPB⟩, G.emb, fun C hC => ⟨h5.disk C hC, ?_⟩, G.half, hnp, fun p hp e => ?_, fun C hC s => ?_, fun C hC s => ?_, arc_of hZ hf2 hs2,
    arc_of L.S.is hf hs, fun s => ?_, fun C hC => ?_⟩
  · have h8 : C ∈ late Z'.disks (liftC r') (κ' t) := h6 ▸ hC
    exact (far_ends hP h8 hcut.1.1 (h5.disk C hC) hf hs hocc.2.2.2.2.2.2).1
  · refine hnp2 ?_
    rw [G.closed]; exact ⟨p, hp, e⟩
  · have h8 : C.image (Ph c.r.W c.t) ∈ late Z.disks (liftC c.r) (κ (c.t + t)) := by rw [← g6, G.disks]; exact ⟨C, hC, rfl⟩
    rw [← trunc_across hP2 t2 h8 s, eB]
  · exact trunc_across hP t1 (h6 ▸ hC) s
  · obtain ⟨b, hb, τ, hτ⟩ := t1.bank s
    obtain ⟨b₂, hb₂, τ₂, hτ₂⟩ := t2.bank s
    have lt1 : ∀ {Z : BankPair} {X : Curve} {a b : ℝ}, Pre Z Z.disks X → Cut X.run a → (Z s).run b = X.run a → b ∈ I → b < 1 := fun {Z X a b} hP hc e hb =>
      hb.2.lt_of_ne fun h => by
        rw [h] at e
        exact hc.1.1.ne (hc.2 0 ⟨le_rfl, hc.1.1.le⟩ a ⟨le_rfl, hc.1.2.le⟩ ((hP.walk s).2.2.symm.trans e)).1
    refine ⟨b, ⟨hτ.lt, lt1 hP hcut hb hτ.hb⟩, hτ.trace, ?_⟩
    refine bank_clock ⟨τ, hτ⟩ ⟨τ₂, ?_⟩ (lt1 hP2 hcut2 hb₂ hτ₂.hb) (G.emb.cont.mono (walk_closed s)) (G.emb.inj.mono (walk_closed s))
    rw [← G.eq s]; exact hτ₂
  · exact hocc.2.2.1.mono (subset_biUnion_of_mem (u := fun C : Chamber => C.U) (G.subD hC))

variable {B : BankPair}

/-- The finite points of the band. -/
def Vb (B : BankPair) : Set ℂ := {z | z ≠ 0 ∧ pt z ∈ B.closed}

theorem Loc.mem (h : Loc c Z Z' B) {p : Sph} (hp : p ∈ B.closed) (h0 : p ≠ pt 0) : value p ∈ Vb B ∧ pt (value p) = p := by
  have h1 : pt (value p) = p := pt_value fun e => h.np (e ▸ hp)
  exact ⟨⟨fun e => h0 (by rw [← h1, e]), by rw [h1]; exact hp⟩, h1⟩

theorem Ph_pt' {W : Angle} {T : ℝ≥0} {z : ℂ} (h0 : z ≠ 0) (h : ph W T (-z⁻¹) ≠ 0) : Ph W T (pt z) = pt (pz W T z) := by
  unfold Ph
  rw [ite_eq_right (show pt z ≠ pt 0 from fun e => h0 (OnePoint.coe_injective e)), N59_2Fin.wc_pt h0]
  unfold wp
  rw [N59_2Fin.exchange_of_ne h]; rfl

theorem Loc.dom (h : Loc c Z Z' B) : Dom c.r.W c.t (Vb B) := by
  have key : ∀ z ∈ Vb B, Ph c.r.W c.t (pt z) = wp (ph c.r.W c.t (-z⁻¹)) := fun z hz => by
    unfold Ph; rw [ite_eq_right (show pt z ≠ pt 0 from fun e => hz.1 (OnePoint.coe_injective e)), N59_2Fin.wc_pt hz.1]
  refine ⟨fun z hz => im_cl (h.cl hz.2), fun z hz => hz.1, fun z hz e => ?_, fun z hz w hw e => ?_⟩
  · refine h.np' _ hz.2 ?_
    rw [key z hz, e, wp_zero]
  · simp only at e
    refine OnePoint.coe_injective (h.emb.inj hz.2 hw.2 ?_)
    exact (key z hz).trans ((congrArg wp e).trans (key w hw).symm)

end IGBlueprint.Lib.N57_2Fin
