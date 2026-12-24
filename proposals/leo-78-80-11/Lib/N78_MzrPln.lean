import IGBlueprint.Lib.N78_MzrArv
import IGBlueprint.Lib.N78_MzrRcv
import IGBlueprint.Lib.N78_MzrClk
import IGBlueprint.Lib.N78_MzrCrv
import IGBlueprint.Lib.N78_MzaTop
import IGBlueprint.Lib.N78_MyxCht
import IGBlueprint.Lib.N78_MccCrd
import IGBlueprint.Lib.N78_MyuObs

/-!
# Node 78.1, `JoinBackStep`, 7: two arrivals in one receiver

`look_opens`: the map of the lens is open on the half plane. `Fld`: what is used of one field. **`two_arrivals`**: `h₁` is the field of a witness, `X₂` the boundary line of a second field with the same
seed line `L`, which arrives in the receiver of the witness. Then both boundary lines come to `L` on one arc without double points, from one side.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N78_Mzr
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib IGBlueprint.E3 IGBlueprint.Lib.N78_Mxf IGBlueprint.Lib.N78_Mxy
open IGBlueprint.Lib.N78_Myu (Ln)
open IGBlueprint.Lib.N78_Mza (Seen)
open IGBlueprint.Lib.N78_Muf (Moves)

attribute [-instance] IGBlueprint.curveTopology

theorem look_opens {F M : Curve} {a b : Passage} (h : orderedLifts a b (F, M)) {l : Lens} (hl : l.incident a (a.translate 1)) :
    ∀ U ⊆ half, IsOpen U → IsOpen (look l '' U) := fun U hU hUo => by
  set V : Set ℂ := pt ⁻¹' U with hV
  have hVo : IsOpen V := hUo.preimage OnePoint.continuous_coe
  have hVH : V ⊆ H := fun z hz => by obtain ⟨w, hw, e⟩ := hU hz; rwa [← OnePoint.coe_injective e]
  have e1 : look l '' U = pt '' ((fun z => Complex.exp (l.liftMap z)) '' V) := by
    ext y; constructor
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨z, hz, rfl⟩ := hU hq
      exact ⟨_, ⟨z, hq, rfl⟩, (N78_Myx.look_half hl.1 hz).symm⟩
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨pt z, hz, N78_Myx.look_half hl.1 (hVH hz)⟩
  rw [e1]
  refine OnePoint.isOpenEmbedding_coe.isOpenMap _ (SmallGammaGeodesics.CC.isOpen_image_conf hVo ?_ fun z hz w hw e => ?_)
  · exact (Complex.differentiable_exp.comp_differentiableOn (SeedM.liftMap_diff hl.1).1).mono hVH
  · refine OnePoint.coe_injective (N78_Mze.look_inj h hl ⟨z, hVH hz, rfl⟩ (subset_closure ⟨w, hVH hw, rfl⟩) ?_)
    show look l (pt z) = look l (pt w)
    rw [N78_Myx.look_half hl.1 (hVH hz), N78_Myx.look_half hl.1 (hVH hw)]
    exact congrArg pt e

/-- What is used of the boundary line `X` of a field and of its seed line `L` from `z`. -/
structure Fld (z : ℂ) (L X : Curve) : Prop where
  ln : Ln z L
  fin : L.run 1 ∉ half
  sees : N78_Mxh.Sees X
  one : X.run 1 = pole
  line : N7_4Fin.Line X
  miss : pt z ∉ X.trace

variable {p : PairParameters} {e : Exp} {δ : Decor} {u D : ℝ} {j : Bool} {G : Set (DirectedPair × (Ray × Ray))} {x x' : DirectedPair} {γ : Ray × Ray} {h : HField}

/-- **Two arrivals.** -/
theorem two_arrivals (W : Witness p e δ u D j G x h x' γ) (hM : Moves (pr x j) (pr x' (!j))) (hG : DecorGood p e δ x' γ) (hO : SeedM.Good (N78_Muf.ta j x'))
    (hδ : δ e (line e x' γ false, line e x' γ true) = Datum.trueDec p e (line e x' γ false, line e x' γ true)) (hs : SameLens e j (pr x j)) {L C X₂ : Curve}
    (hL : seedCurve p.q (movingWord p j) (zM e j x) 0 h = L) (F₁ : Fld (zM e j x) L (lineAt p j h)) (F₂ : Fld (zM e j x) L X₂)
    (hJ : N78_Myu.Joined (lineAt p j h) L) (hC : AgreeToBank (afterEnd (lineAt p j h) L) C L)
    {S : Stop} (hS : S.good) (hal : S.alive (edgeOf (lensM e j x) (obs e δ x' γ)) X₂)
    (har : Arrives (obs e δ x' γ) (lensM e j x) (!j) ((S.rest X₂).through (edgeOf (lensM e j x) (obs e δ x' γ)))) :
    ∃ t₁ t₂ s₁ s₂ : ℝ, Comes (lineAt p j h) L t₁ s₁ ∧ Comes X₂ L t₂ s₂ ∧ (∀ s ∈ uIcc s₁ s₂, L.run s ∈ half ∧ L.times (L.run s) = {s}) ∧
      OneSide L (lineAt p j h) X₂ s₁ s₂ t₁ t₂ ∧ L.firstTime (lineAt p j h).trace = s₁ ∧ ∀ r ∈ Ico (0:ℝ) t₂, X₂.run r ∉ edgeOf (lensM e j x) (obs e δ x' γ) := by
  set l := lensM e j x with hl
  set o := obs e δ x' γ with ho
  set X₁ := lineAt p j h with hX₁
  have gm := N78_Myu.gap_of hs.1
  have hinc : l.incident (heldLift (pr x j)) ((heldLift (pr x j)).translate 1) := gm.1
  have hlk : ContinuousOn (look l) (closure half) := look_cont hM.lifts.1.1 hinc
  obtain ⟨-, w2, w3, -, w5, w6, -⟩ := id W
  have hB : Base e x' γ := w2.1
  have h01 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have h00 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  -- the clock of the seed line
  have w6' : E3.aux e x' γ (!j) = (L.through X₁.trace).map (atInfinity l.project) := by rw [← hL]; exact w6
  obtain ⟨⟨T, hLns⟩, b1, -⟩ := N78_Mzl.lns_of hB hM hinc gm.2.1 F₁.ln F₁.sees F₁.one hJ hC w5 w6'
  have hbk : look l (L.run 1) ∈ (pr x' j).trace := by rw [w3]; exact hLns.bank _ (F₁.ln.shut ⟨1, h01, rfl⟩) F₁.fin
  obtain ⟨g, g1, g2, g3, g4⟩ := line_clock hLns b1 (F₁.ln.half le_rfl one_pos) F₁.fin
  have hT0 := N78_Myu.first_mem L X₁.trace
  have hT1 : L.firstTime X₁.trace < 1 := by obtain ⟨t, t', a0, a1, a2, a3⟩ := hJ; exact N78_Myu.joined_time F₁.sees.1 a0 a1 a2 a3
  have hfin : (E3.aux e x' γ (!j)).finish = look l (L.run (L.firstTime X₁.trace)) := by
    obtain ⟨a1, a2⟩ := F₁.ln.head hinc.1 hlk hT0.1 hT1
    have ha' : E3.aux e x' γ (!j) = (L.part 0 (L.firstTime X₁.trace)).map (look l) := by rw [w6']; exact a1
    rw [ha', a2]
  have harc := arc_read hB g1 g2 g4 δ g3 hbk ⟨hT0.1, hT1⟩ hfin
  -- the angles
  have hrc := receivers_eq hδ (!j)
  obtain ⟨τ, hτ, hmono⟩ := recv_times e x' γ hB (!j) (Datum.ends_subset e _ (!j))
  rw [← hrc] at hτ hmono
  have hord : OrdConnected (o.receivers (!j)) := by rw [hrc]; exact ordConnected_Ioo
  have hli : Datum.lineOf (line e x' γ false, line e x' γ true) (!j) = line e x' γ (!j) := Piece.lineOf_line e x' γ (!j)
  rw [hli] at hτ
  have hed : ∀ y, Datum.edge e (line e x' γ false, line e x' γ true) y = o.diskChart (pt (cis y)) := fun y => rfl
  -- the seed line is on the edge
  have hLo : ∀ v ∈ Icc (0:ℝ) 1, look l (L.run v) ∈ o.paths.1.trace ∪ o.paths.2.trace := fun v hv => by
    rw [g4 v hv]; exact N78_Mza.lines_of (δ := δ) (!j) ⟨_, g2 hv, rfl⟩
  have hLE : L.trace ⊆ edgeOf l o := by rintro _ ⟨v, hv, rfl⟩; exact ⟨F₁.ln.shut ⟨v, hv, rfl⟩, Or.inr (hLo v hv)⟩
  -- one arrival
  have one : ∀ {X : Curve}, Fld (zM e j x) L X → ∀ {a : ℝ}, a ∈ Icc (0:ℝ) 1 → Disjoint (X.part 0 a).trace (edgeOf l o) → Arrives o l (!j) ((X.part a 1).through (edgeOf l o)) →
      ∃ t s θ : ℝ, Comes X L t s ∧ (∀ r ∈ Ico (0:ℝ) t, X.run r ∉ edgeOf l o) ∧ θ ∈ o.receivers (!j) ∧ g s = τ θ ∧ ∀ n, ∃ᶠ r in 𝓝[<] t, Seen o θ n (look l (X.run r)) := by
    intro X F a ha hoff hA
    obtain ⟨t, ht, k1, k2, θ, hθ, k3, k4⟩ := arr_read hlk F.sees.2.2.1 F.one ha hoff hA
    obtain ⟨s, hs', e1⟩ := harc _ (hτ θ hθ).1
    have hsh : L.run s ∈ half := F₁.ln.half hs'.1 hs'.2
    have e2 : look l (L.run s) = look l (X.run t) := by rw [g4 s (Ico_subset_Icc_self hs'), e1, (hτ θ hθ).2, hed, k3]
    have e3 : L.run s = X.run t := N78_Mze.look_inj hM.lifts hinc hsh (F.sees.2.2.1 ⟨t, ⟨ht.1.le, ht.2⟩, rfl⟩) e2
    have ht1 : t < 1 := ht.2.lt_of_ne fun e => by
      rw [e3, e, F.one] at hsh; exact N78_Myw.pole_not_half hsh
    have hs0 : 0 < s := hs'.1.lt_of_ne fun e => F.miss (by
      rw [← F.ln.start, e, e3]; exact ⟨t, ⟨ht.1.le, ht.2⟩, rfl⟩)
    exact ⟨t, s, θ, ⟨⟨ht.1, ht1⟩, ⟨hs0, hs'.2⟩, e3.symm, fun r hr hc => k2 r hr (hLE hc)⟩, k2, hθ, e1, k4⟩
  -- the second curve
  obtain ⟨a, ha, r1, r2⟩ := N78_Mza.rest_part hS F₂.line.zero hal
  rw [r1] at har
  have h0E : pt 0 ∉ edgeOf l o := fun hc => disjoint_left.1 r2 (by rw [N15_1.trace_part X₂ le_rfl ha.1 ha.2]; exact ⟨0, ⟨le_rfl, ha.1⟩, F₂.line.zero⟩) hc
  obtain ⟨t₂, s₂, θ₂, c2, k2, hθ₂, e2, f2⟩ := one F₂ ha r2 har
  -- the first curve
  have hoff1 : Disjoint (X₁.part 0 0).trace (edgeOf l o) := by
    rw [N15_1.trace_part X₁ le_rfl le_rfl zero_le_one, Icc_self, image_singleton, disjoint_singleton_left, F₁.line.zero]; exact h0E
  have hTch : N78_Mza.Touch X₁ (seedCurve p.q (movingWord p j) (zM e j x) 0 h) := by
    rw [hL]; exact N78_Mza.touch_merged (fun v hv => F₁.ln.half hv.1 hv.2) (N78_Myu.Joined.merged F₁.sees.1 hJ)
  obtain ⟨t₁, s₁, θ₁, c1, -, hθ₁, e1, f1⟩ := one F₁ h00 hoff1 (N78_Mza.wit_arrives W hG hO hs.1 F₁.line hTch h00 hoff1)
  -- times between
  have hsI : ∀ s ∈ uIcc s₁ s₂, s ∈ Ico (0:ℝ) 1 := fun s hs' => by
    have := (ordConnected_Ico : OrdConnected (Ico (0:ℝ) 1)).uIcc_subset ⟨c1.2.1.1.le, c1.2.1.2⟩ ⟨c2.2.1.1.le, c2.2.1.2⟩ hs'
    exact this
  have m1 := hsI s₁ left_mem_uIcc
  have m2 := hsI s₂ right_mem_uIcc
  have hgs : ∀ s ∈ uIcc s₁ s₂, g s ∈ e.arc (!j) := fun s hs' => by
    have h1 := mono_between ordConnected_Icc (Or.inl g1) (Ico_subset_Icc_self m1) (Ico_subset_Icc_self m2) hs'
    rw [e1, e2] at h1
    exact (show OrdConnected (e.arc (!j)) from ordConnected_Ioo).uIcc_subset (hτ θ₁ hθ₁).1 (hτ θ₂ hθ₂).1 h1
  have hsing : ∀ s ∈ uIcc s₁ s₂, L.run s ∈ half ∧ L.times (L.run s) = {s} := fun s hs' =>
    ⟨F₁.ln.half (hsI s hs').1 (hsI s hs').2, arc_single hB g1 g2 g4 (Ico_subset_Icc_self (hsI s hs')) (hgs s hs')⟩
  have hang : ∀ θ ∈ uIcc θ₁ θ₂, ∃ s ∈ uIcc s₁ s₂, o.diskChart (pt (cis θ)) = look l (L.run s) := fun θ hθ => by
    have hθ' := hord.uIcc_subset hθ₁ hθ₂ hθ
    have h1 := mono_between hord hmono hθ₁ hθ₂ hθ
    obtain ⟨s, hs', e3⟩ := harc _ (hτ θ hθ').1
    refine ⟨s, ?_, by rw [g4 s (Ico_subset_Icc_self hs'), e3, (hτ θ hθ').2, hed]⟩
    rw [← e1, ← e2, ← e3] at h1
    have a1 := Ico_subset_Icc_self m1
    have a2 := Ico_subset_Icc_self m2
    have a3 := Ico_subset_Icc_self hs'
    rcases mem_uIcc.1 h1 with ⟨q1, q2⟩ | ⟨q1, q2⟩
    · exact mem_uIcc.2 (Or.inl ⟨(g1.le_iff_le a1 a3).1 q1, (g1.le_iff_le a3 a2).1 q2⟩)
    · exact mem_uIcc.2 (Or.inr ⟨(g1.le_iff_le a2 a3).1 q1, (g1.le_iff_le a3 a1).1 q2⟩)
  refine ⟨t₁, t₂, s₁, s₂, c1, c2, hsing, ?_, ?_, k2⟩
  · refine one_side hG.1 (f := look l) (fun z hz w hw e => N78_Mze.look_inj hM.lifts hinc hz (subset_closure hw) e) (look_opens hM.lifts hinc)
      (fun v hv hc => N78_Mza.region_off hc (hLo v (Ico_subset_Icc_self hv))) F₁.fin (fun s hs' => (hsing s hs').1) hang c1.1 c2.1 c1.2.2.1 c2.2.2.1 f1 f2
  · exact first_is F₁.sees.1 hJ ⟨c1.2.1.1.le, c1.2.1.2.le⟩ ⟨c1.1.1.le, c1.1.2.le⟩ c1.2.2.1 c1.2.2.2 (hsing s₁ left_mem_uIcc).2

end IGBlueprint.Lib.N78_Mzr
