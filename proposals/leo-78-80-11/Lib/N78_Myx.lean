import IGBlueprint.Lib.N78_MyxGeo
import IGBlueprint.Lib.N78_Mxy

/-!
# Node 78.1, `ChamberStep` of `cx_mass`: the last chamber is the domain at the tip

`chamber_core`: the plane statement for one good pair with its cut. The only thing taken from the field is `EdgeOK`: in the open lens the observed lines are the three
lines of the record. `chamberStep_of : EdgeStep → ChamberStep`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory

namespace IGBlueprint.Lib.N78_Myx
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib IGBlueprint.E3 IGBlueprint.Lib.N78_Mxf IGBlueprint.Lib.N78_Mxy
open IGBlueprint.Lib.N78_Mxh (Rd Gd)
open IGBlueprint.Lib.N78_FlfFin (Fine)
open IGBlueprint.Lib.N29_7Fin (LiftOK)
open IGBlueprint.Lib.N78_Mym (cel cel_closure cel_strip cel_re)
open IGBlueprint.Lib.N78_Muf (wOf deep_cut)
open IGBlueprint.Lib.N78_Mwd (wOf_suc)

attribute [-instance] IGBlueprint.curveTopology

variable {p : PairParameters} {s : ℝ} {j : Bool} {x : DirectedPair} {I : AnnularCut}

theorem mem0 : pt 0 ∈ closure half := N10_7.mem_closure_half_pt (by simp)

theorem region_comp {T : Set ℂ} (hT : IsClosed T) {z₀ : ℂ} (h : z₀ ∈ H \ T) : IsRegion (connectedComponentIn (H \ T) z₀) :=
  ⟨(N1_1.isOpen_H.sdiff hT).connectedComponentIn, isConnected_connectedComponentIn_iff.2 h⟩

theorem closed_rec (zm zh : ℂ) (r : Three × Curve) : IsClosed (recSet zm zh r) := by
  have h : ∀ c : Curve, IsClosed c.finiteTrace := fun c => (closed_tr c).preimage OnePoint.continuous_coe
  exact (((h _).union (h _)).union (h _)).union (h _)

/-- **The last chamber is the domain at the tip**, for one good pair with its cut. -/
theorem chamber_core {B : DirectedPair} {D₀ : Chamber} (hg : Gd p s j x) (hst : I.stub = orderedPrefix x.1 s) (hmk : I.marked) (hsp : I.separated)
    (hsm : I.stubMark) (hcr : crossProp I x B) (hlast : D₀ ∈ I.disks (pr B j) (!j)) (hed : (closure D₀.U ∩ I.oneEdge).Nonempty) {l : Lens}
    (hl : l.incident (heldP x j) ((heldP x j).translate 1)) {a : ℝ} (ha : (pr x (!j)).firstTime (frontier I.outer.region) = a)
    (harr : (pr x (!j)).run a ∈ pt '' l.physical) (hin : ∀ t ∈ Ico 0 a, (pr x (!j)).run t ∈ I.outer.region)
    (hoff : ∀ t ∈ Icc a 1, (pr x (!j)).run t ∉ I.outer.region) {zm zh : ℂ} {k : Three} {S : Stop} {X : Curve}
    (hal : S.alive (edgeOf l I.outer) X) (hE : EdgeOK zm zh k (edgeOf l I.outer)) (hf : TipFits l I.stub S X) :
    ∃ F, ChamberFits l I D₀ (recSet zm zh (recOf zm zh k S X)) (edgeOf l I.outer) (recOf zm zh k S X).2.finish F := by
  obtain ⟨Λ, hΛ⟩ := N78_Mwc.exists_lg hmk
  obtain ⟨N, β, θ, r₁, r₂, y, τ, Ro, R', -⟩ := exists_rd' hg hst hmk hsp hsm hcr hlast hed hΛ
  have R : Rd I (pr B j) (pr B (!j)) (!j) (heldP x j).pos (moveP x j).pos _ β θ _ y τ := R'
  have hO := hg.ord
  obtain ⟨u₀, V⟩ := exists_last R hlast hed
  have hp : I.logPoint (β 1) ∈ pt '' l.physical := by
    have h1 := Ro.lift.reads 1 ⟨zero_le_one, le_rfl⟩
    rw [h1, show r₁ + (r₂ - r₁) * 1 = r₂ by ring, Ro.lift.exit, ha]; exact harr
  have hs := last_sub R hO hlast V hl hp
  obtain ⟨s', t', Hh⟩ := exists_hol hO hl hs
  have hline : (heldP x j).line := Hh.trip.ha
  have hL : LiftOK l := N77_1Fin.Lin.lift_ok (N77_2Fin.core_of_ordered hO) hl
  obtain ⟨z₀, hz₀, him⟩ := img R (wal_of hmk) hsm hlast hl hL hs (T := recSet zm zh (recOf zm zh k S X)) (fun z hz => rec_iff hl.1 hal hE hf hz)
  obtain ⟨F, hext, hF, hch⟩ := chart_moved R hlast hline hl hL hs (region_comp (closed_rec _ _ _) hz₀)
    (fun z hz => (connectedComponentIn_subset _ _ hz).1) him
  have hinj := hl.1.2.2.2.1.injOn
  have hre : ∀ z ∈ closure half, (rd D₀ z).re ∈ Icc 0 I.modulus := fun z hz => cel_re hlast (rd_cl R hlast hz)
  have hedge : ∀ z ∈ closure half, F z ∈ edgeOf l I.outer ↔ D₀.chart z ∈ I.oneEdge := by
    intro z hz
    have e1 : D₀.chart z ∈ I.oneEdge ↔ (rd D₀ z).re = I.modulus := by
      rw [← rd_pt R hlast hz]
      constructor
      · rintro ⟨w, hw, e⟩
        rw [← OnePoint.coe_injective e]; exact hw
      · exact fun h => ⟨_, h, rfl⟩
    rw [e1]
    constructor
    · rintro ⟨-, h⟩
      by_contra hne
      have hlt : (rd D₀ z).re ∈ Ico 0 I.modulus := ⟨(hre z hz).1, (hre z hz).2.lt_of_ne hne⟩
      rcases h with h | h
      · exact exit_far R hg hlast V Hh hin hoff hlt (by rw [← h]; exact (hF z hz).2.symm)
      · rw [(hF z hz).2] at h
        exact connectedComponentIn_subset _ _ (N79_1Gwg.left_outer hmk hlt) h
    · exact fun h => ⟨(hF z hz).1, Or.inr (by rw [(hF z hz).2]; exact outer_tr hmk h)⟩
  refine ⟨F, ⟨z₀, hz₀, hext⟩, ?_, fun z hz => (hF z hz).2, hedge, ?_⟩
  swap
  · refine (hedge _ N17_2Chart.pole_mem).2 ?_
    have o : I.ordered (if (!j) then (pr B j, pr B (!j)) else (pr B (!j), pr B j)) := R.ord
    have h1 := (N78_Mto.last_facts hmk o hlast hed).1
    rw [← (N79_1Rul.chart_strip hlast.2.1).1.2.2] at h1
    exact h1
  -- the beginning
  rw [rec_finish hal hE.1]
  have hr0 : rd D₀ (pt 0) = β u₀ := OnePoint.coe_injective ((rd_pt R hlast mem0).trans ((N79_1Rul.chart_zero hlast.2.1).trans V.enter.symm))
  have hF0 := hF _ mem0
  have hc0 := hch _ mem0
  rw [hr0] at hF0 hc0
  have hlook : look l (F (pt 0)) = expPacked (l.chart (F (pt 0))) := ite_eq_left hF0.1
  have hH0 : ∀ {z : ℂ}, z ∈ H → pt z ≠ pt 0 := fun {z} hz e => by
    rw [OnePoint.coe_injective e] at hz; exact lt_irrefl (0:ℝ) hz
  have entry0 : l.chart (F (pt 0)) = l.entry → F (pt 0) = pt 0 := fun h => hinj hF0.1 mem0 h
  rcases last_ends R hlast V Hh (tip_free R hg hst) with ⟨hud, h1, h2⟩ | ⟨h1, -, hud, h4, -, h6⟩ | ⟨h1, -, h3, h4⟩
  · rw [entry0 ((hc0 (R.move _ hud).1).trans h1)]
    cases S with
    | none => exact (const_run _ 1).symm
    | some S =>
      exfalso
      obtain ⟨hjf, z, hz, e1, e2⟩ := tip_place R hg hst hl hL hal hf
      obtain ⟨r, hr, er⟩ := N29_5Fin.exists_lt τ
      have e3 : pt (N29_5Fin.lineArc (moveP x j).pos r) = packed ((moveP x j).pos τ) := by rw [N77_5Second.arc_mid hr, er]
      have hdom : (moveP x j).pos τ ∈ points l.dom := by rw [← e2]; exact hL.maps hz
      have h5 := N77_5Second.mem_span Hh.trip.hb Hh.span Hh.crs (Ioo_subset_Icc_self hr) (by
        rw [e3]; exact N77_5Second.mem_closure_packed.2 (subset_closure hdom))
      have h7 : r = s' := le_antisymm (h2 hjf r hr er) h5.1
      have h8 : l.chart (pt z) = l.entry := by
        rw [E3.Msc.valid_packed hl.1 hz, e2, ← e3, h7, Hh.span.entry]
      exact hH0 hz (hinj (subset_closure ⟨z, hz, rfl⟩) mem0 h8)
  · have h7 := hc0 (R.move _ hud).1
    rw [(R.move _ hud).2, h4] at h7
    cases S with
    | none =>
      exfalso
      obtain ⟨z, hz, e2⟩ := hL.surj h6
      have h8 : pt z ∈ {z ∈ half | look l z ∈ I.stub.trace} := by
        refine ⟨⟨z, hz, rfl⟩, ?_⟩
        rw [look_half hl.1 hz, e2, ← (R.tip h1).2.2.2]
        exact ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
      rw [hf.1] at h8
      have h9 : pt z ∈ (Curve.const (pt 0)).trace := h8.1
      rw [const_tr] at h9
      exact hH0 hz h9
    | some S =>
      obtain ⟨-, z, hz, e1, e2⟩ := tip_place R hg hst hl hL hal hf
      rw [← e1]
      refine hinj hF0.1 (subset_closure ⟨z, hz, rfl⟩) (h7.trans ?_)
      rw [E3.Msc.valid_packed hl.1 hz, e2]
  · rw [entry0 ((expPacked_zero (hlook.symm.trans (hF0.2.trans h3))).trans h4.symm)]
    cases S with
    | none => exact (const_run _ 1).symm
    | some S =>
      obtain ⟨hjf, -⟩ := tip_place R hg hst hl hL hal hf
      rw [h1] at hjf; exact absurd hjf (by decide)

/-! ### The step -/

/-- The good set: the first member of the pair is good at all levels. -/
def goodSet (p : PairParameters) (u : ℝ) (j : Bool) : Set (DirectedPair × (Ray × Ray)) := {y | ∀ k : ℕ, Gd p (u - (k : ℝ)) j y.1}

theorem goodSet_conull {P : Measure DirectedPair} (hp : p.good) (hP : OrderedResampling p P) {u : ℝ} (hu : SingleTips P u) (j : Bool) (e : Exp) :
    Conull p P e (goodSet p u j) := fun S => by
  have h : ∀ᵐ x ∂P, ∀ k : ℕ, Gd p (u - (k : ℝ)) j x := ae_all_iff.2 fun k => N78_Mxh.gd_ae hp hP hu j k
  rw [← S.law] at h
  exact ae_of_ae_map S.hX h

/-- **On a witness.** Only `EdgeOK` is used of the field. -/
theorem chamber_wit {u D : ℝ} {δ : Decor} {e : Exp} {x x' : DirectedPair} {γ : Ray × Ray} {h : HField} (hs : SameLens e j (pr x j))
    (hW : Witness p e δ u D j (goodSet p u j) x h x' γ) {zm zh : ℂ} {k : Three} (hE : EdgeOK zm zh k (edgeOf (lensM e j x) (obs e δ x' γ))) {S : Stop} {X : Curve}
    (hal : S.alive (edgeOf (lensM e j x) (obs e δ x' γ)) X) (hf : TipFits (lensM e j x) (wOf e δ u D j x' γ).1.stub S X) {D₀ : Chamber}
    (hlast : D₀ ∈ (wOf e δ u D j x' γ).1.disks (wOf e δ u D j x' γ).2 (!j)) (hed : (closure D₀.U ∩ (wOf e δ u D j x' γ).1.oneEdge).Nonempty) :
    ∃ F, ChamberFits (lensM e j x) (wOf e δ u D j x' γ).1 D₀ (recSet zm zh (recOf zm zh k S X)) (edgeOf (lensM e j x) (obs e δ x' γ))
      (recOf zm zh k S X).2.finish F := by
  obtain ⟨hG, hsuc, hq, -⟩ := hW
  rw [wOf_suc hsuc _ rfl _ rfl] at hf hlast hed ⊢
  obtain ⟨g0, g1, -, g3, g4, g5, hB⟩ := deep_cut hsuc.2
  have hB := Classical.epsilon_spec hB
  generalize hJ : cut (obs e δ x' γ) x' (u - (cutLevel u D (obs e δ x' γ) : ℝ)) = J at *
  have hg : Gd p (u - (cutLevel u D (obs e δ x' γ) : ℝ)) j x' := hG _
  have h0 : pt 0 ∈ (obs e δ x' γ).region := by rw [← g0]; exact (zero_mem g3).1
  have hO := hg.ord
  rw [hq] at hO
  have hl : (lensM e j x).incident (heldP x' j) ((heldP x' j).translate 1) := by
    show (lensM e j x).incident (heldLift (pr x' j)) ((heldLift (pr x' j)).translate 1)
    rw [hq]; exact (lens_spec hs.1).1.1
  obtain ⟨-, a2, -⟩ := N78_Mxi.arr hsuc.1 (!j)
  have harr := arr_phys δ hsuc.1 hq hs.1 hO
  have hin := N78_Mxi.inside (δ := δ) hsuc.1 (!j)
  have hoff := N78_Mxi.after_off (δ := δ) hsuc.1 (!j)
  have hx := first_exit (δ := δ) hsuc.1 h0 (!j)
  rw [← a2] at harr
  rw [← g0] at hE hal hin hoff hx ⊢
  exact chamber_core hg g1 g3 g4 g5 hB hlast hed hl hx harr hin hoff hal hE hf

/-- **`ChamberStep`** from the order on the walls (`EdgeStep`, of which only `EdgeOK` is used). -/
theorem chamberStep_of (hEdge : EdgeStep) : ChamberStep := by
  intro p P hp hP u hu δ hm hf ht e D j
  obtain ⟨G₁, c₁, o₁⟩ := hEdge p P hp hP u hu δ hm hf ht e D j
  refine ⟨G₁ ∩ goodSet p u j, conull_inter c₁ (goodSet_conull hp hP hu j e), ?_⟩
  filter_upwards [o₁] with x a₁ hs Cn hCn S _
  filter_upwards [a₁ hs Cn hCn] with h b₁ x' γ hW w E r hal hft D₀ hlast hed
  exact chamber_wit hs (witness_mono (fun _ h => h.2) hW) (b₁ x' γ (witness_mono (fun _ h => h.1) hW)).2 hal hft hlast hed

end IGBlueprint.Lib.N78_Myx
