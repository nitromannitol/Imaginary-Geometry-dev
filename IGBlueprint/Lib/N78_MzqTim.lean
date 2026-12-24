import IGBlueprint.Lib.N78_Myx
import IGBlueprint.Lib.N78_MywLns

/-!
# Node 78.1, `SeenStep`: the entrance of the last chamber on the clock of the moving path

`link`: the time `y` of the readings is the time of the line on the clock of the path. `times`: the last chamber is entered when the path enters the lens (then the stop is
`none`), or at the tip of the stub, inside the lens (then the stop is not `none`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N78_Mzq
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib IGBlueprint.E3 IGBlueprint.Lib.N78_Mxf IGBlueprint.Lib.N78_Mxy
open IGBlueprint.Lib.N78_Mxh (Rd Gd rot)
open IGBlueprint.Lib.N78_Mwc (Role Tm plc dom Lg)
open IGBlueprint.Lib.N78_Myx (heldP moveP Lst Hol exists_rd' exists_last last_sub exists_hol last_ends tip_place tip_free)
open IGBlueprint.Lib.N29_5Fin (lt lineArc)
open IGBlueprint.Lib.N77_5Second (Span)
open IGBlueprint.Lib.N77_5FinFst.Len (Clk ex ex_mid)
open IGBlueprint.Lib.N29_7Fin (LiftOK)

attribute [-instance] IGBlueprint.curveTopology

/-- The clock of a path as the time of its line. -/
theorem tm_of {X : Curve} {b : Passage} {φ ψ : ℝ → ℝ} (h : Clk X b φ ψ) : Tm X b.pos (fun r => lt (ψ r)) := by
  have h0 : (0:ℝ) ∈ unitInterval := ⟨le_rfl, zero_le_one⟩
  have h1 : (1:ℝ) ∈ unitInterval := ⟨zero_le_one, le_rfl⟩
  have mono : StrictMonoOn ψ (Icc 0 1) := fun a ha b hb hab => by
    by_contra hc
    have := h.mono.monotoneOn (h.mψ hb) (h.mψ ha) (not_lt.1 hc)
    rw [h.φψ a ha, h.φψ b hb] at this
    exact absurd hab (not_lt.2 this)
  have z : ψ 0 = 0 := by have := h.ψφ 0 h0; rwa [h.zero] at this
  have o : ψ 1 = 1 := by have := h.ψφ 1 h1; rwa [h.one] at this
  have mem : MapsTo ψ (Ioo 0 1) (Ioo 0 1) := fun t ht => by
    have a := mono h0 (Ioo_subset_Icc_self ht) ht.1
    have b := mono (Ioo_subset_Icc_self ht) h1 ht.2
    rw [z] at a; rw [o] at b
    exact ⟨a, b⟩
  refine ⟨N29_5Fin.continuousOn_lt.comp (h.cψ.mono Ioo_subset_Icc_self) mem, fun a ha b hb hab =>
    N29_5Fin.lt_strictMono (mem ha) (mem hb) (mono (Ioo_subset_Icc_self ha) (Ioo_subset_Icc_self hb) hab), fun t ht => ?_⟩
  have e := h.run _ (h.mψ (Ioo_subset_Icc_self ht))
  rw [h.φψ t (Ioo_subset_Icc_self ht), ex_mid (mem ht)] at e
  exact e

theorem psi_mem {X : Curve} {b : Passage} {φ ψ : ℝ → ℝ} (h : Clk X b φ ψ) {r : ℝ} (hr : r ∈ Ioo (0:ℝ) 1) : ψ r ∈ Ioo (0:ℝ) 1 := by
  have hI := Ioo_subset_Icc_self hr
  refine ⟨(h.mψ hI).1.lt_of_ne fun e => ?_, (h.mψ hI).2.lt_of_ne fun e => ?_⟩
  · have := h.φψ r hI; rw [← e, h.zero] at this; exact hr.1.ne this
  · have := h.φψ r hI; rw [e, h.one] at this; exact hr.2.ne' this

variable {P Q : Passage} {I : AnnularCut} {A B M : Curve} {second s : Bool} {D₀ : Chamber} {Λ : ℂ → ℂ} {N : ℤ} {β : ℝ → ℂ} {θ : ℝ → ℝ} {y : ℝ → ℝ} {τ u₀ t₁ t₂ : ℝ}

/-- **The time of the readings is the time of the line.** -/
theorem link (hΛ : Lg I Λ) (R : Rd I A B second P.pos Q.pos (rot Λ N) β θ (dom t₁ t₂) y τ) (Ro : Role I s M B β θ t₁ t₂) (hD : D₀ ∈ I.disks A second)
    (V : Lst β D₀ u₀) {φ ψ : ℝ → ℝ} (hc : Clk M Q φ ψ) {u : ℝ} (hu : u ∈ dom t₁ t₂) : y u = lt (ψ (plc t₁ t₂ u)) := by
  obtain ⟨k, hk⟩ := N78_Mwc.read_line hΛ R.core.lg.cont (tm_of hc) Ro.lift Ro.lt
  have key : ∀ v ∈ dom t₁ t₂, Q.pos (y v) = deck (k - N) (Q.pos (lt (ψ (plc t₁ t₂ v)))) := fun v hv => by
    rw [← (R.move v hv).2]
    show deck (-N) (Λ (β v)) = _
    rw [(hk v hv).2, N78_FlfFin.deck_deck, sub_eq_add_neg, add_comm]
  obtain ⟨v, hv, hv'⟩ := (V.near.and (Ioo_mem_nhdsLT zero_lt_one)).exists
  have hvd := R.most v hv'
  have hg := N78_Mym.in_gap R hD hv
  rw [(R.move v hvd).2, key v hvd] at hg
  have h0 : k - N = 0 := N78_Mym.one_turn R.core hg
  refine R.core.lg.inj ?_
  rw [key u hu, h0, N78_FlfFin.deck_zero]

/-- **The entrance of the last chamber.** -/
theorem times {p : PairParameters} {j : Bool} {x : DirectedPair} {B : DirectedPair} {σ : ℝ} (hg : Gd p σ j x) (hst : I.stub = orderedPrefix x.1 σ)
    (hmk : I.marked) (hsp : I.separated) (hsm : I.stubMark) (hcr : crossProp I x B) (hlast : D₀ ∈ I.disks (pr B j) (!j))
    (hed : (closure D₀.U ∩ I.oneEdge).Nonempty) {l : Lens} (hl : l.incident (heldP x j) ((heldP x j).translate 1)) {a : ℝ}
    (ha : (pr x (!j)).firstTime (frontier I.outer.region) = a) (harr : (pr x (!j)).run a ∈ pt '' l.physical) {S : Stop} {X : Curve} {E : Set Sph}
    (hal : S.alive E X) (hf : TipFits l I.stub S X) {φ ψ : ℝ → ℝ} (hc : Clk (pr x (!j)) (moveP x j) φ ψ) {s' t' : ℝ} (hS : Span l (moveP x j) s' t') :
    ∃ (β : ℝ → ℂ) (θ : ℝ → ℝ) (t₁ t₂ u₀ : ℝ), Role I (!j) (pr x (!j)) (pr B (!j)) β θ t₁ t₂ ∧ 0 ≤ u₀ ∧ u₀ < 1 ∧ pt (β u₀) = D₀.enter ∧
      ((S = none ∧ plc t₁ t₂ u₀ = φ s') ∨ (j = true ∧ S ≠ none ∧ u₀ = 0 ∧ φ s' < t₁)) := by
  obtain ⟨Λ, hΛ⟩ := N78_Mwc.exists_lg hmk
  obtain ⟨N, β, θ, r₁, r₂, y, τ, Ro, R', -⟩ := exists_rd' hg hst hmk hsp hsm hcr hlast hed hΛ
  have R : Rd I (pr B j) (pr B (!j)) (!j) (heldP x j).pos (moveP x j).pos _ β θ _ y τ := R'
  have hO := hg.ord
  obtain ⟨u₀, V⟩ := exists_last R hlast hed
  have hp : I.logPoint (β 1) ∈ pt '' l.physical := by
    have h1 := Ro.lift.reads 1 ⟨zero_le_one, le_rfl⟩
    rw [h1, show r₁ + (r₂ - r₁) * 1 = r₂ by ring, Ro.lift.exit, ha]; exact harr
  have hs := last_sub R hO hlast V hl hp
  obtain ⟨T, hac, hcr'⟩ := N77_5Second.triple_of hO
  have Hh : Hol (heldP x j) (moveP x j) (rot Λ N) D₀ l s' t' := ⟨T, hac, hl, hcr'.2.2.2.2.2.1 l hl, hS, hs⟩
  have hL : LiftOK l := N77_1Fin.Lin.lift_ok (N77_2Fin.core_of_ordered hO) hl
  have hinj := hl.1.2.2.2.1.injOn
  have hH0 : ∀ {z : ℂ}, z ∈ H → pt z ≠ pt 0 := fun {z} hz e => by
    rw [OnePoint.coe_injective e] at hz; exact lt_irrefl (0:ℝ) hz
  have pm : ∀ u ∈ dom r₁ r₂, plc r₁ r₂ u ∈ Ioo (0:ℝ) 1 := fun u hu => N78_Mwc.plc_mem Ro.lt Ro.lift.times.2.2 hu
  have li : ∀ u ∈ dom r₁ r₂, pt (lineArc (moveP x j).pos (ψ (plc r₁ r₂ u))) = packed ((moveP x j).pos (y u)) := fun u hu => by
    rw [N77_5Second.arc_mid (psi_mem hc (pm u hu)), ← link hΛ R Ro hlast V hc hu]
  -- a point of the open lens is at a later time than the entry
  have late : ∀ r ∈ Ioo (0:ℝ) 1, (moveP x j).pos (lt r) ∈ points l.dom → s' < r := fun r hr hd => by
    have e3 : pt (lineArc (moveP x j).pos r) = packed ((moveP x j).pos (lt r)) := N77_5Second.arc_mid hr
    have h5 := N77_5Second.mem_span T.hb hS Hh.crs (Ioo_subset_Icc_self hr) (by rw [e3]; exact N77_5Second.mem_closure_packed.2 (subset_closure hd))
    refine h5.1.lt_of_ne fun h7 => ?_
    obtain ⟨z, hz, e2⟩ := hL.surj hd
    have h8 : l.chart (pt z) = l.entry := by
      rw [E3.Msc.valid_packed hl.1 hz, e2, ← e3, ← h7, hS.entry]
    exact hH0 hz (hinj (subset_closure ⟨z, hz, rfl⟩) N78_Myx.mem0 h8)
  refine ⟨β, θ, r₁, r₂, u₀, Ro, V.zero, V.one, V.enter, ?_⟩
  rcases last_ends R hlast V Hh (tip_free R hg hst) with ⟨hud, h1, h2⟩ | ⟨h1, h0, hud, h4, -, h6⟩ | ⟨h1, h0, h3, h4⟩
  · left
    constructor
    · cases S with
      | none => rfl
      | some S =>
        exfalso
        obtain ⟨hjf, z, hz, e1, e2⟩ := tip_place R hg hst hl hL hal hf
        obtain ⟨r, hr, er⟩ := N29_5Fin.exists_lt τ
        have hdom : (moveP x j).pos (lt r) ∈ points l.dom := by rw [er, ← e2]; exact hL.maps hz
        exact absurd (h2 hjf r hr er) (not_le.2 (late r hr hdom))
    · have e : ψ (plc r₁ r₂ u₀) = s' := by
        refine N77_5Second.arc_inj T.hb (Ioo_subset_Icc_self (psi_mem hc (pm u₀ hud))) hS.s0 ?_
        rw [li u₀ hud, ← (R.move u₀ hud).2, h1, hS.entry]
      rw [← e, hc.φψ _ (Ioo_subset_Icc_self (pm u₀ hud))]
  · right
    have hj : j = true := by cases j <;> simp_all
    refine ⟨hj, ?_, h0, ?_⟩
    · rintro rfl
      obtain ⟨z, hz, e2⟩ := hL.surj h6
      have h8 : pt z ∈ {z ∈ half | look l z ∈ I.stub.trace} := by
        refine ⟨⟨z, hz, rfl⟩, ?_⟩
        rw [N78_Myx.look_half hl.1 hz, e2, ← (R.tip h1).2.2.2]
        exact ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
      rw [hf.1] at h8
      have h9 : pt z ∈ (Curve.const (pt 0)).trace := h8.1
      rw [N78_Myx.const_tr] at h9
      exact hH0 hz h9
    · have hr := psi_mem hc (pm u₀ hud)
      have h7 := late _ hr (by rw [← link hΛ R Ro hlast V hc hud, h4]; exact h6)
      have h8 := hc.mono hS.s0 (Ioo_subset_Icc_self hr) h7
      rwa [hc.φψ _ (Ioo_subset_Icc_self (pm u₀ hud)), h0, show plc r₁ r₂ 0 = r₁ by unfold plc; ring] at h8
  · left
    have hsz : s' = 0 := by
      refine N77_5Second.arc_inj T.hb hS.s0 ⟨le_rfl, zero_le_one⟩ ?_
      rw [← hS.entry, h4, N29_5Fin.lineArc_zero]
    constructor
    · cases S with
      | none => rfl
      | some S =>
        obtain ⟨hjf, -⟩ := tip_place R hg hst hl hL hal hf
        rw [h1] at hjf; exact absurd hjf (by decide)
    · have h0' : ¬ (0:ℝ) ∈ dom r₁ r₂ := fun hd => by
        have a1 := Ro.lift.reads 0 ⟨le_rfl, zero_le_one⟩
        have a2 := pm 0 hd
        have a3 := (tm_of hc).run _ a2
        rw [h0] at h3
        have a4 : I.logPoint (β 0) = pt (Complex.exp ((moveP x j).pos (lt (ψ (plc r₁ r₂ 0))))) := a1.trans a3
        rw [h3] at a4
        exact Complex.exp_ne_zero _ (OnePoint.coe_injective a4).symm
      have h5 : plc r₁ r₂ 0 = 0 := by
        have a1 : ¬ 0 < plc r₁ r₂ 0 := fun h => h0' ⟨⟨le_rfl, zero_lt_one⟩, h⟩
        have a2 : plc r₁ r₂ 0 = r₁ := by unfold plc; ring
        rw [a2] at a1 ⊢
        exact le_antisymm (not_lt.1 a1) Ro.lift.times.1
      rw [h0, h5, hsz, hc.zero]

end IGBlueprint.Lib.N78_Mzq
