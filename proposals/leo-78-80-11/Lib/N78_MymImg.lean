import IGBlueprint.Lib.N78_MymSea
import IGBlueprint.Lib.N78_MhgGeo

/-!
# Node 78.1, `FitStep`: the image of a chamber and the reading of its chart

`rel`: a limit of the image of a chamber in the gap is in the image or in the past of the tip. `fill`: the image is the image of the seat.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Bornology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N78_Mym
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib
open IGBlueprint.Lib.N29_5Fin (lineArc lt pk)
open IGBlueprint.Lib.N78_Mok (full)
open IGBlueprint.Lib.N78_FlfFin (Fine)
open IGBlueprint.Lib.N77_5Second (Triple Span gap)
open IGBlueprint.Lib.N78_Mxh (Rd)
open IGBlueprint.Lib.N29_7Fin (LiftOK)
open SupercriticalConformalCovariance (IsConformalBijection)

attribute [-instance] IGBlueprint.curveTopology

/-- Two connected open sets, closed in the same set, are equal when they meet. -/
theorem clopen_eq {E : Type} [TopologicalSpace E] {X Y S : Set E} (hX : IsPreconnected X) (hY : IsPreconnected Y) (oX : IsOpen X) (oY : IsOpen Y)
    (sX : X ⊆ S) (sY : Y ⊆ S) (cX : closure X ∩ S ⊆ X) (cY : closure Y ∩ S ⊆ Y) (h : (X ∩ Y).Nonempty) : X = Y :=
  subset_antisymm (hX.subset_of_closure_inter_subset oY h fun _ hx => cY ⟨hx.1, sX hx.2⟩)
    (hY.subset_of_closure_inter_subset oX (by rwa [inter_comm]) fun _ hx => cX ⟨hx.1, sY hx.2⟩)

variable {P Q : Passage} {I : AnnularCut} {A B : Curve} {second : Bool} {D D₀ : Chamber} {Φ : ℂ → ℂ} {β : ℝ → ℂ} {θ : ℝ → ℝ} {dm : Set ℝ} {y : ℝ → ℝ} {τ ue ul u₀ : ℝ}

theorem cel_open (hD : D ∈ I.disks A second) : IsOpen (cel D) := by
  have h := (N79_1Rul.chart_strip hD.2.1).1.1.1.2.1.1
  exact h.preimage OnePoint.continuous_coe

/-- The closed chamber is compact in the plane. -/
theorem cel_compact (hI : I.marked) (o : I.ordered (if second then (A, B) else (B, A))) (hD : D ∈ I.disks A second) : IsCompact (closure (cel D)) := by
  have h1 : IsCompact (closure D.U) := isClosed_closure.isCompact
  have h2 : closure D.U ⊆ range pt := fun x hx => by
    obtain ⟨z, e⟩ := OnePoint.ne_infty_iff_exists.1 (show x ≠ OnePoint.infty from fun h => N78_Mhg.far_pole hI o hD (by rw [h] at hx; exact hx))
    exact ⟨z, e⟩
  have h3 := N79_1RulHld.pt_emb.isInducing.isCompact_preimage' h1 h2
  convert h3 using 1
  ext w; exact (cel_closure hD).symm

variable (R : Rd I A B second P.pos Q.pos Φ β θ dm y τ)
include R

/-- **A limit of the image in the gap.** -/
theorem rel (hD : D ∈ full I A second) {p : ℂ} (hp : p ∈ closure (Φ '' cel D)) (hg : p ∈ gap P (P.translate 1)) : p ∈ Φ '' cel D ∨ p ∈ past second Q τ := by
  obtain ⟨x, hx, lx⟩ := mem_closure_iff_seq_limit.1 hp
  choose v hv ev using hx
  obtain ⟨w, hw, φ, hφ, lw⟩ := (cel_compact R.marked R.ord hD.1).tendsto_subseq fun n => subset_closure (hv n)
  have hre := cel_re hD.1 hw
  have hF : ∀ n, v n ∈ Fine I := fun n => N78_FlfFin.open_fine R.marked (cel_strip hD.1 (hv n))
  have h1 : Tendsto (fun n => I.logPoint (v (φ n))) atTop (𝓝 (I.logPoint w)) :=
    (N78_LshFin.logPoint_cont I R.marked w hre).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨lw, .of_forall fun n => cel_re hD.1 (subset_closure (hv _))⟩)
  have h2 : Tendsto (fun n => I.logPoint (v (φ n))) atTop (𝓝 (pt (Complex.exp p))) := by
    refine ((OnePoint.continuous_coe.tendsto _).comp ((Complex.continuous_exp.tendsto p).comp (lx.comp hφ.tendsto_atTop))).congr fun n => ?_
    show pt (Complex.exp (x (φ n))) = _
    rw [← ev, R.exp _ (hF _), N78_FlfFin.pt_value (hF _).2.2]
  have h3 := tendsto_nhds_unique h1 h2
  have hFw : w ∈ Fine I := ⟨hre, by rw [h3]; exact fun e => Complex.exp_ne_zero _ (OnePoint.coe_injective e), by rw [h3]; exact OnePoint.coe_ne_infty _⟩
  have h4 : Φ w = p := by
    refine tendsto_nhds_unique (((R.cont w hFw).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨lw, .of_forall fun n => hF _⟩))) ((lx.comp hφ.tendsto_atTop).congr fun n => ?_)
    exact (ev _).symm
  have hr : w.re ≠ I.modulus := fun h => disjoint_left.1 hD.2 ((cel_closure hD.1).2 hw) ⟨w, h, rfl⟩
  by_cases h0 : w.re = 0
  · right
    cases second
    · obtain ⟨k, t, ht, e⟩ := R.base₂ rfl w hFw h0
      have hk : k = 0 := one_turn R.core (t := t) (by rw [← e, h4]; exact hg)
      rw [hk, N78_FlfFin.deck_zero, h4] at e
      exact ⟨rfl, t, ht, e⟩
    · obtain ⟨k, t, e⟩ := R.base₁ rfl w hFw h0
      have e : deck k (P.pos t) = Φ w := e
      exact (no_turn R.core (k := k) (t := t) (by rw [e, h4]; exact hg)).elim
  · left
    have hs : w ∈ I.openStrip := ⟨lt_of_le_of_ne hre.1 (Ne.symm h0), lt_of_le_of_ne hre.2 hr⟩
    refine ⟨w, cel_mem hD.1 hw hs fun h => ?_, h4⟩
    have h5 := R.wall w hs h
    rw [h4] at h5
    rcases h5 with ⟨t, h5⟩ | ⟨t, h5⟩
    · exact (N29_5Fin.range_notMem_sides R.core.lf t).1 (h5 ▸ hg.1)
    · exact (N29_5Fin.range_notMem_sides (N77_2Fin.proper_deck R.core.lf 1) t).2 (h5 ▸ hg.2)

/-- The image misses the past of the tip. -/
theorem off_past (hD : D ∈ full I A second) (hst : second = false → ∀ t ≤ τ, pt (Complex.exp (Q.pos t)) ∈ I.stub.trace) : Disjoint (Φ '' cel D) (past second Q τ) := by
  refine disjoint_left.2 ?_
  rintro _ ⟨w, hw, rfl⟩ ⟨h, t, ht, e⟩
  have hs := cel_strip hD.1 hw
  have hF := N78_FlfFin.open_fine R.marked hs
  have h1 := (QGrow.strip_facts I R.marked).mem w hs
  have h2 := hst h t ht
  rw [← e, R.exp w hF, N78_FlfFin.pt_value hF.2.2] at h2
  exact h1.2 fun h3 => connectedComponentIn_subset _ _ h3 h2

theorem cel_conf (hD : D ∈ full I A second) : IsConformalBijection Φ (cel D) (Φ '' cel D) :=
  ⟨R.diff.mono (cel_strip hD.1), (R.inj.mono (cel_strip hD.1)).bijOn_image⟩

variable {l : Lens} {s' t' : ℝ} {σ : SphereMap} {U : Set Sph} {e₀ : Sph}

/-- **The image of the chamber.** -/
theorem fill (hD : D ∈ full I A second) (H : Hol P Q Φ D l s' t') (hL : LiftOK l) (hst : second = false → ∀ t ≤ τ, pt (Complex.exp (Q.pos t)) ∈ I.stub.trace)
    (S : Seat l σ U (past second Q τ) e₀) (hm : ∃ v ∈ cel D, ∃ z ∈ QuantumZipper.H, pt z ∈ U ∧ l.liftMap z = Φ v) : Φ '' cel D = l.liftMap '' (pt ⁻¹' U) := by
  have hUH : pt ⁻¹' U ⊆ QuantumZipper.H := fun z hz => by
    obtain ⟨w, hw, e⟩ := S.sub hz
    exact OnePoint.coe_injective e ▸ hw
  have h0 : ∀ z ∈ QuantumZipper.H, z ∈ closure QuantumZipper.H \ {0} := fun z hz => ⟨subset_closure hz, fun h => by rw [h] at hz; exact lt_irrefl (0:ℝ) hz⟩
  have hc : IsConformalBijection l.liftMap QuantumZipper.H (points l.dom) := ⟨hL.diff, hL.maps, hL.inj.mono h0, hL.surj⟩
  have hi := (InteractingSLE.isConformalBijection_invFunOn N1_1.isOpen_H hc).1.continuousOn
  have hinv : ∀ z ∈ QuantumZipper.H, Function.invFunOn l.liftMap QuantumZipper.H (l.liftMap z) = z := fun z hz => hc.2.injOn.leftInvOn_invFunOn hz
  have oU : IsOpen (pt ⁻¹' U) := S.isOpen.preimage OnePoint.continuous_coe
  have pU : IsPreconnected (pt ⁻¹' U) := N79_1RulHld.pt_emb.isInducing.isPreconnected_image.1 (by rw [← half_eq S.sub]; exact S.pre)
  have hgap : points l.dom ⊆ gap P (P.translate 1) := by
    obtain ⟨x, -, e⟩ := H.inc.2.1
    rw [e]; exact connectedComponentIn_subset _ _
  refine clopen_eq (S := points l.dom \ past second Q τ) ((cel_pre hD.1).image _ ((R.diff.mono (cel_strip hD.1)).continuousOn))
    (pU.image _ (hL.diff.continuousOn.mono hUH))
    (QuantumZipper.CA.isOpen_image_of_injOn' (cel_open hD.1) (R.diff.mono (cel_strip hD.1)) (R.inj.mono (cel_strip hD.1)))
    (QuantumZipper.CA.isOpen_image_of_injOn' oU (hL.diff.mono hUH) (hc.2.injOn.mono hUH))
    (fun p hp => ⟨H.sub hp, disjoint_left.1 (off_past R hD hst) hp⟩) ?_ (fun p hp => (rel R hD hp.1 (hgap hp.2.1)).resolve_right hp.2.2) ?_ ?_
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨hL.maps (hUH hz), S.off z (hUH hz) hz⟩
  · rintro p ⟨hp, hpd, hpp⟩
    obtain ⟨z, hz, rfl⟩ := hL.surj hpd
    have h1 : ContinuousWithinAt (Function.invFunOn l.liftMap QuantumZipper.H) (l.liftMap '' (pt ⁻¹' U)) (l.liftMap z) :=
      (hi _ hpd).mono (by rintro _ ⟨w, hw, rfl⟩; exact hL.maps (hUH hw))
    have h2 := h1.mem_closure_image hp
    rw [hinv z hz, image_image] at h2
    refine ⟨z, S.clos z hz ?_ hpp, rfl⟩
    rw [half_eq S.sub]
    refine N79_1RulHld.closure_pt.2 (closure_mono ?_ h2)
    rintro _ ⟨w, hw, rfl⟩
    show Function.invFunOn l.liftMap QuantumZipper.H (l.liftMap w) ∈ _
    rw [hinv w (hUH hw)]; exact hw
  · obtain ⟨v, hv, z, hz, hzU, e⟩ := hm
    exact ⟨Φ v, ⟨v, hv, rfl⟩, z, hzU, e⟩

end IGBlueprint.Lib.N78_Mym
