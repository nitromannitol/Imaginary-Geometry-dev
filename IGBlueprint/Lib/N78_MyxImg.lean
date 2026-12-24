import IGBlueprint.Lib.N78_MyxSpn
import IGBlueprint.Lib.N29_7FinWall

/-!
# Node 78.1, `ChamberStep` of `cx_mass`: the image of the last chamber is a component

`K` is a closed set of the sphere which holds the stub and the outer edge and which the strip does not meet; `T` is the same set seen in the lens `l`.
`img`: the last chamber is read, in the half plane of `l`, as a component of the complement of `T`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N78_Myx
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib
open IGBlueprint.Lib.N78_FlfFin (Fine)
open IGBlueprint.Lib.N77_5Second (gap)
open IGBlueprint.Lib.N78_Mxh (Rd)
open IGBlueprint.Lib.N29_7Fin (LiftOK)
open IGBlueprint.Lib.N78_Mym (cel cel_closure cel_strip cel_pre cel_mem cel_re)

attribute [-instance] IGBlueprint.curveTopology

/-- Two connected open sets, closed in the same set, are equal when they meet. -/
theorem clopen_same {E : Type} [TopologicalSpace E] {X Y S : Set E} (hX : IsPreconnected X) (hY : IsPreconnected Y) (oX : IsOpen X) (oY : IsOpen Y)
    (sX : X ⊆ S) (sY : Y ⊆ S) (cX : closure X ∩ S ⊆ X) (cY : closure Y ∩ S ⊆ Y) (h : (X ∩ Y).Nonempty) : X = Y :=
  subset_antisymm (hX.subset_of_closure_inter_subset oY h fun _ hx => cY ⟨hx.1, sX hx.2⟩)
    (hY.subset_of_closure_inter_subset oX (by rwa [inter_comm]) fun _ hx => cX ⟨hx.1, sY hx.2⟩)

variable {P Q : Passage} {I : AnnularCut} {A B : Curve} {second : Bool} {D₀ : Chamber} {Φ : ℂ → ℂ} {β : ℝ → ℂ} {θ : ℝ → ℝ} {dm : Set ℝ} {y : ℝ → ℝ} {τ : ℝ}

/-- `K` is a wall for the strip of `I`. -/
structure Wal (I : AnnularCut) (K : Set Sph) : Prop where
  closed : IsClosed K
  stub : I.stub.trace ⊆ K
  outer : ∀ w : ℂ, w.re = I.modulus → I.logPoint w ∈ K
  off : ∀ w ∈ I.openStrip, I.logPoint w ∉ K

theorem open_cel (hD : D₀ ∈ I.disks A second) : IsOpen (cel D₀) :=
  (N79_1Rul.chart_strip hD.2.1).1.1.1.2.1.1.preimage OnePoint.continuous_coe

theorem compact_cel (hI : I.marked) (o : I.ordered (if second then (A, B) else (B, A))) (hD : D₀ ∈ I.disks A second) : IsCompact (closure (cel D₀)) := by
  have h1 : IsCompact (closure D₀.U) := isClosed_closure.isCompact
  have h2 : closure D₀.U ⊆ range pt := fun x hx => by
    obtain ⟨z, e⟩ := OnePoint.ne_infty_iff_exists.1 (show x ≠ OnePoint.infty from fun h => N78_Mhg.far_pole hI o hD (by rw [h] at hx; exact hx))
    exact ⟨z, e⟩
  have h3 := N79_1RulHld.pt_emb.isInducing.isCompact_preimage' h1 h2
  convert h3 using 1
  ext w; exact (cel_closure hD).symm

section Read
variable (R : Rd I A B second P.pos Q.pos Φ β θ dm y τ) {K : Set Sph} (W : Wal I K)
include R W

/-- A limit of the image, in the gap and off the wall, is in the image. -/
theorem lim_in (hsm : I.stubMark) (hD : D₀ ∈ I.disks A second) {p : ℂ} (hp : p ∈ closure (Φ '' cel D₀)) (hg : p ∈ gap P (P.translate 1))
    (hK : pt (Complex.exp p) ∉ K) : p ∈ Φ '' cel D₀ := by
  obtain ⟨x, hx, lx⟩ := mem_closure_iff_seq_limit.1 hp
  choose v hv ev using hx
  obtain ⟨w, hw, φ, hφ, lw⟩ := (compact_cel R.marked R.ord hD).tendsto_subseq fun n => subset_closure (hv n)
  have hre := cel_re hD hw
  have hF : ∀ n, v n ∈ Fine I := fun n => N78_FlfFin.open_fine R.marked (cel_strip hD (hv n))
  have h1 : Tendsto (fun n => I.logPoint (v (φ n))) atTop (𝓝 (I.logPoint w)) :=
    (N78_LshFin.logPoint_cont I R.marked w hre).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨lw, .of_forall fun n => cel_re hD (subset_closure (hv _))⟩)
  have h2 : Tendsto (fun n => I.logPoint (v (φ n))) atTop (𝓝 (pt (Complex.exp p))) := by
    refine ((OnePoint.continuous_coe.tendsto _).comp ((Complex.continuous_exp.tendsto p).comp (lx.comp hφ.tendsto_atTop))).congr fun n => ?_
    show pt (Complex.exp (x (φ n))) = _
    rw [← ev, R.exp _ (hF _), N78_FlfFin.pt_value (hF _).2.2]
  have h3 := tendsto_nhds_unique h1 h2
  have hFw : w ∈ Fine I := ⟨hre, by rw [h3]; exact fun e => Complex.exp_ne_zero _ (OnePoint.coe_injective e), by rw [h3]; exact OnePoint.coe_ne_infty _⟩
  have h4 : Φ w = p := by
    refine tendsto_nhds_unique (((R.cont w hFw).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨lw, .of_forall fun n => hF _⟩))) ((lx.comp hφ.tendsto_atTop).congr fun n => ?_)
    exact (ev _).symm
  rw [← h3] at hK
  have hr : w.re ≠ I.modulus := fun h => hK (W.outer w h)
  have h0 : w.re ≠ 0 := fun h => hK (W.stub (N78_OlfFin.edge_trace hsm h))
  have hs : w ∈ I.openStrip := ⟨lt_of_le_of_ne hre.1 (Ne.symm h0), lt_of_le_of_ne hre.2 hr⟩
  refine ⟨w, cel_mem hD hw hs fun h => ?_, h4⟩
  have h5 := R.wall w hs h
  rw [h4] at h5
  rcases h5 with ⟨t, h5⟩ | ⟨t, h5⟩
  · exact (N29_5Fin.range_notMem_sides R.core.lf t).1 (h5 ▸ hg.1)
  · exact (N29_5Fin.range_notMem_sides (N77_2Fin.proper_deck R.core.lf 1) t).2 (h5 ▸ hg.2)

/-- **The image of the last chamber.** -/
theorem img (hsm : I.stubMark) (hD : D₀ ∈ I.disks A second) {l : Lens} (hl : l.incident P (P.translate 1)) (hL : LiftOK l) (hs : Φ '' cel D₀ ⊆ points l.dom)
    {T : Set ℂ} (hT : ∀ z ∈ H, (z ∈ T ↔ pt (Complex.exp (l.liftMap z)) ∈ K)) :
    ∃ z₀ ∈ H \ T, Φ '' cel D₀ = l.liftMap '' connectedComponentIn (H \ T) z₀ := by
  have h0 : ∀ z ∈ H, z ∈ closure H \ {0} := fun z hz => ⟨subset_closure hz, fun h => by rw [h] at hz; exact lt_irrefl (0:ℝ) hz⟩
  have hc : SupercriticalConformalCovariance.IsConformalBijection l.liftMap QuantumZipper.H (points l.dom) := ⟨hL.diff, hL.maps, hL.inj.mono h0, hL.surj⟩
  have hi := (InteractingSLE.isConformalBijection_invFunOn N1_1.isOpen_H hc).1.continuousOn
  have hinv : ∀ z ∈ H, Function.invFunOn l.liftMap QuantumZipper.H (l.liftMap z) = z := fun z hz => hc.2.injOn.leftInvOn_invFunOn hz
  have hgap : points l.dom ⊆ gap P (P.translate 1) := by
    obtain ⟨x, -, e⟩ := hl.2.1
    rw [e]; exact connectedComponentIn_subset _ _
  have hoff : ∀ p ∈ Φ '' cel D₀, pt (Complex.exp p) ∉ K := by
    rintro _ ⟨w, hw, rfl⟩
    have hs := cel_strip hD hw
    have hF := N78_FlfFin.open_fine R.marked hs
    rw [R.exp w hF, N78_FlfFin.pt_value hF.2.2]
    exact W.off w hs
  obtain ⟨v, hv⟩ : (cel D₀).Nonempty := by
    obtain ⟨x, hx⟩ := (N79_1Rul.chart_strip hD.2.1).1.1.1.2.1.2.nonempty
    obtain ⟨w, -, e⟩ := N79_1RulMov.disk_sub hD hx
    exact ⟨w, show pt w ∈ _ by rw [e]; exact hx⟩
  obtain ⟨z₀, hz₀, ez₀⟩ := hL.surj (hs ⟨v, hv, rfl⟩)
  have hz₀T : z₀ ∈ H \ T := ⟨hz₀, fun h => hoff _ ⟨v, hv, rfl⟩ (by rw [← ez₀]; exact (hT z₀ hz₀).1 h)⟩
  have hopen : IsOpen (H \ T) := by
    have h1 : H \ T = H ∩ l.liftMap ⁻¹' ((fun p => pt (Complex.exp p)) ⁻¹' Kᶜ) := by
      ext z
      exact ⟨fun h => ⟨h.1, fun h' => h.2 ((hT z h.1).2 h')⟩, fun h => ⟨h.1, fun h' => h.2 ((hT z h.1).1 h')⟩⟩
    rw [h1]
    exact hL.diff.continuousOn.isOpen_inter_preimage N1_1.isOpen_H
      (W.closed.isOpen_compl.preimage (OnePoint.continuous_coe.comp Complex.continuous_exp))
  set U := connectedComponentIn (H \ T) z₀ with hU
  have hUs : U ⊆ H \ T := connectedComponentIn_subset _ _
  have hUH : U ⊆ H := fun z hz => (hUs hz).1
  refine ⟨z₀, hz₀T, ?_⟩
  refine clopen_same (S := points l.dom \ (fun p => pt (Complex.exp p)) ⁻¹' K) ((cel_pre hD).image _ ((R.diff.mono (cel_strip hD)).continuousOn))
    (isPreconnected_connectedComponentIn.image _ (hL.diff.continuousOn.mono hUH))
    (QuantumZipper.CA.isOpen_image_of_injOn' (open_cel hD) (R.diff.mono (cel_strip hD)) (R.inj.mono (cel_strip hD)))
    (QuantumZipper.CA.isOpen_image_of_injOn' hopen.connectedComponentIn (hL.diff.mono hUH) (hc.2.injOn.mono hUH))
    (fun p hp => ⟨hs hp, hoff p hp⟩) ?_ (fun p hp => lim_in R W hsm hD hp.1 (hgap hp.2.1) hp.2.2) ?_ ?_
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨hL.maps (hUH hz), fun h => (hUs hz).2 ((hT z (hUH hz)).2 h)⟩
  · rintro p ⟨hp, hpd, hpp⟩
    obtain ⟨z, hz, rfl⟩ := hL.surj hpd
    have h1 : ContinuousWithinAt (Function.invFunOn l.liftMap QuantumZipper.H) (l.liftMap '' U) (l.liftMap z) :=
      (hi _ hpd).mono (by rintro _ ⟨w, hw, rfl⟩; exact hL.maps (hUH hw))
    have h2 := h1.mem_closure_image hp
    rw [hinv z hz, image_image] at h2
    have h3 : z ∈ closure U := closure_mono (by rintro _ ⟨w, hw, rfl⟩; show Function.invFunOn l.liftMap QuantumZipper.H (l.liftMap w) ∈ U; rw [hinv w (hUH hw)]; exact hw) h2
    exact ⟨z, N78_Mym.comp_closed' ⟨z₀, hz₀T, hU⟩ h3 ⟨hz, fun h => hpp ((hT z hz).1 h)⟩, rfl⟩
  · exact ⟨Φ v, ⟨v, hv, rfl⟩, z₀, mem_connectedComponentIn hz₀T, ez₀⟩

end Read
end IGBlueprint.Lib.N78_Myx
