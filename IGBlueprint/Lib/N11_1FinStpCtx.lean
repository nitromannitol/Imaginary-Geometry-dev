import IGBlueprint.Lib.N11_1FinStpOk
import IGBlueprint.Lib.N11_1FinStpRun
import IGBlueprint.Lib.N11_1FinStpHit
import IGBlueprint.Lib.N5_4FinArg

/-! # Node 11.1, `Step`: two stages with a common trace

`Ctx`: the stages `A t` have at the times `Θ t` the common trace `P`, and land at the common point `x`. `twin` is the
twin of the restarted experiments. -/

set_option autoImplicit false
noncomputable section

open Set Metric Filter Topology Complex
open scoped NNReal ENNReal
open InteractingSLE hiding isMapOut_mapOut
open InteractingSLE.ConformalImage InteractingSLE.Sec7 InteractingSLE.HalfPlaneSep
open QuantumZipper (H Hbar fwdHull fwdMap fwdMapInv logDerivFwd)
open scoped Classical
open IGBlueprint.Lib.N4_1Chain

namespace IGBlueprint.Lib.N11_1FinStpLeg

open IGBlueprint.Lib.N11_1FinDefs IGBlueprint.Lib.N11_1FinOne IGBlueprint.Lib.N11_1FinStpBase
open IGBlueprint.Lib.N11_1FinStpHull IGBlueprint.Lib.N11_1FinStpRim IGBlueprint.Lib.N11_1FinStpDefs
open IGBlueprint.Lib.N11_1FinStpHit

variable {k : ℝ} {s : Twin} {A A₁ : Bool → Stage} {Θ : Bool → ℝ≥0} {P : Set ℂ} {l r x : ℝ}

structure Ctx (k : ℝ) (s : Twin) (A : Bool → Stage) (Θ : Bool → ℝ≥0) (P : Set ℂ) (l r x : ℝ) : Prop where
  ok : s.Ok k
  nice : ∀ t, Nice k (s.w t) (A t)
  lands : ∀ t, Lands s t (A t) (Θ t) x
  tr : ∀ t, s.E t '' P = (A t).track (Θ t)
  sub : P ⊆ s.dom
  blob : Blob P l r

/-- The image of the tip in the common coordinate. -/
def pt0 (P : Set ℂ) (l r x : ℝ) : ℝ := if 0 < x then hi (Kc P) r else lo (Kc P) l

def twin (s : Twin) (A : Bool → Stage) (Θ : Bool → ℝ≥0) (P : Set ℂ) (l r x : ℝ) : Twin :=
  next s P l r (pt0 P l r x) (fun t => (A t).reword (s.w t) (Θ t)) (fun t => (A t).W (Θ t))
    fun t z => (logDerivFwd (A t).toDrive.realDriver (Θ t) z).im

theorem closure_of_free {K : Set ℂ} {q : ℝ} (h : IsFree K q) : (q : ℂ) ∉ closure K := fun hc => by
  obtain ⟨ρ, hρ, hd⟩ := h
  obtain ⟨z, hz, hz'⟩ := Metric.mem_closure_iff.1 hc ρ hρ
  exact disjoint_left.1 hd (by rwa [mem_ball, dist_comm]) hz

namespace Ctx

variable (h : Ctx k s A Θ P l r x)
include h

theorem run (t : Bool) : Run k (s.w t) (A t) (Θ t) (s.b t l) (s.b t r) :=
  ⟨h.nice t, (h.lands t).pos, (h.lands t).lt, h.tr t ▸ N11_1FinStpLeg.blob h.ok h.blob h.sub t⟩

theorem hull (t : Bool) : Kt s P t = fwdHull (A t).toDrive.realDriver (Θ t) := by
  rw [(h.run t).hullT, ← h.tr t]

theorem mapOut_eq (t : Bool) {z : ℂ} (hz : z ∈ H \ Kt s P t) :
    mapOut (Kt s P t) z = fwdMap (A t).toDrive.realDriver (Θ t) z + (A t).W (Θ t) := by
  rw [h.hull t] at hz ⊢
  rw [mapOut_fwdHull (h.run t).contD (h.run t).zeroD (Θ t).coe_nonneg hz, driver_T]

theorem x_sub : x ∈ s.G := (h.lands false).mem

theorem x_ne : x ≠ 0 := by
  rintro rfl
  exact (h.lands false).far (mem_ordConnectedComponent.2 (by simpa using h.ok.zero))

theorem mem_iff {t : Bool} {z : ℂ} (hz : z ∈ s.dom) : z ∈ P ↔ s.E t z ∈ (A t).track (Θ t) := by
  rw [← h.tr t]
  refine ⟨fun hh => ⟨z, hh, rfl⟩, ?_⟩
  rintro ⟨y, hy, e⟩
  exact injE h.ok (h.sub hy) hz e ▸ hy

theorem zero_P : ((0 : ℝ) : ℂ) ∈ P := by
  have h0 : ((0 : ℝ) : ℂ) ∈ s.dom := by simpa using zero_mem h.ok
  rw [h.mem_iff (t := false) h0, ofReal_zero, E_zero h.ok]
  simpa using (h.run false).zero_mem

theorem x_P : (x : ℂ) ∈ P := by
  rw [h.mem_iff (t := false) (Or.inr ⟨x, h.x_sub, rfl⟩), E_real]
  exact ⟨Θ false, ⟨zero_le, le_rfl⟩, (h.lands false).hit⟩

/-- The tip is an extreme point, on the side of `x`. -/
theorem tip (t : Bool) : (0 < x ∧ x = r ∧ (A t).W (Θ t) = hi (Kt s P t) (s.b t r)) ∨
    (x < 0 ∧ x = l ∧ (A t).W (Θ t) = lo (Kt s P t) (s.b t l)) := by
  have e : fillH ((A t).track (Θ t)) = Kt s P t := by rw [← h.tr t]
  have h1 := (h.run t).tip_eq (h.lands t).hit
  rw [e] at h1
  have hm := h.ok.mono t
  have h0 := h.ok.base t
  rcases h1 with ⟨h2, h3, h4⟩ | ⟨h2, h3, h4⟩
  · refine Or.inl ⟨?_, hm.injOn h.x_sub (rG h.blob h.sub) h3, h4.symm⟩
    rw [← h0] at h2; exact (hm.lt_iff_lt h.ok.zero h.x_sub).1 h2
  · refine Or.inr ⟨?_, hm.injOn h.x_sub (lG h.blob h.sub) h3, h4.symm⟩
    rw [← h0] at h2; exact (hm.lt_iff_lt h.x_sub h.ok.zero).1 h2

theorem cut : Cut k s P l r (pt0 P l r x) (fun t => (A t).reword (s.w t) (Θ t)) (fun t => (A t).W (Θ t))
    fun t z => (logDerivFwd (A t).toDrive.realDriver (Θ t) z).im where
  ok := h.ok
  blob := h.blob
  sub := h.sub
  mid := fun t q hl hr hq => by
    rw [h.tr t] at hq
    have := (h.run t).not_free hl hr hq
    rwa [← h.tr t] at this
  side := by
    rcases h.tip false with ⟨h1, -, -⟩ | ⟨h1, -, -⟩
    · refine Or.inl ⟨ite_eq_left h1, fun t => ?_⟩
      rcases h.tip t with ⟨-, -, h2⟩ | ⟨h2, -, -⟩
      · exact h2
      · exact absurd h1 h2.not_gt
    · refine Or.inr ⟨ite_eq_right h1.not_gt, fun t => ?_⟩
      rcases h.tip t with ⟨h2, -, -⟩ | ⟨-, -, h2⟩
      · exact absurd h1 h2.not_gt
      · exact h2
  ready := fun t => (h.run t).ready
  out := fun t q hq => by
    have := (h.run t).heights_out hq
    rwa [← h.tr t] at this
  midR := fun t v h0 hv => by
    rw [show Kt s P t = fillH ((A t).track (Θ t)) by rw [← h.tr t]] at hv
    exact (h.run t).heights_mid_right h0 hv
  midL := fun t v h0 hv => by
    rw [show Kt s P t = fillH ((A t).track (Θ t)) by rw [← h.tr t]] at hv
    exact (h.run t).heights_mid_left h0 hv
  lift := fun t => by
    have hW := (h.run t).contD
    have hW0 := (h.run t).zeroD
    have ho : IsOpen (H \ Kt s P t) := (N11_1FinStpLeg.blob h.ok h.blob h.sub t).edge.hull.isOpen
    refine ⟨?_, fun z hz => ?_⟩
    · have h1 := (N37_3.continuousOn_logTerm hW hW0 (Θ t).coe_nonneg).comp
        (QuantumZipper.FwdHolo.differentiableOn_fwdMap hW (Θ t).coe_nonneg).continuousOn
        (QuantumZipper.FwdHolo.mapsTo_fwdMap hW (Θ t).coe_nonneg)
      rw [h.hull t]
      refine h1.congr fun z hz => ?_
      show _ = (logDerivFwd _ _ (fwdMapInv _ _ (fwdMap _ _ z))).im
      have e := N5_4Fin.fwdMapInv_fwdMap hW hW0 (Θ t).coe_nonneg hz
      exact congrArg (fun y => (logDerivFwd (A t).toDrive.realDriver (Θ t) y).im) e.symm
    · have h1 : deriv (mapOut (Kt s P t)) z = exp (logDerivFwd (A t).toDrive.realDriver (Θ t) z) := by
        have hz' := hz
        rw [h.hull t] at hz'
        have h2 := (QuantumZipper.FwdHolo.hasDerivAt_fwdMap hW (Θ t).coe_nonneg hz').add_const ((A t).W (Θ t) : ℂ)
        refine (h2.congr_of_eventuallyEq ?_).deriv
        filter_upwards [ho.mem_nhds hz] with y hy using h.mapOut_eq t hy
      rw [h1]
      exact N4_5X.argOf_exp _
  arg := fun t q hq => by
    rw [h.hull t] at hq
    exact Supp8.BHMean.tendsto_im_logDerivFwd_of_notMem_closure (h.run t).contD (h.run t).zeroD (Θ t).coe_nonneg
      (closure_of_free hq)
  sep := by
    have hx := h.blob.bd x h.x_P
    have h0 := h.blob.bd 0 h.zero_P
    have hfar : ¬ uIcc 0 x ⊆ s.G := fun hh => (h.lands false).far (mem_ordConnectedComponent.2 hh)
    rcases lt_or_gt_of_ne h.x_ne with hx0 | hx0
    · rcases h.ok.gaps x h.x_sub 0 h.ok.zero hx0 with h1 | ⟨m, hm, h1, h2⟩
      · exact absurd (by rwa [uIcc_of_ge hx0.le]) hfar
      · exact ⟨m, hm, hx.1.trans h1.le, h2.le.trans h0.2⟩
    · rcases h.ok.gaps 0 h.ok.zero x h.x_sub hx0 with h1 | ⟨m, hm, h1, h2⟩
      · exact absurd (by rwa [uIcc_of_le hx0.le]) hfar
      · exact ⟨m, hm, h0.1.trans h1.le, h2.le.trans hx.2⟩

theorem twin_ok : (twin s A Θ P l r x).Ok k := h.cut.next_ok

theorem twin_card : (twin s A Θ P l r x).M.card < s.M.card := h.cut.next_card

theorem unzip_facts (t : Bool) : MapsTo ((A t).unzip (Θ t)) H (H \ Kt s P t) ∧
    DifferentiableOn ℂ ((A t).unzip (Θ t)) H ∧ InjOn ((A t).unzip (Θ t)) H := by
  have h1 := InteractingSLE.isConformalBijection_fwdMapInv (h.run t).contD (h.run t).zeroD (Θ t).coe_nonneg
  rw [h.hull t]
  exact ⟨h1.2.mapsTo, h1.1, h1.2.injOn⟩

theorem unzip_mapOut (t : Bool) {z : ℂ} (hz : z ∈ H \ Kt s P t) :
    (A t).unzip (Θ t) (mapOut (Kt s P t) z - (A t).W (Θ t)) = z := by
  rw [h.mapOut_eq t hz, add_sub_cancel_right]
  rw [h.hull t] at hz
  exact N5_4Fin.fwdMapInv_fwdMap (h.run t).contD (h.run t).zeroD (Θ t).coe_nonneg hz

theorem twin_read (t : Bool) (g : HField) : (twin s A Θ P l r x).read k t ((A t).active k g (Θ t)) =
    coordField hWin (fun z => inv (Kc P) (z + pt0 P l r x)) (fun z => Al P l r (z + pt0 P l r x)) (chi k)
      (s.read k t g) := by
  obtain ⟨h1, h2, h3⟩ := h.unzip_facts t
  exact h.cut.next_read (fun z hz => (h1 hz).1) h2 h3 (fun z hz => h.unzip_mapOut t hz)
    (N37_3.continuousOn_logTerm (h.run t).contD (h.run t).zeroD (Θ t).coe_nonneg) g

/-- The twin depends on the histories only. -/
theorem twin_congr (h₁ : Ctx k s A₁ Θ P l r x) (hs : ∀ t, SameTo (Θ t) (A t) (A₁ t)) :
    (∀ t, (A t).reword (s.w t) (Θ t) = (A₁ t).reword (s.w t) (Θ t)) ∧ twin s A Θ P l r x = twin s A₁ Θ P l r x := by
  have hw : ∀ t, (A t).W (Θ t) = (A₁ t).W (Θ t) := fun t => hs t _ le_rfl
  have ht : ∀ t, (A t).track (Θ t) = (A₁ t).track (Θ t) := fun t => (h.tr t).symm.trans (h₁.tr t)
  have hre : ∀ t, (A t).reword (s.w t) (Θ t) = (A₁ t).reword (s.w t) (Θ t) := fun t => by
    have hL : ∀ i, (A t).toDrive.left (s.w t) i (Θ t) = (A₁ t).toDrive.left (s.w t) i (Θ t) := fun i => by
      rcases lt_or_ge ((s.w t).xL i) (s.b t l) with h1 | h1
      · rw [(h.run t).left_high h1, (h₁.run t).left_high h1, ht]
      · rw [(h.run t).left_low h1, (h₁.run t).left_low h1, ht]
    have hR : ∀ i, (A t).toDrive.right (s.w t) i (Θ t) = (A₁ t).toDrive.right (s.w t) i (Θ t) := fun i => by
      rcases lt_or_ge (s.b t r) ((s.w t).xR i) with h1 | h1
      · rw [(h.run t).right_high h1, (h₁.run t).right_high h1, ht]
      · rw [(h.run t).right_low h1, (h₁.run t).right_low h1, ht]
    unfold Stage.reword
    simp only [hL, hR, hw]
  refine ⟨hre, ?_⟩
  have hθ : (fun t z => (logDerivFwd (A t).toDrive.realDriver (Θ t) z).im) =
      fun t z => (logDerivFwd (A₁ t).toDrive.realDriver (Θ t) z).im := by
    funext t z
    have he : EqOn (A t).toDrive.realDriver (A₁ t).toDrive.realDriver (Icc 0 (Θ t)) := fun u hu =>
      hs t _ (Real.toNNReal_le_iff_le_coe.2 hu.2)
    rw [Ito.logDerivFwd_congr_of_eqOn he (Θ t).coe_nonneg le_rfl]
  unfold twin
  rw [hθ, funext hre, funext hw]

end Ctx

end IGBlueprint.Lib.N11_1FinStpLeg
