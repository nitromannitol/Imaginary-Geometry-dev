import IGBlueprint.Lib.N78_MyxStp
import IGBlueprint.Lib.N78_MyxRdg
import IGBlueprint.Lib.N78_MtoGeo

/-!
# Node 78.1, `ChamberStep` of `cx_mass`: the tip and the exit

`tip_place`: a stopped line which is alive belongs to a moving first path, and its end is the tip of the stub in the open lens. `tip_free`: the tip is on neither wall.
`exit_far`: the exit of the lens is not read in the strip before the outer edge.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N78_Myx
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib IGBlueprint.E3 IGBlueprint.Lib.N78_Mxf IGBlueprint.Lib.N78_Mxy
open IGBlueprint.Lib.N78_Mxh (Rd Gd)
open IGBlueprint.Lib.N78_FlfFin (Fine)
open IGBlueprint.Lib.N29_7Fin (LiftOK)
open IGBlueprint.Lib.N77_5FinFst.Len (Clk ex ex_mid exists_clk)
open IGBlueprint.Lib.N78_Mym (cel)

attribute [-instance] IGBlueprint.curveTopology

/-- The lines of the trial with the paths `F` (held), `M` (moving). -/
abbrev heldP (x : DirectedPair) (j : Bool) : Passage := heldLift (pr x j)
abbrev moveP (x : DirectedPair) (j : Bool) : Passage := relativeLift (heldLift (pr x j)) (pr x (!j))

variable {p : PairParameters} {s : ℝ} {j : Bool} {x : DirectedPair} {I : AnnularCut}

/-- The tip of the stub is a point of the first path. -/
theorem stub_end (hg : Gd p s j x) (hst : I.stub = orderedPrefix x.1 s) : I.stub.finish ∈ x.1.trace := by
  obtain ⟨ca, -⟩ := N77_2Fin.cuts_of_ordered hg.lifts
  obtain ⟨hgm, -⟩ := N78_OlfFin.clock_of ca hg.lifts.1
  have h1 : (coordinateRay x.1).capTime x.1 s ∈ x.1.times (pt ((coordinateRay x.1).η s)) := by
    rw [show x.1.times _ = _ from hg.tip]; rfl
  rw [hst, show (orderedPrefix x.1 s).finish = _ from N27_1.PrefixState.finish_prefixTo hgm.2.1 s]
  exact ⟨_, h1.1, h1.2⟩

/-- A point of a line is read on its path. -/
theorem line_tr {X : Curve} {b : Passage} (h : b.lifts X) (t : ℝ) : pt (Complex.exp (b.pos t)) ∈ X.trace := by
  obtain ⟨r, hr, rfl⟩ := N29_5Fin.exists_lt t
  rw [N78_Mxi.lifts_trace h, ← ex_mid hr]
  exact mem_image_of_mem _ (Ioo_subset_Icc_self hr)

section Read
variable {A B : Curve} {D₀ : Chamber} {Φ : ℂ → ℂ} {β : ℝ → ℂ} {θ : ℝ → ℝ} {dm : Set ℝ} {y : ℝ → ℝ} {τ u₀ : ℝ}
variable (R : Rd I A B (!j) (heldP x j).pos (moveP x j).pos Φ β θ dm y τ)
include R

/-- The tip of the stub is on neither wall. -/
theorem tip_free (hg : Gd p s j x) (hst : I.stub = orderedPrefix x.1 s) (h2 : (!j) = false) :
    (moveP x j).pos τ ∉ range (heldP x j).pos ∪ range ((heldP x j).translate 1).pos := by
  have e := (R.tip h2).2.2.2
  have hj : j = true := by cases j <;> simp_all
  subst hj
  have hoff : I.stub.finish ∉ x.2.trace := by rw [hst]; exact hg.off
  have hO := hg.ord
  rintro (⟨t, ht⟩ | ⟨t, ht⟩)
  · refine hoff ?_
    rw [e, ← ht]; exact line_tr hO.1 t
  · refine hoff ?_
    rw [e, ← ht]
    have h1 : Complex.exp (((heldP x true).translate 1).pos t) = Complex.exp ((heldP x true).pos t) := by
      show Complex.exp (deck 1 ((heldP x true).pos t)) = _
      exact N78_FlfFin.exp_deck 1 _
    rw [h1]; exact line_tr hO.1 t

variable {l : Lens}

/-- **A stopped line which is alive**: the first path moves, and the end of the line is the tip of the stub. -/
theorem tip_place (hg : Gd p s j x) (hst : I.stub = orderedPrefix x.1 s) (hl : l.incident (heldP x j) ((heldP x j).translate 1)) (hL : LiftOK l)
    {S : PrefixStop} {X : Curve} {E : Set Sph} (hal : Stop.alive (some S) E X) (hf : TipFits l I.stub (some S) X) :
    (!j) = false ∧ ∃ z ∈ H, pt z = (Stop.head (some S) X).finish ∧ l.liftMap z = (moveP x j).pos τ := by
  have hO := hg.ord
  obtain ⟨z, hz, e1, e2⟩ := tip_at hl.1 hal hf
  have hjf : (!j) = false := by
    by_contra hne
    have hj : j = false := by cases j <;> simp_all
    subst hj
    have h1 := stub_end hg hst
    rw [← e2] at h1
    exact disjoint_left.1 (N78_Mxi.phys_off hO hl) ⟨_, ⟨_, hL.maps hz, rfl⟩, rfl⟩ h1
  refine ⟨hjf, z, hz, e1, ?_⟩
  have h3 := OnePoint.coe_injective (e2.trans (R.tip hjf).2.2.2)
  obtain ⟨n, h4⟩ := N78_FlfFin.deck_of_exp h3
  have h5 : l.liftMap z ∈ N77_5Second.gap (heldP x j) ((heldP x j).translate 1) := N77_1Fin.Lin.dom_sub hl (hL.maps hz)
  rw [h4] at h5 ⊢
  rw [N78_Mym.one_turn (P := heldP x j) (Q := moveP x j) (N77_2Fin.core_of_ordered hO) h5, N78_FlfFin.deck_zero]

/-- **The exit of the lens is not read in the strip before the outer edge.** -/
theorem exit_far (hg : Gd p s j x) (hD : D₀ ∈ I.disks A (!j)) (V : Lst β D₀ u₀) {s' t' : ℝ} (Hh : Hol (heldP x j) (moveP x j) Φ D₀ l s' t') {a : ℝ}
    (hin : ∀ t ∈ Ico 0 a, (pr x (!j)).run t ∈ I.outer.region) (hoff : ∀ t ∈ Icc a 1, (pr x (!j)).run t ∉ I.outer.region) {v : ℂ} (hv : v.re ∈ Ico 0 I.modulus) :
    I.logPoint v ≠ look l pole := by
  intro h
  have hO := hg.ord
  have e1 : look l pole = ex (moveP x j) t' := by
    rw [look, ite_eq_left (show pole ∈ closure half from N17_2Chart.pole_mem)]
    show expPacked l.exit = _
    rw [Hh.span.exit]
  have h1 : ex (moveP x j) t' ∈ I.outer.region := by rw [← e1, ← h]; exact N79_1Gwg.left_outer R.marked hv
  have h2 := N78_Mxi.past_in hO.2.1 hin hoff Hh.span.t1 h1
  obtain ⟨φ, ψ, hc⟩ := exists_clk hO.2.1
  have hcl : IsClosed (ex (moveP x j) '' Icc 0 t') := by
    have hs : Icc 0 t' ⊆ unitInterval := Icc_subset_Icc_right Hh.span.t1.2
    have h3 : ContinuousOn (ex (moveP x j)) (Icc 0 t') :=
      (((N17_2Window.continuous_run (pr x (!j))).comp_continuousOn hc.cφ).mono hs).congr fun t ht => (hc.run t (hs ht)).symm
    exact (isCompact_Icc.image_of_continuousOn h3).isClosed
  have hm1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have h4 : ∀ᶠ u in 𝓝[<] (1:ℝ), I.logPoint (β u) ∈ ex (moveP x j) '' Icc 0 t' := by
    have h0 : max u₀ 0 < 1 := max_lt V.one zero_lt_one
    filter_upwards [Ioo_mem_nhdsLT h0] with u hu
    have hu0 : 0 < u := (le_max_right _ _).trans_lt hu.1
    have hu1 : u₀ < u := (le_max_left _ _).trans_lt hu.1
    have hud := R.most u ⟨hu0, hu.2⟩
    obtain ⟨hF, e⟩ := R.move u hud
    obtain ⟨r, hr, er⟩ := N29_5Fin.exists_lt (y u)
    refine ⟨r, ⟨hr.1.le, (last_exit R hD V Hh ⟨hu1.le, hu.2.le⟩ hud hr er).1⟩, ?_⟩
    rw [ex_mid hr, er, ← e, R.exp _ hF, N78_FlfFin.pt_value hF.2.2]
  have h5 : Tendsto (fun u => I.logPoint (β u)) (𝓝[<] (1:ℝ)) (𝓝 (I.logPoint (β 1))) := by
    have hre : ∀ u ∈ Ioc (0:ℝ) 1, (β u).re ∈ Icc 0 I.modulus := fun u hu => by
      rcases eq_or_ne u 1 with rfl | hu1
      · rw [end_re R]; exact ⟨R.marked.2.2.2.1.le, le_rfl⟩
      · exact (R.move u (R.most u ⟨hu.1, hu.2.lt_of_ne hu1⟩)).1.1
    have h6 : ContinuousWithinAt (fun u => I.logPoint (β u)) (Ioc 0 1) 1 :=
      (N78_LshFin.logPoint_cont I R.marked).comp (R.bcont.mono Ioc_subset_Icc_self) hre 1 ⟨zero_lt_one, le_rfl⟩
    exact h6.tendsto.mono_left (nhdsWithin_le_iff.2 (mem_of_superset (Ioo_mem_nhdsLT zero_lt_one) Ioo_subset_Ioc_self))
  exact N79_1Gwg.outer_off R.marked (end_re R) (h2 (hcl.mem_of_tendsto h5 h4))

end Read
end IGBlueprint.Lib.N78_Myx
