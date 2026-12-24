import IGBlueprint.Lib.N78_MymLen
import IGBlueprint.Lib.N78_MhgGeo
import IGBlueprint.Lib.N78_MxiLns

/-!
# Node 78.1, `ChamberStep` of `cx_mass`: the last chamber lies in the lens of the arrival, and is entered at the entry or at the tip

`Lst`: the moving crossing in the last chamber, from the entrance to the end. `last_sub`: if the end is read in the physical lens `l`, then the whole chamber
is read in `l`. `last_ends`: the entrance is the entry of `l`, or the tip of the stub in `l`, or the origin.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N78_Myx
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib
open IGBlueprint.Lib.N29_5Fin (lineArc lt lt_strictMono lineArc_zero)
open IGBlueprint.Lib.N78_FlfFin (Fine)
open IGBlueprint.Lib.N77_5Second (Triple Span gap)
open IGBlueprint.Lib.N78_Mxh (Rd)
open IGBlueprint.Lib.N78_Mym (cel cel_closure cel_strip cel_pre cel_mem cel_re in_gap cel_near comp_closed' beta_mem beta_inj)

attribute [-instance] IGBlueprint.curveTopology

variable {P Q : Passage} {I : AnnularCut} {A B : Curve} {second : Bool} {D₀ : Chamber} {Φ : ℂ → ℂ} {β : ℝ → ℂ} {θ : ℝ → ℝ} {dm : Set ℝ} {y : ℝ → ℝ} {τ u₀ : ℝ}

/-- The moving crossing in the last chamber. -/
structure Lst (β : ℝ → ℂ) (D₀ : Chamber) (u₀ : ℝ) : Prop where
  zero : 0 ≤ u₀
  one : u₀ < 1
  enter : pt (β u₀) = D₀.enter
  stay : ∀ u ∈ Icc u₀ 1, pt (β u) ∈ closure D₀.U
  near : ∀ᶠ u in 𝓝[<] (1:ℝ), β u ∈ cel D₀

section Read
variable (R : Rd I A B second P.pos Q.pos Φ β θ dm y τ)
include R

theorem end_re : (β 1).re = I.modulus := by
  have m1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have o := R.ord
  have hf : B.finish ∈ I.oneEdge := by cases second; exacts [(o.1 false).2.2.1, (o.1 true).2.2.1]
  obtain ⟨z, hz, e⟩ := hf
  have h := R.ride.run 1 m1
  rw [R.ride.one] at h
  rw [← OnePoint.coe_injective (e.trans h)]; exact hz

theorem exists_last (hD : D₀ ∈ I.disks A second) (hl : (closure D₀.U ∩ I.oneEdge).Nonempty) : ∃ u₀, Lst β D₀ u₀ := by
  have hI := R.marked
  have o := R.ord
  have hm : 0 < I.modulus := hI.2.2.2.1
  have m1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have pcont : Continuous pt := OnePoint.continuous_coe
  obtain ⟨hcomp, -, hgap, hent, -⟩ := id hD
  obtain ⟨hent2, hent3⟩ := IGBlueprint.PassesProof.passes_at I hI R.sep A B second o D₀.enter hent
  obtain ⟨F, h₀, h₁, b, c, a₀, a₁, RR⟩ := N78_Mpq.exists_fr I hI R.sep A B second o
  have off := N78_Mub.finish_off hI o
  obtain ⟨ta, tb⟩ := N17_2Step.firstTime_spec hent2
  have lt1 : B.firstTime {D₀.enter} < 1 := lt_of_le_of_ne ta.2 fun h => hent3 (by
    rw [← tb, h]; show B.finish ∈ _; cases second; exacts [(o.1 false).2.2.1, (o.1 true).2.2.1])
  obtain ⟨u₀, hu₀, e₀⟩ := R.ride.onto ta
  have u1 : u₀ < 1 := lt_of_le_of_ne hu₀.2 fun h => by rw [h, R.ride.one] at e₀; exact lt1.ne e₀.symm
  have stay : ∀ u ∈ Icc u₀ 1, pt (β u) ∈ closure D₀.U := fun u hu => by
    have hu' : u ∈ Icc (0:ℝ) 1 := ⟨hu₀.1.trans hu.1, hu.2⟩
    rw [← R.ride.run u hu']
    exact N78_Mub.Fr.last_in RR hm off hD hl hent2 hent3 _ ⟨e₀.symm.le.trans (R.ride.mono.monotoneOn hu₀ hu' hu.1), (R.ride.maps hu').2⟩
  have cW : IsClosed ((I.pieces A second).1.trace ∪ (I.pieces A second).2.trace) :=
    ((isCompact_Icc.image (N17_2Window.continuous_run _)).isClosed).union (isCompact_Icc.image (N17_2Window.continuous_run _)).isClosed
  have e1 : pt (β 1) = B.finish := by rw [← R.ride.run 1 m1, R.ride.one]; rfl
  have hc1 := R.bcont 1 m1
  have h1 : ∀ᶠ u in 𝓝[Icc 0 1] (1:ℝ), pt (β u) ∈ ((I.pieces A second).1.trace ∪ (I.pieces A second).2.trace)ᶜ :=
    (pcont.continuousAt.comp_continuousWithinAt hc1).eventually (cW.isOpen_compl.mem_nhds (by show pt (β 1) ∈ _; rw [e1]; exact off))
  have h2 : ∀ᶠ u in 𝓝[Icc 0 1] (1:ℝ), 0 < (β u).re :=
    (Complex.continuous_re.continuousAt.comp_continuousWithinAt hc1).eventually (lt_mem_nhds (by show 0 < (β 1).re; rw [end_re R]; exact hm))
  have hle : 𝓝[<] (1:ℝ) ≤ 𝓝[Icc 0 1] (1:ℝ) := by
    rw [← nhdsWithin_Ioo_eq_nhdsLT zero_lt_one]
    exact nhdsWithin_mono _ Ioo_subset_Icc_self
  refine ⟨u₀, hu₀.1, u1, ?_, stay, ?_⟩
  · rw [← R.ride.run u₀ hu₀, e₀]; exact tb
  · filter_upwards [hle (h1.and h2), Ioo_mem_nhdsLT u1] with v hv hv'
    have hv3 : v ∈ Ico (0:ℝ) 1 := ⟨hu₀.1.trans hv'.1.le, hv'.2⟩
    have hcl := (cel_closure hD).1 (stay v ⟨hv'.1.le, hv'.2.le⟩)
    exact cel_mem hD hcl ⟨hv.2, lt_of_le_of_ne (cel_re hD hcl).2 (R.edge v hv3)⟩ hv.1

/-- **The last chamber is in the lens of the arrival.** -/
theorem last_sub {F M : Curve} (hO : orderedLifts P Q (F, M)) (hD : D₀ ∈ I.disks A second) (V : Lst β D₀ u₀) {l : Lens} (hl : l.incident P (P.translate 1))
    (hp : I.logPoint (β 1) ∈ pt '' l.physical) : Φ '' cel D₀ ⊆ points l.dom := by
  have m1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hm : 0 < I.modulus := R.marked.2.2.2.1
  obtain ⟨-, -, hpp⟩ := N77_5Second.triple_of hO
  have hop : IsOpen (pt '' l.physical) := by
    refine OnePoint.isOpenEmbedding_coe.isOpenMap _ ?_
    obtain ⟨z, -, e⟩ := N78_Mxi.comp hO hl
    rw [e]
    refine IsOpen.connectedComponentIn ?_
    have := (N77_5Second.triple_of hO).1
    have hs : P.slitRegion = pt ⁻¹' F.traceᶜ := by ext z; exact N78_Mxi.mem_slit hO
    rw [hs]
    exact (isCompact_Icc.image (N17_2Window.continuous_run F)).isClosed.isOpen_compl.preimage OnePoint.continuous_coe
  have hre : ∀ u ∈ Icc u₀ 1, (β u).re ∈ Icc 0 I.modulus := fun u hu => cel_re hD ((cel_closure hD).1 (V.stay u hu))
  have hct : Tendsto (fun u => I.logPoint (β u)) (𝓝[<] (1:ℝ)) (𝓝 (I.logPoint (β 1))) := by
    refine (N78_LshFin.logPoint_cont I R.marked (β 1) (hre 1 ⟨V.one.le, le_rfl⟩)).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · refine (R.bcont 1 m1).tendsto.mono_left ?_
      rw [← nhdsWithin_Ioo_eq_nhdsLT zero_lt_one]
      exact nhdsWithin_mono _ Ioo_subset_Icc_self
    · filter_upwards [Ioo_mem_nhdsLT V.one] with v hv using hre v ⟨hv.1.le, hv.2.le⟩
  obtain ⟨u, ⟨w, ⟨v, hv, rfl⟩, ew⟩, hu⟩ := ((hct.eventually (hop.mem_nhds hp)).and V.near).exists
  have hF := N78_FlfFin.open_fine R.marked (cel_strip hD hu)
  have e1 : Complex.exp (Φ (β u)) = Complex.exp v := by rw [R.exp _ hF, ← ew]; rfl
  obtain ⟨z, hz, ez⟩ := id hl.2.1
  have hvg : v ∈ gap P (P.translate 1) := by rw [ez] at hv; exact connectedComponentIn_subset _ _ hv
  have e2 : Φ (β u) = v := hpp.2.2.2.1.injOn (in_gap R hD hu) hvg e1
  have hc : IsPreconnected (Φ '' cel D₀) := (cel_pre hD).image _ ((R.diff.mono (cel_strip hD)).continuousOn)
  rw [ez] at hv ⊢
  rw [connectedComponentIn_eq hv]
  refine hc.subset_connectedComponentIn ⟨_, hu, e2⟩ ?_
  rintro _ ⟨w, hw, rfl⟩
  exact in_gap R hD hw

variable {l : Lens} {s' t' : ℝ}

/-- The last chamber `D₀` read in the lens `l`; `[s', t']` is the time of the moving line in the lens. -/
structure Hol (P Q : Passage) (Φ : ℂ → ℂ) (D₀ : Chamber) (l : Lens) (s' t' : ℝ) : Prop where
  trip : Triple P Q (P.translate 1)
  above : N29_1.Above P.pos (P.translate 1).pos
  inc : l.incident P (P.translate 1)
  crs : l.crosses Q.packedLine
  span : Span l Q s' t'
  sub : Φ '' cel D₀ ⊆ points l.dom

omit R in
theorem exists_hol {F M : Curve} (hO : orderedLifts P Q (F, M)) (hl : l.incident P (P.translate 1)) (hs : Φ '' cel D₀ ⊆ points l.dom) :
    ∃ s' t', Hol P Q Φ D₀ l s' t' := by
  obtain ⟨T, hac, hp⟩ := N77_5Second.triple_of hO
  obtain ⟨-, -, s, t, h⟩ := N78_Mxi.spans hO hl
  exact ⟨s, t, T, hac, hl, hp.2.2.2.2.2.1 l hl, h, hs⟩

/-- In the last chamber the moving line is in the closed lens. -/
theorem in_span (hD : D₀ ∈ I.disks A second) (V : Lst β D₀ u₀) (H : Hol P Q Φ D₀ l s' t') {u : ℝ} (hu : u ∈ Icc u₀ 1) (hud : u ∈ dm) {r : ℝ}
    (hr : r ∈ Ioo (0:ℝ) 1) (e : lt r = y u) : r ∈ Icc s' t' ∧ Q.pos (y u) ∈ closure (points l.dom) := by
  obtain ⟨hF, e1⟩ := R.move u hud
  have h1 : Q.pos (y u) ∈ closure (points l.dom) := by
    rw [← e1]
    exact closure_mono H.sub (cel_near R hD ((cel_closure hD).1 (V.stay u hu)) hF)
  refine ⟨N77_5Second.mem_span H.trip.hb H.span H.crs (Ioo_subset_Icc_self hr) ?_, h1⟩
  rw [N77_5Second.arc_mid hr, e]
  exact N77_5Second.mem_closure_packed.2 h1

theorem at_end (hD : D₀ ∈ I.disks A second) (V : Lst β D₀ u₀) (H : Hol P Q Φ D₀ l s' t') (hud : u₀ ∈ dm)
    (hne : second = false → D₀.enter ≠ I.start false) : packed (Q.pos (y u₀)) = l.entry ∨ packed (Q.pos (y u₀)) = l.exit := by
  obtain ⟨hF, e1⟩ := R.move u₀ hud
  have hu1 := R.sub hud
  obtain ⟨c1, c2⟩ := R.con _ hF (R.edge u₀ hu1) (by rw [V.enter]; exact hD.2.2.2.1) (beta_mem R (Ico_subset_Icc_self hu1)) (by rw [V.enter]; exact hne)
  rw [e1] at c1 c2
  obtain ⟨r, hr, er⟩ := N29_5Fin.exists_lt (y u₀)
  exact N34_4.pinch_is_end l P (P.translate 1) H.trip.ha H.trip.hc H.inc H.above _ (in_span R hD V H ⟨le_rfl, V.one.le⟩ hud hr er).2 c1 c2

/-- **The entrance of the last chamber**: the entry of the lens, or the tip of the stub in the lens, or the origin. -/
theorem last_ends (hD : D₀ ∈ I.disks A second) (V : Lst β D₀ u₀) (H : Hol P Q Φ D₀ l s' t')
    (hoff : second = false → Q.pos τ ∉ range P.pos ∪ range (P.translate 1).pos) :
    (u₀ ∈ dm ∧ packed (Φ (β u₀)) = l.entry ∧ (second = false → ∀ r ∈ Ioo (0:ℝ) 1, lt r = τ → r ≤ s')) ∨
      (second = false ∧ u₀ = 0 ∧ u₀ ∈ dm ∧ y u₀ = τ ∧ D₀.enter = I.start false ∧ Q.pos τ ∈ points l.dom) ∨
        (second = true ∧ u₀ = 0 ∧ I.logPoint (β u₀) = pt 0 ∧ l.entry = pt (-1)) := by
  have arc : ∀ {u r : ℝ}, r ∈ Ioo (0:ℝ) 1 → lt r = y u → packed (Q.pos (y u)) = pt (lineArc Q.pos r) := fun hr e => by
    rw [N77_5Second.arc_mid hr, e]
  have h1 := V.one
  have h2 := V.zero
  obtain ⟨um, hmid⟩ : ∃ um, um = (u₀ + 1) / 2 := ⟨_, rfl⟩
  have m1 : um ∈ Icc u₀ 1 := ⟨by linarith, by linarith⟩
  have m2 : um ∈ dm := R.most _ ⟨by linarith, by linarith⟩
  have m3 : u₀ < um := by linarith
  obtain ⟨rm, hrm, erm⟩ := N29_5Fin.exists_lt (y um)
  have hrs := (in_span R hD V H m1 m2 hrm erm).1
  have me : u₀ ∈ Icc u₀ 1 := ⟨le_rfl, h1.le⟩
  by_cases de : u₀ ∈ dm
  · obtain ⟨hF, e1⟩ := R.move u₀ de
    by_cases hst : second = false ∧ D₀.enter = I.start false
    · right; left
      obtain ⟨g2, he⟩ := hst
      obtain ⟨z0, z1, z2, -⟩ := R.tip g2
      have h0 : u₀ = 0 := by
        refine beta_inj R ⟨h2, h1.le⟩ ⟨le_rfl, zero_le_one⟩ (OnePoint.coe_injective ((V.enter.trans he).trans ?_))
        rw [z2]; rfl
      have hy : y u₀ = τ := by rw [h0]; exact z1
      refine ⟨g2, h0, de, hy, he, ?_⟩
      obtain ⟨r, hr, er⟩ := N29_5Fin.exists_lt (y u₀)
      have h3 := (in_span R hD V H me de hr er).2
      rw [hy] at h3
      exact comp_closed' H.inc.2.1 h3 (N77_5Second.mem_gap H.trip (hoff g2))
    · left
      have hne : second = false → D₀.enter ≠ I.start false := fun h e => hst ⟨h, e⟩
      obtain ⟨re, hre, ere⟩ := N29_5Fin.exists_lt (y u₀)
      have hlt : re < rm := (lt_strictMono.lt_iff_lt hre hrm).1 (by rw [ere, erm]; exact R.ymono de m2 m3)
      have hen : packed (Q.pos (y u₀)) = l.entry := by
        rcases at_end R hD V H de hne with h | h
        · exact h
        · rw [arc hre ere, H.span.exit] at h
          have := N77_5Second.arc_inj H.trip.hb (Ioo_subset_Icc_self hre) H.span.t1 h
          rw [this] at hlt
          exact absurd hrs.2 (not_le.2 hlt)
      refine ⟨de, by rw [e1]; exact hen, fun h r hr er => ?_⟩
      rw [arc hre ere, H.span.entry] at hen
      have h5 := N77_5Second.arc_inj H.trip.hb (Ioo_subset_Icc_self hre) H.span.s0 hen
      obtain ⟨z0, z1, -⟩ := R.tip h
      rw [← h5]
      refine (lt_strictMono.le_iff_le hr hre).1 ?_
      rw [er, ere, ← z1]
      exact R.ymono.monotoneOn z0 de h2
  · right; right
    have h0 : u₀ = 0 := by
      by_contra h
      exact de (R.most u₀ ⟨lt_of_le_of_ne h2 (Ne.symm h), h1⟩)
    obtain ⟨g2, h3, h4⟩ := R.zero (h0 ▸ de)
    refine ⟨g2, h0, by rw [h0]; exact h3, ?_⟩
    have hs0 : s' = 0 := by
      by_contra h
      have h5 : s' ∈ Ioo (0:ℝ) 1 := ⟨lt_of_le_of_ne H.span.s0.1 (Ne.symm h), H.span.lt.trans_le H.span.t1.2⟩
      obtain ⟨u, hu, hlt⟩ := h4 (lt s')
      obtain ⟨r, hr, er⟩ := N29_5Fin.exists_lt (y u)
      have h7 := (in_span R hD V H (u := u) ⟨by rw [h0]; exact (R.sub hu).1, (R.sub hu).2.le⟩ hu hr er).1.1
      exact not_lt.2 h7 ((lt_strictMono.lt_iff_lt hr h5).1 (by rw [er]; exact hlt))
    rw [H.span.entry, hs0, lineArc_zero]

/-- After the chamber: the exit of the lens is on the moving line at a time after every time of the chamber. -/
theorem last_exit (hD : D₀ ∈ I.disks A second) (V : Lst β D₀ u₀) (H : Hol P Q Φ D₀ l s' t') {u : ℝ} (hu : u ∈ Icc u₀ 1) (hud : u ∈ dm) {r : ℝ}
    (hr : r ∈ Ioo (0:ℝ) 1) (e : lt r = y u) : r ≤ t' ∧ l.exit = pt (lineArc Q.pos t') :=
  ⟨(in_span R hD V H hu hud hr e).1.2, H.span.exit⟩

end Read
end IGBlueprint.Lib.N78_Myx
