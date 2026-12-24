import IGBlueprint.Lib.N11_4RokStep
import IGBlueprint.Lib.N11_4RgdRoot
import IGBlueprint.Lib.N11_4ArbStm

/-! # Node 11.4: `ArrPartS` over the corrected part 3

`okStepS` and `halfStepA` are proved, so part 3 is no hypothesis any more. `GoodStepS` is `GoodStepA` with `PlacedS` for `PlacedBy`: at the points of the good set the
path of the departure is a stub; for almost every point this is `stub_ae`. The arrival comparison is asked for chords whose path lies in the closed half plane only
(`N11_4Arb.ArrivalAtH .redraw`). `arrPartS_of_stepsS`: `ArrPartS` in its old words. The proof is that of `N11_4RgdRoot`. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Rok
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4ProtectedStroke IGBlueprint.Lib.N11_4Rdd2 IGBlueprint.Lib.N11_4Rdr
open IGBlueprint.R11w IGBlueprint.R11w.Redrawn IGBlueprint.R11w.Wall IGBlueprint.Lib.N11_4Geo IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N11_4Rgd

/-- **Part 4**, for paths which are stubs: `GoodStepA` with `PlacedS` for `PlacedBy`. -/
def GoodStepS (k : ℝ) (p : Profile) : Prop :=
  ∀ᶠ L : ℝ in atTop, ∀ A : Scheme, N11_4Gek.AdmUsedK p L A → ∀ J₀ J₁ : Junction, Based p L A J₀ J₁ →
    ∃ Dm : ℝ, ∀ (C : Copy A) (D D₀ D₁ : ℝ), Dm ≤ D → Tied p L J₀ J₁ C D D₀ D₁ →
      ∃ (κ : Kernel ((Rec × Curve) × Curve) Curve) (G : Set ((Rec × Curve) × Curve)), IsFiniteKernel κ ∧ Ana G ∧
        (∀ w ∈ N11_4Rdl.liveS C p k L D, ∀ᵐ u ∂frLaw k p J₀ D₀ w, ∀ᵐ m ∂midLaw k p J₀ J₁ D₀ D₁ w u,
          ((recEnds C p L D w, u), m) ∈ G ∧ κ ((recEnds C p L D w, u), m) = arrLaw k p J₀ J₁ D₀ D₁ w u m) ∧
        ∀ w u m, ((recEnds C p L D w, u), m) ∈ G → w ∈ C.wTest p L D →
          ∃ d y, PlacedS C p k L D J₀ J₁ D₀ D₁ w u m d y ∧ κ ((recEnds C p L D w, u), m) = awl J₁ D₁ d y k

/-- What the assembly needs of the top box (`N11_4Rdr.Arrives`), for the chords whose path lies in the closed half plane. -/
structure ArrivesH (k : ℝ) (p : Profile) (J : Junction) (N : ℕ) (B δ H M q : ℝ) (alt : Key → ChordData) (place : Key → Fin 2 → ℂ → Sph) : Prop where
  posB : 0 < B
  posδ : 0 < δ
  posH : 0 < H
  posM : 0 < M
  posq : 0 < q
  valid : (J.box .redraw).F.valid N H
  meas : Measurable alt
  comp : ∀ x : ArrChord, x.OK J .redraw (wt k p) 1 (wB k p) → x.P.trace ⊆ closure half → ∃ A : Comparison 2, arrivalW (J.box .redraw).F A (wt k p) N B δ H ∧
    A.before.d = x.zoomed J .redraw ∧ A.alt.d = alt (x.key J .redraw) ∧ A.alt.d.good ∧
    (∀ i, EqOn (A.before.place i) (place (x.key J .redraw) i) withRails) ∧
    Near M ((J.box .redraw).F.outer.complete A.before.d k) ((J.box .redraw).F.outer.complete A.alt.d k) ∧
    q ≤ ((J.box .redraw).F.outer.complete A.alt.d k).real univ

/-- `N11_4Rdr.arrive` from the arrival comparison for the chords whose path lies in the closed half plane. -/
theorem arriveH (hred : N11_4Arb.ArrivalAtH .redraw) (hfree : N11_4Arv.ArrivalAt .free) (hroom : Rom.RoomStmt)
    {k : ℝ} (hk : ordinary k) {p : Profile} (hp : p.valid) {L : ℝ} (hL : 64 ≤ L) {A : Scheme} (hA : N11_4Gek.AdmUsedK p L A)
    {J₀ J₁ : Junction} (hJ : Based p L A J₀ J₁) :
    ∃ (N : ℕ) (B δ H M q : ℝ) (alt : Key → ChordData) (place : Key → Fin 2 → ℂ → Sph), ArrivesH k p J₁ N B δ H M q alt place := by
  have hr : ∀ s, -2 < wt k p s := fun s => by
    cases s
    exacts [Crl.redrawWeight_gt hk hp .left, Crl.redrawWeight_gt hk hp .right]
  have ep : J₁.p = p := hJ.ends.profile.symm.trans hJ.prof
  have eL : J₁.L = L := hJ.ends.scale.symm.trans hJ.len
  have ok := hJ.ends.ok₁
  by_cases h0 : ∀ s, J₁.e.wallValue (J₁.p.wall s) = 0
  · -- no active wall
    obtain ⟨N, B, δ, H, hB, hδ, hH, hv, alt, place, ma, hx⟩ := hfree J₁ ok trivial hJ.used₁ (wt k p) hr 1 (wB k p)
    have hv' := N11_3Rmu.valid_of_boxValid hv
    obtain ⟨M, hM, hn⟩ := near_of hk hδ hB hH hr hv' (Crl.launch_far hv (ok.models.midInner _))
    have hT : (J₁.A.mid J₁.i).longer.valid := (ok.models.midThrough J₁.i).2.ends.1
    obtain ⟨q, hq, hm⟩ := N11_2Fin.n11_2 k δ B hk hδ hB (max N (J₁.A.mid J₁.i).longer.n) (wt k p) hr
    refine ⟨N, B, δ, H, M, q, alt, place, hB, hδ, hH, hM, hq, hv', ma, fun x hok hhf => ?_⟩
    obtain ⟨C, c1, c2, c3, c4, c5⟩ := hx x (ok_free h0 hok)
    have g := c1.1.2.2.2.1 true
    refine ⟨C, c1, c2, c3, g.1, c5, hn C c1, ?_⟩
    have := hm C.alt.d _ g.1 (fun s => ⟨(g.2.1 s).1.trans (le_max_left _ _), (g.2.1 s).2⟩) hT (le_max_right _ _) (c4 rfl fun s hs => (hs (h0 s)).elim)
    show q ≤ ((J₁.mid J₁.i).outer.complete C.alt.d k).real univ
    rw [(ok.models.midBox J₁.i).outer]
    exact this.trans (complete_mono hk g.1 (ok.models.narrower J₁.i))
  · obtain ⟨N, B, δ, H, hB, hδ, hH, hv, alt, place, ma, hx⟩ := hred J₁ ok trivial hJ.used₁ (wt k p) hr 1 (wB k p)
    have hv' := N11_3Rmu.valid_of_boxValid hv
    obtain ⟨M, hM, hn⟩ := near_of hk hδ hB hH hr hv' (Crl.launch_far hv (ok.models.midInner _))
    have hs : Rom.Site J₁ .redraw := by
      refine ⟨ok, ?_, ?_, by simp, trivial, not_forall.1 h0, hJ.used₁, ?_⟩
      · rw [hJ.lab₁, ep, hJ.top, eL]; exact hA.kept.1.guarded .top
      · rw [hJ.lab₁, ep, hJ.top, eL]; exact hA.2 .top
      · have : N11_4Protected.ShieldsUsed J₁.A J₁.p J₁.e := by rw [hJ.lab₁, ep, hJ.top]; exact hA.1.2 .top
        exact this _ _ _ _ _ ok.fits
    obtain ⟨η, hη, hrm⟩ := hroom J₁ .redraw (by rw [eL]; exact hL) hs (wt k p) 1 (wB k p)
    obtain ⟨q, hq, hm⟩ := N11_2Fin.n11_2 k η B hk hη hB N (wt k p) hr
    refine ⟨N, B, δ, H, M, q * Real.exp (-M), alt, place, hB, hδ, hH, hM, by positivity, hv', ma, fun x hok hhf => ?_⟩
    obtain ⟨C, c1, c2, c3, -, c5⟩ := hx x hok hhf
    have g := c1.1.2.2.2.1 true
    have g' := c1.1.2.2.2.1 false
    refine ⟨C, c1, c2, c3, g.1, c5, hn C c1, ?_⟩
    have := hm C.before.d _ g'.1 g'.2.1 hv.2.2.1 hv.2.2.2.1 (by
      show (J₁.mid J₁.i).outer.room _ _ _
      rw [c2, (ok.models.midBox J₁.i).outer]
      exact hrm x hok fun s t h => by simp at h)
    have f1 : IsFiniteMeasure ((J₁.box .redraw).F.outer.complete C.before.d k) := ⟨(complete_le hk g'.1 _).trans_lt ENNReal.one_lt_top⟩
    have f2 : IsFiniteMeasure ((J₁.box .redraw).F.outer.complete C.alt.d k) := ⟨(complete_le hk g.1 _).trans_lt ENNReal.one_lt_top⟩
    exact mass_near (hn C c1) this

/-- **`ArrPartS` from the arrival comparison, the room lemma and the five parts, for paths which are stubs.** -/
theorem arrPartS_of_stepsS (hred : N11_4Arb.ArrivalAtH .redraw) (hfree : N11_4Arv.ArrivalAt .free) (hroom : Rom.RoomStmt)
    (h1 : NearStep) (h2 : MatchStep) {k : ℝ} {p : Profile} (hk : ordinary k) (hp : p.valid)
    (h4 : GoodStepS k p) (h5 : CarryStepA k p) : N11_4Rdl.ArrPartS N11_4Gek.AdmUsedK k p := by
  have hr : ∀ s, -2 < wt k p s := fun s => by
    cases s
    exacts [Crl.redrawWeight_gt hk hp .left, Crl.redrawWeight_gt hk hp .right]
  filter_upwards [okStepS hk hp, halfStepA k p, h4, h5, recPart (Adm := N11_4Gek.AdmUsedK) (fun h => h.used.1.redraw) p, eventually_ge_atTop (64:ℝ)]
    with L h3 h7 h4 h5 h6 hL A hA J₀ J₁ hB
  obtain ⟨d3, h3⟩ := h3 A hA J₀ J₁ hB
  obtain ⟨d7, h7⟩ := h7 A hA J₀ J₁ hB
  obtain ⟨d4, h4⟩ := h4 A hA J₀ J₁ hB
  obtain ⟨d5, Rc, hRc, h5⟩ := h5 A hA J₀ J₁ hB
  obtain ⟨d6, h6⟩ := h6 A hA
  obtain ⟨N, B, δ, H, M₀, q, alt, place, W⟩ := arriveH hred hfree hroom hk hp hL hA hB
  have hv : (box₀ J₀).box.valid := (box_valid hB.ends.ok₀ (κ := .free) trivial).1
  have hT := W.valid.2.2.1
  obtain ⟨e, fe, e1, e2⟩ := complete_kernel hk hT
  -- the depths
  choose R hR0 hR using fun j : ℕ => h1 k δ B H hk W.posδ W.posB W.posH N (wt k p) hr _ W.valid (1/((j:ℝ)+1)) (by positivity)
  choose R' hR'0 hR' using fun j : ℕ => h2 J₁ hB.ends.ok₁ hB.used₁ (wt k p) hr 1 (wB k p) N B δ H W.posB W.posδ W.posH (R j) (hR0 j)
  let ρ : ℕ → ℝ := fun j => R' j + Rc
  let M := max M₀ (1/q)
  have hM : 0 < M := W.posM.trans_le (le_max_left _ _)
  have hq : 1/M ≤ q := by
    rw [one_div]
    exact inv_le_of_inv_le₀ W.posq (by rw [← one_div]; exact le_max_right _ _)
  let Dm := max (max (max d3 d7) d4) (max (max d5 d6) (40*L+1))
  have key : ∀ (C : Copy A) (D : ℝ), ∃ Q : ArrData, ∀ D₀ D₁, Dm ≤ D → Tied p L J₀ J₁ C D D₀ D₁ → Found Q C p k L D J₀ J₁ D₀ D₁ M ρ := by
    intro C D
    by_cases ht : Dm ≤ D ∧ ∃ D₀ D₁, Tied p L J₀ J₁ C D D₀ D₁
    swap
    · exact ⟨⟨0, 0, univ, inferInstance, measurable_const, MeasurableSet.univ⟩, fun D₀ D₁ hD h => (ht ⟨hD, D₀, D₁, h⟩).elim⟩
    obtain ⟨hD, D₀, D₁, ht⟩ := ht
    obtain ⟨⟨⟨c3, c8⟩, c4⟩, ⟨c5, c6⟩, c7⟩ : ((d3 ≤ D ∧ d7 ≤ D) ∧ d4 ≤ D) ∧ (d5 ≤ D ∧ d6 ≤ D) ∧ 40*L+1 ≤ D := by
      simpa only [Dm, max_le_iff] using hD
    obtain ⟨κ, G, fκ, aG, full, hG⟩ := h4 C D D₀ D₁ c4 ht
    have hval : ∀ e, (A e).valid p e L := hA.used.1.redraw.1
    obtain ⟨Q, hQ⟩ := found_ofA (k := k) (M := M) (q := q) hv aG (h6 C ht.compat D c6 ht.clear) full e1 W.meas W.posM (le_max_left _ _) hq
      (fun w hw m => keyB_rec (by linarith) hval C (by linarith) J₁ D₁ hw m) (fun w hw u m hm => by
        obtain ⟨d, y, P, hκ⟩ := hG w u m hm hw
        have F := h3 C D D₀ D₁ c3 ht w u m d y P
        have H := h7 C D D₀ D₁ c8 ht w u m d y P.placed
        obtain ⟨X, x1, x2, x3, x4, x5, x6, x7⟩ := W.comp _ F.ok H
        rw [key_ofA F] at x3
        rw [← x3, e2 _ x4, hκ]
        rw [x2] at x6
        exact ⟨x7, x6⟩) (ρ := ρ) (fun j hc w hw w' hw' u m m' hm hm' hb hmt => by
        obtain ⟨d, y, P, hκ⟩ := hG w u m hm hw
        obtain ⟨d', y', P', hκ'⟩ := hG w' u m' hm' hw'
        have F := h3 C D D₀ D₁ c3 ht w u m d y P
        have F' := h3 C D D₀ D₁ c3 ht w' u m' d' y' P'
        have H := h7 C D D₀ D₁ c8 ht w u m d y P.placed
        have H' := h7 C D D₀ D₁ c8 ht w' u m' d' y' P'.placed
        obtain ⟨y1, y2, y3⟩ := h5 C D D₀ D₁ c5 ht (R' j) (hR'0 j).le hc w w' u m m' d d' y y' P.placed P'.placed hb hmt
        obtain ⟨X, x1, x2, x3, x4, x5, -⟩ := W.comp _ F.ok H
        obtain ⟨X', x1', x2', x3', x4', x5', -⟩ := W.comp _ F'.ok H'
        rw [key_ofA F] at x3 x5
        rw [key_ofA F'] at x3' x5'
        have ea : X.alt.d = X'.alt.d := by rw [x3, x3', y3]
        have eb : ∀ i, EqOn (X.before.place i) (X'.before.place i) withRails := fun i => (x5 i).trans (by rw [y3]; exact (x5' i).symm)
        have n1 := hR' j _ _ F.ok F'.ok F.whole F'.whole rfl y1 y2 X X' x1 x1' x2 x2' ea eb
        have n2 := hR j X X' x1 x1' ea eb n1
        rw [x2, x2'] at n2
        rw [hκ, hκ']
        exact ⟨y3, n2⟩)
    refine ⟨Q, fun D₀' D₁' _ ht' => ?_⟩
    obtain rfl : D₀ = D₀' := ht.unique ht'
    obtain rfl : D₁ = D₁' := by
      have : h₁ J₁ D₁ = h₁ J₁ D₁' := ht.hgt₁.symm.trans ht'.hgt₁
      unfold h₁ at this
      linarith
    exact hQ
  choose Q hQ using key
  refine ⟨M, Dm, Q, hM, fun C D D₀ D₁ hD ht => (hQ C D D₀ D₁ hD ht).holds, fun ε hε => ?_⟩
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt (show 0 < ε/3 by positivity)
  filter_upwards [eventually_ge_atTop (ρ j)] with R₁ hR₁ C D D₀ D₁ hD ht hc
  exact arrNear_anti hR₁ (by linarith) ((hQ C D D₀ D₁ hD ht).near j (clear_anti (by linarith) hc))

/-- The new part 4 is stronger. -/
theorem goodA_of_S {k : ℝ} {p : Profile} (h : GoodStepS k p) : GoodStepA k p := by
  filter_upwards [h] with L h A hA J₀ J₁ hB
  obtain ⟨Dm, h⟩ := h A hA J₀ J₁ hB
  refine ⟨Dm, fun C D D₀ D₁ hD ht => ?_⟩
  obtain ⟨κ, G, h1, h2, h3, h4⟩ := h C D D₀ D₁ hD ht
  refine ⟨κ, G, h1, h2, h3, fun w u m hm hw => ?_⟩
  obtain ⟨d, y, P, e⟩ := h4 w u m hm hw
  exact ⟨d, y, P.placed, e⟩

end IGBlueprint.Lib.N11_4Rok
