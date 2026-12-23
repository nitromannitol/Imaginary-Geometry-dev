import IGBlueprint.Lib.N12_2FinViwMat

/-!
# Node 12.2: the decision depends only on the ends

* `clip_mat`, `view_mat`: the clipped views at a height beyond the band are the same.
* `fits_mat`: the test of a label beyond the band has the same result.
* `pickV_mat`: the first clause of `ViewStep`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N12_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N5_3Fin (Good)
open IGBlueprint.Lib.N12_1Fin (Mat)

local notation "I" => unitInterval

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable CurveMeas.sph_borel

variable {k : ℝ} {p : Profile} {H : ℝ}

/-! ### The band and the ends -/

theorem band_pt {x : Sph} (hx : x ∈ band 0 |H|) : x ≠ pt 0 ∧ x ≠ pole ∧ -|H| ≤ level x ∧ level x ≤ |H| := by
  obtain ⟨h1, h2⟩ := hx
  have a0 : x ≠ pt 0 := fun h => h2 (Or.inl h)
  have a1 : x ≠ pole := fun h => h1 (Or.inl h)
  refine ⟨a0, a1, ?_, ?_⟩
  · by_contra h; exact h2 (Or.inr ⟨a1, by linarith [not_le.1 h]⟩)
  · by_contra h; exact h1 (Or.inr ⟨a0, by linarith [not_le.1 h]⟩)

theorem near_band {e : End} {d : ℝ} (h : |H| ≤ d) : Disjoint (e.near d) (band 0 |H|) := by
  rw [disjoint_left]
  intro x h1 h2
  obtain ⟨a0, a1, a2, a3⟩ := band_pt h2
  rcases near_iff.1 h1 with rfl | ⟨-, -, h3⟩
  · cases e
    exacts [a0 rfl, a1 rfl]
  · cases e
    · have h3 : d < -1 * level x := h3
      linarith
    · have h3 : d < 1 * level x := h3
      linarith

/-! ### The clipped views -/

/-- A view at a height beyond the band collapses the band to one point. -/
theorem clip_band {e : End} {h V : ℝ} (hV : 0 < V) (hh : |H| + V ≤ h) {x y : Sph} (hx : x ∈ band 0 |H|) (hy : y ∈ band 0 |H|) :
    clipBand V (dl (e.sign * h) x) = clipBand V (dl (e.sign * h) y) := by
  have key : ∀ x ∈ band 0 |H|, clipBand V (dl (e.sign * h) x) = if e = .bottom then pole else pt 0 := fun x hx => by
    obtain ⟨a0, a1, a2, a3⟩ := band_pt hx
    have b0 : dl (e.sign * h) x ≠ pt 0 := fun h' => a0 (dl_inj _ (h'.trans (dl_zero _).symm))
    have b1 : dl (e.sign * h) x ≠ pole := fun h' => a1 (dl_inj _ (h'.trans (dl_pole _).symm))
    have hl := dl_level (h := e.sign * h) a0 a1
    cases e
    · have hl : level (dl (End.bottom.sign * h) x) = level x - -1 * h := hl
      rw [ite_eq_left rfl]
      refine N10_9Fin.Ts.clip_hi hV ?_
      rintro (h' | ⟨-, h'⟩)
      · exact b0 h'
      · linarith
    · have hl : level (dl (End.top.sign * h) x) = level x - 1 * h := hl
      rw [ite_eq_right (by simp)]
      refine N10_9Fin.Ts.clip_lo ?_
      rintro (h' | ⟨-, h'⟩)
      · exact b1 h'
      · linarith
  rw [key x hx, key y hy]

theorem map_mat {c d : Curve} (h : Mat H c d) {f : SphereMap} (hf : Continuous f) (hb : ∀ x ∈ band 0 |H|, ∀ y ∈ band 0 |H|, f x = f y) :
    c.map f = d.map f := by
  obtain ⟨e, he⟩ := h
  rw [N61_1.map_eq_ofRaw hf, N61_1.map_eq_ofRaw hf]
  refine N46_2Fin.ofRaw_comp e fun u => ?_
  show f (c.rep u) = f (d.rep (e u))
  rcases he u with h1 | ⟨h1, h2⟩
  · rw [h1]
  · exact hb _ h1 _ h2

theorem clip_mat {c d : Curve} (hm : Mat H c d) {e : End} {h V : ℝ} (hV : 0 < V) (hh : |H| + V ≤ h) :
    (moveHeight (e.sign * h) c).map (clipBand V) = (moveHeight (e.sign * h) d).map (clipBand V) := by
  have h1 := N10_9Fin.Ts.continuous_clip hV
  have h2 : ∀ c : Curve, (moveHeight (e.sign * h) c).map (clipBand V) = c.map (clipBand V ∘ dl (e.sign * h)) := fun c =>
    N61_1.map_comp_curve (dl_cont _) h1 c
  rw [h2, h2]
  exact map_mat hm (h1.comp (dl_cont _)) fun x hx y hy => clip_band hV hh hx hy

theorem good_snd {w : Curve} (h : Good w.rev) : w.Simple := by
  have := N14_1.simple_rev h.1
  rwa [N14_1.rev_rev_curve] at this

/-- The arcs of good walks which match. -/
theorem arc_mat {z t : Output} (hz : FineO z) (ht : FineO t) (h : MatO H z t) (s : Side) (i : Bool) :
    Good (walkArc z.1 s i) ∧ Good (walkArc t.1 s i) ∧ Mat H (walkArc z.1 s i) (walkArc t.1 s i) := by
  obtain ⟨⟨⟨z1, z2⟩, z3, z4⟩, -⟩ := hz
  obtain ⟨⟨⟨t1, t2⟩, t3, t4⟩, -⟩ := ht
  obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, -⟩ := h
  cases s <;> cases i
  exacts [⟨z2, t2, h2.rev (good_snd z2) (good_snd t2)⟩, ⟨z1, t1, h1⟩, ⟨z4, t4, h4.rev (good_snd z4) (good_snd t4)⟩, ⟨z3, t3, h3⟩]

theorem mid_good {c : Curve} (h : Middle c) : Good c := ⟨h.2.1, h.1⟩

/-- The views of a step. -/
theorem view_mat {c d : Tr} {M : ℕ} (hc : Fine c) (hd : Fine d) (h : MatT M H c d) {j : ℤ} (h1 : |j| ≤ (M : ℤ)) (h2 : |j + 1| ≤ (M : ℤ))
    {e : End} {r V : ℝ} (hV : 0 < V) (hr : |H| + V ≤ r) :
    (c.vis j).localView (e.sign * r) V = (d.vis j).localView (e.sign * r) V := by
  have a := arc_mat (hc j) (hd j) (h j h1)
  have e1 := clip_mat (h j h1).2 (e := e) hV hr
  have e2 := clip_mat (a .left false).2.2 (e := e) hV hr
  have e3 := clip_mat (a .right false).2.2 (e := e) hV hr
  have e4 := clip_mat (h (j + 1) h2).2 (e := e) hV hr
  exact Prod.ext e1 (Prod.ext (Prod.ext e2 e3) e4)

/-! ### The tests of the labels -/

theorem zoom_match {c d : Curve} (hc : Good c) (hd : Good d) (hm : Mat H c d) {e : End} {x r : ℝ} (h : |H| ≤ x + r) :
    OrderedMatch (e.near r) (zoomEnd e x c) (zoomEnd e x d) := by
  obtain ⟨g, hg⟩ := hm
  have hp : ∀ c : Curve, Good c → ∃ a : I ≃o I, ∀ t, (zoomEnd e x c).rep (a t) = dl (e.sign * x) (c.rep t) := fun c hc => by
    obtain ⟨φ, hφ⟩ := N6_5Fin.par_map hc.1 hc.2.2.2 (dl_cont (e.sign * x)).continuousOn (dl_inj _).injOn
    obtain ⟨a, ha⟩ := N12_1Fin.iso_of hφ.mem hφ.mono hφ.surj
    refine ⟨a, fun t => ?_⟩
    have h1 := hφ.run t t.2
    rwa [← ha, N1_2.run_eq_rep, N1_2.run_eq_rep] at h1
  obtain ⟨a, ha⟩ := hp c hc
  obtain ⟨b, hb⟩ := hp d hd
  refine ⟨(a.symm.trans g).trans b, fun t => ?_⟩
  have e1 : (zoomEnd e x c).rep t = dl (e.sign * x) (c.rep (a.symm t)) := by rw [← ha, a.apply_symm_apply]
  have e2 : (zoomEnd e x d).rep (((a.symm.trans g).trans b) t) = dl (e.sign * x) (d.rep (g (a.symm t))) := hb _
  rw [e1, e2, near_zoom, near_zoom]
  have hD := disjoint_left.1 (near_band (e := e) h)
  rintro h1
  rcases hg (a.symm t) with h2 | ⟨h2, h3⟩
  · rw [h2]
  · exact absurd h1 (not_or.2 ⟨fun h => hD h h2, fun h => hD h h3⟩)

theorem zoom_simple {c : Curve} (hc : Good c) (e : End) (x : ℝ) : (zoomEnd e x c).Simple := by
  obtain ⟨φ, hφ⟩ := N6_5Fin.par_map hc.1 hc.2.2.2 (dl_cont (e.sign * x)).continuousOn (dl_inj _).injOn
  exact hφ.simple

/-- **The test of a label beyond the band.** -/
theorem fits_mat {A : ArcLabel} {e : End} {L n x : ℝ} {mid extra : Bool} (hA : A.valid e L n mid) (hx : extra = true → mid = true)
    {c d : Curve} (hc : Good c) (hd : Good d) (hm : Mat H c d) (h : |H| + 40 * L ≤ x) : A.fits e x extra c ↔ A.fits e x extra d := by
  have hl : A.localTest e L extra := by
    cases extra
    · exact hA.2.2.2.2.1
    · exact (hA.2.2.2.2.2.2 (hx rfl)).2.1
  exact hl.2 _ _ (half_move _ hc.2) (half_move _ hd.2) (zoom_simple hc e x) (zoom_simple hd e x)
    (zoom_match hc hd hm (by linarith))

/-! ### The decision -/

theorem view_pos (S : Sys k p) (e : End) : 0 < (S.T e).view := by
  obtain ⟨n, a, h⟩ := S.tests
  obtain ⟨-, h1, h2, -⟩ := h e
  linarith [S.hL]

theorem levV_mat (S : Sys k p) {D : ℝ} (hD : ∀ e, |H| + (S.T e).view ≤ D) {m : ℕ} {c d : Tr} (hc : Fine c) (hd : Fine d)
    (h : MatT (m + 3) H c d) {j : ℤ} (h0 : 0 ≤ j) (h1 : j ≤ 1) : S.levV D m c j = S.levV D m d j := by
  funext e
  have hv : ∀ z : Site, |z.1 - j| ≤ (m : ℤ) → (S.T e).visibleMask e S.L D c.vis z = (S.T e).visibleMask e S.L D d.vis z := fun z hz => by
    have hr : |H| + (S.T e).view ≤ D + z.2 * S.L :=
      (hD e).trans (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (by linarith [S.hL])))
    have h2 : ∀ i ∈ ({z.1 - 1, z.1} : Set ℤ), (c.vis i).localView (e.sign * (D + z.2 * S.L)) (S.T e).view =
        (d.vis i).localView (e.sign * (D + z.2 * S.L)) (S.T e).view := fun i hi => by
      have h3 : i = z.1 - 1 ∨ i = z.1 := hi
      rw [abs_le] at hz
      refine view_mat hc hd h ?_ ?_ (view_pos S e) hr <;> rw [abs_le] <;> push_cast <;> constructor <;>
        rcases h3 with rfl | rfl <;> linarith
    unfold BandTests.visibleMask
    refine decide_eq_decide.2 (exists_congr fun i => and_congr_right fun hi => ?_)
    rw [h2 i hi]
  have : ((S.T e).visibleMask e S.L D c.vis).limitTo j m = ((S.T e).visibleMask e S.L D d.vis).limitTo j m := by
    funext z
    unfold BadMask.limitTo
    split_ifs with hz
    · exact hv z hz.1
    · rfl
  show (BadMask.limitTo _ _ _).cut j = (BadMask.limitTo _ _ _).cut j
  rw [this]

theorem sel_mat (S : Sys k p) {D : ℝ} (hD : |H| + 40 * S.L ≤ D) (a b : End → ℕ) {u v : Update} (ho : Middle u.old) (ho' : Middle v.old)
    (hu : FineO u.2) (hv : FineO v.2) (h1 : Mat H u.old v.old) (h2 : MatO H u.2 v.2) : S.Sel D a b u = S.Sel D a b v := by
  have hx : ∀ n : ℕ, |H| + 40 * S.L ≤ D + n * S.L := fun n =>
    hD.trans (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (by linarith [S.hL])))
  funext C
  refine propext (and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun e => ?_)
  have e1 : (fun i => ((S.A e).mid i).fits e (D + a e * S.L) true u.old) = fun i => ((S.A e).mid i).fits e (D + a e * S.L) true v.old :=
    funext fun i => propext (fits_mat ((S.av e).1 i) (fun _ => rfl) (mid_good ho) (mid_good ho') h1 (hx _))
  have e2 : (fun j => ((S.A e).mid j).fits e (D + b e * S.L) true u.new) = fun j => ((S.A e).mid j).fits e (D + b e * S.L) true v.new :=
    funext fun i => propext (fits_mat ((S.av e).1 i) (fun _ => rfl) (mid_good hu.2) (mid_good hv.2) h2.2 (hx _))
  have e3 : (fun h => (S.A e).fits (C.i e) h (C.j e) (a e - min (a e) (b e)) (b e - min (a e) (b e)) ∧ ∀ s, e.wallValue (p.wall s) ≠ 0 →
        ((S.A e).edge h s).fits e (max (D + a e * S.L) (D + b e * S.L)) false (walkArc u.draws s false)) =
      fun h => (S.A e).fits (C.i e) h (C.j e) (a e - min (a e) (b e)) (b e - min (a e) (b e)) ∧ ∀ s, e.wallValue (p.wall s) ≠ 0 →
        ((S.A e).edge h s).fits e (max (D + a e * S.L) (D + b e * S.L)) false (walkArc v.draws s false) :=
    funext fun h => propext (and_congr_right fun _ => forall_congr' fun s => imp_congr_right fun hs => by
      obtain ⟨g1, g2, g3⟩ := arc_mat hu hv h2 s false
      exact fits_mat ((S.av e).2.1 h s hs) (by simp) g1 g2 g3 ((hx _).trans (le_max_left _ _)))
  rw [e1, e2, e3]

/-- **The decision is read from the ends.** -/
theorem pickV_mat (S : Sys k p) [Nonempty (Copy S.A)] (H : ℝ) (m : ℕ) : ∃ D₁ : ℝ, ∀ D, D₁ ≤ D → ∀ c d : Tr, Fine c → Fine d →
    MatT (m + 3) H c d → S.pickV D m c = S.pickV D m d := by
  refine ⟨|H| + 40 * S.L + (S.T .bottom).view + (S.T .top).view, fun D hD c d hc hd h => ?_⟩
  have v1 := view_pos S .bottom
  have v2 := view_pos S .top
  have hL := S.hL
  have h1 : ∀ e, |H| + (S.T e).view ≤ D := fun e => by cases e <;> linarith
  have h0 := h 0 (by simp; positivity)
  have h0' := h 1 (by rw [abs_one]; push_cast; linarith [Int.natCast_nonneg m])
  have g : S.Sel D (S.levV D m c 0) (S.levV D m c 1) c.row = S.Sel D (S.levV D m d 0) (S.levV D m d 1) d.row := by
    rw [levV_mat S h1 hc hd h le_rfl zero_le_one, levV_mat S h1 hc hd h zero_le_one le_rfl]
    exact sel_mat S (by linarith) _ _ (hc 0).2 (hd 0).2 ⟨(hc 0).1, (hc 1).2⟩ ⟨(hd 0).1, (hd 1).2⟩ h0.2 ⟨h0.1, h0'.2⟩
  exact congrArg Classical.epsilon g

end IGBlueprint.Lib.N12_2Fin
