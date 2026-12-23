import IGBlueprint.Lib.N11_4GeoKeepB
import IGBlueprint.Lib.N11_4GeoGuard
import IGBlueprint.Lib.N11_4JnTop

/-!
# Node 11.4: the labels from `GeomLabels`

`schemeFor_of`: the statement `Jn.SchemeFor` for the condition `AdmUsed` (`AdmFix`, and the shield labels
are used) from `GeomLabels`; `schemeFor_admFix` the same for `AdmFix`.  From the draft `N11_4SchemeRoot`
of the other group, cut into parts.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N11_4Geo
open IGBlueprint IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4GeoA IGBlueprint.Lib.N11_4Fix

theorem uninterrupted_mono {w : Walks} {p : Profile} {e : End} {R R' : ℝ} (h : R ≤ R')
    (hw : w.uninterrupted p e R) : w.uninterrupted p e R' := by
  have sub : e.near R' ⊆ e.near R := by
    intro z hz
    rcases hz with h0 | ⟨h0, h1⟩
    · exact Or.inl h0
    · exact Or.inr ⟨h0, h1.trans_le (neg_le_neg h)⟩
  have same : ∀ {c d}, SameEndVisits (e.near R) c d → SameEndVisits (e.near R') c d := by
    rintro c d ⟨x, h1, h2, h3, h4⟩
    exact ⟨x, h1, h2, h3.mono_right sub, h4.mono_right sub⟩
  intro s a b u Z
  obtain ⟨h1, h2, h3, h4⟩ := hw s
  refine ⟨fun hu => same (h1 hu), fun hu => ?_, fun hu => same (h3 hu), fun hu => ?_⟩
  · obtain ⟨h5, x, h6, h7, h8⟩ := h2 hu
    exact ⟨fun z hz => h5 ⟨hz.1, sub hz.2⟩, x, h6, h7, h8.mono_right sub⟩
  · obtain ⟨x, h6, h7, h8⟩ := h4 hu
    exact ⟨x, h6, h7, h8.mono_right sub⟩

theorem swap_good {T : BandTests} (hT : ∀ v, v ∈ T.accept ↔ v.swap ∈ T.accept) {e : End} {x : ℝ}
    {u v : Curve} {s : Shields} (h : Labels.good T e x (u, s, v)) : Labels.good T e x (v, s, u) :=
  (hT _).1 h

theorem realized_swap {d : Data} {p : Profile} {e : End} {L : ℝ} {T : BandTests}
    (hT : ∀ v, v ∈ T.accept ↔ v.swap ∈ T.accept) {i h j a b} (hr : d.Realized p e L T i h j a b) :
    d.Realized p e L T j h i b a := by
  obtain ⟨ha, hb, hab, D, u, w, v, hw, hu, hv, hun, g1, g2, f1, f2, f3⟩ := hr
  refine ⟨hb, ha, min_comm a b ▸ hab, D, v, w, u, hw, hv, hu, hun, swap_good hT g2, swap_good hT g1,
    f2, f1, fun s hs => ?_⟩
  rw [max_comm]
  exact f3 s hs

section
variable {d : Data} {p : Profile} {e : End} {L δ : ℝ} {T : BandTests}

/-- The labels of the data are valid. -/
theorem valid_of (hg : Geom d p e L δ) (hL : 0 < L)
    (hswap : ∀ v, v ∈ T.accept ↔ v.swap ∈ T.accept) :
    (d.labels (d.Realized p e L T)).valid p e L := by
  have meas : ∀ i, MeasurableSet (d.midK i) := fun i => (hg.midCompact i).1.1
  have emeas : ∀ j s, e.wallValue (p.wall s) ≠ 0 → MeasurableSet (d.edgeK j s) :=
    fun j s hs => (hg.edgeCompact j s hs).1.1
  have midValid : ∀ i, (d.mid i).valid e L 8 true := by
    intro i
    obtain ⟨hB, ha, hbr, hlo⟩ := hg.midBasic i
    have n1 := hg.midNear i (d.mid i).broad (Or.inl rfl)
    have n2 := hg.midNear i (d.mid i).longer (Or.inr rfl)
    refine ⟨hB, ha, hg.midCheck i ▸ check_measurable e hL (meas i), hbr,
      check_local hL (meas i) (hg.midCheck i) hB ha false hbr n1,
      check_margins hL (by norm_num) (hg.midCheck i) hB ha false (hg.midThrough i).1 n1,
      fun _ => ⟨hlo, check_local hL (meas i) (hg.midCheck i) hB ha true hlo n2,
        check_margins hL (by norm_num) (hg.midCheck i) hB ha true (hg.midThrough i).2 n2, ?_⟩⟩
    intro c hc
    exact ⟨hc.1, hc.2.1, hg.narrower i _ hc.2.2⟩
  have edgeValid : ∀ j s, e.wallValue (p.wall s) ≠ 0 → (d.edge j s).valid e L 12 false := by
    intro j s hs
    obtain ⟨hB, ha, hbr⟩ := hg.edgeBasic j s hs
    exact ⟨hB, ha, hg.edgeCheck j s hs ▸ check_measurable e hL (emeas j s hs), hbr,
      check_local hL (emeas j s hs) (hg.edgeCheck j s hs) hB ha false hbr (hg.edgeNear j s hs),
      check_margins hL (by norm_num) (hg.edgeCheck j s hs) hB ha false (hg.edgeThrough j s hs)
        (hg.edgeNear j s hs), fun h => absurd h Bool.false_ne_true⟩
  exact ⟨midValid, edgeValid, fun i j h a b => ⟨realized_swap hswap, realized_swap hswap⟩⟩

/-- The labels of the data have models. -/
theorem modelled_of (hg : Geom d p e L δ) (hL : 0 < L) (hδ : 0 < δ)
    (hrouted : ∀ i h j a b, d.Realized p e L T i h j a b →
      Routed e δ (a * L) ((max a b : ℕ) * L) (d.mid i) (d.midF i) (d.edge h) (d.edgeF h)
        (fun s => e.wallValue (p.wall s) ≠ 0))
    (hap : let A := d.labels (d.Realized p e L T)
        Separated A p e L ∧
        (∀ i h j a b, A.fits i h j a b → ∀ s, e.wallValue (p.wall s) ≠ 0 →
          let t := ((max a b : ℕ) : ℝ) * L
          Clear e (a * L) t (a * L + 7 * L) (A.mid i).broad (A.edge h s).broad ∧
          Clear e (a * L) t (t + 11 * L) (A.mid i).longer (A.edge h s).broad ∧
          ∀ s', s' ≠ s → e.wallValue (p.wall s') ≠ 0 →
            Clear e t t (t + 11 * L) (A.edge h s).broad (A.edge h s').broad) ∧
        ∃ σ : ℝ, 0 < σ ∧
          (∀ i h j a b, A.fits i h j a b → ∀ s, e.wallValue (p.wall s) ≠ 0 →
            ∀ x ∈ d.midK i, ∀ y ∈ d.edgeK h s,
            let m := (a : ℝ) * L - ((max a b : ℕ) : ℝ) * L
            separation (inBand (20 * L) (movedTo e m x)) (inBand (20 * L) y) σ ∧
            OffTube e 0 (A.edge h s).broad 0 (movedTo e m x) ∧
            OffTube e m (A.mid i).broad 0 y ∧ OffTube e m (A.mid i).longer 0 y ∧
            Disjoint (movedTo e m x).trace (boxAt e 0 (A.edge h s).B) ∧
            Disjoint y.trace (boxAt e m (A.mid i).B)) ∧
          ∀ i h j a b, A.fits i h j a b → ∀ s s', s ≠ s' →
            e.wallValue (p.wall s) ≠ 0 → e.wallValue (p.wall s') ≠ 0 →
            ∀ y ∈ d.edgeK h s, ∀ y' ∈ d.edgeK h s',
            separation (inBand (20 * L) y) (inBand (20 * L) y') σ ∧
            OffTube e 0 (A.edge h s').broad 0 y ∧ Disjoint y.trace (boxAt e 0 (A.edge h s').B)) :
    Modelled (d.labels (d.Realized p e L T)) p e L := by
  obtain ⟨hsep, hclear, σ, hσ, hmixed, hshields⟩ := hap
  refine ⟨d.N, d.H, δ, σ, d.midF, d.edgeF, d.midK, d.edgeK,
    ⟨hδ, hg.midBox, hg.edgeBox, hg.midInner, hg.edgeInner, hsep, hg.midThrough, hg.narrower,
      hg.edgeThrough, hclear, fun i h j a b hf => hrouted i h j a b hf⟩,
    ⟨hσ, fun i c hc => ?_, fun j s hs c hc => ?_, hg.midCompact, hg.edgeCompact, hmixed,
      hshields⟩⟩
  · exact check_startIn hL (hg.midCheck i) (hg.midBasic i).1 c hc
  · exact check_startIn hL (hg.edgeCheck j s hs) (hg.edgeBasic j s hs).1 c hc

/-- The labels of the data cover the test. -/
theorem covers_of (hL : 0 < L) (hswap : ∀ v, v ∈ T.accept ↔ v.swap ∈ T.accept)
    (catchMid : ∀ V, Good T V → ∃ i, (d.mid i).uses e true V.1)
    (catchEdge : ∀ V, Good T V → ∃ h, ∀ s, e.wallValue (p.wall s) ≠ 0 →
      (d.edge h s).uses e false (shieldArc V s)) :
    (d.labels (d.Realized p e L T)).covers p e L T := by
  intro D a b ha hb hab x y u w v hw' hu hv hun gx gy
  have zoom : ∀ (t : ℝ) (u v : Curve), central u (shields w) → central v (shields w) →
      Labels.good T e t (u, shields w, v) →
      Good T (Visible.map (moveHeight (e.sign * t)) (u, shields w, v)) := by
    intro t u v hu hv hgood
    refine ⟨fun c hc => ?_, by rw [view_zoom]; exact hgood⟩
    have move : ∀ c : Curve, halfChord c → c.Simple →
        halfChord (moveHeight (e.sign * t) c) ∧ (moveHeight (e.sign * t) c).Simple :=
      fun c h1 h2 => ⟨Lib.N6_5.halfChord_map_dilation h1 (Real.exp_pos _),
        Lib.N6_5.simple_map_dilation h2 (Real.exp_pos _)⟩
    obtain ⟨⟨s1, s2, s3, s4, -⟩, -⟩ := hw'
    rcases hc with rfl | rfl | rfl | rfl
    · exact move _ hu.1.1 hu.1.2.1
    · exact move _ s1 s3
    · exact move _ s2 s4
    · exact move _ hv.1.1 hv.1.2.1
  have zx := zoom x u v hu hv gx
  have zy := zoom y v u hv hu (swap_good hswap gy)
  have m1 := catchMid _ zx
  have m2 := catchMid _ zy
  refine ⟨m1, m2, fun i j fi fj => ?_⟩
  have gmax : Labels.good T e (max x y) (u, shields w, v) := by
    rcases max_choice x y with h | h <;> rw [h] <;> assumption
  obtain ⟨h, hh⟩ := catchEdge _ (zoom (max x y) u v hu hv gmax)
  have walk : ∀ s, e.wallValue (p.wall s) ≠ 0 →
      (d.edge h s).fits e (max x y) false (walkArc w s false) := by
    intro s hs
    have := hh s hs
    cases s <;> exact this
  refine ⟨h, ⟨ha, hb, hab, D, u, w, v, hw', hu, hv, hun, gx, gy, fi, fj, walk⟩,
    uninterrupted_mono ?_ hun, walk⟩
  have h0 : (0 : ℝ) ≤ a * L := mul_nonneg (Nat.cast_nonneg _) hL.le
  have : D ≤ max (D + a * L) (D + b * L) := (by linarith : D ≤ D + a * L).trans (le_max_left _ _)
  linarith

end

/-! ### The assembly -/

/-- `AdmFix`, and every shield label of a declared triple is used by a chord. -/
def AdmUsed (p : Profile) (L : ℝ) (A : Scheme) : Prop :=
  AdmFix p L A ∧ ∀ e, N11_4Protected.ShieldsUsed (A e) p e

theorem AdmUsed.protected {p : Profile} {L : ℝ} {A : Scheme} (h : AdmUsed p L A) :
    N11_4Protected.Admissible p L A := h.1.protected h.2

theorem schemeFor_of (hG : GeomLabels) : R11w.Jn.SchemeFor AdmUsed := by
  intro k _ p hp hw
  refine ⟨24, gates, gates_cover, ?_⟩
  filter_upwards [hG p hp hw, apart_of_tight p hp hw, eventually_ge_atTop (1 : ℝ)]
    with L hgeom hap hL1
  have hL : 0 < L := by linarith
  intro T hT
  have one : ∀ e, ∃ A : Labels, (A.valid p e L ∧ Modelled A p e L) ∧ Guarded A p e L ∧
      N11_4Protected.ShieldsUsed A p e ∧ A.covers p e L (T e) := by
    intro e
    have hTe := hT e
    have hswap := hTe.2.2.2.2.2.2.2.1
    have hμ : 0 < (T e).margin := hTe.1
    obtain ⟨ρ1, hρ1, h1⟩ := hap e (T e) hTe
    set ρ : ℝ := min ρ1 (min (T e).margin 1 / 16) with hρ
    have hρ0 : 0 < ρ := lt_min hρ1 (div_pos (lt_min hμ one_pos) (by norm_num))
    have r1 : ρ ≤ 1 / 16 := (min_le_right _ _).trans
      (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num))
    have r2 : ρ ≤ (T e).margin / 16 := (min_le_right _ _).trans
      (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
    obtain ⟨d, δ, hδ, hg, ht, hh, hrouted, catchMid, catchEdge⟩ := hgeom e (T e) hTe ρ hρ0
    exact ⟨d.labels (d.Realized p e L (T e)),
      ⟨valid_of hg hL hswap, modelled_of hg hL hδ hrouted (h1 d δ hδ hg (ht.mono (min_le_left _ _)))⟩,
      guarded_of_held hTe hL1 hρ0 r1 r2 hg ht hh, fun i h j a b hf => realized_uses hf,
      covers_of hL hswap catchMid catchEdge⟩
  choose A hA using one
  exact ⟨A, ⟨⟨⟨fun e => (hA e).1.1, fun e => (hA e).1.2⟩, fun e => (hA e).2.1⟩,
    fun e => (hA e).2.2.1⟩, fun e => (hA e).2.2.2⟩

theorem schemeFor_admFix (hG : GeomLabels) : R11w.Jn.SchemeFor AdmFix := by
  intro k hk p hp hw
  obtain ⟨n, a, ha, h⟩ := schemeFor_of hG k hk p hp hw
  refine ⟨n, a, ha, h.mono fun L hL T hT => ?_⟩
  obtain ⟨A, hA, hc⟩ := hL T hT
  exact ⟨A, hA.1, hc⟩

end IGBlueprint.Lib.N11_4Geo
