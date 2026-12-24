import IGBlueprint.Lib.N11_4TfaNrm

/-! # Node 11.4, the third gate: compactness

`closed_triples`: the triples of points which the curves of a compact family visit in this order form a closed set. `gap_simple`: if the curves are simple,
the points before a visit of a far level and those after it have a distance bounded below. -/

set_option autoImplicit false
open Set Filter Topology

noncomputable section

namespace IGBlueprint.Lib.N11_4Tfa
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rdm2 IGBlueprint.Lib.N11_4Tfg

local notation "I" => unitInterval

/-- Three points visited in this order. -/
def trip (K : Set Curve) : Set (Sph × Sph × Sph) := {z | ∃ y ∈ K, ∃ a b c : ℝ, a ∈ I ∧ c ∈ I ∧ a ≤ b ∧ b ≤ c ∧ y.run a = z.1 ∧ y.run b = z.2.1 ∧ y.run c = z.2.2}

theorem trip_one (d : Curve) : IsClosed (trip {d}) := by
  have h : trip {d} = (fun u : I × I × I => (d.rep u.1, d.rep u.2.1, d.rep u.2.2)) '' {u | u.1 ≤ u.2.1 ∧ u.2.1 ≤ u.2.2} := by
    ext z
    constructor
    · rintro ⟨y, rfl, a, b, c, ha, hc, hab, hbc, e1, e2, e3⟩
      refine ⟨(⟨a, ha⟩, ⟨b, ha.1.trans hab, hbc.trans hc.2⟩, ⟨c, hc⟩), ⟨hab, hbc⟩, ?_⟩
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · exact (N17_2Chart.run_coe _ ⟨a, ha⟩).symm.trans e1
      · exact (N17_2Chart.run_coe _ ⟨b, ha.1.trans hab, hbc.trans hc.2⟩).symm.trans e2
      · exact (N17_2Chart.run_coe _ ⟨c, hc⟩).symm.trans e3
    · rintro ⟨⟨a, b, c⟩, ⟨hab, hbc⟩, rfl⟩
      exact ⟨d, rfl, a, b, c, a.2, c.2, hab, hbc, N17_2Chart.run_coe _ a, N17_2Chart.run_coe _ b, N17_2Chart.run_coe _ c⟩
  rw [h]
  have hc : Continuous fun u : I × I × I => (d.rep u.1, d.rep u.2.1, d.rep u.2.2) := by
    have := d.rep.continuous
    fun_prop
  refine (IsCompact.image ?_ hc).isClosed
  exact ((isClosed_le continuous_fst (continuous_fst.comp continuous_snd)).inter
    (isClosed_le (continuous_fst.comp continuous_snd) (continuous_snd.comp continuous_snd))).isCompact

attribute [local instance] CurveBorel.sphMetric in
/-- **The triples of a compact family form a closed set.** -/
theorem closed_triples {K : Set Curve} (hK : compactCurves K) : IsClosed (trip K) := by
  refine IsSeqClosed.isClosed fun p q hp hq => ?_
  choose y hy a b c ha hc hab hbc e1 e2 e3 using hp
  obtain ⟨d, hd, φ, hφ, hl⟩ := hK.2 y hy
  have key : q ∈ trip {d} := by
    refine (trip_one d).closure_subset (Metric.mem_closure_iff.2 fun ε hε => ?_)
    have h1 : ∀ᶠ n in atTop, (y (φ n)).fd d < ε / 2 := (hl : Tendsto _ _ _).eventually (gt_mem_nhds (half_pos hε))
    have h2 : ∀ᶠ n in atTop, dist (p (φ n)) q < ε / 2 := (hq.comp hφ.tendsto_atTop).eventually (Metric.ball_mem_nhds q (half_pos hε))
    obtain ⟨n, h1, h2⟩ := (h1.and h2).exists
    have h3 : matchCost (y (φ n)).rep d.rep < ε / 2 := by
      rwa [← CurveBorel.fd_ofRaw, N17_2Chart.ofRaw_rep, N17_2Chart.ofRaw_rep]
    obtain ⟨g, hg⟩ := CurveBorel.exists_mc_lt h3
    set m := φ n
    have hb : b m ∈ I := ⟨(ha m).1.trans (hab m), (hbc m).trans (hc m).2⟩
    have h4 : ∀ v : I, dist ((y m).run v) (d.rep (g v)) < ε / 2 := fun v => by
      rw [show (y m).run v = (y m).rep v from N17_2Chart.run_coe _ v]
      exact (CurveBorel.dist_le_sdist _ _).trans_lt ((CurveBorel.le_mc _ _ g v).trans_lt hg)
    refine ⟨(d.rep (g ⟨a m, ha m⟩), d.rep (g ⟨b m, hb⟩), d.rep (g ⟨c m, hc m⟩)), ⟨d, rfl, g ⟨a m, ha m⟩, g ⟨b m, hb⟩, g ⟨c m, hc m⟩, (g _).2, (g _).2,
      g.monotone (show (⟨a m, ha m⟩ : I) ≤ ⟨b m, hb⟩ from hab m), g.monotone (show (⟨b m, hb⟩ : I) ≤ ⟨c m, hc m⟩ from hbc m),
      N17_2Chart.run_coe _ _, N17_2Chart.run_coe _ _, N17_2Chart.run_coe _ _⟩, ?_⟩
    refine (dist_triangle _ (p m) _).trans_lt ?_
    have h5 : dist (p m) (d.rep (g ⟨a m, ha m⟩), d.rep (g ⟨b m, hb⟩), d.rep (g ⟨c m, hc m⟩)) < ε / 2 := by
      rw [Prod.dist_eq, Prod.dist_eq]
      refine max_lt ?_ (max_lt ?_ ?_)
      · rw [← e1 m]; exact h4 ⟨a m, ha m⟩
      · rw [← e2 m]; exact h4 ⟨b m, hb⟩
      · rw [← e3 m]; exact h4 ⟨c m, hc m⟩
    rw [dist_comm q]
    linarith
  obtain ⟨y', rfl, h⟩ := key
  exact ⟨_, hd, h⟩

/-- **Before and after a visit of a far level.** -/
theorem gap_simple (J : Junction) (hL : 0 < J.L) {K : Set Curve} (hK : compactCurves K) (hs : ∀ y ∈ K, y.Simple) :
    ∃ δ > 0, ∀ y ∈ K, ∀ a b c : ℝ, a ∈ I → c ∈ I → a ≤ b → b ≤ c → y.run a ∈ cap J 8 → y.run b ∉ lev J 11 → y.run c ∈ cap J 20 →
      δ ≤ rdist J (y.run c) (y.run a) := by
  set S : Set (Sph × Sph × Sph) := trip K ∩ {z | z.1 ∈ cap J 8 ∧ z.2.1 ∉ lev J 11 ∧ z.2.2 ∈ cap J 20} with hS
  have hSc : IsClosed S := (closed_triples hK).inter (((cap_closed J 8).preimage continuous_fst).inter
    (((lev_open J 11).isClosed_compl.preimage (continuous_fst.comp continuous_snd)).inter ((cap_closed J 20).preimage (continuous_snd.comp continuous_snd))))
  have hC : IsClosed ((fun z : Sph × Sph × Sph => (z.2.2, z.1)) '' S) :=
    (hSc.isCompact.image ((continuous_snd.comp continuous_snd).prodMk continuous_fst)).isClosed
  obtain ⟨δ, hδ, h⟩ := gap J hC (by
    rintro _ ⟨z, ⟨⟨y, hy, a, b, c, ha, hc, hab, hbc, e1, e2, e3⟩, h1, h2, h3⟩, rfl⟩
    refine ⟨h3.1, h1.1, fun e => h2 ?_⟩
    have e' : y.run c = y.run a := by rw [e1, e3]; exact e
    have h4 : c = a := hs y hy hc ha e'
    have h5 : b = a := le_antisymm (hbc.trans h4.le) hab
    rw [← e2, h5, e1]
    exact cap_lev hL (by norm_num) h1)
  exact ⟨δ, hδ, fun y hy a b c ha hc hab hbc h1 h2 h3 => h _ _ ⟨(y.run a, y.run b, y.run c), ⟨⟨y, hy, a, b, c, ha, hc, hab, hbc, rfl, rfl, rfl⟩, h1, h2, h3⟩, rfl⟩⟩

end IGBlueprint.Lib.N11_4Tfa
