import IGBlueprint.Lib.N11_4GeoOne
import IGBlueprint.Lib.N11_4GeoRtsPf

/-!
# Node 11.4: the labels of one family, and `GeomLabels`

`familyStep`: the models of the chords of one family which keep the gates form a compact set; finitely
many cells and finitely many small pieces of their arcs give the labels.  From the first half of the draft
`geom_labels` of the other group.  `geomLabels` is the assembly with `routesStep`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N11_4Geo
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4GeoA
open IGBlueprint.Lib.N11_4La
open IGBlueprint.Lib.N11_4Md (box)
attribute [local irreducible] sdist
attribute [-instance] IGBlueprint.curveTopology
attribute [local instance] IGBlueprint.Lib.CurveBorel.sphMetric

/-- The model chords of a family. -/
abbrev Mods (e : End) (L : ℝ) (K : Set Curve) : Set Curve :=
  Lib.N11_4Fam.Fam e L (fun i => gates i * L) K

section
variable {e : End} {L : ℝ} {K : Set Curve}

theorem mods_good (hL : 0 < L) (hK : FamOK K) {m : Curve} (hm : m ∈ Mods e L K) :
    (Lib.N11_4Fam.Good e L m ∧ Lib.N11_4Fam.Anchored L m) ∧
      ∃ c, m = Lib.N11_4Ar.model e c ∧ c.Simple ∧ Lib.N11_4Fam.Good e L m := by
  obtain ⟨hg, c, hc, rfl⟩ := Lib.N11_4Fam.good_of_fam hL (fun c hc => (hK.simple c hc).1)
    ⟨0, show (0 : ℝ) * L = 0 from zero_mul L⟩ ⟨23, show (-20 : ℝ) * L = -(20 * L) by ring⟩
    ⟨13, show (-4 : ℝ) * L = -(4 * L) by ring⟩ ⟨2, show (7 : ℝ) * L = 7 * L from rfl⟩ hm
  refine ⟨⟨hg, ?_⟩, c, rfl, (hK.simple c hc).1, hg⟩
  rcases hK.shape with h | ⟨s, h⟩
  · exact Lib.N11_4Fam.anchored_open hL (hK.simple c hc).1 (h c hc) hg
  · exact Lib.N11_4Fam.anchored_closed hL (hK.simple c hc).1 (hK.simple c hc).2 (h c hc).1
      (h c hc).2 hg

theorem mods_ret {m : Curve} (hm : m ∈ Mods e L K) : ∀ i, noReturn (gates i * L) (L / 10) m :=
  fun i => mem_iInter.1 hm.2.2 i

/-- A chord which passes the test of the family passes the arc test of a piece round its arc. -/
theorem check_of_arc (hL : 0 < L) {c : Curve} {α β : ℝ} (hα : α ∈ unitInterval) {P : Set Curve}
    (hthr : ((e.outward c).part α 1).through (e.near (-(20 * L)))ᶜ = (e.outward c).part α β)
    (hy : (e.outward c).part α β ∈ P) (hret : ∀ i, noReturn (gates i * L) (L / 10) c) :
    (e.outward c).part α 1 ∈ checkArc e L P := by
  refine ⟨?_, fun h hh s => ?_⟩
  · rw [hthr]
    exact hy
  · have hh' : h ∈ ({0, 4, 7, 8, 11, 12, 15, 16} : Set ℝ) := by
      simp only [mem_insert_iff, mem_singleton_iff] at hh ⊢
      rcases hh with rfl | rfl | rfl <;> norm_num
    obtain ⟨i, hi⟩ := gates_val hh' s
    obtain ⟨j, hj⟩ := gates_sym e L i
    have hr' := hret j
    rw [show gates j * L = -e.sign * (s.sign * (h * L)) by rw [hj, hi]; ring] at hr'
    have hm' := Lib.N11_4Ar.noReturn_model (e := e) (c := c) (a := s.sign * (h * L))
      (d := L / 10) (by positivity) hr'
    exact Lib.N11_4Fam.ret_arc (e := e) (d := e.outward c) (by positivity) hα.1 hα.2 le_rfl hm'

end

theorem familyStep : FamilyStep := by
  filter_upwards [eventually_ge_atTop (40 : ℝ)] with L hL40
  intro e K hK n1 n2 m hn ρ hρ margin hmargin
  have hL : 0 < L := by linarith
  obtain ⟨δ0, hδ0, rel⟩ := Lib.N11_4Re.rel_of_sdist (25 * L)
    (lt_min hρ (by norm_num : (0 : ℝ) < 1 / 2))
  have hs : Scale ρ L δ0 (δ0 / 4) (δ0 / 4) := ⟨by linarith, hδ0, rel, le_rfl, le_rfl⟩
  have hr : 0 < δ0 / 4 := by linarith
  have hΛc : IsCompact (Mods e L K) := Lib.N11_4Fam.fam_compact hK.compact e L _
  have sound : Sound e L (Mods e L K) := fun m hm => (mods_good hL hK hm).2
  obtain ⟨h1, h12, h19⟩ : 1 ≤ n1 ∧ n1 + 2 ≤ n2 ∧ n2 ≤ 19 := by
    rcases hn with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;> norm_num
  obtain ⟨T, C, S, hmem, hnet, hS⟩ := Lib.N11_4Fam.exists_pieces (e := e) (r := δ0 / 4)
    (r' := δ0 / 4) hL hr hr h1 h12 h19 hΛc fun m hm => (mods_good hL hK hm).1
  choose G hG using fun j : (Σ μ : T, {c // c ∈ S μ}) =>
    cell_ok (C j.1) hs hL40 hn (mods_ret (hmem j.1)) hΛc sound j.2.1
  refine ⟨Σ μ : T, {c // c ∈ S μ}, inferInstance, _, G, _, 2 + ∑ μ : T, (C μ).K,
    fun j => { hG j with box := fun N hN => (hG j).box N (le_trans ?_ hN) }, ?_⟩
  · have := Finset.single_le_sum (f := fun μ : T => (C μ).K) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ j.1)
    omega
  intro c _ hcs hsub hret
  obtain ⟨u, t, hu, hut, ht, hcK, hbef, haft⟩ := hsub
  obtain ⟨hm, a, b, ha, hab, hb, hmid, hout⟩ := Lib.N11_4Fam.mem_fam (e := e) hL hmargin
    (gates_sym e L) hcs hu hut ht hcK hbef haft hret
  obtain ⟨μ, hμd⟩ := hnet _ hm
  rw [hmid] at hm hμd
  obtain ⟨hP, hbr, hlo, α, hα, β, hβ, hαβ, -, hfromV, hthr, -, -, harc⟩ :=
    Lib.N11_4Fam.arc_of_fit hL (C μ) (Λ := Mods e L K) (d := e.outward c)
      (Lib.N11_4Ce.simple_outward e hcs) ha hab hb hm hμd hout
  obtain ⟨c0, hc0, hdist⟩ := (hS μ).2 _ harc
  have hy : (e.outward c).part α β ∈ piece (C μ) (Mods e L K) c0 (δ0 / 4) :=
    ⟨harc, mem_closedBall.2 hdist⟩
  have hchk : (box e (C μ).H).fromV (e.outward c) ∈
      checkArc e L (piece (C μ) (Mods e L K) c0 (δ0 / 4)) := by
    rw [hfromV]
    exact check_of_arc hL hα hthr hy hret
  exact ⟨⟨μ, c0, hc0⟩, ⟨hP.passes, hchk, hbr⟩, ⟨hP.passes, hchk, hlo⟩⟩

theorem geomLabels : GeomLabels := geomLabels_of familyStep routesStep

end IGBlueprint.Lib.N11_4Geo
