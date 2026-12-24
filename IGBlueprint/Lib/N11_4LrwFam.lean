import IGBlueprint.Lib.N11_4LrwSet
import IGBlueprint.Lib.N11_4GekTop

/-!
# Node 11.4, the short curve at a label: the labels of a family

`familyShort`: `N11_4Gek.familyKept`, with labels which have the clauses `Faces` and `Snug` too, for middles and for shields.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N11_4Lrw
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4GeoA IGBlueprint.Lib.N11_4Geo IGBlueprint.Lib.N11_4Gek
open IGBlueprint.Lib.N11_4La IGBlueprint.R11w.Rom
open IGBlueprint.Lib.N11_4Fam (Cell)
open IGBlueprint.Lib.N11_4Md (box boxPatch tubeOf)
attribute [local irreducible] sdist
attribute [-instance] IGBlueprint.curveTopology
attribute [local instance] IGBlueprint.Lib.CurveBorel.sphMetric

section
variable {e : End} {L ρ δ r r' n1 n2 : ℝ} {μ : Curve}

/-- `N11_4Geo.cell_ok`, with the clause `Snug`. -/
theorem cell_snug {m : ℝ} {K : Set Curve} (C : Cell e L r n1 n2 μ) (hs : Scale ρ L δ r r')
    (hL : 40 ≤ L) (hn : Levels n1 n2 m) (hret : ∀ i, noReturn (gates i * L) (L / 10) μ)
    (hΛc : IsCompact (Lib.N11_4Fam.Fam e L (fun i => gates i * L) K))
    (hΛ : Sound e L (Lib.N11_4Fam.Fam e L (fun i => gates i * L) K)) (c0 : Curve) :
    ∃ G, LabelOK e L ρ n1 n2 m K (C.K + 2)
      (cellLabel L C (piece C (Lib.N11_4Fam.Fam e L (fun i => gates i * L) K) c0 r')) G
      (piece C (Lib.N11_4Fam.Fam e L (fun i => gates i * L) K) c0 r') ∧
      Snug (cellLabel L C (piece C (Lib.N11_4Fam.Fam e L (fun i => gates i * L) K) c0 r')) G
        (piece C (Lib.N11_4Fam.Fam e L (fun i => gates i * L) K) c0 r') := by
  have hL0 : 0 < L := by linarith
  have h1 : 1 ≤ n1 := by rcases hn with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> norm_num
  have h2 : 1 ≤ n2 := by rcases hn with ⟨-, h, -⟩ | ⟨-, h, -⟩ <;> rw [h] <;> norm_num
  obtain ⟨G, gbox, gend, gout, gK, gv, gi, gl⟩ := cell_box (r' := r') C hL0 h1 hΛc hΛ c0
  obtain ⟨tv, nn, p0, tl, -, tn, -⟩ := tube_of_cell C hL0 h1 C.MK
  obtain ⟨tv', -, -, tl', -, tn', -⟩ := tube_of_cell C hL0 h2 le_rfl
  obtain ⟨k1, k2, k3⟩ := cell_held C hs hL hn hret
  refine ⟨G, ⟨rfl, ⟨box_valid' C, area_band C hL0, tv, tv'⟩, ?_, fun N hN =>
    ⟨gbox, gend, gout, gv N hN, gl, fun c _ _ hu => ?_⟩, gi,
    ⟨cell_through C hL0 h1 C.MK, cell_through C hL0 h2 le_rfl⟩, C.fol, ⟨tl, tl'⟩,
    Lib.N10_9Fin.compact_curves (piece_compact C hΛc c0), fun x hx => cell_under C hx,
    fun x hx => cell_arcs C hΛ hx, cell_tight C hs hL0 h1 h2 hΛ gK, cell_lane C, k1, ⟨k2, k3⟩,
    fun x a ha has hu => cell_ready C hL0 h1 h2 hΛ gK ha has hu⟩, ?_, ?_, fun x hx => ?_⟩
  · intro T hT i hi
    rcases hT with rfl | hT
    · exact inter_subset_left.trans (tn i hi)
    · obtain rfl := mem_singleton_iff.1 hT
      exact inter_subset_left.trans (tn' i hi)
  · rw [gbox, gK]
    obtain ⟨hpass, hchk, -⟩ := hu
    exact (crossing_mem C hΛ hpass hchk.1).1
  · change 0 < (broad C).n - 1
    rw [show (broad C).n = C.M + 2 from nn]; omega
  · change vMid (box e C.H) ⊆ closure ((broad C).patch 0)
    rw [show (broad C).patch 0 = (box e C.H).F '' boxPatch from p0]
    refine Subset.trans (image_mono ?_) subset_closure
    rintro z ⟨-, h3, h4⟩
    exact ⟨by rw [h3]; constructor <;> norm_num, h4.trans_lt (by norm_num)⟩
  · rw [gK] at hx
    obtain ⟨y, hy, a, -, b, -, -, rfl⟩ := hx.1
    exact ⟨y, hy, Lib.N46_1.part_trace_subset y a b⟩

end

/-- The labels of a family, with `Stay`, `Faces` and `Snug`. -/
def FamilyShort : Prop :=
  ∀ᶠ L : ℝ in atTop, ∀ (e : End) (K : Set Curve), FamOK K → ∀ n1 n2 m : ℝ, Levels n1 n2 m →
    ∀ ρ : ℝ, 0 < ρ → ∀ margin : ℝ, 0 < margin →
      ∃ (J : Type) (_ : Finite J) (lab : J → ArcLabel) (G : J → BoxData) (P : J → Set Curve) (N0 : ℕ),
        (∀ j, LabelOK e L ρ n1 n2 m K N0 (lab j) (G j) (P j) ∧ Stay e L n1 (lab j).broad ∧ Faces e L (lab j) (P j) (∀ c ∈ K, c.trace ⊆ half) ∧
          Snug (lab j) (G j) (P j)) ∧
        ∀ c, halfChord c → c.Simple → subarcIn K (40 * L) margin c →
          (∀ i, noReturn (gatesK i * L) (L / 10) c) →
          ∃ j, (lab j).uses e false c ∧ (lab j).uses e true c

theorem turn_open (e : End) : MapsTo e.turn half half := by
  rintro _ ⟨z, hz, rfl⟩
  exact N11_4Md.turn_half e hz

theorem familyShort : FamilyShort := by
  filter_upwards [eventually_ge_atTop (40 : ℝ)] with L hL40
  intro e K hK n1 n2 m hn ρ hρ margin hmargin
  have hL : 0 < L := by linarith
  obtain ⟨δ0, hδ0, rel⟩ := Lib.N11_4Re.rel_of_sdist (25 * L)
    (lt_min hρ (by norm_num : (0 : ℝ) < 1 / 2))
  have hs : Scale ρ L δ0 (δ0 / 4) (δ0 / 4) := ⟨by linarith, hδ0, rel, le_rfl, le_rfl⟩
  have hr : 0 < δ0 / 4 := by linarith
  have hΛc : IsCompact (Mods e L K) := Lib.N11_4Fam.fam_compact hK.compact e L _
  have hΛk : IsCompact (ModsK e L K) := Lib.N11_4Fam.fam_compact hK.compact e L _
  have sound : Sound e L (Mods e L K) := fun m hm => (mods_good hL hK hm).2
  obtain ⟨h1, h12, h19⟩ : 1 ≤ n1 ∧ n1 + 2 ≤ n2 ∧ n2 ≤ 19 := by
    rcases hn with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;> norm_num
  have tr : ∀ m ∈ ModsK e L K, ∃ c ∈ K, m.trace = e.turn '' c.trace := fun m hm => by
    obtain ⟨c, hc, rfl⟩ := hm.1
    have e1 : (Lib.N11_4Ar.model e c).trace = e.turn '' (e.outward c).trace := Lib.N30_2Trace.trace_map _ (N11_4Md.turn_cont e)
    exact ⟨c, hc, by rw [e1, Lib.N11_4La.trace_outward]⟩
  have slim : ∀ m ∈ ModsK e L K, ∃ C : Cell e L (δ0 / 4) n1 n2 m, Slim C := fun m hm => by
    obtain ⟨⟨h3, h4⟩, -⟩ := mods_good hL hK (modsK_sub hm)
    refine exists_slim hL hr h1 h12 h19 h3 h4 ?_
    obtain ⟨c, hc, e1⟩ := tr m hm
    rw [e1]
    rintro _ ⟨q, hq, rfl⟩
    exact (turn_open e).closure (N11_4Md.turn_cont e) ((hK.simple c hc).2 hq)
  obtain ⟨T, C, S, hmem', hnet, hS⟩ := N11_4Lrs.exists_pieces (e := e) (L := L) (r := δ0 / 4) (n1 := n1) (n2 := n2)
    (r' := δ0 / 4) hr hΛk (Φ := fun _ C => Slim C) slim
  have hmem := fun μ => (hmem' μ).1
  choose G hG using fun j : (Σ μ : T, {c // c ∈ S μ}) =>
    cell_snug (C j.1) hs hL40 hn (mods_ret (modsK_sub (hmem j.1))) hΛc sound j.2.1
  refine ⟨Σ μ : T, {c // c ∈ S μ}, inferInstance, _, G, _, 2 + ∑ μ : T, (C μ).K,
    fun j => ⟨{ (hG j).1 with box := fun N hN => (hG j).1.box N (le_trans ?_ hN) },
      cell_stay (C j.1) hs hL40 h1 (ret_new hn (modsK_ret (hmem j.1))),
      faces_of_slim (C j.1) (hmem' j.1).2 hL (by rcases hn with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> norm_num) fun h => ?_, (hG j).2⟩, ?_⟩
  · have := Finset.single_le_sum (f := fun μ : T => (C μ).K) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ j.1)
    omega
  · obtain ⟨c, hc, e1⟩ := tr _ (hmem j.1)
    rw [e1]
    rintro _ ⟨q, hq, rfl⟩
    exact turn_open e (h c hc hq)
  intro c _ hcs hsub hret
  obtain ⟨u, t, hu, hut, ht, hcK, hbef, haft⟩ := hsub
  obtain ⟨hm, a, b, ha, hab, hb, hmid, hout⟩ := Lib.N11_4Fam.mem_fam (e := e) hL hmargin
    (gatesK_sym e L) hcs hu hut ht hcK hbef haft hret
  obtain ⟨μ, hμd⟩ := hnet _ hm
  rw [hmid] at hm hμd
  obtain ⟨-, -, -, α₁, hα₁, β₁, hβ₁, -, -, hfromV₁, hthr₁, -, -, harc₁⟩ :=
    Lib.N11_4Fam.arc_of_fit hL (C μ) (Λ := ModsK e L K) (d := e.outward c)
      (Lib.N11_4Ce.simple_outward e hcs) ha hab hb hm hμd hout
  obtain ⟨hP, hbr, hlo, α, hα, β, hβ, hαβ, -, hfromV, hthr, -, -, harc⟩ :=
    Lib.N11_4Fam.arc_of_fit hL (C μ) (Λ := Mods e L K) (d := e.outward c)
      (Lib.N11_4Ce.simple_outward e hcs) ha hab hb (modsK_sub hm) hμd hout
  have same : (e.outward c).part α₁ β₁ = (e.outward c).part α β := by
    rw [← hthr₁, ← hthr, ← hfromV₁, ← hfromV]
  rw [same] at harc₁
  obtain ⟨c0, hc0, hdist⟩ := (hS μ).2 _ harc₁
  have hy : (e.outward c).part α β ∈ piece (C μ) (Mods e L K) c0 (δ0 / 4) :=
    ⟨harc, mem_closedBall.2 hdist⟩
  have hchk : (box e (C μ).H).fromV (e.outward c) ∈
      checkArc e L (piece (C μ) (Mods e L K) c0 (δ0 / 4)) := by
    rw [hfromV]
    exact check_of_arc hL hα hthr hy fun i => by
      have := hret (Fin.castAdd 4 i)
      rwa [gatesK_old] at this
  exact ⟨⟨μ, c0, hc0⟩, ⟨hP.passes, hchk, hbr⟩, ⟨hP.passes, hchk, hlo⟩⟩

end IGBlueprint.Lib.N11_4Lrw
