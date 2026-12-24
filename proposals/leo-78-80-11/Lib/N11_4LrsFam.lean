import IGBlueprint.Lib.N11_4LrsExi
import IGBlueprint.Lib.N11_4GekTop

/-!
# Node 11.4, the room clause for the labels: the labels of the middle family

`familyRoom`: `N11_4Gek.familyKept` for a family in the open half plane, with labels which have the clause `Exits` too.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N11_4Lrs
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4GeoA IGBlueprint.Lib.N11_4Geo IGBlueprint.Lib.N11_4Gek
open IGBlueprint.Lib.N11_4La IGBlueprint.R11w.Rom
open IGBlueprint.Lib.N11_4Fam (Cell)
open IGBlueprint.Lib.N11_4Md (box tubeOf)
attribute [local irreducible] sdist
attribute [-instance] IGBlueprint.curveTopology
attribute [local instance] IGBlueprint.Lib.CurveBorel.sphMetric

/-- The labels of a family in the open half plane, with `Stay` and `Exits`. -/
def FamilyRoom : Prop :=
  ∀ᶠ L : ℝ in atTop, ∀ (e : End) (K : Set Curve), FamOK K → (∀ c ∈ K, c.trace ⊆ half) → ∀ n1 n2 m : ℝ, Levels n1 n2 m →
    ∀ ρ : ℝ, 0 < ρ → ∀ margin : ℝ, 0 < margin →
      ∃ (J : Type) (_ : Finite J) (lab : J → ArcLabel) (G : J → BoxData) (P : J → Set Curve) (N0 : ℕ),
        (∀ j, LabelOK e L ρ n1 n2 m K N0 (lab j) (G j) (P j) ∧ Stay e L n1 (lab j).broad ∧ Exits e L (lab j) (P j)) ∧
        ∀ c, halfChord c → c.Simple → subarcIn K (40 * L) margin c →
          (∀ i, noReturn (gatesK i * L) (L / 10) c) →
          ∃ j, (lab j).uses e false c ∧ (lab j).uses e true c

theorem familyRoom : FamilyRoom := by
  filter_upwards [eventually_ge_atTop (40 : ℝ)] with L hL40
  intro e K hK hKh n1 n2 m hn ρ hρ margin hmargin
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
  have thin : ∀ m ∈ ModsK e L K, ∃ C : Cell e L (δ0 / 4) n1 n2 m, Thin C := fun m hm => by
    obtain ⟨⟨h3, h4⟩, -⟩ := mods_good hL hK (modsK_sub hm)
    refine exists_thin hL hr h1 h12 h19 h3 h4 ?_
    obtain ⟨c, hc, rfl⟩ := hm.1
    have e1 : (Lib.N11_4Ar.model e c).trace = e.turn '' (e.outward c).trace := Lib.N30_2Trace.trace_map _ (N11_4Md.turn_cont e)
    rw [e1, Lib.N11_4La.trace_outward]
    rintro _ ⟨q, hq, rfl⟩
    obtain ⟨z, hz, rfl⟩ := hKh c hc hq
    exact N11_4Md.turn_half e hz
  obtain ⟨T, C, S, hmem', hnet, hS⟩ := exists_pieces (e := e) (L := L) (r := δ0 / 4) (n1 := n1) (n2 := n2)
    (r' := δ0 / 4) hr hΛk (Φ := fun _ C => Thin C) thin
  have hmem := fun μ => (hmem' μ).1
  choose G hG using fun j : (Σ μ : T, {c // c ∈ S μ}) =>
    cell_ok (C j.1) hs hL40 hn (mods_ret (modsK_sub (hmem j.1))) hΛc sound j.2.1
  refine ⟨Σ μ : T, {c // c ∈ S μ}, inferInstance, _, G, _, 2 + ∑ μ : T, (C μ).K,
    fun j => ⟨{ hG j with box := fun N hN => (hG j).box N (le_trans ?_ hN) },
      cell_stay (C j.1) hs hL40 h1 (ret_new hn (modsK_ret (hmem j.1))),
      exits_of_thin (C j.1) (hmem' j.1).2 hL (by rcases hn with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> norm_num)⟩, ?_⟩
  · have := Finset.single_le_sum (f := fun μ : T => (C μ).K) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ j.1)
    omega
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

end IGBlueprint.Lib.N11_4Lrs
