import IGBlueprint.Lib.N11_4GeoFam
import IGBlueprint.Lib.N11_4RomDef

/-!
# Node 11.4: labels which do not double back, one family

`gatesK`: the gates of `N11_4GeoStmt` and the four gates `±33/4`, `±49/4`.  `cell_stay`: for a model with the gate `n1 + 1/4`
the broad tube of its cell has the clause `Stay` of the room lemma (`N11_4RomCht`).  `familyKept`: the labels of the family whose
models keep all gates of `gatesK`; they have the clauses `LabelOK` of `N11_4GeoCut` and `Stay`, and every chord which passes the
test with `gatesK` uses one of them.  The files `N11_4Geo*` are used as they are.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N11_4Gek
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4GeoA IGBlueprint.Lib.N11_4Geo
open IGBlueprint.Lib.N11_4La IGBlueprint.R11w.Rom
open IGBlueprint.Lib.N11_4Fam (Cell)
open IGBlueprint.Lib.N11_4Md (box tubeOf)
attribute [local irreducible] sdist
attribute [-instance] IGBlueprint.curveTopology
attribute [local instance] IGBlueprint.Lib.CurveBorel.sphMetric

/-! ### The gates -/

/-- The four new gates. -/
def more : Fin 4 → ℝ := ![33 / 4, 49 / 4, -(33 / 4), -(49 / 4)]

/-- The gates of `N11_4GeoStmt`, and the four new ones. -/
def gatesK : Fin (24 + 4) → ℝ := Fin.append gates more

theorem gatesK_old (i : Fin 24) : gatesK (Fin.castAdd 4 i) = gates i := Fin.append_left _ _ i

theorem gatesK_new (i : Fin 4) : gatesK (Fin.natAdd 24 i) = more i := Fin.append_right _ _ i

theorem gatesK_neg (i : Fin (24 + 4)) : ∃ j, gatesK j = -gatesK i := by
  induction i using Fin.addCases with
  | left i =>
    obtain ⟨j, hj⟩ := gates_neg i
    exact ⟨Fin.castAdd 4 j, by rw [gatesK_old, gatesK_old, hj]⟩
  | right i =>
    refine ⟨Fin.natAdd 24 (![2, 3, 0, 1] i), ?_⟩
    rw [gatesK_new, gatesK_new]
    fin_cases i <;> simp [more]

theorem gatesK_cover : coversGates gatesK := by
  refine ⟨fun i => ?_, fun s h hh => ?_⟩
  · induction i using Fin.addCases with
    | left i => rw [gatesK_old]; exact gates_cover.1 i
    | right i => rw [gatesK_new]; fin_cases i <;> norm_num [more, abs_le]
  · obtain ⟨i, hi⟩ := gates_cover.2 s h hh
    exact ⟨Fin.castAdd 4 i, by rw [gatesK_old, hi]⟩

theorem gatesK_sym (e : End) (L : ℝ) : ∀ i, ∃ j, gatesK j * L = -e.sign * (gatesK i * L) := by
  intro i
  cases e
  · exact ⟨i, by simp [End.sign]⟩
  · obtain ⟨j, hj⟩ := gatesK_neg i
    exact ⟨j, by simp [End.sign, hj]⟩

/-- A test with the new gates is a test with the old ones. -/
theorem valid_old {T : BandTests} {p : Profile} {e : End} {L : ℝ} (hT : T.valid p e 40 L (fun i => gatesK i * L)) :
    T.valid p e 40 L (fun i => gates i * L) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hT
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, fun v hv hv' => ?_⟩
  obtain ⟨r1, r2, r3, r4, r5, r6⟩ := h9 v hv hv'
  exact ⟨r1, r2, r3, r4, r5, fun i c hc => by
    have h : noReturn (gatesK (Fin.castAdd 4 i) * L) (L / 10) c := r6 (Fin.castAdd 4 i) c hc
    rwa [gatesK_old] at h⟩

/-! ### The tube of one cell -/

/-- The broad tube of a cell whose model has the gate `n1 + 1/4` does not double back in its last band. -/
theorem cell_stay {e : End} {L r n1 n2 r' ρ δ : ℝ} {μ : Curve} (C : Cell e L r n1 n2 μ) (hs : Scale ρ L δ r r')
    (hL : 40 ≤ L) (h1 : 1 ≤ n1) (hret : noReturn (-((n1 + 1 / 4) * L)) (L / 10) μ) : Stay e L n1 (broad C) := by
  have hc := cell_climb C hs hL (n := n1 + 1) C.MK hret (by linarith) (by linarith)
  have same : ∀ k, k ≤ C.M → (tubeOf e C.H μ C.p C.ρ L (n1 + 1) C.M).patch k = (broad C).patch k := by
    intro k hk
    unfold broad
    rcases Nat.eq_zero_or_pos k with rfl | h0
    · rw [N11_4Geo.patch_first C, N11_4Geo.patch_first C]
    · unfold tubeOf
      rw [N11_4Tu.patch_disc h0.ne' hk, N11_4Tu.patch_disc h0.ne' hk]
  intro k l hkl hl hmeet
  have hl' : l + 1 < C.M + 2 := hl
  have h := hc k l hkl (show l < C.M + 2 by omega) (by
    rw [same k (by omega), Set.not_disjoint_iff_nonempty_inter, show n1 + 1 / 4 + 1 / 4 = n1 + 1 / 2 by ring]
    exact hmeet)
  rwa [same l (by omega), show n1 + 1 / 4 - 1 / 4 = n1 by ring] at h

/-! ### One family -/

/-- The model chords of a family which keep all gates of `gatesK`. -/
abbrev ModsK (e : End) (L : ℝ) (K : Set Curve) : Set Curve := Lib.N11_4Fam.Fam e L (fun i => gatesK i * L) K

theorem modsK_ret {e : End} {L : ℝ} {K : Set Curve} {m : Curve} (hm : m ∈ ModsK e L K) :
    ∀ i, noReturn (gatesK i * L) (L / 10) m := fun i => mem_iInter.1 hm.2.2 i

theorem modsK_sub {e : End} {L : ℝ} {K : Set Curve} : ModsK e L K ⊆ Mods e L K := fun m hm =>
  ⟨hm.1, hm.2.1, mem_iInter.2 fun i => by
    have := modsK_ret hm (Fin.castAdd 4 i)
    rwa [gatesK_old] at this⟩

theorem ret_new {L n1 n2 m : ℝ} (hn : Levels n1 n2 m) {μ : Curve}
    (h : ∀ i, noReturn (gatesK i * L) (L / 10) μ) : noReturn (-((n1 + 1 / 4) * L)) (L / 10) μ := by
  rcases hn with ⟨rfl, -, -⟩ | ⟨rfl, -, -⟩
  · have := h (Fin.natAdd 24 2)
    rw [gatesK_new] at this
    rwa [show more 2 * L = -((8 + 1 / 4) * L) by change -(33 / 4) * L = _; ring] at this
  · have := h (Fin.natAdd 24 3)
    rw [gatesK_new] at this
    rwa [show more 3 * L = -((12 + 1 / 4) * L) by change -(49 / 4) * L = _; ring] at this

/-- The labels of one family for the test with the new gates. -/
def FamilyKept : Prop :=
  ∀ᶠ L : ℝ in atTop, ∀ (e : End) (K : Set Curve), FamOK K → ∀ n1 n2 m : ℝ, Levels n1 n2 m →
    ∀ ρ : ℝ, 0 < ρ → ∀ margin : ℝ, 0 < margin →
      ∃ (J : Type) (_ : Finite J) (lab : J → ArcLabel) (G : J → BoxData) (P : J → Set Curve) (N0 : ℕ),
        (∀ j, LabelOK e L ρ n1 n2 m K N0 (lab j) (G j) (P j) ∧ Stay e L n1 (lab j).broad) ∧
        ∀ c, halfChord c → c.Simple → subarcIn K (40 * L) margin c →
          (∀ i, noReturn (gatesK i * L) (L / 10) c) →
          ∃ j, (lab j).uses e false c ∧ (lab j).uses e true c

theorem familyKept : FamilyKept := by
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
  obtain ⟨T, C, S, hmem, hnet, hS⟩ := Lib.N11_4Fam.exists_pieces (e := e) (r := δ0 / 4)
    (r' := δ0 / 4) hL hr hr h1 h12 h19 hΛk fun m hm => (mods_good hL hK (modsK_sub hm)).1
  choose G hG using fun j : (Σ μ : T, {c // c ∈ S μ}) =>
    cell_ok (C j.1) hs hL40 hn (mods_ret (modsK_sub (hmem j.1))) hΛc sound j.2.1
  refine ⟨Σ μ : T, {c // c ∈ S μ}, inferInstance, _, G, _, 2 + ∑ μ : T, (C μ).K,
    fun j => ⟨{ hG j with box := fun N hN => (hG j).box N (le_trans ?_ hN) },
      cell_stay (C j.1) hs hL40 h1 (ret_new hn (modsK_ret (hmem j.1)))⟩, ?_⟩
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

end IGBlueprint.Lib.N11_4Gek
