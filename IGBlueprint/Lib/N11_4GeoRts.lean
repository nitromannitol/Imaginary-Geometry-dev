import IGBlueprint.Lib.N11_4GeoAsm

/-!
# Node 11.4: `GeomLabels` from the statement on one family and the one on routes

`Fams.single`: routes for each used label; `Fams.triple`: routes for a realized triple, which are apart;
`geomLabels_of : FamilyStep → RoutesStep → GeomLabels`.
From the draft `geom_labels` of the other group, cut into parts.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N11_4Geo
open IGBlueprint IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4GeoA

namespace Fams
variable {p : Profile} {e : End} {L ρ : ℝ} {T : BandTests} (A : Fams p e L ρ T)

/-- The tube of a label in which its route runs. -/
def tube (k : Kind p e) (j : A.J k) : Tube := if k.isNone then (A.lab k j).longer else (A.lab k j).broad

theorem single_one (hRt : RoutesStep) (k : Kind p e) (u : A.U k) :
    ∃ δ > 0, ∀ x ∈ (A.G k u.1).K, ∃ r, Route (A.tube k u.1) e (A.lab k u.1).B δ x r := by
  obtain ⟨c, hch, hcs, huse⟩ := u.2
  obtain ⟨δ, hδ, hR⟩ := hRt Unit e (fun _ => 0) (fun _ => (A.lab k u.1).B)
    (fun _ => A.tube k u.1) (fun _ => c) (fun _ => recorded (A.G k u.1)) (fun _ => (A.G k u.1).K)
    (fun _ => (A.ok k u.1).ready _ c hch hcs huse) (fun a b h => absurd (Subsingleton.elim a b) h)
  exact ⟨δ, hδ, fun x hx => let ⟨r, hr, _⟩ := hR (fun _ => x) (fun _ => hx); ⟨r (), hr ()⟩⟩

theorem single (hRt : RoutesStep) : ∃ δ > 0, A.Single δ := by
  obtain ⟨δ, hδ, h⟩ := common_radius (ι := Σ k, A.U k)
    (P := fun t δ => ∀ x ∈ (A.G t.1 t.2.1).K, ∃ r, Route (A.tube t.1 t.2.1) e (A.lab t.1 t.2.1).B δ x r)
    (fun _ _ _ _ hle h x hx => let ⟨r, hr⟩ := h x hx; ⟨r, route_mono hle hr⟩)
    (fun t => A.single_one hRt t.1 t.2)
  exact ⟨δ, hδ, fun k u => h ⟨k, u⟩⟩

/-- The offset of a kind in a triple. -/
def off (L : ℝ) (a b : ℕ) (k : Kind p e) : ℝ := k.elim (a * L) (fun _ => ((max a b : ℕ) : ℝ) * L)

/-- The labels of a triple. -/
def pick (i : Fin A.data.m) (h : Fin A.data.w) : ∀ k : Kind p e, A.J k
  | none => (A.em.symm i).1
  | some x => (A.ew.symm h x).1

/-- The labels and the chords of a realized triple are ready for their routes and apart. -/
theorem apart_triple (hT : T.valid p e 40 L (fun i => gates i * L)) (hL1 : 1 ≤ L) (hρ0 : 0 < ρ)
    (hρ1 : ρ ≤ 1 / 16) (hρ2 : ρ ≤ T.margin / 16) {i h j a b}
    (hf : A.data.Realized p e L T i h j a b) :
    ∃ chord : Kind p e → Curve,
      (∀ k, Ready e (A.lab k (A.pick i h k)).B (A.tube k (A.pick i h k)) (chord k)
        (A.G k (A.pick i h k)).K (recorded (A.G k (A.pick i h k)))) ∧
      ∀ k k', k ≠ k' → Sep e (off L a b k) (off L a b k') (A.lab k (A.pick i h k)).B
        (A.lab k' (A.pick i h k')).B (chord k) (chord k') (recorded (A.G k (A.pick i h k)))
        (recorded (A.G k' (A.pick i h k'))) := by
  have hL : 0 < L := by linarith
  obtain ⟨D, u, v, c, ⟨a0, at', -, -, t1⟩, ⟨Ui, Ui2⟩, -, Uc, -, muc, mcc, Suc, -, Scc⟩ :=
    config hT hL hρ0 hρ1 hρ2 (fun i => (A.okm i).narrower) hf
  have aL := at'.trans t1
  have t0 := a0.trans at'
  let orig : Kind p e → Curve := fun k => k.elim u (fun x => c x.1)
  let chord : Kind p e → Curve := fun k => moveHeight (e.sign * (D + off L a b k)) (orig k)
  have huse : ∀ k, Uses (A.lab k (A.pick i h k)) e (chord k) ∧
      (A.lab k (A.pick i h k)).uses e k.isNone (chord k) := by
    rintro (_ | x)
    · exact ⟨Ui, Ui2⟩
    · have h' := Uc x.1 x.2
      rw [A.edge_eq h x.1 x.2] at h'
      exact ⟨h', h'.2.2⟩
  have Lb : ∀ k, Lab ρ (30 * L) (e.sign * D) e (off L a b k) (e.sign * (D + off L a b k)) (orig k)
      (chord k) (A.lab k (A.pick i h k)).B (recorded (A.G k (A.pick i h k))) := by
    intro k
    obtain ⟨-, t2, t3, -⟩ := (A.ok k (A.pick i h k)).tight.1 _ (huse k).1
    exact lab_of (hugs_of_near t3) (fun x hx => hugs_of_near (t2 x hx))
  have lv : ∀ k : Kind p e, |e.sign * (D + off L a b k) - e.sign * (D + a * L)| + 30 * L + 1 ≤ 40 * L := by
    rintro (_ | x)
    · exact level_near a0 aL a0 aL hL1
    · exact level_near t0 t1 a0 aL hL1
  refine ⟨chord, fun k => (A.ok k _).ready _ (chord k) (huse k).1.1 (huse k).1.2.1 (huse k).2, ?_⟩
  rintro (_ | x) (_ | y) hne
  · exact absurd rfl hne
  · exact sep_of (Suc y.1) (Lb none) (Lb (some y)) (lv _) (lv _) (meet_moved (muc y.1))
  · exact sep_of (Suc x.1).swap (Lb (some x)) (Lb none) (lv _) (lv _)
      (meet_moved fun q q1 q2 => muc x.1 q q2 q1)
  · have hxy : x.1 ≠ y.1 := fun h' => hne (congrArg some (Subtype.ext h'))
    exact sep_of (Scc x.1 y.1 hxy) (Lb (some x)) (Lb (some y)) (lv _) (lv _)
      (meet_moved (mcc x.1 y.1 hxy))

open Classical in
/-- Routes for one realized triple. -/
theorem triple (hRt : RoutesStep) (hT : T.valid p e 40 L (fun i => gates i * L)) (hL1 : 1 ≤ L)
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 16) (hρ2 : ρ ≤ T.margin / 16) {i h j a b}
    (hf : A.data.Realized p e L T i h j a b) :
    ∃ δ > 0, Routed e δ (a * L) ((max a b : ℕ) * L) (A.data.mid i) (A.data.midF i) (A.data.edge h)
      (A.data.edgeF h) (fun s => e.wallValue (p.wall s) ≠ 0) := by
  obtain ⟨chord, hr, hs⟩ := A.apart_triple hT hL1 hρ0 hρ1 hρ2 hf
  obtain ⟨δ, hδ, hR⟩ := hRt _ e (off L a b) _ _ chord _ _ hr hs
  refine ⟨δ, hδ, fun x hx y hy => ?_⟩
  let yy : Kind p e → Curve := fun k => k.elim x (fun z => y z.1)
  have hyy : ∀ k, yy k ∈ (A.G k (A.pick i h k)).K := by
    rintro (_ | z)
    · exact hx
    · have h' := hy z.1 z.2
      rw [A.edgeF_eq h z.1 z.2] at h'
      exact h'
  obtain ⟨r, hr1, hr2⟩ := hR yy hyy
  let q : Side → Curve := fun s =>
    if hs : e.wallValue (p.wall s) ≠ 0 then r (some ⟨s, hs⟩) else x
  have qe : ∀ s (hs : e.wallValue (p.wall s) ≠ 0), q s = r (some ⟨s, hs⟩) :=
    fun s hs => dite_eq_left hs
  refine ⟨r none, q, hr1 none, fun s hs => ?_, fun s hs => ?_, fun s s' hss hs hs' => ?_⟩
  · rw [qe s hs, A.edge_eq h s hs]
    exact hr1 (some ⟨s, hs⟩)
  · rw [qe s hs]
    have a1 := hr2 none (some ⟨s, hs⟩) (by simp)
    have a2 := hr2 (some ⟨s, hs⟩) none (by simp)
    exact ⟨a1.1, a1.2, a2.2⟩
  · rw [qe s hs, qe s' hs']
    exact hr2 (some ⟨s, hs⟩) (some ⟨s', hs'⟩) (by simpa using hss)

/-- One buffer for all realized triples. -/
theorem triples (hRt : RoutesStep) (hT : T.valid p e 40 L (fun i => gates i * L)) (hL1 : 1 ≤ L)
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 16) (hρ2 : ρ ≤ T.margin / 16) :
    ∃ δ > 0, ∀ i h j a b, A.data.Realized p e L T i h j a b →
      Routed e δ (a * L) ((max a b : ℕ) * L) (A.data.mid i) (A.data.midF i) (A.data.edge h)
        (A.data.edgeF h) (fun s => e.wallValue (p.wall s) ≠ 0) := by
  obtain ⟨δ, hδ, R⟩ := common_radius
    (ι := Fin A.data.m × Fin A.data.w × Fin A.data.m × Fin 2 × Fin 2)
    (P := fun t δ => A.data.Realized p e L T t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2 →
      Routed e δ ((t.2.2.2.1 : ℕ) * L) ((max (t.2.2.2.1 : ℕ) (t.2.2.2.2 : ℕ) : ℕ) * L)
        (A.data.mid t.1) (A.data.midF t.1) (A.data.edge t.2.1) (A.data.edgeF t.2.1)
        (fun s => e.wallValue (p.wall s) ≠ 0))
    (fun _ _ _ _ hle h hf => routed_mono hle (h hf))
    (fun t => by
      by_cases hf : A.data.Realized p e L T t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2
      · obtain ⟨δ, hδ, h⟩ := A.triple hRt hT hL1 hρ0 hρ1 hρ2 hf
        exact ⟨δ, hδ, fun _ => h⟩
      · exact ⟨1, one_pos, fun h => absurd h hf⟩)
  refine ⟨δ, hδ, fun i h j a b hf => ?_⟩
  exact R (i, h, j, ⟨a, Nat.lt_succ_of_le hf.1⟩, ⟨b, Nat.lt_succ_of_le hf.2.1⟩) hf

end Fams

/-- **`GeomLabels` from the two statements which are left.** -/
theorem geomLabels_of (hF : FamilyStep) (hRt : RoutesStep) : GeomLabels := by
  intro p _ _
  filter_upwards [exists_fams hF p, eventually_ge_atTop (1 : ℝ)] with L hfam hL1
  intro e T hT ρg hρg
  have hμ : 0 < T.margin := hT.1
  set ρ : ℝ := min ρg (min T.margin 1 / 16) with hρdef
  have hρ0 : 0 < ρ := lt_min hρg (div_pos (lt_min hμ one_pos) (by norm_num))
  have hρ1 : ρ ≤ 1 / 16 := (min_le_right _ _).trans
    (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num))
  have hρ2 : ρ ≤ T.margin / 16 := (min_le_right _ _).trans
    (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
  obtain ⟨A⟩ := hfam e T hT ρ hρ0
  obtain ⟨δ1, hδ1, R1⟩ := A.triples hRt hT hL1 hρ0 hρ1 hρ2
  obtain ⟨δ2, hδ2, R2⟩ := A.single hRt
  refine ⟨A.data, min δ1 δ2, lt_min hδ1 hδ2, A.geom hT ?_, A.tight.mono (min_le_left _ _), A.held_all,
    fun i h j a b hf => routed_mono (min_le_left _ _) (R1 i h j a b hf), A.got_mid hT, A.got_edge hT⟩
  intro k u x hx
  obtain ⟨r, hr⟩ := R2 k u x hx
  exact ⟨r, route_mono (min_le_right _ _) hr⟩

end IGBlueprint.Lib.N11_4Geo
