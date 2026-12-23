import IGBlueprint.Lib.N11_4SdaRoot
import IGBlueprint.Lib.N11_4SdaMtc

/-! # Node 11.4, the walk side: `ArrPart` over the corrected words

`arrPart_of_open`: `ArrPart AdmUsedK i k p` from `StayStep`, `OkStepX`, `GoodStepW`, `CarryStepW`; part 4 (`matchStepX`) is put in. The proof is that of `N11_4SdaRoot`. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Sda
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sde
open IGBlueprint.Lib.N11_4Geo IGBlueprint.Lib.N11_3Fin
open Strand (Based)

variable {A : Scheme}

section
variable {Φ : Strand A} {r : Side → ℝ} {N₀ : ℕ} {B₀ : ℝ} {a b : Side → ℝ} {x y : Curve} {u : Curve × Curve} {m : Curve} {d : ChordData}

theorem FineX.key (h : FineX Φ r N₀ B₀ a b x y u m d) : (chd Φ x y u m d).key Φ.J₁ (.walk Φ.s) = keyOf Φ x y m := Prod.ext rfl h.slit

theorem FineX.keyV (h : FineX Φ r N₀ B₀ a b x y u m d) (hx : restoreCurve (Φ.C.middle Φ.L Φ.D false x) (Φ.C.missing Φ.L Φ.D false x) = x) :
    N11_4Sda.keyV Φ.J₁ Φ.s Φ.D₁ (Φ.view x y, m) = keyOf Φ x y m := by
  refine Prod.ext (funext fun t => ?_) rfl
  show Φ.J₁.nearArc _ (if t = Φ.s then _ else restoreCurve (Φ.C.middle Φ.L Φ.D false x) (Φ.C.missing Φ.L Φ.D false x)) = Φ.J₁.nearArc _ (flk Φ x y t)
  by_cases ht : t = Φ.s
  · rw [ht, h.ray]; simp
  · rw [hx]; simp [flk, ht]

end

/-- **The arrival at a boxed end.** -/
theorem box_partX {i : Bool} {k : ℝ} (hk : ordinary k) {p : Profile} {L : ℝ} (hL : 64 ≤ L) (hA : N11_4Gek.AdmUsedK p L A) {J₀ J₁ : Junction}
    (hB : Based p L A (endB i) J₁) {s : Side} (hb : N11_4Sde.Boxed i (endB i) (p.wall s)) (h2 : MatchStepX)
    (h3 : ∃ (Dm : ℝ) (r : Side → ℝ) (N₀ : ℕ) (B₀ : ℝ) (a b : Side → ℝ), (∀ t, -2 < r t) ∧
      ∀ (C : Copy A) (D D₀ D₁ : ℝ), let Φ : Strand A := ⟨k, p, L, i, s, C, D, J₀, J₁, D₀, D₁⟩
        Φ.OK Dm → ∀ x y u m d, PlacedW Φ x y u m d → FineX Φ r N₀ B₀ a b x y u m d)
    (h4 : ∃ Dm : ℝ, ∀ (C : Copy A) (D D₀ D₁ : ℝ),
      let Φ : Strand A := ⟨k, p, L, i, s, C, D, J₀, J₁, D₀, D₁⟩
      Φ.OK Dm → ∃ (κ : Kernel ((View × (Curve × Curve)) × Curve) Curve) (G : Set ((View × (Curve × Curve)) × Curve)), IsFiniteKernel κ ∧ N11_4Rdd2.Ana G ∧
        (∀ x ∈ Φ.mids false, ∀ᵐ y ∂Φ.pre x, (∀ᵐ z ∂Φ.law₁ x y, ((Φ.view x y, z.1), z.2) ∈ G) ∧
          Φ.law₂ x y = Φ.law₁ x y ⊗ₘ ((κ.map (zoomEnd J₁.e (-(ht Φ)))).comap (fun z : (Curve × Curve) × Curve => ((Φ.view x y, z.1), z.2)) (by fun_prop))) ∧
        ∀ q ∈ G, ∃ x y d, PlacedW Φ x y q.1.2 q.2 d ∧ q.1.1 = Φ.view x y ∧ κ q = awl Φ d)
    (h5 : ∃ Dm Rc : ℝ, 0 < Rc ∧ ∀ (C : Copy A) (D D₀ D₁ : ℝ),
      let Φ : Strand A := ⟨k, p, L, i, s, C, D, J₀, J₁, D₀, D₁⟩
      Φ.OK Dm → ∀ R : ℝ, 0 ≤ R → p.clearEnds (D - 2*(R + Rc)) → ∀ x y x' y' u m m' d d', PlacedW Φ x y u m d → PlacedW Φ x' y' u m' d' →
        (Φ.view x y).2 = (Φ.view x' y').2 → Φ.Match (R + Rc) (Φ.view x y).1 (Φ.view x' y').1 (u.1.join m) (u.1.join m') →
        (∀ t, OrderedMatch (J₁.e.near (ht Φ - R)) (flk Φ x y t) (flk Φ x' y' t)) ∧
        OrderedMatch (J₁.e.near (ht Φ - R)) (way u m) (way u m') ∧ keyOf Φ x y m = keyOf Φ x' y' m') :
    ∃ (M Dm : ℝ) (Q : Copy A → ℝ → N11_4Sde.ArrData), 0 < M ∧
      (∀ (C : Copy A) (D D₀ D₁ : ℝ), let Φ : Strand A := ⟨k, p, L, i, s, C, D, J₀, J₁, D₀, D₁⟩
        Φ.OK Dm → ArrHolds (Q C D) Φ M) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ R : ℝ in atTop, ∀ (C : Copy A) (D D₀ D₁ : ℝ), let Φ : Strand A := ⟨k, p, L, i, s, C, D, J₀, J₁, D₀, D₁⟩
        Φ.OK Dm → p.clearEnds (D - 2*R) → ArrNear (Q C D) Φ R ε := by
  obtain ⟨d3, r, N₀, B₀, ζ, ξ, hr, h3⟩ := h3
  obtain ⟨d4, h4⟩ := h4
  obtain ⟨d5, Rc, hRc, h5⟩ := h5
  have hs := boxed_ne hb
  have al : J₁.allows (.walk s) := by
    show J₁.e.wallValue (J₁.p.wall s) ≠ 0
    rw [hB.at_, hB.prof]; exact hs
  obtain ⟨N, B, δ, H, M₀, q, alt, place, W⟩ := arriveW hk hL hA hB hs hr N₀ B₀
  obtain ⟨e, fe, e1, e2⟩ := N11_4Rdr.complete_kernel hk W.valid.2.2.1
  choose R hR0 hR using fun j : ℕ => N11_4Rnr.nearStep k δ B H hk W.posδ W.posB W.posH N r hr _ W.valid (1/((j:ℝ)+1)) (by positivity)
  choose R' hR'0 hR' using fun j : ℕ => h2 J₁ s hB.ok al (hB.edge s al) r hr ζ ξ N₀ B₀ N B δ H W.posB W.posδ W.posH (R j) (hR0 j)
  let ρ : ℕ → ℝ := fun j => R' j + Rc
  let M := max M₀ (1/q)
  have hM : 0 < M := W.posM.trans_le (le_max_left _ _)
  have hq : 1/M ≤ q := by
    rw [one_div]
    exact inv_le_of_inv_le₀ W.posq (by rw [← one_div]; exact le_max_right _ _)
  have hval : ∀ e, (A e).valid p e L := hA.used.1.redraw.1
  let Dm := max (max d3 d4) (max d5 (40*L+1))
  have key : ∀ (C : Copy A) (D : ℝ), ∃ Q : N11_4Sde.ArrData, ∀ D₀ D₁, (⟨k, p, L, i, s, C, D, J₀, J₁, D₀, D₁⟩ : Strand A).OK Dm →
      FoundW Q (⟨k, p, L, i, s, C, D, J₀, J₁, D₀, D₁⟩ : Strand A) M ρ := by
    intro C D
    by_cases hX : ∃ D₀ D₁, (⟨k, p, L, i, s, C, D, J₀, J₁, D₀, D₁⟩ : Strand A).OK Dm
    swap
    · exact ⟨rigid _ (measurable_const (a := (default : Curve))), fun D₀ D₁ h => (hX ⟨D₀, D₁, h⟩).elim⟩
    obtain ⟨D₀, D₁, hΦ⟩ := hX
    have hD := hΦ.deep
    obtain ⟨⟨c3, c4⟩, c5, c7⟩ : (d3 ≤ D ∧ d4 ≤ D) ∧ d5 ≤ D ∧ 40*L+1 ≤ D := by
      simpa only [Dm, max_le_iff] using hD
    have ok : ∀ a, a ≤ D → (⟨k, p, L, i, s, C, D, J₀, J₁, D₀, D₁⟩ : Strand A).OK a := fun a ha => ⟨ha, hΦ.compat, hΦ.clear, hΦ.ne, hΦ.tied₀, hΦ.tied₁⟩
    obtain ⟨κ, G, fκ, aG, good, hG⟩ := h4 C D D₀ D₁ (ok _ c4)
    have F := h3 C D D₀ D₁ (ok _ c3)
    have K := h5 C D D₀ D₁ (ok _ c5)
    set Φ : Strand A := ⟨k, p, L, i, s, C, D, J₀, J₁, D₀, D₁⟩ with hdef
    have back : ∀ x ∈ Φ.mids false, restoreCurve (Φ.C.middle Φ.L Φ.D false x) (Φ.C.missing Φ.L Φ.D false x) = x :=
      restore_middle (by linarith) hval C (by linarith) false
    have hsub : Φ.mids true ⊆ Φ.mids false := fun z hz => ⟨hz.1, fun e => (((hval e).1 (C.i e)).2.2.2.2.2.2 rfl).2.2.2 _ (hz.2 e)⟩
    -- the comparison at a point of the good set
    have at_ : ∀ {x y u m d}, PlacedW Φ x y u m d → ∃ X : Comparison 2, arrivalW (J₁.box (.walk s)).F X r N B δ H ∧
        X.before.d = (chd Φ x y u m d).zoomed J₁ (.walk s) ∧ X.alt.d = alt (keyV J₁ s D₁ (Φ.view x y, m)) ∧ X.alt.d.good ∧
        (∀ i, EqOn (X.before.place i) (place (keyV J₁ s D₁ (Φ.view x y, m)) i) withRails) ∧
        Near M₀ (awl Φ d) (e (alt (keyV J₁ s D₁ (Φ.view x y, m)))) ∧
        (R11w.Rom.LongFlanks J₁ (.walk s) (chd Φ x y u m d) → q ≤ (e (alt (keyV J₁ s D₁ (Φ.view x y, m)))).real univ) := by
      intro x y u m d P
      have f := F x y u m d P
      obtain ⟨X, x1, x2, x3, x4, x5, x6, x7⟩ := W.comp _ f.ok f.tidy.tidy.half
      have ek : (chd Φ x y u m d).key J₁ (.walk s) = keyV J₁ s D₁ (Φ.view x y, m) := f.key.trans (f.keyV (back x P.mid)).symm
      rw [ek] at x3 x5
      refine ⟨X, x1, x2, x3, x4, x5, ?_, ?_⟩
      · rw [← x3, e2 _ x4]
        rw [x2] at x6
        exact x6
      · rw [← x3, e2 _ x4]; exact x7
    obtain ⟨Q, hQ⟩ := box_strand (Φ := Φ) (κ := κ) (M₀ := M₀) (q := q) (M := M) aG (IGBlueprint.Lib.N11_4ProtectedStroke.meas_zoom J₁.e (-(ht Φ))) hsub good e1 W.meas (meas_keyV J₁ s D₁)
      W.posM (le_max_left _ _) hq (fun z hz => by
        obtain ⟨x, y, d, P, hv, hκ⟩ := hG z hz
        obtain ⟨X, -, -, -, -, -, x6, -⟩ := at_ P
        rw [hκ, hv]; exact x6) (fun x hx y u m hz => by
        obtain ⟨x', y', d, P, hv, -⟩ := hG _ hz
        obtain ⟨X, -, -, -, -, -, -, x7⟩ := at_ P
        change Φ.view x y = Φ.view x' y' at hv
        have ex : x = x' := by
          rw [← back x (hsub hx), ← back x' P.mid]
          exact congrArg₂ restoreCurve (congrArg (fun v => v.1.1) hv) (congrArg (fun v => v.2.1) hv)
        rw [hv]
        exact x7 (long_of hΦ hB.at_ (ex ▸ hx))) (ρ := ρ) (fun j hc z hz z' hz' hzz => by
        obtain ⟨x, y, d, P, hv, hκ⟩ := hG z hz
        obtain ⟨x', y', d', P', hv', hκ'⟩ := hG z' hz'
        obtain ⟨⟨hzv, hzu⟩, hzm⟩ := hzz
        change z.1.1.2 = z'.1.1.2 at hzv
        change z.1.2 = z'.1.2 at hzu
        rw [← hzu] at P'
        have hm : Φ.Match (R' j + Rc) (Φ.view x y).1 (Φ.view x' y').1 (z.1.2.1.join z.2) (z.1.2.1.join z'.2) := by
          rw [← hv, ← hv']
          have h := hzm
          change Φ.Match (R' j + Rc) z.1.1.1 z'.1.1.1 (z.1.2.1.join z.2) (z'.1.2.1.join z'.2) at h
          rwa [← hzu] at h
        obtain ⟨y1, y2, y3⟩ := K (R' j) (hR'0 j).le hc x y x' y' z.1.2 z.2 z'.2 d d' P P' (by rw [← hv, ← hv']; exact hzv) hm
        have hc' : Φ.p.clearEnds (Φ.D - 2*R' j) := clear_anti (by show D - 2*(R' j + Rc) ≤ D - 2*R' j; linarith) hc
        have f := F x y _ _ d P
        have f' := F x' y' _ _ d' P'
        obtain ⟨X, x1, x2, x3, x4, x5, -⟩ := at_ P
        obtain ⟨X', x1', x2', x3', x4', x5', -⟩ := at_ P'
        have ek : keyV J₁ s D₁ (Φ.view x y, z.2) = keyV J₁ s D₁ (Φ.view x' y', z'.2) := by
          have h1 := f.keyV (back x P.mid)
          have h2 := f'.keyV (back x' P'.mid)
          exact h1.trans (y3.trans h2.symm)
        have ea : X.alt.d = X'.alt.d := by rw [x3, x3', ek]
        have eb : ∀ i, EqOn (X.before.place i) (X'.before.place i) withRails := fun i => (x5 i).trans (by rw [ek]; exact (x5' i).symm)
        have n1 := hR' j _ _ f.ok f'.ok f.tidy f'.tidy ⟨f.reads _ (hR'0 j).le hc', f'.reads _ (hR'0 j).le hc', P.thin _ (hR'0 j).le hc',
          P'.thin _ (hR'0 j).le hc', y1, y2⟩ rfl X X' x1 x1' x2 x2' ea eb
        have n2 := hR j X X' x1 x1' ea eb n1
        rw [x2, x2'] at n2
        rw [hκ, hκ', hv, hv']
        exact ⟨ek, n2⟩)
    refine ⟨Q, fun D₀' D₁' h' => ?_⟩
    obtain rfl : D₀ = D₀' := by
      have h := hΦ.tied₀.deep.symm.trans h'.tied₀.deep
      change J₀.deep D₀ = J₀.deep D₀' at h
      unfold Junction.deep at h
      linarith
    obtain rfl : D₁ = D₁' := by
      have h := hΦ.tied₁.deep.symm.trans h'.tied₁.deep
      change J₁.deep D₁ = J₁.deep D₁' at h
      unfold Junction.deep at h
      linarith
    exact hQ
  choose Q hQ using key
  refine ⟨M, Dm, Q, hM, fun C D D₀ D₁ h => (hQ C D D₀ D₁ h).holds, fun ε hε => ?_⟩
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt (show 0 < ε/3 by positivity)
  filter_upwards [eventually_ge_atTop (ρ j)] with R₁ hR₁ C D D₀ D₁ Φ hΦ hc v v' u m m' hx hy hv hm
  obtain ⟨a, b⟩ := (hQ C D D₀ D₁ hΦ).near j (clear_anti (by show D - 2*R₁ ≤ D - 2*ρ j; linarith) hc) v v' u m m' hx hy hv (Mat.anti hR₁ hm)
  exact ⟨a, b.mono fun t ht => ht.trans (by linarith)⟩

/-- **`ArrPart` for one walk, from its four other parts.** -/
theorem arrPart_of_open {i : Bool} {k : ℝ} (hk : ordinary k) {p : Profile} (h0 : StayStep i k p) (h1 : OkStepX i k p) (h3 : GoodStepW i k p) (h4 : CarryStepW i k p) :
    N11_4Sde.ArrPart N11_4Gek.AdmUsedK i k p := by
  filter_upwards [h0, h1, h3, h4, eventually_ge_atTop (64:ℝ)] with L g0 g1 g3 g4 hL A hA J₀ J₁ hB₀ hB₁ s
  by_cases hb : N11_4Sde.Boxed i (endB i) (p.wall s)
  · exact box_partX hk hL hA hB₁ hb matchStepX (g1 A hA J₀ J₁ hB₀ hB₁ s hb) (g3 A hA J₀ J₁ hB₀ hB₁ s hb) (g4 A hA J₀ J₁ hB₀ hB₁ s hb)
  · obtain ⟨Dm, g0⟩ := g0 A hA J₀ J₁ hB₀ hB₁ s hb
    exact stay_part hb g0

end IGBlueprint.Lib.N11_4Sda
