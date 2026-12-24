import IGBlueprint.Lib.N11_4SdaRoot
import IGBlueprint.Lib.N11_4SdoMtc
import IGBlueprint.Lib.N11_4SdoRom
import IGBlueprint.Lib.N11_4SdoDes

/-! # Node 11.4, the walk side: `ArrPart` over the second correction of the words

`arrPart_of_stepsV`: `ArrPart AdmUsedK i k p` from `StepsV i k p` (`StayStep`, `OkStepV`, `GoodStepV`, `CarryStepW`); part 4 (`matchStepV`) is put in.
The proof is that of `N11_4SdaJon`. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Sdo
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda
open IGBlueprint.R11w IGBlueprint.R11w.Redrawn
open IGBlueprint.Lib.N11_4Geo IGBlueprint.Lib.N11_3Fin
open Strand (Based)

variable {A : Scheme}

/-- What the assembly needs of the box at the end where the walk arrives. -/
structure ArrivesV (k : ℝ) (J : Junction) (s : Side) (r : Side → ℝ) (N₀ : ℕ) (B₀ : ℝ) (N : ℕ) (B δ H M q : ℝ) (alt : Key → ChordData)
    (place : Key → Fin 2 → ℂ → Sph) : Prop where
  posB : 0 < B
  posδ : 0 < δ
  posH : 0 < H
  posM : 0 < M
  posq : 0 < q
  valid : (J.box (.walk s)).F.valid N H
  meas : Measurable alt
  comp : ∀ x : ArrChord, OKV J (.walk s) x r N₀ B₀ → x.P.trace ⊆ closure half → ∃ A : Comparison 2, arrivalW (J.box (.walk s)).F A r N B δ H ∧
    A.before.d = x.zoomed J (.walk s) ∧ A.alt.d = alt (x.key J (.walk s)) ∧ A.alt.d.good ∧
    (∀ i, EqOn (A.before.place i) (place (x.key J (.walk s)) i) withRails) ∧
    Near M ((J.box (.walk s)).F.outer.complete A.before.d k) ((J.box (.walk s)).F.outer.complete A.alt.d k) ∧
    (Rom.LongFlanks J (.walk s) x → q ≤ ((J.box (.walk s)).F.outer.complete A.alt.d k).real univ)

theorem arriveV {k : ℝ} (hk : ordinary k) {p : Profile} {L : ℝ} (hL : 64 ≤ L) (hA : N11_4Gek.AdmUsedK p L A) {e : End} {J : Junction}
    (hJ : Based p L A e J) {s : Side} (hs : e.wallValue (p.wall s) ≠ 0) {r : Side → ℝ} (hr : ∀ t, -2 < r t) (N₀ : ℕ) (B₀ : ℝ) :
    ∃ (N : ℕ) (B δ H M q : ℝ) (alt : Key → ChordData) (place : Key → Fin 2 → ℂ → Sph), ArrivesV k J s r N₀ B₀ N B δ H M q alt place := by
  have ok := hJ.ok
  have al : J.allows (.walk s) := by
    show J.e.wallValue (J.p.wall s) ≠ 0
    rw [hJ.at_, hJ.prof]; exact hs
  obtain ⟨N, B, δ, H, hB, hδ, hH, hv, alt, place, ma, hx⟩ := arrivalAtV_walk s J ok al (hJ.edge s al) r hr N₀ B₀
  have hv' := N11_3Rmu.valid_of_boxValid hv
  obtain ⟨M, hM, hn⟩ := N11_4Rdr.near_of hk hδ hB hH hr hv' (Crl.launch_far hv (ok.models.edgeInner _ s al))
  have hst : Rom.Site J (.walk s) := by
    refine ⟨ok, ?_, ?_, by simp, al, ⟨s, al⟩, hJ.mid, hJ.edge⟩
    · rw [hJ.lab, hJ.prof, hJ.at_, hJ.len]; exact hA.kept.1.guarded e
    · rw [hJ.lab, hJ.prof, hJ.at_, hJ.len]; exact hA.2 e
  obtain ⟨η, hη, hrm⟩ := roomV (κ := .walk s) (by rw [hJ.len]; exact hL) hst r N₀ B₀
  obtain ⟨q, hq, hm⟩ := N11_2Fin.n11_2 k η B hk hη hB N r hr
  refine ⟨N, B, δ, H, M, q * Real.exp (-M), alt, place, hB, hδ, hH, hM, by positivity, hv', ma, fun x hok hhf => ?_⟩
  obtain ⟨C, c1, c2, c3, -, c5⟩ := hx x hok hhf
  have g := c1.1.2.2.2.1 true
  have g' := c1.1.2.2.2.1 false
  refine ⟨C, c1, c2, c3, g.1, c5, hn C c1, fun hl => ?_⟩
  have := hm C.before.d _ g'.1 g'.2.1 hv.2.2.1 hv.2.2.2.1 (by
    show (J.edge J.h s).outer.room _ _ _
    rw [c2, (ok.models.edgeBox _ s al).outer]
    exact hrm x hok hl)
  have f1 : IsFiniteMeasure ((J.box (.walk s)).F.outer.complete C.before.d k) := ⟨(complete_le hk g'.1 _).trans_lt ENNReal.one_lt_top⟩
  have f2 : IsFiniteMeasure ((J.box (.walk s)).F.outer.complete C.alt.d k) := ⟨(complete_le hk g.1 _).trans_lt ENNReal.one_lt_top⟩
  exact N11_4Rdr.mass_near (hn C c1) this

section
variable {Φ : Strand A} {r : Side → ℝ} {N₀ : ℕ} {B₀ : ℝ} {a b : Side → ℝ} {x y : Curve} {u : Curve × Curve} {m : Curve} {d : ChordData}

theorem FineV.key (h : FineV Φ r N₀ B₀ a b x y u m d) : (chd Φ x y u m d).key Φ.J₁ (.walk Φ.s) = keyOf Φ x y m := Prod.ext rfl h.slit

theorem FineV.keyV (h : FineV Φ r N₀ B₀ a b x y u m d) (hx : restoreCurve (Φ.C.middle Φ.L Φ.D false x) (Φ.C.missing Φ.L Φ.D false x) = x) :
    N11_4Sda.keyV Φ.J₁ Φ.s Φ.D₁ (Φ.view x y, m) = keyOf Φ x y m := by
  refine Prod.ext (funext fun t => ?_) rfl
  show Φ.J₁.nearArc _ (if t = Φ.s then _ else restoreCurve (Φ.C.middle Φ.L Φ.D false x) (Φ.C.missing Φ.L Φ.D false x)) = Φ.J₁.nearArc _ (flk Φ x y t)
  by_cases ht : t = Φ.s
  · rw [ht, h.ray]; simp
  · rw [hx]; simp [flk, ht]

end

theorem placed_ord {Φ : Strand A} {x y : Curve} {u : Curve × Curve} {m : Curve} {d : ChordData} (P : PlacedW Φ x y u m d) : d.w.ordered := by
  have key : ∀ {φ : SphereMap} {c : Cursor} {P : Curve} {z b : Curve}, Stroke Φ φ c P d z b → d.w.ordered := fun S => by
    rw [S.dom]; exact S.gate.good.1.1
  cases hi : Φ.i with
  | true => obtain ⟨_, _, _, _, -, S⟩ := P.drawn.up hi; exact key S
  | false => obtain ⟨_, _, _, _, _, _, -, -, S⟩ := P.drawn.down hi; exact key S

/-- Without the marks of no weight the law is the same. -/
theorem awl_tid {Φ : Strand A} (hk : 0 < Φ.k) {d : ChordData} (h : d.w.ordered) : awl Φ (tid d) = awl Φ d := by
  show inChart _ ((chordal Φ.k (tidy d.w)).restrict _) = inChart _ ((chordal Φ.k d.w).restrict _)
  rw [(tidy_same hk h).1]
  rfl

/-- **The arrival at a boxed end.** -/
theorem box_partV {i : Bool} {k : ℝ} (hk : ordinary k) {p : Profile} {L : ℝ} (hL : 64 ≤ L) (hA : N11_4Gek.AdmUsedK p L A) {J₀ J₁ : Junction}
    (hB : Based p L A (endB i) J₁) {s : Side} (hb : N11_4Sde.Boxed i (endB i) (p.wall s)) (h2 : MatchStepV)
    (h3 : ∃ (Dm : ℝ) (r a b : Side → ℝ), (∀ t, -2 < r t) ∧
      ∀ (C : Copy A) (D D₀ D₁ : ℝ), let Φ : Strand A := ⟨k, p, L, i, s, C, D, J₀, J₁, D₀, D₁⟩
        Φ.OK Dm → ∀ (N₀ : ℕ) (B₀ : ℝ) (x y : Curve) (u : Curve × Curve) (m : Curve) (d : ChordData), PlacedW Φ x y u m d → d.bounded N₀ B₀ →
          FineV Φ r N₀ B₀ a b x y u m (tid d))
    (h4 : ∃ (Dm : ℝ) (N₀ : ℕ) (B₀ : ℝ), ∀ (C : Copy A) (D D₀ D₁ : ℝ),
      let Φ : Strand A := ⟨k, p, L, i, s, C, D, J₀, J₁, D₀, D₁⟩
      Φ.OK Dm → ∃ (κ : Kernel ((View × (Curve × Curve)) × Curve) Curve) (G : Set ((View × (Curve × Curve)) × Curve)), IsFiniteKernel κ ∧ N11_4Rdd2.Ana G ∧
        (∀ x ∈ Φ.mids false, ∀ᵐ y ∂Φ.pre x, (∀ᵐ z ∂Φ.law₁ x y, ((Φ.view x y, z.1), z.2) ∈ G) ∧
          Φ.law₂ x y = Φ.law₁ x y ⊗ₘ ((κ.map (zoomEnd J₁.e (-(ht Φ)))).comap (fun z : (Curve × Curve) × Curve => ((Φ.view x y, z.1), z.2)) (by fun_prop))) ∧
        ∀ q ∈ G, ∃ x y d, PlacedW Φ x y q.1.2 q.2 d ∧ d.bounded N₀ B₀ ∧ q.1.1 = Φ.view x y ∧ κ q = awl Φ d)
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
  obtain ⟨d3, r, ζ, ξ, hr, h3⟩ := h3
  obtain ⟨d4, N₀, B₀, h4⟩ := h4
  obtain ⟨d5, Rc, hRc, h5⟩ := h5
  have hs := boxed_ne hb
  have al : J₁.allows (.walk s) := by
    show J₁.e.wallValue (J₁.p.wall s) ≠ 0
    rw [hB.at_, hB.prof]; exact hs
  obtain ⟨N, B, δ, H, M₀, q, alt, place, W⟩ := arriveV hk hL hA hB hs hr N₀ B₀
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
    have at_ : ∀ {x y u m d}, PlacedW Φ x y u m d → d.bounded N₀ B₀ → ∃ X : Comparison 2, arrivalW (J₁.box (.walk s)).F X r N B δ H ∧
        X.before.d = (chd Φ x y u m (tid d)).zoomed J₁ (.walk s) ∧ X.alt.d = alt (keyV J₁ s D₁ (Φ.view x y, m)) ∧ X.alt.d.good ∧
        (∀ i, EqOn (X.before.place i) (place (keyV J₁ s D₁ (Φ.view x y, m)) i) withRails) ∧
        Near M₀ (awl Φ d) (e (alt (keyV J₁ s D₁ (Φ.view x y, m)))) ∧
        (R11w.Rom.LongFlanks J₁ (.walk s) (chd Φ x y u m (tid d)) → q ≤ (e (alt (keyV J₁ s D₁ (Φ.view x y, m)))).real univ) := by
      intro x y u m d P bd
      have f := F N₀ B₀ x y u m d P bd
      obtain ⟨X, x1, x2, x3, x4, x5, x6, x7⟩ := W.comp _ f.ok f.tidy.tidy.half
      have ek : (chd Φ x y u m (tid d)).key J₁ (.walk s) = keyV J₁ s D₁ (Φ.view x y, m) := f.key.trans (f.keyV (back x P.mid)).symm
      rw [ek] at x3 x5
      refine ⟨X, x1, x2, x3, x4, x5, ?_, ?_⟩
      · rw [← x3, e2 _ x4, ← awl_tid (Φ := Φ) hk.1 (placed_ord P)]
        rw [x2] at x6
        exact x6
      · rw [← x3, e2 _ x4]; exact x7
    obtain ⟨Q, hQ⟩ := box_strand (Φ := Φ) (κ := κ) (M₀ := M₀) (q := q) (M := M) aG (IGBlueprint.Lib.N11_4ProtectedStroke.meas_zoom J₁.e (-(ht Φ))) hsub good e1 W.meas (meas_keyV J₁ s D₁)
      W.posM (le_max_left _ _) hq (fun z hz => by
        obtain ⟨x, y, d, P, bd, hv, hκ⟩ := hG z hz
        obtain ⟨X, -, -, -, -, -, x6, -⟩ := at_ P bd
        rw [hκ, hv]; exact x6) (fun x hx y u m hz => by
        obtain ⟨x', y', d, P, bd, hv, -⟩ := hG _ hz
        obtain ⟨X, -, -, -, -, -, -, x7⟩ := at_ P bd
        change Φ.view x y = Φ.view x' y' at hv
        have ex : x = x' := by
          rw [← back x (hsub hx), ← back x' P.mid]
          exact congrArg₂ restoreCurve (congrArg (fun v => v.1.1) hv) (congrArg (fun v => v.2.1) hv)
        rw [hv]
        exact x7 (long_of hΦ hB.at_ (ex ▸ hx))) (ρ := ρ) (fun j hc z hz z' hz' hzz => by
        obtain ⟨x, y, d, P, bd, hv, hκ⟩ := hG z hz
        obtain ⟨x', y', d', P', bd', hv', hκ'⟩ := hG z' hz'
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
        have f := F N₀ B₀ x y _ _ d P bd
        have f' := F N₀ B₀ x' y' _ _ d' P' bd'
        obtain ⟨X, x1, x2, x3, x4, x5, -⟩ := at_ P bd
        obtain ⟨X', x1', x2', x3', x4', x5', -⟩ := at_ P' bd'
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
        rw [hκ, hκ', hv, hv', ← awl_tid (Φ := Φ) hk.1 (placed_ord P), ← awl_tid (Φ := Φ) hk.1 (placed_ord P')]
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

/-- **`ArrPart` for one walk, from its parts in the corrected words.** -/
theorem arrPart_of_stepsV {i : Bool} {k : ℝ} (hk : ordinary k) {p : Profile} (h : StepsV i k p) : N11_4Sde.ArrPart N11_4Gek.AdmUsedK i k p := by
  filter_upwards [h.stay, h.ok, h.good, h.carry, eventually_ge_atTop (64:ℝ)] with L g0 g1 g3 g4 hL A hA J₀ J₁ hB₀ hB₁ s
  by_cases hb : N11_4Sde.Boxed i (endB i) (p.wall s)
  · exact box_partV hk hL hA hB₁ hb matchStepV (g1 A hA J₀ J₁ hB₀ hB₁ s hb) (g3 A hA J₀ J₁ hB₀ hB₁ s hb) (g4 A hA J₀ J₁ hB₀ hB₁ s hb)
  · obtain ⟨Dm, g0⟩ := g0 A hA J₀ J₁ hB₀ hB₁ s hb
    exact stay_part hb g0

end IGBlueprint.Lib.N11_4Sdo
