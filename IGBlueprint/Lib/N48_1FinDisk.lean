import IGBlueprint.Lib.N48_1FinMea

/-!
# Node 48.1: the chosen disk of the past and the chosen disk of the future

`fit_code`: two disks of the future which contain one point have the same code. `Past.disk`: the disk of the past of `h` chosen by its
walls, and the disk of the future of `swp k h` chosen by its walls, at the same point: their codes, windows, fields and blocks.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real Classical

namespace IGBlueprint.Lib.N48_1Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
open IGBlueprint.Lib.N32_3Fin (ctr Smp id_law)
open IGBlueprint.Lib.N34_5Fin (wls Geo Sites Open34_4)
open IGBlueprint.Lib.N36_2Fin (dl dk swp law_swp measurable_swp Fit fld trv project_dl physical_dl chartAt_dl scaled_dl)

variable {k : ℝ} {z u : ℂ} {l l' : Lens} {a b : Ray} {c : Contour} {K : ℝ} {G : HGraph} {L R : PlaneField → Ray} {h : PlaneField}

/-- The contour with the rays from a list which contains `z`. -/
def GeoAt (k : ℝ) (z : ℂ) (a b : Ray) (c : Contour) : Prop :=
  ∃ (q : ℕ → ℂ) (L R : ℕ → Ray) (i : ℕ), Geo k q L R c ∧ q i = z ∧ L i = a ∧ R i = b

theorem geoAt_ae (h4 : Open34_4) (hk : flowing k) (h2 : 2 < k) (h : N36_2Fin.Two k z L R) :
    ∀ᵐ x ∂plaw (sd k), GeoAt k z (L x) (R x) (ctr k x) := by
  obtain ⟨q, L', R', i, hq, hT, rfl, rfl, rfl⟩ := N36_2Fin.exists_list hk h
  filter_upwards [geo4 h4 hk h2 hq hT] with x hx
  exact ⟨q, _, _, i, hx, rfl, rfl, rfl⟩

/-- **Two disks of the future with a common point have the same code.** -/
theorem fit_code (hG : GeoAt k z a b c) (hw : ∃ (A B : PlaneRay) (n : ℤ), Nice A ∧ Nice B ∧ wls a b = (A.sequence, (B.addIndex n).sequence))
    (hD : c.onDisks k (wls a b) z .right) (h : Fit k a b l) (h' : Fit k a b l') (hu : u ∈ points (l.window z))
    (hu' : u ∈ points (l'.window z)) :
    l.window z = l'.window z ∧ l.dom = l'.dom ∧ EqOn l.chart l'.chart (closure half) ∧ EqOn l.liftMap l'.liftMap H ∧
      EqOn l.argument l'.argument H := by
  have hW : l.window z = l'.window z := by
    obtain ⟨v, -, e⟩ := (hD.2.2 l h.1).2.2.1
    obtain ⟨v', -, e'⟩ := (hD.2.2 l' h'.1).2.2.1
    refine TopologicalSpace.Opens.ext ?_
    show points (l.window z) = points (l'.window z)
    rw [e] at hu ⊢
    rw [e'] at hu' ⊢
    rw [connectedComponentIn_eq hu, connectedComponentIn_eq hu']
  refine ⟨hW, ?_⟩
  have hp : EqOn l.project l'.project H := by
    obtain ⟨q, L, R, i, g, rfl, rfl, rfl⟩ := hG
    exact (N36_2Fin.lens_same g h h' hW).1
  have hi : InjOn Complex.exp ((incidentPair k (wls a b) .right).1.gapRegion (incidentPair k (wls a b) .right).2) :=
    fun x hx y hy e => hD.1.injOn hx hy (congrArg (· + z) e)
  obtain ⟨A, B, n, nA, nB, w⟩ := hw
  have px : ∀ {E : PlaneRay} (_ : Nice E) (θ : ℝ) (n i : ℤ), N29_1.ProperLine (sheets (sd k) θ (E.addIndex n).sequence i).pos :=
    fun hE θ n i => by rw [N34_5Fin.sheet_pos hE]; exact properLine hE _
  have h1 := h.1
  have h2 := h'.1
  rw [w, show A.sequence = (A.addIndex 0).sequence by rw [N26_1Fin.addIndex_zero]] at h1 h2 hi
  exact lens_code (px nB _ _ _) (px nA _ _ _) (N36_2Fin.sheet_I nB _ _ _ _) h1.1 h2.1 h1.2 h2.2 hi hp

/-- The chosen disk. -/
theorem diskAt_spec {d : Walls} {e : Side} (hD : c.onDisks k d z e) (hu : u ∈ points (c.openSide z e)) :
    (diskAt k d e (u - z)).atWalls k d e ∧ (diskAt k d e (u - z)).scaled ∧ u ∈ points ((diskAt k d e (u - z)).window z) := by
  obtain ⟨l, h1, h2, h3⟩ := hD.2.1 _ ⟨u, hu, rfl⟩
  have h4 : u ∈ points (l.window z) := by rw [h3]; exact mem_connectedComponentIn hu
  rw [N34_5FinPrj.points_window] at h4
  obtain ⟨x, hx, rfl⟩ := h4
  have h5 := Classical.epsilon_spec (p := fun l : Lens => l.atWalls k d e ∧ l.scaled ∧ (x + z) - z ∈ l.physical)
    ⟨l, h1, h2, by rwa [add_sub_cancel_right]⟩
  refine ⟨h5.1, h5.2.1, ?_⟩
  rw [N34_5FinPrj.points_window]
  exact ⟨_, h5.2.2, sub_add_cancel _ _⟩

/-- The constant between the two sections. -/
def gapC (k : ℝ) (n : ℤ) : ℝ := -(π * chi k + ((-n - 1 : ℤ) : ℝ) * (sd k).r)

/-- **The two chosen disks at one point.** -/
theorem Past.disk (hK : narrow K) (p : Past K G z L R h)
    (g : GeoAt (dual K) z (L (swp (dual K) h)) (R (swp (dual K) h)) (ctr (dual K) (swp (dual K) h)))
    (hu : u ∈ points ((ctr (dual K) h).openSide z .left)) :
    let N := -(wls (L h) (R h)).2.groundIndex
    let l := diskAt (dual K) (wls (L h) (R h)) .left (u - z)
    let l' := diskAt (dual K) (wls (L (swp (dual K) h)) (R (swp (dual K) h))) .right (u - z)
    let s := wallSection (dual K) L id h
    let s' := wallSection (dual K) L id (swp (dual K) h)
    l.chartCode = recode (N + 1, l'.chartCode) ∧ offDisk l z s = patchUp (gapC (dual K)) (N, offDisk l' z s') ∧
      l.lowerField (dual K) z s = signedIn (dual K) (l'.unsigned (dual K) z s') ∧
      l.lowerBlock z (ctr (dual K) h) = pairG K G (l.lowerField (dual K) z s) := by
  intro N l l' s s'
  obtain ⟨N₀, eN, sec, -, -, H⟩ := p.lens hK
  have hN : N = N₀ := by show -_ = _; rw [eN, neg_neg]
  obtain ⟨a1, a2, a3⟩ := diskAt_spec (p.disks .left) hu
  obtain ⟨b1, b2, b3⟩ := diskAt_spec (p.disks' .right) (u := u) (by rw [p.turn.opn]; exact hu)
  obtain ⟨c1, c2, c3⟩ := H l a1 a2
  rw [← hN] at sec c1 c2
  obtain ⟨A, B, n, nA, nB, -, w2, -⟩ := p.turn.walls
  obtain ⟨e0, e1, e2, e3, e4⟩ := fit_code g ⟨B, A, _, nB, nA, w2⟩ (p.disks' .right) (u := u) ⟨b1, b2⟩ c1 b3 (by rw [window_dl]; exact a3)
  rw [window_dl] at e0
  refine ⟨?_, ?_, ?_, c3⟩
  · refine Prod.ext ?_ (Prod.ext (funext fun x => ?_) ?_)
    · show l.dom = dw (N + 1) l'.dom
      rw [e1, show (dl l (-N - 1)).dom = dw (-(N + 1)) l.dom by rw [neg_add]; rfl, dw_neg]
    · show (if x ∈ closure half then l.chart x else pole) =
        if x ∈ closure half then dk (N + 1) (if x ∈ closure half then l'.chart x else pole) else pole
      by_cases hx : x ∈ closure half
      · rw [ite_eq_left hx, ite_eq_left hx, ite_eq_left hx, e2 hx]
        show _ = dk (N + 1) (dk (-N - 1) (l.chart x))
        rw [show -N - 1 = -(N + 1) by ring, dk_neg]
      · rw [ite_eq_right hx, ite_eq_right hx]
    · show l.argument Complex.I = l'.argument Complex.I
      rw [e4 N29_8Plane.I_mem]; rfl
  · have hs : s = shift s' (gapC (dual K) N) := by
      show s = shift (wallSection (dual K) L id (swp (dual K) h)) _
      rw [sec, N25_2Pin.shift_shift, gapC, add_neg_cancel, N25_2Pin.shift_zero]
    show offDisk l z s = ⟨(offDisk l' z s').dom, shift (offDisk l' z s').h (gapC (dual K) N)⟩
    unfold offDisk
    rw [e0, hs]
    dsimp only
    rw [N25_2.restrictField_shift]
  · rw [c2]
    refine congrArg _ ?_
    unfold Lens.unsigned Lens.field
    refine N4_6FieldRead.pullAdd_congr_on _ (fun y hy => ?_) fun y hy => ?_
    · show Complex.exp _ = Complex.exp _
      rw [e3 hy]
    · rw [e3 hy, e4 hy]

end IGBlueprint.Lib.N48_1Fin
