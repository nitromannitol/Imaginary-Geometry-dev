import IGBlueprint.Lib.N80_5FinGlt
import IGBlueprint.Lib.N80_5FinApp
import IGBlueprint.Lib.N80_5FinJnDrf1
import IGBlueprint.Lib.N22_1PassiveUnique

/-!
# Node 80.5: the ray up to a level cut is a function of the cut

`Hist`: what is used of one history: the level cuts lie on one ray, they are grown from all listed cuts with a larger index, their times go to `-∞`,
the ray is a stopped ray, and it has the right lift at the listed cuts which it reaches.
`driver_read`: then the integer of the lift at the level cut is known (0 for the driver of the stopped ray, continued along the stub).
`det`: two histories with the same level cut have the same ray up to the time of the cut.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real Classical NNReal

namespace IGBlueprint.Lib.N80_5FinApf

open IGBlueprint IGBlueprint.Lib IGBlueprint.Root80_5 IGBlueprint.Lib.N80_5FinFix IGBlueprint.Lib.N80_5FinGlt
open IGBlueprint.Lib.N80_5FinApp (RayAt rayAt_cont)

/-- What is used of one history `x` and of the value `a` of the ray at it. -/
structure Hist (p : PairParameters) (M : OuterObservation) (s : ℕ → ℝ) (K : LevelIndex s → markedHistory M → AnnularCut) (V : Window) (c : ℝ)
    (a : PlaneRay) (x : markedHistory M) : Prop where
  st : StubsAt M s K x
  ray : RayAt V (x.1 0).time ((x.1 0).geometricRay) a
  good : ∀ n, (x.1 n).marked ∧ (x.1 n).separated
  gr : ∀ (i : LevelIndex s) (m : ℕ), i.1.1 ≤ m → Piece.Grown (x.1 m) (K i x)
  low : ∀ t : ℝ, ∃ i, (K i x).time ≤ t
  rl : ∀ n, a.geometricTo (x.1 n).time → SameLift p c (x.1 n) a

variable {p : PairParameters} {M : OuterObservation} {s : ℕ → ℝ} {K : LevelIndex s → markedHistory M → AnnularCut} {V : Window} {c : ℝ}

/-- The exit comes before the first listed time. -/
theorem exit_le (hV : (0 : ℂ) ∈ points V) {t0 : ℝ} {g a : PlaneRay} (h : RayAt V t0 g a) : a.exitTime V ≤ t0 := by
  obtain ⟨u, hu, hout⟩ := h.2.2.2
  refine le_trans ?_ hu
  by_contra h4
  have h5 := (not_le.1 h4).le
  refine h4 (N22_1Fin.exitTime_le hV h.2.1.1.1 ?_)
  rw [h.2.2.1 u h5]; exact hout

/-- **The driver is read from the level cut**: on a ray which carries the stub, the driver of the stopped ray is known up to the turns, and the number of
turns is the integer of the level cut. -/
theorem driver_read (hp : p.good) (hB : BankTurn p) (hV : (0 : ℂ) ∈ points V) {a : PlaneRay} {x : markedHistory M} (h : Hist p M s K V c a x)
    (i : LevelIndex s) : ∃ (e : PlaneRay) (n : ℤ), e.generated ∧ (K i x).stub = e.prefixTo (K i x).time ∧ OnLift (K i x) e n ∧
      ∀ t ≤ a.exitTime V, a.η t = e.η t ∧ e.U t = a.U t + n * fullTurn := by
  obtain ⟨e, he, hη, hst⟩ := h.st.2 i
  have hJs := hst i le_rfl
  have hT0 := exit_le hV h.ray
  have h1 : ∀ t ≤ a.exitTime V, e.η t = a.η t := fun t ht => (hη t (ht.trans hT0)).trans (h.ray.2.2.1 t ht).symm
  obtain ⟨n, hn⟩ := N27_1.StoppedRead.U_shift_of_prefix_to (he (a.exitTime V)) h.ray.2.1.1 h1
  refine ⟨e, n, he, hJs, ?_, fun t ht => ⟨(h1 t ht).symm, hn t ht⟩⟩
  -- a listed cut before the exit
  obtain ⟨j, hj⟩ := h.low (a.exitTime V)
  set m := max i.1.1 j.1.1
  have hIm : (x.1 m).time ≤ a.exitTime V := by
    obtain ⟨A, -, hg⟩ := h.gr j m (le_max_right _ _)
    exact hg.2.2.2.1.le.trans hj
  have hgeo : a.geometricTo (x.1 m).time := N30_1PastGeometry.geometricTo_mono h.ray.2.1.1 hIm
  have h0 := lift_zero hp hB (h.good m).1 (h.good m).2 hgeo (h.rl m hgeo)
  obtain ⟨A, hA, hg⟩ := h.gr i m (le_max_left _ _)
  have h2 : OnLift (x.1 m) e (0 + n) := onLift_congr (fun t ht => h1 t (ht.trans hIm)) (hn _ hIm) h0
  rw [zero_add] at h2
  exact (onLift_growth (h.good m).1 (he _) hJs hA.1 hA.2.1 hA.2.2.2 hg).1 h2

/-- Two stopped rays which follow one path up to `T` stop there at the same place. -/
theorem exit_min {a b : PlaneRay} {T : ℝ} {f : ℝ → ℂ} (ha : a.stoppedAt V) (hb : b.stoppedAt V) (h1 : ∀ t ≤ T, t ≤ a.exitTime V → a.η t = f t)
    (h2 : ∀ t ≤ T, t ≤ b.exitTime V → b.η t = f t) : min (a.exitTime V) T = min (b.exitTime V) T := by
  have key : ∀ {a b : PlaneRay}, a.stoppedAt V → b.stoppedAt V → (∀ t ≤ T, t ≤ a.exitTime V → a.η t = f t) →
      (∀ t ≤ T, t ≤ b.exitTime V → b.η t = f t) → min (a.exitTime V) T ≤ min (b.exitTime V) T := by
    intro a b ha hb h1 h2
    refine le_min ?_ (min_le_right _ _)
    by_contra h
    obtain ⟨h3, h4⟩ := lt_min_iff.1 (not_le.1 h)
    refine hb.1 ?_
    rw [h2 _ h4.le le_rfl, ← h1 _ h4.le h3.le]
    exact ha.2.1 _ h3
  exact le_antisymm (key ha hb h1 h2) (key hb ha h2 h1)

theorem passive_mono {a : PlaneRay} {S T : ℝ} (h : a.passiveTo T) (hST : S ≤ T) : a.passiveTo S :=
  ⟨fun s t h1 h2 => h.1 s t h1 (h2.trans hST), fun s t h1 h2 => h.2 s t h1 (h2.trans hST)⟩

/-- **Two histories with one level cut have one ray up to its time.** -/
theorem det (hp : p.good) (hB : BankTurn p) (hV : (0 : ℂ) ∈ points V) {a b : PlaneRay} {x y : markedHistory M} (hx : Hist p M s K V c a x)
    (hy : Hist p M s K V c b y) {i : LevelIndex s} (hxy : K i x = K i y) : a.absolute (K i x).time = b.absolute (K i x).time := by
  obtain ⟨e, n, he, hs, ho, h1⟩ := driver_read hp hB hV hx i
  obtain ⟨e', n', he', hs', ho', h1'⟩ := driver_read hp hB hV hy i
  have hm := (hx.st.1 i).1
  rw [← hxy] at hs' ho'
  set J := K i x with hJ
  obtain ⟨-, h2, l, h3⟩ := N80_3Fin.Grw.ray_eq he he' (hs.symm.trans hs')
  have hn : n = n' + l := onLift_unique hm.2.2.2.1 ho (onLift_congr (fun t ht => h2 ht) (h3 _ le_rfl) ho')
  have hT : min (a.exitTime V) J.time = min (b.exitTime V) J.time :=
    exit_min (f := e.η) hx.ray.1 hy.ray.1 (fun t _ ht => (h1 t ht).1) fun t h4 ht => (h1' t ht).1.trans (h2 h4).symm
  set S := min (a.exitTime V) J.time with hS
  have ha : S ≤ a.exitTime V := min_le_left _ _
  have hb : S ≤ b.exitTime V := hT.le.trans (min_le_left _ _)
  have hSJ : S ≤ J.time := min_le_right _ _
  have eη : ∀ t ≤ S, a.η t = b.η t := fun t ht =>
    (h1 t (ht.trans ha)).1.trans ((h2 (ht.trans hSJ)).trans (h1' t (ht.trans hb)).1.symm)
  have eU : ∀ t ≤ S, a.U t = b.U t := fun t ht => by
    have e1 := (h1 t (ht.trans ha)).2
    have e2 := (h1' t (ht.trans hb)).2
    have e3 := h3 t (ht.trans hSJ)
    rw [hn] at e1
    push_cast at e1
    linarith
  have ca := rayAt_cont (p.seed c) hx.ray
  have cb := rayAt_cont (p.seed c) hy.ray
  have eX : ∀ t ≤ S, a.X t = b.X t := fun t ht =>
    N22_1.passive_separator_unique_to (passive_mono hx.ray.2.1.2 ha) (passive_mono hy.ray.2.1.2 hb) (fun t ht => eU t ht) ca.1.1 cb.1.1 ca.2 cb.2
      (fun u hu => (hx.ray.2.1.1.2.2.2 u (hu.trans ha)).1) (fun u hu => (hy.ray.2.1.1.2.2.2 u (hu.trans hb)).1) ht
  have fa : a.absolute (a.exitTime V) = a := hx.ray.1.2.2
  have fb : b.absolute (b.exitTime V) = b := hy.ray.1.2.2
  have ta : a.absolute J.time = a.absolute S := by
    conv_lhs => rw [← fa]
    unfold PlaneRay.absolute
    congr 1 <;> funext t <;> simp only [Function.comp, hS, min_assoc]
  have tb : b.absolute J.time = b.absolute S := by
    conv_lhs => rw [← fb]
    unfold PlaneRay.absolute
    congr 1 <;> funext t <;> simp only [Function.comp, hT, min_assoc]
  rw [ta, tb]
  unfold PlaneRay.absolute
  congr 1 <;> funext t
  · exact eU _ (min_le_left _ _)
  · exact eX _ (min_le_left _ _)
  · exact eη _ (min_le_left _ _)

end IGBlueprint.Lib.N80_5FinApf
