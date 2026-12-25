import IGBlueprint.Lib.N14_2Slit
import MoT.S12E1B
import MoT.S12E1C
import MoT.S13C0B

/-!
# 12-E1, part F: the changes of time agree at the contacts (formula (eq:contact) of the text)

`G x none` is the chord, `G x (some s)` the ray `s`, with their measures `N x`. On the side `s` the wall `t` is the
arc `arcOf s t`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint MoT.Anc MoT.S13C0
open IGBlueprint.Lib.N5_3Fin (shore shore_cases)
open scoped ENNReal

namespace MoT.S12E1

variable {γ : ℝ} {R R' : Measure ℂ → HField} {x y : Weld} {s : Side} {p q : Piece}

/-- The three arcs, and their measures on the sphere. -/
def G (x : Weld) (i : Option Side) : Curve := i.elim x.c rayCurve
def N (x : Weld) (i : Option Side) : Measure Sph := i.elim (x.seam.map pt) fun _ => x.ray.map realPt

/-- The wall `t` of the side `s`. -/
def arcOf (s t : Side) : Option Side := if t = s then some s else none

theorem arc_self (s : Side) : arcOf s s = some s := ite_eq_left rfl
theorem arc_opp (s : Side) : arcOf s s.opp = none := by cases s <;> simp [arcOf, Side.opp]

theorem side_cases (s t : Side) : t = s ∨ t = s.opp := by cases s <;> cases t <;> simp [Side.opp]

theorem wall_eq (x : Weld) (s t : Side) : walls (sideOf s) (fun _ : Fin 1 => x.c) t = G x (arcOf s t) := by
  rcases side_cases s t with rfl | rfl
  · rw [wall_out, arc_self]; rfl
  · rw [wall_in, arc_opp]; rfl

theorem emb_pt : MeasurableEmbedding pt := OnePoint.isOpenEmbedding_coe.measurableEmbedding

theorem emb_real : MeasurableEmbedding realPt :=
  Continuous.measurableEmbedding (OnePoint.continuous_coe.comp Complex.continuous_ofReal)
    fun _ _ h => Lib.N4_5D.realPt_inj h

theorem N_chord (x : Weld) (A : Set Sph) : N x none A = x.seam (pt ⁻¹' A) := emb_pt.map_apply _ _
theorem N_ray (x : Weld) (s : Side) (A : Set Sph) : N x (some s) A = x.ray (realPt ⁻¹' A) := emb_real.map_apply _ _

theorem arc_chord (hx : Weldable γ R x) : Arc (N x none) (G x none) where
  simple := hx.simple
  atom z := by
    rw [N_chord]
    refine measure_mono_null (t := {value z}) ?_ (hx.seam_atom _)
    rintro w hw; rw [← show pt w = z from hw]; rfl
  pos t u h0 h1 h2 := by rw [N_chord]; exact hx.seam_pos t u h0 h1 h2
  fin u hu := by rw [N_chord]; exact hx.seam_fin u hu

theorem ray_atom (hx : Weldable γ R x) (a : ℝ) : x.ray {a} = 0 := hx.ray_diffuse.1 a

theorem arc_ray (hx : Weldable γ R x) (s : Side) : Arc (N x (some s)) (G x (some s)) where
  simple := ray_simple s
  atom z := by
    rw [N_ray]
    refine measure_mono_null (t := {(value z).re}) ?_ (ray_atom hx _)
    rintro w hw; rw [← show realPt w = z from hw]; simp [realPt, value, pt]
  pos t u h0 h1 h2 := by rw [N_ray]; exact ray_part_pos hx s h0 h1 h2
  fin u hu := by
    rw [N_ray]
    obtain ⟨Y, my, hY⟩ := ray_run s
    rcases le_or_gt u 0 with h0 | h0
    · show x.ray (realPt ⁻¹' ((rayCurve s).run '' Ioo 0 u)) < ⊤
      rw [Ioo_eq_empty (not_lt.2 h0)]; simp
    · refine (measure_mono ?_).trans_lt (hx.ray_fin s (Y u))
      rintro a ⟨v, hv, e⟩
      have hv' : v ∈ Ioo (0 : ℝ) 1 := ⟨hv.1, hv.2.trans hu⟩
      refine ⟨Y v, ⟨(hY v hv').1, (my hv' ⟨h0, hu⟩ hv.2).le⟩, ?_⟩
      exact Lib.N4_5D.realPt_inj ((hY v hv').2.symm.trans e)

theorem arc_all (hx : Weldable γ R x) (i : Option Side) : Arc (N x i) (G x i) := by
  cases i
  exacts [arc_chord hx, arc_ray hx _]

/-- The bank of a piece is the restriction of the measure of the wall. -/
theorem bank_wall (hx : Weldable γ R x) (hp : PieceOf x s p) (t : Side) {B : Set ℝ} (hB : B ⊆ Ioi 0)
    (hm : MeasurableSet B) : bankLen γ (chg γ hWin (localCoord p.F) x.h) t B =
      N x (arcOf s t) ((G x (arcOf s t)).run '' (p.u t '' B)) := by
  obtain ⟨-, -, -, -, -, -, hf⟩ := (hp.2 t).2
  rw [wall_eq] at hf
  have e : p.F '' (realPt '' raySet t B) = (G x (arcOf s t)).run '' (p.u t '' B) := by
    rw [raySet, image_image, image_image, image_image]
    exact image_congr fun r hr => hf r (hB hr)
  rcases side_cases s t with rfl | rfl
  · rw [hx.outer _ p hp B hB hm, arc_self, N_ray, ← arc_self, ← e]; rfl
  · rw [hx.inner s p hp B hB hm, arc_opp, N_chord, ← arc_opp s, ← e]; rfl

theorem bank_part (hx : Weldable γ R x) (hp : PieceOf x s p) (t : Side) {r : ℝ} (hr : 0 < r) :
    bankLen γ (chg γ hWin (localCoord p.F) x.h) t (Ioo 0 r) =
      N x (arcOf s t) ((G x (arcOf s t)).run '' Ioo (p.a t) (p.u t r)) := by
  rw [bank_wall hx hp t Ioo_subset_Ioi_self measurableSet_Ioo]
  obtain ⟨-, -, -, -, hm, hi, -⟩ := (hp.2 t).2
  congr 2
  ext v; constructor
  · rintro ⟨r', hr', rfl⟩
    have : p.u t r' ∈ Ioo (p.a t) (p.b t) := hi ▸ mem_image_of_mem _ (show r' ∈ Ioi (0 : ℝ) from hr'.1)
    exact ⟨this.1, hm hr'.1 hr hr'.2⟩
  · intro hv
    have h1 : p.u t r ∈ Ioo (p.a t) (p.b t) := hi ▸ mem_image_of_mem _ (show r ∈ Ioi (0 : ℝ) from hr)
    obtain ⟨r', hr', rfl⟩ : v ∈ p.u t '' Ioi 0 := hi ▸ ⟨hv.1, hv.2.trans h1.2⟩
    exact ⟨r', ⟨hr', (hm.lt_iff_lt hr' hr).1 hv.2⟩, rfl⟩

theorem bank_total (hx : Weldable γ R x) (hp : PieceOf x s p) (t : Side) :
    bankLen γ (chg γ hWin (localCoord p.F) x.h) t (Ioi 0) =
      N x (arcOf s t) ((G x (arcOf s t)).run '' Ioo (p.a t) (p.b t)) := by
  rw [bank_wall hx hp t Subset.rfl measurableSet_Ioi, (hp.2 t).2.2.2.2.2.2.1]

/-! ## Contacts -/

/-- `w s` and `w s.opp` are the times of one point on the ray and on the chord. -/
def Contact (x : Weld) (s : Side) (w : Side → ℝ) : Prop :=
  (∀ t, w t ∈ Icc (0 : ℝ) 1) ∧ x.c.run (w s.opp) = (rayCurve s).run (w s)

theorem contact_a (hp : PieceOf x s p) : Contact x s p.a :=
  ⟨fun _ => ⟨(mem_times hp).1, (mem_times hp).2.1.le.trans (mem_times hp).2.2⟩, (piece_marks hp).1⟩

theorem contact_b (hp : PieceOf x s p) : Contact x s p.b :=
  ⟨fun _ => ⟨(mem_times hp).1.trans (mem_times hp).2.1.le, (mem_times hp).2.2⟩, (piece_marks hp).2⟩

theorem contact_one (hx : Weldable γ R x) (s : Side) : Contact x s fun _ => 1 :=
  ⟨fun _ => ⟨zero_le_one, le_rfl⟩, (show x.c.run 1 = pole from hx.chord.2.1).trans (ray_one s).symm⟩

theorem contact_order (hx : Weldable γ R x) {w w' : Side → ℝ} (h : Contact x s w) (h' : Contact x s w') (t : Side) :
    w t < w' t ↔ w s.opp < w' s.opp := by
  rcases side_cases s t with rfl | rfl
  · exact (contact_lt hx (h.1 _) (h'.1 _) (h.1 _) (h'.1 _) h.2 h'.2).symm
  · rfl

/-- The contacts have measure zero, for both measures. -/
theorem contact_null (hx : Weldable γ R x) (s : Side) :
    N x none (shore s) = 0 ∧ N x (some s) x.c.trace = 0 := by
  refine ⟨?_, by rw [N_ray]; exact hx.contact_ray⟩
  rw [N_chord]
  refine measure_mono_null (fun z hz => ?_) hx.contact_seam
  rcases shore_cases hz with h | ⟨a, -, h⟩
  · exact absurd h (OnePoint.coe_ne_infty z)
  · show z.im = 0
    rw [OnePoint.coe_injective h, Complex.ofReal_im]

theorem same_times (hx : Weldable γ R x) (hp : PieceOf x s p) (hq : PieceOf x s q) (h : p.U = q.U) :
    p.a = q.a ∧ p.b = q.b := by
  obtain ⟨-, -, -, -, -, h1⟩ := determined
    (goodWalls_chord (c := fun _ => x.c) hx.simple (fun s => hx.order s) _) hp hq h
    (fun ⟨z, _, e⟩ => OnePoint.coe_ne_infty z e)
  exact h1

/-- **Formula (eq:contact).** At a contact the length on the chord and the length on the ray are the sums of the
lengths of the pieces before it. -/
theorem contact_sum (hx : Weldable γ R x) {J : Set ℕ} {P : ℕ → Piece} (hP : ∀ m ∈ J, PieceOf x s (P m))
    (hall : ∀ p', PieceOf x s p' → ∃ m ∈ J, (P m).U = p'.U) (hinj : InjOn (fun m => (P m).U) J)
    {w : Side → ℝ} (hw : Contact x s w) (t : Side) :
    len (N x (arcOf s t)) (G x (arcOf s t)) (w t) = ∑' i : {i : J // (P i).a s.opp < w s.opp},
      N x (arcOf s t) ((G x (arcOf s t)).run '' Ioo ((P i).a t) ((P i).b t)) := by
  have hle : ∀ {w w' : Side → ℝ}, Contact x s w → Contact x s w' → ∀ t, (w t ≤ w' t ↔ w s.opp ≤ w' s.opp) :=
    fun h h' t => by rw [← not_lt, ← not_lt, contact_order hx h' h t]
  have hPi : ∀ i : J, PieceOf x s (P i) := fun i => hP i i.2
  have hgap : ∀ {w : Side → ℝ}, Contact x s w → ∀ i : J, w s.opp ≤ (P i).a s.opp ∨ (P i).b s.opp ≤ w s.opp := by
    intro w hw i
    by_contra! h
    exact chord_gap hx (hPi i) h (hw.2 ▸ ray_mem_shore s (hw.1 s))
  have h := len_sum (K := N x (arcOf s t)) (arc_all hx (arcOf s t)).simple (ι := J) (a := fun i => (P i).a t)
    (b := fun i => (P i).b t) (t := w t) (fun i => (mem_times (hPi i)).1) (fun i => (mem_times (hPi i)).2.2)
    (fun i j hij => ?_) (hw.1 t) (fun i hi => ?_) ?_
  · rw [h]
    exact (Equiv.subtypeEquivRight fun i : J => contact_order hx (contact_a (hPi i)) hw t).tsum_eq
      (fun i : {i : J // (P i).a s.opp < w s.opp} =>
        N x (arcOf s t) ((G x (arcOf s t)).run '' Ioo ((P i).a t) ((P i).b t)))
  · -- different pieces have disjoint intervals
    refine disjoint_left.2 fun u hu hu' => ?_
    rcases hgap (contact_a (hPi i)) j with h1 | h1
    · rcases hgap (contact_b (hPi i)) j with h2 | h2
      · have h3 := (hle (contact_b (hPi i)) (contact_a (hPi j)) t).2 h2
        exact absurd (hu.2.trans_le h3) hu'.1.not_gt
      · -- both contain a time close to the first mark of `j`
        have h4 : (P i).U = (P j).U := by
          obtain ⟨v, hv⟩ := nonempty_Ioo.2 (mem_times (t := s.opp) (hPi j)).2.1
          exact piece_overlap hx (hPi i) (hPi j) ⟨h1.trans_lt hv.1, hv.2.trans_le h2⟩ hv
        exact hij (Subtype.ext (hinj i.2 j.2 h4))
    · have h3 := (hle (contact_b (hPi j)) (contact_a (hPi i)) t).2 h1
      exact absurd (hu'.2.trans_le h3) hu.1.not_gt
  · rcases hgap hw i with h1 | h1
    · exact absurd hi.1 (not_lt.2 ((hle hw (contact_a (hPi i)) t).2 h1))
    · exact absurd hi.2 (not_lt.2 ((hle (contact_b (hPi i)) hw t).2 h1))
  · -- the rest are contacts
    have hsub : ∀ {u}, u ∈ {u ∈ Ioo 0 (w t) | ∀ i : J, u ∉ Ioo ((P i).a t) ((P i).b t)} →
        u ∈ Icc (0 : ℝ) 1 ∧ ¬ ∃ p', PieceOf x s p' ∧ u ∈ Ioo (p'.a t) (p'.b t) := by
      rintro u ⟨hu, hn⟩
      refine ⟨⟨hu.1.le, hu.2.le.trans (hw.1 t).2⟩, ?_⟩
      rintro ⟨p', hp', hu'⟩
      obtain ⟨m, hm, e⟩ := hall p' hp'
      obtain ⟨e1, e2⟩ := same_times hx (hP m hm) hp' e
      exact hn ⟨m, hm⟩ (by rw [e1, e2]; exact hu')
    rcases side_cases s t with rfl | rfl
    · rw [arc_self]
      refine measure_mono_null ?_ (contact_null hx t).2
      rintro _ ⟨u, hu, rfl⟩
      by_contra hc
      exact (hsub hu).2 (ray_cover hx (hsub hu).1 hc)
    · rw [arc_opp]
      refine measure_mono_null ?_ (contact_null hx s).1
      rintro _ ⟨u, hu, rfl⟩
      by_contra hc
      exact (hsub hu).2 (chord_cover hx (hsub hu).1 hc)

end MoT.S12E1
