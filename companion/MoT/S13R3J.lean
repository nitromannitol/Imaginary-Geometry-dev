import IGBlueprint.Lib.N53_1FinETop
import IGBlueprint.Lib.N53_2FinTra
import IGBlueprint.Lib.N79_1FedConCrv
import IGBlueprint.Lib.N8_2ArcCloseSet
import MoT.S13C1
import MoT.S12E1E
import MoT.S12E1F
import MoT.S12NA

/-!
# 12.E3, part J: the clauses `outer` and `inner` for one chart of each piece (deterministic)

`Bnk`: the bank `t` of every piece on the side `s` is the restriction of `κ`. It is enough to know this for one chart of each piece, with all its
dilations, and for compact intervals.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S13R3

open MoT.Anc MoT.S12E1

/-- The two walls of the side `s` of the chord `c`. -/
abbrev wl (s : Side) (c : Curve) : Side → Curve := walls (sideOf s) fun _ : Fin 1 => c

variable {γ : ℝ} {c : Curve} {s : Side} {p p' : Piece}

theorem wl_simple (hc : c.Simple ∧ halfChord c) (s t : Side) : (wl s c t).Simple ∧ (wl s c t).run 1 = pole := by
  rcases side_cases s t with rfl | rfl
  · rw [wl, wall_out]; exact ⟨S13C0.ray_simple _, ray_one _⟩
  · rw [wl, wall_in]; exact ⟨hc.1, hc.2.2.1⟩

theorem wl_good (hc : c.Simple ∧ halfChord c) (s : Side) : S13C0.GoodWalls (wl s c) :=
  S13C0.goodWalls_chord (c := fun _ => c) hc.1 (fun t => S13C1.outwards hc t) _

/-- The point of the bank `t` at the distance `r`. -/
def bp (F : SphereMap) (t : Side) (r : ℝ) : ℂ := value (F (realPt (t.sign * r)))

theorem pt_value {y : Sph} (h : y ≠ pole) : pt (value y) = y := by
  induction y using OnePoint.rec with
  | infty => exact absurd rfl h
  | coe z => rfl

theorem bp_time (hp : IsPiece half (wl s c) p) (t : Side) {r : ℝ} (hr : 0 < r) :
    p.F (realPt (t.sign * r)) = (wl s c t).run (p.u t r) ∧ p.u t r ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨h0, -, h2, -, -, hi, hf⟩ := (hp.2 t).2
  have h := hi ▸ mem_image_of_mem (p.u t) (show r ∈ Ioi (0 : ℝ) from hr)
  exact ⟨hf r hr, h0.trans_lt h.1, h.2.trans_le h2⟩

theorem bp_fin (hc : c.Simple ∧ halfChord c) (hp : IsPiece half (wl s c) p) (t : Side) {r : ℝ} (hr : 0 < r) :
    p.F (realPt (t.sign * r)) ≠ pole := by
  obtain ⟨h1, h2⟩ := bp_time hp t hr
  obtain ⟨h3, h4⟩ := wl_simple hc s t
  rw [h1, ← h4]
  exact fun e => h2.2.ne (h3 (Ioo_subset_Icc_self h2) ⟨zero_le_one, le_rfl⟩ e)

theorem bp_inj (hc : c.Simple ∧ halfChord c) (hp : IsPiece half (wl s c) p) (t : Side) : InjOn (bp p.F t) (Ioi 0) := by
  intro r hr r' hr' e
  have h : p.F (realPt (t.sign * r)) = p.F (realPt (t.sign * r')) := by
    rw [← pt_value (bp_fin hc hp t hr), ← pt_value (bp_fin hc hp t hr')]; exact congrArg pt e
  obtain ⟨h1, h2⟩ := bp_time hp t hr
  obtain ⟨h1', h2'⟩ := bp_time hp t hr'
  rw [h1, h1'] at h
  exact (hp.2 t).2.2.2.2.2.1.injOn hr hr' ((wl_simple hc s t).1 (Ioo_subset_Icc_self h2) (Ioo_subset_Icc_self h2') h)

theorem bp_cont (hc : c.Simple ∧ halfChord c) (hp : IsPiece half (wl s c) p) (t : Side) : ContinuousOn (bp p.F t) (Ioi 0) := by
  have h1 : ContinuousOn (fun r => (wl s c t).run (p.u t r)) (Ioi 0) := (cont_run _).comp_continuousOn (hp.2 t).2.2.2.2.1
  exact (Lib.N34_4.OfChordMeas.cont_value.comp h1 fun r hr => (bp_time hp t hr).1 ▸ bp_fin hc hp t hr).congr fun r hr =>
    congrArg value (bp_time hp t hr).1

theorem bankImage_eq (hc : c.Simple ∧ halfChord c) (hp : IsPiece half (wl s c) p) (t : Side) {B : Set ℝ} (hB : B ⊆ Ioi 0) :
    bankImage p.F t B = bp p.F t '' B := by
  ext w; constructor
  · rintro ⟨_, ⟨_, ⟨r, hr, rfl⟩, rfl⟩, e⟩
    exact ⟨r, hr, congrArg value e⟩
  · rintro ⟨r, hr, rfl⟩
    exact ⟨_, ⟨_, ⟨r, hr, rfl⟩, rfl⟩, (pt_value (bp_fin hc hp t (hB hr))).symm⟩

/-- The bank `t` of all pieces on the side `s` is the restriction of `κ`. -/
def Bnk (γ : ℝ) (κ : Measure ℂ) (h : HField) (c : Curve) (s t : Side) : Prop :=
  ∀ p : Piece, IsPiece half (wl s c) p → ∀ B ⊆ Ioi (0 : ℝ), MeasurableSet B →
    bankLen γ (chg γ hWin (localCoord p.F) h) t B = κ (bankImage p.F t B)

/-- Compact intervals are enough. -/
theorem bank_ext (hc : c.Simple ∧ halfChord c) (hp : IsPiece half (wl s c) p) {κ : Measure ℂ} (hκ : S12N.Loc univ κ) {t : Side} {g : HField}
    (H : ∀ a b : ℝ, 0 < a → a ≤ b → bankLen γ g t (Icc a b) = κ (bankImage p.F t (Icc a b))) {B : Set ℝ} (hB : B ⊆ Ioi 0) (hm : MeasurableSet B) :
    bankLen γ g t B = κ (bankImage p.F t B) := by
  have he : MeasurableEmbedding ((Ioi (0 : ℝ)).domRestrict (bp p.F t)) := (bp_cont hc hp t).measurableEmbedding measurableSet_Ioi (bp_inj hc hp t)
  set ν : Measure ℝ := (κ.comap ((Ioi (0 : ℝ)).domRestrict (bp p.F t))).map Subtype.val
  have hν : ∀ {A : Set ℝ}, MeasurableSet A → A ⊆ Ioi 0 → ν A = κ (bankImage p.F t A) := fun {A} hA hA0 => by
    rw [Measure.map_apply measurable_subtype_coe hA, he.comap_apply, bankImage_eq hc hp t hA0]
    congr 1
    ext w; constructor
    · rintro ⟨r, hr, rfl⟩; exact ⟨r, hr, rfl⟩
    · rintro ⟨r, hr, rfl⟩; exact ⟨⟨r, hA0 hr⟩, hr, rfl⟩
  let J : ℕ → Set ℝ := fun n => Icc ((n : ℝ) + 1)⁻¹ (n + 1)
  have hpos : ∀ n : ℕ, (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := fun n => by positivity
  have key : ∀ n, (bankLen γ g t).restrict (J n) = ν.restrict (J n) := by
    intro n
    have h1 : ∀ a b : ℝ, bankLen γ g t (Icc a b ∩ J n) = ν (Icc a b ∩ J n) := fun a b => by
      rw [Icc_inter_Icc]
      have h0 : 0 < a ⊔ ((n : ℝ) + 1)⁻¹ := (hpos n).trans_le le_sup_right
      rw [hν measurableSet_Icc fun r hr => h0.trans_le hr.1]
      rcases le_or_gt (a ⊔ ((n : ℝ) + 1)⁻¹) (b ⊓ (n + 1)) with h2 | h2
      · exact H _ _ h0 h2
      · simp [Icc_eq_empty_of_lt h2, bankImage, raySet]
    refine Measure.ext_of_Icc' _ _ (fun a b _ => ?_) fun a b _ => ?_
    · rw [Measure.restrict_apply measurableSet_Icc, h1]
      refine ((measure_mono inter_subset_right).trans_lt ?_).ne
      have hJ : J n ⊆ Ioi 0 := fun r hr => (hpos n).trans_le hr.1
      rw [hν measurableSet_Icc hJ, bankImage_eq hc hp t hJ]
      exact hκ.2 _ (isCompact_Icc.image_of_continuousOn ((bp_cont hc hp t).mono hJ)) (subset_univ _)
    · rw [Measure.restrict_apply measurableSet_Icc, Measure.restrict_apply measurableSet_Icc, h1]
  have h3 := (Measure.restrict_iUnion_congr (s := J)).2 key
  have h4 : B ⊆ ⋃ n, J n := fun r hr => by
    have hr0 : 0 < r := hB hr
    obtain ⟨n, hn⟩ := exists_nat_ge (max r r⁻¹)
    refine mem_iUnion.2 ⟨n, inv_le_of_inv_le₀ hr0 ((le_max_right _ _).trans (hn.trans (by linarith))), (le_max_left _ _).trans (hn.trans (by linarith))⟩
  have h5 := congrArg (fun m : Measure ℝ => m B) h3
  simp only [Measure.restrict_apply hm, inter_eq_left.2 h4] at h5
  rw [h5, hν hm hB]

/-- Two charts of one piece. -/
theorem same_piece (hc : c.Simple ∧ halfChord c) (hp : IsPiece half (wl s c) p) (hp' : IsPiece half (wl s c) p') (hU : p.U = p'.U) :
    ∃ α : ℝ, 0 < α ∧ (∀ h : HField, chg γ hWin (localCoord p.F) h = chg γ hWin (mulChart (α : ℂ)) (chg γ hWin (localCoord p'.F) h)) ∧
      ∀ t B, bankImage p.F t B = bankImage (p'.F ∘ dilation α) t B := by
  obtain ⟨α, hα, h1, h2, -⟩ := S13C0.determined (wl_good hc s) hp hp' hU S13C1.pole_notMem_half
  refine ⟨α, hα, fun h => ?_, fun t B => ?_⟩
  · rw [← field_dil (x := ⟨h, c, 0, 0⟩) hα hp' h]
    refine S13C0.chg_congr h fun z hz => ?_
    show value (p.F (pt z)) = value (p'.F (dilation α (pt z)))
    rw [h1 z hz]; rfl
  · unfold bankImage
    congr 1
    refine image_congr ?_
    rintro _ ⟨r, -, rfl⟩
    rw [h2 r, Function.comp_apply, dil_real]

/-- **One chart of each piece is enough**: if `L` contains a chart for the domain of every piece. -/
theorem bnk_iff (hc : c.Simple ∧ halfChord c) {κ : Measure ℂ} (hκ : S12N.Loc univ κ) {h : HField} {t : Side} {L : Set Piece}
    (h1 : ∀ p ∈ L, IsPiece half (wl s c) p) (h2 : ∀ p, IsPiece half (wl s c) p → ∃ p' ∈ L, p.U = p'.U) :
    Bnk γ κ h c s t ↔ ∀ p ∈ L, ∀ x a b : ℝ, 0 < a → a ≤ b →
      bankLen γ (chg γ hWin (mulChart ((Real.exp x : ℝ) : ℂ)) (chg γ hWin (localCoord p.F) h)) t (Icc a b) =
        κ (bankImage (p.F ∘ dilation (Real.exp x)) t (Icc a b)) := by
  constructor
  · intro H p hp x a b ha _
    have h3 := H _ (piece_dil (x := ⟨h, c, 0, 0⟩) (Real.exp_pos x) (h1 p hp)) (Icc a b) (fun r hr => ha.trans_le hr.1) measurableSet_Icc
    rw [field_dil (x := ⟨h, c, 0, 0⟩) (Real.exp_pos x) (h1 p hp) h] at h3
    exact h3
  · intro H p hp B hB hm
    obtain ⟨p', hp', hU⟩ := h2 p hp
    obtain ⟨α, hα, e1, e2⟩ := same_piece (γ := γ) hc hp (h1 p' hp') hU
    refine bank_ext hc hp hκ (fun a b ha hab => ?_) hB hm
    have h3 := H p' hp' (Real.log α) a b ha hab
    rw [Real.exp_log hα] at h3
    rw [e1, e2]; exact h3

end MoT.S13R3
