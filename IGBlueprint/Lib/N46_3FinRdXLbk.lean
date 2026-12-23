import IGBlueprint.Lib.N66_1FinRRay
import IGBlueprint.Lib.N66_1FinRRid
import IGBlueprint.Lib.N29_12FinCont
import IGBlueprint.Lib.N27_5FinHRLaw

/-!
# Node 46.3, `ReadStep`: heights of a path in the logarithmic plane

`Lbk p T b t`: near the time `t` the plane field `T`, read through the exponential map and all side charts of the passage `b` of the logarithmic
plane, has the heights of `b`. `lbk_of`: the heights of a ray of the plane field of a disc are carried to `b`. `off_eq`: they determine the offset.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Real

namespace IGBlueprint.Lib.N46_3Fin.RdX

open IGBlueprint IGBlueprint.Lib.N27_3Fin IGBlueprint.Lib.N62_8Fin
open IGBlueprint.Lib.N66_1Fin (reoff reoff_chart side_carry Sided)
open IGBlueprint.Lib.N29_12Fin (Lab)

variable {p : Seed} {T : PlaneField} {b : Passage} {t : ℝ}

/-- The added term of the exponential map read in a chart `Φ` with the derivative argument `α`. -/
def Et (p : Seed) (α : ℂ → ℝ) (Φ : ℂ → ℂ) : ℂ → ℝ := fun z => -p.σ * α z - (p.A + p.σ) * (Φ z).im - p.b * (Φ z).re

/-- The plane field read in the half disc of a chart of the logarithmic plane. -/
def lf (p : Seed) (T : PlaneField) (q : ℝ) (α : ℂ → ℝ) (Φ : ℂ → ℂ) : Fld (hCap q) := pullAdd (hCap q) (Complex.exp ∘ Φ) (Et p α Φ) T

/-- **The heights of a passage of the logarithmic plane.** -/
def Lbk (p : Seed) (T : PlaneField) (b : Passage) (t : ℝ) : Prop :=
  ∀ σ r Φ L α ρ, SideChart b σ t r Φ L α ρ →
    ∃ r' ∈ Ioc 0 r, InjOn (Complex.exp ∘ Φ) (halfDisk r') ∧ ∀ q ∈ Ioc 0 r', ∀ x ∈ Ioo (-q) q, ∀ y ∈ Ioo (-q) q, x < y →
      boundaryValue (lf p T q α Φ) (Ioo (-q) q) (bankHeight p.q b σ L ρ x y)

/-- A boundary value in a smaller half disc. -/
theorem pull_small {r q : ℝ} (hq : q ≤ r) {f : ℂ → ℂ} {g : ℂ → ℝ} (hd : DifferentiableOn ℂ f (halfDisk r)) (hi : InjOn f (halfDisk r))
    (hg : ContinuousOn g (halfDisk r)) {v : ℝ} (hv : boundaryValue (pullAdd (hCap r) f g T) (Ioo (-r) r) v) :
    boundaryValue (pullAdd (hCap q) f g T) (Ioo (-q) q) v := by
  have hH : halfDisk q ⊆ halfDisk r := half_mono hq
  have hle : hCap q ≤ hCap r := fun z hz => by
    have hz' : z ∈ points (hCap q) := hz
    rw [cap_pts] at hz'
    show z ∈ points (hCap r)
    rw [cap_pts]; exact hH hz'
  have e : pullAdd (hCap q) f g T = restrictField (hCap q) (pullAdd (hCap r) f g T) := by
    rw [← N21_2.pullAdd_id_restrict hle, N4_6FieldCompose.pullAdd_comp (by rwa [cap_pts]) (by rwa [cap_pts]) (U := ⊤) (mapsTo_univ _ _) (by rwa [cap_pts])
      differentiableOn_id (injOn_id _) hle continuousOn_const]
    exact N21_2Fin.pullAdd_congr_window T (fun _ _ => rfl) fun _ _ => (add_zero _).symm
  rw [e]
  refine bv_restrict hle (q := 0) (ε := q) (by rw [cap_pts, Complex.ofReal_zero]; exact inter_comm _ _) hv (Ioo_subset_Ioo (by linarith) hq) fun x hx => ?_
  rwa [zero_sub, zero_add]

/-- The field on the sheet of a disc, read through the exponential map. -/
theorem lf_sheet {L : Lab} (hL : L.ok ⊤) {q : ℝ} {α : ℂ → ℝ} {Φ : ℂ → ℂ} (hd : DifferentiableOn ℂ Φ (halfDisk q))
    (hi : InjOn (Complex.exp ∘ Φ) (halfDisk q)) (hα : ContinuousOn α (halfDisk q)) (hm : ∀ z ∈ halfDisk q, Complex.exp (Φ z) ∈ points L.win ∧
      L.sh.log (Complex.exp (Φ z)) = Φ z) {g : PlaneField} {c : ℝ} (hf : restrictField L.win g = shift (L.sh.field L.win p T) c) :
    coordField (hCap q) (Complex.exp ∘ Φ) (fun z => α z + (Φ z).im) (chi p.q) g = shift (lf p T q α Φ) c := by
  have hde : DifferentiableOn ℂ (Complex.exp ∘ Φ) (points (hCap q)) := by rw [cap_pts]; exact Complex.differentiable_exp.comp_differentiableOn hd
  have hie : InjOn (Complex.exp ∘ Φ) (points (hCap q)) := by rwa [cap_pts]
  have hme : MapsTo (Complex.exp ∘ Φ) (points (hCap q)) (points L.win) := by rw [cap_pts]; exact fun z hz => (hm z hz).1
  have ha : ContinuousOn (fun z => α z + (Φ z).im) (points (hCap q)) := by
    rw [cap_pts]; exact hα.add (Complex.continuous_im.comp_continuousOn hd.continuousOn)
  have hins : ContinuousOn (L.sh.insertion p) (points L.win) := by
    have := hL.over.1.continuousOn
    unfold Sheet.insertion
    exact (continuousOn_const.mul (Complex.continuous_im.comp_continuousOn this)).sub (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn this))
  rw [← pull_restrict (V := L.win) le_top (chi p.q) hde hie hme ha g, hf, coordField, N21_2.pullAdd_shift_window hde hie hme (ha.const_mul _),
    N27_5FinHR.field_eq le_top hL.over p T, N4_6FieldCompose.pullAdd_comp (U := ⊤) (f := fun z => z) differentiableOn_id (injOn_id _) (mapsTo_univ _ _) hins hde hie hme (ha.const_mul _)]
  congr 1
  refine N21_2Fin.pullAdd_congr_window T (fun _ _ => rfl) fun z hz => ?_
  rw [cap_pts] at hz
  show L.sh.insertion p (Complex.exp (Φ z)) + -chi p.q * (α z + (Φ z).im) = Et p α Φ z
  unfold Sheet.insertion Et
  rw [(hm z hz).2]
  show _ + -p.σ * _ = _
  ring

/-- The height of a carried passage. -/
theorem height_carry {k : ℝ} {V : Set ℂ} {ψ : ℂ → ℂ} {D : ℂ → ℂ → ℝ} (hT : PairLift V ψ D) {a p : Passage} {I : Set ℝ} {κ : ℝ → ℝ}
    (C : Carries k 0 V ψ D a p I κ) {σ : Side} {L : ℂ → ℂ → ℝ} {Φ : ℂ → ℂ} {ρ g : ℝ → ℝ} {x y : ℝ}
    (hx : g (ρ x) ∈ I ∧ κ (g (ρ x)) = ρ x) (hy : g (ρ y) ∈ I ∧ κ (g (ρ y)) = ρ y) (px : Φ x = p.pos (ρ x)) (py : Φ y = p.pos (ρ y)) (hpne : Φ x ≠ Φ y) :
    bankHeight k a σ (fun z w => L z w + D (Φ z) (Φ w)) (fun x => g (ρ x)) x y = bankHeight k p σ L ρ x y := by
  obtain ⟨x1, x2⟩ := hx
  obtain ⟨y1, y2⟩ := hy
  have hgne : g (ρ x) ≠ g (ρ y) := fun h => hpne (by rw [px, py, ← x2, ← y2, h])
  have vx := (C.pos _ x1).1
  have vy := (C.pos _ y1).1
  rw [x2, ← px] at vx
  rw [y2, ← py] at vy
  unfold bankHeight
  dsimp only
  rcases lt_or_gt_of_ne hgne with h | h
  · have h1 := C.mono x1 y1 h
    have h2 := C.arg _ x1 _ y1 h
    rw [x2, y2] at h1 h2
    rw [min_eq_left h.le, max_eq_right h.le, min_eq_left h1.le, max_eq_right h1.le, px, py]
    linarith
  · have h1 := C.mono y1 x1 h
    have h2 := C.arg _ y1 _ x1 h
    rw [x2, y2] at h1 h2
    rw [min_eq_right h.le, max_eq_left h.le, min_eq_right h1.le, max_eq_left h1.le, (hT.2 _ vx _ vy hpne).2, px, py]
    linarith

theorem unsh {U : Window} (f : Fld U) (c : ℝ) : shift (shift f c) (-c) = f :=
  N25_2Pin.fld_ext fun φ => by rw [N25_2Pin.shift_apply, N25_2Pin.shift_apply]; ring

/-- **The heights of a ray in a disc pass to the logarithmic plane.** -/
theorem lbk_of {V : Set ℂ} (hV : IsOpen V) (iE : InjOn Complex.exp V) {D : ℂ → ℂ → ℝ} (hT : PairLift V Complex.exp D)
    (hdiag : ∀ z ∈ V, Tendsto (D z) (𝓝[≠] z) (𝓝 z.im)) {L : Lab} (hL : L.ok ⊤)
    (hm : ∀ z ∈ V, Complex.exp z ∈ points L.win ∧ L.sh.log (Complex.exp z) = z) {g : PlaneField} {c : ℝ}
    (hf : restrictField L.win g = shift (L.sh.field L.win p T) c) {a : Passage} {s : ℝ} {I : Set ℝ} {κ : ℝ → ℝ}
    (C : Carries p.q 0 V Complex.exp D a b I κ) (hI : I ∈ 𝓝 s) (hts : κ s = t) (hb : Banked p.q g a s) : Lbk p T (reoff b (b.offset - c)) t := by
  intro σ r Φ L' α ρ S₀
  have S : SideChart b σ t r Φ L' α ρ := reoff_chart S₀ b.offset
  obtain ⟨r₀, hr₀, γ, S', hin, hg⟩ := side_carry hV Complex.differentiable_exp.differentiableOn iE hT hdiag C hI hts S
  obtain ⟨r', hr', hv⟩ := hb σ r₀ _ _ _ _ S' fun _ _ => trivial
  have hJ : Ioo (-r') r' ⊆ Ioo (-r₀) r₀ := Ioo_subset_Ioo (by linarith [hr'.2]) hr'.2
  have hH' : halfDisk r' ⊆ halfDisk r₀ := half_mono hr'.2
  have hJr : Ioo (-r₀) r₀ ⊆ Ioo (-r) r := Ioo_subset_Ioo (by linarith [hr₀.2]) hr₀.2
  have hHr : halfDisk r' ⊆ halfDisk r := hH'.trans (half_mono hr₀.2)
  have hsV : MapsTo Φ (halfDisk r') V := fun z hz => hin (half_base (hH' hz))
  have hα : ContinuousOn α (halfDisk r') := (diag_cont (half_convex r) (half_open r) (half_nonempty S.pos) S.diff (S.inj.mono half_base)
    (pairLift_mono S.pair half_base) S.diag).mono hHr
  have hd : DifferentiableOn ℂ Φ (halfDisk r') := S.diff.mono hHr
  have hi : InjOn (Complex.exp ∘ Φ) (halfDisk r') := iE.comp (S.inj.mono (hHr.trans half_base)) hsV
  refine ⟨r', ⟨hr'.1, hr'.2.trans hr₀.2⟩, hi, fun q hq x hx y hy hxy => ?_⟩
  have hqJ : Ioo (-q) q ⊆ Ioo (-r') r' := Ioo_subset_Ioo (by linarith [hq.2]) hq.2
  replace hx := hqJ hx
  replace hy := hqJ hy
  have h3 := hv x hx y hy hxy
  rw [lf_sheet hL hd hi hα (fun z hz => hm _ (hsV hz)) hf] at h3
  have hne : (x : ℂ) ≠ y := fun h => hxy.ne (Complex.ofReal_injective h)
  have hB : base r₀ ⊆ base r := base_mono' hr₀.2
  have h4 := bv_shift (c := -c) h3
  rw [unsh, height_carry hT C (hg x (hJ hx)) (hg y (hJ hy)) (S.mem x (hJr (hJ hx))).2 (S.mem y (hJr (hJ hy))).2
    fun h => hne (S.inj (hB (N62_8Fin.mem_base (hJ hx))) (hB (N62_8Fin.mem_base (hJ hy))) h)] at h4
  have h5 : bankHeight p.q b σ L' ρ x y + -c = bankHeight p.q (reoff b (b.offset - c)) σ L' ρ x y := by
    unfold bankHeight reoff; ring
  rw [h5] at h4
  refine pull_small hq.2 (Complex.differentiable_exp.comp_differentiableOn hd) hi ?_ h4
  exact ((continuousOn_const.mul hα).sub (continuousOn_const.mul (Complex.continuous_im.comp_continuousOn hd.continuousOn))).sub
    (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn hd.continuousOn))

/-- **The heights determine the offset.** -/
theorem Lbk.off_eq {o o' : ℝ} (h1 : Lbk p T (reoff b o) t) (h2 : Lbk p T (reoff b o') t) (hs : Sided univ b t) : o = o' := by
  obtain ⟨σ, r, Φ, L, α, ρ, S, -⟩ := hs
  obtain ⟨r₁, hr₁, -, a1⟩ := h1 σ r Φ L α ρ (reoff_chart S o)
  obtain ⟨r₂, hr₂, -, a2⟩ := h2 σ r Φ L α ρ (reoff_chart S o')
  have hq : 0 < min r₁ r₂ := lt_min hr₁.1 hr₂.1
  have hx : (0 : ℝ) ∈ Ioo (-min r₁ r₂) (min r₁ r₂) := ⟨by linarith, hq⟩
  have hy : min r₁ r₂ / 2 ∈ Ioo (-min r₁ r₂) (min r₁ r₂) := ⟨by linarith, by linarith⟩
  have := N59_2Fin.boundaryValue_unique isOpen_Ioo ⟨0, hx⟩ (a1 _ ⟨hq, min_le_left _ _⟩ 0 hx _ hy (by linarith))
    (a2 _ ⟨hq, min_le_right _ _⟩ 0 hx _ hy (by linarith))
  unfold bankHeight reoff at this
  dsimp only at this
  linarith

end IGBlueprint.Lib.N46_3Fin.RdX
