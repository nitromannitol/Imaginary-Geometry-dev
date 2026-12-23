import IGBlueprint.Lib.N48_4FinGeo
import IGBlueprint.Lib.N48_1FinStage
import IGBlueprint.Lib.N36_2FinTarAbs
import IGBlueprint.Lib.N17_2Rev

/-!
# Node 48.4: a path with its lenses

`Base`: a path in the logarithmic plane, and for each lens between the two walls the time interval in which the path runs through the lens
along a chord. `Pre`: the identities hold after the exponential map, and the path runs through the lenses in the order of the walls. `Run`: the
identities hold in the logarithmic plane.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Function
open scoped Real

namespace IGBlueprint.Lib.N48_4Fin

open IGBlueprint IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_2 IGBlueprint.Lib.N36_2Fin
open IGBlueprint.Lib.N29_5Fin hiding exists_incident cell_of_incident Below.refl

theorem ft : fullTurn ≠ 0 := by unfold fullTurn; positivity

/-- The chord of a lens: it covers both rays, and the first visits on each ray are in order. -/
structure Chd (b : Curve) : Prop where
  sub : b.trace ⊆ closure half
  st : b.run 0 = pt 0
  fn : b.run 1 = pole
  st' : ∀ v ∈ Ioc (0:ℝ) 1, b.run v ≠ pt 0
  fn' : ∀ v ∈ Ico (0:ℝ) 1, b.run v ≠ pole
  real : ∀ x : ℝ, realPt x ∈ b.trace
  order : ∀ s ∈ Icc (0:ℝ) 1, ∀ x y : ℝ, (0 < y ∧ y < x) ∨ (x < y ∧ y < 0) → realPt x ∈ Past b s → realPt y ∈ Past b s
  hit : ∃ v ∈ Ioo (0:ℝ) 1, b.run v ∈ half

/-- **A path with its lenses.** `T` has one lens for each component of the gap. -/
structure Base (a c : Passage) (T : Set Lens) (B : Lens → Curve) (φ : Lens → ℝ → ℝ) (S : ℝ → ℂ) : Prop where
  str : Str a c
  inc : ∀ l ∈ T, l.incident a c
  all : ∀ l : Lens, l.incident a c → ∃ l' ∈ T, points l'.dom = points l.dom
  one : ∀ l ∈ T, ∀ l' ∈ T, points l.dom = points l'.dom → l = l'
  cpt : ∀ l ∈ T, IsCompact (closure (points l.dom))
  cS : Continuous S
  top : Tendsto (Complex.re ∘ S) atBot atTop
  bot : Tendsto (Complex.re ∘ S) atTop atBot
  mono : ∀ l ∈ T, StrictMonoOn (φ l) (Icc 0 1)
  cont : ∀ l ∈ T, ContinuousOn (φ l) (Icc 0 1)
  dens : ∀ s t : ℝ, s < t → ∃ l ∈ T, (Ioo s t ∩ φ l '' Ioo 0 1).Nonempty
  disj : ∀ l ∈ T, ∀ l' ∈ T, (φ l '' Ioo 0 1 ∩ φ l' '' Ioo 0 1).Nonempty → l = l'
  ch : ∀ l ∈ T, Chd (B l)

/-- The chord of a lens in the logarithmic plane. -/
def lp (B : Lens → Curve) (l : Lens) (v : ℝ) : ℂ := unpack (l.chart (exchange ((B l).run v)))

/-- The identities after the exponential map, and the order of the lenses. -/
structure Pre (a c : Passage) (T : Set Lens) (B : Lens → Curve) (φ : Lens → ℝ → ℝ) (S : ℝ → ℂ) : Prop extends Base a c T B φ S where
  path : ∀ l ∈ T, ∀ v ∈ Icc (0:ℝ) 1, Complex.exp (S (φ l v)) = Complex.exp (lp B l v)
  ord : ∀ l ∈ T, ∀ l' ∈ T, ∀ {s₀ s₁ t₀ t₁ s₀' s₁' t₀' t₁' : ℝ}, Cof a c l s₀ s₁ t₀ t₁ → Cof a c l' s₀' s₁' t₀' t₁' → s₁ ≤ s₀' → φ l' 1 ≤ φ l 0

/-- The identities in the logarithmic plane. -/
structure Run (a c : Passage) (T : Set Lens) (B : Lens → Curve) (φ : Lens → ℝ → ℝ) (S : ℝ → ℂ) : Prop extends Base a c T B φ S where
  path : ∀ l ∈ T, ∀ v ∈ Icc (0:ℝ) 1, S (φ l v) = lp B l v
  cov : ∀ s, (∃ l ∈ T, s ∈ φ l '' Ioo 0 1) ∨ S s ∈ range a.pos ∩ range c.pos

variable {a c : Passage} {T : Set Lens} {B : Lens → Curve} {φ : Lens → ℝ → ℝ} {S : ℝ → ℂ} {l : Lens}

theorem exch_closure {x : Sph} (hx : x ∈ closure half) : exchange x ∈ closure half :=
  N17_2Raw.mapsTo_exchange_half.closure N17_2Rev.continuous_exchange hx

/-- The closed lens in the logarithmic plane. -/
theorem lens_point (hv : l.valid) (hc : IsCompact (closure (points l.dom))) {x : Sph} (hx : x ∈ closure half) :
    packed (unpack (l.chart x)) = l.chart x ∧ unpack (l.chart x) ∈ closure (points l.dom) := by
  have hr : closure l.room ⊆ packed '' closure (points l.dom) := by
    refine closure_minimal (image_mono subset_closure) (hc.image ?_).isClosed
    exact OnePoint.continuous_coe.comp continuous_pk
  obtain ⟨w, hw, e⟩ := hr (hv.2.2.2.1.mapsTo hx)
  have e' : unpack (l.chart x) = w := by rw [← e, packed_eq, unpack_pk]
  rw [e']; exact ⟨e, hw⟩

theorem lens_cont (hv : l.valid) (hc : IsCompact (closure (points l.dom))) : ContinuousOn (fun x => unpack (l.chart x)) (closure half) := by
  have h1 : ContinuousOn (fun x => unpk (value (l.chart x))) (closure half) := by
    intro x hx
    obtain ⟨e, -⟩ := lens_point hv hc hx
    have h2 : l.chart x ≠ pole := by rw [← e]; exact OnePoint.coe_ne_infty _
    have h3 : value (l.chart x) ∈ Diam := by rw [← e]; exact pk_mem _
    have h4 : ContinuousWithinAt (fun x => value (l.chart x)) (closure half) x :=
      (WindSwap.continuousAt_value h2).comp_continuousWithinAt (hv.2.2.1 x hx)
    exact ContinuousAt.comp_continuousWithinAt (f := fun x => value (l.chart x)) (continuousOn_unpk.continuousAt (isOpen_Diam.mem_nhds h3)) h4
  refine h1.congr fun x hx => ?_
  obtain ⟨e, -⟩ := lens_point hv hc hx
  show unpack (l.chart x) = unpk (value (l.chart x))
  generalize unpack (l.chart x) = w at e
  rw [← e]; exact (unpk_pk w).symm

namespace Base

variable (H : Base a c T B φ S)
include H

theorem mem_cl {v : ℝ} (hl : l ∈ T) (hv : v ∈ Icc (0:ℝ) 1) : exchange ((B l).run v) ∈ closure half :=
  exch_closure ((H.ch l hl).sub ⟨v, hv, rfl⟩)

theorem lp_packed {v : ℝ} (hl : l ∈ T) (hv : v ∈ Icc (0:ℝ) 1) : packed (lp B l v) = l.chart (exchange ((B l).run v)) :=
  (lens_point (H.inc l hl).1 (H.cpt l hl) (H.mem_cl hl hv)).1

theorem lp_mem {v : ℝ} (hl : l ∈ T) (hv : v ∈ Icc (0:ℝ) 1) : lp B l v ∈ closure (points l.dom) :=
  (lens_point (H.inc l hl).1 (H.cpt l hl) (H.mem_cl hl hv)).2

theorem lp_cont (hl : l ∈ T) : ContinuousOn (lp B l) (Icc 0 1) :=
  (lens_cont (H.inc l hl).1 (H.cpt l hl)).comp
    (N17_2Rev.continuous_exchange.comp (N17_2Window.continuous_run (B l))).continuousOn fun _ hv => H.mem_cl hl hv

/-- The closed gap. -/
theorem lens_gap (hl : l ∈ T) {z : ℂ} (hz : z ∈ closure (points l.dom)) : z ∉ downSet a.pos ∧ z ∉ upSet c.pos := by
  obtain ⟨z₀, -, h1⟩ := (H.inc l hl).2.1
  have h2 : points l.dom ⊆ upSet a.pos ∩ downSet c.pos := h1 ▸ connectedComponentIn_subset _ _
  exact ⟨(mem_closure_upSet H.str.la).1 (closure_mono (h2.trans inter_subset_left) hz),
    (mem_closure_downSet H.str.lc).1 (closure_mono (h2.trans inter_subset_right) hz)⟩

end Base

/-- Two lifts of a path differ by one deck translation. -/
theorem lift_deck {f g : ℝ → ℂ} (hf : ContinuousOn f (Icc 0 1)) (hg : ContinuousOn g (Icc 0 1))
    (h : ∀ v ∈ Icc (0:ℝ) 1, Complex.exp (f v) = Complex.exp (g v)) : ∃ n : ℤ, ∀ v ∈ Icc (0:ℝ) 1, f v = deck n (g v) := by
  have h0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  obtain ⟨n, hn⟩ := exp_eq_deck (h 0 h0)
  refine ⟨n, fun v hv => ?_⟩
  exact congrFun (Complex.isCoveringMap_exp.eq_of_comp_eq (A := Icc (0:ℝ) 1) (g₁ := fun v => f v) (g₂ := fun v => deck n (g v))
    (continuousOn_iff_continuous_domRestrict.1 hf) ((continuousOn_iff_continuous_domRestrict.1 hg).add continuous_const)
    (funext fun r => Subtype.ext (by
      show Complex.exp (f r) = Complex.exp (deck n (g r))
      rw [N29_5Fin.exp_deck, h r r.2])) ⟨0, h0⟩ hn) ⟨v, hv⟩

end IGBlueprint.Lib.N48_4Fin
