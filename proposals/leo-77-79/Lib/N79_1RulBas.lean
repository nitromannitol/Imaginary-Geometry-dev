import IGBlueprint.Lib.N79_1RulBasNst
import IGBlueprint.Lib.N79_1RulOrdGrf
import IGBlueprint.Lib.N79_1RulHldPts

/-!
# Step 1b of 79.1: `BaseStep` and `CopyBaseStep`

`general`: two lifts of lines of the field, the second with the higher start and the larger reading. After a contact on the inner edge the second lift does
not visit the lower side of the first. `baseStep_of_edges`, `copyBaseStep_of_edges`: both texts from `NearEdges` (near the inner edge a graph follows the
lines of the edge in small windows).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N79_1RulBas

open IGBlueprint IGBlueprint.Lib IGBlueprint.AnnularCut InteractingSLE
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.N79_1Cross (ext value_pt pt_value)
open IGBlueprint.Lib.N79_1PosSta (edgeWord)
open IGBlueprint.Lib.N79_1Pos (turn)
open IGBlueprint.Lib.N79_1RulOrd (full next Graph graph_of Tail start_value BaseStep InGood deck_eq)
open IGBlueprint.Lib.N79_1RulHld (CopyBaseStep)

variable {p : PairParameters} {I : AnnularCut}

/-! ### The windows -/

/-- The edge clause of `FollowsNear` (`N79_1CloLoc`): the windows on the inner edge lie in every neighborhood of the point of the line. -/
def EdgeNear (p : PairParameters) (I : AnnularCut) (h : Fld I.window) (s : Bool) (A : Curve) : Prop :=
  ∀ t ∈ Ico (0 : ℝ) 1, A.run t ∈ I.base → ∀ N ∈ 𝓝 (value (A.run t)),
    ∃ (c ε : ℚ) (y a b : ℝ), 0 < ε ∧ 2*(ε : ℝ) < min π I.modulus ∧ |y-c| < ε ∧
      (∀ ζ : ℂ, 0 < ζ.im → ‖ζ + ((c : ℝ) : ℂ)‖ < ε → -Complex.I * ζ ∈ N) ∧
      ((t = 0 ∧ a = 0 ∧ y = if s then I.force else I.driver) ∨ (0 < a ∧ a < t ∧ ∃ x : ℚ, y = x)) ∧
      ((I.edgeSteps p c ε).word p.q (-y) (AnnularCut.pathAngle p s)).ready ∧ t < b ∧ b < 1 ∧
        (A.part a b).subarc (I.edgeLine p s c ε y h)

/-- Almost surely all graphs have small windows on the inner edge. -/
def NearEdges : Prop := InGood fun p I => ∀ᵐ h ∂I.gaussian p, ∀ (s : Bool) (A : Curve), I.graphAt p h s A → EdgeNear p I h s A

/-- What one window of a contact gives. -/
structure Win (p : PairParameters) (I : AnnularCut) (h : Fld I.window) (s : Bool) (A : Curve) (u q : ℝ) (c ε y a b : ℝ) : Prop where
  pos : 0 < ε
  small : 2 * ε < min π I.modulus
  near : |y - c| < ε
  ready : (edgeWord p I s c ε y).ready
  ha : 0 < a
  hau : a < u
  hub : u < b
  hb : b < 1
  sub : (A.part a b).subarc (I.edgeLine p s c ε y h)

/-- A half disc in a ball about a point of the edge. -/
theorem disc_near {c ε q r : ℝ} (h0 : 0 < ε) (h : ∀ ζ : ℂ, 0 < ζ.im → ‖ζ + (c : ℂ)‖ < ε → -Complex.I * ζ ∈ ball ((q : ℂ) * Complex.I) r) : |c - q| + ε ≤ r := by
  by_contra hc
  have hc := not_le.1 hc
  obtain ⟨σ, hσ, hs⟩ : ∃ σ : ℝ, |σ| < ε ∧ r ≤ |c - σ - q| := by
    obtain ⟨t, t1, t2⟩ := exists_between (show max 0 (r - |c - q|) < ε from max_lt h0 (by linarith))
    have t3 := (le_max_left _ _).trans_lt t1
    have t4 := (le_max_right _ _).trans_lt t1
    rcases le_total 0 (c - q) with h1 | h1
    · refine ⟨-t, by rwa [abs_neg, abs_of_pos t3], ?_⟩
      rw [abs_of_nonneg h1] at t4
      refine le_trans ?_ (le_abs_self _); linarith
    · refine ⟨t, by rwa [abs_of_pos t3], ?_⟩
      rw [abs_of_nonpos h1] at t4
      refine le_trans ?_ (neg_le_abs _); linarith
  obtain ⟨η, h1, h2⟩ := exists_between (show (0:ℝ) < ε - |σ| by linarith)
  have h3 := h ((σ - c : ℝ) + η * Complex.I) (by simpa using h1) (by
    rw [show ((σ - c : ℝ) : ℂ) + η * Complex.I + c = (σ : ℂ) + η * Complex.I by push_cast; ring]
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos h1]
    linarith)
  rw [mem_ball, dist_eq_norm] at h3
  have h4 := (Complex.abs_im_le_norm _).trans_lt h3
  have h5 : (-Complex.I * (((σ - c : ℝ) : ℂ) + η * Complex.I) - q * Complex.I).im = c - σ - q := by simp
  rw [h5] at h4
  linarith

/-- **A window as small as we like.** -/
theorem exists_win {h : Fld I.window} {s : Bool} {A : Curve} (hF : EdgeNear p I h s A) {u q : ℝ} (hu : u ∈ Ioo (0:ℝ) 1)
    (hq : A.run u = pt ((q : ℂ) * Complex.I)) {r : ℝ} (hr : 0 < r) :
    ∃ (c ε y : ℚ) (a b : ℝ), Win p I h s A u q c ε y a b ∧ |(c:ℝ) - q| + ε ≤ r := by
  obtain ⟨c, ε, y, a, b, g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ := hF u ⟨hu.1.le, hu.2⟩ (by rw [hq]; exact ⟨_, by simp, rfl⟩)
    (ball ((q : ℂ) * Complex.I) r) (by rw [hq]; exact ball_mem_nhds _ hr)
  have h0 : (0:ℝ) < ε := by exact_mod_cast g1
  rcases g5 with ⟨h1, -⟩ | ⟨h1, h2, y', rfl⟩
  · exact absurd h1 hu.1.ne'
  · exact ⟨c, ε, y', a, b, ⟨h0, g2, g3, g6, h1, h2, g7, g8, g9⟩, disc_near h0 g4⟩

/-- The lift of a graph runs along the curve of the window. -/
theorem along_of {h : Fld I.window} {s : Bool} {A : Curve} {W : ℂ} {M : ℝ} (g : Graph M A W) {u q c ε y a b : ℝ} (w : Win p I h s A u q c ε y a b)
    (hS : (I.edgeLine p s c ε y h).Simple) (i : ℤ) : ∃ v ∈ Ico (0:ℝ) 1, (I.edgeLine p s c ε y h).run v = A.run u ∧ ∃ a₁ ∈ Ico (0:ℝ) 1, ∀ (y' d : ℝ) (γ : ℝ≥0 → ℂ),
      EFits (I.edgeLine p s c ε y h) y' d a₁ γ → ∃ ρ, Along (deck i ∘ ext A) γ u (d + fullTurn * i) ρ := by
  obtain ⟨p', q', hp0, hpq, hq1, -, k, k1, k2, -, km, kt, kr, -⟩ := N79_1Nest.piece_change g.good.simple hS w.ha.le (w.hau.trans w.hub) w.hb.le w.sub
  obtain ⟨b', b1, b2⟩ := exists_between w.hub
  have hin : ∀ t ∈ Ioo a b', t ∈ Icc a b := fun t ht => ⟨ht.1.le, ht.2.le.trans b2.le⟩
  have hb' : b' ∈ Icc a b := ⟨(w.hau.trans b1).le, b2.le⟩
  have hlt : k b' < 1 := (k2 ▸ km hb' ⟨(w.hau.trans w.hub).le, le_rfl⟩ b2).trans_le hq1
  have hkI : ∀ t ∈ Ioo a b', k t ∈ Icc 0 (k b') := fun t ht => ⟨hp0.trans (kt (hin t ht)).1, (km (hin t ht) hb' ht.2).le⟩
  have hu' : u ∈ Ioo a b' := ⟨w.hau, b1⟩
  refine ⟨k u, ⟨(hkI u hu').1, (hkI u hu').2.trans_lt hlt⟩, kr u (hin u hu'), k b', ⟨hp0.trans (kt hb').1, hlt⟩, ?_⟩
  rintro y' d γ ⟨f1, f2, τ, f3, f4⟩
  refine ⟨τ ∘ k, f1, by rw [f2]; exact Complex.ofReal_im _, Ioo a b', Ioo_mem_nhds w.hau b1, ?_, fun t ht => ?_⟩
  · exact f3.comp (km.mono hin) fun t ht => ⟨(hkI t ht).1, (hkI t ht).2.trans_lt hlt⟩
  · have ht1 : t ∈ Icc (0:ℝ) 1 := ⟨(w.ha.trans ht.1).le, (ht.2.trans (b2.trans w.hb)).le⟩
    show back (d + fullTurn * i) (deck i (ext A t)) = γ (τ (k t))
    rw [← f4 _ (hkI t ht), kr t (hin t ht), ← Graph.ext_mid ht1, deck_eq]
    unfold back
    push_cast
    linear_combination (fullTurn * i : ℂ) * Complex.I_mul_I

/-- A lift of a graph is a proper line with a tail. -/
theorem lift_line {A : Curve} {W : ℂ} {M : ℝ} (g : Graph M A W) (i : ℤ) :
    ProperLine (deck i ∘ ext A) ∧ Tail (deck i ∘ ext A) (deck i W) ∧ (deck i ∘ ext A) 0 = deck i W := by
  have hre : ∀ z, (deck i z).re = z.re := fun z => by rw [deck_eq]; simp
  refine ⟨N79_1PosLan.translate_proper (a := ⟨univ, ext A, 0, 0⟩) g.proper i, ⟨?_, fun t ht => ?_, fun t ht => ?_⟩, ?_⟩
  · rw [hre, ← g.start, g.good.start_re]
  · show deck i (ext A t) = _
    rw [Graph.ext_neg t ht, g.start, deck_eq, deck_eq]; ring
  · show 0 ≤ (deck i (ext A t)).re
    rw [hre]; exact g.re_nonneg ht
  · show deck i (ext A 0) = _
    rw [g.ext_zero]

/-! ### The general statement -/

/-- What one field must have: the single lines and the pairs of lines with rational data. -/
def Fine (p : PairParameters) (I : AnnularCut) (h : Fld I.window) : Prop :=
  (∀ (s : Bool) (c ε y : ℚ), (0:ℝ) < ε → 2 * (ε:ℝ) < min π I.modulus → |(y:ℝ) - c| < ε → (edgeWord p I s c ε y).ready →
    (I.edgeLine p s c ε y h).Simple ∧ (∀ t ∈ Ico (0:ℝ) 1, ∃ w : ℂ, (I.edgeLine p s c ε y h).run t = pt w ∧ ‖w - ((c:ℝ):ℂ) * Complex.I‖ < ε) ∧
      ∀ a ∈ Ico (0:ℝ) 1, ∃ γ, EFits (I.edgeLine p s c ε y h) y 0 a γ) ∧
  ∀ (s s' : Bool) (m : ℤ) (c₁ ε₁ y₁ c₂ ε₂ y₂ : ℚ), (0:ℝ) < ε₁ → (0:ℝ) < ε₂ → 2 * (ε₁:ℝ) < min π I.modulus → 2 * (ε₂:ℝ) < min π I.modulus →
    |(y₁:ℝ) - c₁| < ε₁ → |(y₂:ℝ) - c₂| < ε₂ → (edgeWord p I s c₁ ε₁ y₁).ready → (edgeWord p I s' c₂ ε₂ y₂).ready → (y₁:ℝ) ≤ y₂ - fullTurn * m →
    turn p s < turn p s' - m * p.r → (|(c₂:ℝ) - (c₁ + fullTurn * m)| + ε₂ ≤ ε₁ ∨ |(c₁:ℝ) - (c₂ - fullTurn * m)| + ε₁ ≤ ε₂) →
    ∀ a ∈ Ico (0:ℝ) 1, ∃ γ₁ γ₂, EFits (I.edgeLine p s c₁ ε₁ y₁ h) y₁ 0 a γ₁ ∧
      EFits (I.edgeLine p s' c₂ ε₂ y₂ h) (y₂ - fullTurn * m) (fullTurn * m) a γ₂ ∧ range γ₂ ⊆ closedLeftSide γ₁

theorem ae_fine (hp : p.good) (hI : I.marked) : ∀ᵐ h ∂I.gaussian p, Fine p I h := by
  refine Filter.Eventually.and ?_ ?_
  · simp only [ae_all_iff]
    intro s c ε y h1 h2 h3 h4
    exact edge_single hp hI h1 h2 h3 h4
  · simp only [ae_all_iff (ι := Bool), ae_all_iff (ι := ℤ), ae_all_iff (ι := ℚ), Filter.eventually_imp_distrib_left]
    intro s s' m c₁ ε₁ y₁ c₂ ε₂ y₂ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
    exact pair_order hp hI h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11

/-- **Two lifts at a contact on the inner edge.** -/
theorem general (hI : I.marked) {h : Fld I.window} (hf : Fine p I h) {s s' : Bool} {A B : Curve} (gA : I.graphAt p h s A) (gB : I.graphAt p h s' B)
    (hA : EdgeNear p I h s A) (hB : EdgeNear p I h s' B) {i j : ℤ} (hst : (deck i (value (I.start s))).im < (deck j (value (I.start s'))).im)
    (hθ : turn p s < turn p s' - ((i - j : ℤ) : ℝ) * p.r) {u v : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) (hv : v ∈ Ioo (0:ℝ) 1)
    (huv : (deck i ∘ ext A) u = (deck j ∘ ext B) v) (h0 : ((deck i ∘ ext A) u).re = 0) :
    ¬ ∃ᶠ w in 𝓝[>] v, (deck j ∘ ext B) w ∈ downSet (deck i ∘ ext A) := by
  have hM : 0 < I.modulus := hI.2.2.2.1
  have GA := graph_of hM gA
  have GB := graph_of hM gB
  obtain ⟨pA, tA, zA⟩ := lift_line GA i
  obtain ⟨pB, tB, zB⟩ := lift_line GB j
  have huI : u ∈ Icc (0:ℝ) 1 := ⟨hu.1.le, hu.2.le⟩
  have hvI : v ∈ Icc (0:ℝ) 1 := ⟨hv.1.le, hv.2.le⟩
  have hre : ∀ (n : ℤ) z, (deck n z).re = z.re := fun n z => by rw [deck_eq]; simp
  have him : ∀ (n : ℤ) z, (deck n z).im = z.im + fullTurn * n := fun n z => by rw [deck_eq]; simp
  set m : ℤ := i - j with hm
  have hmr : (m : ℝ) = i - j := by rw [hm]; push_cast; ring
  set q : ℝ := (ext A u).im with hq
  have eA : ext A u = (q : ℂ) * Complex.I := Complex.ext (by rw [← hre i]; simpa using h0) (by simp [hq])
  have eB : ext B v = ((q + fullTurn * m : ℝ) : ℂ) * Complex.I := by
    have h1 : deck i (ext A u) = deck j (ext B v) := huv
    refine Complex.ext ?_ ?_
    · rw [← hre j, ← h1, hre, eA]; simp
    · have h2 := congrArg Complex.im h1
      rw [him, him] at h2
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im, Complex.I_re, mul_zero, add_zero]
      rw [hmr]; linarith
  have rA : A.run u = pt ((q : ℂ) * Complex.I) := by rw [← eA, GA.pt_ext huI]
  have rB : B.run v = pt (((q + fullTurn * m : ℝ) : ℂ) * Complex.I) := by rw [← eB, GB.pt_ext hvI]
  have Z : ((deck i ∘ ext A) u).im = q + fullTurn * i := him i _
  have Z' : ((deck j ∘ ext B) v).im = q + fullTurn * m + fullTurn * j := by
    show (deck j (ext B v)).im = _
    rw [him, eB]; simp
  -- once the windows are ordered, the claim follows
  have fin : ∀ {c₁ ε₁ y₁ c₂ ε₂ y₂ : ℚ} {a₁ b₁ a₂ b₂ : ℝ}, Win p I h s A u q c₁ ε₁ y₁ a₁ b₁ → Win p I h s' B v (q + fullTurn * m) c₂ ε₂ y₂ a₂ b₂ →
      (y₁:ℝ) ≤ y₂ - fullTurn * m → (|(c₂:ℝ) - (c₁ + fullTurn * m)| + ε₂ ≤ ε₁ ∨ |(c₁:ℝ) - (c₂ - fullTurn * m)| + ε₁ ≤ ε₂) →
      ¬ ∃ᶠ w in 𝓝[>] v, (deck j ∘ ext B) w ∈ downSet (deck i ∘ ext A) := by
    intro c₁ ε₁ y₁ c₂ ε₂ y₂ a₁ b₁ a₂ b₂ w1 w2 hyy hn
    obtain ⟨-, -, -, α, hα, k1⟩ := along_of GA w1 (hf.1 s c₁ ε₁ y₁ w1.pos w1.small w1.near w1.ready).1 i
    obtain ⟨-, -, -, β, hβ, k2⟩ := along_of GB w2 (hf.1 s' c₂ ε₂ y₂ w2.pos w2.small w2.near w2.ready).1 j
    obtain ⟨γ₁, γ₂, f1, f2, f3⟩ := hf.2 s s' m c₁ ε₁ y₁ c₂ ε₂ y₂ w1.pos w2.pos w1.small w2.small w1.near w2.near w1.ready w2.ready hyy hθ hn
      (max α β) ⟨hα.1.trans (le_max_left _ _), max_lt hα.2 hβ.2⟩
    have mono : ∀ {R : Curve} {y d a a' : ℝ} {γ : ℝ≥0 → ℂ}, EFits R y d a' γ → a ≤ a' → EFits R y d a γ := fun h h' =>
      ⟨h.1, h.2.1, h.2.2.choose, h.2.2.choose_spec.1, fun t ht => h.2.2.choose_spec.2 t ⟨ht.1, ht.2.trans h'⟩⟩
    obtain ⟨ρ₁, l1⟩ := k1 _ _ _ (mono f1 (le_max_left _ _))
    obtain ⟨ρ₂, l2⟩ := k2 _ _ _ (mono f2 (le_max_right _ _))
    have hd : fullTurn * m + fullTurn * j = 0 + fullTurn * (i:ℝ) := by rw [hmr]; ring
    rw [hd] at l2
    obtain ⟨N, hN, -, hr⟩ := l2.mono
    have e1 := off_down pA l1
    rw [huv] at e1
    have hcont : Tendsto (deck j ∘ ext B) (𝓝 v) (𝓝 ((deck j ∘ ext B) v)) := pB.cont.tendsto v
    rw [not_frequently]
    filter_upwards [nhdsWithin_le_nhds (hcont.eventually e1), nhdsWithin_le_nhds hN] with w a1 a2
    refine a1 (f3 ?_)
    rw [hr w a2]
    exact mem_range_self _
  rcases lt_trichotomy (q + fullTurn * i) (deck j (value (I.start s'))).im with hc | hc | hc
  · -- the contact is below the second start: first a window of the second line
    obtain ⟨c₂, ε₂, y₂, a₂, b₂, w2, -⟩ := exists_win hB hv rB one_pos
    obtain ⟨S2, L2, F2⟩ := hf.1 s' c₂ ε₂ y₂ w2.pos w2.small w2.near w2.ready
    obtain ⟨τ, hτ, rτ, β, hβ, k2⟩ := along_of GB w2 S2 j
    obtain ⟨γ, f⟩ := F2 β hβ
    obtain ⟨ρ, l2⟩ := k2 _ _ _ f
    have h1 := start_above pB tB l2 (by rw [← huv]; exact h0) (by rw [Z']; rw [hmr]; linarith) f.2.1
    rw [Z'] at h1
    have hd : |q + fullTurn * m - c₂| < ε₂ := by
      obtain ⟨w, e1, e2⟩ := L2 τ hτ
      rw [rτ, rB] at e1
      rw [← OnePoint.coe_injective e1, ← sub_mul, norm_mul, Complex.norm_I, mul_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at e2
      exact e2
    obtain ⟨c₁, ε₁, y₁, a₁, b₁, w1, hr⟩ := exists_win hA hu rA (r := min (ε₂ - |q + fullTurn * m - c₂|) (y₂ - fullTurn * m - q))
      (lt_min (by linarith) (by linarith))
    have r1 := hr.trans (min_le_left _ _)
    have r2 := hr.trans (min_le_right _ _)
    refine fin w1 w2 ?_ (Or.inr ?_)
    · have := abs_lt.1 w1.near
      have := le_abs_self ((c₁:ℝ) - q)
      linarith
    · have h3 := abs_sub_le (c₁:ℝ) q (c₂ - fullTurn * m)
      rw [show q - (c₂ - fullTurn * m) = q + fullTurn * m - c₂ by ring] at h3
      linarith
  · -- the contact is not the second start
    exfalso
    have h1 : (deck j ∘ ext B) v = (deck j ∘ ext B) 0 := by
      rw [zB]
      refine Complex.ext ?_ ?_
      · rw [← huv, h0, tB.re]
      · rw [Z', ← hc, hmr]; ring
    exact hv.1.ne' (pB.inj h1)
  · -- the contact is above both starts: first a window of the first line
    obtain ⟨c₁, ε₁, y₁, a₁, b₁, w1, -⟩ := exists_win hA hu rA one_pos
    obtain ⟨S1, L1, F1⟩ := hf.1 s c₁ ε₁ y₁ w1.pos w1.small w1.near w1.ready
    obtain ⟨τ, hτ, rτ, α, hα, k1⟩ := along_of GA w1 S1 i
    obtain ⟨γ, f⟩ := F1 α hα
    obtain ⟨ρ, l1⟩ := k1 _ _ _ f
    have h1 := start_below pA tA l1 h0 (by rw [Z]; linarith) f.2.1
    rw [Z] at h1
    have hd : |q - c₁| < ε₁ := by
      obtain ⟨w, e1, e2⟩ := L1 τ hτ
      rw [rτ, rA] at e1
      rw [← OnePoint.coe_injective e1, ← sub_mul, norm_mul, Complex.norm_I, mul_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at e2
      exact e2
    obtain ⟨c₂, ε₂, y₂, a₂, b₂, w2, hr⟩ := exists_win hB hv rB (r := min (ε₁ - |q - c₁|) (q - y₁)) (lt_min (by linarith) (by linarith))
    have r1 := hr.trans (min_le_left _ _)
    have r2 := hr.trans (min_le_right _ _)
    refine fin w1 w2 ?_ (Or.inl ?_)
    · have := abs_lt.1 w2.near
      have := neg_abs_le ((c₂:ℝ) - (q + fullTurn * m))
      linarith
    · have h3 := abs_sub_le (c₂:ℝ) (q + fullTurn * m) (c₁ + fullTurn * m)
      rw [add_sub_add_right_eq_sub] at h3
      linarith

/-! ### The two texts -/

theorem start_im (I : AnnularCut) (s : Bool) (i : ℤ) : (deck i (value (I.start s))).im = (if s then I.force else I.driver) + fullTurn * i := by
  rw [start_value, deck_eq]
  cases s <;> simp

/-- **`BaseStep`** from the small windows. -/
theorem baseStep_of_edges (hN : NearEdges) : BaseStep := by
  intro p hp hL I hI hs
  filter_upwards [hN p hp hL I hI hs, ae_fine hp hI] with h h1 h2 s A B gA gB u hu v hv x y huv h0 _
  refine general hI h2 gA gB (h1 _ _ gA) (h1 _ _ gB) (i := 0) (j := next s) ?_ ?_ hu hv huv h0
  · rw [start_im, start_im]
    cases s
    · simpa [next] using hs.1
    · have h3 := hs.2
      simp [next]; linarith
  · have h3 := hp.2.1
    have h4 := hp.2.2
    cases s
    · simpa [next, turn] using h3
    · simpa [next, turn] using h4

/-- **`CopyBaseStep`** from the small windows. -/
theorem copyBaseStep_of_edges (hN : NearEdges) : CopyBaseStep := by
  intro p hp hL I hI hs
  filter_upwards [hN p hp hL I hI hs, ae_fine hp hI] with h h1 h2 s A gA u hu v hv x y huv h0 _
  refine general hI h2 gA gA (h1 _ _ gA) (h1 _ _ gA) (i := 0) (j := 1) ?_ ?_ hu hv huv h0
  · rw [start_im, start_im]
    have : (0:ℝ) < fullTurn := Real.two_pi_pos
    simpa using this
  · have h3 := hp.2.1.trans hp.2.2
    simpa using h3

end IGBlueprint.Lib.N79_1RulBas
