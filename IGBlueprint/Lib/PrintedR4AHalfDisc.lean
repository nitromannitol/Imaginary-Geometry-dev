import IGBlueprint.S28Graph
import IGBlueprint.S29Off
import IGBlueprint.Lib.N25_1LocalExits
import IGBlueprint.Lib.N25_6FinRay
import IGBlueprint.Lib.N27_3K7Side
import IGBlueprint.Lib.N28_2FinCo
import IGBlueprint.Lib.N28_4FinIso
import IGBlueprint.Lib.N29_12FinCov
import IGBlueprint.Lib.PrintedR4ACross
import IGBlueprint.Lib.PrintedR4AHalfDefs
import IGBlueprint.Lib.PrintedR4AHalfHits
import IGBlueprint.Lib.PrintedR4AHalfNear
import IGBlueprint.Lib.PrintedR4AHalfTypes

/-!
# Half discs at real points

The continued line of the field with a singularity, near a real point `p` at which the boundary data do not
change. If the line has been very near `p`, then it stays near `p` (`halfDisc`).

Near `p` the lines of the field are lines of a field with constant boundary data (`exists_flat`). Boundary lines
of this field from points to the left of `p` hit the real line to the right of `p` at small distances (`s1`), and
cut off a room at `p` (`room_ball`). Suppose that the line is in the room and later far from `p`. Then it came
from outside, and a line from a rational point near the last entry follows it until it is outside again
(`conic_off_near_start`, `second_line`). This contradicts `no_in_out`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Classical NNReal ENNReal Real ComplexConjugate

namespace IGBlueprint.PrintedIV.HalfDisc

open IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin

/-! ## Levels of a continuous function -/

theorem last_level {f : ℝ → ℝ} (hf : Continuous f) {s₀ s m : ℝ} (h0 : s₀ ≤ s) (h1 : m ≤ f s₀) (h2 : f s < m) :
    ∃ τ, s₀ ≤ τ ∧ τ < s ∧ f τ = m ∧ ∀ v ∈ Icc τ s, f v ≤ m := by
  have hK : IsCompact (Icc s₀ s ∩ f ⁻¹' Ici m) := isCompact_Icc.inter_right (isClosed_Ici.preimage hf)
  obtain ⟨τ, ⟨hτ, hτm⟩, hmax⟩ := hK.exists_isGreatest ⟨s₀, ⟨le_rfl, h0⟩, h1⟩
  have hτm' : m ≤ f τ := hτm
  have hlt : τ < s := lt_of_le_of_ne hτ.2 fun e => absurd h2 (not_lt.2 (by rw [← e]; exact hτm'))
  obtain ⟨v, hv, he⟩ := intermediate_value_Icc' hlt.le hf.continuousOn (show m ∈ Icc (f s) (f τ) from ⟨h2.le, hτm'⟩)
  have hvτ : v = τ := le_antisymm (hmax ⟨⟨hτ.1.trans hv.1, hv.2⟩, he.ge⟩) hv.1
  have he' : f τ = m := by rw [← hvτ]; exact he
  refine ⟨τ, hτ.1, hlt, he', fun u hu => ?_⟩
  rcases hu.1.eq_or_lt with e | h
  · rw [← e]; exact he'.le
  · by_contra hc
    exact absurd (hmax ⟨⟨hτ.1.trans hu.1, hu.2⟩, (not_le.1 hc).le⟩) (not_le.2 h)

theorem first_level {f : ℝ → ℝ} (hf : Continuous f) {s t m : ℝ} (h0 : s ≤ t) (h1 : f s < m) (h2 : m ≤ f t) :
    ∃ τ, s < τ ∧ τ ≤ t ∧ f τ = m ∧ ∀ v ∈ Icc s τ, f v ≤ m := by
  obtain ⟨τ, h3, h4, h5, h6⟩ := last_level (f := fun r => f (-r)) (hf.comp continuous_neg) (neg_le_neg h0)
    (by simpa only [neg_neg] using h2) (by simpa only [neg_neg] using h1)
  refine ⟨-τ, by linarith, by linarith, h5, fun v hv => ?_⟩
  have h7 := h6 (-v) ⟨by linarith [hv.2], by linarith [hv.1]⟩
  simpa only [neg_neg] using h7

/-! ## The second line -/

/-- The line `A` is at the distance `r'` from `p'` at the times `s₁` and `t₁`, not farther in between, and at a
distance less than `ρ` at the time `s`. The line `B` follows `A` from near the time `s₁` on. Then `B` is farther
than `ρ`, later at the point of `A` at the time `s`, later at the distance `r'`, and until then nearer than `r`. -/
theorem second_line {A B : OffRay} (hA : ∀ q, 0 < q → LocArc A.pos q) (hB : ∀ q, 0 < q → LocArc B.pos q)
    {p' : ℂ} {ρ r' r e s₁ s t₁ s₀ s₂ t₀ t₂ : ℝ} (h0 : 0 < s₀) (h01 : s₀ < s₁) (h12 : s₁ < s₂) (k0 : 0 < t₀)
    (k02 : t₀ < t₂) (hs : s₁ < s) (hst : s < t₁) (hmid : ∀ v ∈ Icc s₁ t₁, dist (A.pos v) p' ≤ r')
    (hsρ : dist (A.pos s) p' < ρ) (e1 : dist (A.pos s₁) p' = r') (e2 : dist (A.pos t₁) p' = r')
    (he : e ≤ r' - ρ) (he' : e ≤ r - r') (hrr : r' < r)
    (hpc : A.passage.piece s₀ s₂ = B.passage.piece t₀ t₂) (hBn : ∀ q ≤ t₂, B.pos q ∈ ball (A.pos s₁) e)
    (hext : ∀ S, s₂ < S → ∃ T, t₂ < T ∧ A.passage.piece s₀ S = B.passage.piece t₀ T) :
    ∃ τ₁ τ₂ τ₃ : ℝ, 0 < τ₁ ∧ τ₁ < τ₂ ∧ τ₂ < τ₃ ∧ (∀ q ∈ Icc 0 τ₃, dist (B.pos q) p' < r) ∧
      ρ < dist (B.pos τ₁) p' ∧ B.pos τ₂ = A.pos s ∧ dist (B.pos τ₃) p' = r' := by
  have far : ∀ w ∈ ball (A.pos s₁) e, ρ < dist w p' ∧ dist w p' < r := by
    intro w hw
    have h1 : dist w (A.pos s₁) < e := hw
    have h2 := dist_triangle (A.pos s₁) w p'
    have h3 := dist_triangle w (A.pos s₁) p'
    rw [dist_comm (A.pos s₁) w] at h2
    constructor <;> linarith
  obtain ⟨ς, a1, b1, F⟩ := fol_of_piece (α := A.pos) (β := B.pos) (h01.trans h12) k02
    (fun q hq => hA q (h0.trans_le hq.1)) (fun q hq => hB q (k0.trans_le hq.1)) hpc
  have near : ∀ v ∈ Icc s₀ s₂, A.pos v ∈ ball (A.pos s₁) e := by
    intro v hv
    have h1 := hBn (ς v) (by rw [← b1]; exact (F.maps hv).2)
    rwa [F.pos v hv] at h1
  have hlt : s₂ < s := by
    by_contra h
    have h1 := (far _ (near s ⟨(h01.trans hs).le, not_lt.1 h⟩)).1
    linarith
  obtain ⟨T, hT, hp2⟩ := hext t₁ (hlt.trans hst)
  have h0t : s₀ < t₁ := h01.trans (hs.trans hst)
  obtain ⟨ξ, a2, b2, G⟩ := fol_of_piece (α := A.pos) (β := B.pos) h0t (k02.trans hT)
    (fun q hq => hA q (h0.trans_le hq.1)) (fun q hq => hB q (k0.trans_le hq.1)) hp2
  have m0 : s₀ ∈ Icc s₀ t₁ := ⟨le_rfl, h0t.le⟩
  have m1 : s ∈ Icc s₀ t₁ := ⟨(h01.trans hs).le, hst.le⟩
  have m2 : t₁ ∈ Icc s₀ t₁ := ⟨h0t.le, le_rfl⟩
  have o1 := G.mono m0 m1 (h01.trans hs)
  have o2 := G.mono m1 m2 hst
  rw [a2] at o1
  rw [b2] at o2
  have h3 := G.pos t₁ m2
  rw [b2] at h3
  refine ⟨t₀, ξ s, T, k0, o1, o2, fun q hq => ?_, (far _ (hBn t₀ k02.le)).1, G.pos s m1, by rw [h3, e2]⟩
  rcases le_total q t₂ with h | h
  · exact (far _ (hBn q h)).2
  · obtain ⟨v, hv, hvq⟩ := intermediate_value_Icc h0t.le G.cont
      (show q ∈ Icc (ξ s₀) (ξ t₁) by rw [a2, b2]; exact ⟨k02.le.trans h, hq.2⟩)
    rw [← hvq, G.pos v hv]
    rcases le_total v s₂ with h4 | h4
    · exact (far _ (near v ⟨hv.1, h4⟩)).2
    · exact (hmid v ⟨h12.le.trans h4, hv.2⟩).trans_lt hrr

/-! ## The choices -/

theorem exists_free (F : Finset ℝ) {p h : ℝ} (hp : p ∉ F) (hh : 0 < h) :
    ∃ r₀ > 0, r₀ ≤ h ∧ ∀ x ∈ F, r₀ ≤ |x - p| := by
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 F.finite_toSet.isClosed.isOpen_compl p
    (fun h' => hp (Finset.mem_coe.1 h'))
  refine ⟨min ε h, lt_min hε hh, min_le_right _ _, fun x hx => (min_le_left _ _).trans ?_⟩
  by_contra hc
  have h1 : x ∈ ball p ε := by rw [Metric.mem_ball, Real.dist_eq]; exact not_le.1 hc
  exact hb h1 (Finset.mem_coe.2 hx)

/-- There is an angle whose boundary line of the data `c` is legal, off a countable set. -/
theorem exists_angle {k : ℝ} (hk : flowing k) (c : ℝ) {D : Set ℝ} (hD : D.Countable) :
    ∃ θ' : ℝ, c + θ' * chi k ∈ Ioo (-lam k) (lam k - π * chi k) ∧ θ' ∉ D := by
  have hχ : 0 < chi k := IGBlueprint.Lib.N27_3K7.chi_pos hk
  have hgap : 2 * lam k - π * chi k = π * Real.sqrt k / 2 := by
    show 2 * (π / Real.sqrt k) - π * (2 / Real.sqrt k - Real.sqrt k / 2) = _
    ring
  have hpos : 0 < π * Real.sqrt k / 2 := by have := Real.sqrt_pos.2 hk.1; positivity
  have hS : IsOpen ((fun θ' : ℝ => c + θ' * chi k) ⁻¹' Ioo (-lam k) (lam k - π * chi k)) :=
    isOpen_Ioo.preimage (by fun_prop)
  have hne : ((fun θ' : ℝ => c + θ' * chi k) ⁻¹' Ioo (-lam k) (lam k - π * chi k)).Nonempty := by
    refine ⟨(-(π * chi k) / 2 - c) / chi k, ?_⟩
    have h1 : c + (-(π * chi k) / 2 - c) / chi k * chi k = -(π * chi k) / 2 := by
      rw [div_mul_cancel₀ _ hχ.ne']; ring
    show c + (-(π * chi k) / 2 - c) / chi k * chi k ∈ Ioo (-lam k) (lam k - π * chi k)
    rw [h1]
    constructor <;> linarith
  obtain ⟨θ', h1, h2⟩ := (hD.dense_compl ℝ).inter_open_nonempty _ hS hne
  exact ⟨θ', h1, h2⟩

/-- The field with the singularity is a legal background. -/
theorem moved_fits (k α β : ℝ) (z : ℂ) (hk : flowing k) (hα : -chi k < α) (hz : 0 < z.im) (b : Steps)
    (hb : b.valid) : (moved b α β z).fits (Seed.flow k α β) := by
  have hm : Harmonic (points hWin) (mirrorMean b α β z) := IGBlueprint.PrintedIV.harmonic_mirrorMean hb α β hz
  have hz' : z ∈ points hWin := hz
  have hbg : (Background.proper hWin (mirrorMean b α β z)).valid :=
    .inl ⟨IGBlueprint.Lib.N6_4Fin.greenian_hWin, IGBlueprint.Lib.N25_6Fin.hWin_ne_top, hm, rfl⟩
  have hconn : IsConnected (points (Background.proper hWin (mirrorMean b α β z)).U) :=
    (convex_halfSpace_im_gt 0).isConnected ⟨z, hz'⟩
  have hU := IGBlueprint.Lib.N25_1.properData_around hbg hconn IGBlueprint.Lib.N25_6Fin.hWin_ne_top hz' 0
  rw [show (fun w => (Background.proper hWin (mirrorMean b α β z)).m (w + z) + 0) =
    (fun w => mirrorMean b α β z (w + z)) from funext fun w => add_zero _] at hU
  exact ⟨.inl ⟨hU.1, hU.2.2.2.1, hU.2.2.2.2, rfl⟩, hU.2.1, fun h => absurd h hU.2.2.2.1⟩

/-! ## The two properties of the constant field -/

/-- As in `room_ball`, for one field. -/
def RoomAt (k c θ' x p : ℝ) (g : HField) : Prop :=
  ∀ t ∈ Ioo (0 : ℝ) 1, ∀ y ρ : ℝ, p < y → ((flat c).line k x θ' g).run t = realPt y →
    ((flat c).line k x θ' g).run '' Icc 0 t ⊆ pt '' ball (p : ℂ) ρ →
      (∃ δ > 0, ball (p : ℂ) δ ∩ points hWin ⊆ room (wall k c θ' x t g) p) ∧
        room (wall k c θ' x t g) p ⊆ ball (p : ℂ) ρ

/-- As in `no_in_out`, for one field. -/
def NoReturn (k c θ' φ x : ℝ) (q : ℂ) (g : HField) : Prop :=
  ∀ t ∈ Ioo (0 : ℝ) 1, ∀ y : ℝ, ((flat c).line k x θ' g).run t = realPt y →
    ∀ w ∈ points hWin \ wall k c θ' x t g,
      ¬ ∃ s₁ ∈ (innerLine k c φ q g).I, ∃ s₂ ∈ (innerLine k c φ q g).I, ∃ s₃ ∈ (innerLine k c φ q g).I,
        s₁ < s₂ ∧ s₂ < s₃ ∧
          (innerLine k c φ q g).pos s₁ ∉ closure (connectedComponentIn (points hWin \ wall k c θ' x t g) w) ∧
          (innerLine k c φ q g).pos s₂ ∈ connectedComponentIn (points hWin \ wall k c θ' x t g) w ∧
          (innerLine k c φ q g).pos s₃ ∉ closure (connectedComponentIn (points hWin \ wall k c θ' x t g) w)

/-! ## The theorem -/

/-- **Half discs.** At a fixed real point where the data do not change, almost surely the line is trapped.
So it converges to the point or stays at a positive distance from it. There is no bound on the argument of
the line in the hypotheses. -/
theorem halfDisc (k α β θ : ℝ) (z u : ℂ) (hk : flowing k) (hα : -chi k < α) (hz : 0 < z.im)
    (b : Steps) (hb : b.valid) (hu : Complex.exp u ∈ points (around hWin z))
    (p : ℝ) (hp : p ∉ b.changes) :
    ∀ᵐ g ∂(moved b α β z).law,
      let a := offGraph (moved b α β z) (.flow k α β) u (θ * chi k) g
      Trapped (fun t => a.pos t + z) (p : ℂ) := by
  obtain ⟨r₀, h00, hrz, hd⟩ := exists_free b.changes hp hz
  obtain ⟨r, hr, hr₀⟩ : ∃ r : ℝ, 0 < r ∧ r < r₀ := ⟨r₀ / 2, by linarith, by linarith⟩
  -- an angle which differs from all the angles of the inner lines by no multiple of `2π`
  obtain ⟨θ', hv, hθ⟩ := exists_angle hk (b.value p)
    (countable_range fun i : (ℕ × ℤ) × ℤ => branchAngle k α θ (ratLog i.1.1 i.1.2) - i.2 * (2 * π))
  have hφ : ∀ (n : ℕ) (N m : ℤ), branchAngle k α θ (ratLog n N) - θ' ≠ m * (2 * π) := fun n N m h =>
    hθ ⟨((n, N), m), by
      show branchAngle k α θ (ratLog n N) - m * (2 * π) = θ'
      linarith⟩
  have hx : ∀ j, startPt p j < p := fun j => sub_lt_self p (by positivity)
  have hQ : ∀ᵐ g' ∂(flat (b.value p)).law,
      (∃ K : ℕ, ∃ᶠ j : ℕ in atTop, g' ∈ LandsOver k (b.value p) θ' p K j) ∧
      (∀ j, RoomAt k (b.value p) θ' (startPt p j) p g') ∧
      ∀ (j n : ℕ) (N : ℤ), Complex.exp (ratLog n N) + z ∈ points hWin →
        NoReturn k (b.value p) θ' (branchAngle k α θ (ratLog n N)) (startPt p j) (Complex.exp (ratLog n N) + z) g' := by
    have h1 : ∀ᵐ g' ∂(flat (b.value p)).law, ∀ j, RoomAt k (b.value p) θ' (startPt p j) p g' :=
      ae_all_iff.2 fun j => room_ball k (b.value p) θ' hk hv (startPt p j) p (hx j)
    have h2 : ∀ᵐ g' ∂(flat (b.value p)).law, ∀ (j n : ℕ) (N : ℤ), Complex.exp (ratLog n N) + z ∈ points hWin →
        NoReturn k (b.value p) θ' (branchAngle k α θ (ratLog n N)) (startPt p j)
          (Complex.exp (ratLog n N) + z) g' := by
      refine ae_all_iff.2 fun j => ae_all_iff.2 fun n => ae_all_iff.2 fun N => ?_
      by_cases hq : Complex.exp (ratLog n N) + z ∈ points hWin
      · filter_upwards [no_in_out k (b.value p) θ' (branchAngle k α θ (ratLog n N)) hk hv (hφ n N)
          (startPt p j) _ hq] with g' h _
        exact h
      · exact ae_of_all _ fun g' h => absurd h hq
    filter_upwards [s1 k (b.value p) θ' hk hv p, h1, h2] with g' e1 e2 e3
    exact ⟨e1, e2, e3⟩
  -- the lines of the field with the singularity
  have hfit := moved_fits k α β z hk hα hz b hb
  have hz' : z ∈ points hWin := hz
  have h0 : (0 : ℂ) ∈ points (moved b α β z).U :=
    IGBlueprint.Lib.N25_6Fin.mem_around_hWin.2 (by rw [zero_add]; exact hz')
  have hgood : (Seed.flow k α β).good := (n28_3 k α β hk hα).1
  have hmax : ∀ c : ℂ, Complex.exp c ∈ points (moved b α β z).U → ∀ᵐ g ∂(moved b α β z).law,
      (offGraph (moved b α β z) (.flow k α β) c (θ * chi k) g).maximal (moved b α β z).U c := by
    intro c hc
    filter_upwards [(n29_12 (moved b α β z) (Seed.flow k α β) c (θ * chi k) hgood hk.2 hfit h0 hc).1.2] with g hg
    exact hg.1.1
  have hmaxB : ∀ᵐ g ∂(moved b α β z).law, ∀ (n : ℕ) (N : ℤ), Complex.exp (ratLog n N) ∈ points (moved b α β z).U →
      (offGraph (moved b α β z) (.flow k α β) (ratLog n N) (θ * chi k) g).maximal (moved b α β z).U (ratLog n N) := by
    refine ae_all_iff.2 fun n => ae_all_iff.2 fun N => ?_
    by_cases hc : Complex.exp (ratLog n N) ∈ points (moved b α β z).U
    · filter_upwards [hmax _ hc] with g hg _
      exact hg
    · exact ae_of_all _ fun g h => absurd h hc
  filter_upwards [exists_flat k α β θ z hk hα hz b hb p r r₀ hr hr₀ hrz hd hQ, hmax u hu, hmaxB,
    conic_off_near_start (moved b α β z) (.flow k α β) u (θ * chi k) hgood hk.2 hfit h0 hu] with g hfl hA hB hcon
  obtain ⟨g', ⟨⟨K, hK⟩, hroom, hno⟩, hflat⟩ := hfl
  show ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ s t : ℝ, 0 ≤ s → s ≤ t →
    (offGraph (moved b α β z) (.flow k α β) u (θ * chi k) g).pos s + z ∈ ball (p : ℂ) δ →
      (offGraph (moved b α β z) (.flow k α β) u (θ * chi k) g).pos t + z ∈ ball (p : ℂ) ε
  generalize offGraph (moved b α β z) (.flow k α β) u (θ * chi k) g = a at hA hcon ⊢
  intro ε hε
  have hd0 : ∀ w : ℂ, dist (w + z) (p : ℂ) = dist w ((p : ℂ) - z) := fun w => by
    rw [dist_eq_norm, dist_eq_norm]
    congr 1
    ring
  have hH : ∀ v, a.pos v + z ∈ points hWin := fun v =>
    IGBlueprint.Lib.N25_6Fin.mem_around_hWin.1 (hA.2.2.1 ⟨v, rfl⟩).1
  have ha0 : a.pos 0 = Complex.exp u := by
    show Complex.exp (a.u 0) = _
    rw [hA.2.1 0 le_rfl]
  have hdu : 0 < dist (a.pos 0) ((p : ℂ) - z) := by
    rw [← hd0]
    refine dist_pos.2 fun e => ?_
    have h1 : 0 < (a.pos 0 + z).im := hH 0
    rw [e, Complex.ofReal_im] at h1
    exact lt_irrefl _ h1
  obtain ⟨m, hm⟩ : ∃ m, m = min ε (min r (dist (a.pos 0) ((p : ℂ) - z))) := ⟨_, rfl⟩
  have hm0 : 0 < m := by rw [hm]; exact lt_min hε (lt_min hr hdu)
  have m1 : m ≤ ε := by rw [hm]; exact min_le_left _ _
  have m2 : m ≤ r := by rw [hm]; exact (min_le_right _ _).trans (min_le_left _ _)
  have m3 : m ≤ dist (a.pos 0) ((p : ℂ) - z) := by rw [hm]; exact (min_le_right _ _).trans (min_le_right _ _)
  -- a line over `p` in a small ball, and its room
  have hev : ∀ᶠ j : ℕ in atTop, (K : ℝ) * (1 / 2 : ℝ) ^ j < m := by
    have h1 : Tendsto (fun j : ℕ => (K : ℝ) * (1 / 2 : ℝ) ^ j) atTop (𝓝 ((K : ℝ) * 0)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul _
    rw [mul_zero] at h1
    exact h1.eventually (gt_mem_nhds hm0)
  obtain ⟨j, ⟨τ, hτ, y, hy, hrun, himg⟩, hj⟩ := (hK.and_eventually hev).exists
  obtain ⟨⟨δ, hδ, hδr⟩, hsub⟩ := hroom j τ hτ y _ hy hrun himg
  generalize (K : ℝ) * (1 / 2 : ℝ) ^ j = ρ at hj hsub
  refine ⟨δ, hδ, fun s t hs hst has => ?_⟩
  by_contra hat
  have hat' : ε ≤ dist (a.pos t + z) (p : ℂ) := not_lt.1 hat
  rw [hd0] at hat'
  have hw0 := hδr ⟨has, hH s⟩
  have hw1 : a.pos s + z ∈ points hWin \ wall k (b.value p) θ' (startPt p j) τ g' := hw0.1
  have hCsub : connectedComponentIn (points hWin \ wall k (b.value p) θ' (startPt p j) τ g') (a.pos s + z)
      ⊆ ball (p : ℂ) ρ := fun v hv => hsub ⟨connectedComponentIn_subset _ _ hv, by
    show (p : ℂ) ∈ closure (connectedComponentIn (points hWin \ wall k (b.value p) θ' (startPt p j) τ g') v)
    rw [← connectedComponentIn_eq hv]
    exact hw0.2⟩
  have hCcl : ∀ v : ℂ, ρ < dist v (p : ℂ) →
      v ∉ closure (connectedComponentIn (points hWin \ wall k (b.value p) θ' (startPt p j) τ g') (a.pos s + z)) :=
    fun v hv h => absurd
      (mem_closedBall.1 (closure_minimal (hCsub.trans ball_subset_closedBall) isClosed_closedBall h)) (not_le.2 hv)
  have hsρ : dist (a.pos s) ((p : ℂ) - z) < ρ := by
    rw [← hd0]
    exact hCsub (mem_connectedComponentIn hw1)
  -- the last entry before `s` and the first exit after it
  obtain ⟨r', hr1, hr2⟩ : ∃ r', ρ < r' ∧ r' < m := ⟨(ρ + m) / 2, by linarith, by linarith⟩
  have hcont : Continuous fun v => dist (a.pos v) ((p : ℂ) - z) :=
    (Complex.continuous_exp.comp hA.1).dist continuous_const
  obtain ⟨s₁, i0, i1, i2, i3⟩ := last_level hcont hs (hr2.le.trans m3) (hsρ.trans hr1)
  obtain ⟨t₁, j0, -, j2, j3⟩ := first_level hcont hst (hsρ.trans hr1) ((hr2.le.trans m1).trans hat')
  have i2' : dist (a.pos s₁) ((p : ℂ) - z) = r' := i2
  have i4 : a.pos s₁ ≠ Complex.exp u := fun h => by
    rw [← ha0] at h
    rw [h] at i2'
    linarith
  have i5 : 0 < s₁ := lt_of_le_of_ne i0 fun h => i4 (by rw [← h]; exact ha0)
  obtain ⟨c', hrat, -, hU, -, s₀, s₂, t₀, t₂, o1, o2, o3, o4, o5, hpc, hBn, hext⟩ :=
    hcon s₁ i5 i4 (min (r' - ρ) (r - r')) (lt_min (by linarith) (by linarith))
  obtain ⟨n, N, rfl⟩ : ∃ (n : ℕ) (N : ℤ), c' = ratLog n N := by
    obtain ⟨x, y', hxy⟩ := hrat
    obtain ⟨n, hn⟩ := IGBlueprint.Lib.N29_12Fin.rs_range (x, y')
    refine ⟨n, exists_ratLog ?_⟩
    rw [hxy, hn]
    apply Complex.ext <;> simp [ratC]
  have hBm := hB n N hU
  have hflat' := hflat (ratLog n N) hrat
  generalize offGraph (moved b α β z) (.flow k α β) (ratLog n N) (θ * chi k) g = B at hpc hBn hext hBm hflat'
  obtain ⟨τ₁, τ₂, τ₃, l1, l2, l3, l4, l5, l6, l7⟩ := second_line (p' := (p : ℂ) - z)
    (fun q hq => locArc_of (hA.2.2.2.1 q hq)) (fun q hq => locArc_of (hBm.2.2.2.1 q hq)) o1 o2 o3 o4 o5 i1 j0
    (fun v hv => (le_total v s).elim (fun h => i3 v ⟨hv.1, h⟩) fun h => j3 v ⟨h, hv.2⟩) hsρ i2' j2
    (min_le_left _ _) (min_le_right _ _) (hr2.trans_le m2) hpc hBn hext
  have hB0 : B.pos 0 = Complex.exp (ratLog n N) := by
    show Complex.exp (B.u 0) = _
    rw [hBm.2.1 0 le_rfl]
  have hq : Complex.exp (ratLog n N) + z ∈ points hWin := IGBlueprint.Lib.N25_6Fin.mem_around_hWin.1 hU
  have l13 : 0 < τ₃ := l1.trans (l2.trans l3)
  have hBr : ∀ q ∈ Icc 0 τ₃, B.pos q + z ∈ ball (p : ℂ) r := fun q hq' => by
    rw [mem_ball, hd0]
    exact l4 q hq'
  obtain ⟨σ, hσm, -, hσ⟩ := hflat' ⟨by rw [← hB0]; exact hBr 0 ⟨le_rfl, l13.le⟩, hq⟩ τ₃ l13 hBr
  have q1 : τ₁ ∈ Ioc 0 τ₃ := ⟨l1, (l2.trans l3).le⟩
  have q2 : τ₂ ∈ Ioc 0 τ₃ := ⟨l1.trans l2, l3.le⟩
  have q3 : τ₃ ∈ Ioc 0 τ₃ := ⟨l13, le_rfl⟩
  refine hno j n N hq τ hτ y hrun _ hw1 ⟨σ τ₁, (hσ τ₁ q1).1, σ τ₂, (hσ τ₂ q2).1, σ τ₃, (hσ τ₃ q3).1,
    hσm q1 q2 l2, hσm q2 q3 l3, ?_, ?_, ?_⟩
  · rw [(hσ τ₁ q1).2]
    exact hCcl _ (by rw [hd0]; exact l5)
  · rw [(hσ τ₂ q2).2, l6]
    exact mem_connectedComponentIn hw1
  · rw [(hσ τ₃ q3).2]
    exact hCcl _ (by rw [hd0, l7]; exact hr1)

end IGBlueprint.PrintedIV.HalfDisc
